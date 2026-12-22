//! An inline assertion never becomes a script instance. Wasmtime keeps instances
//! until their store is dropped, including instances whose start function trapped.
//! Mirror imported state at each transition between the two stores, including
//! trap returns, so writes to the registered provider remain visible.
use crate::guest::DEFAULT_MAX_TABLES;
use super::{GuestLimits, OracleStoreState, SCRIPT_TABLES, WAST_ACTION_FUEL, new_oracle_store};
use wasmtime::{
    AsContextMut, Engine, Extern, Func, Global, Instance, Linker, Memory, Module, Mutability, Ref,
    Result, Store, Table, Val, bail, format_err,
};

struct Imports {
    script: Store<OracleStoreState>,
    mirrors: Vec<(Extern, Extern)>,
}

struct Inline {
    limits: GuestLimits,
    imports: Option<Imports>,
}

// Non-null Wasmtime references belong to one store. Reject unsupported
// transfers at the oracle boundary instead of manufacturing a guest trap.
fn check_value(value: &Val) -> Result<()> {
    match value {
        Val::FuncRef(Some(_))
        | Val::ExternRef(Some(_))
        | Val::AnyRef(Some(_))
        | Val::ExnRef(Some(_)) => {
            bail!("unsupported store-bound reference in inline WAST assertion")
        }
        _ => Ok(()),
    }
}

fn copy(
    from: &Extern,
    mut src: impl AsContextMut,
    to: &Extern,
    mut dst: impl AsContextMut,
) -> Result<()> {
    match (from, to) {
        (Extern::Memory(a), Extern::Memory(b)) => {
            let delta = a
                .size(&src)
                .checked_sub(b.size(&dst))
                .ok_or_else(|| format_err!("inline memory shrank"))?;
            if delta != 0 {
                b.grow(&mut dst, delta)?;
            }
            b.data_mut(&mut dst).copy_from_slice(a.data(&src));
        }
        (Extern::Global(a), Extern::Global(b)) => {
            let value = a.get(&mut src);
            check_value(&value)?;
            b.set(&mut dst, value)?;
        }
        (Extern::Table(a), Extern::Table(b)) => {
            let size = a.size(&src);
            for i in 0..size {
                if a.get(&mut src, i).is_some_and(|r| r.is_non_null()) {
                    bail!("unsupported store-bound table element in inline WAST assertion");
                }
            }
            let current = b.size(&dst);
            if size > current {
                let init = Ref::null(b.ty(&dst).element().heap_type());
                b.grow(&mut dst, size - current, init)?;
            }
        }
        _ => bail!("inconsistent inline import types"),
    }
    Ok(())
}

fn mirror(
    script: &mut Store<OracleStoreState>,
    local: &mut Store<Inline>,
    external: &Extern,
) -> Result<Extern> {
    match external {
        Extern::Func(func) => {
            let func = *func;
            let ty = func.ty(script);
            Ok(Func::try_new(local, ty, move |mut caller, args, results| {
                args.iter().try_for_each(check_value)?;
                let mut imports = caller
                    .data_mut()
                    .imports
                    .take()
                    .ok_or_else(|| format_err!("missing script imports"))?;
                let result = (|| {
                    for (parent, child) in &imports.mirrors {
                        copy(child, &mut caller, parent, &mut imports.script)?;
                    }
                    let result = func.call(&mut imports.script, args, results);
                    for (parent, child) in &imports.mirrors {
                        copy(parent, &mut imports.script, child, &mut caller)?;
                    }
                    result?;
                    results.iter().try_for_each(check_value)
                })();
                caller.data_mut().imports = Some(imports);
                result
            })?
            .into())
        }
        Extern::Global(g) => {
            let value = g.get(&mut *script);
            check_value(&value)?;
            Ok(Global::new(local, g.ty(script), value)?.into())
        }
        Extern::Memory(m) => Ok(Memory::new(local, m.ty(script))?.into()),
        Extern::Table(t) => {
            let ty = t.ty(script);
            let init = Ref::null(ty.element().heap_type());
            Ok(Table::new(local, ty, init)?.into())
        }
        Extern::SharedMemory(_) => Ok(external.clone()),
        Extern::Tag(_) => bail!("unsupported store-bound tag in inline WAST assertion"),
    }
}

pub(super) fn instantiate(
    engine: &Engine,
    linker: &Linker<OracleStoreState>,
    script: &mut Store<OracleStoreState>,
    module: &Module,
) -> Result<()> {
    let mut local = Store::try_new(
        engine,
        Inline {
            limits: GuestLimits::script(DEFAULT_MAX_TABLES),
            imports: None,
        },
    )?;
    local.limiter(|data| &mut data.limits);
    local.set_fuel(WAST_ACTION_FUEL)?;
    if module.imports().len() == 0 {
        Instance::new(&mut local, module, &[])?;
        return Ok(());
    }

    let mut isolated = Linker::new(engine);
    let mut mirrors = Vec::new();
    for import in module.imports() {
        let (name, field) = (import.module(), import.name());
        if isolated.try_get_by_import(&mut local, &import)?.is_some() {
            continue;
        }
        let parent = linker
            .try_get_by_import(&mut *script, &import)?
            .ok_or_else(|| format_err!("unknown import {name}::{field}"))?;
        let child = mirror(script, &mut local, &parent)?;
        isolated.define(&local, name, field, child.clone())?;
        if matches!(&parent, Extern::Global(g) if g.ty(&*script).mutability() == Mutability::Var)
            || matches!(parent, Extern::Memory(_) | Extern::Table(_))
        {
            copy(&parent, &mut *script, &child, &mut local)?;
            mirrors.push((parent, child));
        }
    }
    local.data_mut().imports = Some(Imports {
        script: std::mem::replace(
            script,
            new_oracle_store(engine, SCRIPT_TABLES).map_err(wasmtime::Error::new)?,
        ),
        mirrors,
    });
    let result = isolated.instantiate(&mut local, module);
    let imports = local.data_mut().imports.take().expect("installed imports");
    *script = imports.script;
    for (parent, child) in imports.mirrors {
        copy(&child, &mut local, &parent, &mut *script)?;
    }
    result.map(|_| ())
}
