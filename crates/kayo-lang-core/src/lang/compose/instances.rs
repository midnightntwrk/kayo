#![forbid(unsafe_code)]
//! Closed instances of generic machines that a machine holds as sub-machines.
//!
//! A tape `m: C<4>` holds the sub-machine `C__4`: the sealed `C` with its arguments substituted.
//! Only the lowered stage names it, so it never becomes a machine of the program.

use crate::lang::ast::{Expr, MachineDecl, TypeExpr};
use crate::lang::desugar::{Edits, edit_rule, edit_variants};
use crate::lang::instantiate::{InstantiationSpec, MAX_INSTANCES, is_closed};
use crate::lang::resolve::substitute;
use crate::lang::span::{LangError, Span};
use crate::lang::stage::StageMachine as CoreMachine;
use crate::lang::typed_ir::{Ty, TypeTable};
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};

/// Sealed generic machines before their own sub-machines are lowered, with their parameter names.
#[derive(Default)]
pub(crate) struct Templates(BTreeMap<String, (Vec<String>, CoreMachine)>);

impl Templates {
    /// Records `sealed` when `decl` has generic parameters.
    pub(crate) fn record(&mut self, decl: &MachineDecl, sealed: &CoreMachine) {
        if !decl.generic_params.is_empty() {
            let params = parameter_names(decl);
            self.0.insert(decl.name.clone(), (params, sealed.clone()));
        }
    }

    /// The instances that `m` holds and `known` lacks, each after the ones it holds itself.
    ///
    /// # Errors
    ///
    /// Returns `instantiate-name-collision` when a held instance has a name in `declared`.
    pub(crate) fn held_by(
        &self,
        decl: &MachineDecl,
        m: &CoreMachine,
        types: &TypeTable,
        declared: &BTreeSet<String>,
        known: &BTreeMap<String, CoreMachine>,
    ) -> Result<Vec<CoreMachine>, LangError> {
        let mut out = Vec::new();
        if !self.0.is_empty() {
            let mut seen = known.keys().cloned().collect();
            self.collect(m, decl, types, declared, &mut seen, &mut out)?;
        }
        Ok(out)
    }

    fn collect(
        &self,
        m: &CoreMachine,
        holder: &MachineDecl,
        types: &TypeTable,
        declared: &BTreeSet<String>,
        seen: &mut BTreeSet<String>,
        out: &mut Vec<CoreMachine>,
    ) -> Result<(), LangError> {
        let params = parameter_names(holder);
        for (name, args) in held_machines(m, types) {
            let Some((own, template)) = self.0.get(&name) else {
                continue;
            };
            if own.len() != args.len() || !args.iter().all(|a| is_closed(a, &params)) {
                continue;
            }
            let instance = instance_name(&name, &args);
            if declared.contains(&instance) {
                return Err(LangError::refusal(
                    "instantiate-name-collision",
                    holder.span,
                    format!("the instance `{instance}` is also declared as `machine {instance}`"),
                ));
            }
            if !seen.insert(instance.clone()) {
                continue;
            }
            if seen.len() > MAX_INSTANCES {
                return Err(LangError::refusal(
                    "instantiation-limit",
                    Span::default(),
                    format!("sub-machines exceeded {MAX_INSTANCES} instances at `{instance}`"),
                ));
            }
            let mut machine = apply(template, own, &args)?;
            machine.name = instance;
            machine.template = Some(name);
            self.collect(&machine, holder, types, declared, seen, out)?;
            out.push(machine);
        }
        Ok(())
    }
}

fn parameter_names(decl: &MachineDecl) -> Vec<String> {
    decl.generic_params.iter().map(|p| p.name().to_owned()).collect()
}

/// Machines applied to arguments that a tape holds or a rule initializes.
fn held_machines(m: &CoreMachine, types: &TypeTable) -> Vec<(String, Vec<TypeExpr>)> {
    let held = RefCell::new(Vec::new());
    for t in &m.tapes {
        let member = match &t.ty {
            TypeExpr::Map(_, x) | TypeExpr::Pool(x) => &**x,
            t => t,
        };
        if let TypeExpr::Named(n, args) = member
            && !args.is_empty()
        {
            held.borrow_mut().push((n.clone(), args.clone()));
        }
    }
    for r in &m.rules {
        super::rule_any_expr(r, &|e| {
            if let Expr::MachineInit { machine, .. } = e
                && let Some(args) = types.arguments(e)
            {
                let args = args.iter().map(Ty::surface).collect();
                held.borrow_mut().push((machine.clone(), args));
            }
            false
        });
    }
    held.into_inner()
}

fn apply(
    template: &CoreMachine,
    params: &[String],
    args: &[TypeExpr],
) -> Result<CoreMachine, LangError> {
    let mut m = template.clone();
    let error = RefCell::new(None);
    let edit = |t: &mut TypeExpr| {
        if let Err(e) = substitute(t, params, args) {
            error.borrow_mut().get_or_insert(e);
        }
    };
    m.tapes.iter_mut().for_each(|t| edit(&mut t.ty));
    m.emits.iter_mut().for_each(edit);
    edit_variants(&mut m.states, &edit);
    let edits = Edits {
        ty: &edit,
        args: None,
        // No binder reuses the name of a const parameter, so every such variable reads it.
        variable: &|e| {
            if let Expr::Var(name, span) = e
                && let Some(TypeExpr::ConstNat(k)) =
                    params.iter().position(|p| p == name).and_then(|i| args.get(i))
                && k.is_closed()
            {
                *e = Expr::Int(k.constant().into(), *span);
            }
        },
    };
    m.rules.iter_mut().for_each(|r| edit_rule(r, &edits));
    error.into_inner().map_or(Ok(m), |e| Err(e.at(Span::default())))
}

fn instance_name(machine: &str, args: &[TypeExpr]) -> String {
    InstantiationSpec::machine(machine, args.to_vec()).mangled_name()
}

/// `true` when `owner` is the source name of the sub-machine `mname`: its template if it is an
/// instance.
pub(super) fn is_source_name(
    owner: &str,
    mname: &str,
    machines: &BTreeMap<String, CoreMachine>,
) -> bool {
    owner == machines.get(mname).and_then(|m| m.template.as_deref()).unwrap_or(mname)
}

/// Name of the sub-machine that the type `machine<args>` names, if it is one.
pub(super) fn submachine(
    machine: &str,
    args: &[TypeExpr],
    machines: &BTreeMap<String, CoreMachine>,
) -> Option<String> {
    let name = if args.is_empty() {
        machine.strip_suffix("__Inst").unwrap_or(machine).to_owned()
    } else {
        instance_name(machine, args)
    };
    let m = machines.get(&name)?;
    (args.is_empty() || m.template.as_deref() == Some(machine)).then_some(name)
}

/// Name of the sub-machine that the initializer `init` of `machine` creates.
pub(super) fn initialized(
    init: &Expr,
    machine: &str,
    types: &TypeTable,
    machines: &BTreeMap<String, CoreMachine>,
) -> String {
    types
        .arguments(init)
        .and_then(|args| {
            let args: Vec<TypeExpr> = args.iter().map(Ty::surface).collect();
            submachine(machine, &args, machines)
        })
        .unwrap_or_else(|| machine.to_owned())
}
