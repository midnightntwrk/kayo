#![forbid(unsafe_code)]
//! `SymbolicLayer` (`A2`): compiles a sealed [`CoreProgram`] into executable Reference-K 7.1.337
//! `definition.kore` (self-validated via `kayo_kore` and directly runnable in `kayo-symbolic`),
//! plus content-addressed `hooks.json` and `manifest.json`.

pub mod expr;
pub mod grammar;
pub mod machine;

use crate::lang::ast::{FnDecl, LawBody, LawDecl, QueryDecl, TypeExpr, VariantKind};
use crate::lang::backend::native::types::TypeCtx;
use crate::lang::backend::symbolic::expr::{KoreEmitCtx, KoreTryMode};
use crate::lang::backend::symbolic::grammar::{emit_kore_grammar, emit_kore_grammar_prelude};
use crate::lang::backend::symbolic::machine::emit_machine_kore;
use crate::lang::backend::{Backend, BackendOutput, EmittedFile};
use crate::lang::core_ir::CoreProgram;
use crate::lang::span::LangError;
use kayo_kore::{parse_definition, validate_definition};
use serde_json::json;
use std::collections::BTreeSet;
use std::fmt::Write as _;

/// `SymbolicLayer` KORE backend.
pub struct SymbolicBackend;

impl Backend for SymbolicBackend {
    fn emit(&self, core: &CoreProgram) -> Result<BackendOutput, LangError> {
        let kore = emit_kore_definition(core);

        let parsed = parse_definition(&kore).map_err(|err| LangError::Backend {
            backend: "symbolic",
            detail: format!("emitted KORE failed to parse: {err}\n{kore}"),
        })?;
        validate_definition(&parsed).map_err(|err| LangError::Backend {
            backend: "symbolic",
            detail: format!("emitted KORE failed validation: {err}\n{kore}"),
        })?;

        let hooks_json = emit_hooks_json(core)?;
        let manifest_json = emit_manifest_json(core)?;

        Ok(BackendOutput {
            files: vec![
                EmittedFile {
                    path: "definition.kore".to_owned(),
                    contents: kore,
                },
                EmittedFile {
                    path: "hooks.json".to_owned(),
                    contents: hooks_json,
                },
                EmittedFile {
                    path: "manifest.json".to_owned(),
                    contents: manifest_json,
                },
            ],
        })
    }
}

fn emit_hooks_json(core: &CoreProgram) -> Result<String, LangError> {
    let hooks_entries: Vec<serde_json::Value> = core
        .hooks
        .iter()
        .map(|h| {
            let sig_str = format!("{h:?}");
            let digest = blake3::hash(sig_str.as_bytes()).to_hex().to_string();
            let fns: Vec<serde_json::Value> = h
                .fns
                .iter()
                .map(|f| {
                    json!({
                        "name": f.name,
                        "params": f.params.iter().map(|p| format!("{}: {:?}", p.name, p.ty)).collect::<Vec<_>>(),
                        "ret": format!("{:?}", f.ret_ty),
                    })
                })
                .collect();
            json!({
                "name": h.name,
                "digest": digest,
                "functions": fns,
                "laws": h.laws.iter().map(|l| &l.name).collect::<Vec<_>>(),
            })
        })
        .collect();
    serde_json::to_string_pretty(&json!({
        "semantic_digest": core.semantic_digest,
        "hooks": hooks_entries,
    }))
    .map_err(|e| LangError::Backend {
        backend: "symbolic",
        detail: e.to_string(),
    })
}

fn emit_manifest_json(core: &CoreProgram) -> Result<String, LangError> {
    serde_json::to_string_pretty(&json!({
        "format": "kayo-symbolic-manifest/1",
        "semantic_digest": core.semantic_digest,
        "main_module": "KAYO-SPEC",
        "machines": core.machines.iter().map(|m| &m.name).collect::<Vec<_>>(),
        "fns": core.fns.iter().map(|f| &f.name).collect::<Vec<_>>(),
        "laws": core.laws.iter().map(|l| &l.name).collect::<Vec<_>>(),
    }))
    .map_err(|e| LangError::Backend {
        backend: "symbolic",
        detail: e.to_string(),
    })
}

fn emit_kore_definition(core: &CoreProgram) -> String {
    let types = TypeCtx::from_core(core);
    let mut kctx = KoreEmitCtx::new(&types, core);
    let mut out = String::with_capacity(8192);
    let mut emitted_syms: BTreeSet<String> = BTreeSet::new();

    emit_kore_prelude(&mut out);
    if !core.grammars.is_empty() {
        emit_kore_grammar_prelude(&mut out);
    }
    emit_kore_data_decls(&mut out, &mut emitted_syms, core);
    emit_kore_ext_hooks(&mut out, &mut emitted_syms, core);
    for g in &core.grammars {
        emit_kore_grammar(&mut out, g);
    }
    emit_kore_consts(&mut kctx, core);

    for f in &core.fns {
        emit_kore_fn(&mut out, &mut emitted_syms, &mut kctx, f);
    }
    for m in &core.machines {
        emit_machine_kore(&mut out, &mut emitted_syms, &mut kctx, m);
    }
    for q in &core.queries {
        emit_kore_query(&mut out, &mut emitted_syms, &mut kctx, q);
    }
    for l in &core.laws {
        emit_kore_law(&mut out, &mut emitted_syms, &mut kctx, l);
    }
    emit_kore_test_main(&mut out, &mut emitted_syms, &mut kctx, core);

    out.push_str(&kctx.extra_decls);
    out.push_str(&kctx.extra_axioms);

    let _ = writeln!(
        out,
        "endmodule [kayoDigest{{}}(\"{}\")]",
        core.semantic_digest
    );
    out
}

fn emit_kore_prelude(out: &mut String) {
    out.push_str(KORE_PRELUDE);
}

const KORE_PRELUDE: &str = r#"[]

module KAYO-SPEC
  sort SortKItem{} []
  sort SortVal{} []
  sort SortCfg{} []
  hooked-sort SortInt{} [hook{}("INT.Int")]
  hooked-sort SortBool{} [hook{}("BOOL.Bool")]
  hooked-sort SortString{} [hook{}("STRING.String")]

  // Hooked builtin operations
  hooked-symbol LblIntAdd{}(SortInt{}, SortInt{}) : SortInt{} [function{}(), total{}(), hook{}("INT.add")]
  hooked-symbol LblIntSub{}(SortInt{}, SortInt{}) : SortInt{} [function{}(), total{}(), hook{}("INT.sub")]
  hooked-symbol LblIntMul{}(SortInt{}, SortInt{}) : SortInt{} [function{}(), total{}(), hook{}("INT.mul")]
  hooked-symbol LblIntDiv{}(SortInt{}, SortInt{}) : SortInt{} [function{}(), hook{}("INT.tdiv")]
  hooked-symbol LblIntRem{}(SortInt{}, SortInt{}) : SortInt{} [function{}(), hook{}("INT.tmod")]
  hooked-symbol LblIntEmod{}(SortInt{}, SortInt{}) : SortInt{} [function{}(), hook{}("INT.emod")]
  hooked-symbol LblIntAnd{}(SortInt{}, SortInt{}) : SortInt{} [function{}(), total{}(), hook{}("INT.and")]
  hooked-symbol LblIntOr{}(SortInt{}, SortInt{}) : SortInt{} [function{}(), total{}(), hook{}("INT.or")]
  hooked-symbol LblIntXor{}(SortInt{}, SortInt{}) : SortInt{} [function{}(), total{}(), hook{}("INT.xor")]
  hooked-symbol LblIntShl{}(SortInt{}, SortInt{}) : SortInt{} [function{}(), hook{}("INT.shl")]
  hooked-symbol LblIntShr{}(SortInt{}, SortInt{}) : SortInt{} [function{}(), hook{}("INT.shr")]
  hooked-symbol LblIntLt{}(SortInt{}, SortInt{}) : SortBool{} [function{}(), total{}(), hook{}("INT.lt")]
  hooked-symbol LblIntLe{}(SortInt{}, SortInt{}) : SortBool{} [function{}(), total{}(), hook{}("INT.le")]
  hooked-symbol LblIntGt{}(SortInt{}, SortInt{}) : SortBool{} [function{}(), total{}(), hook{}("INT.gt")]
  hooked-symbol LblIntGe{}(SortInt{}, SortInt{}) : SortBool{} [function{}(), total{}(), hook{}("INT.ge")]
  hooked-symbol LblBoolAnd{}(SortBool{}, SortBool{}) : SortBool{} [function{}(), total{}(), hook{}("BOOL.and")]
  hooked-symbol LblBoolOr{}(SortBool{}, SortBool{}) : SortBool{} [function{}(), total{}(), hook{}("BOOL.or")]
  hooked-symbol LblBoolNot{}(SortBool{}) : SortBool{} [function{}(), total{}(), hook{}("BOOL.not")]
  hooked-symbol LblStrConcat{}(SortString{}, SortString{}) : SortString{} [function{}(), total{}(), hook{}("STRING.concat")]
  hooked-symbol LblStrLen{}(SortString{}) : SortInt{} [function{}(), total{}(), hook{}("STRING.length")]
  hooked-symbol LblStrLt{}(SortString{}, SortString{}) : SortBool{} [function{}(), total{}(), hook{}("STRING.lt")]
  hooked-symbol LblStrEq{}(SortString{}, SortString{}) : SortBool{} [function{}(), total{}(), hook{}("STRING.eq")]
  hooked-symbol LblStrSubstr{}(SortString{}, SortInt{}, SortInt{}) : SortString{} [function{}(), total{}(), hook{}("STRING.substr")]
  hooked-symbol LblStrOrd{}(SortString{}) : SortInt{} [function{}(), hook{}("STRING.ord")]
  hooked-symbol LblStrChr{}(SortInt{}) : SortString{} [function{}(), hook{}("STRING.chr")]
  hooked-symbol LblStrToInt{}(SortString{}) : SortInt{} [function{}(), hook{}("STRING.string2int")]
  hooked-symbol LblStrToBase{}(SortString{}, SortInt{}) : SortInt{} [function{}(), hook{}("STRING.string2base")]
  hooked-symbol LblStrReplaceAll{}(SortString{}, SortString{}, SortString{}) : SortString{} [function{}(), total{}(), hook{}("STRING.replaceAll")]
  hooked-symbol LblIntToStr{}(SortInt{}) : SortString{} [function{}(), total{}(), hook{}("STRING.int2string")]
  hooked-symbol LblBaseToStr{}(SortInt{}, SortInt{}) : SortString{} [function{}(), hook{}("STRING.base2string")]
  hooked-symbol LblKeq{}(SortVal{}, SortVal{}) : SortBool{} [function{}(), total{}(), hook{}("KEQUAL.eq")]

  // Universal `SortVal` constructors
  symbol LblValUnit{}() : SortVal{} [constructor{}(), functional{}()]
  symbol LblValInt{}(SortInt{}) : SortVal{} [constructor{}(), functional{}()]
  symbol LblValBool{}(SortBool{}) : SortVal{} [constructor{}(), functional{}()]
  symbol LblValStr{}(SortString{}) : SortVal{} [constructor{}(), functional{}()]
  symbol LblOptSome{}(SortVal{}) : SortVal{} [constructor{}(), functional{}()]
  symbol LblOptNone{}() : SortVal{} [constructor{}(), functional{}()]
  symbol LblResOk{}(SortVal{}) : SortVal{} [constructor{}(), functional{}()]
  symbol LblResErr{}(SortVal{}) : SortVal{} [constructor{}(), functional{}()]
  symbol LblTuple{}(SortVal{}, SortVal{}) : SortVal{} [constructor{}(), functional{}()]
  symbol LblListNil{}() : SortVal{} [constructor{}(), functional{}()]
  symbol LblListCons{}(SortVal{}, SortVal{}) : SortVal{} [constructor{}(), functional{}()]
  symbol LblBytes{}(SortVal{}) : SortVal{} [constructor{}(), functional{}()]
  symbol LblMapEmpty{}() : SortVal{} [constructor{}(), functional{}()]
  symbol LblMapEntry{}(SortVal{}, SortVal{}, SortVal{}) : SortVal{} [constructor{}(), functional{}()]
  symbol LblSetEmpty{}() : SortVal{} [constructor{}(), functional{}()]
  symbol LblSetElem{}(SortVal{}, SortVal{}) : SortVal{} [constructor{}(), functional{}()]
  symbol LblHookNil{}() : SortVal{} [constructor{}(), functional{}()]
  symbol LblHookBind{}(SortString{}, SortString{}, SortVal{}, SortVal{}, SortVal{}) : SortVal{} [constructor{}(), functional{}()]
  symbol LblStepVal{}(SortString{}, SortVal{}, SortVal{}, SortVal{}) : SortVal{} [constructor{}(), functional{}()]
  symbol LblStepOk{}(SortVal{}, SortVal{}, SortVal{}) : SortVal{} [constructor{}(), functional{}()]
  symbol LblStepStuck{}() : SortVal{} [constructor{}(), functional{}()]
  symbol LblRefused{}(SortString{}) : SortVal{} [constructor{}(), functional{}()]
  symbol LblPropNone{}() : SortVal{} [constructor{}(), functional{}()]
  symbol LblPropErr{}(SortVal{}) : SortVal{} [constructor{}(), functional{}()]
  symbol LblDecNone{}() : SortVal{} [constructor{}(), functional{}()]
  symbol LblDecSome{}(SortInt{}) : SortVal{} [constructor{}(), functional{}()]

  // Standard checked / wrapping arithmetic & collection helper functions
  symbol LblCheckBounds{}(SortInt{}, SortInt{}, SortInt{}) : SortVal{} [function{}()]
  axiom{R} \implies{R}(\equals{SortBool{}, R}(LblIntLt{}(VarMin:SortInt{}, VarMax:SortInt{}), \dv{SortBool{}}("false")), \equals{SortVal{}, R}(LblCheckBounds{}(VarMin:SortInt{}, VarMax:SortInt{}, VarV:SortInt{}), LblValInt{}(VarV:SortInt{}))) [priority{}("40")]
  axiom{R} \implies{R}(\equals{SortBool{}, R}(LblIntLt{}(VarV:SortInt{}, VarMin:SortInt{}), \dv{SortBool{}}("true")), \equals{SortVal{}, R}(LblCheckBounds{}(VarMin:SortInt{}, VarMax:SortInt{}, VarV:SortInt{}), LblRefused{}(\dv{SortString{}}("int-underflow")))) [priority{}("50")]
  axiom{R} \implies{R}(\equals{SortBool{}, R}(LblIntGt{}(VarV:SortInt{}, VarMax:SortInt{}), \dv{SortBool{}}("true")), \equals{SortVal{}, R}(LblCheckBounds{}(VarMin:SortInt{}, VarMax:SortInt{}, VarV:SortInt{}), LblRefused{}(\dv{SortString{}}("int-overflow")))) [priority{}("55")]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblCheckBounds{}(VarMin:SortInt{}, VarMax:SortInt{}, VarV:SortInt{}), LblValInt{}(VarV:SortInt{}))) [owise{}()]

  symbol LblCAdd{}(SortInt{}, SortInt{}, SortVal{}, SortVal{}) : SortVal{} [function{}()]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblCAdd{}(VarLo:SortInt{}, VarHi:SortInt{}, LblRefused{}(VarC:SortString{}), VarB:SortVal{}), LblRefused{}(VarC:SortString{}))) [priority{}("10")]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblCAdd{}(VarLo:SortInt{}, VarHi:SortInt{}, VarA:SortVal{}, LblRefused{}(VarC:SortString{})), LblRefused{}(VarC:SortString{}))) [priority{}("11")]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblCAdd{}(VarLo:SortInt{}, VarHi:SortInt{}, LblPropNone{}(), VarB:SortVal{}), LblPropNone{}())) [priority{}("12")]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblCAdd{}(VarLo:SortInt{}, VarHi:SortInt{}, VarA:SortVal{}, LblPropNone{}()), LblPropNone{}())) [priority{}("13")]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblCAdd{}(VarLo:SortInt{}, VarHi:SortInt{}, LblPropErr{}(VarE:SortVal{}), VarB:SortVal{}), LblPropErr{}(VarE:SortVal{}))) [priority{}("14")]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblCAdd{}(VarLo:SortInt{}, VarHi:SortInt{}, VarA:SortVal{}, LblPropErr{}(VarE:SortVal{})), LblPropErr{}(VarE:SortVal{}))) [priority{}("15")]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblCAdd{}(VarLo:SortInt{}, VarHi:SortInt{}, LblValInt{}(VarA:SortInt{}), LblValInt{}(VarB:SortInt{})), LblCheckBounds{}(VarLo:SortInt{}, VarHi:SortInt{}, LblIntAdd{}(VarA:SortInt{}, VarB:SortInt{})))) [priority{}("50")]

  symbol LblCSub{}(SortInt{}, SortInt{}, SortVal{}, SortVal{}) : SortVal{} [function{}()]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblCSub{}(VarLo:SortInt{}, VarHi:SortInt{}, LblRefused{}(VarC:SortString{}), VarB:SortVal{}), LblRefused{}(VarC:SortString{}))) [priority{}("10")]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblCSub{}(VarLo:SortInt{}, VarHi:SortInt{}, VarA:SortVal{}, LblRefused{}(VarC:SortString{})), LblRefused{}(VarC:SortString{}))) [priority{}("11")]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblCSub{}(VarLo:SortInt{}, VarHi:SortInt{}, LblPropNone{}(), VarB:SortVal{}), LblPropNone{}())) [priority{}("12")]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblCSub{}(VarLo:SortInt{}, VarHi:SortInt{}, VarA:SortVal{}, LblPropNone{}()), LblPropNone{}())) [priority{}("13")]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblCSub{}(VarLo:SortInt{}, VarHi:SortInt{}, LblPropErr{}(VarE:SortVal{}), VarB:SortVal{}), LblPropErr{}(VarE:SortVal{}))) [priority{}("14")]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblCSub{}(VarLo:SortInt{}, VarHi:SortInt{}, VarA:SortVal{}, LblPropErr{}(VarE:SortVal{})), LblPropErr{}(VarE:SortVal{}))) [priority{}("15")]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblCSub{}(VarLo:SortInt{}, VarHi:SortInt{}, LblValInt{}(VarA:SortInt{}), LblValInt{}(VarB:SortInt{})), LblCheckBounds{}(VarLo:SortInt{}, VarHi:SortInt{}, LblIntSub{}(VarA:SortInt{}, VarB:SortInt{})))) [priority{}("50")]

  symbol LblCMul{}(SortInt{}, SortInt{}, SortVal{}, SortVal{}) : SortVal{} [function{}()]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblCMul{}(VarLo:SortInt{}, VarHi:SortInt{}, LblRefused{}(VarC:SortString{}), VarB:SortVal{}), LblRefused{}(VarC:SortString{}))) [priority{}("10")]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblCMul{}(VarLo:SortInt{}, VarHi:SortInt{}, VarA:SortVal{}, LblRefused{}(VarC:SortString{})), LblRefused{}(VarC:SortString{}))) [priority{}("11")]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblCMul{}(VarLo:SortInt{}, VarHi:SortInt{}, LblValInt{}(VarA:SortInt{}), LblValInt{}(VarB:SortInt{})), LblCheckBounds{}(VarLo:SortInt{}, VarHi:SortInt{}, LblIntMul{}(VarA:SortInt{}, VarB:SortInt{})))) [priority{}("50")]

  symbol LblCNeg{}(SortInt{}, SortInt{}, SortVal{}) : SortVal{} [function{}()]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblCNeg{}(VarLo:SortInt{}, VarHi:SortInt{}, LblRefused{}(VarC:SortString{})), LblRefused{}(VarC:SortString{}))) [priority{}("10")]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblCNeg{}(VarLo:SortInt{}, VarHi:SortInt{}, LblValInt{}(VarA:SortInt{})), LblCheckBounds{}(VarLo:SortInt{}, VarHi:SortInt{}, LblIntSub{}(\dv{SortInt{}}("0"), VarA:SortInt{})))) [priority{}("50")]

  symbol LblTDiv{}(SortVal{}, SortVal{}) : SortVal{} [function{}()]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblTDiv{}(LblRefused{}(VarC:SortString{}), VarB:SortVal{}), LblRefused{}(VarC:SortString{}))) [priority{}("10")]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblTDiv{}(VarA:SortVal{}, LblRefused{}(VarC:SortString{})), LblRefused{}(VarC:SortString{}))) [priority{}("11")]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblTDiv{}(LblValInt{}(VarA:SortInt{}), LblValInt{}(\dv{SortInt{}}("0"))), LblValInt{}(\dv{SortInt{}}("0")))) [priority{}("40")]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblTDiv{}(LblValInt{}(VarA:SortInt{}), LblValInt{}(VarB:SortInt{})), LblValInt{}(LblIntDiv{}(VarA:SortInt{}, VarB:SortInt{})))) [priority{}("50")]

  symbol LblTRem{}(SortVal{}, SortVal{}) : SortVal{} [function{}()]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblTRem{}(LblRefused{}(VarC:SortString{}), VarB:SortVal{}), LblRefused{}(VarC:SortString{}))) [priority{}("10")]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblTRem{}(VarA:SortVal{}, LblRefused{}(VarC:SortString{})), LblRefused{}(VarC:SortString{}))) [priority{}("11")]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblTRem{}(LblValInt{}(VarA:SortInt{}), LblValInt{}(\dv{SortInt{}}("0"))), LblValInt{}(VarA:SortInt{}))) [priority{}("40")]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblTRem{}(LblValInt{}(VarA:SortInt{}), LblValInt{}(VarB:SortInt{})), LblValInt{}(LblIntRem{}(VarA:SortInt{}, VarB:SortInt{})))) [priority{}("50")]

  symbol LblWrapAdd{}(SortInt{}, SortVal{}, SortVal{}) : SortVal{} [function{}()]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblWrapAdd{}(VarM:SortInt{}, LblValInt{}(VarA:SortInt{}), LblValInt{}(VarB:SortInt{})), LblValInt{}(LblIntEmod{}(LblIntAdd{}(VarA:SortInt{}, VarB:SortInt{}), VarM:SortInt{})))) [priority{}("50")]
  symbol LblWrapSub{}(SortInt{}, SortVal{}, SortVal{}) : SortVal{} [function{}()]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblWrapSub{}(VarM:SortInt{}, LblValInt{}(VarA:SortInt{}), LblValInt{}(VarB:SortInt{})), LblValInt{}(LblIntEmod{}(LblIntSub{}(VarA:SortInt{}, VarB:SortInt{}), VarM:SortInt{})))) [priority{}("50")]
  symbol LblWrapMul{}(SortInt{}, SortVal{}, SortVal{}) : SortVal{} [function{}()]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblWrapMul{}(VarM:SortInt{}, LblValInt{}(VarA:SortInt{}), LblValInt{}(VarB:SortInt{})), LblValInt{}(LblIntEmod{}(LblIntMul{}(VarA:SortInt{}, VarB:SortInt{}), VarM:SortInt{})))) [priority{}("50")]

  symbol LblCheckedAddOpt{}(SortInt{}, SortInt{}, SortVal{}, SortVal{}) : SortVal{} [function{}()]
  axiom{R} \implies{R}(\equals{SortBool{}, R}(LblIntLt{}(LblIntAdd{}(VarA:SortInt{}, VarB:SortInt{}), VarLo:SortInt{}), \dv{SortBool{}}("true")), \equals{SortVal{}, R}(LblCheckedAddOpt{}(VarLo:SortInt{}, VarHi:SortInt{}, LblValInt{}(VarA:SortInt{}), LblValInt{}(VarB:SortInt{})), LblOptNone{}())) [priority{}("40")]
  axiom{R} \implies{R}(\equals{SortBool{}, R}(LblIntGt{}(LblIntAdd{}(VarA:SortInt{}, VarB:SortInt{}), VarHi:SortInt{}), \dv{SortBool{}}("true")), \equals{SortVal{}, R}(LblCheckedAddOpt{}(VarLo:SortInt{}, VarHi:SortInt{}, LblValInt{}(VarA:SortInt{}), LblValInt{}(VarB:SortInt{})), LblOptNone{}())) [priority{}("45")]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblCheckedAddOpt{}(VarLo:SortInt{}, VarHi:SortInt{}, LblValInt{}(VarA:SortInt{}), LblValInt{}(VarB:SortInt{})), LblOptSome{}(LblValInt{}(LblIntAdd{}(VarA:SortInt{}, VarB:SortInt{}))))) [owise{}()]

  symbol LblCheckedSubOpt{}(SortInt{}, SortInt{}, SortVal{}, SortVal{}) : SortVal{} [function{}()]
  axiom{R} \implies{R}(\equals{SortBool{}, R}(LblIntLt{}(LblIntSub{}(VarA:SortInt{}, VarB:SortInt{}), VarLo:SortInt{}), \dv{SortBool{}}("true")), \equals{SortVal{}, R}(LblCheckedSubOpt{}(VarLo:SortInt{}, VarHi:SortInt{}, LblValInt{}(VarA:SortInt{}), LblValInt{}(VarB:SortInt{})), LblOptNone{}())) [priority{}("40")]
  axiom{R} \implies{R}(\equals{SortBool{}, R}(LblIntGt{}(LblIntSub{}(VarA:SortInt{}, VarB:SortInt{}), VarHi:SortInt{}), \dv{SortBool{}}("true")), \equals{SortVal{}, R}(LblCheckedSubOpt{}(VarLo:SortInt{}, VarHi:SortInt{}, LblValInt{}(VarA:SortInt{}), LblValInt{}(VarB:SortInt{})), LblOptNone{}())) [priority{}("45")]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblCheckedSubOpt{}(VarLo:SortInt{}, VarHi:SortInt{}, LblValInt{}(VarA:SortInt{}), LblValInt{}(VarB:SortInt{})), LblOptSome{}(LblValInt{}(LblIntSub{}(VarA:SortInt{}, VarB:SortInt{}))))) [owise{}()]

  symbol LblCheckedMulOpt{}(SortInt{}, SortInt{}, SortVal{}, SortVal{}) : SortVal{} [function{}()]
  axiom{R} \implies{R}(\equals{SortBool{}, R}(LblIntLt{}(LblIntMul{}(VarA:SortInt{}, VarB:SortInt{}), VarLo:SortInt{}), \dv{SortBool{}}("true")), \equals{SortVal{}, R}(LblCheckedMulOpt{}(VarLo:SortInt{}, VarHi:SortInt{}, LblValInt{}(VarA:SortInt{}), LblValInt{}(VarB:SortInt{})), LblOptNone{}())) [priority{}("40")]
  axiom{R} \implies{R}(\equals{SortBool{}, R}(LblIntGt{}(LblIntMul{}(VarA:SortInt{}, VarB:SortInt{}), VarHi:SortInt{}), \dv{SortBool{}}("true")), \equals{SortVal{}, R}(LblCheckedMulOpt{}(VarLo:SortInt{}, VarHi:SortInt{}, LblValInt{}(VarA:SortInt{}), LblValInt{}(VarB:SortInt{})), LblOptNone{}())) [priority{}("45")]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblCheckedMulOpt{}(VarLo:SortInt{}, VarHi:SortInt{}, LblValInt{}(VarA:SortInt{}), LblValInt{}(VarB:SortInt{})), LblOptSome{}(LblValInt{}(LblIntMul{}(VarA:SortInt{}, VarB:SortInt{}))))) [owise{}()]

  symbol LblSatAdd{}(SortInt{}, SortInt{}, SortVal{}, SortVal{}) : SortVal{} [function{}()]
  axiom{R} \implies{R}(\equals{SortBool{}, R}(LblIntGt{}(LblIntAdd{}(VarA:SortInt{}, VarB:SortInt{}), VarHi:SortInt{}), \dv{SortBool{}}("true")), \equals{SortVal{}, R}(LblSatAdd{}(VarLo:SortInt{}, VarHi:SortInt{}, LblValInt{}(VarA:SortInt{}), LblValInt{}(VarB:SortInt{})), LblValInt{}(VarHi:SortInt{}))) [priority{}("40")]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblSatAdd{}(VarLo:SortInt{}, VarHi:SortInt{}, LblValInt{}(VarA:SortInt{}), LblValInt{}(VarB:SortInt{})), LblValInt{}(LblIntAdd{}(VarA:SortInt{}, VarB:SortInt{})))) [owise{}()]

  symbol LblSatSub{}(SortInt{}, SortInt{}, SortVal{}, SortVal{}) : SortVal{} [function{}()]
  axiom{R} \implies{R}(\equals{SortBool{}, R}(LblIntLt{}(LblIntSub{}(VarA:SortInt{}, VarB:SortInt{}), VarLo:SortInt{}), \dv{SortBool{}}("true")), \equals{SortVal{}, R}(LblSatSub{}(VarLo:SortInt{}, VarHi:SortInt{}, LblValInt{}(VarA:SortInt{}), LblValInt{}(VarB:SortInt{})), LblValInt{}(VarLo:SortInt{}))) [priority{}("40")]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblSatSub{}(VarLo:SortInt{}, VarHi:SortInt{}, LblValInt{}(VarA:SortInt{}), LblValInt{}(VarB:SortInt{})), LblValInt{}(LblIntSub{}(VarA:SortInt{}, VarB:SortInt{})))) [owise{}()]

  symbol LblSatMul{}(SortInt{}, SortInt{}, SortVal{}, SortVal{}) : SortVal{} [function{}()]
  axiom{R} \implies{R}(\equals{SortBool{}, R}(LblIntGt{}(LblIntMul{}(VarA:SortInt{}, VarB:SortInt{}), VarHi:SortInt{}), \dv{SortBool{}}("true")), \equals{SortVal{}, R}(LblSatMul{}(VarLo:SortInt{}, VarHi:SortInt{}, LblValInt{}(VarA:SortInt{}), LblValInt{}(VarB:SortInt{})), LblValInt{}(VarHi:SortInt{}))) [priority{}("40")]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblSatMul{}(VarLo:SortInt{}, VarHi:SortInt{}, LblValInt{}(VarA:SortInt{}), LblValInt{}(VarB:SortInt{})), LblValInt{}(LblIntMul{}(VarA:SortInt{}, VarB:SortInt{})))) [owise{}()]

  symbol LblMaskMod{}(SortInt{}, SortVal{}) : SortVal{} [function{}()]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblMaskMod{}(VarM:SortInt{}, LblRefused{}(VarC:SortString{})), LblRefused{}(VarC:SortString{}))) [priority{}("10")]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblMaskMod{}(VarM:SortInt{}, LblValInt{}(VarA:SortInt{})), LblValInt{}(LblIntEmod{}(VarA:SortInt{}, VarM:SortInt{})))) [priority{}("50")]

  symbol LblMaskI64{}(SortVal{}) : SortVal{} [function{}()]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblMaskI64{}(LblRefused{}(VarC:SortString{})), LblRefused{}(VarC:SortString{}))) [priority{}("10")]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblMaskI64{}(LblValInt{}(VarA:SortInt{})), LblValInt{}(LblIntSub{}(LblIntEmod{}(LblIntAdd{}(VarA:SortInt{}, \dv{SortInt{}}("9223372036854775808")), \dv{SortInt{}}("18446744073709551616")), \dv{SortInt{}}("9223372036854775808"))))) [priority{}("50")]

  // Value comparisons, boolean ops, bit ops, string/list/map/set ops
  symbol LblValEq{}(SortVal{}, SortVal{}) : SortVal{} [function{}()]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblValEq{}(LblRefused{}(VarC:SortString{}), VarB:SortVal{}), LblRefused{}(VarC:SortString{}))) [priority{}("10")]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblValEq{}(VarA:SortVal{}, LblRefused{}(VarC:SortString{})), LblRefused{}(VarC:SortString{}))) [priority{}("11")]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblValEq{}(VarA:SortVal{}, VarB:SortVal{}), LblValBool{}(LblKeq{}(VarA:SortVal{}, VarB:SortVal{})))) [priority{}("50")]

  symbol LblValNe{}(SortVal{}, SortVal{}) : SortVal{} [function{}()]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblValNe{}(LblRefused{}(VarC:SortString{}), VarB:SortVal{}), LblRefused{}(VarC:SortString{}))) [priority{}("10")]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblValNe{}(VarA:SortVal{}, LblRefused{}(VarC:SortString{})), LblRefused{}(VarC:SortString{}))) [priority{}("11")]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblValNe{}(VarA:SortVal{}, VarB:SortVal{}), LblValBool{}(LblBoolNot{}(LblKeq{}(VarA:SortVal{}, VarB:SortVal{}))))) [priority{}("50")]

  symbol LblValLt{}(SortVal{}, SortVal{}) : SortVal{} [function{}()]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblValLt{}(LblRefused{}(VarC:SortString{}), VarB:SortVal{}), LblRefused{}(VarC:SortString{}))) [priority{}("10")]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblValLt{}(VarA:SortVal{}, LblRefused{}(VarC:SortString{})), LblRefused{}(VarC:SortString{}))) [priority{}("11")]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblValLt{}(LblValInt{}(VarA:SortInt{}), LblValInt{}(VarB:SortInt{})), LblValBool{}(LblIntLt{}(VarA:SortInt{}, VarB:SortInt{})))) [priority{}("50")]
  symbol LblValLe{}(SortVal{}, SortVal{}) : SortVal{} [function{}()]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblValLe{}(LblRefused{}(VarC:SortString{}), VarB:SortVal{}), LblRefused{}(VarC:SortString{}))) [priority{}("10")]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblValLe{}(VarA:SortVal{}, LblRefused{}(VarC:SortString{})), LblRefused{}(VarC:SortString{}))) [priority{}("11")]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblValLe{}(LblValInt{}(VarA:SortInt{}), LblValInt{}(VarB:SortInt{})), LblValBool{}(LblIntLe{}(VarA:SortInt{}, VarB:SortInt{})))) [priority{}("50")]
  symbol LblValGt{}(SortVal{}, SortVal{}) : SortVal{} [function{}()]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblValGt{}(LblRefused{}(VarC:SortString{}), VarB:SortVal{}), LblRefused{}(VarC:SortString{}))) [priority{}("10")]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblValGt{}(VarA:SortVal{}, LblRefused{}(VarC:SortString{})), LblRefused{}(VarC:SortString{}))) [priority{}("11")]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblValGt{}(LblValInt{}(VarA:SortInt{}), LblValInt{}(VarB:SortInt{})), LblValBool{}(LblIntGt{}(VarA:SortInt{}, VarB:SortInt{})))) [priority{}("50")]
  symbol LblValGe{}(SortVal{}, SortVal{}) : SortVal{} [function{}()]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblValGe{}(LblRefused{}(VarC:SortString{}), VarB:SortVal{}), LblRefused{}(VarC:SortString{}))) [priority{}("10")]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblValGe{}(VarA:SortVal{}, LblRefused{}(VarC:SortString{})), LblRefused{}(VarC:SortString{}))) [priority{}("11")]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblValGe{}(LblValInt{}(VarA:SortInt{}), LblValInt{}(VarB:SortInt{})), LblValBool{}(LblIntGe{}(VarA:SortInt{}, VarB:SortInt{})))) [priority{}("50")]
  symbol LblValNot{}(SortVal{}) : SortVal{} [function{}()]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblValNot{}(LblRefused{}(VarC:SortString{})), LblRefused{}(VarC:SortString{}))) [priority{}("10")]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblValNot{}(LblValBool{}(VarB:SortBool{})), LblValBool{}(LblBoolNot{}(VarB:SortBool{})))) [priority{}("50")]

  symbol LblValBitAnd{}(SortVal{}, SortVal{}) : SortVal{} [function{}()]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblValBitAnd{}(LblValInt{}(VarA:SortInt{}), LblValInt{}(VarB:SortInt{})), LblValInt{}(LblIntAnd{}(VarA:SortInt{}, VarB:SortInt{})))) [priority{}("50")]
  symbol LblValBitOr{}(SortVal{}, SortVal{}) : SortVal{} [function{}()]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblValBitOr{}(LblValInt{}(VarA:SortInt{}), LblValInt{}(VarB:SortInt{})), LblValInt{}(LblIntOr{}(VarA:SortInt{}, VarB:SortInt{})))) [priority{}("50")]
  symbol LblValBitXor{}(SortVal{}, SortVal{}) : SortVal{} [function{}()]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblValBitXor{}(LblValInt{}(VarA:SortInt{}), LblValInt{}(VarB:SortInt{})), LblValInt{}(LblIntXor{}(VarA:SortInt{}, VarB:SortInt{})))) [priority{}("50")]
  symbol LblValShl{}(SortVal{}, SortVal{}) : SortVal{} [function{}()]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblValShl{}(LblValInt{}(VarA:SortInt{}), LblValInt{}(VarB:SortInt{})), LblValInt{}(LblIntShl{}(VarA:SortInt{}, VarB:SortInt{})))) [priority{}("50")]
  symbol LblValShr{}(SortVal{}, SortVal{}) : SortVal{} [function{}()]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblValShr{}(LblValInt{}(VarA:SortInt{}), LblValInt{}(VarB:SortInt{})), LblValInt{}(LblIntShr{}(VarA:SortInt{}, VarB:SortInt{})))) [priority{}("50")]

  symbol LblValShlW{}(SortInt{}, SortInt{}, SortVal{}, SortVal{}) : SortVal{} [function{}()]
  axiom{R} \implies{R}(\equals{SortBool{}, R}(LblIntGe{}(VarB:SortInt{}, \dv{SortInt{}}("256")), \dv{SortBool{}}("true")), \equals{SortVal{}, R}(LblValShlW{}(\dv{SortInt{}}("256"), VarM:SortInt{}, LblValInt{}(VarA:SortInt{}), LblValInt{}(VarB:SortInt{})), LblValInt{}(\dv{SortInt{}}("0")))) [priority{}("35")]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblValShlW{}(\dv{SortInt{}}("256"), VarM:SortInt{}, LblValInt{}(VarA:SortInt{}), LblValInt{}(VarB:SortInt{})), LblValInt{}(LblIntEmod{}(LblIntShl{}(VarA:SortInt{}, VarB:SortInt{}), VarM:SortInt{})))) [priority{}("40")]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblValShlW{}(VarW:SortInt{}, VarM:SortInt{}, LblValInt{}(VarA:SortInt{}), LblValInt{}(VarB:SortInt{})), LblValInt{}(LblIntEmod{}(LblIntShl{}(VarA:SortInt{}, LblIntEmod{}(VarB:SortInt{}, VarW:SortInt{})), VarM:SortInt{})))) [priority{}("50")]

  symbol LblValShrW{}(SortInt{}, SortInt{}, SortVal{}, SortVal{}) : SortVal{} [function{}()]
  axiom{R} \implies{R}(\equals{SortBool{}, R}(LblIntGe{}(VarB:SortInt{}, \dv{SortInt{}}("256")), \dv{SortBool{}}("true")), \equals{SortVal{}, R}(LblValShrW{}(\dv{SortInt{}}("256"), VarM:SortInt{}, LblValInt{}(VarA:SortInt{}), LblValInt{}(VarB:SortInt{})), LblValInt{}(\dv{SortInt{}}("0")))) [priority{}("35")]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblValShrW{}(\dv{SortInt{}}("256"), VarM:SortInt{}, LblValInt{}(VarA:SortInt{}), LblValInt{}(VarB:SortInt{})), LblValInt{}(LblIntEmod{}(LblIntShr{}(VarA:SortInt{}, VarB:SortInt{}), VarM:SortInt{})))) [priority{}("40")]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblValShrW{}(VarW:SortInt{}, VarM:SortInt{}, LblValInt{}(VarA:SortInt{}), LblValInt{}(VarB:SortInt{})), LblValInt{}(LblIntEmod{}(LblIntShr{}(VarA:SortInt{}, LblIntEmod{}(VarB:SortInt{}, VarW:SortInt{})), VarM:SortInt{})))) [priority{}("50")]

  // Concat (`Str`, `Bytes`, or `List`), `List::*`, `Bytes::*`
  symbol LblConcat{}(SortVal{}, SortVal{}) : SortVal{} [function{}()]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblConcat{}(LblValStr{}(VarA:SortString{}), LblValStr{}(VarB:SortString{})), LblValStr{}(LblStrConcat{}(VarA:SortString{}, VarB:SortString{})))) [priority{}("40")]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblConcat{}(LblBytes{}(VarA:SortVal{}), LblBytes{}(VarB:SortVal{})), LblBytes{}(LblConcat{}(VarA:SortVal{}, VarB:SortVal{})))) [priority{}("42")]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblConcat{}(LblListNil{}(), VarB:SortVal{}), VarB:SortVal{})) [priority{}("45")]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblConcat{}(LblListCons{}(VarH:SortVal{}, VarT:SortVal{}), VarB:SortVal{}), LblListCons{}(VarH:SortVal{}, LblConcat{}(VarT:SortVal{}, VarB:SortVal{})))) [priority{}("50")]

  // `Str::*`, `Int/U*::to_str`, `U256::{to_hex,from_hex}` stdlib helpers
  symbol LblStrValLen{}(SortVal{}) : SortVal{} [function{}()]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblStrValLen{}(LblValStr{}(VarS:SortString{})), LblValInt{}(LblStrLen{}(VarS:SortString{})))) [priority{}("50")]

  symbol LblStrStartsWith{}(SortVal{}, SortVal{}) : SortVal{} [function{}()]
  axiom{R} \implies{R}(\equals{SortBool{}, R}(LblIntGe{}(LblStrLen{}(VarA:SortString{}), LblStrLen{}(VarB:SortString{})), \dv{SortBool{}}("true")), \equals{SortVal{}, R}(LblStrStartsWith{}(LblValStr{}(VarA:SortString{}), LblValStr{}(VarB:SortString{})), LblValBool{}(LblStrEq{}(LblStrSubstr{}(VarA:SortString{}, \dv{SortInt{}}("0"), LblStrLen{}(VarB:SortString{})), VarB:SortString{})))) [priority{}("40")]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblStrStartsWith{}(LblValStr{}(VarA:SortString{}), LblValStr{}(VarB:SortString{})), LblValBool{}(\dv{SortBool{}}("false")))) [owise{}()]

  symbol LblStrEndsWith{}(SortVal{}, SortVal{}) : SortVal{} [function{}()]
  axiom{R} \implies{R}(\equals{SortBool{}, R}(LblIntGe{}(LblStrLen{}(VarA:SortString{}), LblStrLen{}(VarB:SortString{})), \dv{SortBool{}}("true")), \equals{SortVal{}, R}(LblStrEndsWith{}(LblValStr{}(VarA:SortString{}), LblValStr{}(VarB:SortString{})), LblValBool{}(LblStrEq{}(LblStrSubstr{}(VarA:SortString{}, LblIntSub{}(LblStrLen{}(VarA:SortString{}), LblStrLen{}(VarB:SortString{})), LblStrLen{}(VarA:SortString{})), VarB:SortString{})))) [priority{}("40")]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblStrEndsWith{}(LblValStr{}(VarA:SortString{}), LblValStr{}(VarB:SortString{})), LblValBool{}(\dv{SortBool{}}("false")))) [owise{}()]

  symbol LblStrStripPrefix{}(SortVal{}, SortVal{}) : SortVal{} [function{}()]
  axiom{R} \implies{R}(\equals{SortBool{}, R}(LblBoolAnd{}(LblIntGe{}(LblStrLen{}(VarA:SortString{}), LblStrLen{}(VarB:SortString{})), LblStrEq{}(LblStrSubstr{}(VarA:SortString{}, \dv{SortInt{}}("0"), LblStrLen{}(VarB:SortString{})), VarB:SortString{})), \dv{SortBool{}}("true")), \equals{SortVal{}, R}(LblStrStripPrefix{}(LblValStr{}(VarA:SortString{}), LblValStr{}(VarB:SortString{})), LblOptSome{}(LblValStr{}(LblStrSubstr{}(VarA:SortString{}, LblStrLen{}(VarB:SortString{}), LblStrLen{}(VarA:SortString{})))))) [priority{}("40")]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblStrStripPrefix{}(LblValStr{}(VarA:SortString{}), LblValStr{}(VarB:SortString{})), LblOptNone{}())) [owise{}()]

  symbol LblStrStripSuffix{}(SortVal{}, SortVal{}) : SortVal{} [function{}()]
  axiom{R} \implies{R}(\equals{SortBool{}, R}(LblBoolAnd{}(LblIntGe{}(LblStrLen{}(VarA:SortString{}), LblStrLen{}(VarB:SortString{})), LblStrEq{}(LblStrSubstr{}(VarA:SortString{}, LblIntSub{}(LblStrLen{}(VarA:SortString{}), LblStrLen{}(VarB:SortString{})), LblStrLen{}(VarA:SortString{})), VarB:SortString{})), \dv{SortBool{}}("true")), \equals{SortVal{}, R}(LblStrStripSuffix{}(LblValStr{}(VarA:SortString{}), LblValStr{}(VarB:SortString{})), LblOptSome{}(LblValStr{}(LblStrSubstr{}(VarA:SortString{}, \dv{SortInt{}}("0"), LblIntSub{}(LblStrLen{}(VarA:SortString{}), LblStrLen{}(VarB:SortString{}))))))) [priority{}("40")]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblStrStripSuffix{}(LblValStr{}(VarA:SortString{}), LblValStr{}(VarB:SortString{})), LblOptNone{}())) [owise{}()]

  symbol LblStrSlice{}(SortVal{}, SortVal{}, SortVal{}) : SortVal{} [function{}()]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblStrSlice{}(LblValStr{}(VarS:SortString{}), LblValInt{}(VarA:SortInt{}), LblValInt{}(VarB:SortInt{})), LblValStr{}(LblStrSubstr{}(VarS:SortString{}, VarA:SortInt{}, VarB:SortInt{})))) [priority{}("50")]

  symbol LblStrByteAt{}(SortVal{}, SortVal{}) : SortVal{} [function{}()]
  axiom{R} \implies{R}(\equals{SortBool{}, R}(LblBoolAnd{}(LblIntGe{}(VarI:SortInt{}, \dv{SortInt{}}("0")), LblIntLt{}(VarI:SortInt{}, LblStrLen{}(VarS:SortString{}))), \dv{SortBool{}}("true")), \equals{SortVal{}, R}(LblStrByteAt{}(LblValStr{}(VarS:SortString{}), LblValInt{}(VarI:SortInt{})), LblOptSome{}(LblValInt{}(LblStrOrd{}(LblStrSubstr{}(VarS:SortString{}, VarI:SortInt{}, LblIntAdd{}(VarI:SortInt{}, \dv{SortInt{}}("1")))))))) [priority{}("40")]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblStrByteAt{}(LblValStr{}(VarS:SortString{}), LblValInt{}(VarI:SortInt{})), LblOptNone{}())) [owise{}()]

  symbol LblStrStripQuotes{}(SortString{}) : SortString{} [function{}()]
  axiom{R} \implies{R}(\equals{SortBool{}, R}(LblBoolAnd{}(LblIntGe{}(LblStrLen{}(VarS:SortString{}), \dv{SortInt{}}("2")), LblBoolAnd{}(LblStrEq{}(LblStrSubstr{}(VarS:SortString{}, \dv{SortInt{}}("0"), \dv{SortInt{}}("1")), LblStrChr{}(\dv{SortInt{}}("34"))), LblStrEq{}(LblStrSubstr{}(VarS:SortString{}, LblIntSub{}(LblStrLen{}(VarS:SortString{}), \dv{SortInt{}}("1")), LblStrLen{}(VarS:SortString{})), LblStrChr{}(\dv{SortInt{}}("34"))))), \dv{SortBool{}}("true")), \equals{SortString{}, R}(LblStrStripQuotes{}(VarS:SortString{}), LblStrSubstr{}(VarS:SortString{}, \dv{SortInt{}}("1"), LblIntSub{}(LblStrLen{}(VarS:SortString{}), \dv{SortInt{}}("1"))))) [priority{}("40")]
  axiom{R} \implies{R}(\top{R}(), \equals{SortString{}, R}(LblStrStripQuotes{}(VarS:SortString{}), VarS:SortString{})) [owise{}()]

  symbol LblStrUnescapeEsc{}(SortString{}) : SortString{} [function{}()]
  axiom{R} \implies{R}(\top{R}(), \equals{SortString{}, R}(LblStrUnescapeEsc{}(\dv{SortString{}}("n")), LblStrChr{}(\dv{SortInt{}}("10")))) [priority{}("40")]
  axiom{R} \implies{R}(\top{R}(), \equals{SortString{}, R}(LblStrUnescapeEsc{}(\dv{SortString{}}("r")), LblStrChr{}(\dv{SortInt{}}("13")))) [priority{}("41")]
  axiom{R} \implies{R}(\top{R}(), \equals{SortString{}, R}(LblStrUnescapeEsc{}(\dv{SortString{}}("t")), LblStrChr{}(\dv{SortInt{}}("9")))) [priority{}("42")]
  axiom{R} \implies{R}(\equals{SortBool{}, R}(LblStrEq{}(VarC:SortString{}, LblStrChr{}(\dv{SortInt{}}("92"))), \dv{SortBool{}}("true")), \equals{SortString{}, R}(LblStrUnescapeEsc{}(VarC:SortString{}), LblStrChr{}(\dv{SortInt{}}("92")))) [priority{}("43")]
  axiom{R} \implies{R}(\equals{SortBool{}, R}(LblStrEq{}(VarC:SortString{}, LblStrChr{}(\dv{SortInt{}}("34"))), \dv{SortBool{}}("true")), \equals{SortString{}, R}(LblStrUnescapeEsc{}(VarC:SortString{}), LblStrChr{}(\dv{SortInt{}}("34")))) [priority{}("44")]
  axiom{R} \implies{R}(\top{R}(), \equals{SortString{}, R}(LblStrUnescapeEsc{}(VarC:SortString{}), LblStrConcat{}(LblStrChr{}(\dv{SortInt{}}("92")), VarC:SortString{}))) [owise{}()]

  symbol LblStrUnescapeScan{}(SortString{}, SortInt{}, SortInt{}) : SortString{} [function{}()]
  axiom{R} \implies{R}(\equals{SortBool{}, R}(LblIntGe{}(VarI:SortInt{}, VarN:SortInt{}), \dv{SortBool{}}("true")), \equals{SortString{}, R}(LblStrUnescapeScan{}(VarS:SortString{}, VarI:SortInt{}, VarN:SortInt{}), \dv{SortString{}}(""))) [priority{}("40")]
  axiom{R} \implies{R}(\equals{SortBool{}, R}(LblBoolAnd{}(LblStrEq{}(LblStrSubstr{}(VarS:SortString{}, VarI:SortInt{}, LblIntAdd{}(VarI:SortInt{}, \dv{SortInt{}}("1"))), LblStrChr{}(\dv{SortInt{}}("92"))), LblIntLt{}(LblIntAdd{}(VarI:SortInt{}, \dv{SortInt{}}("1")), VarN:SortInt{})), \dv{SortBool{}}("true")), \equals{SortString{}, R}(LblStrUnescapeScan{}(VarS:SortString{}, VarI:SortInt{}, VarN:SortInt{}), LblStrConcat{}(LblStrUnescapeEsc{}(LblStrSubstr{}(VarS:SortString{}, LblIntAdd{}(VarI:SortInt{}, \dv{SortInt{}}("1")), LblIntAdd{}(VarI:SortInt{}, \dv{SortInt{}}("2")))), LblStrUnescapeScan{}(VarS:SortString{}, LblIntAdd{}(VarI:SortInt{}, \dv{SortInt{}}("2")), VarN:SortInt{})))) [priority{}("42")]
  axiom{R} \implies{R}(\top{R}(), \equals{SortString{}, R}(LblStrUnescapeScan{}(VarS:SortString{}, VarI:SortInt{}, VarN:SortInt{}), LblStrConcat{}(LblStrSubstr{}(VarS:SortString{}, VarI:SortInt{}, LblIntAdd{}(VarI:SortInt{}, \dv{SortInt{}}("1"))), LblStrUnescapeScan{}(VarS:SortString{}, LblIntAdd{}(VarI:SortInt{}, \dv{SortInt{}}("1")), VarN:SortInt{})))) [owise{}()]

  symbol LblStrUnescapeLit{}(SortVal{}) : SortVal{} [function{}()]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblStrUnescapeLit{}(LblValStr{}(VarS:SortString{})), LblValStr{}(LblStrUnescapeScan{}(LblStrStripQuotes{}(VarS:SortString{}), \dv{SortInt{}}("0"), LblStrLen{}(LblStrStripQuotes{}(VarS:SortString{})))))) [priority{}("50")]

  symbol LblIntValToStr{}(SortVal{}) : SortVal{} [function{}()]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblIntValToStr{}(LblValInt{}(VarN:SortInt{})), LblValStr{}(LblIntToStr{}(VarN:SortInt{})))) [priority{}("50")]

  symbol LblPadHex64{}(SortString{}) : SortString{} [function{}()]
  axiom{R} \implies{R}(\top{R}(), \equals{SortString{}, R}(LblPadHex64{}(VarRaw:SortString{}), LblStrSubstr{}(LblStrConcat{}(\dv{SortString{}}("0000000000000000000000000000000000000000000000000000000000000000"), VarRaw:SortString{}), LblStrLen{}(VarRaw:SortString{}), LblIntAdd{}(LblStrLen{}(VarRaw:SortString{}), \dv{SortInt{}}("64"))))) [priority{}("50")]

  symbol LblU256ToHex{}(SortVal{}) : SortVal{} [function{}()]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblU256ToHex{}(LblValInt{}(VarN:SortInt{})), LblValStr{}(LblPadHex64{}(LblBaseToStr{}(LblIntEmod{}(VarN:SortInt{}, \dv{SortInt{}}("115792089237316195423570985008687907853269984665640564039457584007913129639936")), \dv{SortInt{}}("16")))))) [priority{}("50")]

  symbol LblIsStrictHexOrd{}(SortInt{}) : SortBool{} [function{}()]
  axiom{R} \implies{R}(\top{R}(), \equals{SortBool{}, R}(LblIsStrictHexOrd{}(VarC:SortInt{}), LblBoolOr{}(LblBoolAnd{}(LblIntGe{}(VarC:SortInt{}, \dv{SortInt{}}("48")), LblIntLe{}(VarC:SortInt{}, \dv{SortInt{}}("57"))), LblBoolOr{}(LblBoolAnd{}(LblIntGe{}(VarC:SortInt{}, \dv{SortInt{}}("65")), LblIntLe{}(VarC:SortInt{}, \dv{SortInt{}}("70"))), LblBoolAnd{}(LblIntGe{}(VarC:SortInt{}, \dv{SortInt{}}("97")), LblIntLe{}(VarC:SortInt{}, \dv{SortInt{}}("102"))))))) [priority{}("50")]

  symbol LblAllStrictHex{}(SortString{}, SortInt{}, SortInt{}) : SortBool{} [function{}()]
  axiom{R} \implies{R}(\equals{SortBool{}, R}(LblIntGe{}(VarI:SortInt{}, VarN:SortInt{}), \dv{SortBool{}}("true")), \equals{SortBool{}, R}(LblAllStrictHex{}(VarS:SortString{}, VarI:SortInt{}, VarN:SortInt{}), \dv{SortBool{}}("true"))) [priority{}("40")]
  axiom{R} \implies{R}(\equals{SortBool{}, R}(LblIsStrictHexOrd{}(LblStrOrd{}(LblStrSubstr{}(VarS:SortString{}, VarI:SortInt{}, LblIntAdd{}(VarI:SortInt{}, \dv{SortInt{}}("1"))))), \dv{SortBool{}}("true")), \equals{SortBool{}, R}(LblAllStrictHex{}(VarS:SortString{}, VarI:SortInt{}, VarN:SortInt{}), LblAllStrictHex{}(VarS:SortString{}, LblIntAdd{}(VarI:SortInt{}, \dv{SortInt{}}("1")), VarN:SortInt{}))) [priority{}("45")]
  axiom{R} \implies{R}(\top{R}(), \equals{SortBool{}, R}(LblAllStrictHex{}(VarS:SortString{}, VarI:SortInt{}, VarN:SortInt{}), \dv{SortBool{}}("false"))) [owise{}()]

  symbol LblU256FromHexStrip{}(SortString{}) : SortString{} [function{}()]
  axiom{R} \implies{R}(\equals{SortBool{}, R}(LblBoolAnd{}(LblIntGe{}(LblStrLen{}(VarS:SortString{}), \dv{SortInt{}}("2")), LblBoolOr{}(LblStrEq{}(LblStrSubstr{}(VarS:SortString{}, \dv{SortInt{}}("0"), \dv{SortInt{}}("2")), \dv{SortString{}}("0x")), LblStrEq{}(LblStrSubstr{}(VarS:SortString{}, \dv{SortInt{}}("0"), \dv{SortInt{}}("2")), \dv{SortString{}}("0X")))), \dv{SortBool{}}("true")), \equals{SortString{}, R}(LblU256FromHexStrip{}(VarS:SortString{}), LblStrSubstr{}(VarS:SortString{}, \dv{SortInt{}}("2"), LblStrLen{}(VarS:SortString{})))) [priority{}("40")]
  axiom{R} \implies{R}(\top{R}(), \equals{SortString{}, R}(LblU256FromHexStrip{}(VarS:SortString{}), VarS:SortString{})) [owise{}()]

  symbol LblU256FromHexBound{}(SortInt{}) : SortVal{} [function{}()]
  axiom{R} \implies{R}(\equals{SortBool{}, R}(LblIntLe{}(VarN:SortInt{}, \dv{SortInt{}}("115792089237316195423570985008687907853269984665640564039457584007913129639935")), \dv{SortBool{}}("true")), \equals{SortVal{}, R}(LblU256FromHexBound{}(VarN:SortInt{}), LblOptSome{}(LblValInt{}(VarN:SortInt{})))) [priority{}("40")]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblU256FromHexBound{}(VarN:SortInt{}), LblOptNone{}())) [owise{}()]

  symbol LblU256FromHexCheck{}(SortString{}) : SortVal{} [function{}()]
  axiom{R} \implies{R}(\equals{SortBool{}, R}(LblBoolAnd{}(LblIntGt{}(LblStrLen{}(VarS:SortString{}), \dv{SortInt{}}("0")), LblAllStrictHex{}(VarS:SortString{}, \dv{SortInt{}}("0"), LblStrLen{}(VarS:SortString{}))), \dv{SortBool{}}("true")), \equals{SortVal{}, R}(LblU256FromHexCheck{}(VarS:SortString{}), LblU256FromHexBound{}(LblStrToBase{}(VarS:SortString{}, \dv{SortInt{}}("16"))))) [priority{}("40")]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblU256FromHexCheck{}(VarS:SortString{}), LblOptNone{}())) [owise{}()]

  symbol LblU256FromHex{}(SortVal{}) : SortVal{} [function{}()]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblU256FromHex{}(LblValStr{}(VarS:SortString{})), LblU256FromHexCheck{}(LblStrReplaceAll{}(LblU256FromHexStrip{}(VarS:SortString{}), \dv{SortString{}}("_"), \dv{SortString{}}(""))))) [priority{}("50")]

  symbol LblListGet{}(SortVal{}, SortVal{}) : SortVal{} [function{}()]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblListGet{}(LblListNil{}(), VarI:SortVal{}), LblOptNone{}())) [priority{}("40")]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblListGet{}(LblListCons{}(VarH:SortVal{}, VarT:SortVal{}), LblValInt{}(\dv{SortInt{}}("0"))), LblOptSome{}(VarH:SortVal{}))) [priority{}("42")]
  axiom{R} \implies{R}(\equals{SortBool{}, R}(LblIntGt{}(VarI:SortInt{}, \dv{SortInt{}}("0")), \dv{SortBool{}}("true")), \equals{SortVal{}, R}(LblListGet{}(LblListCons{}(VarH:SortVal{}, VarT:SortVal{}), LblValInt{}(VarI:SortInt{})), LblListGet{}(VarT:SortVal{}, LblValInt{}(LblIntSub{}(VarI:SortInt{}, \dv{SortInt{}}("1")))))) [priority{}("45")]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblListGet{}(VarL:SortVal{}, VarI:SortVal{}), LblOptNone{}())) [owise{}()]

  symbol LblListGetOr{}(SortVal{}, SortVal{}, SortVal{}) : SortVal{} [function{}()]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblListGetOr{}(LblListNil{}(), VarI:SortVal{}, VarD:SortVal{}), VarD:SortVal{})) [priority{}("40")]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblListGetOr{}(LblListCons{}(VarH:SortVal{}, VarT:SortVal{}), LblValInt{}(\dv{SortInt{}}("0")), VarD:SortVal{}), VarH:SortVal{})) [priority{}("42")]
  axiom{R} \implies{R}(\equals{SortBool{}, R}(LblIntGt{}(VarI:SortInt{}, \dv{SortInt{}}("0")), \dv{SortBool{}}("true")), \equals{SortVal{}, R}(LblListGetOr{}(LblListCons{}(VarH:SortVal{}, VarT:SortVal{}), LblValInt{}(VarI:SortInt{}), VarD:SortVal{}), LblListGetOr{}(VarT:SortVal{}, LblValInt{}(LblIntSub{}(VarI:SortInt{}, \dv{SortInt{}}("1"))), VarD:SortVal{}))) [priority{}("45")]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblListGetOr{}(VarL:SortVal{}, VarI:SortVal{}, VarD:SortVal{}), VarD:SortVal{})) [owise{}()]

  symbol LblListSet{}(SortVal{}, SortVal{}, SortVal{}) : SortVal{} [function{}()]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblListSet{}(LblListNil{}(), VarI:SortVal{}, VarV:SortVal{}), LblListNil{}())) [priority{}("40")]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblListSet{}(LblListCons{}(VarH:SortVal{}, VarT:SortVal{}), LblValInt{}(\dv{SortInt{}}("0")), VarV:SortVal{}), LblListCons{}(VarV:SortVal{}, VarT:SortVal{}))) [priority{}("42")]
  axiom{R} \implies{R}(\equals{SortBool{}, R}(LblIntGt{}(VarI:SortInt{}, \dv{SortInt{}}("0")), \dv{SortBool{}}("true")), \equals{SortVal{}, R}(LblListSet{}(LblListCons{}(VarH:SortVal{}, VarT:SortVal{}), LblValInt{}(VarI:SortInt{}), VarV:SortVal{}), LblListCons{}(VarH:SortVal{}, LblListSet{}(VarT:SortVal{}, LblValInt{}(LblIntSub{}(VarI:SortInt{}, \dv{SortInt{}}("1"))), VarV:SortVal{})))) [priority{}("45")]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblListSet{}(VarL:SortVal{}, VarI:SortVal{}, VarV:SortVal{}), VarL:SortVal{})) [owise{}()]

  symbol LblListTake{}(SortVal{}, SortVal{}) : SortVal{} [function{}()]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblListTake{}(LblListNil{}(), VarN:SortVal{}), LblListNil{}())) [priority{}("40")]
  axiom{R} \implies{R}(\equals{SortBool{}, R}(LblIntLe{}(VarN:SortInt{}, \dv{SortInt{}}("0")), \dv{SortBool{}}("true")), \equals{SortVal{}, R}(LblListTake{}(VarL:SortVal{}, LblValInt{}(VarN:SortInt{})), LblListNil{}())) [priority{}("42")]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblListTake{}(LblListCons{}(VarH:SortVal{}, VarT:SortVal{}), LblValInt{}(VarN:SortInt{})), LblListCons{}(VarH:SortVal{}, LblListTake{}(VarT:SortVal{}, LblValInt{}(LblIntSub{}(VarN:SortInt{}, \dv{SortInt{}}("1"))))))) [priority{}("50")]

  symbol LblListDrop{}(SortVal{}, SortVal{}) : SortVal{} [function{}()]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblListDrop{}(LblListNil{}(), VarN:SortVal{}), LblListNil{}())) [priority{}("40")]
  axiom{R} \implies{R}(\equals{SortBool{}, R}(LblIntLe{}(VarN:SortInt{}, \dv{SortInt{}}("0")), \dv{SortBool{}}("true")), \equals{SortVal{}, R}(LblListDrop{}(VarL:SortVal{}, LblValInt{}(VarN:SortInt{})), VarL:SortVal{})) [priority{}("42")]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblListDrop{}(LblListCons{}(VarH:SortVal{}, VarT:SortVal{}), LblValInt{}(VarN:SortInt{})), LblListDrop{}(VarT:SortVal{}, LblValInt{}(LblIntSub{}(VarN:SortInt{}, \dv{SortInt{}}("1")))))) [priority{}("50")]

  symbol LblListRevAcc{}(SortVal{}, SortVal{}) : SortVal{} [function{}()]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblListRevAcc{}(LblListNil{}(), VarAcc:SortVal{}), VarAcc:SortVal{})) [priority{}("40")]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblListRevAcc{}(LblListCons{}(VarH:SortVal{}, VarT:SortVal{}), VarAcc:SortVal{}), LblListRevAcc{}(VarT:SortVal{}, LblListCons{}(VarH:SortVal{}, VarAcc:SortVal{})))) [priority{}("50")]
  symbol LblListReverse{}(SortVal{}) : SortVal{} [function{}()]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblListReverse{}(VarL:SortVal{}), LblListRevAcc{}(VarL:SortVal{}, LblListNil{}()))) [priority{}("50")]

  // Bytes helpers
  symbol LblBytesZerosList{}(SortInt{}) : SortVal{} [function{}()]
  axiom{R} \implies{R}(\equals{SortBool{}, R}(LblIntLe{}(VarN:SortInt{}, \dv{SortInt{}}("0")), \dv{SortBool{}}("true")), \equals{SortVal{}, R}(LblBytesZerosList{}(VarN:SortInt{}), LblListNil{}())) [priority{}("40")]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblBytesZerosList{}(VarN:SortInt{}), LblListCons{}(LblValInt{}(\dv{SortInt{}}("0")), LblBytesZerosList{}(LblIntSub{}(VarN:SortInt{}, \dv{SortInt{}}("1")))))) [priority{}("50")]
  symbol LblBytesZeros{}(SortVal{}) : SortVal{} [function{}()]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblBytesZeros{}(LblValInt{}(VarN:SortInt{})), LblBytes{}(LblBytesZerosList{}(VarN:SortInt{})))) [priority{}("50")]

  symbol LblBytesLen{}(SortVal{}) : SortVal{} [function{}()]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblBytesLen{}(LblBytes{}(VarXs:SortVal{})), LblListLen{}(VarXs:SortVal{}))) [priority{}("50")]
  symbol LblBytesGet{}(SortVal{}, SortVal{}) : SortVal{} [function{}()]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblBytesGet{}(LblBytes{}(VarXs:SortVal{}), VarI:SortVal{}), LblListGet{}(VarXs:SortVal{}, VarI:SortVal{}))) [priority{}("50")]
  symbol LblBytesGetOr{}(SortVal{}, SortVal{}, SortVal{}) : SortVal{} [function{}()]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblBytesGetOr{}(LblBytes{}(VarXs:SortVal{}), VarI:SortVal{}, VarD:SortVal{}), LblListGetOr{}(VarXs:SortVal{}, VarI:SortVal{}, VarD:SortVal{}))) [priority{}("50")]
  symbol LblBytesSlice{}(SortVal{}, SortVal{}, SortVal{}) : SortVal{} [function{}()]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblBytesSlice{}(LblBytes{}(VarXs:SortVal{}), VarOff:SortVal{}, VarLen:SortVal{}), LblBytes{}(LblListTake{}(LblListDrop{}(VarXs:SortVal{}, VarOff:SortVal{}), VarLen:SortVal{})))) [priority{}("50")]
  symbol LblBytesToU256Acc{}(SortVal{}, SortInt{}) : SortVal{} [function{}()]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblBytesToU256Acc{}(LblListNil{}(), VarAcc:SortInt{}), LblValInt{}(LblIntEmod{}(VarAcc:SortInt{}, \dv{SortInt{}}("115792089237316195423570985008687907853269984665640564039457584007913129639936"))))) [priority{}("40")]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblBytesToU256Acc{}(LblListCons{}(LblValInt{}(VarB:SortInt{}), VarT:SortVal{}), VarAcc:SortInt{}), LblBytesToU256Acc{}(VarT:SortVal{}, LblIntAdd{}(LblIntMul{}(VarAcc:SortInt{}, \dv{SortInt{}}("256")), LblIntEmod{}(VarB:SortInt{}, \dv{SortInt{}}("256")))))) [priority{}("50")]
  symbol LblBytesToU256Be{}(SortVal{}) : SortVal{} [function{}()]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblBytesToU256Be{}(LblBytes{}(VarXs:SortVal{})), LblBytesToU256Acc{}(VarXs:SortVal{}, \dv{SortInt{}}("0")))) [priority{}("50")]

  symbol LblU256ToBeAcc{}(SortInt{}, SortInt{}, SortVal{}) : SortVal{} [function{}()]
  axiom{R} \implies{R}(\equals{SortBool{}, R}(LblIntLe{}(VarRem:SortInt{}, \dv{SortInt{}}("0")), \dv{SortBool{}}("true")), \equals{SortVal{}, R}(LblU256ToBeAcc{}(VarW:SortInt{}, VarRem:SortInt{}, VarAcc:SortVal{}), LblBytes{}(VarAcc:SortVal{}))) [priority{}("40")]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblU256ToBeAcc{}(VarW:SortInt{}, VarRem:SortInt{}, VarAcc:SortVal{}), LblU256ToBeAcc{}(LblIntDiv{}(VarW:SortInt{}, \dv{SortInt{}}("256")), LblIntSub{}(VarRem:SortInt{}, \dv{SortInt{}}("1")), LblListCons{}(LblValInt{}(LblIntEmod{}(VarW:SortInt{}, \dv{SortInt{}}("256"))), VarAcc:SortVal{})))) [priority{}("50")]
  symbol LblBytesFromU256Be{}(SortVal{}) : SortVal{} [function{}()]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblBytesFromU256Be{}(LblValInt{}(VarW:SortInt{})), LblU256ToBeAcc{}(LblIntEmod{}(VarW:SortInt{}, \dv{SortInt{}}("115792089237316195423570985008687907853269984665640564039457584007913129639936")), \dv{SortInt{}}("32"), LblListNil{}()))) [priority{}("50")]

  symbol LblListPush{}(SortVal{}, SortVal{}) : SortVal{} [function{}()]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblListPush{}(LblListNil{}(), VarX:SortVal{}), LblListCons{}(VarX:SortVal{}, LblListNil{}()))) [priority{}("40")]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblListPush{}(LblListCons{}(VarH:SortVal{}, VarT:SortVal{}), VarX:SortVal{}), LblListCons{}(VarH:SortVal{}, LblListPush{}(VarT:SortVal{}, VarX:SortVal{})))) [priority{}("50")]

  symbol LblListLenInt{}(SortVal{}) : SortInt{} [function{}()]
  axiom{R} \implies{R}(\top{R}(), \equals{SortInt{}, R}(LblListLenInt{}(LblListNil{}()), \dv{SortInt{}}("0"))) [priority{}("40")]
  axiom{R} \implies{R}(\top{R}(), \equals{SortInt{}, R}(LblListLenInt{}(LblListCons{}(VarH:SortVal{}, VarT:SortVal{})), LblIntAdd{}(\dv{SortInt{}}("1"), LblListLenInt{}(VarT:SortVal{})))) [priority{}("50")]

  symbol LblListLen{}(SortVal{}) : SortVal{} [function{}()]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblListLen{}(VarL:SortVal{}), LblValInt{}(LblListLenInt{}(VarL:SortVal{})))) [priority{}("50")]

  symbol LblListLast{}(SortVal{}) : SortVal{} [function{}()]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblListLast{}(LblRefused{}(VarC:SortString{})), LblRefused{}(VarC:SortString{}))) [priority{}("10")]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblListLast{}(LblListCons{}(VarX:SortVal{}, LblListNil{}())), VarX:SortVal{})) [priority{}("40")]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblListLast{}(LblListCons{}(VarH:SortVal{}, VarT:SortVal{})), LblListLast{}(VarT:SortVal{}))) [priority{}("50")]

  symbol LblListFirst{}(SortVal{}) : SortVal{} [function{}()]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblListFirst{}(LblRefused{}(VarC:SortString{})), LblRefused{}(VarC:SortString{}))) [priority{}("10")]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblListFirst{}(LblListCons{}(VarH:SortVal{}, VarT:SortVal{})), VarH:SortVal{})) [priority{}("40")]

  symbol LblListInit{}(SortVal{}) : SortVal{} [function{}()]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblListInit{}(LblListNil{}()), LblListNil{}())) [priority{}("40")]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblListInit{}(LblListCons{}(VarX:SortVal{}, LblListNil{}())), LblListNil{}())) [priority{}("45")]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblListInit{}(LblListCons{}(VarH:SortVal{}, VarT:SortVal{})), LblListCons{}(VarH:SortVal{}, LblListInit{}(VarT:SortVal{})))) [priority{}("50")]

  symbol LblListTail{}(SortVal{}) : SortVal{} [function{}()]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblListTail{}(LblListNil{}()), LblListNil{}())) [priority{}("40")]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblListTail{}(LblListCons{}(VarH:SortVal{}, VarT:SortVal{})), VarT:SortVal{})) [priority{}("50")]

  symbol LblListHead{}(SortVal{}) : SortVal{} [function{}()]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblListHead{}(LblListNil{}()), LblOptNone{}())) [priority{}("40")]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblListHead{}(LblListCons{}(VarH:SortVal{}, VarT:SortVal{})), LblOptSome{}(VarH:SortVal{}))) [priority{}("50")]

  symbol LblListIsEmpty{}(SortVal{}) : SortVal{} [function{}()]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblListIsEmpty{}(LblListNil{}()), LblValBool{}(\dv{SortBool{}}("true")))) [priority{}("40")]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblListIsEmpty{}(LblListCons{}(VarH:SortVal{}, VarT:SortVal{})), LblValBool{}(\dv{SortBool{}}("false")))) [priority{}("50")]

  // Canonical key ordering helper for sorted `Map`
  symbol LblKlt{}(SortVal{}, SortVal{}) : SortBool{} [function{}()]
  axiom{R} \implies{R}(\top{R}(), \equals{SortBool{}, R}(LblKlt{}(LblValInt{}(VarA:SortInt{}), LblValInt{}(VarB:SortInt{})), LblIntLt{}(VarA:SortInt{}, VarB:SortInt{}))) [priority{}("40")]
  axiom{R} \implies{R}(\top{R}(), \equals{SortBool{}, R}(LblKlt{}(LblValStr{}(VarA:SortString{}), LblValStr{}(VarB:SortString{})), LblStrLt{}(VarA:SortString{}, VarB:SortString{}))) [priority{}("42")]
  axiom{R} \implies{R}(\top{R}(), \equals{SortBool{}, R}(LblKlt{}(LblValBool{}(\dv{SortBool{}}("false")), LblValBool{}(\dv{SortBool{}}("true"))), \dv{SortBool{}}("true"))) [priority{}("44")]
  axiom{R} \implies{R}(\top{R}(), \equals{SortBool{}, R}(LblKlt{}(VarA:SortVal{}, VarB:SortVal{}), \dv{SortBool{}}("false"))) [owise{}()]

  // Pure functional Map & Set operations (sorted ascending by key)
  symbol LblMapInsert{}(SortVal{}, SortVal{}, SortVal{}) : SortVal{} [function{}()]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblMapInsert{}(LblMapEmpty{}(), VarK:SortVal{}, VarV:SortVal{}), LblMapEntry{}(VarK:SortVal{}, VarV:SortVal{}, LblMapEmpty{}()))) [priority{}("40")]
  axiom{R} \implies{R}(\equals{SortBool{}, R}(LblKeq{}(VarK1:SortVal{}, VarK2:SortVal{}), \dv{SortBool{}}("true")), \equals{SortVal{}, R}(LblMapInsert{}(LblMapEntry{}(VarK1:SortVal{}, VarV1:SortVal{}, VarRest:SortVal{}), VarK2:SortVal{}, VarV2:SortVal{}), LblMapEntry{}(VarK2:SortVal{}, VarV2:SortVal{}, VarRest:SortVal{}))) [priority{}("45")]
  axiom{R} \implies{R}(\equals{SortBool{}, R}(LblKlt{}(VarK2:SortVal{}, VarK1:SortVal{}), \dv{SortBool{}}("true")), \equals{SortVal{}, R}(LblMapInsert{}(LblMapEntry{}(VarK1:SortVal{}, VarV1:SortVal{}, VarRest:SortVal{}), VarK2:SortVal{}, VarV2:SortVal{}), LblMapEntry{}(VarK2:SortVal{}, VarV2:SortVal{}, LblMapEntry{}(VarK1:SortVal{}, VarV1:SortVal{}, VarRest:SortVal{})))) [priority{}("47")]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblMapInsert{}(LblMapEntry{}(VarK1:SortVal{}, VarV1:SortVal{}, VarRest:SortVal{}), VarK2:SortVal{}, VarV2:SortVal{}), LblMapEntry{}(VarK1:SortVal{}, VarV1:SortVal{}, LblMapInsert{}(VarRest:SortVal{}, VarK2:SortVal{}, VarV2:SortVal{})))) [owise{}()]

  symbol LblMapEntries{}(SortVal{}) : SortVal{} [function{}()]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblMapEntries{}(LblMapEmpty{}()), LblListNil{}())) [priority{}("40")]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblMapEntries{}(LblMapEntry{}(VarK:SortVal{}, VarV:SortVal{}, VarRest:SortVal{})), LblListCons{}(LblTuple{}(VarK:SortVal{}, VarV:SortVal{}), LblMapEntries{}(VarRest:SortVal{})))) [priority{}("50")]

  symbol LblMapGet{}(SortVal{}, SortVal{}) : SortVal{} [function{}()]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblMapGet{}(LblMapEmpty{}(), VarK:SortVal{}), LblOptNone{}())) [priority{}("40")]
  axiom{R} \implies{R}(\equals{SortBool{}, R}(LblKeq{}(VarK1:SortVal{}, VarK2:SortVal{}), \dv{SortBool{}}("true")), \equals{SortVal{}, R}(LblMapGet{}(LblMapEntry{}(VarK1:SortVal{}, VarV1:SortVal{}, VarRest:SortVal{}), VarK2:SortVal{}), LblOptSome{}(VarV1:SortVal{}))) [priority{}("45")]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblMapGet{}(LblMapEntry{}(VarK1:SortVal{}, VarV1:SortVal{}, VarRest:SortVal{}), VarK2:SortVal{}), LblMapGet{}(VarRest:SortVal{}, VarK2:SortVal{}))) [owise{}()]

  symbol LblMapGetOr{}(SortVal{}, SortVal{}, SortVal{}) : SortVal{} [function{}()]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblMapGetOr{}(LblMapEmpty{}(), VarK:SortVal{}, VarD:SortVal{}), VarD:SortVal{})) [priority{}("40")]
  axiom{R} \implies{R}(\equals{SortBool{}, R}(LblKeq{}(VarK1:SortVal{}, VarK2:SortVal{}), \dv{SortBool{}}("true")), \equals{SortVal{}, R}(LblMapGetOr{}(LblMapEntry{}(VarK1:SortVal{}, VarV1:SortVal{}, VarRest:SortVal{}), VarK2:SortVal{}, VarD:SortVal{}), VarV1:SortVal{})) [priority{}("45")]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblMapGetOr{}(LblMapEntry{}(VarK1:SortVal{}, VarV1:SortVal{}, VarRest:SortVal{}), VarK2:SortVal{}, VarD:SortVal{}), LblMapGetOr{}(VarRest:SortVal{}, VarK2:SortVal{}, VarD:SortVal{}))) [owise{}()]

  symbol LblMapRemove{}(SortVal{}, SortVal{}) : SortVal{} [function{}()]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblMapRemove{}(LblMapEmpty{}(), VarK:SortVal{}), LblMapEmpty{}())) [priority{}("40")]
  axiom{R} \implies{R}(\equals{SortBool{}, R}(LblKeq{}(VarK1:SortVal{}, VarK2:SortVal{}), \dv{SortBool{}}("true")), \equals{SortVal{}, R}(LblMapRemove{}(LblMapEntry{}(VarK1:SortVal{}, VarV1:SortVal{}, VarRest:SortVal{}), VarK2:SortVal{}), VarRest:SortVal{})) [priority{}("45")]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblMapRemove{}(LblMapEntry{}(VarK1:SortVal{}, VarV1:SortVal{}, VarRest:SortVal{}), VarK2:SortVal{}), LblMapEntry{}(VarK1:SortVal{}, VarV1:SortVal{}, LblMapRemove{}(VarRest:SortVal{}, VarK2:SortVal{})))) [owise{}()]

  symbol LblMapContains{}(SortVal{}, SortVal{}) : SortVal{} [function{}()]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblMapContains{}(LblMapEmpty{}(), VarK:SortVal{}), LblValBool{}(\dv{SortBool{}}("false")))) [priority{}("40")]
  axiom{R} \implies{R}(\equals{SortBool{}, R}(LblKeq{}(VarK1:SortVal{}, VarK2:SortVal{}), \dv{SortBool{}}("true")), \equals{SortVal{}, R}(LblMapContains{}(LblMapEntry{}(VarK1:SortVal{}, VarV1:SortVal{}, VarRest:SortVal{}), VarK2:SortVal{}), LblValBool{}(\dv{SortBool{}}("true")))) [priority{}("45")]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblMapContains{}(LblMapEntry{}(VarK1:SortVal{}, VarV1:SortVal{}, VarRest:SortVal{}), VarK2:SortVal{}), LblMapContains{}(VarRest:SortVal{}, VarK2:SortVal{}))) [owise{}()]

  symbol LblSetInsert{}(SortVal{}, SortVal{}) : SortVal{} [function{}()]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblSetInsert{}(LblSetEmpty{}(), VarX:SortVal{}), LblSetElem{}(VarX:SortVal{}, LblSetEmpty{}()))) [priority{}("40")]
  axiom{R} \implies{R}(\equals{SortBool{}, R}(LblKeq{}(VarX:SortVal{}, VarY:SortVal{}), \dv{SortBool{}}("true")), \equals{SortVal{}, R}(LblSetInsert{}(LblSetElem{}(VarX:SortVal{}, VarRest:SortVal{}), VarY:SortVal{}), LblSetElem{}(VarX:SortVal{}, VarRest:SortVal{}))) [priority{}("45")]
  axiom{R} \implies{R}(\equals{SortBool{}, R}(LblKlt{}(VarY:SortVal{}, VarX:SortVal{}), \dv{SortBool{}}("true")), \equals{SortVal{}, R}(LblSetInsert{}(LblSetElem{}(VarX:SortVal{}, VarRest:SortVal{}), VarY:SortVal{}), LblSetElem{}(VarY:SortVal{}, LblSetElem{}(VarX:SortVal{}, VarRest:SortVal{})))) [priority{}("47")]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblSetInsert{}(LblSetElem{}(VarX:SortVal{}, VarRest:SortVal{}), VarY:SortVal{}), LblSetElem{}(VarX:SortVal{}, LblSetInsert{}(VarRest:SortVal{}, VarY:SortVal{})))) [owise{}()]

  symbol LblSetContains{}(SortVal{}, SortVal{}) : SortVal{} [function{}()]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblSetContains{}(LblSetEmpty{}(), VarX:SortVal{}), LblValBool{}(\dv{SortBool{}}("false")))) [priority{}("40")]
  axiom{R} \implies{R}(\equals{SortBool{}, R}(LblKeq{}(VarX:SortVal{}, VarY:SortVal{}), \dv{SortBool{}}("true")), \equals{SortVal{}, R}(LblSetContains{}(LblSetElem{}(VarX:SortVal{}, VarRest:SortVal{}), VarY:SortVal{}), LblValBool{}(\dv{SortBool{}}("true")))) [priority{}("45")]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblSetContains{}(LblSetElem{}(VarX:SortVal{}, VarRest:SortVal{}), VarY:SortVal{}), LblSetContains{}(VarRest:SortVal{}, VarY:SortVal{}))) [owise{}()]

  // Hook lookup (`LblHookLookup(hooks, hookName, opName, arg)`)
  symbol LblHookLookup{}(SortVal{}, SortString{}, SortString{}, SortVal{}) : SortVal{} [function{}()]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblHookLookup{}(LblHookNil{}(), VarH:SortString{}, VarO:SortString{}, VarA:SortVal{}), LblRefused{}(\dv{SortString{}}("hook-unbound")))) [priority{}("40")]
  axiom{R} \implies{R}(\equals{SortBool{}, R}(LblKeq{}(VarA1:SortVal{}, VarA2:SortVal{}), \dv{SortBool{}}("true")), \equals{SortVal{}, R}(LblHookLookup{}(LblHookBind{}(VarH:SortString{}, VarO:SortString{}, VarA1:SortVal{}, VarRes:SortVal{}, VarRest:SortVal{}), VarH:SortString{}, VarO:SortString{}, VarA2:SortVal{}), VarRes:SortVal{})) [priority{}("45")]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblHookLookup{}(LblHookBind{}(VarH1:SortString{}, VarO1:SortString{}, VarA1:SortVal{}, VarRes:SortVal{}, VarRest:SortVal{}), VarH2:SortString{}, VarO2:SortString{}, VarA2:SortVal{}), LblHookLookup{}(VarRest:SortVal{}, VarH2:SortString{}, VarO2:SortString{}, VarA2:SortVal{}))) [owise{}()]

  // Step projection helpers (`step.tapes`, `step.state`, `step.event`)
  symbol LblStepTapes{}(SortVal{}) : SortVal{} [function{}()]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblStepTapes{}(LblStepVal{}(VarM:SortString{}, VarT:SortVal{}, VarS:SortVal{}, VarE:SortVal{})), VarT:SortVal{})) [priority{}("50")]
  symbol LblStepState{}(SortVal{}) : SortVal{} [function{}()]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblStepState{}(LblStepVal{}(VarM:SortString{}, VarT:SortVal{}, VarS:SortVal{}, VarE:SortVal{})), VarS:SortVal{})) [priority{}("50")]
  symbol LblStepEvent{}(SortVal{}) : SortVal{} [function{}()]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblStepEvent{}(LblStepVal{}(VarM:SortString{}, VarT:SortVal{}, VarS:SortVal{}, VarE:SortVal{})), VarE:SortVal{})) [priority{}("50")]

  // Measure extraction for `#[decreases]`
  symbol LblMeasureInt{}(SortVal{}) : SortInt{} [function{}()]
  axiom{R} \implies{R}(\top{R}(), \equals{SortInt{}, R}(LblMeasureInt{}(LblValInt{}(VarN:SortInt{})), VarN:SortInt{})) [priority{}("40")]
  axiom{R} \implies{R}(\top{R}(), \equals{SortInt{}, R}(LblMeasureInt{}(VarL:SortVal{}), LblListLenInt{}(VarL:SortVal{}))) [owise{}()]

  // Propagation unwrappers for `?` and `fn` exit
  symbol LblUnwrapOpt{}(SortVal{}) : SortVal{} [function{}()]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblUnwrapOpt{}(LblOptSome{}(VarV:SortVal{})), VarV:SortVal{})) [priority{}("40")]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblUnwrapOpt{}(LblOptNone{}()), LblPropNone{}())) [priority{}("45")]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblUnwrapOpt{}(LblRefused{}(VarC:SortString{})), LblRefused{}(VarC:SortString{}))) [priority{}("10")]

  symbol LblUnwrapRes{}(SortVal{}) : SortVal{} [function{}()]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblUnwrapRes{}(LblResOk{}(VarV:SortVal{})), VarV:SortVal{})) [priority{}("40")]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblUnwrapRes{}(LblResErr{}(VarE:SortVal{})), LblPropErr{}(VarE:SortVal{}))) [priority{}("45")]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblUnwrapRes{}(LblRefused{}(VarC:SortString{})), LblRefused{}(VarC:SortString{}))) [priority{}("10")]

  symbol LblFinishFn{}(SortVal{}) : SortVal{} [function{}()]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblFinishFn{}(LblPropNone{}()), LblOptNone{}())) [priority{}("40")]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblFinishFn{}(LblPropErr{}(VarE:SortVal{})), LblResErr{}(VarE:SortVal{}))) [priority{}("45")]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblFinishFn{}(VarV:SortVal{}), VarV:SortVal{})) [owise{}()]

  symbol LblAssert{}(SortVal{}, SortVal{}) : SortVal{} [function{}()]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblAssert{}(LblRefused{}(VarC:SortString{}), VarRest:SortVal{}), LblRefused{}(VarC:SortString{}))) [priority{}("10")]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblAssert{}(LblValBool{}(\dv{SortBool{}}("true")), VarRest:SortVal{}), VarRest:SortVal{})) [priority{}("40")]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblAssert{}(LblValBool{}(\dv{SortBool{}}("false")), VarRest:SortVal{}), LblRefused{}(\dv{SortString{}}("assertion-failed")))) [priority{}("45")]

  symbol LblWrapTuple{}(SortVal{}, SortVal{}) : SortVal{} [function{}()]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblWrapTuple{}(LblRefused{}(VarC:SortString{}), VarB:SortVal{}), LblRefused{}(VarC:SortString{}))) [priority{}("10")]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblWrapTuple{}(VarA:SortVal{}, LblRefused{}(VarC:SortString{})), LblRefused{}(VarC:SortString{}))) [priority{}("11")]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblWrapTuple{}(VarA:SortVal{}, VarB:SortVal{}), LblTuple{}(VarA:SortVal{}, VarB:SortVal{}))) [priority{}("50")]

  symbol LblWrapListCons{}(SortVal{}, SortVal{}) : SortVal{} [function{}()]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblWrapListCons{}(LblRefused{}(VarC:SortString{}), VarT:SortVal{}), LblRefused{}(VarC:SortString{}))) [priority{}("10")]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblWrapListCons{}(VarH:SortVal{}, LblRefused{}(VarC:SortString{})), LblRefused{}(VarC:SortString{}))) [priority{}("11")]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblWrapListCons{}(LblPropNone{}(), VarT:SortVal{}), LblPropNone{}())) [priority{}("12")]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblWrapListCons{}(VarH:SortVal{}, LblPropNone{}()), LblPropNone{}())) [priority{}("13")]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblWrapListCons{}(LblPropErr{}(VarE:SortVal{}), VarT:SortVal{}), LblPropErr{}(VarE:SortVal{}))) [priority{}("14")]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblWrapListCons{}(VarH:SortVal{}, LblPropErr{}(VarE:SortVal{})), LblPropErr{}(VarE:SortVal{}))) [priority{}("15")]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblWrapListCons{}(VarH:SortVal{}, VarT:SortVal{}), LblListCons{}(VarH:SortVal{}, VarT:SortVal{}))) [priority{}("50")]

  symbol LblWrapSome{}(SortVal{}) : SortVal{} [function{}()]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblWrapSome{}(LblRefused{}(VarC:SortString{})), LblRefused{}(VarC:SortString{}))) [priority{}("10")]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblWrapSome{}(LblPropNone{}()), LblPropNone{}())) [priority{}("11")]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblWrapSome{}(VarV:SortVal{}), LblOptSome{}(VarV:SortVal{}))) [priority{}("50")]

  symbol LblWrapOk{}(SortVal{}) : SortVal{} [function{}()]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblWrapOk{}(LblRefused{}(VarC:SortString{})), LblRefused{}(VarC:SortString{}))) [priority{}("10")]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblWrapOk{}(LblPropErr{}(VarE:SortVal{})), LblPropErr{}(VarE:SortVal{}))) [priority{}("11")]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblWrapOk{}(VarV:SortVal{}), LblResOk{}(VarV:SortVal{}))) [priority{}("50")]

  symbol LblWrapErr{}(SortVal{}) : SortVal{} [function{}()]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblWrapErr{}(LblRefused{}(VarC:SortString{})), LblRefused{}(VarC:SortString{}))) [priority{}("10")]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblWrapErr{}(VarV:SortVal{}), LblResErr{}(VarV:SortVal{}))) [priority{}("50")]

"#;

fn emit_kore_data_decls(
    out: &mut String,
    emitted_syms: &mut BTreeSet<String>,
    core: &CoreProgram,
) {
    emit_kore_struct_and_enum_ctors(out, emitted_syms, core);
    emit_kore_field_dispatcher(out, core);
}

fn emit_kore_struct_and_enum_ctors(
    out: &mut String,
    emitted_syms: &mut BTreeSet<String>,
    core: &CoreProgram,
) {
    for s in &core.structs {
        let sym = format!("LblStruct{}", sanitize_id(&s.name));
        if emitted_syms.insert(sym.clone()) {
            let params = repeat_sort("SortVal{}", s.fields.len());
            let _ = writeln!(
                out,
                "  symbol {sym}{{}}({params}) : SortVal{{}} [constructor{{}}(), functional{{}}()]"
            );
            for (idx, f) in s.fields.iter().enumerate() {
                let gsym = format!("LblGet{}F{}", sanitize_id(&s.name), sanitize_id(&f.name));
                if emitted_syms.insert(gsym.clone()) {
                    let vars: Vec<String> = (0..s.fields.len())
                        .map(|i| format!("VarF{i}:SortVal{{}}"))
                        .collect();
                    let _ = writeln!(out, "  symbol {gsym}{{}}(SortVal{{}}) : SortVal{{}} [function{{}}()]");
                    let _ = writeln!(
                        out,
                        "  axiom{{R}} \\implies{{R}}(\\top{{R}}(), \\equals{{SortVal{{}}, R}}({gsym}{{}}({sym}{{}}({})), VarF{idx}:SortVal{{}})) [priority{{}}(\"50\")]",
                        vars.join(", ")
                    );
                }
            }
        }
    }
    for e in &core.enums {
        for v in &e.variants {
            let sym = match &v.kind {
                VariantKind::Unit | VariantKind::Tuple(_) => {
                    format!("LblEnum{}V{}", sanitize_id(&e.name), sanitize_id(&v.name))
                }
                VariantKind::Struct(_) => {
                    format!("LblEnumS{}V{}", sanitize_id(&e.name), sanitize_id(&v.name))
                }
            };
            if emitted_syms.insert(sym.clone()) {
                let arity = match &v.kind {
                    VariantKind::Unit => 0,
                    VariantKind::Tuple(ts) => ts.len(),
                    VariantKind::Struct(fs) => fs.len(),
                };
                let params = repeat_sort("SortVal{}", arity);
                let _ = writeln!(
                    out,
                    "  symbol {sym}{{}}({params}) : SortVal{{}} [constructor{{}}(), functional{{}}()]"
                );
            }
        }
    }
    for m in &core.machines {
        let sym = format!("LblTapes{}", sanitize_id(&m.name));
        if emitted_syms.insert(sym.clone()) {
            let params = repeat_sort("SortVal{}", m.tapes.len());
            let _ = writeln!(
                out,
                "  symbol {sym}{{}}({params}) : SortVal{{}} [constructor{{}}(), functional{{}}()]"
            );
            for (idx, t) in m.tapes.iter().enumerate() {
                let gsym = format!("LblGetTapes{}F{}", sanitize_id(&m.name), sanitize_id(&t.name));
                if emitted_syms.insert(gsym.clone()) {
                    let vars: Vec<String> = (0..m.tapes.len())
                        .map(|i| format!("VarT{i}:SortVal{{}}"))
                        .collect();
                    let _ = writeln!(out, "  symbol {gsym}{{}}(SortVal{{}}) : SortVal{{}} [function{{}}()]");
                    let _ = writeln!(
                        out,
                        "  axiom{{R}} \\implies{{R}}(\\top{{R}}(), \\equals{{SortVal{{}}, R}}({gsym}{{}}({sym}{{}}({})), VarT{idx}:SortVal{{}})) [priority{{}}(\"50\")]",
                        vars.join(", ")
                    );
                }
            }
        }
    }
}

fn emit_kore_ext_hooks(
    out: &mut String,
    emitted_syms: &mut BTreeSet<String>,
    core: &CoreProgram,
) {
    if core.hooks.is_empty() {
        return;
    }
    if emitted_syms.insert("LblExtHookEnabled".to_owned()) {
        out.push_str(
            "  hooked-symbol LblExtHookEnabled{}(SortString{}, SortString{}) : SortBool{} [function{}(), hook{}(\"KAYO.hookEnabled\")]\n",
        );
        out.push_str(
            "  axiom{R} \\implies{R}(\\top{R}(), \\equals{SortBool{}, R}(LblExtHookEnabled{}(VarH:SortString{}, VarO:SortString{}), \\dv{SortBool{}}(\"false\"))) [owise{}()]\n",
        );
    }

    let needs_bytes_hex = core.hooks.iter().any(|h| {
        h.fns
            .iter()
            .any(|f| f.params.iter().any(|p| matches!(p.ty, TypeExpr::Bytes)))
    });
    if needs_bytes_hex && emitted_syms.insert("LblBytesListToHex".to_owned()) {
        out.push_str("  symbol LblHexNib{}(SortInt{}) : SortString{} [function{}()]\n");
        for (idx, ch) in "0123456789abcdef".chars().enumerate() {
            let _ = writeln!(
                out,
                "  axiom{{R}} \\implies{{R}}(\\top{{R}}(), \\equals{{SortString{{}}, R}}(LblHexNib{{}}(\\dv{{SortInt{{}}}}(\"{idx}\")), \\dv{{SortString{{}}}}(\"{ch}\"))) [priority{{}}(\"40\")]"
            );
        }
        out.push_str("  symbol LblBytesListToHex{}(SortVal{}) : SortString{} [function{}()]\n");
        out.push_str(
            "  axiom{R} \\implies{R}(\\top{R}(), \\equals{SortString{}, R}(LblBytesListToHex{}(LblListNil{}()), \\dv{SortString{}}(\"\"))) [priority{}(\"40\")]\n",
        );
        out.push_str(
            "  axiom{R} \\implies{R}(\\top{R}(), \\equals{SortString{}, R}(LblBytesListToHex{}(LblListCons{}(LblValInt{}(VarB:SortInt{}), VarRest:SortVal{})), LblStrConcat{}(LblStrConcat{}(LblHexNib{}(LblIntDiv{}(LblIntEmod{}(VarB:SortInt{}, \\dv{SortInt{}}(\"256\")), \\dv{SortInt{}}(\"16\"))), LblHexNib{}(LblIntEmod{}(VarB:SortInt{}, \\dv{SortInt{}}(\"16\")))), LblBytesListToHex{}(VarRest:SortVal{})))) [priority{}(\"45\")]\n",
        );
    }

    for h in &core.hooks {
        for f in &h.fns {
            emit_kore_ext_hook_fn(out, emitted_syms, core, &h.name, f);
        }
    }
}

fn emit_kore_ext_hook_fn(
    out: &mut String,
    emitted_syms: &mut BTreeSet<String>,
    core: &CoreProgram,
    hook_name: &str,
    f: &crate::lang::ast::HookFnSig,
) {
    let Some(ret_sort) = kore_hook_domain_sort(&f.ret_ty, core) else {
        return;
    };
    if matches!(f.ret_ty, TypeExpr::Bytes | TypeExpr::Named(_, _)) {
        return;
    }
    let mut param_sorts = Vec::with_capacity(f.params.len());
    let mut param_pats = Vec::with_capacity(f.params.len());
    let mut param_args = Vec::with_capacity(f.params.len());
    for (i, p) in f.params.iter().enumerate() {
        let Some(psort) = kore_hook_domain_sort(&p.ty, core) else {
            return;
        };
        param_sorts.push(psort);
        match &p.ty {
            TypeExpr::Bool => {
                param_pats.push(format!("LblValBool{{}}(VarP{i}:SortBool{{}})"));
                param_args.push(format!("VarP{i}:SortBool{{}}"));
            }
            TypeExpr::Str => {
                param_pats.push(format!("LblValStr{{}}(VarP{i}:SortString{{}})"));
                param_args.push(format!("VarP{i}:SortString{{}}"));
            }
            TypeExpr::Bytes => {
                param_pats.push(format!("LblBytes{{}}(VarP{i}:SortVal{{}})"));
                param_args.push(format!("LblBytesListToHex{{}}(VarP{i}:SortVal{{}})"));
            }
            TypeExpr::Named(ename, args) if args.is_empty() => {
                let helper = format!("LblEnumToStr{}", sanitize_id(ename));
                if emitted_syms.insert(helper.clone())
                    && let Some(ed) = core.enums.iter().find(|e| e.name == *ename)
                {
                    let _ = writeln!(
                        out,
                        "  symbol {helper}{{}}(SortVal{{}}) : SortString{{}} [function{{}}()]"
                    );
                    for v in &ed.variants {
                        let _ = writeln!(
                            out,
                            "  axiom{{R}} \\implies{{R}}(\\top{{R}}(), \\equals{{SortString{{}}, R}}({helper}{{}}(LblEnum{}V{}{{}}()), \\dv{{SortString{{}}}}(\"{}\"))) [priority{{}}(\"40\")]",
                            sanitize_id(ename),
                            sanitize_id(&v.name),
                            v.name
                        );
                    }
                }
                param_pats.push(format!("VarP{i}:SortVal{{}}"));
                param_args.push(format!("{helper}{{}}(VarP{i}:SortVal{{}})"));
            }
            _ => {
                param_pats.push(format!("LblValInt{{}}(VarP{i}:SortInt{{}})"));
                param_args.push(format!("VarP{i}:SortInt{{}}"));
            }
        }
    }

    let sym = format!("LblExtCall{}F{}", sanitize_id(hook_name), sanitize_id(&f.name));
    if !emitted_syms.insert(sym.clone()) {
        return;
    }
    let _ = writeln!(
        out,
        "  hooked-symbol {sym}{{}}({}) : {ret_sort} [function{{}}(), hook{{}}(\"KAYO.{}.{}\")]",
        param_sorts.join(", "),
        hook_name,
        f.name
    );
    let mut list_pat = "LblListNil{}()".to_owned();
    for pat in param_pats.iter().rev() {
        list_pat = format!("LblListCons{{}}({pat}, {list_pat})");
    }
    let call_expr = format!("{sym}{{}}({})", param_args.join(", "));
    let wrapped = match &f.ret_ty {
        TypeExpr::Bool => format!("LblValBool{{}}({call_expr})"),
        TypeExpr::Str => format!("LblValStr{{}}({call_expr})"),
        _ => format!("LblValInt{{}}({call_expr})"),
    };
    let _ = writeln!(
        out,
        "  axiom{{R}} \\implies{{R}}(\\equals{{SortBool{{}}, R}}(LblExtHookEnabled{{}}(\\dv{{SortString{{}}}}(\"{}\"), \\dv{{SortString{{}}}}(\"{}\")), \\dv{{SortBool{{}}}}(\"true\")), \\equals{{SortVal{{}}, R}}(LblHookLookup{{}}(LblHookNil{{}}(), \\dv{{SortString{{}}}}(\"{}\"), \\dv{{SortString{{}}}}(\"{}\"), {list_pat}), {wrapped})) [priority{{}}(\"35\")]",
        hook_name, f.name, hook_name, f.name
    );
}

fn kore_hook_domain_sort(ty: &TypeExpr, core: &CoreProgram) -> Option<&'static str> {
    match ty {
        TypeExpr::U8
        | TypeExpr::U16
        | TypeExpr::U32
        | TypeExpr::U64
        | TypeExpr::I64
        | TypeExpr::U256
        | TypeExpr::Int => Some("SortInt{}"),
        TypeExpr::Bool => Some("SortBool{}"),
        TypeExpr::Str | TypeExpr::Bytes => Some("SortString{}"),
        TypeExpr::Named(name, args)
            if args.is_empty()
                && core.enums.iter().any(|e| {
                    e.name == *name
                        && e.type_params.is_empty()
                        && e.variants
                            .iter()
                            .all(|v| matches!(v.kind, VariantKind::Unit))
                }) =>
        {
            Some("SortString{}")
        }
        _ => None,
    }
}

fn emit_kore_field_dispatcher(out: &mut String, core: &CoreProgram) {
    out.push_str("  symbol LblField{}(SortVal{}, SortString{}) : SortVal{} [function{}()]\n");
    out.push_str("  axiom{R} \\implies{R}(\\top{R}(), \\equals{SortVal{}, R}(LblField{}(LblRefused{}(VarC:SortString{}), VarF:SortString{}), LblRefused{}(VarC:SortString{}))) [priority{}(\"10\")]\n");
    out.push_str("  axiom{R} \\implies{R}(\\top{R}(), \\equals{SortVal{}, R}(LblField{}(LblStepVal{}(VarM:SortString{}, VarT:SortVal{}, VarS:SortVal{}, VarE:SortVal{}), \\dv{SortString{}}(\"tapes\")), VarT:SortVal{})) [priority{}(\"30\")]\n");
    out.push_str("  axiom{R} \\implies{R}(\\top{R}(), \\equals{SortVal{}, R}(LblField{}(LblStepVal{}(VarM:SortString{}, VarT:SortVal{}, VarS:SortVal{}, VarE:SortVal{}), \\dv{SortString{}}(\"state\")), VarS:SortVal{})) [priority{}(\"30\")]\n");
    out.push_str("  axiom{R} \\implies{R}(\\top{R}(), \\equals{SortVal{}, R}(LblField{}(LblStepVal{}(VarM:SortString{}, VarT:SortVal{}, VarS:SortVal{}, VarE:SortVal{}), \\dv{SortString{}}(\"event\")), VarE:SortVal{})) [priority{}(\"30\")]\n");
    out.push_str("  axiom{R} \\implies{R}(\\top{R}(), \\equals{SortVal{}, R}(LblField{}(LblListCons{}(VarH:SortVal{}, VarT:SortVal{}), \\dv{SortString{}}(\"last\")), LblListLast{}(LblListCons{}(VarH:SortVal{}, VarT:SortVal{})))) [priority{}(\"30\")]\n");
    out.push_str("  axiom{R} \\implies{R}(\\top{R}(), \\equals{SortVal{}, R}(LblField{}(LblListCons{}(VarH:SortVal{}, VarT:SortVal{}), \\dv{SortString{}}(\"first\")), VarH:SortVal{})) [priority{}(\"30\")]\n");
    for s in &core.structs {
        let sym = format!("LblStruct{}", sanitize_id(&s.name));
        let vars: Vec<String> = (0..s.fields.len()).map(|i| format!("VarF{i}:SortVal{{}}")).collect();
        for (idx, f) in s.fields.iter().enumerate() {
            let _ = writeln!(
                out,
                "  axiom{{R}} \\implies{{R}}(\\top{{R}}(), \\equals{{SortVal{{}}, R}}(LblField{{}}({sym}{{}}({}), \\dv{{SortString{{}}}}(\"{}\")), VarF{idx}:SortVal{{}})) [priority{{}}(\"40\")]",
                vars.join(", "),
                f.name
            );
        }
    }
    for m in &core.machines {
        let sym = format!("LblTapes{}", sanitize_id(&m.name));
        let vars: Vec<String> = (0..m.tapes.len()).map(|i| format!("VarT{i}:SortVal{{}}")).collect();
        for (idx, t) in m.tapes.iter().enumerate() {
            let _ = writeln!(
                out,
                "  axiom{{R}} \\implies{{R}}(\\top{{R}}(), \\equals{{SortVal{{}}, R}}(LblField{{}}({sym}{{}}({}), \\dv{{SortString{{}}}}(\"{}\")), VarT{idx}:SortVal{{}})) [priority{{}}(\"40\")]",
                vars.join(", "),
                t.name
            );
        }
    }
    for e in &core.enums {
        for v in &e.variants {
            if let VariantKind::Struct(fs) = &v.kind {
                let sym = format!("LblEnumS{}V{}", sanitize_id(&e.name), sanitize_id(&v.name));
                let vars: Vec<String> = (0..fs.len()).map(|i| format!("VarF{i}:SortVal{{}}")).collect();
                for (idx, f) in fs.iter().enumerate() {
                    let _ = writeln!(
                        out,
                        "  axiom{{R}} \\implies{{R}}(\\top{{R}}(), \\equals{{SortVal{{}}, R}}(LblField{{}}({sym}{{}}({}), \\dv{{SortString{{}}}}(\"{}\")), VarF{idx}:SortVal{{}})) [priority{{}}(\"40\")]",
                        vars.join(", "),
                        f.name
                    );
                }
            }
        }
    }
}

fn emit_kore_consts(kctx: &mut KoreEmitCtx<'_>, core: &CoreProgram) {
    for c in &core.consts {
        let val = kctx.lower_expr(&c.value, Some(&c.ty));
        kctx.const_terms.insert(c.name.clone(), val);
    }
}

#[expect(clippy::too_many_lines)]
fn emit_kore_fn(
    out: &mut String,
    emitted_syms: &mut BTreeSet<String>,
    kctx: &mut KoreEmitCtx<'_>,
    f: &FnDecl,
) {
    let sym = format!("LblFn{}", sanitize_id(&f.name));
    if !emitted_syms.insert(sym.clone()) {
        return;
    }
    let has_dec = f.decreases.is_some();
    let total_args = f.params.len() + 1 + usize::from(has_dec); // params + hooks + optional prev_dec
    let params = repeat_sort("SortVal{}", total_args);
    let _ = writeln!(out, "  symbol {sym}{{}}({params}) : SortVal{{}} [function{{}}()]");

    let saved = kctx.snapshot();
    kctx.try_mode = match &f.ret_ty {
        TypeExpr::Option(_) => KoreTryMode::OptionFn,
        TypeExpr::Result(_, _) => KoreTryMode::ResultFn,
        _ => KoreTryMode::None,
    };

    let mut lhs_vars = Vec::new();
    for p in &f.params {
        let kv = format!("VarP{}:SortVal{{}}", sanitize_id(&p.name));
        kctx.bind_var(&p.name, kv.clone(), p.ty.clone());
        lhs_vars.push(kv);
    }
    lhs_vars.push("VarKayoHooks:SortVal{}".to_owned());

    let wrap_requires = |kctx: &mut KoreEmitCtx<'_>,
                         inner_body: String,
                         param_vars: &[String]|
     -> String {
        let Some(req) = &f.requires else {
            return inner_body;
        };
        let req_val = kctx.lower_expr(req, Some(&TypeExpr::Bool));
        let req_helper = kctx.fresh_sym("FnReq");
        let mut r_sorts = vec!["SortVal{}".to_owned()];
        let mut r_vars = vec!["VarReqVal:SortVal{}".to_owned()];
        let mut r_args = vec![req_val];
        for v in param_vars {
            r_sorts.push("SortVal{}".to_owned());
            r_vars.push(v.clone());
            r_args.push(v.clone());
        }
        let _ = writeln!(
            kctx.extra_decls,
            "  symbol {req_helper}{{}}({}) : SortVal{{}} [function{{}}()]",
            r_sorts.join(", ")
        );
        let mut ref_lhs = r_vars.clone();
        "LblRefused{}(VarRC:SortString{})".clone_into(&mut ref_lhs[0]);
        let _ = writeln!(
            kctx.extra_axioms,
            "  axiom{{R}} \\implies{{R}}(\\top{{R}}(), \\equals{{SortVal{{}}, R}}({req_helper}{{}}({}), LblRefused{{}}(VarRC:SortString{{}}))) [priority{{}}(\"10\")]",
            ref_lhs.join(", ")
        );
        let mut false_lhs = r_vars.clone();
        "LblValBool{}(\\dv{SortBool{}}(\"false\"))".clone_into(&mut false_lhs[0]);
        let _ = writeln!(
            kctx.extra_axioms,
            "  axiom{{R}} \\implies{{R}}(\\top{{R}}(), \\equals{{SortVal{{}}, R}}({req_helper}{{}}({}), LblRefused{{}}(\\dv{{SortString{{}}}}(\"fn-requires-failed\")))) [priority{{}}(\"20\")]",
            false_lhs.join(", ")
        );
        let mut true_lhs = r_vars;
        "LblValBool{}(\\dv{SortBool{}}(\"true\"))".clone_into(&mut true_lhs[0]);
        let _ = writeln!(
            kctx.extra_axioms,
            "  axiom{{R}} \\implies{{R}}(\\top{{R}}(), \\equals{{SortVal{{}}, R}}({req_helper}{{}}({}), {inner_body})) [priority{{}}(\"30\")]",
            true_lhs.join(", ")
        );
        format!("{req_helper}{{}}({})", r_args.join(", "))
    };

    if let Some(dec) = &f.decreases {
        let prev_v = "VarKayoPrevDec:SortVal{}".to_owned();
        let req_params = lhs_vars.clone();
        lhs_vars.push(prev_v.clone());
        let cur_m_val = kctx.lower_expr(dec, None);
        let cur_m_int = format!("LblMeasureInt{{}}({cur_m_val})");
        let dec_helper = kctx.fresh_sym("DecCheck");
        kctx.self_decreases = Some((f.name.clone(), format!("LblDecSome{{}}({cur_m_int})")));
        let body = kctx.lower_expr(&f.body, Some(&f.ret_ty));
        let wrapped_body = wrap_requires(kctx, format!("LblFinishFn{{}}({body})"), &req_params);

        // Helper takes `(prev_dec, cur_measure_int, params..., hooks)`
        let mut h_sorts = vec!["SortVal{}".to_owned(), "SortInt{}".to_owned()];
        let mut h_lhs_vars = vec!["VarPrev:SortVal{}".to_owned(), "VarCur:SortInt{}".to_owned()];
        let mut h_call_args = vec![prev_v, cur_m_int];
        for p in &f.params {
            let kv = format!("VarP{}:SortVal{{}}", sanitize_id(&p.name));
            h_sorts.push("SortVal{}".to_owned());
            h_lhs_vars.push(kv.clone());
            h_call_args.push(kv);
        }
        h_sorts.push("SortVal{}".to_owned());
        h_lhs_vars.push("VarKayoHooks:SortVal{}".to_owned());
        h_call_args.push("VarKayoHooks:SortVal{}".to_owned());

        let _ = writeln!(
            kctx.extra_decls,
            "  symbol {dec_helper}{{}}({}) : SortVal{{}} [function{{}}()]",
            h_sorts.join(", ")
        );
        // Violation if `prev == LblDecSome(P)` and `(cur < 0 || cur >= P)`
        let mut viol_lhs = h_lhs_vars.clone();
        "LblDecSome{}(VarPVal:SortInt{})".clone_into(&mut viol_lhs[0]);
        let viol_cond = "LblBoolOr{}(LblIntLt{}(VarCur:SortInt{}, \\dv{SortInt{}}(\"0\")), LblIntGe{}(VarCur:SortInt{}, VarPVal:SortInt{}))";
        let _ = writeln!(
            kctx.extra_axioms,
            "  axiom{{R}} \\implies{{R}}(\\equals{{SortBool{{}}, R}}({viol_cond}, \\dv{{SortBool{{}}}}(\"true\")), \\equals{{SortVal{{}}, R}}({dec_helper}{{}}({}), LblRefused{{}}(\\dv{{SortString{{}}}}(\"decreases-not-decreasing\")))) [priority{{}}(\"40\")]",
            viol_lhs.join(", ")
        );
        let _ = writeln!(
            kctx.extra_axioms,
            "  axiom{{R}} \\implies{{R}}(\\top{{R}}(), \\equals{{SortVal{{}}, R}}({dec_helper}{{}}({}), {wrapped_body})) [owise{{}}()]",
            h_lhs_vars.join(", ")
        );
        let _ = writeln!(
            out,
            "  axiom{{R}} \\implies{{R}}(\\top{{R}}(), \\equals{{SortVal{{}}, R}}({sym}{{}}({}), {dec_helper}{{}}({}))) [priority{{}}(\"50\")]",
            lhs_vars.join(", "),
            h_call_args.join(", ")
        );
    } else {
        let body = kctx.lower_expr(&f.body, Some(&f.ret_ty));
        let wrapped = wrap_requires(kctx, format!("LblFinishFn{{}}({body})"), &lhs_vars);
        let _ = writeln!(
            out,
            "  axiom{{R}} \\implies{{R}}(\\top{{R}}(), \\equals{{SortVal{{}}, R}}({sym}{{}}({}), {wrapped})) [priority{{}}(\"50\")]",
            lhs_vars.join(", ")
        );
    }

    kctx.restore(saved);
}

fn emit_kore_query(
    out: &mut String,
    emitted_syms: &mut BTreeSet<String>,
    kctx: &mut KoreEmitCtx<'_>,
    q: &QueryDecl,
) {
    let sym = format!("LblQuery{}", sanitize_id(&q.name));
    if !emitted_syms.insert(sym.clone()) {
        return;
    }
    let params = repeat_sort("SortVal{}", q.params.len() + 1);
    let _ = writeln!(out, "  symbol {sym}{{}}({params}) : SortVal{{}} [function{{}}()]");
    let saved = kctx.snapshot();
    let mut lhs_vars = Vec::new();
    for p in &q.params {
        let kv = format!("VarQ{}:SortVal{{}}", sanitize_id(&p.name));
        kctx.bind_var(&p.name, kv.clone(), p.ty.clone());
        lhs_vars.push(kv);
    }
    lhs_vars.push("VarKayoHooks:SortVal{}".to_owned());
    let body = kctx.lower_expr(&q.body, Some(&q.ret_ty));
    let _ = writeln!(
        out,
        "  axiom{{R}} \\implies{{R}}(\\top{{R}}(), \\equals{{SortVal{{}}, R}}({sym}{{}}({}), {body})) [priority{{}}(\"50\")]",
        lhs_vars.join(", ")
    );
    kctx.restore(saved);
}

fn emit_kore_law(
    out: &mut String,
    emitted_syms: &mut BTreeSet<String>,
    kctx: &mut KoreEmitCtx<'_>,
    l: &LawDecl,
) {
    let sym = format!("LblLaw{}", sanitize_id(&l.name));
    if !emitted_syms.insert(sym.clone()) {
        return;
    }
    let saved = kctx.snapshot();
    match &l.body {
        LawBody::Expr(e) => {
            let _ = writeln!(out, "  symbol {sym}{{}}(SortVal{{}}) : SortVal{{}} [function{{}}()]");
            let body = kctx.lower_expr(e, Some(&TypeExpr::Bool));
            let _ = writeln!(
                out,
                "  axiom{{R}} \\implies{{R}}(\\top{{R}}(), \\equals{{SortVal{{}}, R}}({sym}{{}}(VarKayoHooks:SortVal{{}}), {body})) [priority{{}}(\"50\")]"
            );
        }
        LawBody::ForallVal { params, body } => {
            let ps = repeat_sort("SortVal{}", params.len() + 1);
            let _ = writeln!(out, "  symbol {sym}{{}}({ps}) : SortVal{{}} [function{{}}()]");
            let mut lhs_vars = Vec::new();
            for p in params {
                let kv = format!("VarL{}:SortVal{{}}", sanitize_id(&p.name));
                kctx.bind_var(&p.name, kv.clone(), p.ty.clone());
                lhs_vars.push(kv);
            }
            lhs_vars.push("VarKayoHooks:SortVal{}".to_owned());
            let b = kctx.lower_expr(body, Some(&TypeExpr::Bool));
            let _ = writeln!(
                out,
                "  axiom{{R}} \\implies{{R}}(\\top{{R}}(), \\equals{{SortVal{{}}, R}}({sym}{{}}({}), {b})) [priority{{}}(\"50\")]",
                lhs_vars.join(", ")
            );
            emit_kore_law_simplification(out, kctx, &l.name, body);
        }
        LawBody::Steps { s1, s2, machine, body, .. } => {
            emit_kore_law_steps(out, kctx, &sym, s1, s2, machine, body);
        }
        LawBody::Runs { first, mid, last, machine, body, .. } => {
            emit_kore_law_runs(out, kctx, &sym, first, mid.as_deref(), last, machine, body);
        }
    }
    kctx.restore(saved);
}

fn emit_kore_law_simplification(
    out: &mut String,
    kctx: &mut KoreEmitCtx<'_>,
    law_name: &str,
    body: &crate::lang::ast::Expr,
) {
    use crate::lang::ast::{BinOp, Expr};
    let Expr::Binary {
        op: BinOp::Eq,
        lhs,
        rhs,
        ..
    } = body
    else {
        return;
    };
    if !matches!(lhs.as_ref(), Expr::Call { .. }) {
        return;
    }
    if expr_ast_size(rhs) >= expr_ast_size(lhs) {
        return;
    }
    if !is_kore_simplification_lhs(lhs, kctx.core) {
        return;
    }
    let mut lhs_vars = BTreeSet::new();
    let mut rhs_vars = BTreeSet::new();
    collect_expr_free_vars(lhs, &mut lhs_vars);
    collect_expr_free_vars(rhs, &mut rhs_vars);
    if !rhs_vars.is_subset(&lhs_vars) {
        return;
    }
    let lhs_k = kctx.lower_expr(lhs, None);
    let rhs_k = kctx.lower_expr(rhs, None);
    let _ = writeln!(
        out,
        "  axiom{{R}} \\implies{{R}}(\\top{{R}}(), \\equals{{SortVal{{}}, R}}({lhs_k}, {rhs_k})) [simplification{{}}(), label{{}}(\"kayo-law-{law_name}\")]"
    );
}

fn expr_ast_size(e: &crate::lang::ast::Expr) -> usize {
    use crate::lang::ast::Expr;
    match e {
        Expr::Int(_, _)
        | Expr::BigInt(_, _)
        | Expr::Bool(_, _)
        | Expr::Str(_, _)
        | Expr::Var(_, _)
        | Expr::Unit(_)
        | Expr::None(_) => 1,
        Expr::Unary { expr, .. } | Expr::Some(expr, _) | Expr::Ok(expr, _) | Expr::Err(expr, _) => {
            1 + expr_ast_size(expr)
        }
        Expr::Binary { lhs, rhs, .. } | Expr::Tuple(lhs, rhs, _) => {
            1 + expr_ast_size(lhs) + expr_ast_size(rhs)
        }
        Expr::Call { args, .. } => 1 + args.iter().map(expr_ast_size).sum::<usize>(),
        Expr::QualCall { args, .. } => {
            1 + args
                .as_deref()
                .unwrap_or(&[])
                .iter()
                .map(expr_ast_size)
                .sum::<usize>()
        }
        _ => 100,
    }
}

fn is_kore_simplification_lhs(e: &crate::lang::ast::Expr, core: &CoreProgram) -> bool {
    use crate::lang::ast::Expr;
    match e {
        Expr::Var(_, _) | Expr::Int(_, _) | Expr::Bool(_, _) | Expr::Str(_, _) => true,
        Expr::Call { callee, args, .. } => {
            core.fns
                .iter()
                .any(|f| f.name == *callee && f.decreases.is_none() && f.params.len() == args.len())
                && args.iter().all(|a| is_kore_simplification_lhs(a, core))
        }
        _ => false,
    }
}

fn collect_expr_free_vars(e: &crate::lang::ast::Expr, out: &mut BTreeSet<String>) {
    use crate::lang::ast::Expr;
    match e {
        Expr::Var(n, _) => {
            out.insert(n.clone());
        }
        Expr::Unary { expr, .. } | Expr::Some(expr, _) | Expr::Ok(expr, _) | Expr::Err(expr, _) => {
            collect_expr_free_vars(expr, out);
        }
        Expr::Binary { lhs, rhs, .. } | Expr::Tuple(lhs, rhs, _) => {
            collect_expr_free_vars(lhs, out);
            collect_expr_free_vars(rhs, out);
        }
        Expr::Call { args, .. } => {
            for a in args {
                collect_expr_free_vars(a, out);
            }
        }
        Expr::QualCall { args, .. } => {
            for a in args.as_deref().unwrap_or(&[]) {
                collect_expr_free_vars(a, out);
            }
        }
        _ => {}
    }
}

fn emit_kore_law_steps(
    out: &mut String,
    kctx: &mut KoreEmitCtx<'_>,
    sym: &str,
    s1: &str,
    s2: &str,
    machine: &str,
    body: &crate::lang::ast::Expr,
) {
    let _ = writeln!(out, "  symbol {sym}{{}}(SortVal{{}}, SortVal{{}}) : SortVal{{}} [function{{}}()]");
    let st_ty = TypeExpr::Named(format!("{machine}__Step"), Vec::new());
    let v1 = format!("VarS{}:SortVal{{}}", sanitize_id(s1));
    let v2 = format!("VarS{}:SortVal{{}}", sanitize_id(s2));
    kctx.bind_var(s1, v1.clone(), st_ty.clone());
    kctx.bind_var(s2, v2.clone(), st_ty);
    let pred = kctx.lower_expr(body, Some(&TypeExpr::Bool));
    let step_chk = kctx.fresh_sym("LawStepChk");
    let _ = writeln!(
        kctx.extra_decls,
        "  symbol {step_chk}{{}}(SortVal{{}}, SortVal{{}}, SortVal{{}}) : SortVal{{}} [function{{}}()]"
    );
    let _ = writeln!(
        kctx.extra_axioms,
        "  axiom{{R}} \\implies{{R}}(\\top{{R}}(), \\equals{{SortVal{{}}, R}}({step_chk}{{}}(LblValBool{{}}(\\dv{{SortBool{{}}}}(\"false\")), VarRest:SortVal{{}}, VarKayoHooks:SortVal{{}}), LblValBool{{}}(\\dv{{SortBool{{}}}}(\"false\")))) [priority{{}}(\"40\")]"
    );
    let _ = writeln!(
        kctx.extra_axioms,
        "  axiom{{R}} \\implies{{R}}(\\top{{R}}(), \\equals{{SortVal{{}}, R}}({step_chk}{{}}(LblValBool{{}}(\\dv{{SortBool{{}}}}(\"true\")), VarRest:SortVal{{}}, VarKayoHooks:SortVal{{}}), {sym}{{}}(VarRest:SortVal{{}}, VarKayoHooks:SortVal{{}}))) [priority{{}}(\"45\")]"
    );
    let _ = writeln!(
        out,
        "  axiom{{R}} \\implies{{R}}(\\top{{R}}(), \\equals{{SortVal{{}}, R}}({sym}{{}}(LblListCons{{}}({v1}, LblListCons{{}}({v2}, VarTl:SortVal{{}})), VarKayoHooks:SortVal{{}}), {step_chk}{{}}({pred}, LblListCons{{}}({v2}, VarTl:SortVal{{}}), VarKayoHooks:SortVal{{}}))) [priority{{}}(\"40\")]"
    );
    let _ = writeln!(
        out,
        "  axiom{{R}} \\implies{{R}}(\\top{{R}}(), \\equals{{SortVal{{}}, R}}({sym}{{}}(VarTr:SortVal{{}}, VarKayoHooks:SortVal{{}}), LblValBool{{}}(\\dv{{SortBool{{}}}}(\"true\")))) [owise{{}}()]"
    );
}

#[expect(clippy::too_many_arguments, reason = "explicit law run binder fields")]
fn emit_kore_law_runs(
    out: &mut String,
    kctx: &mut KoreEmitCtx<'_>,
    sym: &str,
    first: &str,
    mid: Option<&str>,
    last: &str,
    machine: &str,
    body: &crate::lang::ast::Expr,
) {
    let _ = writeln!(out, "  symbol {sym}{{}}(SortVal{{}}, SortVal{{}}) : SortVal{{}} [function{{}}()]");
    let st_ty = TypeExpr::Named(format!("{machine}__Step"), Vec::new());
    let vf = format!("VarF{}:SortVal{{}}", sanitize_id(first));
    let vl = format!("VarL{}:SortVal{{}}", sanitize_id(last));
    kctx.bind_var(first, vf.clone(), st_ty.clone());
    kctx.bind_var(last, vl.clone(), st_ty.clone());
    let run_helper = kctx.fresh_sym("LawRunBody");
    let mut h_args = vec![vf, vl];
    let mut h_call = vec![
        "LblListFirst{}(VarTr:SortVal{})".to_owned(),
        "LblListLast{}(VarTr:SortVal{})".to_owned(),
    ];
    if let Some(mvar) = mid {
        let vm = format!("VarM{}:SortVal{{}}", sanitize_id(mvar));
        kctx.bind_var(mvar, vm.clone(), TypeExpr::List(Box::new(st_ty)));
        h_args.push(vm);
        h_call.push("LblListInit{}(LblListTail{}(VarTr:SortVal{}))".to_owned());
    }
    h_args.push("VarKayoHooks:SortVal{}".to_owned());
    h_call.push("VarKayoHooks:SortVal{}".to_owned());
    let pred = kctx.lower_expr(body, Some(&TypeExpr::Bool));
    let hsorts = repeat_sort("SortVal{}", h_args.len());
    let _ = writeln!(
        kctx.extra_decls,
        "  symbol {run_helper}{{}}({hsorts}) : SortVal{{}} [function{{}}()]"
    );
    let _ = writeln!(
        kctx.extra_axioms,
        "  axiom{{R}} \\implies{{R}}(\\top{{R}}(), \\equals{{SortVal{{}}, R}}({run_helper}{{}}({}), {pred})) [priority{{}}(\"50\")]",
        h_args.join(", ")
    );
    let _ = writeln!(
        out,
        "  axiom{{R}} \\implies{{R}}(\\top{{R}}(), \\equals{{SortVal{{}}, R}}({sym}{{}}(LblListNil{{}}(), VarKayoHooks:SortVal{{}}), LblValBool{{}}(\\dv{{SortBool{{}}}}(\"true\")))) [priority{{}}(\"40\")]"
    );
    let _ = writeln!(
        out,
        "  axiom{{R}} \\implies{{R}}(\\top{{R}}(), \\equals{{SortVal{{}}, R}}({sym}{{}}(VarTr:SortVal{{}}, VarKayoHooks:SortVal{{}}), {run_helper}{{}}({}))) [priority{{}}(\"50\")]",
        h_call.join(", ")
    );
}

fn emit_kore_test_main(
    out: &mut String,
    emitted_syms: &mut BTreeSet<String>,
    kctx: &mut KoreEmitCtx<'_>,
    core: &CoreProgram,
) {
    let Some(test) = core.tests.first() else {
        return;
    };
    if !emitted_syms.insert("LblTestMain".to_owned()) {
        return;
    }
    let saved = kctx.snapshot();
    let mut hooks_term = "LblHookNil{}()".to_owned();
    for hb in &test.hook_binds {
        let a = kctx.lower_hook_args_list(&hb.args);
        let r = kctx.lower_expr(&hb.result, None);
        hooks_term = format!(
            "LblHookBind{{}}(\\dv{{SortString{{}}}}(\"{}\"), \\dv{{SortString{{}}}}(\"{}\"), {a}, {r}, {hooks_term})",
            hb.hook, hb.op
        );
    }
    let test_helper = kctx.fresh_sym("TestBody");
    let body = kctx.lower_expr(&test.body, None);
    let _ = writeln!(
        kctx.extra_decls,
        "  symbol {test_helper}{{}}(SortVal{{}}) : SortVal{{}} [function{{}}()]"
    );
    let _ = writeln!(
        kctx.extra_axioms,
        "  axiom{{R}} \\implies{{R}}(\\top{{R}}(), \\equals{{SortVal{{}}, R}}({test_helper}{{}}(VarKayoHooks:SortVal{{}}), {body})) [priority{{}}(\"50\")]"
    );
    out.push_str("  symbol LblTestMain{}() : SortVal{} [function{}()]\n");
    let _ = writeln!(
        out,
        "  axiom{{R}} \\implies{{R}}(\\top{{R}}(), \\equals{{SortVal{{}}, R}}(LblTestMain{{}}(), {test_helper}{{}}({hooks_term}))) [priority{{}}(\"50\")]"
    );
    kctx.restore(saved);
}

/// Repeat `sort` `count` times separated by `, `.
#[must_use]
pub fn repeat_sort(sort: &str, count: usize) -> String {
    vec![sort; count].join(", ")
}

/// Sanitize an identifier into KORE-safe alphanumeric text.
#[must_use]
pub fn sanitize_id(raw: &str) -> String {
    let mut out = String::with_capacity(raw.len());
    for ch in raw.chars() {
        if ch.is_ascii_alphanumeric() {
            out.push(ch);
        } else {
            out.push('X');
        }
    }
    if out.is_empty() {
        out.push('Z');
    }
    out
}

/// Escape a string for a KORE `\dv{SortString{}}("...")` literal.
#[must_use]
pub fn escape_kore_str(raw: &str) -> String {
    let mut out = String::with_capacity(raw.len());
    for ch in raw.chars() {
        match ch {
            '\\' => out.push_str("\\\\"),
            '"' => out.push_str("\\\""),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c => out.push(c),
        }
    }
    out
}
