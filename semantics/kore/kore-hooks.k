requires "kore-decls.k"

module KORE-NATIVE-HOOKS
  imports KORE-NATIVE-DECLS

  // ================================================================ 9. hooks: the INT and BOOL hooks (H0, H1, H2)
  //
  // native/HOOK-PLAN.md section 4 (a), (b) and (e), slice H1, which widens H0's INT.add (section 3).
  // A right side or the start may write a \dv of a sort declared with the sort hook INT.Int or
  // BOOL.Bool, and may apply a symbol that is one of the total INT and BOOL hooks (the table,
  // hookSig, section 11) at the sorts K's text states it at. The application's value is the hook's
  // at its arguments' values, written back as a \dv of the symbol's result sort in its one spelling.
  // A \dv of another sort (a left side's too, H3), any other hooked symbol and a hook at a failing
  // signature stay unsupported at the gate (fnTerm, section 6), each with its construct's ticket
  // (section 10). Since INTB2 a hook is applied, and a \dv read as a value, wherever it stands, an
  // equation's premise and right side included (rules t405-hook-anywhere, section 7, and
  // t405-dv-anywhere, section 16): t405 (A) and (D) name no place. The partial INT hooks by the same table, guarded (section
  // 11, "H2", INT.powmod by t203's statement); KEQUAL.eq and .ne (section 11, "H3"); KEQUAL.ite at an instance (KEQSLICE, section 16). INT.rand and INT.srand are world-dependent hooks, read by their decision (KKWORLD, section 11).
  //
  // By attribute, never by name (kk:t405-hook-attribute [ruling.kore] (1) to (3)):
  //   - a symbol is the hook H where its declaration carries hook{}("H"), whichever keyword declares
  //     it (hooked-symbol or symbol), and every hook attribute it carries says so (hookIs, hookOf);
  //   - a sort is a domain's where its declaration carries the domain's sort hook, hook{}("INT.Int")
  //     or hook{}("BOOL.Bool"), whichever keyword declares it, and it has no sort parameter
  //     (domainSort). The reader keeps each sort's attributes beside each symbol's, by name, in
  //     <attrs> (sortAttrs): a valid text gives no sort and symbol one name (kk:t414).
  // A hook string with an escape is not decoded, so it names no hook read here.
  // The signature, t405 [ruling.kore] (2)'s test: the declaration has no sort parameter, and each
  // argument sort and the result sort is of the domain K's text states H at (hookSig: INT.le at
  // (Int, Int) : Bool, BOOL.not at (Bool) : Bool), h1Sym. A hook at other sorts is
  // kk:t207-hook-result-sort's point and keeps the answer it had (ticketAddSig for INT.add,
  // ticketHook for the others, at the gate). A sentence of the text that applies the symbol (an
  // equation axiom, an equality, a sentence this definition does not read: kk:t193-hook-eq-user's
  // and kk:t341-hook-eq-owise's points) is a premise beside the hook, which never blocks the hook's
  // answer (HOOKSENT at hookBy).
  //
  // A \dv{S}(L) of a domain is read (HOOK-PLAN 4 (a); t405 reasons (11), (13)), before any host call:
  //   - kstring(L) is its text, with its quotes (unquote); a backslash begins an escape, which no
  //     decoder here reads (litOf, dvLitEsc);
  //   - Int: an optional + or - and one or more of the digits 0 to 9, the digits' value in base ten,
  //     negated after - (intLit; String2Int read on the digits alone, inside the domain digitsOnly
  //     guards, section 1, domains.md:1820-1822): "7", "07", "+7" and "+007" are the one value 7;
  //   - Bool: exactly "true" or "false" (domains.md:1084, 1093-1094);
  //   - any other text has no denotation K's text states (dvLitNone): no fact of it is stated.
  // A hook's value is its operation's at the values (hookValue, section 11, by domains.md's prose):
  // INT.not, INT.and, INT.xor and INT.or at every Int (kk:t452-int-bitwise-twos-complement), and
  // andThenBool and orElseBool andBool's and orBool's where every argument has a value. It is written
  // back as \dv{R}("<Int2String(I)>"), \dv{R}("true") or \dv{R}("false"), R the symbol's result sort:
  // one spelling per value (domains.md:1822-1823), so a value is one pattern in a configuration and
  // in an end, built by string2token at KoreString (koreString) from KoreString's lexical syntax.


  // The attributes of each sort in scope, by name, added to the symbols' (symAttrs, "the theory of
  // $MODULE"): a List of KoreApp, read by the hook tests below.
  rule sortAttrs(.List, At) => At
  rule sortAttrs(ListItem(sort N:KoreId { _:KoreSortVars } `kore'Attrs`(Al:KoreAppList)) L, At)
    => sortAttrs(L, putAttrs(At, N, attrList(Al)))
  rule sortAttrs(ListItem(hooked-sort N:KoreId { _:KoreSortVars } `kore'Attrs`(Al:KoreAppList)) L, At)
    => sortAttrs(L, putAttrs(At, N, attrList(Al)))
  rule sortAttrs(ListItem(_) L, At) => sortAttrs(L, At) [owise]

  // hookIs(At, N, H): the declaration of the name N carries hook{}("H"), and every hook attribute it
  // carries is that one.
  // Read from the index where At has one (hookIdx, "attributes by name"): N's entry is the one H
  // hooksAre holds at, so hookIs holds of H exactly where N has an entry and it is H.
  // N's entry is compared with H as it stands (==K): a String S where hookIs read S ==String H, and
  // false where N has none (N, the default, is no String), as N in_keys gave (CASTSA). An entry of
  // another sort gives false too, the answer at no entry; "" in its place would give true at H = "".
  // The index entry is read once, with no in_keys test before it (as symHas, kore-theory.k): where
  // At has no index the default, N, is no Map, and the [owise] reads N's List, which is what the two
  // rules of an absent index gave: N's attributes where N is a key, and where it is not, attrsAt's
  // .List, at which hooksAre(.List, H, false) is false, the absent name's answer. An index entry
  // that is no Map is read as an absent index is, by the List (CASTSA); no text reaches one (the
  // attribute map's writer invariant beside idxIn).
  rule hookIs(At, N:KoreSymbolId, H) => hookIsIdx(At, N, H, At:Map [ attrIdx(hookIdx) ] orDefault N)
  rule hookIsIdx(_, N:KoreSymbolId, H, I:Map) => (I:Map [ N ] orDefault N) ==K H
  rule hookIsIdx(At, N:KoreSymbolId, H, _) => hooksAre(attrsAt(At, N), H, false) orBool (H =/=String "" andBool hookBeside(attrsAt(At, N)) ==String H) [owise]   // the index's entry, read from the List (hookPut, kore-theory.k)
  rule hooksAre(.List, _, B) => B
  // Whether A is a hook attribute in hook's form hook{}("H") is computed once (hooksAreAt binds it)
  // and each branch taken alone. The head hook in another form names no hook and states nothing
  // (a8's ruling ATTRFORM-2 of 2026-12-15; ATTR-UNREAD; hookAttrForm, kore-theory.k), so it is passed
  // as the list without it would pass: hook{}("INT.add") beside hook{}(inert{}()) is INT.add's
  // symbol, as hook{}("INT.add") alone is. Read by name, it failed hookAttrIs and the symbol was of no
  // hook. Alternative (MUTATIONS.toml hook-form-name-by-name): the head's name in any form.
  rule hooksAre(ListItem(A:KoreApp) L, H, B) => hooksAreAt(hookAttrForm(A), A, L, H, B)
  rule hooksAreAt(true, A, L, H, _) => hookAttrIs(A, H) andBool hooksAre(L, H, true)
  rule hooksAreAt(false, _, L, H, B) => hooksAre(L, H, B)
  rule hookAttrIs(`kore'App`(_:KoreSymbolId, .KoreSorts, `kore'Patterns`(S:KoreString, .KorePatterns)), H)
    => attrText(S) ==String H   // the decoded text (attrText, section 10; COLLWRITE)
  rule hookAttrIs(_, _) => false [owise]

  // A sort of the domain whose sort hook is D (INT.Int, BOOL.Bool), and a symbol that is an H1 hook
  // at t405 (2)'s signature: its hook by its attribute (hookOf), its sorts by the table (hookSig).
  rule domainSort(At, `kore'Sort'App`(N:KoreId, .KoreSorts), D) => hookIs(At, N, D) requires D =/=String "MINT.MInt"
  rule domainSort(At, `kore'Sort'App`(N:KoreId, `kore'Sorts`(_:KoreSort, .KoreSorts)), D) => hookIs(At, N, D)   // MINTSLICE: MInt{W}, one parameter
    requires D ==String "MINT.MInt"
  rule domainSort(_, _, _) => false [owise]
  rule h1Sym(Sy, At, F:KoreSymbolId) => sigPasses(At, Sy:Map [ F ] orDefault F, hookSig(hookOf(At, F))) orElseBool c1Sym(Sy, At, F) orElseBool undSym(Sy, At, F) orElseBool worldSym(Sy, At, F) orElseBool unitSym(Sy, At, F) orElseBool jsonSym(Sy, At, F) orElseBool printSym(Sy, At, F) orElseBool logStrSym(Sy, At, F) orElseBool s2jSym(Sy, At, F)   // orElseBool: each disjunct is a total head of (Sy, At, F) that the strict join evaluated, so it is defined and ends, and the lazy join gives the strict one's value (ANDSC3's condition; cost only); C1's hooks too (section 12); an undescribed hook, no signature tested (section 11, HOOK-UNDESCRIBED); a world-dependent hook (section 11, KKWORLD); IO.log and IO.traceTerm at K's signatures (section 11, IOUNIT); JSON.json2string at K's (section 11, JSONK); KREFLECTION.printKORE, no signature tested (section 11, PRINTKORE); JSON.string2json at K's (section 11, JSONS2J); RAT.add, RAT.mul and RAT.div at sorts that are not the library's (section 11, ratForeignSym, read by undSym)
    requires F in_keys(Sy)
  rule h1Sym(Sy, _, F:KoreSymbolId) => false requires notBool F in_keys(Sy)
  rule sigPasses(At, sym(.KoreSortVars, As:KoreSorts, R:KoreSort, _), hsig(Ds, D))
    => sigSort(At, R, D) andBool sortsAre(At, As, Ds)
  rule sigPasses(_, _, _) => false [owise]
  // The gate (fnTerm, section 6): an H1 hook at a passing signature (h1Sym), its
  // arguments read as fnTerm reads any (a \dv of a domain read, a variable on a rule's side, an
  // application the gate reads). A \dv's sort is the argument sort, by validity (pattern condition
  // 1b). fnTerm tests the head and reads the arguments once for every head kind (READCOST); the
  // former hookTerm, which read them a second time, is gone.
  // (H0's intAddTerm read INT.add at two arguments written as \dv only; H1 evaluates them, ev.)

  // An application in ev: an H1 hook wherever it stands (t405-hook-anywhere), its arguments
  // evaluated and the hook applied (hookApp); else as before, its arguments evaluated and the
  // symbol's kind applied (evApp). Dispatch by rule, so that each branch is taken alone.
  rule evAppAt(true, _, Cx, Sg, Stk, Th, F:KoreSymbolId, Ps:KorePatterns) => hookAt(c1Hook(hookOf(cxAt(Cx), F)), Cx, Sg, Stk, Th, F, Ps)   // H1's: hookApp (section 12)
  rule evAppAt(false, K:SymKind, Cx, Sg, Stk, Th, F:KoreSymbolId, Ps:KorePatterns) => evApp(K, Cx, Sg, Stk, F, evArgsAt(K ==K ctorKind, Cx, Sg, Stk, Th, F, Ps))

  // A literal of Int, from a decoded text (litOf): its value, or none (no literal of Int).
  rule escLit(true, _) => noIntLit    // a backslash of the decoded text (from \\): no character of an Int literal
  rule intLit(S) => noIntLit requires S ==String ""   // H0b: tested before findString, whose index 0 is off an empty string's domain
  rule escLit(false, S) => signedLit(substrString(S, 0, 1), substrString(S, 1, lengthString(S)))   // no escape
  rule intLit(S) => escLit(findString(S, "\\", 0) >=Int 0, S) requires S =/=String ""   // escLit(B, S): S holds a backslash
  rule signedLit(C, D) => digitsLit(D, false) requires C ==String "+"
  rule signedLit(C, D) => digitsLit(D, true) requires C ==String "-"
  rule signedLit(C, D) => digitsLit(C +String D, false) requires C =/=String "+" andBool C =/=String "-"
  rule digitsLit(D, false) => intVal(String2Int(D)) requires digitsOnly(D)
  rule digitsLit(D, true) => intVal(0 -Int String2Int(D)) requires digitsOnly(D)
  rule digitsLit(D, _) => noIntLit requires notBool digitsOnly(D)

  // An H1 hook F at its arguments' values: the hook's answer, whether or not a sentence of the text
  // applies F (HOOKSENT, at hookBy): its value where each value is a literal of its domain, the
  // unnamed or held application where the hook leaves the value open; else the hook's ticket
  // (section 11): argTicket where a value is no \dv, litTicket where a \dv holds a backslash or no
  // literal. An argument with no value leaves none (kk:t10-fn-innermost). A sentence decided false of
  // the hook still gives no model where the run applies F (hbFalseBy).
  rule resultOf(sym(_, _, R:KoreSort, _)) => R
  rule resultOf(ali(_, _, R:KoreSort)) => R
  // A symbol map entry read as a KItem (CASTS1, the writer invariant beside readSentence): its
  // result sort. A KoreSort carries no ticket, so the case of no SymDecl gives resultAt's answer
  // where no declaration is (k-rust-a8's ruling 1 of 2026-12-04): reached by no text, since every
  // entry is a SymDecl and every key read is one.
  rule resultIn(D:SymDecl) => resultOf(D)
  rule resultIn(_) => kitemSort() [owise]
  // An evaluation at a symbol map entry read as a KItem (CASTS1): the value where the entry is a
  // SymDecl, the invariant ticket otherwise (k-rust-a8's ruling 1 of 2026-12-04; no text reaches it).
  rule declEv(_:SymDecl, E:EvRes) => E
  rule declEv(_, _) => evStop(unsupported(ticketOffSort())) [owise]
  // hookApp, lookupAt, listVal's LIST.size and silentAt read F's result sort under declEv (CASTS2):
  // an entry that is no SymDecl answers unsupported:invariant-off-sort, so resultIn's kitemSort() decides
  // nothing; no text reaches that case (the writer invariant beside readSentence).
  rule hookApp(Cx, F:KoreSymbolId, argVals(Vs:KorePatterns))
    => declEv(cxSy(Cx)::Map [ F ] orDefault F, hookRestBy(F, Vs, declSilentEv(oneValueWhy(cxFa(Cx), F) ==K noWhy, hbFalseBy(hbFalseIn(cxEqs(Cx, F)) orBool hbFalseIn(cxEqualities(Cx, F)),
              hookNoValueIn(oneValueWhy(cxFa(Cx), F) ==K noWhy, totalUnwritten(cxFa(Cx), F, .KoreSorts), fnAxiomAlone(cxFa(Cx), F, .KoreSorts), totalWritten(cxFa(Cx), F, .KoreSorts),
              atWidthIn(cxAt(Cx), hookBy(true,   // atWidthIn: MINTCENSUS, section 11; true: no sentence blocks the hook's answer (HOOKSENT, at hookBy)
              hookOf(cxAt(Cx), F), resultIn(cxSy(Cx)::Map [ F ] orDefault F),
              tokArgs(tokDomOf(cxAt(Cx), cxSy(Cx), F), tokCount(oneValueWhy(cxFa(Cx), F) ==K noWhy, fnAttr(cxAt(Cx), F)), hookOf(cxAt(Cx), F),   // STR2TOK, section 17
                unnTotal(oneValueWhy(cxFa(Cx), F) ==K noWhy, hookArgsOf(cxFa(Cx), F, hookOf(cxAt(Cx), F), Vs))))))))))
    requires F in_keys(cxSy(Cx))
  // A hook's no value that the text states (hNoValueStated, section 11: kk:t174-chr-off-range's, settled,
  // read through kk:t405-hook-attribute [ruling] (B): where K's text states the operation has no value,
  // the production has none), at F(Vs). The Bool is the one-value test the site hands unnTotal too
  // (oneValueWhy, or oneValueAt at an instance): at a hooked symbol it holds only where a sentence of
  // the text states F's one value (a written one-value sentence, an attribute the decided defaults
  // read as one: functional{}(), injective{}(), or total{}() beside function{}(), kk:t465-total-with-function
  // read through kk:t405-hook-attribute [ruling.kore] (1)'s bridge, rule
  // [t465-bridge-attributes-signature]; a8's existence basis (e), 2026-12-02). Where it does not hold, F(Vs) denotes nothing, vals(.List), as at hNoValue. Where
  // it holds, the text's written facts state two things of F(Vs): no element, by the hook, and exactly
  // one, by the one-value sentence (introduction-to-matching-logic.tex:960-964). No subset of the
  // result carrier is both, so no interpretation of F satisfies them and the text has no model
  // (the model definition alone, tex:704-713): nomodel(kk:t836-written-facts-no-denotation), whose
  // construct is written value facts that leave an application no allowed denotation (its reason
  // (4a'), a8's ruling of 2026-12-01: its clauses are instances, not its boundary; its clause (c) is
  // this shape with an equation's empty right side in place of the hook's stated absence). t174 and
  // t405 (B) supply the premise, the stated absence, and are not named (a8: the end names the entry
  // that states the no model). kk:t296-total-silent-hook does not reach it: the text is not silent
  // at F(Vs) (a8, CHRTOTALFIX). The marker evHookNoValueStated never leaves hookApp, silentAt or
  // mintParamAt, each of which reads it here.
  // Which entry the end names (HOOKNV; k-rust-a8 relaying KCore's ruling by role, 2026-12-05). The
  // no model rests on two premises at F(Vs), the stated absence (no element) and a one-value fact
  // (exactly one element); the entry named is the one whose statement supplies the one value, as
  // NAMEPREC named them at the retired whole-text rule t465-hook-no-value-no-model. The second Bool,
  // totalUnwritten, says whether F is a total function whose one value no written sentence states:
  // function{}() beside total{}() at a declaration with no sort parameters (totalFunction, section
  // 3) or, at an instance, on the declaration, whose attributes are every instance's (totalFnAttrs,
  // as rule t465-total-function-instance reads them), and no one-value sentence of F written (F in
  // Fu; at an instance, instHeld: written at the instance or a schema of it).
  //   - A written one-value sentence: kk:t836-written-facts-no-denotation's clause (c) is exactly
  //     this shape, the hook's stated absence beside a written sentence's exactly one element, so t836
  //     is named (rule t836-hook-no-value-no-model). Where the declaration is also a total function's
  //     (function{}() beside total{}(); totalWritten, the fourth Bool), t465 states the same one value
  //     with no reading, so two routes of equal rank (neither needs a reading) reach the no model, and
  //     the end names the union {t465, t836} (KCore, 2026-12-05, KDHOOKTOTAL; rule
  //     hooknv-written-total-both, totalBeside; native/controls/c4110-chrrec-t174-chr-written-one-value:
  //     chr with function{}(), total{}(), functional{}() and its sentence written, {t465, t836}).
  //   - Else a total function: kk:t465-total-with-function (settled, form means) states exactly one
  //     value at every argument, total{}() the lower bound and function{}() the upper, under every
  //     reading of every point (kk:t397-functional-attribute-alone's included, so a functional{}()
  //     beside them changes nothing), and its reason (5) states that a fact giving the symbol no value
  //     at some argument leaves the text no model. That one value is no written sentence, and t836's
  //     clause (c) does not reach a no value beside it (t836 reason (6), "Narrowed (the hook form)":
  //     the no model is the entry's that states the one value), so t465 is named alone (rule
  //     t465-hook-no-value-total-no-model; native/controls/c5340-hooknv-t465-total-get-past-end).
  //   - Else functional{}() under t397's decided functional-axiom (oneValueWhy's rule
  //     t397-functional-attribute-meaning; t397-functional-instance at an instance): t836's clause
  //     (c) through functional{}() names the no model (rule t836-hook-no-value-no-model), and t397,
  //     a value count, is recorded, not named: the end opens its strict form on t397 and lists
  //     functional-attribute-meaning among the default end's defaults (kore.k has no channel that
  //     records a reading in the answer, section 18's C5101 note;
  //     native/controls/c1346-t836c-t397-functional-get-past-end).
  // injective{}() gives no one value under kk:t493-injective-attribute-alone's decided
  // injectivity-unless-equated (injectiveOneValue, section 3), so it reaches neither rule. The stated
  // absence is a settled entry's at every h2NoneStated site (section 11), so it records no reading.
  // The alternatives: mutation t836-hook-no-value-no-model-unread, the clash read as no value, F(Vs)
  // empty and the rule that holds it giving no successor; mutation t465-hook-no-value-total-named-t836,
  // the total function's no model named by t836, as before HOOKNV; mutation
  // hooknv-written-sentence-unread, a total function named t465 alone beside a written sentence too;
  // mutation hooknv-written-total-union-dropped, a total function's written sentence named t836 alone,
  // as before KDHOOKTOTAL.
  rule hookNoValueIn(B:Bool, T:Bool, _, W:Bool, evHookNoValueStated) => totalBeside(W, hookNoValueBy(B, T))
  rule hookNoValueIn(_, _, _, _, E) => E [owise]
  // A written one-value sentence of a total function (KDHOOKTOTAL; KCore, 2026-12-05): the written
  // sentence's no model is t836's (clause (c)) and the one value function{}() beside total{}() states
  // is t465's (its reason (5)), each with no reading, so the end names both. W holds only where
  // B holds and T does not (totalWritten and totalUnwritten part on the written test), so the no
  // model it meets is t836's from hookNoValueBy or hookNoValueDecBy; any other result passes.
  rule [hooknv-written-total-both]: totalBeside(true, evNoModelAt(S:Set)) => evNoModelAt(S |Set SetItem(totalWithFnEntry()))
  rule totalBeside(_, E) => E [owise]
  rule [hooknv-total-written]: totalWritten(facts(Fu, _, _, At, Sy), F:KoreSymbolId, .KoreSorts)
    => totalFunction(Sy, At, F) andBool F in Fu
  rule [hooknv-total-written-instance]: totalWritten(facts(Fu, _, _, At, _), F:KoreSymbolId, `kore'Sorts`(S:KoreSort, Ss:KoreSorts))
    => totalFnAttrs(At, F) andBool instHeld(Fu, At, F, `kore'Sorts`(S, Ss))
  rule [t836-hook-no-value-no-model]: hookNoValueBy(true, false) => evNoModelAt(SetItem(writtenFactsNoDen()))   // the no model's ids, a Set (NOMODELSET); t836's one name, section 7
  rule [t465-hook-no-value-total-no-model]: hookNoValueBy(true, true) => evNoModelAt(SetItem(totalWithFnEntry()))   // t465 alone (HOOKNV)
  rule hookNoValueBy(false, _) => vals(.List)
  rule [hooknv-total-unwritten]: totalUnwritten(facts(Fu, _, _, At, Sy), F:KoreSymbolId, .KoreSorts)
    => totalFunction(Sy, At, F) andBool notBool F in Fu
  rule [hooknv-total-unwritten-instance]: totalUnwritten(facts(Fu, _, _, At, _), F:KoreSymbolId, `kore'Sorts`(S:KoreSort, Ss:KoreSorts))
    => totalFnAttrs(At, F) andBool notBool instHeld(Fu, At, F, `kore'Sorts`(S, Ss))
  // A hook's no value that a registry row decides (hNoValueDecided, section 11: the text leaves the
  // point open and the row picks a reading that gives F(Vs) no element), at F(Vs). Where nothing
  // states F's one value, the decided no value is the answer: F(Vs) denotes nothing, vals(.List).
  // Where something states it, the default end is no model (REACH: KCore's reading, checked by the
  // owner's k-rust-a8 against kk:t441-mint-division-by-zero, kk:t447-replaceat-memset-negative-start,
  // kk:t296-total-silent-hook and the controls c4111, c4247 and c4262, 2026-12-05). The
  // [default_end] is the end under the registry's defaults (../SCHEMA.md 2.3), and a registry row is
  // a flat reading: under it F(Vs) has no element, and the one value stated beside it gives F(Vs)
  // exactly one; no subset of the result carrier is both (introduction-to-matching-logic.tex:704-713,
  // 960-964), so under the default assignment no interpretation satisfies the text. Neither side
  // carries a scope clause that keeps the other out: t441's and t447's no-value are stated of the
  // hook with no scope over total or one-value declarations ("None of the four is total" describes
  // K's library), and t296 (4) rejects t296's own reading entry-wide while its (5) limits t296 to
  // points where no prose states a value, so t296 is no yield of another entry's decided reading.
  // The stated one value is a written one-value sentence (basis (a)), total{}() beside function{}()
  // (kk:t465-total-with-function, basis (e)), or functional{}() under
  // kk:t397-functional-attribute-alone's decided functional-axiom (basis (d)); the second Bool,
  // totalUnwritten, and the third, fnAxiomAlone (below), say which, as at hookNoValueBy above.
  // The entry the end names is the one that supplies the one value, by role, as HOOKNV names a stated
  // no value's (hookNoValueBy above):
  //   - total{}() beside function{}() and no written sentence: t465 alone, whose reason (5) states
  //     that a fact giving its symbol no value at some argument leaves the text no model (rule
  //     t465-decided-no-value-total-no-model; native/controls/c4262-hoursland5-t441-udiv-instance-
  //     total-zero, udiv{W} at a zero divisor under mint-division-by-zero = no-value);
  //   - a written one-value sentence: kk:t836-written-facts-no-denotation's clause (c) in its hook
  //     form (rule t836-decided-no-value-written-no-model; the H2NONE controls c4216 to c4256), and
  //     t465 beside it where the declaration is a total function's too (totalBeside, above:
  //     native/controls/c4111-chrrec-t802-chr-surrogate-written-one-value, chr(55296) under
  //     string-surrogate-code-points = scalar-values-only, {t465, t836}; that text has no model under
  //     every reading, since its written sentence and total{}() give chr a value at -1 too, where
  //     kk:t174-chr-off-range, settled, states none, though kore.k meets the clash only at the
  //     application the run reaches);
  //   - functional{}() alone under t397's functional-axiom (KDC1345): t836's clause (c) through
  //     functional{}() (its reason (6), "Through functional{}()"; rule
  //     t836-decided-no-value-fn-axiom-no-model; native/controls/c1345-t836c-t397-functional-replaceat-
  //     negative-start and native/controls/c5342-kdc1345-t836c-t397-decided-replaceat-unnamed-unread).
  //     It answers as the written arm does; its own rule keeps KDC1345's mutant apart.
  // The row's reading, and t397's where it states the one value, is recorded, not named: the end lists
  // it among its defaults and opens its strict form on its entry (kore.k has no channel that records a
  // reading in the answer, section 18's C5101 note). The unnamed value stays where it comes from
  // silence (t296 itself, a total hooked symbol whose prose states nothing: hUnnamed, which never
  // reaches this marker) or from a decided some-value row (hUnnamed written at the row's rule, as
  // t834-json2string-object-non-entry-converted): neither is a decided no value.
  // The marker evHookNoValueDecided never leaves hookApp, silentAt or mintParamAt.
  // The alternatives: mutation reach-decided-no-value-yields-taken, the decided no value yielding to
  // the written one value, F(Vs) the unnamed application (the reading REACH reverses); mutation
  // t802-decided-no-value-unnamed-unread, the clash read as no value, F(Vs) empty and the rule that
  // holds it giving no successor; mutation kdc1345-decided-fn-axiom-unnamed-taken, the yield at the
  // one value functional{}() alone states; mutation t441-total-declared-unread (section 11), the
  // decided no value read as the unsorted one, empty at a total function too.
  rule hookNoValueIn(B:Bool, T:Bool, A:Bool, W:Bool, evHookNoValueDecided) => totalBeside(W, hookNoValueDecBy(B, T, A))
  // totalUnwritten and fnAxiomAlone exclude each other (totalFunction, totalFnAttrs), so the arms are apart.
  rule [t465-decided-no-value-total-no-model]: hookNoValueDecBy(true, true, _) => evNoModelAt(SetItem(totalWithFnEntry()))   // t465 alone (REACH, by HOOKNV's role)
  rule [t836-decided-no-value-written-no-model]: hookNoValueDecBy(true, false, false) => evNoModelAt(SetItem(writtenFactsNoDen()))   // t836 alone (REACH)
  rule [t836-decided-no-value-fn-axiom-no-model]: hookNoValueDecBy(true, false, true) => evNoModelAt(SetItem(writtenFactsNoDen()))   // t836 alone (KDC1345)
  rule hookNoValueDecBy(false, _, _) => vals(.List)
  // Whether F's one value is stated by functional{}() alone (KDC1345): the guards of oneValueWhy's
  // rule t397-functional-attribute-meaning (section 3) beside notBool totalFunction, and at an
  // instance those of oneValueAt's rule t397-functional-instance beside notBool totalFnAttrs
  // (section 16), so a declaration with total{}() beside function{}() is t465's whether or not it
  // carries functional{}() too (as totalUnwritten reads it above).
  rule [kdc1345-fn-axiom-alone]: fnAxiomAlone(facts(Fu, _, _, At, Sy), F:KoreSymbolId, .KoreSorts)
    => notBool (oneValueStated(F in Fu, Sy, At, F) orBool injectiveOneValue(At, F) orBool fcOneHeld(Fu, F))
       andBool symHas(At, F, #token("functional", "KoreId")) andBool notBool totalFunction(Sy, At, F)
  rule [kdc1345-fn-axiom-alone-instance]: fnAxiomAlone(facts(Fu, Di, In, At, Sy), F:KoreSymbolId, `kore'Sorts`(S:KoreSort, Ss:KoreSorts))
    => notBool (instHeld(Fu, At, F, `kore'Sorts`(S, Ss)) orBool injValAt(facts(Fu, Di, In, At, Sy), F, `kore'Sorts`(S, Ss)))
       andBool symHas(At, F, #token("functional", "KoreId")) andBool notBool totalFnAttrs(At, F)
  // A hook's point decided rest (h2Rest, section 11): F(Vs) is none or one element, as each
  // interpretation gives, and the run carries the application itself, a residual of unknown
  // definedness, as [t13-rest] does at an uncovered function (section 7). The marker evHookRest never
  // leaves hookApp. The fork that residual asks for marks the application (pResid in Sg), and on the
  // rerun hookAtBy (section 11) gives it as its own value before the hook is asked again, as apply
  // does for a function (section 7).
  rule hookRestBy(F:KoreSymbolId, Vs:KorePatterns, evHookRest) => residual(F, Vs, resUnknown)
  // A hook's value the text states as one element and names no datum of (FLOATSLICE's hUnnamed):
  // the application itself, the unnamed value (unnamedValue, kk:t14-total-no-equation's shape). The
  // marker evHookUnnamed never leaves hookApp either.
  rule hookRestBy(F:KoreSymbolId, Vs:KorePatterns, evHookUnnamed) => unnamedValue(F, Vs)
  // A hook at an argument the text states no value of (KDADDLIT, section 11: hargsHeld, a \dv with
  // no literal of its sort): the application itself, F(Vs). Unlike the unnamed value it rests on no
  // one-value fact, and unlike a residual it carries no mark: its arguments hold the \dv, whose
  // one-value fact the step reads where it reads any value's (valuesIn walks the arguments; litWhy's
  // dvLitNone, the missing fact's answer), so nothing is decided of it that the text does not state.
  // kk:t405-hook-attribute (11)-(13) at Int, Bool and Bytes; kk:t815-dv-outside-domain's decided
  // default no-sentence elsewhere (dvNone, section 11). The marker evHookHeld never leaves hookApp.
  rule [t815-hook-held]: hookRestBy(F:KoreSymbolId, Vs:KorePatterns, evHookHeld) => vals(ListItem(`kore'App`(F, .KoreSorts, Vs)))
  rule hookRestBy(_, _, E) => E [owise]
  // A hook's point that no sentence of K's text describes (FLOATNAN, k-rust-a8's rulings of
  // 2026-11-30, "existence before unnamed"): the hook's own sentences state no value at these
  // arguments, so only the declaration constrains the application, as at a hook described nowhere
  // (kk:t405-hook-attribute reason (14)). Where the text writes the symbol's one-value fact (oneValueWhy
  // noWhy: the functional axiom kompile writes for a symbol declared total; the attribute total{}()
  // alone is not read) the application is exactly one element no sentence names
  // (kk:t296-total-silent-hook): the unnamed application, as hUnnamed. Where it writes none, the
  // symbol a function, it has at most one value, and whether it has one is
  // kk:t468-rand-uuid-results's point (t405 (14)), decided rest (registry parameter
  // random-and-uuid-results): the residual, as hRest. hookValue answers hDeclSilent at such a point
  // (fExpo, fRnd, fPart, fAtan2Nan, fMaxMinNan at a NaN literal, section 15), and at BYTES' and MINT's
  // points no sentence names the Bytes of while K's declaration is total (BYTES1: MInt2Bytes off width
  // 256, Int2Bytes at a negative length, String2Bytes above 255, Bytes2Hex at a letter digit; section
  // 11); the readers of a hook's value that hold the symbol's one-value fact decide it: hookApp
  // (declSilentEv), silentAt and mintParamAt (declSilentEv at the instance's fact, oneValueAt, section
  // 16), headHValAt (declSilentHV) and hookUnnamedAt (declSilentUnn, the head's one value, section 12).
  rule encodeH(_, hDeclSilent) => evHookDeclSilent
  rule [t296-declared-one-unnamed]: declSilentEv(true, evHookDeclSilent) => evHookUnnamed
  rule [t468-declared-none-rest]: declSilentEv(false, evHookDeclSilent) => evHookRest
  rule declSilentEv(_, E) => E [owise]
  rule hookApp(_, _, argNone) => vals(.List)
  rule hookBy(true, H, R:KoreSort, hargs(L)) => encodeH(R, hookValue(H, L))
  // A sentence of the text applying a hooked F (HOOKSENT; a8's ruling of 2026-12-14, (a), after the
  // Fable report <review-probe>). The hook gives F its value at every argument in
  // every model of the text (kk:t405-hook-attribute A), and each sentence of the text is a premise
  // beside it (kk:t193-hook-eq-user, kk:t341-hook-eq-owise). Let S be a sentence that applies F and
  // that kore.k keeps (one it does not decide true or false of the hook) or does not read (cxUnread).
  // Every model of the text T is a model of T without S: Mod(T) is a subset of Mod(T \ S). An end
  // that claims something of every model (finals, residuals and conditioned finals among them,
  // nomodel, unwritable: OBLIGATIONS.md T3; ../SCHEMA.md 2.3, the finals row) and holds in every
  // model of T \ S holds in every model of T, vacuously where T has none. So the hook's answer
  // stands whatever S states: its value where it decides one, and the unnamed application, the
  // rest, the held application or the value nearest a tie where it leaves the value open, each of
  // which is F's application in every model of T \ S and so in every model of T. Where S names
  // such a value the end is less decided than the text allows, never false. Every caller passes
  // hookBy true (hookApp, silentAt and mintParamAt through plainHook, which is true), so hookBy's
  // false case, rule [hookeq-p3-hook-decides], and hookDecided, which it alone reached, are removed
  // (the mutation rows hookeq-p3-guard-kept, hook-sentence-blocks-hook-value and
  // hook-sentence-blocks-collection carry them where they restore a blocking test). Only undetermined claims that models exist; each rule that writes it shows
  // its pair of models satisfies every stated sentence, a kept or unread one included (kore-step.k
  // section 5a, heldOne: heldFree, appStated, heldSplitStated; paramEnd's widthFacts; t411's
  // svOneValues in kore-theory.k). A sentence decided false of the hook still gives no model where
  // the run applies F (hbFalseBy). Before HOOKSENT, F's answer here was eqTicket where the hook
  // left the value open (HOOKEQP3, k-rust-a8's ruling of 2026-12-10 on c4141) and at every
  // collection, KEQUAL.ite, MInt-width and substitution site (plainHook). Alternative: mutation
  // hook-sentence-blocks-hook-value, that answer restored here.
  // An Int value written back: \dv{R}("<Int2String(I)>"), its one spelling.
  rule intDv(R:KoreSort, I) => \dv { R } ( koreString("\"" +String Int2String(I) +String "\"") )

  // ---------------------------------------------------------------- a BOOL hook's own sentences (HOOKEQB)
  //
  // An equation axiom or an equality (section 6) of a symbol F that is a BOOL hook at its signature
  // (hbHookSym: h1Sym, and F's hook one of BOOL's rows of hookValue) is a sentence of the text
  // about F beside the value the hook gives F at every argument (kk:t405-hook-attribute A). It
  // defines nothing anew: it is true or false of those values (kk:t193-hook-eq-user (3),
  // kk:t237-hook-eq-owed, kk:t341-hook-eq-owise (5)). A variable of a sort hooked BOOL.Bool ranges
  // over true and false and no other element (kk:t405-hook-attribute (D)), so a sentence whose every
  // variable is of such a sort is decided by its finitely many valuations, each variable at true and
  // at false (hbRhos). At each valuation its premise, the application F(T1..Tn) and its right side
  // are read by the hooks alone: a variable its value, a \dv of Bool its literal (litOf), an
  // application of a BOOL hook at its signature its hook's value (hookValue, the host's), and
  // \and(T, \top) T's value (hbTerm); of the premise, \top holds, an \and holds where every conjunct
  // does and fails where one fails, and \in(X, T) and \equals(A, B) hold exactly where the two values
  // are one (hbPred). Where the premise holds, the sentence is true there exactly where the value of
  // F(T1..Tn) is its right side's. An equation axiom is read under its number (KDRANKBOOL;
  // kk:t12-eq-priority-owise [ruling.kore], the priority restriction of equations): where the
  // written sentence is false or open at a valuation and an equation axiom of the same f of a
  // smaller number applies there, the sentence states nothing there (hbRanked, rule
  // t12-hook-eq-ranked); so does the same axiom held as an equality of its right side's head.
  //   - True at every valuation: the sentence states nothing the hook does not, and is dropped from
  //     F's list (rule t193-hook-eq-true-adds-nothing); where every one is, the hook gives F's value
  //     (hookApp), as at a hook no sentence applies.
  //   - False at one: the text states two values of one application there, and has no model
  //     (kk:t340-hook-eq-values, settled, form no-model; kk:t237-hook-eq-owed (4)). One such sentence
  //     is enough, whatever F's others state (t340 (5)): F's list gains hookEqFalse, beside the
  //     sentences kept (rule t340-hook-eq-false; hbSet, since HOOKEQSET). The text then has no model
  //     whatever the run applies, which is P3's: from KDEQOFF to P3CUT2 a whole-text check answered
  //     it before the start was read; since, a run answers nomodel(kk:t340-hook-eq-values) where it
  //     applies F (hookApp, rule t340-hook-eq-false-no-model).
  //   - Otherwise (a variable of another sort, Int's among them, or a form the hooks do not read,
  //     such as an owise premise's \not or a right side's ensures, at a valuation no equation of a
  //     smaller number covers; or a number t12 leaves open): kept. Deciding it true needs a symbolic
  //     check; whether it is true is P3's, and a kept sentence only removes models, so hookApp
  //     answers the hook's answer beside it (HOOKSENT, at hookBy).
  // Since HOOKEQ1 the same holds of a total INT hook's own sentence (intTotalHook, hbHookSym: INT.add,
  // INT.mul, INT.le and the others hookValue gives at every integer; kk:t193-hook-eq-user (3),
  // kk:t237-hook-eq-owed (4), kk:t341-hook-eq-owise (5) rule exactly these, at INT.add), and an
  // application of one inside a sentence is read by its hook too: a \dv of a sort hooked INT.Int is
  // its integer (rule t405-hook-eq-int-literal), and F(T1..Tn) and the right side are one value
  // where they are one integer (rule t340-hook-eq-int-values).
  // Since HOOKEQ2 a variable of a sort hooked INT.Int is admitted too (hbVarsOwn, at most four of
  // them): it ranges over every integer, so no finite set of valuations shows the sentence true, but
  // one valuation shows it false. Each such variable is read at a few integers (rule
  // t340-hook-eq-int-witnesses); where the sentence fails at one, that valuation is a witness and the
  // text has no model (kk:t340-hook-eq-values (1), (2): X +Int 1 => X fails at 0); where it holds at
  // all of them it is kept (rule t340-hook-eq-witness-not-proof): deciding it true needs a symbolic
  // check, which is P3's, so hookApp answers the hook's answer beside it (HOOKSENT, at hookBy).
  // A sibling's variables, read for the priority restriction (hbSibVs), stay Bool's alone.
  // Since HOOKEQ4 LIST's unit, element, concat and size at the library's signature are read too
  // (hbListHook, hbList: list values hSeq, compared item by item in order, rule t34-hook-eq-list-values),
  // so a ground sentence of them is decided here; a variable of a List sort is not admitted (hbVarsOwn),
  // and a List concatenation's sentence with one is read by witness after ccKeep (hlKeep, below).
  // Since HOOKEQSET SET's unit, element and concat at the library's signature are read too
  // (hbSetHook, hbList: set values hSet, compared by their items whatever the order, rule
  // t34-hook-eq-set-values), and an application of SET.concat at two sets with an item in common has no
  // value (hVoid, rule t35-hook-eq-set-overlap-void). A sentence one side of which has no value at a
  // valuation where the other has one is false there: at a ground sentence the no model is t836 (c)'s hook form, t35 its premise (k-rust-a8's Q39), not
  // t340's (verdict hbVoids, marker hookEqVoid, rule t35-hook-eq-set-void-fails); a Set concatenation's
  // sentence with a variable of the Set sort is read by witness in hlKeep, as a List's is.
  // Since HOOKSUP2 a division hook's application at a zero divisor has no value too (hDivNone), and a
  // sentence false where it meets an integer is false by kk:t31-int-division's absence (verdict
  // hbDivs, marker hookEqDiv, rule t31-hook-eq-int-div-zero-fails); its no model is t836's, t31 the premise (Q39).
  // Since T30 an absence passes through any application (hAbs, rule t30-hook-eq-strict-carry): a
  // sentence false where one side is such an application and the other has a value is false by the
  // absence's own entry and by kk:t30-hooks-strict (verdict hbStrict, its ids; marker hookEqStrict,
  // rule t30-hook-eq-strict-fails).
  // Since HOOKREAD-B2 a bit-range hook's application where kk:t201-int-bitrange states no value is
  // that absence, hAbs with t201's id (rule t201-hook-eq-int-bitrange-none), and a sentence false
  // where it meets a value is false by t201's absence (verdict hbStrict, marker hookEqBit); the no model
  // it records is t836's, t201 its premise (HOOKT836).
  // Each marker is added to F's list beside what is kept, and neither erases the other (k-rust-a8's
  // ruling of 2026-12-02 06:50, the union of the entries that state it).
  //   What is answered of them (corrected by lane HOOKFORM, blind round 3's B3HC-05). Since P3CUT2 no
  // whole-text check answers these no models. One marker is read: hookEqFalse, by hookApp (hbFalseIn,
  // section 1), which answers nomodel(kk:t340-hook-eq-values) where the run applies F (rule
  // t340-hook-eq-false-no-model). The other four, hookEqVoid (t35), hookEqDiv (t31), hookEqStrict (t30)
  // and hookEqBit (t201), record a no model that no rule answers: there is no rule
  // t836-hook-eq-bit-no-model, and no rule reads these four by name. A run that applies F there answers
  // the hook's answer beside the sentence (HOOKSENT, at hookBy), which holds vacuously, since the text
  // has no model (blind round 3's probes p42/p43, tdiv(1, 0) = 5, answer the hook's finals). The
  // markers stay on F's list, where they are list items like any kept sentence (hbSetTo keeps F's
  // entry), so removing them is a change of its own to measure, not dead-code removal; answering their
  // no model (t836 (c) in its hook form) is a precision lead, open.
  // Decided once, where the context is built (ctxOf), over the equation axioms and the equalities.
  // A polynomial sentence read by a degree bound (HOOKSUP, below hbEqnBy).
  rule hooksStrictEntry() => "kk:t30-hooks-strict"
  rule hookEqValues() => "kk:t340-hook-eq-values"
  rule boolHook(H) => H ==String "BOOL.not" orBool H ==String "BOOL.and" orBool H ==String "BOOL.andThen"
       orBool H ==String "BOOL.xor" orBool H ==String "BOOL.or" orBool H ==String "BOOL.orElse"
       orBool H ==String "BOOL.implies" orBool H ==String "BOOL.eq" orBool H ==String "BOOL.ne"
  // The total INT hooks (HOOKEQ1): hookValue's INT rows of section 11, each with a value at every
  // integer argument (domains.md's prose; kk:t452-int-bitwise-twos-complement for not, and, xor
  // and or), at hookSig's signatures. INT's partial hooks (h2Value's rows: tdiv, pow, shl, ...) are
  // not here; since HOOKSUP t31's four division hooks are read beside them (intDivHook, below), and a
  // sentence applying another partial one is kept (HOOKSENT, at hookBy: it does not block the hook).
  rule [t405-hook-eq-int-total]: intTotalHook(H) => H ==String "INT.not" orBool H ==String "INT.mul" orBool H ==String "INT.add"
       orBool H ==String "INT.sub" orBool H ==String "INT.and" orBool H ==String "INT.xor" orBool H ==String "INT.or"
       orBool H ==String "INT.min" orBool H ==String "INT.max" orBool H ==String "INT.abs" orBool H ==String "INT.le"
       orBool H ==String "INT.lt" orBool H ==String "INT.ge" orBool H ==String "INT.gt" orBool H ==String "INT.eq"
       orBool H ==String "INT.ne"
  // INT's four division hooks (HOOKSUP): kk:t31-int-division, settled, form hook-value, states each
  // one's value at every pair of integers whose divisor is not 0 (the quotient by t-division or by
  // Euclidean division, and the remainder), and no value at a zero divisor. So inside a hook's own
  // sentence an application of one is read by its hook too (hookValue's rows, h2Value at divDom):
  // an integer where the divisor is not 0, and at 0 no value, hDivNone (rule
  // t31-hook-eq-int-div-zero-none; HOOKSUP2). An equality holds at a valuation where its two sides
  // denote one set of elements (\equals): where one side is a division at a zero divisor, which
  // denotes none, and the other one an integer, which denotes one element, the sentence is false at
  // that valuation (rule t31-hook-eq-int-div-zero-fails and its mirror). A sentence whose premise
  // holds there (an axiom with premise \top states it at every valuation, the zero divisor
  // included) then leaves the text no model, kk:t836-written-facts-no-denotation's (c) in its hook form,
  // t31's absence at B = 0 its premise, recorded and not named, not t340's two values (k-rust-a8's Q39, 2026-12-11; HOOKSUP named t31: verdict hbDivs, marker
  // hookEqDiv, whose no model is t836's, beside t340's and t35's by the union where they hold too). Where the premise
  // fails at the zero divisor (hbAtBy's hBool(false)) the sentence states nothing there; where it
  // is not read (hNone) the valuation stays open. Both sides with no value hold there (both denote
  // none, rule t31-hook-eq-int-div-zero-holds). A division at a zero divisor inside another
  // application is carried since T30 (hbCons, hAbs, rule t30-hook-eq-strict-carry): that application
  // has no value either, by kk:t30-hooks-strict (1), and the ids are t31's and t30's.
  // INT.pow and INT.powmod are not here: their value at
  // B < 0 is a registry default (powNeg), which a no model of the text must not rest on.
  rule [t31-hook-eq-int-division]: intDivHook(H) => H ==String "INT.tdiv" orBool H ==String "INT.tmod"
       orBool H ==String "INT.ediv" orBool H ==String "INT.emod"
  // INT's two bit-range hooks (HOOKREAD-B): kk:t201-int-bitrange, settled, form hook-value, states
  // bitRangeInt(I, IDX, LEN) at every three integers with IDX >= 0 and LEN >= 0 (the LEN bits of I
  // from bit IDX, read unsigned: (I >>Int IDX) modInt (1 <<Int LEN)), and signExtendBitRangeInt at
  // IDX >= 0 and LEN >= 1 (the same bits read signed). So inside a hook's own sentence an application
  // of one is read by its hook too (hookValue's rows, h2Value at bitRangeDom and sextDom): there an
  // integer, compared as any other (rule t340-hook-eq-int-values). Elsewhere (IDX < 0, LEN < 0, and
  // for signExtendBitRangeInt LEN = 0) t201 states that the application has no value (bitRangeDom's
  // and sextDom's h2NoneStated, hookValue's hNoValueStated), and since HOOKREAD-B2 this reader reads
  // that absence as one: hAbs(SetItem(kk:t201-int-bitrange)), the absence with its entry's id (rule
  // t201-hook-eq-int-bitrange-none). An equality holds at a valuation where its two sides denote one
  // set of elements (\equals): where one side is such an application, which denotes none, and the
  // other one an integer, which denotes one element, the sentence is false at that valuation (hbAtBy's
  // t30-hook-eq-strict-fails, verdict hbStrict(SetItem(kk:t201-int-bitrange)), no t30 added: nothing
  // is carried through an application). A sentence whose premise holds there then leaves the text no
  // model (k-rust-a8's ruling of 2026-12-04, item 1: marker hookEqBit): it states
  // that the application has an element, an integer, where K's text states it has none, and the entry
  // that states that such written facts leave no model is kk:t836-written-facts-no-denotation, clause
  // (c) in its hook form (its reason (8): t201 states the absence, as t174 does at
  // native/controls/c4110-chrrec-t174-chr-written-one-value, and is its premise only, not named;
  // k-rust-a8's ruling of 2026-12-04, HOOKT836), beside t340's where the sentence is false of two
  // values at another valuation (the union). The marker records that no model and no rule answers it
  // (B3HC-05, above). Both sides
  // with no value hold there (t30-hook-eq-strict-holds). Inside another application the absence is
  // carried as any other (hbCons, then t30-hook-eq-strict-carry: ids t201's and t30's, so the
  // markers hookEqBit and hookEqStrict, recorded and not answered). A value is
  // read only where t201 states one, an absence only where it states none, and no attribute narrows
  // either.
  rule [t201-hook-eq-int-bitrange]: intBitHook(H) => H ==String "INT.bitRange" orBool H ==String "INT.signExtendBitRange"
  rule hbHookSym(Sy, At, F:KoreSymbolId) => ((boolHook(hookOf(At, F)) orBool intTotalHook(hookOf(At, F)) orBool intDivHook(hookOf(At, F)) orBool intBitHook(hookOf(At, F))) andBool h1Sym(Sy, At, F))
       orBool (hbListHook(hookOf(At, F)) andBool libSig(Sy, At, F))
       orBool (hbSetHook(hookOf(At, F)) andBool libSig(Sy, At, F))
  // SET's unit, element and concatenation (HOOKEQSET), each at the library's signature alone (libSig:
  // () : S, (KItem) : S and (S, S) : S, S hooked SET.Set; kk:t405-hook-attribute [ruling.kore] (2)),
  // never at a Set cell collection's sort, whose shared instance is kk:t207-hook-result-sort (5)'s open
  // point (kk:t35-set-concat-overlap [ruling.kore] (4), (6)). By kk:t34-collection-values [ruling] and
  // [ruling.kore] (3) S's elements are the finite sets of KItem's, unit the empty one and element the
  // one of one item; by kk:t35-set-concat-overlap [ruling] concat is the set of the items of both where
  // the two have no item in common, and has no value where they have one. Read here by hbList.
  rule [t35-hook-eq-set-hooks]: hbSetHook(H) => H ==String "SET.unit" orBool H ==String "SET.element"
       orBool H ==String "SET.concat" orBool H ==String "SET.union"
  // HOOKREADA: SET.union, read beside them at (S, S) : S, S hooked SET.Set (libSig: the signature K's
  // library declares |Set at, domains.md:748, its cSigOf row since FEED2; before, plSigOk's test at
  // SET.difference's row). kk:t503-set-difference-intersection, settled, form hook-value, (3u):
  // S1 |Set S2 is the set of the items of either, each once, a value at every two sets, sets with an item
  // in common included (unlike the concatenation, kk:t35-set-concat-overlap). Read by hbList (rule
  // t503-hook-eq-set-union).
  // LIST's unit, element, concatenation and size (HOOKEQ4), each at the library's signature alone
  // (libSig: () : S, (KItem) : S, (S, S) : S and (S) : N, S hooked LIST.List, N hooked INT.Int;
  // kk:t405-hook-attribute [ruling.kore] (2)), never at a List cell collection's sort (t207 (6)'s point).
  // Each gives a value at every argument: by kk:t34-collection-values [ruling] and [ruling.kore] (3),
  // S's elements are the finite sequences of KItem's, unit the empty one, element the one of one item,
  // concat the concatenation (a value at every two lists, total{}()), and size the number of items
  // (domains.md:1039), an integer. Read here by hbList, not by hookValue.
  rule [t34-hook-eq-list-hooks]: hbListHook(H) => H ==String "LIST.unit" orBool H ==String "LIST.element"
       orBool H ==String "LIST.concat" orBool H ==String "LIST.size" orBool H ==String "LIST.push"
  // HOOKREADA: LIST.push, read beside them at the library's signature (libSig, cSigOf's row
  // (KItem, S) : S, domains.md:954). kk:t564-list-push, settled, form hook-value: pushList(K, L) is
  // ListItem(K) L, K first and L's items after it in order, at every element K and every list L (total;
  // duplicates kept). Read by hbList (rule t564-hook-eq-list-push).
  // Each key's entry is rewritten from its own entry and Ex alone, so the fold is the same for every
  // visit order: the keys are visited in the text's order (keysAmong(symIds(At), E), section 2).
  rule hbKeep(E, Ex, At, Sy) => hbKeepKeys(E, Ex, At, Sy, keysAmong(symIds(At), E))
  rule hbKeepKeys(E, _, _, _, .List) => E
  rule hbKeepKeys(E, Ex, At, Sy, ListItem(F:KoreSymbolId) Ks) => hbKeepKeys(hbKeepAt(hbHookSym(Sy, At, F), E, Ex, At, Sy, F), Ex, At, Sy, Ks)
  rule hbKeepKeys(E, Ex, At, Sy, ListItem(_) Ks) => hbKeepKeys(E, Ex, At, Sy, Ks) [owise]
  rule hbKeepAt(false, E, _, _, _, _) => E
  rule [t193-hook-eq-sifted]: hbKeepAt(true, E, Ex, At, Sy, F:KoreSymbolId) => hbSet(E, F, hbSiftOf(At, Sy, Ex, eqsAt(E, F), .List, false))
  // F's list after the sift: hookEqFalse where a sentence was false of the hook (t340), before the
  // sentences kept, among them a hookEqVoid for each sentence false at a valuation where one side has no
  // value (t35, rule hbSiftBy's hbVoids). Nothing is erased: each marker the text's no model rests on
  // stays, beside the other (the union, k-rust-a8 2026-12-02 06:50), and a marker is no sentence, so
  // ccKeep and hlKeep pass over it.
  rule hbSet(E, F:KoreSymbolId, hbSifted(K:List, B)) => hbSetTo(E, F, hbMark(B, hookEqFalse) K:List)
  rule hbSetTo(E, F:KoreSymbolId, .List) => removeAll(E, SetItem(F))
  rule hbSetTo(E, F:KoreSymbolId, L:List) => E:Map [ F <- L ] requires L =/=K .List
  rule hbMark(true, M:EqAx) => ListItem(M)
  rule hbMark(false, _) => .List
  rule hbSiftOf(_, _, _, .List, K, B) => hbSifted(K, B)
  rule hbSiftOf(At, Sy, Ex, ListItem(eqn(I, F:KoreSymbolId, Ts:KorePatterns, P:KorePattern, Q:KorePattern, As)) L, K, B)
    => hbSiftBy(hbEqn(At, Sy, hbRankOf(At, Ex, I), eqn(I, F, Ts, P, Q, As)), eqn(I, F, Ts, P, Q, As), At, Sy, Ex, L, K, B)
  rule hbSiftOf(At, Sy, Ex, ListItem(X) L, K, B) => hbSiftOf(At, Sy, Ex, L, K ListItem(X), B) [owise]
  rule [t193-hook-eq-true-adds-nothing]: hbSiftBy(hbHolds, _, At, Sy, Ex, L, K, B) => hbSiftOf(At, Sy, Ex, L, K, B)
  rule hbSiftBy(hbFails, _, At, Sy, Ex, L, K, _) => hbSiftOf(At, Sy, Ex, L, K, true)
  rule hbSiftBy(hbVoids, _, At, Sy, Ex, L, K, B) => hbSiftOf(At, Sy, Ex, L, K ListItem(hookEqVoid), B)
  rule hbSiftBy(hbBoth, _, At, Sy, Ex, L, K, _) => hbSiftOf(At, Sy, Ex, L, K ListItem(hookEqVoid), true)
  rule hbSiftBy(hbDivs(F, V), _, At, Sy, Ex, L, K, B) => hbSiftOf(At, Sy, Ex, L, K hbMark(V, hookEqVoid) ListItem(hookEqDiv), F orBool B)
  // A falsity by an absence carried through an application (T30): each entry among its ids marks F's
  // list, t30's by hookEqStrict, the source's by its own marker (t31's hookEqDiv, t35's hookEqVoid),
  // and t340's where the sentence is false of two values too.
  rule hbSiftBy(hbStrict(S:Set), _, At, Sy, Ex, L, K, B)
    => hbSiftOf(At, Sy, Ex, L, K hbMark(setOverlapEntry() in S, hookEqVoid) hbMark(intDivEntry() in S, hookEqDiv) hbMark(hooksStrictEntry() in S, hookEqStrict) hbMark(intBitEntry() in S, hookEqBit),
                (hookEqValues() in S) orBool B)
  rule hbSiftBy(hbOpen, Q:EqAx, At, Sy, Ex, L, K, B) => hbSiftOf(At, Sy, Ex, L, K ListItem(Q), B)
  rule hbEqn(At, Sy, Rk, eqn(_, F:KoreSymbolId, Ts:KorePatterns, P:KorePattern, Q:KorePattern, _))
    => hbEqnVs(At, Sy, Rk, F, Ts, P, Q, hbVarsIn(ListItem(P) patList(Ts) ListItem(Q), .Set, .List))
  rule hbEqn(_, _, _, _) => hbOpen [owise]
  rule hbEqnVs(At, Sy, Rk, F:KoreSymbolId, Ts:KorePatterns, P:KorePattern, Q:KorePattern, Vs)
    => hbEqnBy(hbVarsOwn(At, Vs) andBool hbIntVars(At, Vs) <=Int 4, At, Sy, Rk, F, Ts, P, Q, Vs)
  rule hbEqnBy(false, _, _, _, _, _, _, _, _) => hbOpen
  rule hbEqnBy(true, At, Sy, Rk, F:KoreSymbolId, Ts:KorePatterns, P:KorePattern, Q:KorePattern, Vs)
    => hpTopBy(hpTop(P), hbMemoIn(At, Sy, ListItem(P) ListItem(`kore'App`(F, .KoreSorts, Ts)) ListItem(Q)), Sy, Rk, F, Ts, P, Q, Vs)
  // The sentence's heads and literals are read once, before either enumeration (cost only; no value
  // changes). Every valuation the readers below take (hpNs's degree walk, hpRaw, hbAll) walks P,
  // F(T1..Tn) and Q again, and at each node asked hbHookSym(Sy, At, G) at an application of G (several
  // hundred polls, the hook name and the signature tests of h1Sym and libSig) or litOf(At, S, L) at a
  // \dv: total functions of (Sy, At, G) and of (At, S, L), whose value is the same at every valuation.
  // hbMemoIn computes each once for the heads and \dvs of the three patterns (hbMemoWalk) and keeps them
  // in At under hbMemoKey, a key no KORE name is (as keptMemoKey); hbSymOf and hbLitOf read an entry
  // back, and where At has no memo or the memo no entry for the head or the \dv asked (a sibling's, read
  // by hbRanked; keqread's and iteRead's hbTerm, given At as the context holds it), they compute it as
  // before (the [owise] of hbSymBy, hbSymIs, hbLitBy, hbLitIs). An entry is the value at At itself:
  // the readers of hbHookSym's and litOf's cones read At only by a key through orDefault and in_keys,
  // never its size, its keys or its equality with another map (the writer invariant beside idxIn), and
  // none reads hbMemoKey, so At with the memo gives each the value At without it gives. Sy is the one
  // the memo was built with: every rule below hbEqnBy passes its own Sy on unchanged. The augmented At
  // never leaves this reader: hbEqnBy's value is a verdict (HbEq), which holds no map. The walk also
  // reaches nodes hbTerm never reads (below a binder) and runs before the read cap (hook-eq-read-cap);
  // hbHookSym and litOf are total there, so it only costs, once a sentence, linearly in its size.
  rule hbMemoIn(At, Sy, Ps) => At:Map [ hbMemoKey <- hbMemoWalk(At, Sy, Ps, .Map, .Map) ]
  rule hbMemoWalk(_, _, .List, Hs, Ds) => hbMemo(Hs, Ds)
  rule hbMemoWalk(At, Sy, ListItem(P:KorePattern) L, Hs, Ds) => hbMemoNode(At, Sy, P, L, Hs, Ds)
  rule hbMemoWalk(At, Sy, ListItem(_) L, Hs, Ds) => hbMemoWalk(At, Sy, L, Hs, Ds) [owise]   // not reached: the walk lists patterns alone
  rule hbMemoNode(At, Sy, `kore'App`(G:KoreSymbolId, .KoreSorts, Ps:KorePatterns), L, Hs, Ds)
    => hbMemoWalk(At, Sy, patList(Ps) L, hbMemoHead(At, Sy, G, Hs), Ds)
  rule hbMemoNode(At, Sy, \dv { S:KoreSort } ( T:KoreString ), L, Hs, Ds) => hbMemoWalk(At, Sy, L, Hs, hbMemoLit(At, S, T, Ds))
  rule hbMemoNode(At, Sy, P:KorePattern, L, Hs, Ds) => hbMemoWalk(At, Sy, subPatterns(P) L, Hs, Ds) [owise]
  rule hbMemoHead(_, _, G:KoreSymbolId, Hs) => Hs requires G in_keys(Hs)
  rule hbMemoHead(At, Sy, G:KoreSymbolId, Hs) => Hs:Map [ G <- hbHookSym(Sy, At, G) ] [owise]
  rule hbMemoLit(_, S:KoreSort, T:KoreString, Ds) => Ds requires \dv { S } ( T ) in_keys(Ds)
  rule hbMemoLit(At, S:KoreSort, T:KoreString, Ds) => Ds:Map [ \dv { S } ( T ) <- litOf(At, S, T) ] [owise]
  rule hbSymOf(At, Sy, G:KoreSymbolId) => hbSymBy(At:Map [ hbMemoKey ] orDefault hbMemoKey, Sy, At, G)
  rule hbSymBy(hbMemo(Hs:Map, _), Sy, At, G:KoreSymbolId) => hbSymIs(Hs:Map [ G ] orDefault hbMemoKey, Sy, At, G)
  rule hbSymBy(_, Sy, At, G:KoreSymbolId) => hbHookSym(Sy, At, G) [owise]
  rule hbSymIs(B:Bool, _, _, _) => B
  rule hbSymIs(_, Sy, At, G:KoreSymbolId) => hbHookSym(Sy, At, G) [owise]
  rule hbLitOf(At, S:KoreSort, T:KoreString) => hbLitBy(At:Map [ hbMemoKey ] orDefault hbMemoKey, At, S, T)
  rule hbLitBy(hbMemo(_, Ds:Map), At, S:KoreSort, T:KoreString) => hbLitIs(Ds:Map [ \dv { S } ( T ) ] orDefault hbMemoKey, At, S, T)
  rule hbLitBy(_, At, S:KoreSort, T:KoreString) => litOf(At, S, T) [owise]
  rule hbLitIs(D:DvLit, _, _, _) => D
  rule hbLitIs(_, At, S:KoreSort, T:KoreString) => litOf(At, S, T) [owise]
  // The degree counts and the sentence's size are read once, before either enumeration (COST2: before,
  // hpNs was read three times where the premise is \top, each a walk of both sides per variable).
  rule hpTopBy(true, At, Sy, Rk, F:KoreSymbolId, Ts:KorePatterns, P:KorePattern, Q:KorePattern, Vs)
    => hpRead(hpNs(At, Sy, `kore'App`(F, .KoreSorts, Ts), Q, Vs), hbSizeIf(Vs, ListItem(P) ListItem(`kore'App`(F, .KoreSorts, Ts)) ListItem(Q)), At, Sy, Rk, F, Ts, P, Q, Vs)
  rule hpTopBy(false, At, Sy, Rk, F:KoreSymbolId, Ts:KorePatterns, P:KorePattern, Q:KorePattern, Vs)
    => hpBy(false, .List, hbSizeIf(Vs, ListItem(P) ListItem(`kore'App`(F, .KoreSorts, Ts)) ListItem(Q)), At, Sy, Rk, F, Ts, P, Q, Vs)
  rule hpRead(Ns, S, At, Sy, Rk, F:KoreSymbolId, Ts:KorePatterns, P:KorePattern, Q:KorePattern, Vs)
    => hpBy(hpGridOk(Ns, 1) andBool hbReadsOk(Vs, hpGridSize(Ns, 1) *Int hpPasses(Rk), S), Ns, S, At, Sy, Rk, F, Ts, P, Q, Vs)
  rule hpBy(false, _, S, At, Sy, Rk, F:KoreSymbolId, Ts:KorePatterns, P:KorePattern, Q:KorePattern, Vs)
    => hbWitness(hbReadsOk(Vs, hbValCount(At, Vs), S), At, Sy, Rk, F, Ts, P, Q, Vs)
  rule hbWitness(true, At, Sy, Rk, F:KoreSymbolId, Ts:KorePatterns, P:KorePattern, Q:KorePattern, Vs) => hbAll(At, Sy, Rk, hbRhos(At, Vs), F, Ts, P, Q, hbSeed(hbIntVars(At, Vs)))
  // The read cap (COST2). Each valuation the reader reads costs a walk of the sentence: at every node
  // hbTerm reads the node (at an application hbHookSym and hookOf in the attribute map, then the
  // hook's value; at a \dv litOf, linear in the literal's length), so a read's polls grow with the
  // sentence's size, and an enumeration's with the valuations times that size. The size (hbSize)
  // counts the premise's, F(T1..Tn)'s and the right side's nodes, a \dv as one node and one more for
  // each 32 characters of its literal. Measured on this reader (lane COST2: sentences of variables,
  // Int literals and applications of INT.add, INT.sub and INT.mul, each read at 16 to 256
  // valuations), one more application with a literal argument costs about 1,300 polls a valuation,
  // one more with a variable about 900, and a literal's character about 12 (under the 21 its share
  // of a node gives at 660 a node): at most about 660 polls a node on average, at a sentence of
  // applications at literals alone, and about 300 to 450 at the measured sentences. The cap admits at
  // most hbReadMax() = 2,000 node reads, valuations times size, so an admitted enumeration's own
  // reads cost at most about 1.3M polls, under the poll bound (FLOW.toml's 2,007,000), and about 0.6M
  // to 0.9M at the measured sentences. The cap is per sentence read, not cumulative over the sift: an
  // axiom whose right side is headed by a hooked symbol is read twice, as F's equation and as an
  // equality of its right side's head, each within the cap (measured at the edge, three Int variables,
  // 64 valuations of 31 nodes read twice: 1.76M polls, under the bound). It applies to Bool variables'
  // witnesses as to Int's. What it
  // guarantees: no enumeration is begun that its own reads would carry past the bound; where one
  // would, the sentence is not read and is kept (hbOpen), the verdict of a sentence the reader leaves
  // undecided, so hookApp answers the hook's answer beside it (HOOKSENT, at hookBy), as at any
  // sentence kept. Kept is sound wherever the sentence is false
  // too: that text has no model, and any answer is (OBLIGATIONS T3). What it does not bound: the
  // restriction's read at a valuation where the written sentence fails (hbRanked's hbBelowAt, the
  // smaller-numbered siblings), which is beside the sentence's own reads, and the rest of the run.
  // The grid's reads count two passes where a sibling restricts the sentence (hpRaw, then hbAll on the
  // grid), one where none does (hpFirst). With no variable there is one valuation and no enumeration,
  // and the cap does not apply. A sentence whose grid is over the cap is read by the witnesses where
  // they are within it (rule t340-hook-eq-int-witnesses: a witness, never a proof).
  rule [hook-eq-read-cap]: hbWitness(false, _, _, _, _, _, _, _, _) => hbOpen
  rule hbReadsOk(Vs, N, S) => Vs ==K .List orBool N *Int S <=Int hbReadMax()
  rule hbReadMax() => 2000
  rule hbSizeIf(.List, _) => 0   // no variable: the cap does not apply (hbReadsOk), so the size is not read
  rule hbSizeIf(_, Ps) => hbSize(Ps) [owise]
  rule hbSize(.List) => 0
  rule hbSize(ListItem(P:KorePattern) L) => hbNodeSize(P) +Int hbSize(subPatterns(P) L)
  rule hbSize(ListItem(_) L) => hbSize(L) [owise]
  rule hbNodeSize(\dv { _:KoreSort } ( L:KoreString )) => 1 +Int lengthString(kstring(L)) /Int 32
  rule hbNodeSize(_) => 1 [owise]
  // The witnesses' count: the product of each variable's (hbDomOf: two at Bool's sort, four at Int's).
  rule hbValCount(_, .List) => 1
  rule hbValCount(At, ListItem(V) L) => size(hbDomOf(At, V)) *Int hbValCount(At, L)
  rule hpGridSize(.List, N) => N
  rule hpGridSize(ListItem(C:Int) L, N) => hpGridSize(L, N *Int C)
  rule hpGridSize(ListItem(_) _, _) => 0 [owise]   // reached by no grid hpGridOk admits
  rule hpPasses(hbBelow(_, .List)) => 1
  rule hpPasses(_) => 2 [owise]
  // A polynomial sentence read by a degree bound (HOOKSUP). Where the premise is \top and both
  // F(T1..Tn) and the right side are built from variables of a sort hooked INT.Int, Int literals and
  // applications of INT.add, INT.sub and INT.mul (hbHookSym's, at hookSig's signature), each side is,
  // at every valuation, the value of a polynomial with integer coefficients in the variables, the
  // hooks giving the sum, the difference and the product at every pair (kk:t405-hook-attribute A; the
  // variables range over every integer, (D)). The sentence states the two sides one integer at every
  // valuation (kk:t340-hook-eq-values (1)), so it holds everywhere exactly where their difference D is
  // the zero polynomial. A polynomial whose degree in each variable x_i is at most d_i and that is 0
  // at every point of a grid S_1 x .. x S_n of integers, each S_i of more than d_i points, is the zero
  // polynomial (in one variable a nonzero polynomial of degree d has at most d roots; in n, by
  // induction on n, each coefficient, a polynomial in the others, vanishes on the smaller grid). So
  // the sentence is read on such a grid (hpNs: d_i bounds both sides' degree in x_i, hpDeg; each x_i
  // at max(d_i + 1, 4) integers, hpPts): holding at every point it holds at every integer and is
  // dropped, adding nothing to the hook (kk:t193-hook-eq-user (3), rule
  // t340-hook-eq-int-polynomial-proof); false at one it is false there, a witness of no model as
  // before. Holding is read from the written sentence itself (hpRaw: no smaller-numbered sibling is
  // read, as hbRanked would read one, so a point it covers is never taken for a root); a verdict
  // other than holds goes through hbAll on the grid, so the priority restriction is read as before.
  // The grid is bounded (hpGridOk: at most 256 valuations); a larger one is read by the few integers
  // of rule t340-hook-eq-int-witnesses alone, a witness and never a proof, as before.
  rule [t340-hook-eq-int-degree-bound]: hpBy(true, Ns, _, At, Sy, Rk, F:KoreSymbolId, Ts:KorePatterns, P:KorePattern, Q:KorePattern, Vs)
    => hpProof(hpRaw(At, Sy, hpRhos(Vs, Ns), `kore'App`(F, .KoreSorts, Ts), Q, hbHolds),
               At, Sy, Rk, hpRhos(Vs, Ns), F, Ts, P, Q, Vs)
  rule [t340-hook-eq-int-polynomial-proof]: hpProof(hbHolds, _, _, _, _, _, _, _, _, _) => hbHolds
  rule hpProof(R, At, Sy, Rk, G, F:KoreSymbolId, Ts:KorePatterns, P:KorePattern, Q:KorePattern, Vs) => hpFirst(Rk, R, hbIntVars(At, Vs), At, Sy, G, F, Ts, P, Q)
    requires R =/=K hbHolds
  // With no smaller-numbered sibling (COST2) the grid is not read a second time. hbAll's verdict on the
  // grid is the seed joined with hbAt's at each valuation, and there hbAt is the written sentence's own:
  // the premise, \top or a conjunction of tops, reads hBool(true) (hbPred, hbConj), so hbAtBy is
  // hpRaw's, and hbRanked leaves it as it is (holds stays holds; any other verdict meets hbBelowAt's
  // hBool(false), and hbBelowBy(R, hBool(false)) is R). With a variable, each is one the grid binds
  // and both sides are polynomials (hpNs gave every variable a count, so hpDeg read every node as a
  // variable, an Int literal or INT.add, INT.sub or INT.mul), so at each valuation both sides are
  // integers and the verdict is holds or fails: the join over the grid is fails exactly where one is,
  // and hpRaw's first verdict other than holds is that fails. With none the grid is the one empty
  // valuation and hpRaw's verdict is its only one. Either way the seed joined with it is hbAll's.
  rule hpFirst(hbBelow(_, .List), R, N, _, _, _, _, _, _, _) => hbJoin(hbSeed(N), R)
  rule hpFirst(Rk, _, N, At, Sy, G, F:KoreSymbolId, Ts:KorePatterns, P:KorePattern, Q:KorePattern) => hbAll(At, Sy, Rk, G, F, Ts, P, Q, hbSeed(N)) [owise]
  // hpRaw stops at its first verdict other than holds (COST2): hpProof reads only whether it is holds,
  // and a join is holds only where both verdicts are (hbJoinBy: holds joined with R is R; open with
  // anything is open or a falsity; a falsity's flags make the join a falsity), so no later valuation
  // turns it back; hpFirst reads that first verdict.
  rule hpRaw(_, _, .List, _, _, R) => R
  rule hpRaw(At, Sy, ListItem(Rho:Map) L, A:KorePattern, Q:KorePattern, hbHolds)
    => hpRaw(At, Sy, L, A, Q, hbAtBy(hBool(true), hbTerm(At, Sy, Rho, A), hbTerm(At, Sy, Rho, Q)))
  rule hpRaw(_, _, ListItem(_:Map) _, _, _, R) => R requires R =/=K hbHolds
  rule hpRaw(_, _, ListItem(_) _, _, _, _) => hbOpen [owise]
  // The premise is \top, or a conjunction, of any grouping, of \top alone (READORD): the meet of
  // whole carriers is the whole carrier, so \and(\top, \top) holds at every valuation as \top does,
  // and the sentence is read by the degree bound in either presentation (conjOf flattens).
  rule hpTop(P:KorePattern) => allTop(conjOf(P))
  rule allTop(.List) => true
  rule allTop(ListItem(\top { _:KoreSort } ( )) L) => allTop(L)
  rule allTop(_) => false [owise]
  // Per variable, the number of integers it is read at: d + 1 for d the larger of the two sides'
  // degrees in it, and at least the four of rule t340-hook-eq-int-witnesses; -1 where a side is no
  // polynomial (hpDeg's -1).
  rule hpNs(_, _, _, _, .List) => .List
  rule hpNs(_, _, _, _, ListItem(_) _) => ListItem(-1) [owise]   // an item that is no pattern: no grid (hpGridOk)
  rule hpNs(At, Sy, A:KorePattern, Q:KorePattern, ListItem(V:KorePattern) L)
    => ListItem(hpN(maxInt(hpDeg(At, Sy, V, A), hpDeg(At, Sy, V, Q)), minInt(hpDeg(At, Sy, V, A), hpDeg(At, Sy, V, Q)))) hpNs(At, Sy, A, Q, L)
  rule hpN(D, M) => #if M <Int 0 #then -1 #else maxInt(D +Int 1, 4) #fi
  rule hpGridOk(.List, N) => N <=Int 256
  rule hpGridOk(ListItem(C:Int) L, N) => C >Int 0 andBool N *Int C <=Int 256 andBool hpGridOk(L, N *Int C)
  rule hpGridOk(ListItem(_) _, _) => false [owise]
  // The degree of a term in the variable V: 1 at V, 0 at another variable of a sort hooked INT.Int
  // and at an Int literal, the larger of the two at INT.add and INT.sub, the sum at INT.mul; -1 at
  // any other term (no polynomial read here).
  rule hpDeg(At, _, V, `kore'ElemVar`(X:KoreId, S:KoreSort)) => #if `kore'ElemVar`(X, S) ==K V #then 1 #else 0 #fi
    requires domainSort(At, S, "INT.Int")
  rule hpDeg(At, _, _, \dv { S:KoreSort } ( L:KoreString )) => hpLit(hbLit(hbLitOf(At, S, L)))   // hbLitOf, hbSymOf: litOf's, hbHookSym's value, read once a sentence (hbMemoIn)
  rule hpDeg(At, Sy, V, `kore'App`(G:KoreSymbolId, .KoreSorts, `kore'Patterns`(A:KorePattern, `kore'Patterns`(B:KorePattern, .KorePatterns))))
    => hpDegApp(#if hbSymOf(At, Sy, G) #then hookOf(At, G) #else "" #fi, hpDeg(At, Sy, V, A), hpDeg(At, Sy, V, B))
  rule [acread-hp-degree]: hpDeg(At, Sy, V, \and { S:KoreSort } ( Ps:KorePatterns )) => hpDeg(At, Sy, V, oneConj(\and { S } ( Ps )))
    requires oneConjOk(\and { S } ( Ps ))
  rule hpDeg(_, _, _, _) => -1 [owise]
  rule hpLit(hInt(_)) => 0
  rule hpLit(_) => -1 [owise]
  rule hpDegApp(H, A, B)
    => #if A <Int 0 orBool B <Int 0 #then -1
       #else #if H ==String "INT.mul" #then A +Int B
       #else #if H ==String "INT.add" orBool H ==String "INT.sub" #then maxInt(A, B) #else -1 #fi #fi #fi
  // The grid's valuations: each variable at its first N integers of 0, 1, -1, 2, -2, ...
  rule hpRhos(.List, _) => ListItem(.Map)
  rule hpRhos(ListItem(V) L, ListItem(N:Int) Ns) => hbExtend(V, hpPts(0, N), hpRhos(L, Ns))
  rule hpRhos(_, _) => ListItem(.Map) [owise]   // reached by no grid hpGridOk admits; a valuation of no variable reads every side open (hbVar), never a proof
  rule hpPts(I, N) => .List requires I >=Int N
  rule hpPts(I, N) => ListItem(hInt(#if I %Int 2 ==Int 1 #then (I +Int 1) /Int 2 #else 0 -Int (I /Int 2) #fi)) hpPts(I +Int 1, N) requires I <Int N
  // The verdict before any valuation is read (HOOKEQ2). Where every variable is of Bool's sort the
  // valuations are all of them, so a sentence that holds at each holds (t193). Where one is of Int's
  // sort, the valuations read are a few integers (hbDomOf) out of infinitely many: one at which the
  // sentence fails is a witness that the text has no model (kk:t340-hook-eq-values (1) and (2): the
  // sentence states its right side at every valuation, every integer among the sort's elements by
  // kk:t405-hook-attribute (D)), but holding at those few proves nothing of the others, so the verdict
  // starts open and hbJoin makes it fails or open, never holds.
  rule [t340-hook-eq-witness-not-proof]: hbSeed(N) => #if N ==Int 0 #then hbHolds #else hbOpen #fi
  // The sentence's variables, each once. A binder is listed itself and ends the walk: no valuation
  // of free variables reads it, and hbVarsOk fails at it, as at a set variable.
  rule hbVarsIn(.List, _, Acc) => Acc
  rule hbVarsIn(ListItem(P:KorePattern) L, Seen, Acc) => hbVarsAt(varAt(P), P, L, Seen, Acc)
  rule hbVarsIn(ListItem(_) L, Seen, Acc) => hbVarsIn(L, Seen, Acc) [owise]
  rule hbVarsAt(isVar(_, _), P:KorePattern, L, Seen, Acc) => hbVarsIn(L, Seen |Set SetItem(P), Acc ListItem(P)) requires notBool P in Seen
  rule hbVarsAt(isVar(_, _), P:KorePattern, L, Seen, Acc) => hbVarsIn(L, Seen, Acc) requires P in Seen
  rule hbVarsAt(bindsVar(_, _), P:KorePattern, _, _, Acc) => Acc ListItem(P)
  rule hbVarsAt(notVar, P:KorePattern, L, Seen, Acc) => hbVarsIn(subPatterns(P) L, Seen, Acc)
  rule hbVarsOk(_, .List) => true
  rule hbVarsOk(At, ListItem(`kore'ElemVar`(_:KoreId, S:KoreSort)) L) => domainSort(At, S, "BOOL.Bool") andBool hbVarsOk(At, L)
  rule hbVarsOk(_, ListItem(_) _) => false [owise]
  // The sentence's own variables (HOOKEQ2): of Bool's sort or of Int's. A sibling's, read by
  // hbSibVs, stay Bool's alone (hbVarsOk): there a valuation not read could apply, and a no read as
  // "applies nowhere" would be unsound.
  rule hbVarsOwn(_, .List) => true
  rule hbVarsOwn(At, ListItem(`kore'ElemVar`(_:KoreId, S:KoreSort)) L)
    => (domainSort(At, S, "BOOL.Bool") orBool domainSort(At, S, "INT.Int")) andBool hbVarsOwn(At, L)
  rule hbVarsOwn(_, ListItem(_) _) => false [owise]
  rule hbIntVars(_, .List) => 0
  rule hbIntVars(At, ListItem(`kore'ElemVar`(_:KoreId, S:KoreSort)) L)
    => #if domainSort(At, S, "INT.Int") #then 1 #else 0 #fi +Int hbIntVars(At, L)
  rule hbIntVars(At, ListItem(_) L) => hbIntVars(At, L) [owise]
  rule hbRhos(_, .List) => ListItem(.Map)
  rule hbRhos(At, ListItem(V) L) => hbExtend(V, hbDomOf(At, V), hbRhos(At, L))
  rule hbExtend(_, _, .List) => .List
  rule hbExtend(V, Ds, ListItem(M:Map) L) => hbExtendAt(V, Ds, M) hbExtend(V, Ds, L)
  rule hbExtend(V, Ds, ListItem(_) L) => hbExtend(V, Ds, L) [owise]
  rule hbExtendAt(_, .List, _) => .List
  rule hbExtendAt(V, ListItem(D) Ds, M:Map) => ListItem(M:Map [ V <- D ]) hbExtendAt(V, Ds, M)
  rule hbDomOf(At, `kore'ElemVar`(_:KoreId, S:KoreSort)) => hbDomBy(domainSort(At, S, "BOOL.Bool"), domainSort(At, S, "INT.Int"))
  rule hbDomOf(_, _) => .List [owise]
  rule hbDomBy(true, _) => ListItem(hBool(true)) ListItem(hBool(false))   // every element of the sort (kk:t405-hook-attribute (D))
  // A variable of a sort hooked INT.Int (HOOKEQ2): read at 0, 1, -1 and 2, integers each, so each an
  // element the variable ranges over (kk:t405-hook-attribute (D)). Which few is a choice of where to
  // look for a witness, not a reading: hbSeed keeps a sentence holding at all of them open.
  rule [t340-hook-eq-int-witnesses]: hbDomBy(false, true) => ListItem(hInt(0)) ListItem(hInt(1)) ListItem(hInt(-1)) ListItem(hInt(2))
  rule hbDomBy(false, false) => .List
  rule hbAll(_, _, _, .List, _, _, _, _, R) => R
  rule hbAll(At, Sy, Rk, ListItem(Rho:Map) L, F:KoreSymbolId, Ts:KorePatterns, P:KorePattern, Q:KorePattern, R)
    => hbAll(At, Sy, Rk, L, F, Ts, P, Q, hbJoin(R, hbAt(At, Sy, Rho, Rk, F, Ts, P, Q)))
  rule hbAll(_, _, _, ListItem(_) _, _, _, _, _, _) => hbOpen [owise]
  rule hbAt(At, Sy, Rho, Rk, F:KoreSymbolId, Ts:KorePatterns, P:KorePattern, Q:KorePattern)
    => hbRanked(hbAtBy(hbPred(At, Sy, Rho, P), hbTerm(At, Sy, Rho, `kore'App`(F, .KoreSorts, Ts)), hbTerm(At, Sy, Rho, Q)), At, Sy, Rho, Rk)
  rule hbAtBy(hBool(false), _, _) => hbHolds   // the premise fails there: the sentence states nothing
  rule hbAtBy(hBool(true), hBool(A), hBool(B)) => hbSame(A ==Bool B)
  // Two integers, F(T1..Tn)'s and the right side's (HOOKEQ1): one value exactly where they are one
  // integer (kk:t405-hook-attribute (D), [ruling.kore] (3): distinct literals denote distinct
  // integers); else the text states two values of one application there (kk:t340-hook-eq-values).
  rule [t340-hook-eq-int-values]: hbAtBy(hBool(true), hInt(A), hInt(B)) => hbSame(A ==Int B)
  // Two lists (HOOKEQ4): one value exactly where they have the same items in the same order
  // (kk:t34-collection-values [ruling.kore] (2)(c), the items one where they are one integer or one
  // Boolean, kk:t405-hook-attribute (D)); else the text states two values of one application there
  // (kk:t340-hook-eq-values (3): the list of one element is not the list of none).
  rule [t34-hook-eq-list-values]: hbAtBy(hBool(true), hSeq(A:List), hSeq(B:List)) => hbSame(A ==K B)
  // Two sets (HOOKEQSET): one value exactly where they have the same items, whatever the order in which
  // they were written (kk:t34-collection-values [ruling]: two terms with the same items denote one set,
  // whatever the order; [ruling.kore] (2)(c), SET's P: the same items however often and in whatever
  // order written; the items one where they are one integer or one Boolean, kk:t405-hook-attribute (D),
  // and hWit one with itself alone); else the text states two values of one application there
  // (kk:t340-hook-eq-values (1)).
  rule [t34-hook-eq-set-values]: hbAtBy(hBool(true), hSet(A:List), hSet(B:List)) => hbSame(listSet(A:List) ==K listSet(B:List))
  // One side with no value (an application of SET.concat at two sets with an item in common, or of a
  // symbol at such an argument), the other with one: an equality holds where its two sides denote one
  // set of elements (\equals, kk:t11-eq-applies), and here one denotes none and the other one element,
  // so the sentence is false at that valuation and the text has no model. That is
  // kk:t35-set-concat-overlap's own no model ([ruling.kore] (3): at K = SetItem(x), _Set_(K, K) has no
  // value while K has one, and the equality fails; (4): a sentence of that meaning in another form stays
  // in the theory with its own no model), not two values of one application (t340).
  rule [t35-hook-eq-set-void-fails]: hbAtBy(hBool(true), hVoid, hSet(_)) => hbVoids
  rule [t35-hook-eq-set-void-fails-right]: hbAtBy(hBool(true), hSet(_), hVoid) => hbVoids
  // Both sides with no value: both denote the empty set, so the equality holds there, and the sentence
  // states nothing at that valuation (the premise of t35 (3)'s failure, a value on one side, is not met).
  rule [t35-hook-eq-set-void-holds]: hbAtBy(hBool(true), hVoid, hVoid) => hbHolds
  // A division at a zero divisor against an integer (HOOKSUP2): the one side denotes none
  // (kk:t31-int-division, settled: at B = 0 none of the four has a value), the other one element, so
  // the equality is false at that valuation; the text has no model by t31's own statement of the
  // absence (k-rust-a8's ruling for c3950), not by two values of one application (t340).
  rule [t31-hook-eq-int-div-zero-fails]: hbAtBy(hBool(true), hDivNone, hInt(_)) => hbDivs(false, false)
  rule [t31-hook-eq-int-div-zero-fails-right]: hbAtBy(hBool(true), hInt(_), hDivNone) => hbDivs(false, false)
  // Both sides divisions at a zero divisor: both denote none, the equality holds there.
  rule [t31-hook-eq-int-div-zero-holds]: hbAtBy(hBool(true), hDivNone, hDivNone) => hbHolds
  // An application with an argument that has no value (T30): it denotes the empty set
  // (kk:t30-hooks-strict, settled, (1): the denotation of an application is its symbol's extension
  // to argument sets, the union over the arguments' elements, empty at an empty argument, whatever
  // the symbol; (2): 1 /Int 0 ==Int 0 has none). Against a side with a value, one element, the
  // equality is false at that valuation; the entries that state it are the absence's own (t31 at a
  // zero divisor, t35 at an overlap) and t30, whose statement carries it through the application
  // (k-rust-a8's ruling of 2026-12-03 15:00, item 1: wherever an absence passes through any
  // application). Against a side with no value too, both denote none and the equality holds there.
  rule [t30-hook-eq-strict-fails]: hbAtBy(hBool(true), hAbs(S:Set), V:HVal) => hbStrict(S) requires hbHasVal(V)
  rule [t30-hook-eq-strict-fails-right]: hbAtBy(hBool(true), V:HVal, hAbs(S:Set)) => hbStrict(S) requires hbHasVal(V)
  // Its last two conjuncts state no further condition (CRITPAIR5): hbIsNone holds of hDivNone, hVoid
  // and hAbs alone, hbHasVal of none of them, so where the disjunction holds both sides have no value.
  // They are written so that this rule's guard and the fails rules' hbHasVal(V) are complementary
  // literals at the same V, which the critical-pair check refutes without unfolding either function.
  rule [t30-hook-eq-strict-holds]: hbAtBy(hBool(true), A:HVal, B:HVal) => hbHolds
    requires ((hbIsAbs(A) andBool hbIsNone(B)) orBool (hbIsNone(A) andBool hbIsAbs(B)))
     andBool notBool hbHasVal(A) andBool notBool hbHasVal(B)
  rule hbAtBy(_, _, _) => hbOpen [owise]
  // The sentence under its number (KDRANKBOOL; kk:t12-eq-priority-owise [ruling.kore], the
  // priority restriction of equations): an equation axiom of number p enters the theory with the
  // premise \and(P, \not(A_p)), A_p the disjunction over f's equation axioms of a smaller number of
  // \exists x'. \and(P', \in(T1, T1'), .., \in(Tn, Tn')). The restricted sentence states less than
  // the written one: where the written one holds there, so does it, and where the written one fails
  // or is open, it states nothing exactly where A_p holds (hbBelowAt). kompile writes A_p into an
  // [owise] axiom's premise alone (t12 [text], frontend_difference; a priority axiom's premise is
  // its requires and argument patterns, with the number only an attribute), so the restriction is
  // read here from the numbers, for every axiom alike.
  rule hbRanked(hbHolds, _, _, _, _) => hbHolds
  rule [t12-hook-eq-ranked]: hbRanked(R, At, Sy, Rho, Rk) => hbBelowBy(R, hbBelowAt(At, Sy, Rho, Rk)) [owise]
  rule hbBelowBy(_, hBool(true)) => hbHolds   // an equation of a smaller number applies there: the sentence states nothing
  rule hbBelowBy(R, hBool(false)) => R
  rule hbBelowBy(_, _) => hbOpen [owise]

  // The restriction of the sentence held at place I, read from the equation axioms Ex (f |-> its
  // eqn List, eqsOf, section 6). An equation axiom of f at I is restricted by f's equation axioms of
  // a smaller number (hbBelow, with f's arguments T1..Tn, which A_p's \in reads); that holds also
  // where the sentence is held as an equality of its right side's head (equalitiesOf, a hooked f):
  // it is the one axiom. A sentence at no equation axiom's place (a bare or mirrored equality) is
  // in no order and restricted by nothing (t12 [ruling.kore], its third bullet): hbBelow with no
  // sibling. A number t12 leaves open (numOpen, kk:t409-priority-not-numeral's form), the axiom's
  // or a sibling's, leaves open which siblings are smaller: hbRankOpen; so does a mark kore.k does
  // not read (unreadNum, section 1: owise of another form, anywhere), whose number kore.k does not
  // know, so that neither which siblings restrict the axiom nor which it restricts is known
  // (rankUnread; EQPRIO: before, such a number counted as 50 here, while the evaluation stops on
  // it, rule applyEqs's ticketAttr). The number is the one the
  // run gives without a reading (eqDecidedNum, section 6); a non-executable equation is numbered as
  // any (kk:t214-eq-nonexec-owise's decided default in-order, nonExecInOrder), and under
  // outside-order neither restricts nor is restricted.
  // The keys are visited in the text's order (keysAmong(symIds(At), Ex), section 2: Ex's keys are
  // the heads of equation axioms, symbols in scope), and the answer is the same for every visit
  // order (KEYSORDER4): Ex is eqsOf's (section 6, ctxOf), which numbers the stated axioms by their
  // place, one more at each, and puts the axiom at place I, eqn(I, ..), under its one head's key
  // and nowhere else. So at most one key's list holds an eqn numbered I, once, and the search finds
  // that one (or none) whatever the order of the keys.
  rule hbRankOf(At, Ex, I) => hbRankKeys(Ex, I, keysAmong(symIds(At), Ex))
  rule hbRankKeys(_, _, .List) => hbBelow(.KorePatterns, .List)
  rule hbRankKeys(Ex, I, ListItem(F:KoreSymbolId) Ks) => hbRankIn(eqsAt(Ex, F), I, eqsAt(Ex, F), Ex, Ks)
  rule hbRankKeys(Ex, I, ListItem(_) Ks) => hbRankKeys(Ex, I, Ks) [owise]
  rule hbRankIn(.List, I, _, Ex, Ks) => hbRankKeys(Ex, I, Ks)
  rule hbRankIn(ListItem(eqn(J, F:KoreSymbolId, Ts:KorePatterns, P:KorePattern, Q:KorePattern, As)) _, I, Es, _, _)
    => hbRankBy(eqn(J, F, Ts, P, Q, As), Es)
    requires J ==Int I
  rule hbRankIn(ListItem(_) L, I, Es, Ex, Ks) => hbRankIn(L, I, Es, Ex, Ks) [owise]
  rule hbRankBy(E:EqAx, Es)
    => #if rankUnread(E) #then hbRankOpen
       #else #if isNonExec(E) andBool notBool nonExecInOrder() #then hbBelowOf(E, .List, .List)
       #else hbBelowOf(E, #if nonExecInOrder() #then Es #else execOnly(Es) #fi, .List) #fi #fi
  rule hbBelowOf(eqn(_, _, Ts:KorePatterns, _, _, _), .List, Acc) => hbBelow(Ts, Acc)
  rule hbBelowOf(E:EqAx, ListItem(S:EqAx) L, Acc)
    => #if rankUnread(S) #then hbRankOpen
       #else hbBelowOf(E, L, #if eqDecidedNum(eqNum(S)) <Int eqDecidedNum(eqNum(E)) #then Acc ListItem(S) #else Acc #fi) #fi
  // Elsewhere open: an axiom that is not an eqn at the list's end, or an item of the list that is no
  // equation axiom (neither reached: hbRankIn passes an eqn and f's equation axioms; a8 2026-12-01,
  // an input no caller passes gets the undecided answer).
  rule hbBelowOf(_, _, _) => hbRankOpen [owise]

  // EQPRIO: the restriction above is the one reader of an equation axiom's effective premise. An
  // equation axiom of f at number p states \implies(\and(P, \not(A_p)), \equals(f(T1..Tn), Q))
  // (kk:t12-eq-priority-owise [ruling.kore]), not its written \implies(P, ..): where A_p holds it
  // states nothing. So every reader that takes such an axiom as a fact asks this reader first, and
  // uses the written premise alone only where no sibling of a smaller number exists:
  //   - the hook sentences (hbKeep, keqKeep, hlKeep: hbRankOf, A_p judged at the hook's values,
  //     hbBelowAt);
  //   - an equality held at the head of a hooked f's axiom's right side (equalitiesOf, section 6;
  //     eqRankAt here, A_p judged by the evaluation at the application, section 7, rankedJd);
  //   - the ground congruence closure (section 5b, ccSenRanked; A_p decided without evaluation,
  //     eqRestrStatic).
  // Where the reader cannot decide A_p, the sentence is not read as a fact: the reader that asked
  // gives its ticket or leaves the point open, never a value or a no model the restriction may
  // withdraw.
  // eqRankAt(Ex, A, I): the restriction of the sentence at place I whose left side is A. A sentence
  // held as an equality at another symbol keeps its axiom's place (equalitiesOf), and the axiom at
  // place I, if it is one, is an eqn under A's head alone (eqsOf keys it there); a place no
  // equation axiom holds is restricted by nothing (hbBelow with no sibling, as hbRankOf gives).
  rule eqRankAt(Ex, `kore'App`(F:KoreSymbolId, .KoreSorts, _:KorePatterns), I) => hbRankIn(eqsAt(Ex, F), I, eqsAt(Ex, F), Ex, .List)
  rule eqRankAt(_, _, _) => hbBelow(.KorePatterns, .List) [owise]
  // The restriction decided from the text alone (no valuation, no evaluation): restNone where no
  // sibling of a smaller number exists (A_p is the empty disjunction, \bottom); restNothing where a
  // smaller sibling applies wherever the axiom does: f nullary, so A_p's disjunct for a sibling S is
  // \exists x'. P_S, and P_S is \top (written \top{R}()); restOpen otherwise, the number unread
  // included.
  rule eqRestrStatic(hbBelow(_, .List)) => restNone
  rule eqRestrStatic(hbBelow(.KorePatterns, Ss:List)) => #if anyTopSib(Ss) #then restNothing #else restOpen #fi
    requires Ss =/=K .List
  rule eqRestrStatic(_) => restOpen [owise]
  rule anyTopSib(.List) => false
  rule anyTopSib(ListItem(eqn(_, _, .KorePatterns, \top { _:KoreSort } ( ), _, _)) _) => true
  rule anyTopSib(ListItem(_) L) => anyTopSib(L) [owise]
  // An equality held at g from a hooked f's equation axiom \implies(P, \equals(f(T1..Tn), g(..)))
  // (equalitiesOf, section 6) is the axiom, so it states g(..) = f(T1..Tn) where P holds and A_p
  // fails, A_p read at f's arguments (rankedJd, at the equalities' judgement, section 7). Where
  // its written premise holds at Th, each sibling of a smaller number is judged at the values of
  // f's arguments under Th, as the evaluation judges an equation (jdgEq): one that applies makes
  // A_p hold, and the equality states nothing there (eqFails: no value beside the equations');
  // where each fails, A_p fails and the written premise is the whole one (eqHolds(Th)); a sibling
  // with no verdict leaves A_p open (its eqStop). A rank the reader cannot read (hbRankOpen) leaves
  // A_p open too: the hook sentence's ticket. Either way the equality is used as a fact only where
  // A_p is decided false (EQPRIO; before, the written premise alone was read here, and a withdrawn
  // g() = d(-7, 0) met g's own value as a no model).
  // Either the written premise (R8A-02) or a smaller sibling's premise (VEQPRIO2-02) can
  // apply g at a fresh argument each time. Mark the axiom's place before judging either.
  // Each nested judgement then holds a place no enclosing one holds. Re-entry gives no
  // verdict on the premise. The mark is local to this judgement, including all its splits.
  rule rankedJd(_, _, Stk, eqn(I, _, _, _, _, _), _) => eqStop(evStop(unsupported(ticketCycle()))) requires rankMark(I) in Stk
  rule rankedJd(Cx, Sg, Stk, eqn(I, F:KoreSymbolId, Ts:KorePatterns, P:KorePattern, Q:KorePattern, As), Vs:KorePatterns)
    => rankedAt(Cx, Sg, Stk ListItem(rankMark(I)), I, Q, Ts, Vs,
         jdgEq(Cx, Sg, Stk ListItem(rankMark(I)), eqn(I, F, Ts, P, Q, As), Vs))
    requires notBool rankMark(I) in Stk
  rule rankedJd(_, _, _, _, _) => eqStop(evStop(unsupported(ticketEqS1()))) [owise]   // as jdgEq at a non-equation
  rule rankedAt(Cx, Sg, Stk, I, Q:KorePattern, _, _, eqHolds(Th))
    => rankedBy(Cx, Sg, Stk, Th, Q, eqRankOff(cxEqOff(Cx), I, eqRankAt(cxEx(Cx), Q, I)))
  // EQPRIO2 (Astra EQPRIO-02): a written premise that holds at several valuations (eqAll: two or
  // more splits of a collection pattern, eqJoin) is restricted at each of them, as at one: A_p reads
  // f's arguments under that valuation, and the splits may bind them differently. Each valuation is
  // judged as eqHolds is above, and the verdicts are joined as the splits' are (eqJoin): the
  // valuations where A_p fails stay, those where it holds go, and a stop at any is the join's stop.
  rule rankedAt(Cx, Sg, Stk, I, Q:KorePattern, _, _, eqAll(L))
    => eqJoin(rankedEach(Cx, Sg, Stk, Q, eqRankOff(cxEqOff(Cx), I, eqRankAt(cxEx(Cx), Q, I)), L), .List)
  // P and not A_p fails wherever A_p holds, even if P recurses. Every match of g(Ts)
  // at Vs fixes each direct variable argument to its corresponding singleton. Use only
  // these bindings. rankedArgsBy requires the resulting hook arguments to be ground
  // elements, so no further binding from P can change them. Only a witnessed withdrawal
  // settles the judgement here. No result of this test can establish P.
  rule rankedAt(Cx, Sg, Stk, I, Q:KorePattern, Ts:KorePatterns, Vs:KorePatterns, eqStop(evStop(unsupported(T))))
    => #if rankedBy(Cx, Sg, Stk, directBindings(cxFa(Cx), Ts, Vs, .Map), Q, eqRankOff(cxEqOff(Cx), I, eqRankAt(cxEx(Cx), Q, I))) ==K eqFails
       #then eqFails #else eqStop(evStop(unsupported(T))) #fi
    requires T ==String ticketCycle()
  rule rankedAt(_, _, _, _, _, _, _, J) => J [owise]
  rule directBindings(Fa, `kore'Patterns`(X:KorePattern, Ts:KorePatterns), `kore'Patterns`(V:KorePattern, Vs:KorePatterns), Th)
    => directBindings(Fa, Ts, Vs, #if isElemVar(X) andThenBool valuesIn(Fa, V) ==K noWhy #then Th:Map [ X <- V ] #else Th #fi)
  rule directBindings(_, _, _, Th) => Th [owise]
  rule rankedEach(_, _, _, _, _, .List) => .List
  rule rankedEach(Cx, Sg, Stk, Q:KorePattern, Rk, ListItem(Th:Map) L) => ListItem(rankedBy(Cx, Sg, Stk, Th, Q, Rk)) rankedEach(Cx, Sg, Stk, Q, Rk, L)
  rule rankedEach(_, _, _, _, _, ListItem(_) _) => ListItem(eqStop(evStop(unsupported(ticketHookEq())))) [owise]   // not reached: eqAll holds valuations
  // A place eqsOf leaves out though an equation axiom stands there (eqOffOf, section 6): unread.
  rule eqRankOff(Off:Set, I:Int, Rk) => #if I in Off #then hbRankOpen #else Rk #fi
  rule rankedBy(_, _, _, Th, _, hbBelow(_, .List)) => eqHolds(Th)
  rule rankedBy(Cx, Sg, Stk, Th, `kore'App`(_:KoreSymbolId, .KoreSorts, Ts:KorePatterns), hbBelow(_, Ss:List))
    => rankedArgs(Cx, Sg, Stk, Th, substAll(Th, Ts), Ss)
    requires Ss =/=K .List
  rule rankedBy(_, _, _, _, _, _) => eqStop(evStop(unsupported(ticketHookEq()))) [owise]
  // f's arguments at Th are read as the siblings' argument patterns are matched: ground terms of the
  // forms an equation's argument patterns take (ctorTerms: constructor terms, domain values), with
  // no evaluation. The matcher takes each as one element (A_p's \in(Ti, Ti') holds at a valuation
  // only where Ti denotes an element), so each must denote one (EQPRIO2, Astra EQPRIO-07: a ground
  // \and(1, 2) is no element, its \in fails at every valuation, kk:t746-definedness-equality-
  // membership (1)): valuesIn, the closure's test of a ground term's one element (section 5b), holds
  // of it. An argument \and{S}(t, \top{S}(), ..), its \top conjuncts in any order or nesting
  // (oneConj, ACREAD), denotes what t does (\top{S} is the whole carrier) and is read as t, at the
  // argument and below every symbol (canonPat, EQPRIO2, Astra EQPRIO-05: before, a binary tree
  // was read and a flat conjunction not; EQPRIO3, Astra VEQPRIO2-01 and -03: before, the outermost
  // argument alone was read so, and valuesIn and the siblings met the conjunction as written). The
  // tests below and the siblings' match all read that one normal form. Any other argument (an
  // application of a function, a variable Th does not bind, a term no one-value fact makes one
  // element) leaves A_p open here.
  rule rankedArgs(Cx, Sg, Stk, Th, Ws:KorePatterns, Ss)
    => #if ctorTerms(cxSy(Cx), cxAt(Cx), Ws, true) andBool varsOfAll(Ws, .List) ==K .List andBool rankedElems(cxFa(Cx), Ws)
       #then rankedSibs(Cx, Sg, Stk, Th, Ws, Ss, eqHolds(Th))
       #else eqStop(evStop(unsupported(ticketHookEq()))) #fi
  rule rankedElems(_, .KorePatterns) => true
  rule rankedElems(Fa, `kore'Patterns`(P:KorePattern, Ps:KorePatterns)) => rankedNoAnd(P) andBool valuesIn(Fa, P) ==K noWhy andBool rankedElems(Fa, Ps)
  // A conjunction left after elemNormAll's reading (two conjuncts neither of which is \top, at the
  // argument or below a symbol) is the intersection of what they denote, which may be empty
  // (\and(1, 2)); no reader here decides that it is one element, so it is not taken as one.
  rule rankedNoAnd(\and { _:KoreSort } ( _:KorePatterns )) => false
  rule rankedNoAnd(\top { _:KoreSort } ( )) => false   // the whole carrier, no one element
  rule rankedNoAnd(`kore'App`(_:KoreSymbolId, _:KoreSorts, Ps:KorePatterns)) => rankedNoAnds(Ps)
  rule rankedNoAnd(_) => true [owise]
  rule rankedNoAnds(.KorePatterns) => true
  rule rankedNoAnds(`kore'Patterns`(P:KorePattern, Ps:KorePatterns)) => rankedNoAnd(P) andBool rankedNoAnds(Ps)
  rule rankedSibs(_, _, _, _, _, .List, J) => J
  rule rankedSibs(Cx, Sg, Stk, Th, Ws:KorePatterns, ListItem(S:EqAx) L, J)
    => rankedSib(jdgEq(Cx, Sg, Stk, S, Ws), rankedSibs(Cx, Sg, Stk, Th, Ws, L, J))
  rule rankedSibs(_, _, _, _, _, ListItem(_) _, _) => eqStop(evStop(unsupported(ticketHookEq()))) [owise]   // not reached: siblings are eqns
  // A sibling that applies at one valuation or at several (eqAll, Astra EQPRIO-L1) makes A_p hold.
  // Two siblings with no verdict and none that applies leave A_p open; the stop kept is the worse of
  // the two (worseEv, its ticket order ticketBefore at two tickets), so it does not depend on the
  // order the siblings are written in (EQPRIO2, Astra EQPRIO-06: before, the first written).
  rule rankedSib(eqHolds(_), _) => eqFails
  rule rankedSib(eqAll(_), _) => eqFails
  rule rankedSib(eqFails, R) => R
  rule rankedSib(eqStop(_), eqFails) => eqFails
  // The siblings are a disjunction. Combine requests as jOr does inside a sibling (evRank).
  rule rankedSib(eqStop(X), eqStop(Y)) => eqStop(worseEv(X, Y))
  rule rankedSib(eqStop(X), R) => eqStop(X) requires R =/=K eqFails andBool notBool rankedStop(R)
  rule rankedStop(eqStop(_)) => true
  rule rankedStop(_) => false [owise]
  // Several axioms of one written form (one sentence written twice, with different marks): the
  // sentence holds as written where one of them is unrestricted, states nothing where each is
  // withdrawn, and is open otherwise.
  rule joinRestr(A:EqRestr, B:EqRestr)
    => #if A ==K restAbsent #then B
       #else #if B ==K restAbsent #then A
       #else #if A ==K restNone orBool B ==K restNone #then restNone
       #else #if A ==K restNothing andBool B ==K restNothing #then restNothing
       #else restOpen #fi #fi #fi #fi
  // Whether A_p holds at the valuation Rho: some sibling S of a smaller number applies to the
  // arguments' values there, at some valuation of its own variables (renamed apart: its own Map),
  // each of Bool's sort as hbVarsOk requires, under which its written premise holds and its argument
  // patterns denote those values (t12, A_p's bullets: \exists x' over every valuation, the written
  // premises). hNone where that is not decided.
  rule hbBelowAt(_, _, _, hbRankOpen) => hNone
  rule hbBelowAt(_, _, _, hbBelow(_, .List)) => hBool(false)
  rule hbBelowAt(At, Sy, Rho, hbBelow(Ts:KorePatterns, ListItem(S) L)) => hbSibs(At, Sy, hbTerms(At, Sy, Rho, Ts), ListItem(S) L)
  rule hbBelowAt(_, _, _, _) => hNone [owise]
  rule hbSibs(_, _, _, .List) => hBool(false)
  rule hbSibs(At, Sy, Vs, ListItem(eqn(_, _, Ts:KorePatterns, P:KorePattern, _, _)) L)
    => hbOr(hbSibVs(At, Sy, Vs, Ts, P, hbVarsIn(ListItem(P) patList(Ts), .Set, .List)), hbSibs(At, Sy, Vs, L))
  rule hbSibs(_, _, _, ListItem(_) _) => hNone [owise]
  rule hbSibVs(At, Sy, Vs, Ts:KorePatterns, P:KorePattern, Xs) => #if hbVarsOk(At, Xs) #then hbSib(At, Sy, Vs, Ts, P, hbRhos(At, Xs)) #else hNone #fi
  rule hbSib(_, _, _, _, _, .List) => hBool(false)
  rule hbSib(At, Sy, Vs, Ts:KorePatterns, P:KorePattern, ListItem(R:Map) L)
    => hbOr(hbAnd(hbPred(At, Sy, R, P), hbArgsEq(Vs, hbTerms(At, Sy, R, Ts))), hbSib(At, Sy, Vs, Ts, P, L))
  rule hbSib(_, _, _, _, _, ListItem(_) _) => hNone [owise]
  rule hbArgsEq(hbVals(A), hbVals(B)) => hBool(hbValsEq(A, B))
  rule hbArgsEq(_, _) => hNone [owise]
  // Two argument tuples are one where each pair of values is one element (DEEPREVIEW K139, K32-03):
  // kk:t12-eq-priority-owise's A_p reads the arguments through \in, so by what they denote. A Set value
  // is a finite set of items, whatever the order they are written in (kk:t34-collection-values
  // [ruling]; kk:t35-set-concat-overlap [ruling]), so two hSet values are one where their items are, as
  // rule [t34-hook-eq-set-values] compares them; a list's order counts (t34 (3)), and every other value
  // is one by its form. A set's items are hInt and hBool alone (hbList's SET.element rules), so no
  // nested set is compared by form.
  rule hbValsEq(.List, .List) => true
  rule hbValsEq(ListItem(X:HVal) A, ListItem(Y:HVal) B) => hbValEq(X, Y) andBool hbValsEq(A, B)
  rule hbValsEq(_, _) => false [owise]
  rule [t34-hook-sibling-set-values]: hbValEq(hSet(A:List), hSet(B:List)) => listSet(A) ==K listSet(B)
  rule hbValEq(X:HVal, Y:HVal) => X ==K Y [owise]
  rule hbOr(hBool(true), _) => hBool(true)
  rule hbOr(hBool(false), hBool(B)) => hBool(B)
  rule hbOr(hNone, hBool(true)) => hBool(true)
  rule hbOr(_, _) => hNone [owise]
  rule hbSame(true) => hbHolds
  rule [t340-hook-eq-false]: hbSame(false) => hbFails
  // Two verdicts joined: false where either is, with each kind of falsity either shows (t340's two
  // values, t35's no value against a value: the union, HOOKEQSET; t31's no value at a zero divisor
  // against a value, HOOKSUP2); else open where either is open.
  // Where either is a falsity by an absence carried through an application (T30), the join is that
  // kind, its ids the union of both verdicts' (hbIdsOf), so no id either states is lost.
  rule hbJoin(A, B) => hbJoinCarry(hbIsStrict(A) orBool hbIsStrict(B), A, B)
  rule hbJoinCarry(true, A, B) => hbStrict(hbIdsOf(A) |Set hbIdsOf(B))
  rule hbJoinCarry(false, A, B) => hbJoinDiv(hb31(A) orBool hb31(B), hb340(A) orBool hb340(B), hb35(A) orBool hb35(B), A, B)
  rule hbIsStrict(hbStrict(_)) => true
  rule hbIsStrict(_) => false [owise]
  rule hbIdsOf(hbHolds) => .Set
  rule hbIdsOf(hbOpen) => .Set
  rule hbIdsOf(hbFails) => SetItem(hookEqValues())
  rule hbIdsOf(hbVoids) => SetItem(setOverlapEntry())
  rule hbIdsOf(hbBoth) => SetItem(hookEqValues()) SetItem(setOverlapEntry())
  rule hbIdsOf(hbDivs(F, V)) => SetItem(intDivEntry()) |Set #if F #then SetItem(hookEqValues()) #else .Set #fi |Set #if V #then SetItem(setOverlapEntry()) #else .Set #fi
  rule hbIdsOf(hbStrict(S:Set)) => S
  rule hb340(hbStrict(S:Set)) => hookEqValues() in S
  rule hb35(hbStrict(S:Set)) => setOverlapEntry() in S
  rule hbJoinDiv(true, F, V, _, _) => hbDivs(F, V)
  rule hbJoinDiv(false, F, V, A, B) => hbJoinBy(F, V, A, B)
  rule hbJoinBy(true, true, _, _) => hbBoth
  rule hbJoinBy(true, false, _, _) => hbFails
  rule hbJoinBy(false, true, _, _) => hbVoids
  rule hbJoinBy(false, false, hbHolds, R) => R
  rule hbJoinBy(false, false, hbOpen, _) => hbOpen
  rule hb340(hbFails) => true
  rule hb340(hbBoth) => true
  rule hb340(hbVoids) => false
  rule hb340(hbHolds) => false
  rule hb340(hbOpen) => false
  rule hb35(hbVoids) => true
  rule hb35(hbBoth) => true
  rule hb35(hbFails) => false
  rule hb35(hbHolds) => false
  rule hb35(hbOpen) => false
  rule hb340(hbDivs(F, _)) => F
  rule hb35(hbDivs(_, V)) => V
  rule hb31(hbDivs(_, _)) => true
  rule hb31(hbStrict(S:Set)) => intDivEntry() in S
  rule hb31(_) => false [owise]
  rule hbTerm(_, _, Rho, `kore'ElemVar`(X:KoreId, S:KoreSort)) => hbVar(Rho, `kore'ElemVar`(X, S))
  rule hbTerm(At, _, _, \dv { S:KoreSort } ( L:KoreString )) => hbLit(hbLitOf(At, S, L))   // hbLitOf, hbSymOf: litOf's, hbHookSym's value, read once a sentence (hbMemoIn)
  rule hbTerm(At, Sy, Rho, `kore'App`(G:KoreSymbolId, .KoreSorts, Ps:KorePatterns)) => hbApp(hbSymOf(At, Sy, G), hookOf(At, G), hbTerms(At, Sy, Rho, Ps))
  // a right side \and(T, \top) in either order or nesting is T (ACREAD, conjNoTop)
  rule [acread-hb-term]: hbTerm(At, Sy, Rho, \and { S:KoreSort } ( Ps:KorePatterns )) => hbTerm(At, Sy, Rho, oneConj(\and { S } ( Ps )))
    requires oneConjOk(\and { S } ( Ps ))
  rule hbTerm(_, _, _, _) => hNone [owise]
  rule hbVar(Rho, V:KorePattern) => {Rho:Map [ V ]}:>HVal requires V in_keys(Rho)
  rule hbVar(Rho, V:KorePattern) => hNone requires notBool V in_keys(Rho)
  rule hbLit(dvLitBool(B)) => hBool(B)
  // A \dv of a sort hooked INT.Int, its text a literal of Int (litOf, intLit): its integer, one per
  // value whatever the spelling ("7", "07", "+7"; kk:t405-hook-attribute [ruling.kore] (3)). HOOKEQ1.
  rule [t405-hook-eq-int-literal]: hbLit(dvLitInt(I)) => hInt(I)
  rule hbLit(_) => hNone [owise]
  rule hbApp(true, H, hbVals(L)) => hbAppBy(hbListHook(H) orBool hbSetHook(H), H, L)
  // An application of any symbol, hooked or not, one of whose arguments has no value (T30) has none:
  // kk:t30-hooks-strict, settled, (1) (an application denotes its symbol's extension to argument
  // sets at its arguments' denotations, the empty set at an empty argument; no sentence changes
  // that) and (2) (the absence of 1 /Int 0 passes through ==Int and #if). The absence's ids are the
  // arguments' and t30's, added at one site (rule t30-hook-eq-strict-carry), whatever the head.
  rule hbApp(_, _, hbAbsArgs(S:Set)) => hStrict(S)
  rule hbApp(_, _, _) => hNone [owise]
  // The one site that adds t30's id where an absence passes through an application (k-rust-a8's
  // ruling of 2026-12-03 15:00, item 1): every reader of a carried absence (hbAtBy's
  // t30-hook-eq-strict-fails) reads these ids.
  rule [t30-hook-eq-strict-carry]: hStrict(S:Set) => hAbs(S |Set SetItem(hooksStrictEntry()))
  rule hbAppBy(false, H, L) => hbBitVal(intBitHook(H), hbIntVal(intDivHook(H), hookValue(H, L)))
  // A division hook's no value (divDom's h2NoneStated at a zero divisor, hNoValueStated since H2NONE)
  // is kk:t31-int-division's stated absence (HOOKSUP2): hDivNone, which hbAtBy reads (rule
  // t31-hook-eq-int-div-zero-fails).
  rule [t31-hook-eq-int-div-zero-none]: hbIntVal(true, hNoValueStated) => hDivNone
  rule hbIntVal(_, V) => V [owise]
  // A bit-range hook's no value (bitRangeDom's h2NoneStated at IDX < 0 or LEN < 0, sextDom's at IDX < 0
  // or LEN <= 0) is kk:t201-int-bitrange's stated absence (HOOKREAD-B2, k-rust-a8's ruling of
  // 2026-12-04, item 1): an absence whose id is t201's, the premise's, which hbAtBy reads as any (rule
  // t30-hook-eq-strict-fails) and hbCons carries; it marks the sentence (hookEqBit), which records
  // t836's no model and is answered by no rule (B3HC-05; the HOOKEQB note of section 9). The division and bit-range hooks are disjoint, so
  // hbIntVal passes a bit-range hook's value here unchanged.
  rule [t201-hook-eq-int-bitrange-none]: hbBitVal(true, hNoValueStated) => hAbs(SetItem(intBitEntry()))
  rule hbBitVal(_, V) => V [owise]
  rule hbAppBy(true, H, L) => hbList(H, L)
  // A list value (HOOKEQ4): hSeq(L), L its items in order, each an integer or a Boolean read
  // (hInt, hBool: KItem's own domain, the element's argument sort at libSig). kk:t34-collection-values
  // [ruling] and [ruling.kore] (3): the empty sequence, the one of one item, the concatenation, and the
  // number of items, which counts an item as often as it occurs. The number is written by LIST.size's
  // own label, `sizeList`: size(L) has more than one parse beside the parametric sizeMInt production,
  // and the no-Z3 frontend does not choose (NOZ3).
  rule hbList("LIST.unit", .List) => hSeq(.List)
  rule hbList("LIST.element", ListItem(hInt(I))) => hSeq(ListItem(hInt(I)))
  rule hbList("LIST.element", ListItem(hBool(B))) => hSeq(ListItem(hBool(B)))
  rule hbList("LIST.concat", ListItem(hSeq(A:List)) ListItem(hSeq(B:List))) => hSeq(A:List B:List)
  rule [t34-hook-eq-list-size]: hbList("LIST.size", ListItem(hSeq(A:List))) => hInt(`sizeList`(A:List))
  // HOOKREADA: pushList(K, L) is the list of K followed by L's items in order (kk:t564-list-push, settled,
  // form hook-value), at an item read as an element is (an integer or a Boolean, KItem's own domain);
  // at any other argument no row applies and the application is not read (hNone), so the sentence stays.
  rule [t564-hook-eq-list-push]: hbList("LIST.push", ListItem(hInt(I)) ListItem(hSeq(B:List))) => hSeq(ListItem(hInt(I)) B:List)
  rule hbList("LIST.push", ListItem(hBool(X)) ListItem(hSeq(B:List))) => hSeq(ListItem(hBool(X)) B:List)
  // A set value (HOOKEQSET): hSet(L), L its items, each once, in the order written (the order carries
  // no meaning: rule t34-hook-eq-set-values compares the items alone). kk:t34-collection-values [ruling]
  // and [ruling.kore] (3): the empty set and the set of one item; kk:t35-set-concat-overlap [ruling]: the
  // concatenation of two sets with no item in common is the set of the items of both, and has no value
  // where they have one (hsConcat). An argument with no value leaves the application none
  // (kk:t30-hooks-strict (1)); since T30 that is read for every application at once, before any hook
  // (hbCons's hbAbsArgs, hbApp's rule to hStrict, ids t35's and t30's), so no hVoid reaches hbList.
  rule hbList("SET.unit", .List) => hSet(.List)
  rule hbList("SET.element", ListItem(hInt(I))) => hSet(ListItem(hInt(I)))
  rule hbList("SET.element", ListItem(hBool(B))) => hSet(ListItem(hBool(B)))
  rule hbList("SET.concat", ListItem(hSet(A:List)) ListItem(hSet(B:List))) => hsConcat(intersectSet(listSet(A:List), listSet(B:List)) ==K .Set, A, B)
  rule [t35-hook-eq-set-disjoint]: hsConcat(true, A:List, B:List) => hSet(A:List B:List)
  rule [t35-hook-eq-set-overlap-void]: hsConcat(false, _, _) => hVoid
  // HOOKREADA: S1 |Set S2 is the set of the items of either, each once (kk:t503-set-difference-intersection,
  // settled, form hook-value, (3u)): S1's items, then those of S2 that are no item of S1 (hsNotIn), a value
  // at every two sets, those with an item in common included.
  rule [t503-hook-eq-set-union]: hbList("SET.union", ListItem(hSet(A:List)) ListItem(hSet(B:List))) => hSet(A:List hsNotIn(B, listSet(A)))
  rule hsNotIn(.List, _) => .List
  rule hsNotIn(ListItem(X) L, S) => #if X in S #then .List #else ListItem(X) #fi hsNotIn(L, S)
  rule hbList(_, _) => hNone [owise]
  rule hbTerms(_, _, _, .KorePatterns) => hbVals(.List)
  rule hbTerms(At, Sy, Rho, `kore'Patterns`(P:KorePattern, Ps:KorePatterns)) => hbCons(hbTerm(At, Sy, Rho, P), hbTerms(At, Sy, Rho, Ps))
  rule hbCons(hBool(B), hbVals(L)) => hbVals(ListItem(hBool(B)) L)
  rule hbCons(hInt(I), hbVals(L)) => hbVals(ListItem(hInt(I)) L)
  rule hbCons(hSeq(A:List), hbVals(L)) => hbVals(ListItem(hSeq(A)) L)
  rule hbCons(hSet(A:List), hbVals(L)) => hbVals(ListItem(hSet(A)) L)
  // An argument with no value (T30): the arguments are read as having an absence, its ids the
  // entries that state it, kept apart from hbVals so that no hook and no sibling's argument test
  // reads it as a value. An absence wins over an argument not read (hNone): the application has no
  // value whatever that argument is (kk:t30-hooks-strict (1), "whatever its other arguments are").
  rule hbCons(hDivNone, V:HbVals) => hbAbsArgs(SetItem(intDivEntry()) |Set hbAbsOf(V))
  rule hbCons(hVoid, V:HbVals) => hbAbsArgs(SetItem(setOverlapEntry()) |Set hbAbsOf(V))
  rule hbCons(hAbs(S:Set), V:HbVals) => hbAbsArgs(S |Set hbAbsOf(V))
  rule hbCons(X:HVal, hbAbsArgs(S:Set)) => hbAbsArgs(S) requires notBool hbIsNone(X)
  rule hbCons(_, _) => hbNoVals [owise]
  rule hbAbsOf(hbAbsArgs(S:Set)) => S
  rule hbAbsOf(_) => .Set [owise]
  rule hbIsNone(hDivNone) => true
  rule hbIsNone(hVoid) => true
  rule hbIsNone(hAbs(_)) => true
  rule hbIsNone(_) => false [owise]
  rule hbIsAbs(hAbs(_)) => true
  rule hbIsAbs(_) => false [owise]
  rule hbHasVal(hBool(_)) => true
  rule hbHasVal(hInt(_)) => true
  rule hbHasVal(hSeq(_)) => true
  rule hbHasVal(hSet(_)) => true
  rule hbHasVal(_) => false [owise]
  rule hbPred(_, _, _, \top { _:KoreSort } ( )) => hBool(true)
  rule hbPred(At, Sy, Rho, \and { _:KoreSort } ( Ps:KorePatterns )) => hbConj(At, Sy, Rho, Ps)
  rule hbPred(At, Sy, Rho, \in { _:KoreSort , _:KoreSort } ( X:KorePattern , T:KorePattern )) => hbInAt(At, Sy, Rho, hbTerm(At, Sy, Rho, X), T)
  // HOOKKEPT: \in(X, \and(A, B)), B no \top, holds where X's element is in both: a conjunction denotes
  // the intersection of its operands' sets (introduction-to-matching-logic.tex:732-736), so where A and
  // B each denote one element it holds exactly where X is A's and B's. kompile writes an argument
  // pattern so where a literal and a variable are both given (domains.md:1143, false andBool _:
  // \in(X0, \and(\dv false, _Gen0))). \and(T, \top) is T (hbTerm), as before.
  // Alternative (MUTATIONS.toml hookkept-in-and-unread): such a conjunct not read, as before.
  // ACREAD2 (V-K231 finding 2): the set \and is read by its conjuncts (conjNoTop, section 1), never by
  // an operand's place. \and is associative and commutative with unit \top, and hbAnd is associative
  // and commutative over hBool and hNone (false absorbs, true is the unit), so folding hbAnd over the
  // conjuncts other than \top gives one value for every order and nesting: \in(X, \and(\top, T)) is
  // read as \in(X, \and(T, \top)), and \and(A, B, \top) as \and(A, \and(B, \top)). Before, the rule
  // read two operands only, with the second no \top, so \and(\top, T) gave hNone where \and(T, \top)
  // was decided (mutation hookkept-in-and-operands-as-written). One conjunct is read as itself (oneConj); an
  // \and of \top alone is left to hbTerm, as before.
  rule [hookkept-in-and]: hbInAt(At, Sy, Rho, V, \and { S:KoreSort } ( Ps:KorePatterns ))
    => hbInAll(At, Sy, Rho, V, conjNoTop(\and { S } ( Ps )))
    requires `sizeList`(conjNoTop(\and { S } ( Ps ))) >=Int 2
  rule hbInAt(At, Sy, Rho, V, \and { S:KoreSort } ( Ps:KorePatterns ))
    => hbInAt(At, Sy, Rho, V, oneConj(\and { S } ( Ps )))
    requires oneConjOk(\and { S } ( Ps ))
  rule hbInAt(At, Sy, Rho, V, T) => hbEqv(V, hbTerm(At, Sy, Rho, T)) [owise]
  rule hbInAll(At, Sy, Rho, V, ListItem(A:KorePattern) .List) => hbInAt(At, Sy, Rho, V, A)
  rule hbInAll(At, Sy, Rho, V, ListItem(A:KorePattern) L:List) => hbAnd(hbInAt(At, Sy, Rho, V, A), hbInAll(At, Sy, Rho, V, L))
    requires L =/=K .List
  rule hbInAll(_, _, _, _, _) => hNone [owise]
  rule hbTopP(\top { _:KoreSort } ( )) => true
  rule hbTopP(_) => false [owise]
  rule hbPred(At, Sy, Rho, \equals { _:KoreSort , _:KoreSort } ( A:KorePattern , B:KorePattern )) => hbEqv(hbTerm(At, Sy, Rho, A), hbTerm(At, Sy, Rho, B))
  rule hbPred(_, _, _, _) => hNone [owise]
  rule hbConj(_, _, _, .KorePatterns) => hBool(true)
  rule hbConj(At, Sy, Rho, `kore'Patterns`(P:KorePattern, Ps:KorePatterns)) => hbAnd(hbPred(At, Sy, Rho, P), hbConj(At, Sy, Rho, Ps))
  rule hbAnd(hBool(A), hBool(B)) => hBool(A andBool B)
  rule hbAnd(hBool(false), hNone) => hBool(false)   // one conjunct fails: the \and is empty whatever the other is
  rule hbAnd(hNone, hBool(false)) => hBool(false)
  rule hbAnd(_, _) => hNone [owise]
  rule hbEqv(hBool(A), hBool(B)) => hBool(A ==Bool B)
  rule hbEqv(hInt(A), hInt(B)) => hBool(A ==Int B)
  rule hbEqv(_, _) => hNone [owise]
  rule hbFalseIn(L) => hbHasMark(L, hookEqFalse)
  rule hbHasMark(.List, _) => false
  rule hbHasMark(ListItem(X:KItem) L:List, M:EqAx) => X ==K M orElseBool hbHasMark(L, M)
  rule setOverlapEntry() => "kk:t35-set-concat-overlap"
  rule intDivEntry() => "kk:t31-int-division"
  rule intBitEntry() => "kk:t201-int-bitrange"
  rule [t340-hook-eq-false-no-model]: hbFalseBy(true, _) => evNoModelAt(SetItem(hookEqValues()))
  rule hbFalseBy(false, E) => E

  // ---------------------------------------------------------------- a collection concatenation's own order sentences (HOOKEQC)
  //
  // An equality (section 6) of a symbol F declared with hook{}("LIST.concat"), hook{}("SET.concat") or
  // hook{}("MAP.concat") at the library's signature (S, S) : S, S a sort hooked LIST.List, SET.Set or
  // MAP.Map whose element is declared at SortKItem{} (kk:t405-hook-attribute [ruling.kore] (2)'s test,
  // c1Sig, section 12), may be one of the sentences the hook attribute adds at S already
  // (kk:t405-hook-attribute (D); kk:t34-collection-values [ruling.kore] (2)(b), which writes them, at
  // UNIT and CONCAT any symbols declared with S's domain's unit and concat hooks):
  //   - the units:   CONCAT(UNIT(), A) = A and CONCAT(A, UNIT()) = A;
  //   - associativity: CONCAT(CONCAT(A, B), C) = CONCAT(A, CONCAT(B, C)),
  // A, B and C element variables. These hold of the hook at every element, which t34's no junk makes
  // a finite sequence, set or map: the concatenation of sequences is total and associative with the
  // empty sequence its unit (t34 [ruling] and reason (3)); for SET.Set and MAP.Map they hold also where
  // one side has no value, the other then having none (t34 [ruling.kore] (2)(b); kk:t35-set-concat-overlap,
  // kk:t36-map-concat: both sides of the associativity sentence have a value exactly where A, B and C
  // have pairwise no item or key in common, and both sides of a unit sentence have one at every A).
  // So such a sentence states nothing the hook does not, as a BOOL hook's true sentence above
  // (kk:t193-hook-eq-user (3), kk:t341-hook-eq-owise (5)), and it is dropped from F's list
  // (rule t34-hook-eq-order-adds-nothing); where every one is, the hook gives F's value (plainHook,
  // section 12). Each operand an equality applies F is one entry of F's list (bareEquality), so the
  // associativity sentence is two, one per direction, and each is recognised on its own, by its form:
  // its variables at the places the law names (the same variable where the law repeats one), and its
  // unit and inner concatenation by their hooks and sorts, not by name or by the sentence's
  // attributes. A premise is not read: an implication whose conclusion holds at every valuation holds.
  // At a Set or a Map cell collection's sort S, F the symbol at S hooked with S's own domain's concat
  // hook, the same sentences are read the same way (rule t405-hook-eq-order-cell-sort, below):
  // kk:t405-hook-attribute [ruling.kore] (5) states kk:t34-collection-values's [ruling.kore] (2) at S
  // (t34 [ruling.kore] (4)), its order sentences (b) included, and at a SET collection it states them
  // "whichever answer the point below gets", kk:t207-hook-result-sort (5)'s shared instance: so under
  // each of t207's readings the units and associativity at S are sentences the hook convention already
  // states, and the written ones state nothing beside them. A List cell collection's sort is not read
  // here (c1Sym's cellSym admits none: t207 (6)'s point).
  // Not decided here, and kept on F's list (which no longer blocks F's value, HOOKSENT at hookBy): a sentence of another form, Set's and Map's
  // commutativity among them (which kompile 7.1.337 does not write). At LIST.concat such a sentence is
  // read next by witness (hlKeep, HOOKEQ4, below).
  // Set's idempotency sentence at the library's Set sort is no sentence of the theory
  // (kk:t35-set-concat-overlap [ruling.kore] (4); erratumOf, section 3), nor at a Set cell
  // collection's sort, where it is held open (kk:t207-hook-result-sort [ruling.kore] (3), rule
  // t207-held-open-cell-set-idem, section 3), nor at a signature of t207 [ruling] (7), held open by
  // (3)'s second form (rule t207-held-open-other-sig-idem): none reaches here.
  // Decided once, where the context is built (ctxOf), over the equation axioms and the equalities.
  // The concatenation hooks of kk:t34-collection-values [ruling.kore] (2)(b)'s three sorts.
  rule [t34-hook-eq-concat-hooks]: ccConcatHook(H) => H ==String "LIST.concat" orBool H ==String "SET.concat" orBool H ==String "MAP.concat"
  rule ccUnitHook("LIST.concat") => "LIST.unit"
  rule ccUnitHook("SET.concat")  => "SET.unit"
  rule ccUnitHook("MAP.concat")  => "MAP.unit"
  rule ccUnitHook(_) => "" [owise]
  // F at the library's signature (c1Sig), or at a Set or a Map cell collection's sort with its own
  // domain's concat hook (c1Or's cellSym, as c1Sym reads it; kk:t405-hook-attribute [ruling.kore] (5),
  // kk:t34-collection-values [ruling.kore] (4)).
  rule [t405-hook-eq-order-cell-sort]: ccConcat(Sy, At, F:KoreSymbolId) => ccConcatHook(hookOf(At, F)) andBool c1SymBy(Sy, At, F, hookOf(At, F))   // c1SymBy: c1Sig, then c1Or's cellSym, at F's hook
    requires F in_keys(Sy)
  rule ccConcat(Sy, _, F:KoreSymbolId) => false requires notBool F in_keys(Sy)
  // As hbKeep: each key's entry from its own entry, the keys in the text's order (keysAmong).
  rule ccKeep(E, At, Sy) => ccKeepKeys(E, At, Sy, keysAmong(symIds(At), E))
  rule ccKeepKeys(E, _, _, .List) => E
  rule ccKeepKeys(E, At, Sy, ListItem(F:KoreSymbolId) Ks) => ccKeepKeys(ccKeepAt(ccConcat(Sy, At, F), E, At, Sy, F), At, Sy, Ks)
  rule ccKeepKeys(E, At, Sy, ListItem(_) Ks) => ccKeepKeys(E, At, Sy, Ks) [owise]
  rule ccKeepAt(false, E, _, _, _) => E
  rule [t34-hook-eq-order-sifted]: ccKeepAt(true, E, At, Sy, F:KoreSymbolId) => ccSet(E, F, ccSift(At, Sy, F, eqsAt(E, F)))
  rule ccSet(E, F:KoreSymbolId, .List) => removeAll(E, SetItem(F))
  rule ccSet(E, F:KoreSymbolId, K) => E:Map [ F <- K ] requires K =/=K .List
  rule ccSift(_, _, _, .List) => .List
  rule ccSift(At, Sy, F:KoreSymbolId, ListItem(Q) L) => #if ccOrder(At, Sy, F, Q) #then ccSift(At, Sy, F, L) #else ListItem(Q) ccSift(At, Sy, F, L) #fi
  rule [t34-hook-eq-order-adds-nothing]: ccOrder(At, Sy, F:KoreSymbolId, eqn(_, _, Ts:KorePatterns, _, Q:KorePattern, _)) => ccShape(At, Sy, F, Ts, Q)
  rule ccOrder(_, _, _, _) => false [owise]
  rule ccShape(At, Sy, F:KoreSymbolId, `kore'Patterns`(A:KorePattern, `kore'Patterns`(B:KorePattern, .KorePatterns)), Q:KorePattern)
    => ccUnitL(At, Sy, F, A, B, Q) orBool ccUnitR(At, Sy, F, A, B, Q) orBool ccAssocL(F, A, B, Q) orBool ccAssocR(F, A, B, Q)
  rule ccShape(_, _, _, _, _) => false [owise]
  // CONCAT(UNIT(), V) = V and CONCAT(V, UNIT()) = V.
  rule [t34-hook-eq-unit-left]: ccUnitL(At, Sy, F:KoreSymbolId, `kore'App`(U:KoreSymbolId, .KoreSorts, .KorePatterns), V:KorePattern, Q:KorePattern)
    => ccUnit(Sy, At, F, U) andBool ccVar(V) andBool V ==K Q
  rule ccUnitL(_, _, _, _, _, _) => false [owise]
  rule [t34-hook-eq-unit-right]: ccUnitR(At, Sy, F:KoreSymbolId, V:KorePattern, `kore'App`(U:KoreSymbolId, .KoreSorts, .KorePatterns), Q:KorePattern)
    => ccUnit(Sy, At, F, U) andBool ccVar(V) andBool V ==K Q
  rule ccUnitR(_, _, _, _, _, _) => false [owise]
  // CONCAT(CONCAT(X, Y), Z) = CONCAT(X, CONCAT(Y, Z)), held for either operand.
  rule [t34-hook-eq-assoc-left]: ccAssocL(F:KoreSymbolId, `kore'App`(G:KoreSymbolId, .KoreSorts, `kore'Patterns`(X:KorePattern, `kore'Patterns`(Y:KorePattern, .KorePatterns))), Z:KorePattern,
                                   `kore'App`(G2:KoreSymbolId, .KoreSorts, `kore'Patterns`(X2:KorePattern, `kore'Patterns`(`kore'App`(G3:KoreSymbolId, .KoreSorts, `kore'Patterns`(Y2:KorePattern, `kore'Patterns`(Z2:KorePattern, .KorePatterns))), .KorePatterns))))
    => G ==K F andBool G2 ==K F andBool G3 ==K F andBool ccVar(X) andBool ccVar(Y) andBool ccVar(Z) andBool X ==K X2 andBool Y ==K Y2 andBool Z ==K Z2
  rule ccAssocL(_, _, _, _) => false [owise]
  rule [t34-hook-eq-assoc-right]: ccAssocR(F:KoreSymbolId, X:KorePattern, `kore'App`(G:KoreSymbolId, .KoreSorts, `kore'Patterns`(Y:KorePattern, `kore'Patterns`(Z:KorePattern, .KorePatterns))),
                                   `kore'App`(G2:KoreSymbolId, .KoreSorts, `kore'Patterns`(`kore'App`(G3:KoreSymbolId, .KoreSorts, `kore'Patterns`(X2:KorePattern, `kore'Patterns`(Y2:KorePattern, .KorePatterns))), `kore'Patterns`(Z2:KorePattern, .KorePatterns))))
    => G ==K F andBool G2 ==K F andBool G3 ==K F andBool ccVar(X) andBool ccVar(Y) andBool ccVar(Z) andBool X ==K X2 andBool Y ==K Y2 andBool Z ==K Z2
  rule ccAssocR(_, _, _, _) => false [owise]
  // U is declared with the unit hook of F's domain, at the library's signature () : S, S F's sort.
  rule ccUnit(Sy, At, F:KoreSymbolId, U:KoreSymbolId) => hookOf(At, U) ==String ccUnitHook(hookOf(At, F)) andBool c1Sym(Sy, At, U) andBool ccSameResult(Sy, F, U)
  rule ccSameResult(Sy, F:KoreSymbolId, U:KoreSymbolId) => ccSameDecl(Sy:Map [ F ] orDefault F, Sy:Map [ U ] orDefault U)
    requires F in_keys(Sy) andBool U in_keys(Sy)
  rule ccSameResult(_, _, _) => false [owise]
  rule ccSameDecl(Fd:SymDecl, Ud:SymDecl) => resultOf(Fd) ==K resultOf(Ud)
  // Where either entry is no SymDecl, false, as at an absent key (CASTS2, k-rust-a8's ruling 1 of
  // 2026-12-04; resultIn's kitemSort() at both would otherwise compare equal). No text reaches it:
  // the symbol map's writer invariant beside readSentence.
  rule ccSameDecl(_, _) => false [owise]
  rule ccVar(`kore'ElemVar`(_:KoreId, _:KoreSort)) => true
  rule ccVar(_) => false [owise]

  // ---------------------------------------------------------------- KEQUAL.ite's own sentences, per sentence (ITEINST2)
  //
  // A sentence in the form of an equation axiom, \implies(P, \equals(F{Ss}(C, X, Y), Q)), whose first
  // operand applies a symbol F declared function{}() and hooked KEQUAL.ite at ground sort arguments Ss
  // passing the hook's signature at that instance (iteApp: Bool, S, S to S; KEQSLICE), is a sentence of
  // the text beside the value the hook gives F{Ss} (kk:t193-hook-eq-user; kk:t336-ite-own-hook [ruling]
  // and reason (4)). A declaration with sort parameters is one symbol per instance, and the hook gives
  // each instance the operation at that instance's sorts (kk:t454-sort-parametric-hook-signature
  // [ruling] and reason (1)): F{Ss}(c, x, y) is x where c is true and y where c is false, at every x and
  // y of S (kk:t32-keq-ite), and has no value where an argument has none (kk:t30-hooks-strict). What
  // such a sentence states of that value is decided here, sentence by sentence, from the sentence, the
  // attributes and the symbols alone: no map of sentences is built and no fold reads one, so no
  // decision depends on the order of anything (KEYSORDER).
  //   - True (iteTrue, rule t336-ite-sentence-true-adds-nothing): at each valuation of its variables
  //     of a sort hooked BOOL.Bool, each at true and at false (hbRhos), every other variable left as
  //     written, either the premise fails, or it holds and the sentence is true of the conditional.
  //     The premise is read conjunct by conjunct: \top holds; \in(X, V), X and V element variables of
  //     one sort not hooked BOOL.Bool, holds where X and V are one element, so X is read as V where it
  //     holds (iteRen; kompile writes each argument's variable so); every other conjunct is read by the
  //     BOOL hooks (hbPred). A conjunct false there makes the \and empty, and the sentence states
  //     nothing there. Where the premise holds, the condition read by the hooks (hbTerm) chooses a
  //     branch, and the sentence is true there where the branch not taken is an element variable (one
  //     element at every valuation, so the conditional's value is the chosen branch's, t30) and the
  //     chosen branch and the right side, \and(T, \top) read as T (andTop), are one term once each X
  //     is read as its V, or are one Bool value. Such a sentence is true of the hook's value at every
  //     valuation and adds no value (t336 reason (4)); readAxiom reads it as read (section 6), so it
  //     puts neither F nor a symbol of its premise into cxUnread's U, and F{Ss}'s applications take
  //     the hook's value (iteAt, plainHook). K-EQUAL's two equations, ite(C, B1, _) = B1 under
  //     C = true and ite(C, _, B2) = B2 under notBool(C) = true, as kompile writes them at
  //     ite{SortK{}} in every text, are true so: K's library states its own conditional, and they no
  //     longer stop ite or BOOL.not.
  //   - False (the retired whole-text rule t340-ite-sentence-false): every variable is of a sort hooked BOOL.Bool
  //     or INT.Int (at most four of Int's, as hbEqnBy's witnesses are), and at one valuation of them
  //     (hbRhos: Bool's at true and false, Int's at the integers 0, 1, -1 and 2, each an element the
  //     variable ranges over, kk:t405-hook-attribute (D)) the premise holds, the condition is a Bool
  //     value, both branches have values, and the chosen branch's value differs from the right side's.
  //     There the conditional's value is the chosen branch's (t32, t30) and the sentence states
  //     another value of the same application: the text has no model
  //     (kk:t340-hook-eq-values, settled, form no-model), whatever the run applies: P3's (the
  //     whole-text check that answered it, iteFalseText, is retired since P3CUT2).
  //   - False by an absence (the retired rule t30-ite-sentence-absent-false; T30): with the same
  //     variables, at one valuation the premise holds, an argument of the conditional has no value
  //     (a division at a zero divisor, kk:t31-int-division; an overlap, kk:t35-set-concat-overlap; or
  //     an application at such an argument), and the right side has a value. The conditional is an
  //     application, so it denotes the empty set there whatever its other arguments are
  //     (kk:t30-hooks-strict (1); (2) names #if's arguments), and the sentence, stating it equal to one
  //     element, is false there: the text has no model. The sentence, written, gives the application
  //     an element where the absence's own entry and t30 state it has none: written facts that leave
  //     an application no allowed denotation, kk:t836-written-facts-no-denotation's construct (its
  //     clause (c) with the empty value carried through an application, its reason (4a'): the clauses
  //     are instances, not its boundary), and t836 names that no model; the absence's entry and t30
  //     state the empty value only, and are its premise (t836 reason (8); k-rust-a8's ruling of
  //     2026-12-04, HOOKT836, in place of the ruling of 2026-12-03 15:00, item 1, which named them:
  //     c1285, nomodel {t836}): P3's too since P3CUT2, which retired the check (rule
  //     t836-ite-absent-no-model) with the other whole-text checks.
  // The two False cases decided only that the text has no model, P3's; since P3CUT2 no rule reads them,
  // and such a sentence is one of the rest. Anything else is not decided: the sentence stays unread,
  // F and every symbol it applies stay in U,
  // and since HOOKSENT each such application has the hook's value beside it (plainHook, section 12). A
  // binder or a set variable, a conjunct the hooks do not read, a condition no Bool value with no
  // argument read as absent, a branch not taken that may have no value at a valuation where that is
  // not read, and a right side that is not the chosen branch at a variable of another sort are such. A head with a sort variable among its sort arguments (an
  // axiom{R, S} at ite{S}) speaks of every instance and is not decided here.
  // The alternative (mutation t336-ite-sentence-true-taken, an edit of rule
  // t336-ite-sentence-true-adds-nothing to false) is kore.k before ITEINST2: no such sentence read.
  rule iteHead(At, Sy, `kore'App`(F:KoreSymbolId, `kore'Sorts`(S0:KoreSort, Ss:KoreSorts), Ts:KorePatterns))
    => sortVarsIn(sortList(`kore'Sorts`(S0, Ss))) ==K .Set andBool fnAttr(At, F)
       andBool iteApp(Sy, At, `kore'App`(F, `kore'Sorts`(S0, Ss), Ts))
  rule iteHead(_, _, _) => false [owise]
  // BOOLHELP: the conjunctions and disjunctions that guard a walk over valuations (hbRhos, up to
  // 2^b * 4^4 of them) are written with andThenBool and orElseBool, the cheap test on the left and the
  // walk on the right. krust reads both operands of andBool and orBool, so in the form B1 andBool B2
  // the walk was made at every sentence of the text, ite's or not; it reads the right operand of andThenBool only at a left true and of
  // orElseBool only at a left false. Every operand here is an application of a function declared
  // total (each with an owise rule) over values, so it has one value, true or false, and B1
  // andThenBool B2 means B1 andBool B2 (orElseBool orBool): the short circuit is evaluation order
  // alone, and no answer changes. A walk over a List stopped at its first false (iteAll) or first
  // true gives the value of the whole conjunction or disjunction.
  rule [t336-ite-sentence-true-adds-nothing]: iteTrue(At, Sy, P:KorePattern, A:KorePattern, Q:KorePattern)
    => iteHead(At, Sy, A) andThenBool iteVarsOk(hbVarsIn(ListItem(P) patList(iteArgs(A)) ListItem(Q), .Set, .List))
       andThenBool iteAll(At, Sy, hbRhos(At, iteBoolVars(At, hbVarsIn(ListItem(P) patList(iteArgs(A)) ListItem(Q), .Set, .List))), iteArgs(A), P, Q)
  rule iteVarsOk(.List) => true
  rule iteVarsOk(ListItem(`kore'ElemVar`(_:KoreId, _:KoreSort)) L) => iteVarsOk(L)
  rule iteVarsOk(ListItem(_) _) => false [owise]
  rule iteBoolVars(_, .List) => .List
  rule iteBoolVars(At, ListItem(`kore'ElemVar`(X:KoreId, S:KoreSort)) L)
    => #if domainSort(At, S, "BOOL.Bool") #then ListItem(`kore'ElemVar`(X, S)) #else .List #fi iteBoolVars(At, L)
  rule iteBoolVars(At, ListItem(_) L) => iteBoolVars(At, L) [owise]
  rule iteAll(_, _, .List, _, _, _) => true
  rule iteAll(At, Sy, ListItem(Rho:Map) L, Ts:KorePatterns, P:KorePattern, Q:KorePattern) => iteAtRho(At, Sy, Rho, Ts, P, Q) andThenBool iteAll(At, Sy, L, Ts, P, Q)
  rule iteAll(_, _, ListItem(_) _, _, _, _) => false [owise]
  rule iteAtRho(At, Sy, Rho, `kore'Patterns`(C:KorePattern, `kore'Patterns`(X:KorePattern, `kore'Patterns`(Y:KorePattern, .KorePatterns))), P:KorePattern, Q:KorePattern)
    => iteAtBy(At, Sy, Rho, itePrem(At, Sy, Rho, P, .Map), C, X, Y, Q)
  rule iteAtRho(_, _, _, _, _, _) => false [owise]   // not reached: iteApp holds of three arguments only
  rule iteAtBy(_, _, _, ipOk(false, _), _, _, _, _) => true   // the premise fails there: the sentence states nothing
  rule iteAtBy(At, Sy, Rho, ipOk(true, M), C:KorePattern, X:KorePattern, Y:KorePattern, Q:KorePattern) => iteBranch(At, Sy, Rho, M, hbTerm(At, Sy, Rho, C), X, Y, andTop(Q))
  rule iteAtBy(_, _, _, _, _, _, _, _) => false [owise]
  // The branch not taken is an element variable, one element at every valuation: the conditional
  // has no value where an argument has none (kk:t30-hooks-strict), so a branch not taken that may
  // have none is not decided.
  rule [t30-ite-untaken-guard-true]: iteBranch(At, Sy, Rho, M, hBool(true), X:KorePattern, Y:KorePattern, Q:KorePattern) => ccVar(Y) andBool iteSame(At, Sy, Rho, M, andTop(X), Q)
  rule [t30-ite-untaken-guard-false]: iteBranch(At, Sy, Rho, M, hBool(false), X:KorePattern, Y:KorePattern, Q:KorePattern) => ccVar(X) andBool iteSame(At, Sy, Rho, M, andTop(Y), Q)
  rule iteBranch(_, _, _, _, _, _, _, _) => false [owise]
  rule iteSame(At, Sy, Rho, M, X:KorePattern, Q:KorePattern) => sameReadTerm(At, iteRen(M, X), iteRen(M, Q)) orBool iteSameVal(hbTerm(At, Sy, Rho, X), hbTerm(At, Sy, Rho, Q))
  rule iteSameVal(hBool(A), hBool(B)) => A ==Bool B
  rule iteSameVal(_, _) => false [owise]
  rule iteRen(M, P:KorePattern) => {M:Map [ P ]}:>KorePattern requires P in_keys(M)
  rule iteRen(M, P:KorePattern) => P requires notBool P in_keys(M)
  rule itePrem(_, _, _, \top { _:KoreSort } ( ), M) => ipOk(true, M)
  rule itePrem(At, Sy, Rho, \and { _:KoreSort } ( Ps:KorePatterns ), M) => iteConj(At, Sy, Rho, Ps, M)
  rule itePrem(At, _, _, \in { _:KoreSort , _:KoreSort } ( `kore'ElemVar`(X:KoreId, S:KoreSort) , `kore'ElemVar`(V:KoreId, S2:KoreSort) ), M)
    => ipBind(M, `kore'ElemVar`(X, S), `kore'ElemVar`(V, S2))
    requires S ==K S2 andBool notBool domainSort(At, S, "BOOL.Bool")
  rule itePrem(At, Sy, Rho, P:KorePattern, M) => ipHb(hbPred(At, Sy, Rho, P), M) [owise]
  rule ipBind(M, X:KorePattern, V:KorePattern) => ipOk(true, M:Map [ X <- V ]) requires notBool X in_keys(M)
  rule ipBind(M, X:KorePattern, _) => ipOpen requires X in_keys(M)
  rule ipHb(hBool(B), M) => ipOk(B, M)
  rule ipHb(_, _) => ipOpen [owise]
  rule iteConj(_, _, _, .KorePatterns, M) => ipOk(true, M)
  rule iteConj(At, Sy, Rho, `kore'Patterns`(P:KorePattern, Ps:KorePatterns), M) => ipAnd(itePrem(At, Sy, Rho, P, M), At, Sy, Rho, Ps)
  rule ipAnd(ipOk(false, M), _, _, _, _) => ipOk(false, M)   // one conjunct fails: the \and is empty whatever the others are
  rule ipAnd(ipOk(true, M), At, Sy, Rho, Ps:KorePatterns) => iteConj(At, Sy, Rho, Ps, M)
  rule ipAnd(ipOpen, At, Sy, Rho, Ps:KorePatterns) => ipAfterOpen(iteConj(At, Sy, Rho, Ps, .Map))
  rule ipAnd(_, _, _, _, _) => ipOpen [owise]   // not reached: itePrem gives ipOk or ipOpen
  rule ipAfterOpen(ipOk(false, M)) => ipOk(false, M)
  rule ipAfterOpen(_) => ipOpen [owise]

  // ---------------------------------------------------------------- KEQUAL's own ground sentences (KEQREAD)
  //
  // A sentence of F, F declared with hook{}("KEQUAL.eq") or hook{}("KEQUAL.ne") at the hook's
  // signature (h1Sym: hookSig's (K, K) : B, SortK{} by its whole name, B hooked BOOL.Bool;
  // kk:t405-hook-attribute [ruling.kore] (2)), is a sentence beside the value the hook gives F
  // (kk:t405-hook-attribute A): true or false of that value, its one possible effect a no model where
  // false (kk:t340-hook-eq-values), as a BOOL hook's own sentence is (hbKeep, above).
  // The hook's value at two arguments A and B that each denote one element is true where they denote
  // the same element and false where they denote different ones, and =/=K's is its negation
  // (kk:t32-keq-ite). Which elements two ground terms of K denote is read only from the text's facts,
  // never from their spelling: two constructor terms that agree denote one element where each denotes
  // one (the one-value facts), and two built from heads the facts state apart, through heads the facts
  // state one way, denote two. That is exactly the judgement the run already makes at an application
  // of either hook (keqArgs, section 11, H3: valuesIn, then condMatch, the matcher's facts), so the
  // sentence is read by that judgement, never by a second one: F(A, B)'s value is hookValue's at
  // keqArgs' verdict (keqVal) where keqArgs gives one, and none read (hNone) where it leaves the verdict
  // to a ticket, an asked fact or an unnamed value. The right side and the premise are read as hbKeep
  // reads them (hbTerm, hbPred), each at the empty valuation, and the two values compared as hbKeep
  // compares them (hbAtBy), under the sentence's number (hbRanked, KDRANKBOOL).
  // Only a ground sentence is read (keqEqn): no variable anywhere (hbVarsIn), and each argument a term
  // ctorTerms reads with no variable (constructor-like heads, injections, \dv of a domain the hooks
  // read), the terms keqArgs meets at a run, where the arguments are values. A variable of K ranges over
  // an infinite carrier, and one of Bool's or Int's sort inside an argument is bound by the matcher on
  // its pattern side, not read as an element, so neither is admitted; a function's or a hook's
  // application in an argument is no value and is not admitted either. So:
  //   - true (rule keqread-ground-value, hbHolds): the sentence states nothing the hook does not, and is
  //     dropped from F's list (kk:t193-hook-eq-user (3)); where every one is, hookApp gives F's value;
  //   - false (hbFails): F's list gains hookEqFalse beside the sentences kept (hbSet), and the text has
  //     no model (P3's; a run answers nomodel(kk:t340-hook-eq-values) where it applies F);
  //   - otherwise (a variable, a non-ground argument, a verdict keqArgs leaves open): kept, as before.
  // The judgement needs the facts, which are built from the equation axioms hbKeep keeps (ctxWith's
  // fnBoundOf), so this reader runs after them, over the lists the context holds (ctxSens), with the
  // facts the run reads. Dropping a KEQUAL sentence there changes no fact: fnBoundOf reads only symbols
  // with no hook (fnSym).
  // Alternative (MUTATIONS.toml keqread-ground-value-unread): no ground sentence read, so each stays kept.
  rule keqHookSym(Sy, At, F:KoreSymbolId) => isKequal(hookOf(At, F)) andBool h1Sym(Sy, At, F)
  rule keqKeep(E, Fa, Ex, At, Sy) => keqKeepKeys(E, Fa, Ex, At, Sy, keysAmong(symIds(At), E))
  rule keqKeepKeys(E, _, _, _, _, .List) => E
  rule keqKeepKeys(E, Fa, Ex, At, Sy, ListItem(F:KoreSymbolId) Ks) => keqKeepKeys(keqKeepAt(keqHookSym(Sy, At, F), E, Fa, Ex, At, Sy, F), Fa, Ex, At, Sy, Ks)
  rule keqKeepKeys(E, Fa, Ex, At, Sy, ListItem(_) Ks) => keqKeepKeys(E, Fa, Ex, At, Sy, Ks) [owise]
  rule keqKeepAt(false, E, _, _, _, _, _) => E
  rule keqKeepAt(true, E, Fa, Ex, At, Sy, F:KoreSymbolId) => hbSet(E, F, keqSiftOf(Fa, Ex, At, Sy, eqsAt(E, F), .List, false))
  rule keqSiftOf(_, _, _, _, .List, K, B) => hbSifted(K, B)
  rule keqSiftOf(Fa, Ex, At, Sy, ListItem(eqn(I, F:KoreSymbolId, Ts:KorePatterns, P:KorePattern, Q:KorePattern, As)) L, K, B)
    => keqSiftBy(keqEqn(Fa, At, Sy, hbRankOf(At, Ex, I), eqn(I, F, Ts, P, Q, As)), eqn(I, F, Ts, P, Q, As), Fa, Ex, At, Sy, L, K, B)
  rule keqSiftOf(Fa, Ex, At, Sy, ListItem(X) L, K, B) => keqSiftOf(Fa, Ex, At, Sy, L, K ListItem(X), B) [owise]
  rule keqSiftBy(hbHolds, _, Fa, Ex, At, Sy, L, K, B) => keqSiftOf(Fa, Ex, At, Sy, L, K, B)
  rule keqSiftBy(hbFails, _, Fa, Ex, At, Sy, L, K, _) => keqSiftOf(Fa, Ex, At, Sy, L, K, true)
  rule keqSiftBy(_, Q:EqAx, Fa, Ex, At, Sy, L, K, B) => keqSiftOf(Fa, Ex, At, Sy, L, K ListItem(Q), B) [owise]
  rule keqEqn(Fa, At, Sy, Rk, eqn(I:Int, F:KoreSymbolId, Ts:KorePatterns, P:KorePattern, Q:KorePattern, As:List))
    => keqEqnBy(keqGround(Sy, At, eqn(I, F, Ts, P, Q, As)), Fa, At, Sy, Rk, F, Ts, P, Q)
  rule keqEqn(_, _, _, _, _) => hbOpen [owise]
  rule keqEqnBy(false, _, _, _, _, _, _, _, _) => hbOpen
  rule [keqread-ground-value]: keqEqnBy(true, Fa, At, Sy, Rk, F:KoreSymbolId, Ts:KorePatterns, P:KorePattern, Q:KorePattern) => hbRanked(hbAtBy(hbPred(At, Sy, .Map, P), keqVal(hookOf(At, F), keqArgs(Fa, Ts)), hbTerm(At, Sy, .Map, Q)), At, Sy, .Map, Rk)
  rule keqVal(H, hargs(ListItem(hEqK(B:Bool)))) => hookValue(H, ListItem(hEqK(B)))
  rule keqVal(_, _) => hNone [owise]
  // A sentence keqEqn reads: ground, no variable anywhere and each argument a term ctorTerms reads with
  // none (keqGround).
  rule keqGround(Sy, At, eqn(_, _, Ts:KorePatterns, P:KorePattern, Q:KorePattern, _))
    => hbVarsIn(ListItem(P) patList(Ts) ListItem(Q), .Set, .List) ==K .List andBool ctorTerms(Sy, At, Ts, false)
  rule keqGround(_, _, _) => false [owise]

  // ---------------------------------------------------------------- the library's own lemmas over its hooks (HOOKKEPT)
  //
  // Every kompiled text that imports K's INT, SET or LIST modules carries a few sentences of K's own
  // library that state one hook's value through other hooks' (domains.md:749, 955, 1438, 1440, 1442,
  // 1450, 1451, 1453, 2355). Each is an equation axiom of a hooked symbol F, so a sentence beside the
  // value the hook gives F (kk:t405-hook-attribute A): true or false of the hooks' values, its one effect
  // a no model where false (kk:t340-hook-eq-values). Their variables are of sorts with infinite carriers
  // (Int, List, Set, K), so hbKeep's valuations, hlKeep's witnesses and the polynomial bound decide none
  // of them.
  // Each is decided here by its own argument, from the hooked carriers and the hook functions' values as
  // the entries state them, once, at every valuation: a fixed table of forms, each entry written with its
  // argument. A sentence is read in the form kompile writes an equation axiom (kk:t11-eq-applies,
  // kk:t15-eq-ensures): F(X1, .., Xn) under the premise \and(Req, \and(\in(X1, V1), .. \top)), the Xi and
  // Vi distinct element variables, so F(X1, .., Xn) = F(V1, .., Vn) wherever the premise holds; and the
  // right side \and(T, \top), which denotes what T does (introduction-to-matching-logic.tex:732-736). Req
  // and T are read as a skeleton (plSk): each Vi by its place, each \dv of a sort hooked INT.Int or
  // BOOL.Bool by its literal, \top, \equals, and each application by its symbol's hook, only where that
  // symbol has no sort parameter and is declared at the hook's signature (plSigOk: hookSig's, at INT,
  // BOOL and KEQUAL; the library's, cSigOf, at LIST and SET, never a cell collection's sort, whose
  // shared instance is kk:t207-hook-result-sort's open point; SET.union at SET.difference's, (S, S) : S).
  // Any other form, a symbol with no hook or at another signature, reads as "?", and a variable not
  // among the Vi as "v-1" (plIdx gives -1); no entry holds either. A sentence of an entry's form is
  // true at every valuation:
  //   - LIST.push, F(V1, V2) = concat(element(V1), V2) under \top: kk:t564-list-push states pushList(K, L)
  //     is ListItem(K) L at every K and L; element's value is the list of one item and concat's the
  //     concatenation, each total (kk:t34-collection-values).
  //   - SET.union, F(V1, V2) = concat(V1, difference(V2, V1)) under \top: the union is the set of the
  //     items of either set at every two sets, overlapping ones included (kk:t503-set-difference-intersection
  //     [ruling] (3u)); difference(V2, V1) is the items of V2 not in V1 (its (2)), a value at every two
  //     sets and sharing no item with V1, so concat has a value there, the items of both
  //     (kk:t35-set-concat-overlap [ruling]): those of V1 or V2, the union (t503 (4) works this lemma).
  //   - INT.ediv, F(V1, V2) = tdiv(sub(V1, emod(V1, V2)), V2) under ne(V2, 0) = true: where V2 is not 0
  //     (kk:t31-int-division), V1 = q * V2 + r with q the Euclidean quotient, F's value, and r = emod(V1,
  //     V2); so V1 - r = q * V2, whose truncated quotient by V2 is exactly q. At V2 = 0 the premise fails
  //     and the sentence states nothing.
  //   - INT.min, F(V1, V2) = V1 under lt(V1, V2) = true, and = V2 under ge(V1, V2) = true: the lesser.
  //   - INT.ne, F(V1, V2) = not(INT.eq(V1, V2)) under \top; KEQUAL.ne, F(V1, V2) = not(KEQUAL.eq(V1, V2))
  //     under \top (kk:t32-keq-ite: A =/=K B is notBool (A ==K B)); BOOL.ne the same of BOOL.eq: each ne
  //     is true exactly where eq is false, at every two elements.
  //   - INT.bitRange, F(V1, V2, V3) = emod(shr(V1, V2), shl(1, V3)) under \top, and
  //     INT.signExtendBitRange, F(V1, V2, V3) = sub(emod(add(bitRange(V1, V2, V3), shl(1, sub(V3, 1))),
  //     shl(1, V3)), shl(1, sub(V3, 1))) under \top: kk:t201-int-bitrange states each value as its
  //     equation's right side where IDX >= 0 and LEN >= 0 (LEN >= 1), and no value elsewhere. There the
  //     right side has none too: a shift by a negative amount has no value (kk:t200-int-shift-log2), nor
  //     an application at an argument with none (kk:t30-hooks-strict), and two sides with no value denote
  //     one set, the empty one (\equals). emod's divisor shl(1, V3) is 2 to the V3, never 0.
  // Such a sentence states nothing the hooks do not: it is dropped, by its number, from the equation axioms
  // and from the equalities (where it is held also as an equality of its right side's head, section 6),
  // before hbKeep, ccKeep and hlKeep read the rest (plKeep, ctxBy and ctxSens), so no reader reads it
  // (rule [hookkept-library-lemma-true]). What the table buys is cost alone: a sentence of an entry's
  // form that misses its row is read by those readers, which find it true too, and the text ends with the
  // same finals at a higher cost (the INT.min form about 7 times, the INT.ediv form past the poll bound).
  // Dropping a true sentence first changes no other reader's verdict, and spares hbKeep's integer
  // witnesses at these sentences, which were most of such a text's time. A sentence of no entry's form is
  // left as it was.
  // The alternative, no sentence dropped here, as before, changes no answer since HOOKSENT (a kept
  // sentence does not block the hook's value; the mutation hookkept-library-lemma-kept, EQUIVALENT
  // (unobservable)): the drop spares time.
  rule plKeep(E, Ex, At, Sy) => plDrop(E, plProven(At, Sy, Ex, keysAmong(symIds(At), Ex)), keysAmong(symIds(At), E))
  // the numbers of the equation axioms of the table's forms, over every key of Ex (each key's own list)
  rule plProven(_, _, _, .List) => .Set
  rule plProven(At, Sy, Ex, ListItem(F:KoreSymbolId) Ks) => plProvenAt(At, Sy, eqsAt(Ex, F)) |Set plProven(At, Sy, Ex, Ks)
  rule plProven(At, Sy, Ex, ListItem(_) Ks) => plProven(At, Sy, Ex, Ks) [owise]
  rule plProvenAt(_, _, .List) => .Set
  rule plProvenAt(At, Sy, ListItem(eqn(I:Int, F:KoreSymbolId, Ts:KorePatterns, P:KorePattern, Q:KorePattern, As:List)) L)
    => #if plLemma(At, Sy, eqn(I, F, Ts, P, Q, As)) #then SetItem(I) #else .Set #fi |Set plProvenAt(At, Sy, L)
  rule plProvenAt(At, Sy, ListItem(_) L) => plProvenAt(At, Sy, L) [owise]
  // The form: F(X1..Xn), the Xi distinct element variables; the premise a conjunction of Req and, for
  // each Xi, one \in(Xi, Vi); the right side \and(T, \top); F at its hook's signature. Both are read
  // as their conjuncts (ACREAD, conjNoTop), whatever their order and nesting: each Vi is looked up by
  // its Xi (plInsFor), Req is the one conjunct left besides the Xi's \in (\top where none is left;
  // a conjunction of two or more is no form of the table), and T the right side's one conjunct.
  rule [acread-library-lemma]: plLemma(At, Sy, eqn(_, F:KoreSymbolId, Ts:KorePatterns, \and { R:KoreSort } ( Ps:KorePatterns ), Q:KorePattern, _))
    => plLemmaReq(At, Sy, F, plBindsC(conjNoTop(\and { R } ( Ps )), patList(Ts), .List),
                  plRest(conjNoTop(\and { R } ( Ps )), patList(Ts)), R, oneConj(Q))
    requires oneConjOk(Q)
  rule plLemma(_, _, _) => false [owise]
  rule plLemmaReq(At, Sy, F:KoreSymbolId, Vs:List, .List, R:KoreSort, T:KorePattern) => plLemmaBy(At, Sy, F, Vs, \top { R } ( ), T)
  rule plLemmaReq(At, Sy, F:KoreSymbolId, Vs:List, ListItem(Req:KorePattern), _, T:KorePattern) => plLemmaBy(At, Sy, F, Vs, Req, T)
  rule plLemmaReq(_, _, _, _, _, _, _) => false [owise]
  // The Vi in the Xi's order, each the one \in(Xi, Vi) conjunct of Cs (an element variable); the empty
  // List where an Xi has none or more than one, or is no element variable.
  rule plBindsC(_, .List, Vs) => Vs
  rule plBindsC(Cs, ListItem(X:KorePattern) Xs, Vs) => plBindsBy(plInsFor(Cs, X), Cs, Xs, Vs)
  rule plBindsBy(ListItem(V:KorePattern), Cs, Xs, Vs) => plBindsC(Cs, Xs, Vs ListItem(V))
  rule plBindsBy(_, _, _, _) => .List [owise]
  rule plInsFor(.List, _) => .List
  rule plInsFor(ListItem(\in { _:KoreSort , _:KoreSort } ( `kore'ElemVar`(X:KoreId, S:KoreSort) , `kore'ElemVar`(V:KoreId, S2:KoreSort) )) Cs, X2:KorePattern)
    => #if X2 ==K `kore'ElemVar`(X, S) #then ListItem(`kore'ElemVar`(V, S2)) #else .List #fi plInsFor(Cs, X2)
  rule plInsFor(ListItem(_) Cs, X2:KorePattern) => plInsFor(Cs, X2) [owise]
  // The conjuncts of Cs other than an \in binding one of the Xs to an element variable.
  rule plRest(.List, _) => .List
  rule plRest(ListItem(\in { S1:KoreSort , S2:KoreSort } ( `kore'ElemVar`(X:KoreId, S:KoreSort) , `kore'ElemVar`(V:KoreId, S3:KoreSort) )) Cs, Xs:List)
    => #if `kore'ElemVar`(X, S) in Xs #then .List #else ListItem(\in { S1 , S2 } ( `kore'ElemVar`(X, S) , `kore'ElemVar`(V, S3) )) #fi plRest(Cs, Xs)
  rule plRest(ListItem(C) Cs, Xs:List) => ListItem(C) plRest(Cs, Xs) [owise]
  rule plLemmaBy(At, Sy, F:KoreSymbolId, Vs:List, Req:KorePattern, T:KorePattern)
    => `sizeList`(Vs) >Int 0 andThenBool plDistinct(Vs) andThenBool plSigOk(Sy, At, F)
       andThenBool plTab(hookOf(At, F), `sizeList`(Vs), plSk(At, Sy, Vs, Req), plSk(At, Sy, Vs, T))
  // (No entry has arity 0, so the empty List plBindsC gives where an Xi is unbound fails plLemmaBy.)
  // the Vi pairwise distinct, so each is read at every element of its sort independently
  rule plDistinct(.List) => true
  rule plDistinct(ListItem(V) L) => notBool V in L andBool plDistinct(L)
  // a symbol at its hook's signature: INT's, BOOL's and KEQUAL's (hookSig), the library's collections'
  // (cSigOf; never a cell collection's sort), SET.union among them at (S, S) : S (domains.md:748; its
  // row since FEED2)
  rule plSigOk(Sy, At, G:KoreSymbolId)
    => sigPasses(At, Sy:Map [ G ] orDefault G, hookSig(hookOf(At, G)))
       orBool c1Sig(Sy, At, Sy:Map [ G ] orDefault G, cSigOf(hookOf(At, G)))
    requires G in_keys(Sy)
  rule plSigOk(_, _, _) => false [owise]
  // The skeleton: a Vi by its place, a literal of Int's or Bool's sort, \top, \equals, an application by
  // its hook at its hook's signature; a variable not among the Vi "v-1"; anything else "?".
  rule plSk(_, _, Vs, `kore'ElemVar`(X:KoreId, S:KoreSort)) => "v" +String Int2String(plIdx(Vs, `kore'ElemVar`(X, S), 0))
  // COLLWRITE2 (R2C-05): a literal is read by its decoded string and, at Int's and Bool's domains, by
  // the literal it is (litOf; kk:t405-hook-attribute (11), [ruling.kore] (3): "\x31", "01" and "1"
  // are one Int), never by its spelling, so the table's i"1" and b"true" meet every spelling of them.
  rule [collwrite2-lemma-literal-decoded]: plSk(At, _, _, \dv { S:KoreSort } ( L:KoreString )) => plDv(domainSort(At, S, "INT.Int"), domainSort(At, S, "BOOL.Bool"), plLit(litOf(At, S, L), attrText(L)))
  rule plLit(dvLitInt(I), _) => "\"" +String Int2String(I) +String "\""
  rule plLit(dvLitBool(true), _) => "\"true\""
  rule plLit(dvLitBool(false), _) => "\"false\""
  rule plLit(_, T) => "\"" +String T +String "\"" [owise]
  rule plSk(At, Sy, Vs, `kore'App`(G:KoreSymbolId, .KoreSorts, Ps:KorePatterns)) => plApp(plSigOk(Sy, At, G), hookOf(At, G), plSks(At, Sy, Vs, Ps))
  // \equals(A, B) is read with no operand order: its operands' skeletons are written the lesser first.
  // \equals is symmetric in matching logic: \equals(A, B) and \equals(B, A) hold at the same valuations,
  // both exactly where A and B denote one set (introduction-to-matching-logic.tex:880-885;
  // kk:t746-definedness-equality-membership [ruling] (1): \equals(P, Q) denotes the whole carrier where
  // P and Q denote the same set, a condition that names neither operand first). The table
  // asks what a sentence states, which it holds true at every valuation, so a sentence that writes its
  // premise \equals(true, I2 =/=Int 0) states the INT.ediv row's sentence and meets that row. Order is a
  // key only where a form selects whose sentence an axiom is (kk:t12-eq-priority-owise, the equation's
  // own \equals, reason (b)); a premise's \equals selects nothing. The table's rows are written in this
  // order (an INT application before b"true"). A sentence that misses its row ends with the same finals,
  // read by the hooks' integer-witness readers, at a higher cost: for the ediv form past the poll bound.
  // The alternative, the operands in the text's order, gives these answers wherever both end and differs
  // in whether a run ends, so it is no row of MUTATIONS.toml (its header); controls c9571 to c9573 (the
  // flipped ediv premise) are its termination controls: about 80k polls here, past the bound positionally.
  rule plSk(At, Sy, Vs, \equals { _:KoreSort , _:KoreSort } ( A:KorePattern , B:KorePattern )) => plEq(plSk(At, Sy, Vs, A), plSk(At, Sy, Vs, B))
  rule [library-lemma-equals-unordered]: plEq(A, B) => "eq(" +String A +String "," +String B +String ")" requires A <=String B
  rule plEq(A, B) => plEq(B, A) [owise]
  rule plSk(_, _, _, \top { _:KoreSort } ( )) => "T"
  rule plSk(_, _, _, _) => "?" [owise]
  rule plSks(_, _, _, .KorePatterns) => ""
  rule plSks(At, Sy, Vs, `kore'Patterns`(P:KorePattern, .KorePatterns)) => plSk(At, Sy, Vs, P)
  rule plSks(At, Sy, Vs, `kore'Patterns`(P:KorePattern, `kore'Patterns`(P2:KorePattern, Ps:KorePatterns))) => plSk(At, Sy, Vs, P) +String "," +String plSks(At, Sy, Vs, `kore'Patterns`(P2, Ps))
  rule plApp(true, H, A) => H +String "(" +String A +String ")"
  rule plApp(false, _, _) => "?"
  rule plDv(true, _, L) => "i" +String L
  rule plDv(false, true, L) => "b" +String L
  rule plDv(false, false, _) => "?"
  rule plIdx(.List, _, _) => -1
  rule plIdx(ListItem(V) _, P, N) => N requires V ==K P
  rule plIdx(ListItem(_) L, P, N) => plIdx(L, P, N +Int 1) [owise]
  // The table: F's hook, its arity, Req's and T's skeletons; each entry's argument is above.
  rule [hookkept-library-lemma-true]: plTab(H, N, R, T) => true
    requires (H ==String "LIST.push" andBool N ==Int 2 andBool R ==String "T" andBool T ==String "LIST.concat(LIST.element(v0),v1)")
      orBool (H ==String "SET.union" andBool N ==Int 2 andBool R ==String "T" andBool T ==String "SET.concat(v0,SET.difference(v1,v0))")
      orBool (H ==String "INT.ediv" andBool N ==Int 2 andBool R ==String "eq(INT.ne(v1,i\"0\"),b\"true\")" andBool T ==String "INT.tdiv(INT.sub(v0,INT.emod(v0,v1)),v1)")
      orBool (H ==String "INT.min" andBool N ==Int 2 andBool R ==String "eq(INT.lt(v0,v1),b\"true\")" andBool T ==String "v0")
      orBool (H ==String "INT.min" andBool N ==Int 2 andBool R ==String "eq(INT.ge(v0,v1),b\"true\")" andBool T ==String "v1")
      orBool (H ==String "INT.ne" andBool N ==Int 2 andBool R ==String "T" andBool T ==String "BOOL.not(INT.eq(v0,v1))")
      orBool (H ==String "KEQUAL.ne" andBool N ==Int 2 andBool R ==String "T" andBool T ==String "BOOL.not(KEQUAL.eq(v0,v1))")
      orBool (H ==String "BOOL.ne" andBool N ==Int 2 andBool R ==String "T" andBool T ==String "BOOL.not(BOOL.eq(v0,v1))")
      orBool (H ==String "INT.bitRange" andBool N ==Int 3 andBool R ==String "T" andBool T ==String "INT.emod(INT.shr(v0,v1),INT.shl(i\"1\",v2))")
      orBool (H ==String "INT.signExtendBitRange" andBool N ==Int 3 andBool R ==String "T"
              andBool T ==String "INT.sub(INT.emod(INT.add(INT.bitRange(v0,v1,v2),INT.shl(i\"1\",INT.sub(v2,i\"1\"))),INT.shl(i\"1\",v2)),INT.shl(i\"1\",INT.sub(v2,i\"1\")))")
  rule plTab(_, _, _, _) => false [owise]
  rule plDrop(E, _, .List) => E
  rule plDrop(E, Ns, ListItem(F:KoreSymbolId) Ks) => plDrop(hbSetTo(E, F, plDropL(eqsAt(E, F), Ns)), Ns, Ks)
  rule plDrop(E, Ns, ListItem(_) Ks) => plDrop(E, Ns, Ks) [owise]
  rule plDropL(.List, _) => .List
  rule plDropL(ListItem(eqn(I:Int, F:KoreSymbolId, Ts:KorePatterns, P:KorePattern, Q:KorePattern, As:List)) L, Ns)
    => #if I in Ns #then .List #else ListItem(eqn(I, F, Ts, P, Q, As)) #fi plDropL(L, Ns)
  rule plDropL(ListItem(X) L, Ns) => ListItem(X) plDropL(L, Ns) [owise]
  //
  // A sentence of F, F declared with hook{}("LIST.concat") at the library's signature (S, S) : S
  // (libSig; kk:t405-hook-attribute [ruling.kore] (2)), that ccKeep keeps (not of the order forms of
  // kk:t34-collection-values [ruling.kore] (2)(b)) is a sentence beside the value the hook gives F at
  // every two lists (kk:t405-hook-attribute A; t34 [ruling], reason (3)). It holds at every valuation of
  // its variables (kk:t11-eq-applies), and a variable of S ranges over every finite sequence of KItem's
  // elements (t34 [ruling.kore] (3)): among them the empty one and, where KItem is a domain sort read
  // (hooked INT.Int or BOOL.Bool, kk:t405-hook-attribute (D)), the one of the item 0 and the one of the
  // item 1 (true and false at BOOL.Bool). Each variable of S is read at those few lists (hlDomOf; a
  // variable of Bool's or Int's sort as hbKeep reads it), and each valuation by the hooks as hbKeep reads
  // a ground one (hbAt: hbList's values, compared by t34 [ruling.kore] (2)(c), under the sentence's
  // number, hbRanked). Where the sentence fails at one, that valuation is a witness: the text states two
  // values of one application of F there and has no model (kk:t340-hook-eq-values, settled, no-model, (1)
  // and (3)), and F's list gains hookEqFalse, as hbKeep's (rule t340-hook-eq-list-witness).
  // Holding at those few proves nothing of the others: the verdict starts open (hbAll seeded hbOpen), and
  // such a sentence stays on F's list, which no longer blocks F's value (HOOKSENT, at hookBy).
  // It runs after ccKeep, so a sentence of the order forms is dropped first, by form, whatever this test
  // would find.
  // Since HOOKEQSET the same holds of F declared with hook{}("SET.concat") at the library's signature
  // (S, S) : S, S hooked SET.Set (hlConcat). A variable of S ranges over every finite set of KItem's
  // elements (t34 [ruling.kore] (3)); it is read at the empty set and, where the text declares S's
  // element symbol (hsElemIn: hooked SET.element at the library's signature, its result S, which the
  // hook gives the set of one item at every KItem, kk:t405-hook-attribute A, t34 (3)), at sets of one
  // item: at a domain sort read, of 0 and of 1 (true and false), as for a list; at another sort, of hWit,
  // one element of KItem's carrier, which is not empty (kk:t35-set-concat-overlap [ruling.kore] (3):
  // "SetItem is functional and every carrier has an element, so some set SetItem(x) has a value"; rule
  // t35-hook-eq-set-witness). hWit is compared with itself alone, so no valuation reads it beside a
  // domain value. Where such a sentence fails at a valuation where one side has no value (two sets with
  // an item in common) and the other one, the text has no model by t35's own no model (hbVoids), and
  // F's list gains hookEqVoid (rule t35-hook-eq-set-witness-void); where it fails by two values, t340's
  // hookEqFalse. Either marker is added beside F's list, never in place of another (the union).
  rule hlKeep(E, Ex, At, Sy) => hlKeepKeys(E, Ex, At, Sy, keysAmong(symIds(At), E))
  rule hlKeepKeys(E, _, _, _, .List) => E
  rule hlKeepKeys(E, Ex, At, Sy, ListItem(F:KoreSymbolId) Ks) => hlKeepKeys(hlKeepAt(hlConcat(Sy, At, F), E, Ex, At, Sy, F), Ex, At, Sy, Ks)
  rule hlKeepKeys(E, Ex, At, Sy, ListItem(_) Ks) => hlKeepKeys(E, Ex, At, Sy, Ks) [owise]
  rule [t35-hook-eq-set-witness-concat]: hlConcat(Sy, At, F:KoreSymbolId) => (hookOf(At, F) ==String "LIST.concat" orBool hookOf(At, F) ==String "SET.concat") andBool libSig(Sy, At, F)
  rule hlKeepAt(false, E, _, _, _, _) => E
  rule hlKeepAt(true, E, Ex, At, Sy, F:KoreSymbolId) => hlSet(hlNoIn(At, Sy, Ex, resultAt(Sy, F), eqsAt(E, F)), E, F)
  rule [t340-hook-eq-list-witness]: hlSet(hbFails, E, F:KoreSymbolId) => E:Map [ F <- eqsAt(E, F) ListItem(hookEqFalse) ]
  rule [t35-hook-eq-set-witness-void]: hlSet(hbVoids, E, F:KoreSymbolId) => E:Map [ F <- eqsAt(E, F) ListItem(hookEqVoid) ]
  rule hlSet(hbBoth, E, F:KoreSymbolId) => E:Map [ F <- eqsAt(E, F) ListItem(hookEqFalse) ListItem(hookEqVoid) ]
  rule hlSet(hbDivs(B, V), E, F:KoreSymbolId) => E:Map [ F <- eqsAt(E, F) hbMark(B, hookEqFalse) hbMark(V, hookEqVoid) ListItem(hookEqDiv) ]
  rule hlSet(hbStrict(S:Set), E, F:KoreSymbolId)
    => E:Map [ F <- eqsAt(E, F) hbMark(hookEqValues() in S, hookEqFalse) hbMark(setOverlapEntry() in S, hookEqVoid) hbMark(intDivEntry() in S, hookEqDiv) hbMark(hooksStrictEntry() in S, hookEqStrict) hbMark(intBitEntry() in S, hookEqBit) ]
  rule hlSet(hbHolds, E, _) => E
  rule hlSet(hbOpen, E, _) => E
  rule hlNoIn(_, _, _, _, .List) => hbHolds
  rule hlNoIn(At, Sy, Ex, S:KoreSort, ListItem(eqn(I, F:KoreSymbolId, Ts:KorePatterns, P:KorePattern, Q:KorePattern, As)) L)
    => hbJoin(hlNo(hlEqn(At, Sy, hbRankOf(At, Ex, I), S, eqn(I, F, Ts, P, Q, As))), hlNoIn(At, Sy, Ex, S, L))
  rule hlNoIn(At, Sy, Ex, S:KoreSort, ListItem(_) L) => hlNoIn(At, Sy, Ex, S, L) [owise]
  rule hlNo(hbFails) => hbFails
  rule hlNo(hbVoids) => hbVoids
  rule hlNo(hbBoth) => hbBoth
  rule hlNo(hbDivs(B, V)) => hbDivs(B, V)
  rule hlNo(hbStrict(S:Set)) => hbStrict(S)
  rule hlNo(hbHolds) => hbHolds
  rule hlNo(hbOpen) => hbHolds
  rule hlEqn(At, Sy, Rk, S:KoreSort, eqn(_, F:KoreSymbolId, Ts:KorePatterns, P:KorePattern, Q:KorePattern, _))
    => hlEqnVs(At, Sy, Rk, S, F, Ts, P, Q, hbVarsIn(ListItem(P) patList(Ts) ListItem(Q), .Set, .List))
  rule hlEqn(_, _, _, _, _) => hbOpen [owise]
  rule hlEqnVs(At, Sy, Rk, S:KoreSort, F:KoreSymbolId, Ts:KorePatterns, P:KorePattern, Q:KorePattern, Vs)
    => hlEqnBy(hlVarsOk(At, S, Vs) andBool size(Vs:List) <=Int 4, At, Sy, Rk, S, F, Ts, P, Q, Vs)
  rule hlEqnBy(false, _, _, _, _, _, _, _, _, _) => hbOpen
  rule hlEqnBy(true, At, Sy, Rk, S:KoreSort, F:KoreSymbolId, Ts:KorePatterns, P:KorePattern, Q:KorePattern, Vs)
    => hbAll(At, Sy, Rk, hlRhos(At, S, hlCollVals(At, Sy, S), Vs), F, Ts, P, Q, hbOpen)
  rule hlVarsOk(_, _, .List) => true
  rule hlVarsOk(At, S:KoreSort, ListItem(`kore'ElemVar`(_:KoreId, S2:KoreSort)) L)
    => (S2 ==K S orBool domainSort(At, S2, "BOOL.Bool") orBool domainSort(At, S2, "INT.Int")) andBool hlVarsOk(At, S, L)
  rule hlVarsOk(_, _, ListItem(_) _) => false [owise]
  rule hlRhos(_, _, _, .List) => ListItem(.Map)
  rule hlRhos(At, S:KoreSort, Ws:List, ListItem(V) L) => hbExtend(V, hlDomOf(At, S, Ws, V), hlRhos(At, S, Ws, L))
  rule hlDomOf(At, S:KoreSort, Ws:List, `kore'ElemVar`(X:KoreId, S2:KoreSort))
    => #if S2 ==K S #then Ws #else hbDomOf(At, `kore'ElemVar`(X, S2)) #fi
  rule hlDomOf(_, _, _, _) => .List [owise]
  // F's sort's values read: lists at LIST.List, sets at SET.Set (libSig admits no other).
  rule hlCollVals(At, Sy, S:KoreSort) => hlCollBy(domainSort(At, S, "SET.Set"), At, Sy, S)
  rule hlCollBy(false, At, _, _) => hlLists(hlItems(At))
  rule hlCollBy(true, At, Sy, S:KoreSort) => hsSets(hsItemsBy(hsElemIn(Sy, At, S, symIds(At)), At))
  rule hsSets(.List) => ListItem(hSet(.List))
  rule hsSets(ListItem(W) L) => hsSets(L) ListItem(hSet(ListItem(W)))
  // The items of the sets of one item read (HOOKEQSET): none where the text declares no element symbol
  // of S (nothing then states that S holds a set of one item); else at a domain sort two of its
  // elements, as hlItems; at another sort the one witness hWit (kk:t35-set-concat-overlap
  // [ruling.kore] (3): every carrier has an element).
  rule hsItemsBy(false, _) => .List
  rule [t35-hook-eq-set-witness]: hsItemsBy(true, At) => #if domainSort(At, kitemSort(), "INT.Int") orBool domainSort(At, kitemSort(), "BOOL.Bool") #then hlItems(At) #else ListItem(hWit) #fi
  rule hsElemIn(_, _, _, .List) => false
  rule hsElemIn(Sy:Map, At:Map, S:KoreSort, ListItem(G:KoreSymbolId) L:List)
    => (hookOf(At, G) ==String "SET.element" andBool libSig(Sy, At, G) andBool resultAt(Sy, G) ==K S) orElseBool hsElemIn(Sy, At, S, L)
  rule hsElemIn(Sy, At, S:KoreSort, ListItem(_) L) => hsElemIn(Sy, At, S, L) [owise]
  rule hlLists(.List) => ListItem(hSeq(.List))
  rule hlLists(ListItem(W) L) => hlLists(L) ListItem(hSeq(ListItem(W)))
  // KItem's items read: at a domain sort, two of its elements (kk:t405-hook-attribute (D)); at
  // another sort none is assumed, and the variable is read at the empty list alone.
  rule hlItems(At) => #if domainSort(At, kitemSort(), "INT.Int") #then ListItem(hInt(0)) ListItem(hInt(1))
                      #else #if domainSort(At, kitemSort(), "BOOL.Bool") #then ListItem(hBool(true)) ListItem(hBool(false))
                      #else .List #fi #fi

  // ================================================================ 10. the tickets of a construct not read (H0b)
  //
  // A construct this definition does not read yet answers unsupported(T), with T the construct's
  // own ticket (k-rust-a8, ticket H0b, decision 1): one whole name per construct, each produced
  // here alone (H1's three hook tickets in section 11, C1's two in 12). Before H0b all answered one shared ticket, now
  // their family and no answer. native/TICKETS.toml declares each ticket's family, its construct
  // and a line of prose; whatever groups tickets reads that table. A ticket is a whole String: it is
  // compared only by ==String, and where two meet as commuting operands the lesser by <String is
  // kept, one of the two whatever their order (andCheck, worse, worseEv, andGate below).
  rule ticketFixpoint()  => "unsupported:fixpoint"
  rule ticketAssoc()     => "unsupported:assoc"
  rule ticketString()    => "unsupported:string"
  rule ticketAlias()     => "unsupported:alias"
  rule ticketClaim()     => "unsupported:claim"
  rule ticketSortVar()   => "unsupported:sortvar"
  rule ticketAttr()      => "unsupported:attr"
  rule ticketPrioPair()  => "unsupported:prio-pair"
  rule ticketDv()        => "unsupported:dv"
  rule ticketDvLhs()     => "unsupported:dv-lhs"
  rule ticketHookLhs()   => "unsupported:hook-lhs"
  rule ticketFnLhs()     => "unsupported:fn-lhs"
  rule ticketHook()      => "unsupported:hook"
  rule ticketParam()     => "unsupported:param"
  // FFI.free where section 11's KKWORLD does not read it: a declaration with sort parameters, or one
  // without function{}() (worldDecl, worldSym; the gate's symGate gives hookTicket where it names a
  // hooked symbol). Every other declaration is read (section 11, KKWORLD, freeSig, under
  // kk:t207-hook-result-sort's registry row hook-at-declared-sort); where the value .K is due and the
  // text declares no dotk{}() : SortK{}, the end is unwritable, not this ticket (freeArgs at fsNoDotk).
  rule ticketFreeSig() => "unsupported:ffi-free-signature"
  rule hookTicket(At, F:KoreSymbolId) => #if hookIs(At, F, "FFI.free") #then ticketFreeSig() #else ticketHook() #fi
  rule ticketConnective() => "unsupported:connective"
  rule ticketSetVar()    => "unsupported:setvar"
  rule ticketUnboundVar() => "unsupported:unbound-var"
  rule ticketExistsWitness() => "unsupported:exists-witness"
  rule ticketNonGround() => "unsupported:nonground"

  // KDRENAME2 (k-rust-a8's ruling of 2026-11-30: one construct, one ticket, wherever it stands, named
  // by what is missing, not by where it was met). A form no reader reads where it stands is named by
  // the form alone, here, the one classification the gate's walks (lhsGate, rhsGate, reqGate,
  // section 10) and the equations' evaluation (evOther and jdg, section 7) call, so the form answers
  // one ticket in a rule's side or requires, the start, and an equation's argument pattern, premise
  // or right side:
  //   - a set variable, unsupported:setvar. No reader binds one: at a rewrite axiom of the start's
  //     sort prepareAt answers kk:t411-rewrite-free-set-variable's tickets (unsupported:setvar-rhs, -LHS,
  //     section 2) before the gate, so a set variable reaches this function only in the start or an
  //     equation, where no entry's reading is computed (kk:t91-set-variable-lemmas: an axiom with one
  //     is stated at every set of elements, the empty set among them);
  //   - an element variable, unsupported:unbound-var. Every caller reaches one only where nothing
  //     binds it: the walks read every variable of a rule's side (lhsGate, rhsGate at true) and the
  //     start's own (rhsGate at false, unsupported:nonground, section 4b), and ev reads a variable
  //     the valuation binds and names one a premise's \exists binds but no \in conjunct does
  //     (unsupported:exists-witness, rule exists-witness, section 7: bound, unwitnessed); jdg
  //     reads both where a premise is due by a rule of its own. The gate's set tests of a right side's and a requires' variables (varsGate,
  //     reqVarsGate) name the same construct by the same function, ticketUnboundVar;
  //   - a connective or a quantifier (\top, \bottom, \not, \and, \or, \implies, \iff, \exists,
  //     \forall, \ceil, \floor, \equals, \in, \next, \rewrites), unsupported:connective: each caller
  //     reads the connectives it reads by rules of its own before this one;
  //   - \mu and \nu, a string literal, assoc sugar: the reader's tickets (ticketFixpoint,
  //     ticketString, ticketAssoc), which the reader answers before any of these callers is reached;
  //   - an application or a \dv, which each caller reads or names by rules of its own: the caller's
  //     ticket T (a term where a premise is due, at jdg; a case no rule builds elsewhere).
  rule formTicket(`kore'SetVar`(_:KoreSetVarId, _:KoreSort), _) => ticketSetVar()
  rule formTicket(`kore'ElemVar`(_:KoreId, _:KoreSort), _) => ticketUnboundVar()
  rule formTicket(\top { _:KoreSort } ( ), _) => ticketConnective()
  rule formTicket(\bottom { _:KoreSort } ( ), _) => ticketConnective()
  rule formTicket(\not { _:KoreSort } ( _:KorePattern ), _) => ticketConnective()
  rule formTicket(\and { _:KoreSort } ( _:KorePatterns ), _) => ticketConnective()
  rule formTicket(\or { _:KoreSort } ( _:KorePatterns ), _) => ticketConnective()
  rule formTicket(\implies { _:KoreSort } ( _:KorePattern , _:KorePattern ), _) => ticketConnective()
  rule formTicket(\iff { _:KoreSort } ( _:KorePattern , _:KorePattern ), _) => ticketConnective()
  rule formTicket(\exists { _:KoreSort } ( _:KoreElemVar , _:KorePattern ), _) => ticketConnective()
  rule formTicket(\forall { _:KoreSort } ( _:KoreElemVar , _:KorePattern ), _) => ticketConnective()
  rule formTicket(\ceil { _:KoreSort , _:KoreSort } ( _:KorePattern ), _) => ticketConnective()
  rule formTicket(\floor { _:KoreSort , _:KoreSort } ( _:KorePattern ), _) => ticketConnective()
  rule formTicket(\equals { _:KoreSort , _:KoreSort } ( _:KorePattern , _:KorePattern ), _) => ticketConnective()
  rule formTicket(\in { _:KoreSort , _:KoreSort } ( _:KorePattern , _:KorePattern ), _) => ticketConnective()
  rule formTicket(\next { _:KoreSort } ( _:KorePattern ), _) => ticketConnective()
  rule formTicket(\rewrites { _:KoreSort } ( _:KorePattern , _:KorePattern ), _) => ticketConnective()
  rule formTicket(\mu { } ( _:KoreSetVar , _:KorePattern ), _) => ticketFixpoint()
  rule formTicket(\nu { } ( _:KoreSetVar , _:KorePattern ), _) => ticketFixpoint()
  rule formTicket(_:KoreString, _) => ticketString()
  rule formTicket(\left-assoc { } ( _:KoreApp ), _) => ticketAssoc()
  rule formTicket(\right-assoc { } ( _:KoreApp ), _) => ticketAssoc()
  rule formTicket(_, T) => T [owise]   // an application or a \dv
  rule ticketAddArg()    => "unsupported:add-arg"
  rule ticketAddTwoUnn() => "unsupported:add-two-unnamed"
  rule ticketAddSig()    => "unsupported:add-sig"
  rule ticketAddLit()    => "unsupported:add-lit"
  rule ticketAddEq()     => "unsupported:add-eq"
  rule ticketDvMatch()   => "unsupported:dv-match"
  rule ticketUnbuilt()   => "unsupported:unbuilt"
  rule ticketUnboundName() => "unsupported:end-unbound-name"
  // SUBSTSLICE (section 16): a SUBSTITUTION hook's argument holding a value the substitution walk does
  // not read (an unnamed or residual application, a collection term, a binder of fewer than two
  // arguments or with no KVar \dv first), or a KVar it cannot decide.
  rule ticketSubstUnread() => "unsupported:subst-unread"

  // Which construct the gate reads out. allFormed (prepareAt, section 2) and fnTerm at the start
  // (groundChecked, section 5) are Bool, and kore.k decides by them as before; on their false
  // branch alone, this walk names the construct. It reads the forms the gate reads, the same way:
  // a left side as ctorTerm (element variables, applications of the symbols ctorSym reads, and
  // conjunctions of two patterns), a
  // right side and the start as fnTerm (those, the symbols fnSym reads, an H1 hook at a passing
  // signature, a \dv of a domain read; a variable only on a rule's side), and a right side's variables.
  // Where a symbol is read its arguments are walked; where it is not, its construct is named and
  // its arguments are not walked. The constructs met in several rules, sides or arguments are
  // combined as commuting operands (&&G, the lesser ticket), so the ticket does not depend on the
  // order of the rules or of a term's arguments. formed: no construct met; notRead(T): T's.
  rule formed &&G G => G
  rule notRead(T) &&G formed => notRead(T)
  rule notRead(T1) &&G notRead(T2) => notRead(T1) requires notBool T2 <String T1
  rule notRead(T1) &&G notRead(T2) => notRead(T2) requires T2 <String T1
  // The gate's false branch has met some construct, so formed is no case the two build together.
  rule gateTicket(notRead(T)) => T
  rule gateTicket(formed) => ticketUnbuilt()
  rule rulesGate(_, _, .List) => formed
  rule rulesGate(Sy, At, ListItem(nrule(_, L:KorePattern, R:KorePattern)) Rs)
    => lhsGate(Sy, At, collHide(Sy, At, lhsTerm(side(L)))) &&G reqGate(Sy, At, lhsReq(side(L)), lhsTerm(side(L))) &&G ensGate(Sy, At, ensSplit(At, side(R)))
       &&G varsGate(freeVars(side(R), .Set) <=Set freeVars(side(L), .Set)) &&G rulesGate(Sy, At, Rs)
  // A rule's requires, as reqRead reads it (section 2): \equals of two terms walked as a right side's,
  // its variables the term part's; since SIDE2 (KDSIDE3) the predicates predRead reads, their terms
  // walked so too; another predicate, a connective, -CONNECTIVE (formTicket), and a variable the term
  // part lacks -UNBOUND-VAR (KDRENAME2; before, both -SIDE).
  rule reqGate(_, _, noReq, _) => formed
  rule reqGate(_, _, req(\top { _:KoreSort } ( )), _) => formed
  rule reqGate(Sy, At, req(\equals { S1:KoreSort , S2:KoreSort } ( A:KorePattern , B:KorePattern )), P:KorePattern)
    => eqReqGate(reqAtBool(At, \equals { S1 , S2 } ( A , B )), Sy, At, \equals { S1 , S2 } ( A , B ), P)
  // A \ceil conjunct, as reqRead reads it (rule t234-lhs-ceil-read): its operand walked as a right side's.
  rule reqGate(Sy, At, req(\ceil { S1:KoreSort , S2:KoreSort } ( A:KorePattern )), P:KorePattern)
    => rhsGate(Sy, At, A, true) &&G reqVarsGate(freeVars(\ceil { S1 , S2 } ( A ), .Set) <=Set freeVars(P, .Set))
  // Every other predicate, as reqRead reads it (rule t234-lhs-pred-read): predGate, predRead's walk.
  // A form predRead does not read is named by formTicket (KDRENAME2): a connective, -CONNECTIVE.
  rule reqGate(Sy, At, req(Q:KorePattern), P:KorePattern)
    => predGate(Sy, At, Q) &&G reqVarsGate(freeVars(Q, .Set) <=Set freeVars(P, .Set)) [owise]
  rule predGate(_, _, \top { _:KoreSort } ( )) => formed
  rule predGate(_, _, \bottom { _:KoreSort } ( )) => formed
  rule predGate(Sy, At, \and { _:KoreSort } ( `kore'Patterns`(P:KorePattern, `kore'Patterns`(Q:KorePattern, .KorePatterns)) ))
    => predGate(Sy, At, P) &&G predGate(Sy, At, Q)
  rule predGate(Sy, At, \or { _:KoreSort } ( `kore'Patterns`(P:KorePattern, `kore'Patterns`(Q:KorePattern, .KorePatterns)) ))
    => predGate(Sy, At, P) &&G predGate(Sy, At, Q)
  rule predGate(Sy, At, \not { _:KoreSort } ( P:KorePattern )) => predGate(Sy, At, P)
  rule predGate(Sy, At, \implies { _:KoreSort } ( P:KorePattern , Q:KorePattern )) => predGate(Sy, At, P) &&G predGate(Sy, At, Q)
  rule predGate(Sy, At, \equals { _:KoreSort , _:KoreSort } ( A:KorePattern , B:KorePattern )) => rhsGate(Sy, At, A, true) &&G rhsGate(Sy, At, B, true)
  rule predGate(Sy, At, \in { _:KoreSort , _:KoreSort } ( A:KorePattern , B:KorePattern )) => rhsGate(Sy, At, A, true) &&G rhsGate(Sy, At, B, true)
  rule predGate(Sy, At, \ceil { _:KoreSort , _:KoreSort } ( A:KorePattern )) => rhsGate(Sy, At, A, true)
  rule predGate(Sy, At, \floor { _:KoreSort , _:KoreSort } ( P:KorePattern )) => floorGate(isPred(P), Sy, At, P)
  rule predGate(Sy, At, \exists { S1:KoreSort } ( `kore'ElemVar`(X:KoreId, S:KoreSort) , B:KorePattern ))
    => predGateIf(notBool `kore'ElemVar`(X, S) in freeVars(B, .Set), predGate(Sy, At, B), \exists { S1 } ( `kore'ElemVar`(X, S) , B ))
  rule predGate(Sy, At, \iff { _:KoreSort } ( P:KorePattern , Q:KorePattern )) => predGate(Sy, At, P) &&G predGate(Sy, At, Q)
  rule predGate(Sy, At, \forall { S1:KoreSort } ( `kore'ElemVar`(X:KoreId, S:KoreSort) , B:KorePattern ))
    => predGateIf(notBool `kore'ElemVar`(X, S) in freeVars(ceilVarTop(`kore'ElemVar`(X, S), B), .Set),
                  predGate(Sy, At, ceilVarTop(`kore'ElemVar`(X, S), B)), \forall { S1 } ( `kore'ElemVar`(X, S) , B ))
  // \floor as floorRead reads it: of a predicate, its walk; of \iff of two terms or of a term, the terms walked as a right side's.
  rule floorGate(true, Sy, At, P:KorePattern) => predGate(Sy, At, P)
  rule floorGate(false, Sy, At, \iff { _:KoreSort } ( A:KorePattern , B:KorePattern ))
    => rhsGate(Sy, At, dropNotNot(A), true) &&G rhsGate(Sy, At, dropNotNot(B), true)
  rule floorGate(false, Sy, At, P:KorePattern) => rhsGate(Sy, At, P, true) [owise]
  rule predGate(_, _, Q:KorePattern) => notRead(formTicket(Q, ticketUnbuilt())) [owise]
  // The walk where predRead's side condition holds; the form's own ticket where it does not.
  rule predGateIf(true, G, _) => G
  rule predGateIf(false, _, Q:KorePattern) => notRead(formTicket(Q, ticketUnbuilt()))
  // As eqReqRead: \equals of two terms, or a predicate at Bool (reqAtBool) whose variables P binds.
  rule eqReqGate(false, Sy, At, \equals { S1:KoreSort , S2:KoreSort } ( A:KorePattern , B:KorePattern ), P:KorePattern)
    => rhsGate(Sy, At, A, true) &&G rhsGate(Sy, At, B, true)
       &&G reqVarsGate(freeVars(\equals { S1 , S2 } ( A , B ), .Set) <=Set freeVars(P, .Set))
  rule eqReqGate(true, _, _, Q:KorePattern, P:KorePattern) => reqVarsGate(freeVars(Q, .Set) <=Set freeVars(P, .Set))
  rule eqReqGate(_, _, _, _, _) => notRead(ticketUnbuilt()) [owise]   // its one caller passes \equals: the two rules cover it
  rule reqVarsGate(true) => formed
  rule reqVarsGate(false) => notRead(ticketUnboundVar())
  // A right side as ensRead reads it (section 2, KDSIDE6): with no ensures split off, walked as before;
  // else the term part walked, and the ensures as predGate walks a requires' \equals.
  rule ensGate(Sy, At, ensNone(P:KorePattern)) => rhsGate(Sy, At, P, true)
  rule ensGate(Sy, At, ensPart(Q:KorePattern, E:KorePattern)) => rhsGate(Sy, At, Q, true) &&G predGate(Sy, At, E)
  rule ensGate(Sy, At, ensPlain(Q:KorePattern, E:KorePattern)) => rhsGate(Sy, At, Q, true) &&G predGate(Sy, At, E)
  rule rulesGate(Sy, At, ListItem(_) Rs) => rulesGate(Sy, At, Rs) [owise]
  rule varsGate(true) => formed
  rule varsGate(false) => notRead(ticketUnboundVar())

  // A left side (ctorTerm, B true).
  rule lhsGate(_, _, `kore'ElemVar`(_:KoreId, _:KoreSort)) => formed
  rule lhsGate(Sy, At, `kore'App`(F:KoreSymbolId, .KoreSorts, Ps:KorePatterns)) => lhsAppGate(ctorSym(Sy, At, F), Sy, At, F, Ps)
  rule lhsGate(Sy, At, `kore'App`(F:KoreSymbolId, `kore'Sorts`(S:KoreSort, Ss:KoreSorts), Ps:KorePatterns)) => lhsParamGate(Sy, At, `kore'App`(F, `kore'Sorts`(S, Ss), Ps))
  rule lhsGate(_, At, \dv { S:KoreSort } ( _:KoreString )) => dvLhsGate(dvRead(At, S))   // H3: a \dv of a domain read
  // A conjunction of two patterns, as ctorTerm reads it (rule t234-lhs-and-read): both operands walked.
  rule lhsGate(Sy, At, \and { _:KoreSort } ( `kore'Patterns`(P1:KorePattern, `kore'Patterns`(P2:KorePattern, .KorePatterns)) ))
    => lhsGate(Sy, At, P1) &&G lhsGate(Sy, At, P2)
  rule lhsGate(_, _, \top { _:KoreSort } ( )) => formed   // as ctorTerm reads it (rule t124-lhs-top-read)
  rule lhsGate(_, _, P:KorePattern) => notRead(formTicket(P, ticketUnbuilt())) [owise]
  rule lhsGates(_, _, .KorePatterns) => formed
  rule lhsGates(Sy, At, `kore'Patterns`(P:KorePattern, Ps:KorePatterns)) => lhsGate(Sy, At, P) &&G lhsGates(Sy, At, Ps)
  rule lhsAppGate(true, Sy, At, _, Ps:KorePatterns) => lhsGates(Sy, At, Ps)
  rule lhsAppGate(false, Sy, At, F:KoreSymbolId, _) => symGate(Sy, At, F, ticketHookLhs(), ticketFnLhs())

  // A right side, and the start with B false (fnTerm). The tests are the arguments of a dispatch
  // by rule (rhsAppGate, addGate), so no test is left in an operand a backend may skip.
  rule rhsGate(_, _, `kore'ElemVar`(_:KoreId, _:KoreSort), true) => formed
  rule rhsGate(_, _, `kore'ElemVar`(_:KoreId, _:KoreSort), false) => notRead(ticketNonGround())
  rule rhsGate(Sy, At, `kore'App`(F:KoreSymbolId, .KoreSorts, Ps:KorePatterns), B)
    => rhsAppGate(h1Sym(Sy, At, F), ctorSym(Sy, At, F), fnSym(Sy, At, F), Sy, At, F, Ps, B)
  rule rhsGate(Sy, At, `kore'App`(F:KoreSymbolId, `kore'Sorts`(S:KoreSort, Ss:KoreSorts), Ps:KorePatterns), B) => rhsParamGate(Sy, At, `kore'App`(F, `kore'Sorts`(S, Ss), Ps), B)
  rule rhsGate(_, At, \dv { S:KoreSort } ( _:KoreString ), _) => dvGate(dvRead(At, S))
  rule rhsGate(_, _, \bottom { _:KoreSort } ( ), true) => formed   // a rule's right side, as fnTerm reads it (rule t127-rhs-bottom-read)
  rule rhsGate(_, _, P:KorePattern, _) => notRead(formTicket(P, ticketUnbuilt())) [owise]
  rule rhsGates(_, _, .KorePatterns, _) => formed
  rule rhsGates(Sy, At, `kore'Patterns`(P:KorePattern, Ps:KorePatterns), B) => rhsGate(Sy, At, P, B) &&G rhsGates(Sy, At, Ps, B)
  rule rhsAppGate(true, _, _, Sy, At, _, Ps:KorePatterns, B) => rhsGates(Sy, At, Ps, B)   // an H1 hook at a passing signature
  rule rhsAppGate(false, true, _, Sy, At, _, Ps:KorePatterns, B) => rhsGates(Sy, At, Ps, B)
  rule rhsAppGate(false, false, true, Sy, At, _, Ps:KorePatterns, B) => rhsGates(Sy, At, Ps, B)
  rule rhsAppGate(false, false, false, Sy, At, F:KoreSymbolId, _, _) => appGate(Sy, At, F)
  // A symbol a right side's walk does not read (no H1 hook at a passing signature, no constructor,
  // no function): its construct, by appGate, the one classification the gate and ev's evApp at
  // otherKind (section 7, rule one-ticket-app) both call, so the symbol answers one ticket in a
  // rule's right side, the start, and an equation's premise or right side.
  rule appGate(Sy, At, F:KoreSymbolId) => addGate(hookIs(At, F, "INT.add"), Sy, At, F)
  // INT.add by its attribute and no H1 hook: its signature fails t405 (2)'s test, H0's answer kept.
  // Another symbol, an H1 hook at a failing signature among them, is named by its declaration
  // (symGate). (H0's argument not written as a \dv, ticketAddArg here, is evaluated since H1.)
  rule addGate(true, _, _, _) => notRead(ticketAddSig())
  rule addGate(false, Sy, At, F:KoreSymbolId) => symGate(Sy, At, F, hookTicket(At, F), ticketParam())

  // A symbol the gate does not read, by its declaration and attributes, the first that holds:
  // hooked (a hook attribute in hook's form, hookForm: the head in another form states nothing,
  // ATTRFORM-2, and the hooked-symbol keyword states nothing, KEYWORD-UNREAD), H; carrying function, Fn; declared with sort
  // parameters; an alias (which the reader answers before the step, ticketAlias). Only which ticket
  // is answered depends on it.
  rule symGate(Sy, At, F:KoreSymbolId, H, Fn)
    => symGateDecl(hookForm(At, F), fnAttr(At, F), Sy:Map [ F ] orDefault F, H, Fn)
    requires F in_keys(Sy)
  rule symGate(Sy, _, F:KoreSymbolId, _, _) => notRead(ticketUnbuilt()) requires notBool F in_keys(Sy)
  rule symGateDecl(B, Fn1, D:SymDecl, H, Fn) => declGate(B, Fn1, D, H, Fn)
  // An entry that is no SymDecl answers unsupported:invariant-off-sort (CASTS3, k-rust-a8's ruling 1 of
  // 2026-12-04): a Gate carries a ticket (notRead), so the broken invariant is named, whatever F's
  // attributes (declGate's first rule would answer H without reading the entry). No text reaches
  // it: the symbol map's writer invariant beside readSentence; so it gets no mutant.
  rule symGateDecl(_, _, _, _, _) => notRead(ticketOffSort()) [owise]
  rule declGate(true, _, _, H, _) => notRead(H)
  // The declaration's keyword is not read: a hooked-symbol sentence is gated as its symbol twin
  // (KEYWORD-UNREAD, kore-validate.k "signature by name"). Before, the gate answered the hook's
  // ticket at a hooked-symbol with no hook in form (the HOOKFORM review's HF-01, c12824 ~ c12825).
  rule declGate(false, true, sym(_, _, _, _:Bool), _, Fn) => notRead(Fn)
  rule declGate(false, false, sym(`kore'SortVars`(_:KoreId, _:KoreSortVars), _, _, _:Bool), _, _) => notRead(ticketParam())
  // PARAM2 (one construct, one ticket): a symbol declared without sort parameters, hook{}() or
  // function{}() is ctorSym's (section 4), which the gate reads before symGate, so none reaches here;
  // it is no sort-parameter construct, and answers the ticket of a case no rule builds.
  rule declGate(false, false, sym(.KoreSortVars, _, _, _:Bool), _, _) => notRead(ticketUnbuilt())
  rule declGate(false, _, ali(_, _, _), _, _) => notRead(ticketAlias())

  // ================================================================ 11. hooks: the H1 table, the values of a domain, the literal facts (H1)
  //
  // native/HOOK-PLAN.md section 4 (a), (b) and (e), slice H1 (section 9 holds the gate and the
  // application). Here: the tickets of the H1 hooks other than INT.add, the hooks a symbol may be
  // (hookOf) with the sorts K's text states each at (hookSig) and its value (hookValue), the reading
  // of a \dv of a domain (litOf), a bare \dv as a value (evOther), and the facts the step reads of
  // such values, kk:t405-hook-attribute [ruling.kore] (3)'s literal sentences:
  //   one value: each literal one element (valuesIn, dvValuesWhy);
  //   apart:     literals of different values apart (match, dvMatch);
  //   one:       two literals of one value one element (dvMatch: matched).
  // A \dv whose text is no literal of its domain has none of these sentences (t405 reasons (11),
  // (13)): it is held as written, an opaque pattern, and where the step needs a fact of it the
  // answer is the missing fact's, unsupported:unstated-fact (HOOK-PLAN 4 (a), "A \dv with no literal";
  // README.md, "The step", Matching). A \dv whose text holds a backslash is a literal no decoder here
  // reads, so where its fact is needed it answers ticketDv, the \dv not read. The facts are added
  // where a right side's or the start's value meets a comparison the step already makes (two values
  // matched: a variable met twice, two ends, two values of one application, a premise's \equals
  // and \in; since H3 a left side's \dv, and an equation's, too); a \dv against an application stays
  // ticketDvMatch (an application at a hooked sort is kk:t103-ctor-hooked-sort's question).
  // valuesIn's folds (section 3) now also meet a \dv's two tickets, both of rank 3; worse keeps the
  // lesser of two tickets, so the fold is still one Why whatever the order.

  // The tickets of an H1 hook other than INT.add. INT.add keeps H0's (section 10: ticketAddLit,
  // ticketAddArg, ticketAddEq; ticketAddSig at the gate), so the answers H0 gave stand; the other
  // hooks answer their own (native/TICKETS.toml). The choice reads the hook string whole.
  rule ticketHookLit() => "unsupported:hook-lit"
  rule ticketHookArg() => "unsupported:hook-arg"
  rule ticketHookEq()  => "unsupported:hook-eq"
  rule litTicket(H) => ticketAddLit() requires H ==String "INT.add"
  rule litTicket(H) => ticketHookLit() requires H =/=String "INT.add"
  rule argTicket(H) => ticketAddArg() requires H ==String "INT.add"
  rule argTicket(H) => ticketHookArg() requires H =/=String "INT.add"
  // No rule of kore.k asks eqTicket since the hook sites' false cases were removed (HOOKSENT: no
  // sentence blocks a hook's value); the mutation rows that restore a blocking test answer it.
  rule eqTicket(H) => ticketAddEq() requires H ==String "INT.add"
  rule eqTicket(H) => ticketHookEq() requires H =/=String "INT.add"

  // The hook a symbol is by its attribute: the string of its first hook attribute of the form
  // hook{}("H"), where every hook attribute it carries is that one (hookIs); "" otherwise, which no
  // row of the table names.
  // The candidate is computed once (hookOfAt binds it) and tested by hookIs.
  // Where At has an index (hookIdx, "attributes by name"), F's entry is that candidate where hookIs
  // holds of it, and F has none where it does not: the entry, or "".
  // The entry is read once, with no in_keys test (as hookIs): where At has no index the [owise]
  // reads F's List, as the two rules of an absent index did: F's candidate where F is a key, and
  // where it is not, hookCand(.List), which is "", and hookOfBy gives "" whatever hookIs holds, the
  // absent name's answer. An index entry that is no Map is read as an absent index is, by the List
  // (CASTSA); no text reaches one (the attribute map's writer invariant beside idxIn).
  rule hookOf(At, F:KoreSymbolId) => hookOfIdx(At, F, At:Map [ attrIdx(hookIdx) ] orDefault F)
  rule hookOfIdx(_, F:KoreSymbolId, I:Map) => stringOr(I:Map [ F ] orDefault "", "")
  rule hookOfIdx(At, F:KoreSymbolId, _) => hookOfAt(At, F, hookCand(attrsAt(At, F))) [owise]
  rule hookOfAt(At, F:KoreSymbolId, H) => #if hookIs(At, F, H) #then H #else hookBeside(attrsAt(At, F)) #fi
  rule hookOfBy(true, H) => H
  rule hookOfBy(false, _) => ""
  // A symbol whose hook attributes name one hook of K's library and, beside it, only strings that
  // name no hook of the library (foreignHook) is that hook's symbol: hookOf and hookIs name it, as if
  // it carried that attribute alone (hookBeside; the index's entry, hookPut). A symbol is interpreted
  // by each known hook it carries, and an unknown hook adds nothing (DECISIONS K224F's K224E-B;
  // kk:t405-hook-attribute [ruling.kore] (2)): a hook string that names no hook of K's library is
  // described by no sentence of K's text (kk:t405-hook-attribute (14)), so it states of the symbol no
  // value, no absence and no relation, and the declaration's own attributes (function{}(),
  // functional{}(), total{}()) are read as at the one-hook symbol. So the text's models are those of
  // the text in which the symbol carries the library hook alone, and every answer kore.k gives that
  // text, undetermined among them (HOOKSENT (b): its model pair is the same), is true of this one.
  // Before, such a symbol was written as the hook's role writer (roleHookIn, section 12, KEEPS2) but
  // read back by every reader of a written term as a symbol of no hook, so a run that wrote it stopped
  // where its own write was read (unsupported:unstated-fact; controls c7121 and c10941). Not read so: two
  // hooks of the library naming different operations (they may state different values, and which is
  // the symbol's is the roleHookIn reading's only), a hook attribute that holds "" (no hook named),
  // and a string whose text keeps a backslash (foreignHook's own exclusion); each keeps "" as before.
  //   Sorts alike. The hook index is written for every declared name, sorts included (putAttrs, from
  // symAttrs and sortAttrs), and domainSort, the collection sorts' tests and sigSort read a sort's
  // hook through hookIs and hookOf, so a sort carrying one library sort hook beside foreign strings
  // is that hook's sort too. k-rust-a8's ruling on the FOREIGNHOOK pre-land review (2026-12-15)
  // extends K224E-B and t405 (2), (14) to sort hooks: a sort's carrier is fixed only by a hook string
  // that names a hook of K's library, and a string that names none attaches no sentence, so such a
  // sort has exactly the one-hook sort's models (control c10946, c4862's text with NOSUCH.Sort beside
  // each sort hook). The alternative, taken (MUTATIONS.toml): t405-sort-hook-beside-foreign-unread.
  //   The hook attributes read are those in hook's form hook{}("H") (hookNamesIn). The head hook in
  // another form (hook{}(), hook{}(inert{}()), hook{SortS{}}("X"), hook{}("A", "B")) names no hook and
  // states nothing (a8's ruling ATTRFORM-2 of 2026-12-15; ATTR-UNREAD), so it is passed as the list
  // without it would pass, and the one library hook beside it is the symbol's hook. Before (lane
  // HOOKFORM), a hook attribute that held no string kept "" here (hookStrings), which read that head
  // as stating something. Alternative (MUTATIONS.toml hook-form-name-by-name, at hooksAre).
  rule hookBeside(L) => hookBesideBy(hookOneIn(hookNamesIn(L), hookNoName))
  rule hookBesideBy(hookName(H)) => H requires libraryHook(H)
  rule hookBesideBy(_) => "" [owise]
  // The names that are not foreign, folded: none, one name (written once or more), or several.
  rule hookOneIn(.List, R) => R
  rule hookOneIn(ListItem(H:String) L, R) => hookOneBy(foreignHook(H), H, L, R)
  rule hookOneIn(ListItem(_) L, R) => hookOneIn(L, R) [owise]   // hookNamesIn gives Strings: none reaches it
  rule hookOneBy(true, _, L, R) => hookOneIn(L, R)
  rule hookOneBy(false, H, L, hookNoName) => hookOneIn(L, hookName(H))
  rule hookOneBy(false, H, L, hookName(G)) => hookOneIn(L, #if G ==String H #then hookName(G) #else hookNames #fi)
  rule hookOneBy(false, _, _, hookNames) => hookNames
  rule hookCand(.List) => ""
  rule hookCand(ListItem(`kore'App`(N:KoreSymbolId, .KoreSorts, `kore'Patterns`(S:KoreString, .KorePatterns))) _) => attrText(S)
    requires N ==K #token("hook", "KoreId")
  rule hookCand(ListItem(_) L) => hookCand(L) [owise]
  // COLLWRITE (REV5-07, REV5-09): the string an attribute holds is a KORE string literal, whose
  // escapes write characters (kore-syntax.md:31-77; kk:t405-hook-attribute (11)), so two spellings
  // of one string, "BYTES.int2bytes" and "BYTES.int2byte\x73", are one text and name one hook, one
  // keyword. attrText is that text, decoded by the one decoder kore.k reads every \dv's text with
  // (decodeLit, section 11); every reader of a hook name (hookCand, and so hookOf and the
  // attribute index hookPut; hookAttrIs) and of a symbol'Kywd' keyword (kwCand, kwEnumsIn) compares
  // it, never the spelling; so do the readers of a priority's and a nat attribute's numeral (asIntOf,
  // natAttrPart) and of a READINGS hypothesis (hypsUnread, hypsClash, hypsMap; COLLWRITE4). A text that is no escape of KORE's (decBad) keeps its spelling, whose backslash
  // names no hook (foreignHook); kore-syntax.k's KoreString token lets no such text through.
  // Every escape of KORE's string literals begins with a backslash (kore-syntax.md:31-77), so a
  // text with none is its own decoding (decodeLit gives it back, or decBad, where decText keeps it
  // too): attrTextBy returns such a text at once and decodes only one with a backslash, the same
  // string either way, without a walk of every hook name each time an attribute is read.
  rule attrText(S) => attrTextBy(unquote(kstring(S)))
  rule attrTextBy(R) => R requires findString(R, "\\", 0) ==Int -1
  rule [collwrite-attr-text-decoded]: attrTextBy(R) => decText(decodeLit(R), R) [owise]
  rule decText(decOk(T), _) => T
  rule decText(_, R) => R [owise]

  // The table: each total hook of INT and BOOL (HOOK-PLAN 4 (b), the rows marked total), keyed by
  // the hook's whole string, with the sorts K's text states it at: the sort hooks of its argument
  // sorts' domains and of its result's (domains.md:1120-1129, 1248-1293, 1328-1333). H2's rows: "H2".
  rule hookSig("INT.not")      => hsig(ListItem("INT.Int"), "INT.Int")
  rule hookSig("INT.mul")      => hsig(ListItem("INT.Int") ListItem("INT.Int"), "INT.Int")
  rule hookSig("INT.add")      => hsig(ListItem("INT.Int") ListItem("INT.Int"), "INT.Int")
  rule hookSig("INT.sub")      => hsig(ListItem("INT.Int") ListItem("INT.Int"), "INT.Int")
  rule hookSig("INT.and")      => hsig(ListItem("INT.Int") ListItem("INT.Int"), "INT.Int")
  rule hookSig("INT.xor")      => hsig(ListItem("INT.Int") ListItem("INT.Int"), "INT.Int")
  rule hookSig("INT.or")       => hsig(ListItem("INT.Int") ListItem("INT.Int"), "INT.Int")
  rule hookSig("INT.min")      => hsig(ListItem("INT.Int") ListItem("INT.Int"), "INT.Int")
  rule hookSig("INT.max")      => hsig(ListItem("INT.Int") ListItem("INT.Int"), "INT.Int")
  rule hookSig("INT.abs")      => hsig(ListItem("INT.Int"), "INT.Int")
  rule hookSig("INT.le")       => hsig(ListItem("INT.Int") ListItem("INT.Int"), "BOOL.Bool")
  rule hookSig("INT.lt")       => hsig(ListItem("INT.Int") ListItem("INT.Int"), "BOOL.Bool")
  rule hookSig("INT.ge")       => hsig(ListItem("INT.Int") ListItem("INT.Int"), "BOOL.Bool")
  rule hookSig("INT.gt")       => hsig(ListItem("INT.Int") ListItem("INT.Int"), "BOOL.Bool")
  rule hookSig("INT.eq")       => hsig(ListItem("INT.Int") ListItem("INT.Int"), "BOOL.Bool")
  rule hookSig("INT.ne")       => hsig(ListItem("INT.Int") ListItem("INT.Int"), "BOOL.Bool")
  rule hookSig("BOOL.not")     => hsig(ListItem("BOOL.Bool"), "BOOL.Bool")
  rule hookSig("BOOL.and")     => hsig(ListItem("BOOL.Bool") ListItem("BOOL.Bool"), "BOOL.Bool")
  rule hookSig("BOOL.andThen") => hsig(ListItem("BOOL.Bool") ListItem("BOOL.Bool"), "BOOL.Bool")
  rule hookSig("BOOL.xor")     => hsig(ListItem("BOOL.Bool") ListItem("BOOL.Bool"), "BOOL.Bool")
  rule hookSig("BOOL.or")      => hsig(ListItem("BOOL.Bool") ListItem("BOOL.Bool"), "BOOL.Bool")
  rule hookSig("BOOL.orElse")  => hsig(ListItem("BOOL.Bool") ListItem("BOOL.Bool"), "BOOL.Bool")
  rule hookSig("BOOL.implies") => hsig(ListItem("BOOL.Bool") ListItem("BOOL.Bool"), "BOOL.Bool")
  rule hookSig("BOOL.eq")      => hsig(ListItem("BOOL.Bool") ListItem("BOOL.Bool"), "BOOL.Bool")
  rule hookSig("BOOL.ne")      => hsig(ListItem("BOOL.Bool") ListItem("BOOL.Bool"), "BOOL.Bool")
  rule hookSig(_) => noSig [owise]
  rule sortsAre(_, .KoreSorts, .List) => true
  rule sortsAre(At, `kore'Sorts`(S:KoreSort, Ss:KoreSorts), ListItem(D:String) Ds) => sigSort(At, S, D) andBool sortsAre(At, Ss, Ds)
  rule sortsAre(_, _, _) => false [owise]

  // A hook's value at the values of its arguments, each the operation domains.md's prose states:
  // ~Int the complement, -X - 1, and &Int, xorInt and |Int bitwise over the width-free bits, at
  // every Int (kk:t452-int-bitwise-twos-complement); andThenBool and orElseBool, whose short circuit
  // is a remark on evaluation order, andBool's and orBool's where every argument has a value
  // (HOOK-PLAN 4 (b)). hNone answers no row, which no application at a passing signature reaches.
  rule hookValue("INT.not", ListItem(hInt(X))) => hInt(~Int X)
  rule hookValue("INT.mul", ListItem(hInt(X)) ListItem(hInt(Y))) => hInt(X *Int Y)
  rule hookValue("INT.add", ListItem(hInt(X)) ListItem(hInt(Y))) => hInt(X +Int Y)
  rule hookValue("INT.sub", ListItem(hInt(X)) ListItem(hInt(Y))) => hInt(X -Int Y)
  rule hookValue("INT.and", ListItem(hInt(X)) ListItem(hInt(Y))) => hInt(X &Int Y)
  rule hookValue("INT.xor", ListItem(hInt(X)) ListItem(hInt(Y))) => hInt(X xorInt Y)
  rule hookValue("INT.or", ListItem(hInt(X)) ListItem(hInt(Y))) => hInt(X |Int Y)
  rule hookValue("INT.min", ListItem(hInt(X)) ListItem(hInt(Y))) => hInt(minInt(X, Y))
  rule hookValue("INT.max", ListItem(hInt(X)) ListItem(hInt(Y))) => hInt(maxInt(X, Y))
  rule hookValue("INT.abs", ListItem(hInt(X))) => hInt(absInt(X))
  rule hookValue("INT.le", ListItem(hInt(X)) ListItem(hInt(Y))) => hBool(X <=Int Y)
  rule hookValue("INT.lt", ListItem(hInt(X)) ListItem(hInt(Y))) => hBool(X <Int Y)
  rule hookValue("INT.ge", ListItem(hInt(X)) ListItem(hInt(Y))) => hBool(X >=Int Y)
  rule hookValue("INT.gt", ListItem(hInt(X)) ListItem(hInt(Y))) => hBool(X >Int Y)
  rule hookValue("INT.eq", ListItem(hInt(X)) ListItem(hInt(Y))) => hBool(X ==Int Y)
  rule hookValue("INT.ne", ListItem(hInt(X)) ListItem(hInt(Y))) => hBool(X =/=Int Y)
  rule hookValue("BOOL.not", ListItem(hBool(X))) => hBool(notBool X)
  rule hookValue("BOOL.and", ListItem(hBool(X)) ListItem(hBool(Y))) => hBool(X andBool Y)
  rule hookValue("BOOL.andThen", ListItem(hBool(X)) ListItem(hBool(Y))) => hBool(X andBool Y)
  rule hookValue("BOOL.xor", ListItem(hBool(X)) ListItem(hBool(Y))) => hBool(X xorBool Y)
  rule hookValue("BOOL.or", ListItem(hBool(X)) ListItem(hBool(Y))) => hBool(X orBool Y)
  rule hookValue("BOOL.orElse", ListItem(hBool(X)) ListItem(hBool(Y))) => hBool(X orBool Y)
  rule hookValue("BOOL.implies", ListItem(hBool(X)) ListItem(hBool(Y))) => hBool(X impliesBool Y)
  rule hookValue("BOOL.eq", ListItem(hBool(X)) ListItem(hBool(Y))) => hBool(X ==Bool Y)
  rule hookValue("BOOL.ne", ListItem(hBool(X)) ListItem(hBool(Y))) => hBool(X =/=Bool Y)
  rule hookValue(_, _) => hNone [owise]

  // The arguments' values read (hookApp, section 9): hargs of their values where each is a \dv
  // holding a literal; hargsNoDv where one is no \dv (a constructor at a hooked sort, t103's
  // question, or an unnamed value), before hargsNoLit where one is a \dv whose text is no escape of
  // KORE's or no literal. Either is decided by whether some argument is so, whatever the order of the arguments.
  // argsOf reads each argument by argIn, which reads BYTES' Endianness and Signedness constants by
  // their declared sort (section 15, t790-declared-sort) and every other argument by argOf.
  rule argsOf(_, _, .KorePatterns) => hargs(.List)
  rule argsOf(At, Sy, `kore'Patterns`(V:KorePattern, Vs:KorePatterns)) => argIn(At, Sy, V, argsOf(At, Sy, Vs))
  rule argIn(At, _, V:KorePattern, A) => argOf(At, V, A) [owise]
  // Re-reading a computed Int for rat2float (c7787) can exhaust the run in
  // decodeLit before we can bound the pair. A decimal with an optional minus
  // has no escapes. Count single digits, whose occurrences cannot overlap.
  // Short tokens and all other spellings keep the usual literal reader.
  rule longDecimal(S) => false requires lengthString(S) <=Int 1024
  rule longDecimal(S) => decimalChars(#if fHead(S) ==String "-" #then fTail(S) #else S #fi)
    requires lengthString(S) >Int 1024
  rule decimalChars(S) => lengthString(S) ==Int
    countAllOccurrences(S, "0") +Int countAllOccurrences(S, "1") +Int countAllOccurrences(S, "2") +Int countAllOccurrences(S, "3") +Int countAllOccurrences(S, "4")
    +Int countAllOccurrences(S, "5") +Int countAllOccurrences(S, "6") +Int countAllOccurrences(S, "7") +Int countAllOccurrences(S, "8") +Int countAllOccurrences(S, "9")
  rule argOf(At, \dv { S:KoreSort } ( L:KoreString ), A) => litArg(dvLitInt(String2Int(unquote(kstring(L)))), A)
    requires domainSort(At, S, "INT.Int") andBool longDecimal(unquote(kstring(L))) [priority(40)]
  rule argOf(At, \dv { S:KoreSort } ( L:KoreString ), A) => litArg(litOf(At, S, L), A)
  rule argOf(_, _, _) => hargsNoDv [owise]
  rule litArg(_, hargsNoDv) => hargsNoDv
  rule litArg(dvLitInt(I), hargs(L)) => hargs(ListItem(hInt(I)) L)
  rule litArg(dvLitBool(B), hargs(L)) => hargs(ListItem(hBool(B)) L)
  rule litArg(_, _) => hargsNoLit [owise]
  // KDADDLIT. A \dv whose decoded text is no literal of its sort (dvLitNone) is a pattern of its
  // sort that only the text's own sentences constrain: at INT.Int, BOOL.Bool and BYTES.Bytes by
  // kk:t405-hook-attribute (11)-(13), settled; at any other sort, an MInt sort among them (t815 (2b)
  // as of 0c057dd122: a text of no MInt literal's form at all is outside MInt's literal language at
  // a hooked sort t405 does not settle), by kk:t815-dv-outside-domain's decided default no-sentence
  // (registry row dv-outside-domain; dvNone, below). The text states no
  // value of it, so none of a hook applied at it: whether the application denotes an element, and
  // which, is what the hook's sentences and the \dv's give, and the run holds the application itself
  // (hargsHeld, hookBy, hookRestBy's evHookHeld, rule t815-hook-held), as it holds the \dv
  // (dvValueIn). An argument that is no \dv still answers argTicket first (hargsNoDv); a held argument
  // comes before an argument whose literal kore.k does not read (hargsStop): the application is held
  // whatever that literal is. A text that is no escape of KORE's (dvLitEsc, reached by none) keeps
  // hargsNoLit.
  rule litArg(dvLitNone, hargs(_)) => hargsHeld
  rule litArg(D:DvLit, hargsHeld) => heldArg(litArg(D, hargs(.List)))
  rule heldArg(hargsNoLit) => hargsNoLit
  rule heldArg(_) => hargsHeld [owise]
  // hookApp's and hookBy's other cases (section 9).
  rule hookApp(_, _, argStop(E)) => E
  rule hookApp(_, _, _) => evStop(unsupported(ticketUnbuilt())) [owise]   // a symbol not declared: none reaches it
  rule hookBy(true, H, _, hargsNoDv) => evStop(unsupported(argTicket(H)))
  rule hookBy(true, H, _, hargsNoLit) => evStop(unsupported(litTicket(H)))
  rule hookBy(true, _, _, hargsHeld) => evHookHeld
  // The value written back at the symbol's result sort R, in its one spelling.
  rule encodeH(R:KoreSort, hInt(I)) => vals(ListItem(intDv(R, I)))
  rule encodeH(R:KoreSort, hBool(B)) => vals(ListItem(boolDv(R, B)))
  rule encodeH(_, hNone) => evStop(unsupported(ticketUnbuilt()))
  rule boolDv(R:KoreSort, true) => \dv { R } ( koreString("\"true\"") )
  rule boolDv(R:KoreSort, false) => \dv { R } ( koreString("\"false\"") )

  // A \dv{S}(L) of a domain, read: its value, an escape, or no literal (section 9's list). The text
  // is tested for "" before findString is applied at its index 0, as intLit does (H0b).
  // The literal is read from the string its text decodes to under KORE's escapes (decodeLit,
  // STRSLICE; kore-syntax.md:17-77), as a String literal is: \dv{N}("\x37") is the literal 7
  // (kk:t405-hook-attribute reason (11), [ruling.kore] (3)). A text that is no escape of KORE's
  // (decBad) is not read: dvLitEsc.
  // No reader tests a \dv's text for a backslash: its literal (litOf) and its place in SCHEMA 2.3's
  // order (ordText, section 13) are both read from its decoded string, and every text kore-syntax.k
  // lexes as a KoreString decodes, so decBad (dvLitEsc) is kept for totality and reached by none.
  rule litOf(At, S:KoreSort, L:KoreString)
    => litDec(decodeLit(unquote(kstring(L))), domainSort(At, S, "INT.Int"), domainSort(At, S, "BOOL.Bool"))
    requires notBool domainSort(At, S, "MINT.MInt")   // an MInt literal: mintDec (MINTSLICE, below)
  rule litDec(decOk(T), I, B) => litText(I, B, T)
  rule litDec(decBad, _, _) => dvLitEsc
  rule litText(true, _, T) => litOfInt(intLit(T))
  rule litText(false, true, T) => dvLitBool(true) requires T ==String "true"
  rule litText(false, true, T) => dvLitBool(false) requires T ==String "false"
  rule litText(false, true, T) => dvLitNone requires T =/=String "true" andBool T =/=String "false"
  rule litText(false, false, _) => dvLitNone
  rule litOfInt(intVal(I)) => dvLitInt(I)
  rule litOfInt(noIntLit) => dvLitNone

  // A \dv as a value (ev's other forms, section 7): wherever it stands (t405-dv-anywhere, the Bool
  // always true since INTB2), a literal of Int is written in its one spelling (t405 [ruling.kore] (3): "07" and "7" are
  // one element, so the value is one pattern); a Bool literal likewise, "true" or "false" (a text
  // with an escape, as "\x74rue", decodes to one of them); every other literal whose element is
  // decided in its one spelling too (dvSpell, below: String, Bytes, token, MInt and Float); any
  // other \dv is held as written. Every
  // other form is named by formTicket (section 10; unsupported:eq-non-ground before KDRENAME2).
  rule evOther(Cx, true, \dv { S:KoreSort } ( L:KoreString )) => dvStated(Cx, litOf(cxAt(Cx), S, L), S, L)
  // Q71 and kk:t405 (11). A nonliteral has no domain sentence of its
  // own, but an equality at a sort variable holds at the requested sort.
  // Only a bare variable or the identical ground sort is instantiated here.
  rule dvStated(Cx, dvLitNone, S:KoreSort, L:KoreString)
    => dvValueIn(cxAt(Cx), dvPin(cxAt(Cx), theoryBodies(cxSens(Cx)), S, L), S, L)
    requires domainSort(cxAt(Cx), S, "INT.Int")
  rule dvStated(Cx, D, S:KoreSort, L:KoreString) => dvValueIn(cxAt(Cx), D, S, L) [owise]
  // Read each side modulo the unit of intersection (t745 (2), c8234-5).
  rule dvPin(At, ListItem(\equals { Z:KoreSort , _:KoreSort } ( P:KorePattern , Q:KorePattern )) Ps, S:KoreSort, L:KoreString)
    => dvPinPair(At, S, L, Z, oneConj(P), oneConj(Q), dvPin(At, Ps, S, L))
    requires S ==K Z orBool isKoreId(Z)
  rule dvPin(At, ListItem(_) Ps, S:KoreSort, L:KoreString) => dvPin(At, Ps, S, L) [owise]
  rule dvPin(_, .List, _, _) => dvLitNone
  rule dvPinPair(At, S:KoreSort, L:KoreString, Z:KoreSort, \dv { Z } ( A:KoreString ), \dv { Z } ( B:KoreString ), D)
    => dvPinSide(At, S, L, A, B, dvPinSide(At, S, L, B, A, D))
  rule dvPinPair(_, _, _, _, _, _, D) => D [owise]
  rule dvPinSide(At, S:KoreSort, L:KoreString, A:KoreString, B:KoreString, _)
    => litOf(At, S, B)
    requires sameDv(\dv { S } ( L ), \dv { S } ( A )) andBool litOf(At, S, B) =/=K dvLitNone
  rule dvPinSide(_, _, _, _, _, D) => D [owise]
  // senClass filters claims before classifying a sentence. Both classes
  // constrain the model, including a sentence the split gate leaves unread.
  rule theoryBodies(ListItem(readSen(P:KorePattern, _)) Ps) => ListItem(P) theoryBodies(Ps)
  rule theoryBodies(ListItem(unreadSen(_, P:KorePattern, _, _)) Ps) => ListItem(P) theoryBodies(Ps)
  rule theoryBodies(ListItem(_) Ps) => theoryBodies(Ps) [owise]
  rule theoryBodies(.List) => .List
  // An application with sort arguments that no evParam rule reads (section 16): the construct the
  // gate names at a rule's right side or the start (rhsParamGate, whose reading rules have
  // evParam's conditions, so here its [owise]), wherever it stands (k-rust-a8's ruling,
  // 2026-11-30; before KDONETICKET, unsupported:eq-non-ground in an equation's premise or right side).
  rule [one-ticket-param]: evOther(Cx, _, `kore'App`(F:KoreSymbolId, `kore'Sorts`(S:KoreSort, Ss:KoreSorts), Ps:KorePatterns))
    => evStop(unsupported(gateTicket(rhsParamGate(cxSy(Cx), cxAt(Cx), `kore'App`(F, `kore'Sorts`(S, Ss), Ps), true))))
  // Any other form ev does not read: a connective, a set variable, or an element variable the
  // valuation does not bind (ev's variable rule reads a bound one), named by formTicket as at a
  // rule's side (KDRENAME2, k-rust-a8's ruling of 2026-11-30; before, unsupported:eq-non-ground).
  rule evOther(_, _, P:KorePattern) => evStop(unsupported(formTicket(P, ticketEqS1()))) [owise]
  // KDADDLIT. A \dv whose decoded text is no literal of its sort (dvLitNone) is valid, a pattern of
  // its sort that only the text's own sentences constrain, and it is held as written (dvNone):
  //   - at INT.Int, BOOL.Bool and BYTES.Bytes (settledSort) kk:t405-hook-attribute (11), (12) and
  //     (13) settle it: K's text gives it no denotation and the convention states nothing of it
  //     (rule t405-no-literal-held);
  //   - at any other sort, a hooked sort whose literal language the text is outside (FLOAT.Float's
  //     "f", "1.0p24", "e5"; an MInt sort's text of no MInt literal's form at all, which
  //     kk:t815-dv-outside-domain (2b) takes into its open point as of 0c057dd122, t405 leaving
  //     MINT.MInt out) or a sort with neither a hook nor
  //     hasDomainValues{}() (bareSort, below), kk:t815-dv-outside-domain decides it: registry row
  //     dv-outside-domain, decided default no-sentence (a8, 2026-11-30, accepting KCore's row): the
  //     text is valid, and nothing is refused for validity (rule t815-no-sentence-held). The other
  //     reading, not-valid, refuses the text naming t815; its mutation t815-not-valid-taken.
  // Either way no fact of it is stated: where the step needs its one-value fact the answer is the
  // missing fact's (litWhy's dvLitNone), and where nothing asks one it stands unstepped
  // (native/controls/c80-h1-unhooked-sortint: the end is the start).
  rule dvValueIn(At, dvLitNone, S:KoreSort, L:KoreString) => dvNone(settledSort(At, S), S, L)
  rule dvValueIn(_, D:DvLit, S:KoreSort, L:KoreString) => dvValue(D, S, L) [owise]
  rule settledSort(At, S:KoreSort) => domainSort(At, S, "INT.Int") orBool domainSort(At, S, "BOOL.Bool") orBool domainSort(At, S, "BYTES.Bytes")
  rule [t405-no-literal-held]: dvNone(true, S:KoreSort, L:KoreString) => vals(ListItem(\dv { S } ( L )))
  rule [t815-no-sentence-held]: dvNone(false, S:KoreSort, L:KoreString) => vals(ListItem(\dv { S } ( L )))
  // A \dv as a value is written by dvSpell, the one writer of a literal's element, which canonDv
  // (section 2, NORMREAD) also uses where sentences are read; dvValue's other rules are the tickets
  // a literal answers as a value (dvLitTicket, fMaybe).
  rule dvValue(D:DvLit, S:KoreSort, L:KoreString) => vals(ListItem(dvSpell(D, S, heldWritten(S, L)))) [owise]
  // dvSpell(D, S, H): the \dv of sort S kore.k keeps for the literal D its reader in force reads, H
  // being the \dv as held. One spelling per element (a8's ruling of 2026-12-10: an end is compared
  // as a set of elements, so its printed form is a function of the element each \dv denotes, where
  // the element is decided under the reading in force): a literal whose element is decided is
  // written in that element's one spelling, which reads back as the same literal, so each rule keeps
  // the \dv's denotation in every model of the reading in force. Each domain writes its classes in
  // its own section (Int and Bool here; String, Bytes, tokens, MInt and Float in theirs).
  //   What holds of two literals: two literals of one class whose elements the reader decides to be
  // one are written as one term. Not across classes: a Float literal at or above its format's
  // threshold (fOvf) is spelled as its rational (t90-out-of-range-canonical-spelling, HOOK-PLAN.md's
  // KDFLOATCANON), so under the decided overflow-to-infinity it and the token Infinity of its sign and
  // format, and two past-range literals of other rationals, are one element that dvMatchBy matches
  // (t90-out-of-range-match-token, t90-out-of-range-match-infinity) but written as different terms:
  // a known open item, where the seen set, the finals set and listHas still see one element twice.
  //   Held as written (the owise) are the \dv whose element is not decided, or that kore.k does not
  // compute: no literal (dvLitNone, t405 (11)-(13), t815's no-sentence), an escape (dvLitEsc), a
  // literal answering a ticket (dvLitTicket), a token whose one-value fact is not stated
  // (dvLitTok(false, ..)), an MInt literal under a sort variable (canonLit), and the Float literals
  // kore-float.k's fSome rules leave held (each with the point or the limit it rests on there: a
  // field of 0, fMaybe; a thin tie or threshold; an unread scale; a format past the spelling box).
  // The held \dv is built only here (heldPat): a literal dvSpell writes itself never walks its text.
  rule dvSpell(dvLitInt(I), S:KoreSort, _) => intDv(S, I)
  rule dvSpell(dvLitBool(B), S:KoreSort, _) => boolDv(S, B)
  rule dvSpell(_, _, H:DvHeld) => heldPat(H) [owise]
  rule spellOf(vals(ListItem(P:KorePattern)), _) => P
  rule spellOf(_, H:DvHeld) => heldPat(H) [owise]
  rule heldPat(heldWritten(S:KoreSort, L:KoreString)) => \dv { S } ( L )
  rule heldPat(heldDec(S:KoreSort, T)) => strDv(S, T)
  // The held \dv's decoded string (the Float speller re-reads it, kore-float.k): a \dv dvSpell is
  // handed was read, so its text decodes (decOk); "" stands at decBad for totality alone.
  rule heldText(heldDec(_, T)) => T
  rule heldText(heldWritten(_, L:KoreString)) => decodedOf(decodeLit(unquote(kstring(L))))
  rule decodedOf(decOk(T)) => T
  rule decodedOf(decBad) => ""

  // The gate's \dv (fnTerm's other forms, section 6; rhsGate, section 10): a \dv of a domain read.
  rule dvRead(At, S:KoreSort) => domainSort(At, S, "INT.Int") orBool domainSort(At, S, "BOOL.Bool") orBool domainSort(At, S, "MINT.MInt")
  rule dvTerm(At, \dv { S:KoreSort } ( _:KoreString )) => dvRead(At, S)
  rule dvTerm(_, _) => false [owise]
  rule dvGate(true) => formed
  rule dvGate(false) => notRead(ticketDv())

  // The one-value fact of a \dv (valuesIn, section 3): a literal is one element; a text that is no
  // escape of KORE's is not read (ticketDv); a \dv that is no literal has no stated fact.
  rule dvValuesWhy(facts(_, _, _, At, _), \dv { S:KoreSort } ( L:KoreString )) => litWhy(litOf(At, S, L))
  rule dvValuesWhy(_, _) => noWhy [owise]
  rule litWhy(dvLitInt(_)) => noWhy
  rule litWhy(dvLitBool(_)) => noWhy
  rule litWhy(dvLitEsc) => why(unsupported(ticketDv()))
  // ADDLIT3 (k-rust-a8's ruling, 2026-11-30). Where the step asks the one value of a result holding a
  // \dv no sentence of the text constrains (dvLitNone: t405 (11)-(13), t815's no-sentence), the \dv
  // may denote no element, one, or several, and at several the step's successor is any one of them:
  // the text's models disagree on the finals and no list states them (kk:t423-unstated-fact-
  // conditional-end (7)), so the end is undetermined(..) (../SCHEMA.md 2.3; native/controls/c30, c32,
  // c44, c51, c460-c466, c500, c501). undetermined holds only where (a) no other sentence of the
  // text mentions the \dv, (b) every successor that holds it is final in every model (a later rule
  // that sends every c(X) to one state makes one list fit), and (c) the context above the \dv is not
  // constant at it (a hook such as BOOL.and at false, or an equation that ignores the argument,
  // gives one value whatever the \dv denotes). litWhy is reached through valuesIn and someIn from
  // every site that asks a one value (a match, a key, an equality, a premise, besides the step's
  // result restriction), with the Facts only: neither which site asks nor the successor's later
  // steps nor the hook's dependence on the argument is seen here, so the missing fact's ticket is
  // its answer, and the step's result restriction, which sees all three, writes undetermined in its
  // place where it can show t423 (7)'s pair (section 5a, heldDvEnd, rule t423-held-dv-undetermined;
  // L3COND). The alternative reading, the held \dv taken as one value, is
  // t423-held-dv-one-value-taken.
  rule [t423-held-dv-one-value-unstated]: litWhy(dvLitNone) => why(unsupported(ticketUnstated()))

  // Two \dv values of one sort matched (match, section 4): one term is matched, as two equal ground
  // terms are; else the literal facts decide, where both are literals: one value matched (one
  // element), two values apart; a missing fact gives its answer (worse, the lesser ticket). A \dv
  // against anything else stays ticketDvMatch.
  rule readDvMatch(At, S:KoreSort, L1:KoreString, L2:KoreString)
    => dvMatchBy(sameDv(\dv { S } ( L1 ), \dv { S } ( L2 )), litOf(At, S, L1), litOf(At, S, L2))
  rule dvMatch(facts(_, _, _, At, _), \dv { S:KoreSort } ( L1:KoreString ), \dv { S } ( L2:KoreString ))
    => readDvMatch(At, S, L1, L2)
  rule dvMatch(facts(Fu, Di, In, At, Sy), `kore'App`(G:KoreSymbolId, Gs:KoreSorts, Ps:KorePatterns), \dv { S:KoreSort } ( L:KoreString ))
    => dvAppMatch(unnamedSym(facts(Fu, Di, In, At, Sy), G), oneValueWhy(facts(Fu, Di, In, At, Sy), G), facts(Fu, Di, In, At, Sy), `kore'App`(G, Gs, Ps), litOf(At, S, L))
  rule dvMatch(facts(Fu, Di, In, At, Sy), \dv { S:KoreSort } ( L:KoreString ), `kore'App`(G:KoreSymbolId, Gs:KoreSorts, Ps:KorePatterns))
    => dvAppMatch(unnamedSym(facts(Fu, Di, In, At, Sy), G), oneValueWhy(facts(Fu, Di, In, At, Sy), G), facts(Fu, Di, In, At, Sy), `kore'App`(G, Gs, Ps), litOf(At, S, L))
  rule dvMatch(_, _, _) => undecided(unsupported(ticketDvMatch())) [owise]
  // An application of a function symbol the evaluation reads (unnamedSym: fnSym, carrying no hook)
  // against a literal (lane RESID). A value holds such an application only where no equation names
  // its element (section 7: unnamedValue, kk:t14-total-no-equation's shape, kk:t465-total-with-function;
  // a residual otherwise), and where the symbol's one-value fact is given (oneValueWhy noWhy) the
  // application is exactly one element of its sort that no sentence names: the unnamed value, as a
  // hook's hUnnamed is. In each model that element is the literal's or apart from it, and which,
  // no sentence states. So the verdict rests on which element the value is, as at a hook's unnamed
  // value (rule [t423-unnamed-inspected-which]): silentAnswer, undecided, which claims nothing,
  // where the literal is one kore.k reads (litWhy noWhy). What reads the silentAnswer (section 5b's splits) is sound on its own terms: a
  // branch's no model, undetermined or unwritable end is never the run's
  // ([t836-branch-no-model-dropped], lane RESIDFIX). The rule does not test that the application is
  // unevaluated; it rests on an invariant of the evaluator (DEEPREVIEW K227): an application of such a
  // symbol with a one-value fact enters a value only as unnamedValue (linkedBy, uncoveredBy and
  // [t465-total-with-function], section 7), each reached only where no equation gives a value and no
  // unread sentence applies the symbol, and a pattern side holds one only under the same conditions: a
  // rewrite axiom's left side, where rule [t02-lhs-function-read] (section 2) reads an application
  // by its facts only where no equation, equality or unread sentence applies the symbol and its
  // one-value fact is given (lhsFnByFacts), and evaluates it elsewhere; an equation's argument
  // patterns by the same facts only (eqArgsRead, section 7; elsewhere lhsGate's ticketFnLhs);
  // \equals and \in premises and requires evaluate both
  // sides first. A reader that put an unevaluated application of such a symbol into a value or a
  // pattern would make this rule wrongly silent. A literal it does not read keeps
  // ticketDvMatch (native/controls/c5786-n1e-t444-unsigned-negative-length-bound). Two applications
  // read so are matched alike by headsAt and sameHead (section 4). No fact is read from the
  // symbol's name. Every other application is read by its head's value, as below.
  rule [t14-unnamed-literal-which]: dvAppMatch(true, noWhy, _, _, X:DvLit) => unnWhich(litWhy(X) ==K noWhy)
  rule dvAppMatch(_, _, Fa, P:KorePattern, X:DvLit) => unnClassMatch(headHVal(Fa, P), X) [owise]
  // An unnamed value against a literal, read by the data the value can be (lane UNNAMEDDATA; the
  // work ticket unsupported:unnamed-data, k-rust-a8's ruling of 2026-11-29 on KDUNNAMED's weaker ends). An
  // application whose head's value, as hookApp computes it (headHVal: never its spelling), is a NaN
  // of a format no sentence names the datum of (hNaNAny(N, M): t143's decided neg-nan and abs-nan,
  // kk:t143-float-special-operands) or a zero of a format whose sign no sentence names (hZeroAny(N,
  // M): FLOATZERO's t531, t532, t725, t247) is one element of that class in each model. Where every
  // member of the class gives one verdict against the literal, that is the verdict; elsewhere the
  // match stays undecided, as before, and section 5b and ==K read it as an unnamed value's.
  //   - [t143-unnamed-nan-class-apart]: a NaN against a number literal (fVal) is apart: isNaN is a
  //     function, declared total, true at every NaN and false at every number (domains.md:1541,
  //     1544; kk:t141-float-thin-formats (4)), so no element is both. Against a NaN literal of
  //     another format, apart: precisionFloat and exponentBitsFloat are functions, and the two
  //     formats part them (kk:t90-float-literal-forms (3): NaN literals of two formats are two
  //     elements). Against a NaN literal of its own format, undecided: which NaN datum the value is,
  //     and whether it is the literal's element, no sentence says (t143's nan-sign-after-negation,
  //     decided rest; c951).
  //   - [t143-unnamed-zero-class-apart]: a zero against a number literal that is no zero, or of
  //     another format, is apart (==Float parts a zero from a nonzero number, and the formats part as
  //     above); against a NaN literal, apart (isNaN); against a zero of its own format, undecided
  //     (which zero, the sign, is what no sentence names).
  //   - [t423-unnamed-inspected-which]: where the class leaves the verdict to which member the value
  //     is (a NaN against a NaN literal of its format, a zero against a zero of its format), or the
  //     value is an unnamed one of no narrower class (isUnnHVal: hUnnamed, t296's) against a literal
  //     kore.k reads (litWhy noWhy), the verdict rests on which element the unnamed value is, as
  //     kk:t14-total-no-equation's value does: silentAnswer, which section 5b splits on (the end
  //     conditioned on the step's left side meeting the state, kk:t423-unstated-fact-conditional-end,
  //     ../SCHEMA.md 2.3, "A value the text names none of") and ==K reads as an unnamed value's
  //     (unnLeafAnswer, t296-keq-unnamed).
  // Any other value (no unnamed one: a residual, an application kore.k does not compute) or literal
  // (one litWhy gives a Why: a literal kore.k does not compute, fMaybe, a token of a sort it gives no
  // distinct elements, an escape) keeps ticketDvMatch: the value or the literal is not held, so no
  // verdict is drawn. A literal of one element is held whatever its form: fOvf
  // (t90-out-of-range-one-value), fSome under its range and format tickets, and a hookless token
  // under t440's distinct-elements (dvLitTok(true, ..)) each have litWhy noWhy, so against an unnamed
  // value they answer silentAnswer, as any literal kore.k reads (DEEPREVIEW K227).
  rule [t143-unnamed-nan-class-apart]: unnClassMatch(hNaNAny(N, M), dvLitFloat(D)) => unnNaNVs(N, M, D)
  rule [t143-unnamed-zero-class-apart]: unnClassMatch(hZeroAny(N, M), dvLitFloat(D)) => unnZeroVs(N, M, D)
  // A value held past the host's allowance (hPast) against a literal: the verdict turns on the datum,
  // which kore.k does not build, so the host-size ticket stands, the one reader (d) leaves at it.
  rule unnClassMatch(hPast, _) => undecided(unsupported(ticketHostSize()))
  rule unnClassMatch(V, X) => unnWhich(isUnnHVal(V) andBool litWhy(X) ==K noWhy) [owise]
  rule [t423-unnamed-inspected-which]: unnWhich(true) => undecided(silentAnswer())
  rule unnWhich(false) => undecided(unsupported(ticketDvMatch()))
  rule unnNaNVs(_, _, fVal(_)) => apart
  rule unnNaNVs(N, M, fNaN(N2, M2)) => #if N ==Int N2 andBool M ==Int M2 #then unnWhich(true) #else apart #fi
  rule unnNaNVs(_, _, _) => unnWhich(false) [owise]
  rule unnZeroVs(N, M, fVal(F)) => #if F ==Float 0.0 andBool precisionFloat(F) ==Int N andBool exponentBitsFloat(F) ==Int M #then unnWhich(true) #else apart #fi
  rule unnZeroVs(_, _, fNaN(_, _)) => apart
  rule unnZeroVs(_, _, _) => unnWhich(false) [owise]
  rule dvMatchBy(true, _, _) => matched(.Map)
  rule dvMatchBy(false, X:DvLit, Y:DvLit) => litMatch(worse(litWhy(X), litWhy(Y)), X, Y)
  rule litMatch(why(A:Answer), _, _) => undecided(A)
  rule litMatch(noWhy, X:DvLit, Y:DvLit) => #if X ==K Y #then matched(.Map) #else apart #fi requires notBool widthsPart(X, Y)
  rule litMatch(noWhy, X:DvLit, Y:DvLit) => undecided(unsupported(ticketMIntWidth())) requires widthsPart(X, Y)   // MINTSLICE

  // ---------------------------------------------------------------- H2: partial INT hooks
  //
  // native/HOOK-PLAN.md section 4 (b) and (e), slice H2: the INT hooks K's text does not declare
  // total, each read through H1's table (hookSig, hookValue; section 9's gate, application and
  // tickets unchanged) and guarded by the domain its entry rules (HOOK-PLAN section 1, rule 2): one
  // domain predicate per hook, decided before any host call, so that the host's behaviour off the
  // domain is never read (h2Value applies the host at h2In alone). A predicate answers
  //   h2In       inside the domain: the operation's value, as the entry states it;
  //   h2None     where the entry states no value (#False: kk:t31-int-division reason (3)): the
  //              application denotes nothing, vals(.List) (encodeH), as an argument with no value
  //              does (hookApp at argNone), and the existing machinery takes over: an empty right
  //              side (kk:t02-step-successors (3), kk:t03-applied-rule-blocks's fork), an empty start
  //              (kk:t07-undefined-initial-term), an empty argument (kk:t10-fn-innermost);
  //   h2Open(T)  at a point an unsettled entry leaves open, its construct ticket T (slice H4's,
  //              which widens that hook's one predicate and nothing else);
  //   h2Val(V)   at a point where the registry's decided default states the value V (KDEFAULTS:
  //              INT.pow and INT.powmod at B < 0, below), which is never the host's answer there.
  // INT.powmod is read by kk:t203-int-powmod's own statement, (A ^Int B) %Int C, the power and the
  // t-division remainder composed (the rows INT.pow and INT.tmod read), never by a host powmod: the
  // value t203 states at (-2) ^%Int 3 5 is -3, the remainder's sign the power's.
  // The domains, each the complement of the points its entry states no value at or leaves open:
  //   INT.tdiv, tmod, ediv, emod: a divisor not 0 (kk:t31-int-division; divDom);
  //   INT.shr, shl: N >= 0 (kk:t200-int-shift-log2; shiftDom); INT.log2: X > 0 (t200; log2Dom);
  //   INT.bitRange: IDX >= 0 and LEN >= 0; INT.signExtendBitRange: IDX >= 0 and LEN >= 1, by the
  //     equations at domains.md:1438 and 1440, a shift by a negative amount having no value
  //     (kk:t201-int-bitrange; bitRangeDom, sextDom);
  //   INT.pow: B >= 0, the integer power (domains.md:1228; what every reading of
  //     kk:t202-int-pow-negative shares, its (1)); B < 0 is t202's, unsettled in the text and
  //     decided by the registry's int-pow-negative (powDom, powNeg);
  //   INT.powmod: C not 0 and B >= 0 (t203); at C = 0 no value whatever A and B (t203 (4)), and
  //     B < 0 at C not 0 is kk:t208-int-powmod-negative's, unsettled in the text and decided by the
  //     registry's int-powmod-negative (powmodDom, powmodNeg).
  // Every other point of a passing signature is in its domain (each predicate's owise rule); a list
  // of another shape is no passing signature's, and h2Value's owise answers it (hNone).

  // H2: the rows of H1's table (hookSig, hookValue) for the partial INT hooks
  // (domains.md:1250-1270, 1304, 1318-1319): each argument and the result at INT.Int; each value
  // read through its predicate.
  rule hookSig("INT.pow")                => hsig(ListItem("INT.Int") ListItem("INT.Int"), "INT.Int")
  rule hookSig("INT.powmod")             => hsig(ListItem("INT.Int") ListItem("INT.Int") ListItem("INT.Int"), "INT.Int")
  rule hookSig("INT.tdiv")               => hsig(ListItem("INT.Int") ListItem("INT.Int"), "INT.Int")
  rule hookSig("INT.tmod")               => hsig(ListItem("INT.Int") ListItem("INT.Int"), "INT.Int")
  rule hookSig("INT.ediv")               => hsig(ListItem("INT.Int") ListItem("INT.Int"), "INT.Int")
  rule hookSig("INT.emod")               => hsig(ListItem("INT.Int") ListItem("INT.Int"), "INT.Int")
  rule hookSig("INT.shr")                => hsig(ListItem("INT.Int") ListItem("INT.Int"), "INT.Int")
  rule hookSig("INT.shl")                => hsig(ListItem("INT.Int") ListItem("INT.Int"), "INT.Int")
  rule hookSig("INT.log2")               => hsig(ListItem("INT.Int"), "INT.Int")
  rule hookSig("INT.bitRange")           => hsig(ListItem("INT.Int") ListItem("INT.Int") ListItem("INT.Int"), "INT.Int")
  rule hookSig("INT.signExtendBitRange") => hsig(ListItem("INT.Int") ListItem("INT.Int") ListItem("INT.Int"), "INT.Int")
  rule hookValue("INT.pow", L)                => h2Value(powDom(L), "INT.pow", L)
  rule hookValue("INT.powmod", L)             => h2Value(powmodDom(L), "INT.powmod", L)
  rule hookValue("INT.tdiv", L)               => h2Value(divDom(L), "INT.tdiv", L)
  rule hookValue("INT.tmod", L)               => h2Value(divDom(L), "INT.tmod", L)
  rule hookValue("INT.ediv", L)               => h2Value(divDom(L), "INT.ediv", L)
  rule hookValue("INT.emod", L)               => h2Value(divDom(L), "INT.emod", L)
  rule hookValue("INT.shr", L)                => h2Value(shiftDom(L), "INT.shr", L)
  rule hookValue("INT.shl", L)                => h2Value(shlBox(shiftDom(L), L), "INT.shl", L)
  rule hookValue("INT.log2", L)               => h2Value(log2Dom(L), "INT.log2", L)
  rule hookValue("INT.bitRange", L)           => h2Value(bitRangeDom(L), "INT.bitRange", L)
  rule hookValue("INT.signExtendBitRange", L) => h2Value(sextDom(L), "INT.signExtendBitRange", L)

  // The predicates, one per hook (the four of kk:t31-int-division share its one domain, and the two
  // shifts t200's). Each decides by its arguments' values alone, applying no partial operation.
  // Each no value below that a settled entry states (t31, t200, t201, t203's C = 0) is the text's own
  // statement, through kk:t405-hook-attribute [ruling] (B), so it is h2NoneStated, which hookApp reads
  // against a written one-value sentence of the symbol (rule t836-hook-no-value-no-model, section 9:
  // no element by the hook and exactly one by the sentence, no model). It is never the host's answer:
  // each predicate decides by the arguments' values before any host call (H2NONE, a8's CHRREC ruling
  // of 2026-12-01: a text's stated no value is settled, kk:t836-written-facts-no-denotation covers it).
  // Alternatives, each the site read as the unsorted no value (h2None: empty whatever the text writes
  // of the symbol's one value): the mutations t200-shift-negative-stated-unread,
  // t200-log2-nonpositive-stated-unread and t203-powmod-zero-stated-unread; at t31's and t201's sites
  // the alternative loses only no-model conclusions since HOOKSENT: the mutations
  // t31-div-zero-stated-unread, t201-bitrange-negative-stated-unread and
  // t201-sext-nonpositive-stated-unread, BEYOND-BAR (NOMODEL-ONLY (b)).
  // t31: at B = 0 none of the four has a value.
  rule [t31-div-zero-stated-no-value]: divDom(ListItem(hInt(_)) ListItem(hInt(B))) => h2NoneStated requires B ==Int 0
  rule divDom(_) => h2In [owise]
  // t200: shifting by a negative quantity has no value.
  rule [t200-shift-negative-stated-no-value]: shiftDom(ListItem(hInt(_)) ListItem(hInt(N))) => h2NoneStated requires N <Int 0
  rule shiftDom(_) => h2In [owise]
  // t200: log2Int of zero or a negative number has no value.
  rule [t200-log2-nonpositive-stated-no-value]: log2Dom(ListItem(hInt(X))) => h2NoneStated requires X <=Int 0
  rule log2Dom(_) => h2In [owise]
  // t201: (I >>Int IDX) modInt (1 <<Int LEN) has none at IDX < 0 or LEN < 0.
  rule [t201-bitrange-negative-stated-no-value]: bitRangeDom(ListItem(hInt(_)) ListItem(hInt(IDX)) ListItem(hInt(LEN))) => h2NoneStated requires IDX <Int 0 orBool LEN <Int 0
  // Right shift preserves the sign. Only a negative source can grow to LEN bits
  // by taking the unsigned residue (c7780). A nonnegative slice never grows. Past the bound the point
  // is inside the domain (IDX, LEN >= 0), so t201 states and names the value; it is held as written
  // (h2Past, below), not built.
  rule bitRangeDom(ListItem(hInt(I)) ListItem(hInt(IDX)) ListItem(hInt(LEN))) => h2Past
    requires IDX >=Int 0 andBool LEN >=Int 0 andBool I <Int 0 andBool LEN >Int hostIntBits()
  rule bitRangeDom(_) => h2In [owise]
  // t201: the equation at 1440 applies 1 <<Int (LEN -Int 1) too, so none at LEN <= 0.
  rule [t201-sext-nonpositive-stated-no-value]: sextDom(ListItem(hInt(_)) ListItem(hInt(IDX)) ListItem(hInt(LEN))) => h2NoneStated requires IDX <Int 0 orBool LEN <=Int 0
  rule sextDom(_) => h2In [owise]
  // t202 at B < 0: the registry's decided default (powNeg, below).
  rule powDom(ListItem(hInt(A)) ListItem(hInt(B))) => powNeg(A, B) requires B <Int 0
  // hostIntBits is kore.k's work allowance (T2, c7716 and c7717). A ticket says nothing
  // about the mathematical domain. For |A| = 2^k the magnitude of A^B is 2^(k*B),
  // exactly k*B + 1 bits. For other |A| > 1 and B > 0, |A| < 2^bits gives the upper
  // bound B*bits. Exponent zero and magnitudes at most one need at most one bit. Past the
  // allowance B >= 0, so the point is inside the domain and t202 (1) names the power: h2Past.
  rule powDom(ListItem(hInt(A)) ListItem(hInt(B))) => h2Past
    requires B >=Int 0 andBool absInt(A) >Int 1 andBool powBits(absInt(A), B) >Int hostIntBits()
  rule powDom(_) => h2In [owise]
  // A nonzero magnitude gains exactly N bits. Zero stays zero at any nonnegative
  // distance (c7823). shiftDom decides a negative distance first, including at zero, so past the
  // allowance the point is inside t200's domain and the shift is named: h2Past.
  rule shlBox(h2In, ListItem(hInt(A)) ListItem(hInt(N)))
    => #if A ==Int 0 #then h2Val(0) #else #if N +Int intBits(A) >Int hostIntBits() #then h2Past #else h2In #fi #fi
  rule shlBox(D, _) => D [owise]
  rule hostIntBits() => 16777216
  rule intBits(0) => 0
  rule intBits(A) => log2Int(absInt(A)) +Int 1 [owise]
  // Clearing the lowest set bit leaves zero exactly for positive powers of two.
  rule powBits(A, B) => (intBits(A) -Int 1) *Int B +Int 1 requires A >Int 0 andBool (A &Int (A -Int 1)) ==Int 0
  rule powBits(A, B) => #if B ==Int 0 #then 1 #else intBits(A) *Int B #fi [owise]
  // Exact magnitude lengths for range comparisons and the spread of a ratio (HOSTSIZE2; the same
  // function as intBits, kept under its own name at its callers).
  rule magBits(A) => 0 requires A ==Int 0
  rule magBits(A) => log2Int(absInt(A)) +Int 1 requires A =/=Int 0
  rule ticketHostSize() => "unsupported:host-size"
  // t203: at C = 0 no value, at every B (tested first); t208 at B < 0 and C not 0: the registry's
  // decided default (powmodNeg, below), read from int-pow-negative's answer at the same A and B.
  rule [t203-powmod-zero-stated-no-value]: powmodDom(ListItem(hInt(_)) ListItem(hInt(_)) ListItem(hInt(C))) => h2NoneStated requires C ==Int 0
  rule powmodDom(ListItem(hInt(A)) ListItem(hInt(B)) ListItem(hInt(C))) => powmodNeg(powNeg(A, B), C) requires C =/=Int 0 andBool B <Int 0
  rule powmodDom(_) => h2In [owise]

  // ---- the decided defaults at INT.pow and INT.powmod (KDEFAULTS, k-rust-a8's ruling (A), 2026-11-27)
  //
  // K's text leaves A ^Int B at B < 0 open (kk:t202-int-pow-negative, unsettled) and with it
  // A ^%Int B C at B < 0 and C not 0 (kk:t208-int-powmod-negative). The registry decides both, and
  // kore.k computes the decided default in every run, the strict run included. Each pick is one
  // rule, whose comment names the registry row (parameter) and the reading id it implements, so that
  // taking another reading is an edit of that rule in place (MUTATIONS.toml, the "-taken"
  // mutations). No hypothesis of either entry is read (section 14).
  //
  // kk:t202-int-pow-negative, parameter int-pow-negative, policy stated-value-else-none, picks
  // integer-power at |A| = 1 and no-value elsewhere. At B < 0:
  // - |A| = 1: integer-power's statement, "the power where it is an integer, at |A| = 1". The power
  //   of A at B is the inverse of A's power at -B > 0; that power is 1 or -1, its own inverse, so
  //   the value is A ^Int (0 -Int B), the integer power at a positive exponent (h2Val), and the
  //   host's operation is not asked at B < 0;
  // - |A| > 1 and A = 0: no integer is the power, and the pick no-value gives no value
  //   (h2NoneDecided: a registry row's decided no value, so the application denotes nothing where no
  //   sentence of the text states the symbol's one value, and the default end is no model where one
  //   does: rule t836-decided-no-value-written-no-model, section 9; H2NONE, REACH. Alternative: the
  //   unsorted no value, empty against a written one value, t202-decided-no-value-unsorted-taken).
  // The alternatives, each taken at the whole point: rest (t202-rest-taken: at every B < 0 the
  // text states no value and no absence, each interpretation giving A ^Int B its own value or
  // none, so the application stays a residual of unknown definedness, h2Rest); integer-power
  // (t202-integer-power-taken: at |A| not 1 it states nothing, as rest, so that rule answers
  // h2Rest); no-value (t202-no-value-taken: no value at |A| = 1 too).
  // int-pow-negative's pick at |A| = 1: kk:t202-int-pow-negative#integer-power.
  rule [t202-pow-negative-integer-power]: powNeg(A, B) => h2Val(A ^Int (0 -Int B)) requires absInt(A) ==Int 1 andBool B <=Int 0
  // int-pow-negative's pick at |A| > 1 and at A = 0: kk:t202-int-pow-negative#no-value.
  rule [t202-pow-negative-no-value]: powNeg(A, _) => h2NoneDecided requires absInt(A) =/=Int 1
  //
  // kk:t208-int-powmod-negative, parameter int-powmod-negative, policy stated-value-else-none,
  // picks integer-power and no-value, by int-pow-negative's pick at the same A and B. Every
  // reading keeps A ^%Int B C equal in value to (A ^Int B) %Int C (t208 (1)), and at C not 0 that
  // is the t-division remainder where the power has a value and nothing where it has none (t208
  // (2)): so powmodNeg reads powNeg's answer at A and B. The alternatives: rest (t208-rest-taken:
  // both rules answer h2Rest, the application A ^%Int B C a residual, which in each
  // interpretation is (A ^Int B) %Int C there or nothing); integer-power
  // (t208-integer-power-taken: where the power states no value, integer-power states nothing, so
  // that rule answers h2Rest); no-value (t208-no-value-taken: no value where the power is stated
  // too).
  // int-powmod-negative's pick where the power V is stated (|A| = 1):
  // kk:t208-int-powmod-negative#integer-power, its remainder by C.
  rule [t208-powmod-negative-integer-power]: powmodNeg(h2Val(V), C) => h2Val(V %Int C)
  // int-powmod-negative's pick where the power has no value (|A| > 1, A = 0):
  // kk:t208-int-powmod-negative#no-value, a decided no value as t202's is (h2NoneDecided; H2NONE).
  // Alternative: t208-decided-no-value-unsorted-taken (h2None, empty against a written one value).
  rule [t208-powmod-negative-no-value]: powmodNeg(h2NoneDecided, _) => h2NoneDecided
  // Another answer of powNeg, h2Rest under a t202 mutation, is carried as it is: the residual is
  // then the application A ^%Int B C, which in each interpretation is (A ^Int B) %Int C or nothing.
  rule powmodNeg(D, _) => D [owise]

  // The value: the host operation at h2In alone (domains.md's prose and the entries' statements):
  // /Int and %Int by t-division, divInt and modInt by Euclidean division (t31); >>Int the arithmetic
  // right shift and <<Int the left shift, log2Int the index of the highest bit set (t200);
  // bitRangeInt and signExtendBitRangeInt the bits read unsigned and signed (t201); ^Int the power.
  // h2None is no value, h2Open its ticket, h2Val the value a decided default states.
  // h2Rest is a point the registry decides rest (KDSTRLAG): the text fixes no value and no absence
  // there, each interpretation gives the application its own value or none, and what holds under
  // every interpretation is the application itself, unevaluated: a residual of unknown definedness,
  // as [t13-rest] leaves an application no equation covers (section 7). hRest carries that to
  // hookApp, which alone holds the symbol and the values (hookRestBy, section 9). h2From(J, D) is
  // the answer D read at the index J in place of the third argument's (a value that moves the
  // index, as [t184-find-negative-from-start] does: the host is then asked at J, inside its domain).
  // h2NoneStated is no value as h2None is, at a point where the text itself states the absence, a
  // settled entry's and no registry row's: kk:t174-chr-off-range's. hNoValueStated carries it to
  // hookApp, silentAt and mintParamAt, which alone know whether a sentence of the text states the
  // symbol's one value there (hookNoValueIn, section 9). h2NoneDecided is no value at a point the text
  // leaves open and a registry row decides by a reading that gives no value: kk:t802-string-surrogate-
  // characters's row string-surrogate-code-points at chrChar (rule t712-chrchar-surrogate-no-value).
  // hNoValueDecided carries it the same way; where something states the symbol's one value, the
  // decided reading and that one value leave the text no model under the default assignment, named by
  // the entry that supplies the one value (REACH; hookNoValueDecBy, section 9). Every other h2None keeps
  // hNoValue. CHRREC marked t174's two rules and t712's; H2NONE (a8's CHRREC ruling, 2026-12-01)
  // marks the INT predicates of this section: t31, t200, t201 and t203's C = 0 stated, t202's and
  // t208's no-value picks decided. The sites H2NONE sorted and left unmarked (STRING, BYTES, FLOAT,
  // MINT, JSON and the collections) are listed in its hand-back for a follow-up lane; JSON's
  // String2JSON at an invalid string is marked stated since KRULES (DEEPREVIEW K136).
  // TOTALFIX7 (a8 2026-12-04): h2Value is declared partial, not total, and that is its meaning: at h2In
  // it applies its hook's host operation, which has no value off the hook's domain (A /Int 0), and
  // nothing in h2Value's own arguments says the list is inside it. Its callers establish the domain:
  // every hookValue row writes h2Value(xDom(L), H, L), the predicate taken at the very list it
  // passes, and each predicate is built to answer h2In only inside the domain its entry rules (the
  // domains listed above, and each family's own; argued there by construction, not re-verified by
  // TOTALFIX7). So hookValue, declared total, is defined wherever it is called, and no ticket is owed
  // at h2Value; an [owise] cannot help, since an h2In row matches every list of its shape. bMIntAt is
  // the one caller that passes an HDom it did not take at the list: its owise passes any HDom but
  // h2In (whose answer is bMIntCall's), and h2Value is defined by its own rules at each of those but
  // h2From(J, h2In), which re-enters an h2In row at a list no predicate took. Only findDom builds
  // h2From (STRING.find), and bIntDom never answers it, but that is a caller's argument: bMIntAt's
  // partiality at h2From was real, and H2DOM (a8 2026-12-04, ruling 3) tickets it there
  // (bMIntAt's h2From rule, unsupported:unbuilt), so bMIntAt passes h2Value no h2From.
  rule h2Value(h2In, "INT.pow", ListItem(hInt(A)) ListItem(hInt(B))) => hInt(A ^Int B)
  // t203's statement: A ^%Int B C is (A ^Int B) %Int C, the host's INT.powmod (HOOK-PLAN: the library's
  // arithmetic is the host's). Before HOOKS4 kore.k composed the power and the remainder, which asks the
  // host for A ^Int B itself, past its box at a huge B (R2C-01 route A: 2 ^Int 2^64, a ten-minute
  // timeout); the host's powmod reduces by C at each step, so its result is below |C| (control c7718).
  rule h2Value(h2In, "INT.powmod", ListItem(hInt(A)) ListItem(hInt(B)) ListItem(hInt(C))) => hInt(A ^%Int B C)
  rule h2Value(h2In, "INT.tdiv", ListItem(hInt(A)) ListItem(hInt(B))) => hInt(A /Int B)
  rule h2Value(h2In, "INT.tmod", ListItem(hInt(A)) ListItem(hInt(B))) => hInt(A %Int B)
  rule h2Value(h2In, "INT.ediv", ListItem(hInt(A)) ListItem(hInt(B))) => hInt(A divInt B)
  rule h2Value(h2In, "INT.emod", ListItem(hInt(A)) ListItem(hInt(B))) => hInt(A modInt B)
  rule h2Value(h2In, "INT.shr", ListItem(hInt(A)) ListItem(hInt(N))) => hInt(A >>Int N)
  rule h2Value(h2In, "INT.shl", ListItem(hInt(A)) ListItem(hInt(N))) => hInt(A <<Int N)
  rule h2Value(h2In, "INT.log2", ListItem(hInt(X))) => hInt(log2Int(X))
  rule h2Value(h2In, "INT.bitRange", ListItem(hInt(I)) ListItem(hInt(IDX)) ListItem(hInt(LEN))) => hInt(bitRangeInt(I, IDX, LEN))
  rule h2Value(h2In, "INT.signExtendBitRange", ListItem(hInt(I)) ListItem(hInt(IDX)) ListItem(hInt(LEN))) => hInt(signExtendBitRangeInt(I, IDX, LEN))
  rule h2Value(h2None, _, _) => hNoValue
  rule h2Value(h2NoneStated, _, _) => hNoValueStated
  rule h2Value(h2NoneDecided, _, _) => hNoValueDecided
  rule h2Value(h2Open(T), _, _) => hTicket(T)
  // A point past the host's work allowance (hostIntBits; OBLIGATIONS T2) that its predicate has put
  // inside the domain: the entry states the value and names it (2 ^Int 100000000 at c7716), so the
  // application denotes exactly that one element in every model, but building it is past the bound.
  // A bound limits computing a datum, not stating an end (a8's r16 ruling N3-debt, reading (d)): the
  // application held as written denotes its value (kk:t06-final-configuration (1); SCHEMA 2.3), so
  // hookApp writes it (encodeH below, as at an unnamed value), and the head's one value is read from
  // this answer (hookPastAt, kore-collections.k, rule hook-past-one-value). It is no unnamed value
  // (isUnnHVal false): the text names the datum, so no reader that rests on "no sentence names it"
  // takes it. A reader that turns on the datum answers the host-size ticket: a match against a
  // literal (unnClassMatch, below) and a hook that takes it as an argument (pastRds, at unnArgs),
  // except BYTES.concat and BYTES.length, whose values are stated without it (pastIn, below).
  rule h2Value(h2Past, _, _) => hPast
  rule h2Value(h2Val(V), _, _) => hInt(V)
  rule h2Value(h2Rest, _, _) => hRest
  rule h2Value(h2From(J, D), H, ListItem(A) ListItem(B) ListItem(hInt(_))) => h2Value(D, H, ListItem(A) ListItem(B) ListItem(hInt(J)))
  rule h2Value(_, _, _) => hNone [owise]
  // encodeH's other cases (section 11): no value is the empty value; a ticket stops the evaluation;
  // rest is hookApp's marker, which hookRestBy turns into the residual.
  rule encodeH(_, hNoValue) => vals(.List)
  rule encodeH(_, hNoValueStated) => evHookNoValueStated   // hookApp's marker, which hookNoValueIn reads (section 9)
  rule encodeH(_, hNoValueDecided) => evHookNoValueDecided // the same
  rule encodeH(_, hTicket(T)) => evStop(unsupported(T))
  rule encodeH(_, hRest) => evHookRest
  rule encodeH(_, hPast) => evHookUnnamed   // the application written as written (hookRestBy); its one value is hookPastAt's

  // The tickets of the two points while their readings could not all be run (native/TICKETS.toml).
  // Since KDEFAULTS no rule of kore.k as written produces either, and since INTB2 no mutation does:
  // the "-taken" mutations of rest (and of integer-power where it states nothing) answer h2Rest,
  // the reading's own meaning (powNeg, powmodNeg). The functions stay, total, for the rows.
  rule ticketPowNeg()    => "unsupported:pow-neg"
  rule ticketPowmodNeg() => "unsupported:powmod-neg"

  // ---------------------------------------------------------------- H3: KEQUAL and left-side literals
  //
  // native/HOOK-PLAN.md section 4 (a), (b) ("==K and apartness") and (e), slice H3.
  //
  // Left sides. A rule's left side, and an equation's argument pattern (written as an argument, or as
  // the pattern of an \in conjunct that binds), may hold a \dv of a sort declared with the sort hook
  // INT.Int or BOOL.Bool (ctorTerm's other forms, section 2, through dvTerm; lhsGate, section 10,
  // through dvLhsGate). It is matched as a value is (match, section 4; dvMatch, above), by
  // kk:t405-hook-attribute [ruling.kore] (3)'s literal sentences: two literals of one value are one
  // element, so \dv{S}("07") matches \dv{S}("7"), and literals of different values are apart. A left
  // side is not evaluated, so its \dv keeps the spelling the text writes; the value it meets is in its
  // one spelling (ev), and dvMatch decides by value, not by spelling. A \dv of another sort in a left
  // side stays unsupported (ticketDvLhs). A \dv is read by its decoded text (litOf, STRSLICE); one with
  // no literal has no stated fact, and a match that needs one answers as dvMatch does (unsupported:unstated-fact).
  //
  // KEQUAL.eq and KEQUAL.ne (kk:t32-keq-ite): at arguments A and B that each denote one element,
  // A ==K B is true where they denote the same element and false where they denote different ones,
  // and A =/=K B is notBool (A ==K B); neither has a value where an argument has none
  // (kk:t30-hooks-strict; hookApp's argNone, section 9). Which elements the arguments denote is read
  // only from the facts the matcher reads (section 3, dvMatch), never from the arguments' spelling:
  // first the one-value facts that each denotes one element (valuesIn), then match(A, B), a ground
  // term against a ground term:
  //   matched: every element of B is in A, and each is one element, so they are one: true;
  //   apart: no element of B is in A, so the two elements differ: false. The apart facts are the
  //     literals of different values (t405 (3), dvMatch), the written constructor facts (section 3),
  //     and a symbol's written one-way fact above an apart argument;
  //   undecided(Ans): no fact decides, and the answer is the matcher's missing-fact answer, Ans.
  // A host ==K of the two patterns is never the meaning. kk:t231-generated-symbol-definition (2)(b)'s
  // apart fact, one-item K sequences at a projected sort, is not read: it is kseq's one-way fact in
  // its first argument at the tail dotk alone, a form the matcher's facts (one way in every argument)
  // do not hold, so a verdict that needs it gets the missing-fact answer.
  // The signature, t405 [ruling.kore] (2)'s test as it names the sorts today: each argument sort is
  // SortK{}, by the whole name, since K's text states ==K and =/=K at K (domains.md:2325-2326), and
  // the result sort is declared with BOOL.Bool's sort hook. The sort hooks K.K and K.KItem add no
  // sentence there, and the test reads SortK{} by its whole name, whatever its attributes
  // (kk:t453-k-kitem-sort-hooks, settling G2); a sort of another name with those hooks is not ruled
  // (t453 (4)). KEQUAL.ite, sort-parametric, is read per instance (KEQSLICE, section 16; G14).

  // H3: the KEQUAL rows of the table (hookSig and hookValue, section 11). A sort told by its whole
  // name is sortNamed(N), beside the sort hooks the other rows list.
  rule hookSig("KEQUAL.eq") => hsig(ListItem(sortNamed(#token("SortK", "KoreId"))) ListItem(sortNamed(#token("SortK", "KoreId"))), "BOOL.Bool")
  rule hookSig("KEQUAL.ne") => hsig(ListItem(sortNamed(#token("SortK", "KoreId"))) ListItem(sortNamed(#token("SortK", "KoreId"))), "BOOL.Bool")
  rule sortsAre(At, `kore'Sorts`(S:KoreSort, Ss:KoreSorts), ListItem(sortNamed(N:KoreId)) Ds)
    => S ==K `kore'Sort'App`(N, .KoreSorts) andBool sortsAre(At, Ss, Ds)
  rule hookValue("KEQUAL.eq", ListItem(hEqK(B))) => hBool(B)
  rule hookValue("KEQUAL.ne", ListItem(hEqK(B))) => hBool(notBool B)

  // The arguments of a hook, read (hookApp, section 9): a KEQUAL hook's by the matcher's facts
  // (keqArgs), any other's as argsOf reads them.
  rule isKequal(H) => H ==String "KEQUAL.eq" orBool H ==String "KEQUAL.ne"
  rule hookArgs(facts(Fu, Di, In, At, Sy), H, Vs:KorePatterns) => getArgs(H, At, Sy, Vs, addArgs(H, facts(Fu, Di, In, At, Sy), Vs, pastIn(H, facts(Fu, Di, In, At, Sy), Vs, unnArgs(facts(Fu, Di, In, At, Sy), Vs, unnReads(facts(Fu, Di, In, At, Sy), H, Vs, argsOf(At, Sy, Vs)))))) requires notBool isKequal(H) andBool notBool undescribedHook(H) andBool notBool worldHook(H) andBool notBool unitHook(H) andBool notBool jsonHook(H) andBool notBool printHook(H) andBool notBool logStrHook(H) andBool notBool s2jHook(H)
  rule hookArgs(Fa, H, Vs:KorePatterns) => keqArgs(Fa, Vs) requires isKequal(H) andBool notBool undescribedHook(H) andBool notBool worldHook(H) andBool notBool unitHook(H)
  rule hookArgs(Fa, H, Vs:KorePatterns) => undArgs(valuesInAll(Fa, Vs)) requires undescribedHook(H)   // HOOK-UNDESCRIBED, below
  rule hookArgs(Fa, H, Vs:KorePatterns) => worldArgs(valuesInAll(Fa, Vs)) requires worldHook(H) andBool notBool undescribedHook(H)   // KKWORLD, below
  rule hookArgs(Fa, H, Vs:KorePatterns) => unitArgs(valuesInAll(Fa, Vs)) requires unitHook(H) andBool notBool isKequal(H) andBool notBool undescribedHook(H) andBool notBool worldHook(H)   // IOUNIT, below
  rule hookArgs(Fa, H, Vs:KorePatterns) => jsonArgs(Fa, Vs) requires jsonHook(H) andBool notBool isKequal(H) andBool notBool undescribedHook(H) andBool notBool worldHook(H) andBool notBool unitHook(H)   // JSONK, below
  rule hookArgs(Fa, H, Vs:KorePatterns) => printArgs(valuesInAll(Fa, Vs)) requires printHook(H) andBool notBool isKequal(H) andBool notBool undescribedHook(H) andBool notBool worldHook(H) andBool notBool unitHook(H) andBool notBool jsonHook(H)   // PRINTKORE, below
  rule hookArgs(Fa, H, Vs:KorePatterns) => logStrArgs(valuesInAll(Fa, Vs)) requires logStrHook(H) andBool notBool isKequal(H) andBool notBool undescribedHook(H) andBool notBool worldHook(H) andBool notBool unitHook(H) andBool notBool jsonHook(H) andBool notBool printHook(H)   // LOGSTRING, section 11
  rule hookArgs(Fa, H, Vs:KorePatterns) => s2jArgs(Fa, Vs) requires s2jHook(H) andBool notBool isKequal(H) andBool notBool undescribedHook(H) andBool notBool worldHook(H) andBool notBool unitHook(H) andBool notBool jsonHook(H) andBool notBool printHook(H) andBool notBool logStrHook(H)   // JSONS2J, section 11
  // The arguments of the hooked symbol F, its hook H, at every caller (hookApp, headHValAt,
  // hookUnnamedAt, silentAt, mintParamAt, printHeadAt): hookArgs reads them by H alone, except for
  // FFI.free, whose answer turns on F's declaration (section 11, KKWORLD, freeSig: the argument sort,
  // the result sort and the arity), so F is passed to the one place that reads it; and for a world
  // hook whose values K's text states, whose declared result sort is read (worldOff, section 11,
  // KKWORLD: a result sort that holds none of those values).
  rule hookArgsOf(facts(Fu, Di, In, At, Sy), F:KoreSymbolId, H, Vs:KorePatterns) => hookArgs(facts(Fu, Di, In, At, Sy), H, Vs)
    requires ((worldClass(H) =/=K wFree andBool notBool worldOff(Fu, At, Sy, H, F)) orBool notBool F in_keys(Sy))
             andBool notBool (ratForeignHook(H) andThenBool ratForeignRead(Sy, At, F))
  // RAT.add, RAT.mul and RAT.div at two arguments of sorts that are not the library's (section 11,
  // ratForeignSym, with the written pairs known: ratForeignRead): F's declaration is read.
  rule hookArgsOf(facts(Fu, Di, In, At, Sy), F:KoreSymbolId, H, Vs:KorePatterns) => ratForeignArgs(valuesInAll(facts(Fu, Di, In, At, Sy), Vs))
    requires ratForeignHook(H) andThenBool ratForeignRead(Sy, At, F)
  rule hookArgsOf(facts(Fu, Di, In, At, Sy), F:KoreSymbolId, H, Vs:KorePatterns)
    => worldOffArgs(valuesInAll(facts(Fu, Di, In, At, Sy), Vs))
    requires worldClass(H) =/=K wFree andBool F in_keys(Sy) andBool worldOff(Fu, At, Sy, H, F)
  rule hookArgsOf(facts(Fu, Di, In, At, Sy), F:KoreSymbolId, H, Vs:KorePatterns)
    => declHArgs(Sy:Map [ F ] orDefault F, freeArgs(facts(Fu, Di, In, At, Sy), freeSig(Fu, Sy, Sy:Map [ F ] orDefault F), Vs))
    requires worldClass(H) ==K wFree andBool F in_keys(Sy)
  // The arguments read at a symbol map entry read as a KItem (CASTS1): as read where the entry is a
  // SymDecl, the invariant ticket otherwise (k-rust-a8's ruling 1 of 2026-12-04; no text reaches it).
  rule declHArgs(_:SymDecl, H:HArgs) => H
  rule declHArgs(_, _) => hargsStop(unsupported(ticketOffSort())) [owise]
  // At two arguments that hold kk:t764-array-sort's pair at one place (t764Held, section 4), the
  // matcher's undecided answer at the pair under rest (rule t764-rest-pair-open) is read as at an
  // unnamed value: ==K's application is one Bool, which no sentence names there, and it stays applied.
  // The matcher reads the state's predicates (condMatch, section 5b: under a split on whether the two
  // arguments' undecided pair meets, true or false); where the facts leave the verdict to the
  // missing apart fact of a nameable pair (meetAskOf), ==K's value is that fact's, and the
  // evaluation asks it (hargsAsk, rule [t423-meet-keq-ask]; kk:t423-unstated-fact-conditional-end
  // (5), (6)(ii); c59), where before UNSTG4 it answered the fact's ticket.
  rule keqArgs(Fa, `kore'Patterns`(A:KorePattern, `kore'Patterns`(B:KorePattern, .KorePatterns)))
    => keqAskBy(meetAskOf(Fa, A, B), keqUnnBy(unnHeld(Fa, A) orBool unnHeld(Fa, B) orBool t764Held(Fa, A, B), worse(valuesIn(Fa, A), valuesIn(Fa, B)), condMatch(Fa, A, B)))
  rule [t423-meet-keq-ask]: keqAskBy(ask(P:Param), hargsStop(unsupported(T:String))) => hargsAsk(P) requires T ==String ticketUnstated()
  rule keqAskBy(_, H) => H [owise]
  rule hookBy(true, _, _, hargsAsk(P:Param)) => evNeeds(P, .List)
  rule keqArgs(_, _) => hargsStop(unsupported(ticketUnbuilt())) [owise]   // two arguments, by the signature: none reaches it
  rule keqBy(noWhy, matched(_)) => hargs(ListItem(hEqK(true)))
  rule keqBy(noWhy, apart) => hargs(ListItem(hEqK(false)))
  rule keqBy(why(A:Answer), matched(_)) => hargsStop(A)
  rule keqBy(why(A:Answer), apart) => hargsStop(A)
  rule keqBy(noWhy, matchedAll(_)) => hargs(ListItem(hEqK(true)))   // two values have no alternatives (collPat): none reaches these two
  rule keqBy(why(A:Answer), matchedAll(_)) => hargsStop(A)
  rule keqBy(W, undecided(A:Answer)) => hargsStop(whyAnswer(worse(W, why(A))))
  rule hookBy(true, _, _, hargsStop(A:Answer)) => evStop(A)

  // An application at an unnamed value (KDUNNAMED; k-rust-a8's ruling of 2026-11-29 on the NaN
  // slice). An unnamed value is the application itself of a hook whose value at its arguments the
  // text states as one element and names no datum of (hUnnamed: a decided row's value some, as
  // t143-nan-sign-after-negation-rest gives --Float at a NaN literal, or kk:t296-total-silent-hook's
  // value, as t296-range-sign-unnamed gives signFloat at a past-range literal). It is read as such
  // where hookUnnamedAt (section 12, "the decided row's one value") reads its head's one value from
  // that same answer, never from its spelling (unnamedArg). A residual of unknown definedness (rest,
  // t13-rest) is no unnamed value: its head's value is no hUnnamed, so it keeps argTicket below and
  // the arguments of sections 8 and 12 (residsKeptWhy, keptOf: every H1 hook but KEQUAL needs \dv
  // arguments or unnamed values, one element each, and a residual is neither) stand unchanged.
  //   A hook F at arguments each a literal of its domain or an unnamed value, one at least unnamed
  // (hargsUnnamed): t296's reasoning applied to F's own application. Where F's one value is stated
  // (oneValueWhy, the functional axiom kompile writes for a symbol declared total; t296 (1)), F at
  // these arguments denotes exactly one element; which one depends on the unnamed argument's datum,
  // which no sentence names, so where F's value is not the same at every datum the argument may be,
  // no sentence names it either (t296 (5) rules only where none does), and the value is the unnamed
  // application F(Vs) itself (unnValue: hUnnamed, which hookApp writes and headGuard reads as one
  // element). Where F's one value is not stated (unnTotal: no functional axiom), nothing is ruled
  // and F keeps its ticket. The hooks read so (unnamedThrough) are those whose value differs between
  // the data an unnamed argument kore.k builds may be: FLOAT.sign (no unnamed Float's sign is
  // stated: neg-nan's NaN, t143's zero of either sign, t90's past-range datum, t145's datum of
  // either format), and FLOAT.neg and BOOL.not, one-to-one in their one argument; and INT.add at
  // exactly one unnamed argument (KDHOURS2, below: rule t296-add-one-unnamed). Any other hook
  // keeps argTicket: there a sentence may name the value at an unnamed argument whatever its datum
  // (FLOAT.precision and exponentBits read the format alone, which neg-nan states; isNaN is true at
  // neg-nan's NaN and false at t143's zero; a comparison is false at a NaN, t144 (2); absFloat of
  // either zero is the positive zero, abs-zero; andBool at false, orBool at true), and kore.k does not
  // read which unnamed argument it is, except where section 15 reads it back (unnReads: the
  // comparisons at hZeroAny and hNaNAny, isNaN at hNaNAny, rule t141-isnan-unnamed-nan-true).
  //   ==K (and =/=K) at two arguments of one value each (valuesIn) whose match the matcher's facts
  // leave undecided, where an unnamed value is held in either (unnHeld: an H1 hook's, read by
  // hookUnnamedAt, or ch(M) at a range map of two or more keys, read by rmChUnnamed): KEQUAL.eq is a function
  // declared total (domains.md:2325), so its application is one element, true or false; the facts
  // decide neither, and the unnamed value's datum, which no sentence names, is what an equality of
  // it would need. The value is the unnamed application of ==K (rule t296-keq-unnamed). It is read
  // only where the matcher's undecided answer is one an unnamed value gives (unnLeafAnswer: ticketDvMatch
  // against a \dv, silentAnswer against another head, unnamedApart); any other answer (an open point,
  // a missing fact) stands, as where ==K's one value is not stated (unnTotal: the matcher's answer).
  // Where a sentence decides the equality through which data an unnamed value may be (neg-nan's NaN
  // against a number, false), the matcher reads that class against a Float literal (unnClassMatch,
  // beside dvMatch, lane UNNAMEDDATA) and the match is decided (apart), so ==K is read by keqBy; against
  // anything else no class is read and the answer is the unnamed application, a weaker end
  // (unsupported:unnamed-data). A match the facts decide (matched, apart) is read as before (keqBy).
  // A hook applied to a value held past the host's allowance (hPast), before any unnamed reading (the
  // held value is not one): hargsPastArg, which the hook's own reader takes (pastIn, below).
  // Each argument is read once (pastRds), and its reading is passed to the hook's own reader
  // (pastIn) and, through a held application's own reading, to the head above it: an argument held
  // past the bound is read by one hookArgsOf at its own head (pastRdAt), so one level's reading of a
  // nesting of depth d costs d readings, not 2^d (PRE-HS2-01 of the review r16/pre-hostsize2). The
  // engine reads each level in turn, so the whole nesting costs about d^2; a node budget bounds it
  // (rule bytes-concat-past-budget, below).
  rule unnArgs(Fa, Vs:KorePatterns, hargsNoDv) => unnArgsBy(Fa, Vs, pastRds(Fa, Vs))
  rule unnArgsBy(Fa, Vs:KorePatterns, Rs:List)
    => #if pastAny(Rs) #then hargsPastArg(Rs) #else #if unnAll(Fa, Vs) #then hargsUnnamed #else hargsNoDv #fi #fi
  rule pastRds(_, .KorePatterns) => .List
  rule pastRds(Fa, `kore'Patterns`(V:KorePattern, Vs:KorePatterns)) => ListItem(pastRd(Fa, V)) pastRds(Fa, Vs)
  // An H1 application G(Ps) is held past the bound exactly where pastHead says (kore-collections.k): G's
  // hook one pastHook names, h1Sym, and hookPastBy at hookArgsOf's reading of Ps (pastHead's LIST.make
  // rule speaks of a list, which no H1 hook here takes, so pastRd does not read it). That one reading
  // also gives the held value's Bytes length (pastLenBy), so neither is read twice.
  rule pastRd(facts(Fu, Di, In, At, Sy), `kore'App`(G:KoreSymbolId, .KoreSorts, Ps:KorePatterns))
    => pastRdAt(h1Sym(Sy, At, G), facts(Fu, Di, In, At, Sy), G, Ps)
    requires pastHook(hookOf(At, G))
  rule pastRd(_, _) => prNone [owise]
  rule pastRdAt(true, facts(Fu, Di, In, At, Sy), G:KoreSymbolId, Ps:KorePatterns)
    => pastRdBy(hookOf(At, G), hookArgsOf(facts(Fu, Di, In, At, Sy), G, hookOf(At, G), Ps))
  rule pastRdAt(false, _, _, _) => prNone
  rule pastRdBy(H, A:HArgs) => #if hookPastBy(H, A) #then prHeld(pastLenBy(H, A)) #else prNone #fi
  rule pastAny(.List) => false
  rule pastAny(ListItem(prHeld(_)) _:List) => true
  rule pastAny(ListItem(_) Rs:List) => pastAny(Rs) [owise]
  // A hook at a held argument (a8's r16 ruling N3-debt: a host bound excuses a ticket only where the
  // run needs the datum to continue). Two hooks' values are stated without the held datum:
  // - BYTES.concat, each argument a Bytes literal or a held value (pastOk): by
  //   kk:t720-bytes-empty-length-concat-reverse the concatenation is one sequence at least as long as
  //   each operand, so it is itself past the bound, a point of concat's (total) domain the entry
  //   names: held as written, hPast (rule bytes-concat-past-held), and the head's one value reads it
  //   (pastHook names BYTES.concat; hookPastBy at hargsPastCat). Its reading carries its length.
  // - BYTES.length, its argument's length read without its bytes (pastLens): t720 (3) counts a
  //   concatenation's length as the sum of its operands', t180 (1) gives Int2Bytes(N, _, _) N bytes,
  //   and t181's fewest pad, held only where it grows (padSize), N bytes (rule bytes-length-past-read).
  // Any other hook, or a length not so read, reads the datum: the host-size ticket. Both read the
  // readings unnArgs took (hargsPastArg(Rs)), each argument's once, and name pastLens once.
  rule [bytes-concat-past-held]: pastIn(H, Fa, Vs:KorePatterns, hargsPastArg(Rs:List)) => pastCatOut(pastLens(Fa, Vs, Rs))
    requires H ==String "BYTES.concat"
  // A node budget on the held reading (a T2 bound; a8's ruling on HOSTSIZE round 3, 2026-12-14). The
  // engine evaluates a nesting of held concatenations level by level, and each level's hookArgsOf
  // re-reads the held subtree below it, so a nesting of n pattern nodes costs about quadratically in n
  // (PRE-HS2-01's exponential cost made quadratic in round 3; about depth 40 would reach the poll
  // bound). Past pastBudget() nodes in its arguments a held concatenation is not read further: the
  // host-size ticket, as main gave at every depth. A ticket claims nothing of the end, so this is
  // sound; it changes no value inside the budget, and it is termination-only, so it has no mutation
  // row. The count is syntactic (pastNodes: every pattern node of Vs, stopping once past the
  // budget), so it costs at most pastBudget() + 1 steps and reads no hook. pastBudget() is chosen from
  // the measured cost of the costliest shape per node, a left-nested chain cat(.., "a") over a held
  // i2b (2d + 3 nodes at depth d): about 937 d^2 + 8000 d + 33000 polls (157k, 401k, 764k, 1247k at
  // depths 8, 16, 24, 32; a chain with a held i2b on both sides costs about 86 per node squared, this
  // chain about 234). Within 48 nodes that chain reaches depth 22 (47 nodes), measured at 723k polls
  // with this guard, about a third of the 2,007,000 bound; past it the ticket comes at depth 23 in
  // 423k, and deeper starts add only their parsing, as on main (c128: 714k).
  rule [bytes-concat-past-budget]: pastIn(H, _, Vs:KorePatterns, hargsPastArg(_)) => hargsStop(unsupported(ticketHostSize()))
    requires H ==String "BYTES.concat" andBool pastNodes(Vs, pastBudget()) <Int 0 [priority(40)]
  rule pastBudget() => 48
  rule pastNodes(_, B) => B requires B <Int 0 [priority(40)]
  rule pastNodes(.KorePatterns, B) => B
  rule pastNodes(`kore'Patterns`(`kore'App`(_:KoreSymbolId, _:KoreSorts, Ps:KorePatterns), Vs:KorePatterns), B)
    => pastNodes(Vs, pastNodes(Ps, B -Int 1))
  rule pastNodes(`kore'Patterns`(_:KorePattern, Vs:KorePatterns), B) => pastNodes(Vs, B -Int 1) [owise]
  rule pastCatOut(L) => #if L >=Int -1 #then hargsPastCat(L) #else hargsStop(unsupported(ticketHostSize())) #fi
  rule [bytes-length-past-read]: pastIn(H, Fa, Vs:KorePatterns, hargsPastArg(Rs:List)) => pastLenOut(pastLens(Fa, Vs, Rs))
    requires H ==String "BYTES.length"
  rule pastLenOut(L) => #if L >=Int 0 #then hargsPastVal(hInt(L)) #else hargsStop(unsupported(ticketHostSize())) #fi
  rule pastIn(H, _, _, hargsPastArg(_)) => hargsStop(unsupported(ticketHostSize()))
    requires H =/=String "BYTES.concat" andBool H =/=String "BYTES.length"
  rule pastIn(_, _, _, A) => A [owise]
  rule hookBy(true, _, R:KoreSort, hargsPastVal(V)) => encodeH(R, V)
  rule hookBy(true, _, R:KoreSort, hargsPastCat(_)) => encodeH(R, hPast)
  // The arguments' summed length from their readings: a held one's own (prHeld), a Bytes literal's
  // its byte count; -1 where a held length is not read, -2 where an argument is neither (the ticket).
  rule pastLens(_, .KorePatterns, _) => 0
  rule pastLens(Fa, `kore'Patterns`(_:KorePattern, Vs:KorePatterns), ListItem(prHeld(N)) Rs:List) => pastSum(N, pastLens(Fa, Vs, Rs))
  rule pastLens(facts(Fu, Di, In, At, Sy), `kore'Patterns`(V:KorePattern, Vs:KorePatterns), ListItem(prNone) Rs:List)
    => pastSum(bytesLitLen(argsOf(At, Sy, `kore'Patterns`(V, .KorePatterns))), pastLens(facts(Fu, Di, In, At, Sy), Vs, Rs))
  rule pastLens(_, _, _) => -2 [owise]
  rule pastSum(A, B) => #if A <Int -1 orBool B <Int -1 #then -2 #else #if A <Int 0 orBool B <Int 0 #then -1 #else A +Int B #fi #fi
  rule pastLenBy(H, hargs(ListItem(hInt(N)) _:List)) => N requires H ==String "BYTES.int2bytes"
  rule pastLenBy(H, hargs(ListItem(hBytes(_)) ListItem(hInt(N)) _:List)) => N requires H ==String "BYTES.padLeft" orBool H ==String "BYTES.padRight"
  rule pastLenBy(_, hargsPastCat(N)) => N
  rule pastLenBy(_, _) => -1 [owise]
  rule bytesLitLen(hargs(ListItem(hBytes(X)))) => lengthBytes(X)
  rule bytesLitLen(_) => -2 [owise]
  rule unnArgs(_, _, A) => A [owise]
  rule unnAll(_, .KorePatterns) => true
  rule unnAll(Fa, `kore'Patterns`(V:KorePattern, Vs:KorePatterns)) => unnOne(Fa, V) andBool unnAll(Fa, Vs)
  rule unnOne(facts(Fu, Di, In, At, Sy), V:KorePattern)
    => unnamedArg(facts(Fu, Di, In, At, Sy), V) orBool hargsRead(argsOf(At, Sy, `kore'Patterns`(V, .KorePatterns)))
  rule hargsRead(hargs(_)) => true
  rule hargsRead(_) => false [owise]
  rule unnamedArg(facts(Fu, Di, In, At, Sy), `kore'App`(G:KoreSymbolId, .KoreSorts, Ps:KorePatterns))
    => hookUnnamedAt(h1Sym(Sy, At, G), facts(Fu, Di, In, At, Sy), G, Ps)
  rule unnamedArg(_, _) => false [owise]
  rule unnHeld(Fa, P:KorePattern) => unnamedArg(Fa, P) orBool rmChUnnamed(Fa, P) orBool unnHeldIn(Fa, P)
  //   A second unnamed value unnHeld reads (lane CHOICEEQ2): ch(M), ch hooked RANGEMAP.choice at the
  // library's signature (rmChHead), where ch's value at M is the unnamed application itself. Under
  // kk:t469-rangemap-element-choice-writings's decided choice-key and kk:t716-rangemap-choice-which-key's
  // decided rest, at a range map binding two or more keys ch(M) is one key M binds in each
  // interpretation, the same at every occurrence of M, and no sentence names which (t716 (2), (7)):
  // one element the text names none of, the value [t716-choice-rest] gives (marker evRangeUnnamed,
  // which rmOn turns into unnamedValue). ==K of it against a key M binds is then true in the
  // interpretations that choose that key and false in the others, and KEQUAL.eq is a function declared
  // total, so the application is one Bool no sentence names: kk:t296-total-silent-hook's unnamed value,
  // the unnamed application of ==K (rule t296-keq-unnamed), through keqUnnBy's existing path. The fact
  // is read from rmChoiceBy's own answer at M (M read as t716-choice-one-value reads it, rmShown, the
  // facts alone), never from ch's name or a second statement of the key count, so a mutation of that
  // answer (another key, a range, no value) changes this fact at once, as hookUnnamedAt's fact follows
  // hookValue's. Where ch(M) is not unnamed (.RangeMap, one key, M not shown) it is false and the
  // matcher's answer stands (keqBy).
  rule rmChUnnamed(Fa, P:KorePattern) => rmChUnnamedBy(rmChHead(Fa, P), Fa, P)
  rule rmChUnnamedBy(false, _, _) => false
  rule [t716-choice-keq-unnamed]: rmChUnnamedBy(true, Fa, `kore'App`(_:KoreSymbolId, _:KoreSorts, `kore'Patterns`(M:KorePattern, .KorePatterns)))
    => rmChoiceBy(rmFactsCx(Fa), rmShown(noWhy, Fa, M)) ==K evRangeUnnamed
  rule rmChUnnamedBy(_, _, _) => false [owise]   // rmChHead holds of a one-argument application only: none reaches it
  rule unnHeldIn(Fa, `kore'App`(_:KoreSymbolId, _:KoreSorts, Ps:KorePatterns)) => unnHeldAll(Fa, Ps)
  rule unnHeldIn(_, _) => false [owise]
  rule unnHeldAll(_, .KorePatterns) => false
  rule unnHeldAll(Fa, `kore'Patterns`(P:KorePattern, Ps:KorePatterns)) => unnHeld(Fa, P) orBool unnHeldAll(Fa, Ps)
  rule unnTotal(false, hargsUnnamed) => hargsNoDv
  rule unnTotal(false, hargsUnnKeq(A:Answer)) => hargsStop(A)   // ==K's one value not stated: the matcher's answer, as keqBy gives it
  rule unnTotal(true, hargsUnnKeq(_)) => hargsUnnamed
  rule unnTotal(_, A) => A [owise]
  rule unnamedThrough(H) => H ==String "FLOAT.sign" orBool H ==String "FLOAT.neg" orBool H ==String "BOOL.not" orBool isKequal(H)
  rule hookBy(true, H, R:KoreSort, hargsUnnamed) => encodeH(R, unnValue(H))
  rule [t296-hook-arg-unnamed]: unnValue(H) => hUnnamed requires unnamedThrough(H) andBool notBool isKequal(H)
  rule [t296-keq-unnamed]: unnValue(H) => hUnnamed requires isKequal(H)
  rule unnValue(H) => hTicket(argTicket(H)) requires notBool unnamedThrough(H) andBool H =/=String "INT.add"
  //   INT.add at an unnamed argument (KDHOURS2, k-rust-a8's rulings of 2026-11-30 on
  // unsupported:add-arg). Two kinds of unnamed Int argument are read, on INT.add's path only
  // (addArgs, after unnArgs; every other hook's arguments are read as before):
  //   (a) a constructor c() at a sort hooked INT.Int (intCtorUnn). The sort's carrier is the
  // integers (kk:t405-hook-attribute's D), and no junk ranges over the sort's generators, its domain
  // values among them (kk:t396-ctor-attribute-alone (13)), so c() denotes an integer, which no
  // sentence names. It is exactly one by kk:t400-ctor-functional's upper bound (t396 (5) routes the
  // count there): read through oneValueWhy, whose rule [t400-constructor-term-value-count] gives it
  // under the decided default one-value, so t400's at-least-one (mutation t400-at-least-one-taken)
  // takes the reading away and the ticket stands. A constructor that a sentence of the theory
  // mentions is not read (unmentionedSym, below; k-rust-a8's soundness ruling of 2026-11-30): a
  // sentence may name its value wherever it applies c, not only where c heads an equation's left
  // side. c(args) is not read: the rulings speak of c() (unsupported:add-arg stays there).
  //   (b) an unnamed value of an H1 hook (unnamedArg), as unnArgs reads it.
  // With exactly one argument unnamed and the other a literal, INT.add joins the hooks
  // unnamedThrough reads: x |-> x + n is injective, so a sentence naming the sum would name x, which
  // none does; the value is the unnamed application (rule t296-add-one-unnamed; kk:t296-total-silent-hook
  // (1), (3): INT.add's one value stated, unnTotal). With two unnamed arguments the sum is unnamed only
  // where no sentence of the text constrains it (a sentence c() + d() = 5 names it, and one that
  // applies no INT.add may too), which kore.k does not establish: unsupported:add-two-unnamed
  // (hargsUnnTwo), never the unnamed application.
  rule [t296-add-one-unnamed]: unnValue(H) => hUnnamed requires H ==String "INT.add"
  rule addArgs(H, Fa, Vs:KorePatterns, A) => #if addUnnAll(Fa, Vs) #then addCount(addUnnCount(Fa, Vs)) #else A #fi
    requires H ==String "INT.add" andBool (A ==K hargsUnnamed orBool A ==K hargsNoDv)
  rule addArgs(_, _, _, A) => A [owise]
  rule addUnnAll(_, .KorePatterns) => true
  rule addUnnAll(Fa, `kore'Patterns`(V:KorePattern, Vs:KorePatterns)) => addUnnOne(Fa, V) andBool addUnnAll(Fa, Vs)
  rule addUnnOne(facts(Fu, Di, In, At, Sy), V:KorePattern)
    => hargsRead(argsOf(At, Sy, `kore'Patterns`(V, .KorePatterns))) orBool unnamedArg(facts(Fu, Di, In, At, Sy), V) orBool intCtorUnn(facts(Fu, Di, In, At, Sy), V)
  rule addUnnCount(_, .KorePatterns) => 0
  rule addUnnCount(facts(Fu, Di, In, At, Sy), `kore'Patterns`(V:KorePattern, Vs:KorePatterns))
    => #if hargsRead(argsOf(At, Sy, `kore'Patterns`(V, .KorePatterns))) #then 0 #else 1 #fi +Int addUnnCount(facts(Fu, Di, In, At, Sy), Vs)
  rule addCount(N) => hargsUnnamed requires N ==Int 1
  rule [t296-add-two-unnamed-ticket]: addCount(N) => hargsUnnTwo requires N >=Int 2
  rule addCount(N) => hargsNoDv requires N <Int 1   // none reaches it: hargsUnnamed and hargsNoDv each hold a non-literal argument
  rule [t405-int-ctor-unnamed]: intCtorUnn(facts(Fu, Di, In, At, Sy), `kore'App`(G:KoreSymbolId, .KoreSorts, .KorePatterns))
    => ctorSelected(Sy, At, G) andBool domainSort(At, resultIn(Sy:Map [ G ] orDefault G), "INT.Int")
       andBool unmentionedSym(G) in Fu andBool oneValueWhy(facts(Fu, Di, In, At, Sy), G) ==K noWhy
    requires G in_keys(Sy)
  // resultIn's kitemSort() decides nothing here (CASTS2): ctorSelected, conjoined first, is false at
  // an entry that is no SymDecl (ctorDecl's [owise]), the answer at an absent key.
  rule intCtorUnn(_, _) => false [owise]
  //   "No sentence names c's value" (k-rust-a8's ruling of 2026-11-30, the soundness fix of
  // [t405-int-ctor-unnamed]): c() counts as unnamed only where no sentence of the theory mentions c,
  // apart from c's own declaration and its one-value sentence. Until then the test was equatedSym, c
  // heading an equation's left side (section 3, equatedOf), which misses a sentence that names c's
  // value with c elsewhere: \equals(5, c()) (c on the right side), \in(c(), 5) or an equation under a
  // premise that applies c (c inside a predicate), inj{N, M}(c()) = .. (c under an injection). Each
  // of those may fix which integer c() is, and then the sum is that integer plus n, a value the text
  // names, not the unnamed application. kore.k does not read what each such sentence says of c, so
  // where any sentence mentions c the reading is not taken and the ticket stands (the sound side).
  //   The test (mentionedOf, read once over the theory in ctxWith): every symbol that a
  // stated axiom applies anywhere in its pattern (symsIn: below every connective, quantifier,
  // predicate and injection), simplification axioms among them, is mentioned. Only c's own one-value
  // sentence is set aside: the symbols factOf reads a one-value fact of from the sentence (its
  // functional axiom \exists(V, \equals(V, c())), section 3), which states that c() is one element
  // and fixes no pattern that element equals (section 3, "the decided defaults", the criterion's
  // last paragraph); its arguments, distinct variables, apply nothing. The declaration is no axiom.
  //   What the theory is here: its stated axioms (<stated>: every axiom but a rewrite, errata left
  // out, aliases expanded). A rewrite axiom is no sentence that names a value: it is a rule of the
  // step (section "axiom kinds", kk:t02-step-successors [ruling.kore] (2)), and a step whose right
  // side has no value blocks (kk:t03-applied-rule-blocks's decided default applied-blocks), so the
  // rule constrains no model's c. A claim is no axiom (kk:t692-claim-sentence (2)). So a run whose
  // own rule applies c, as go => k(plus(c(), 1)) does, leaves c unmentioned. (k-rust-a8 confirmed
  // both, 2026-11-30, on HOURS3's point 2: rewrite axioms and claims are no mentions.)
  //   A sentence that a convention keyed on an attribute adds is a sentence of the theory as a
  // written one is (k-rust-a8's ruling of 2026-11-30 on HOURS3's point 3; attrMentionedOf, below):
  // the symbols it applies are mentioned. The attributes kore.k reads as adding a sentence that
  // applies a symbol, each by its entry:
  //   - unit{}(e()) at c (kk:t100-ctor-unit [ruling.kore] (2), settled): the convention adds
  // c(K, e()) = K and c(e(), K) = K, which apply c and e, and may name e's value: at c hooked INT.add
  // K + e() = K at every integer K makes e() the integer 0. At a declaration of another shape
  // (unitOther) the convention's sentence is not read, so c and every symbol the attribute's argument
  // applies are mentioned, as unitEquated marks c (section 3); an undeclared unit (unitUndeclared),
  // and one of t100 (2) (i)'s shape (unitVoid), adds no sentence and mentions nothing. Rule
  // [t405-int-ctor-unit-mentioned].
  //   - assoc{}(), comm{}() and idem{}() at c (kk:t406-ctor-algebraic-attribute [ruling.kore] (5)):
  // a convention keyed on the attribute alone adds the law at c : S, S -> S, whatever axioms the
  // text writes (c(c(K1, K2), K3) = c(K1, c(K2, K3)), c(K1, K2) = c(K2, K1), \ceil(c(K, K)) ->
  // c(K, K) = K), each applying c and variables only; at a shape of its (ii) the point is open, and c
  // is mentioned for unitOther's reason; at a shape of its (i) (convFormed, section 3; Q29) the
  // attribute states nothing and mentions nothing, as at unitVoid. Rule [t405-conv-law-mentioned]. A written law is read by
  // mentionedOf as any stated axiom.
  //   - constructor{}() and injective{}() at c (a8's ruling 3 of 2026-11-30; kk:t396-ctor-attribute-alone,
  // kk:t493-injective-attribute-alone): their no-confusion and no-junk sentences apply c, so c is
  // mentioned. Rule [t405-int-ctor-ctor-mentioned].
  // Not counted here: functional{}() and hook{}(); c's one-value sentence is set aside above.
  //   The facts carry the complement (unmentionedSym(F) for each declared F no stated axiom
  // mentions), so a Facts built anywhere without these items reads every constant as mentioned: the
  // ticket, never an unnamed value by omission.
  rule unmentionedOf(.List, _) => .Set
  rule unmentionedOf(ListItem(F:KoreSymbolId) L, M) => #if F in M #then .Set #else SetItem(unmentionedSym(F)) #fi |Set unmentionedOf(L, M)
  rule unmentionedOf(ListItem(_) L, M) => unmentionedOf(L, M) [owise]
  rule mentionedOf(.List) => .Set
  rule mentionedOf(ListItem(stated(_, P:KorePattern, _)) L) => mentionedBy(P) |Set mentionedOf(L)
  rule mentionedOf(ListItem(_) L) => mentionedOf(L) [owise]
  rule [t405-int-ctor-mentioned]: mentionedBy(P:KorePattern) => symsIn(P) -Set oneValueFu(factOf(noFacts(), P))
  rule oneValueFu(facts(Fu, _, _, _, _)) => Fu
  // The symbols a convention keyed on an attribute applies (above): at each declared F whose unit
  // law kore.k reads or whose unit attribute it does not read (unitEquates, section 3), F and the
  // symbols the unit attribute's argument applies. F's attributes are looked up only there, where
  // unitOf has found a unit attribute on F, so F in_keys(At). The rule states that guard itself
  // (k-rust-a8's ruling of 2026-12-04 on CASTSA): putAttrs writes an entry for every declared name,
  // whatever its attributes (an empty List included), so a name with no entry is no declared name,
  // and SetItem(F) there would be a value for a state no run reaches, not "no attributes". The
  // absent key under a law that equates therefore has no equation and keeps its owed row; a Set
  // carries no ticket. The other case (no law that equates) is .Set at any At.
  rule attrMentionedOf(_, _, .List) => .Set
  rule attrMentionedOf(Sy, At, ListItem(F:KoreSymbolId) L)
    => unitMentioned(unitOf(Sy, At, F), At, F) |Set ctorMentioned(At, F) |Set convMentioned(Sy, At, F) |Set attrMentionedOf(Sy, At, L)
  rule attrMentionedOf(Sy, At, ListItem(_) L) => attrMentionedOf(Sy, At, L) [owise]
  rule [t405-int-ctor-unit-mentioned]: unitMentioned(U:UnitLaw, At, F:KoreSymbolId) => SetItem(F) |Set attrArgSyms(unitAttrs(attrsAt(At, F)))
    requires unitEquates(U) andBool F in_keys(At)
  rule unitMentioned(U:UnitLaw, _, _) => .Set requires notBool unitEquates(U)
  // A symbol whose assoc{}(), comm{}() or idem{}() a convention gives its law (convNamed and
  // convDecl, section 3's criterion) is mentioned: the law applies it (above; CONVLAW).
  rule [t405-conv-law-mentioned]: convMentioned(Sy, At, F:KoreSymbolId) => SetItem(F)
    requires F in_keys(Sy) andThenBool (convNamed(At, F) andThenBool convDecl(Sy:Map [ F ] orDefault F) andThenBool convFormed(Sy:Map [ F ] orDefault F, At, F, At:Map [ unitSubKey ] orDefault unitSubKey, At:Map [ convLowsKey ] orDefault convLowsKey))
  rule convMentioned(_, _, _) => .Set [owise]
  // A symbol F declared with constructor{}() or injective{}() is mentioned (k-rust-a8's ruling 3 of
  // 2026-11-30: a symbol named by an attribute that adds a sentence counts). Under every reading of
  // kk:t396-ctor-attribute-alone the constructor attribute adds F's no confusion with itself and with
  // the other symbols of its result sort that carry it (and, but under stated-laws-only and
  // no-confusion, a no junk ranging over them), and kk:t493-injective-attribute-alone's reading adds
  // F's injectivity: each applies F. Where a sentence of the theory heads an equation with F those
  // are not stated, but that sentence mentions F already. Such a sentence can bear on F's value: at
  // a sort hooked INT.Int, F() apart from a symbol h that carries the attribute, with a written
  // sentence that every integer but n is an h-term, is n (control c3640).
  rule [t405-int-ctor-ctor-mentioned]: ctorMentioned(At, F:KoreSymbolId) => SetItem(F)
    requires symHas(At, F, #token("constructor", "KoreId")) orBool symHas(At, F, #token("injective", "KoreId"))
  rule ctorMentioned(_, _) => .Set [owise]
  rule attrArgSyms(.List) => .Set
  rule attrArgSyms(ListItem(`kore'App`(_:KoreSymbolId, _:KoreSorts, Ps:KorePatterns)) L) => symsInAll(patList(Ps)) |Set attrArgSyms(L)
  rule attrArgSyms(ListItem(_) L) => attrArgSyms(L) [owise]
  rule unnTotal(false, hargsUnnTwo) => hargsNoDv   // INT.add's one value not stated: ADD-ARG, as at one
  rule hookBy(true, _, _, hargsUnnTwo) => evStop(unsupported(ticketAddTwoUnn()))
  rule keqUnnBy(true, noWhy, undecided(A:Answer)) => hargsUnnKeq(A) requires unnLeafAnswer(A)
  rule keqUnnBy(_, W, M) => keqBy(W, M) [owise]
  rule unnLeafAnswer(A:Answer) => A ==K unsupported(ticketDvMatch()) orBool A ==K silentAnswer()
  //   An unnamed value read back as an argument (FLOATZERO, section 15): where the text states of an
  // unnamed value what a hook H's value at it depends on, H reads that and not the unnamed value
  // (unnReads, before unnArgs). The fact is read from the argument's head's value as hookApp computes
  // it (headHVal: its hook at its own arguments, read as hookArgs reads them), never from its
  // spelling, so a mutation of that value changes the reading at once, as hookUnnamedAt's fact does
  // (section 12). unnReadAs(H, V) is the argument H reads for the head's value V, hNoRead where H
  // reads none (every hook and value but those section 15 names); readsUnn(H) the hooks that read
  // some. An argument not read so keeps argsOf's reading.
  rule unnReadAs(_, _) => hNoRead [owise]
  rule readsUnn(_) => false [owise]
  rule isUnnHVal(hUnnamed) => true
  rule isUnnHVal(_) => false [owise]
  rule unnReads(Fa, H, Vs:KorePatterns, hargsNoDv) => unnReadAll(Fa, H, Vs) requires readsUnn(H)
  //   INT.eq, INT.ne, BOOL.eq and BOOL.ne at arguments that are not all literals. At t405 [ruling.kore]
  // (2)'s signature (the only one at which these hooks are H1's) each argument is an element of its
  // domain's carrier, the integers or the two Bools (kk:t405-hook-attribute's D), and ==Int and ==Bool
  // are that carrier's identity (domains.md:1332-1333, 1128-1129, smt-hook(=) and smt-hook(distinct);
  // the identity hookValue computes at two literals): the value is true exactly where the two
  // arguments are one element, and =/=Int and =/=Bool are its negation. Whether they are one element
  // is read as ==K's is (keqArgs, H3 above): each argument one element by its one-value fact
  // (valuesIn), then the matcher's verdict on the two, matched (one element: true) or apart (two:
  // false), under the state's conditions (condMatch). The verdict is a fact of every model, so the
  // value is. Any other reading of keqArgs (a missing one-value fact, an undecided match, a fact
  // asked) leaves the arguments as argsOf read them, the hook's ticket as before: in particular an
  // argument with no one-value fact may denote none or several elements, where the identity at it is
  // no Bool or several. The test is reached only where argsOf found an argument that is no \dv, so a
  // literal pair pays nothing.
  rule [t405-identity-hook-elements]: unnReads(Fa, H, Vs:KorePatterns, hargsNoDv) => identityBy(keqArgs(Fa, Vs))
    requires identityHook(H) andBool notBool readsUnn(H)
  rule identityBy(hargs(ListItem(hEqK(B:Bool)))) => hargs(ListItem(hEqK(B)))
  rule identityBy(_) => hargsNoDv [owise]
  rule identityHook(H) => H ==String "INT.eq" orBool H ==String "INT.ne" orBool H ==String "BOOL.eq" orBool H ==String "BOOL.ne"
  rule hookValue("INT.eq", ListItem(hEqK(B))) => hBool(B)
  rule hookValue("INT.ne", ListItem(hEqK(B))) => hBool(notBool B)
  rule hookValue("BOOL.eq", ListItem(hEqK(B))) => hBool(B)
  rule hookValue("BOOL.ne", ListItem(hEqK(B))) => hBool(notBool B)
  rule unnReads(_, _, _, A) => A [owise]
  rule unnReadAll(_, _, .KorePatterns) => hargs(.List)
  rule unnReadAll(facts(Fu, Di, In, At, Sy), H, `kore'Patterns`(V:KorePattern, Vs:KorePatterns))
    => unnReadBy(unnReadAs(H, headHVal(facts(Fu, Di, In, At, Sy), V)),
                 argIn(At, Sy, V, unnReadAll(facts(Fu, Di, In, At, Sy), H, Vs)),
                 unnReadAll(facts(Fu, Di, In, At, Sy), H, Vs))
  rule unnReadBy(hNoRead, A, _) => A
  rule unnReadBy(V, _, hargs(L)) => hargs(ListItem(V) L) requires V =/=K hNoRead
  rule unnReadBy(_, A, _) => A [owise]
  rule headHVal(facts(Fu, Di, In, At, Sy), `kore'App`(G:KoreSymbolId, .KoreSorts, Ps:KorePatterns))
    => headHValAt(h1Sym(Sy, At, G), facts(Fu, Di, In, At, Sy), G, Ps)
  rule headHVal(_, _) => hNoRead [owise]
  rule headHValAt(true, facts(Fu, Di, In, At, Sy), G:KoreSymbolId, Ps:KorePatterns)
    => declSilentHV(oneValueWhy(facts(Fu, Di, In, At, Sy), G) ==K noWhy,
         hookHValBy(hookOf(At, G), unnTotal(oneValueWhy(facts(Fu, Di, In, At, Sy), G) ==K noWhy, hookArgsOf(facts(Fu, Di, In, At, Sy), G, hookOf(At, G), Ps))))
  rule headHValAt(false, _, _, _) => hNoRead
  rule hookHValBy(H, hargs(L)) => hookValue(H, L)
  rule hookHValBy(H, hargsUnnamed) => unnValue(H)
  rule hookHValBy(_, _) => hNoRead [owise]
  // A hook's point no sentence describes (hDeclSilent, section 9's declSilentEv): read as hookApp
  // writes it, the unnamed value where the one-value fact is written, the residual where it is not.
  rule declSilentHV(true, hDeclSilent) => hUnnamed
  rule declSilentHV(false, hDeclSilent) => hRest
  rule declSilentHV(_, V) => V [owise]

  // ---------------------------------------------------------------- HOOK-UNDESCRIBED: hooks K's text describes nowhere
  //
  // kk:t405-hook-attribute reason (14) (KKUNDESC). A symbol declared with hook{}("H"), where no
  // sentence of K's text describes H, is at every argument of t405 B's third kind: the attribute
  // states nothing there, and at the written text t405 [ruling.kore] (2)'s symbol convention adds
  // nothing, no sort being one at which K's text states H. So no signature is tested (undSym, read by
  // h1Sym beside sigPasses and c1Sym, section 9): the declaration's own attributes and sentences are
  // all that constrain the application. Two cases, by the Bool hookApp gives unnTotal (oneValueWhy: a
  // written one-value fact, as the functional axiom kompile writes for a symbol declared total, or
  // total{}() beside function{}(), rule [t465-bridge-attributes-signature]):
  //   one value stated: exactly one value, which no sentence names (kk:t296-total-silent-hook;
  //     kk:t473-mint-bytes-conversion (3), kk:t563-mint-sext (3)): the unnamed application, hUnnamed
  //     (rule t296-undescribed-unnamed), one element, as section 11's unnamed values are;
  //   none stated, the symbol a function: at most one value, and whether it has one is
  //     kk:t468-rand-uuid-results's point, decided rest by the registry (parameter
  //     random-and-uuid-results), which kk:t792-kreflection-sort-getsymbol and
  //     kk:t793-string-category-results take at their hooks: the application stays a residual of
  //     unknown definedness (hRest; rules t792-kreflection-rest,
  //     t793-string-category-rest, and t468-undescribed-rest at MINT.sext and MINT.bytes2MInt declared
  //     without a one-value fact in an object text, t405 (14)'s last case).
  // The value is the same at every argument, so the arguments are not read as literals: each must be
  // one element (valuesIn, as keqArgs reads ==K's operands), else valuesIn's answer stops the run
  // (hargsStop). An argument with no value leaves none (hookApp at argNone), and a sentence of the
  // text that applies the symbol is hookBy's (HOOKSENT: the hook's answer, which no sentence blocks), as at every H1 hook.
  //   Which hooks K's text describes nowhere is a fact of the catalogue, not of kore.k's own rules:
  // undClass is its explicit set, copied from t405 reason (14)'s list: the [rules] hooks of
  // kk:t792-kreflection-sort-getsymbol and kk:t793-string-category-results, MINT.sext
  // (kk:t563-mint-sext (3)) and MINT.bytes2MInt (kk:t473-mint-bytes-conversion (3); not that entry's
  // MINT.MInt2bytes, whose format clause describes it at width 256). native/tools/undescribed.ts
  // --check (run by check-documents.sh) compares this set with N1.json's hooksUndescribed by
  // evaluating the compiled kore.k at each of N1's library hooks; a hook string outside N1's
  // library names is not probed. A hook K's text describes is not of this set: KREFLECTION.printKORE is
  // read by PRINTKORE (below; control c994), and one kore.k does not read keeps its ticket (the
  // gate's unsupported:hook). A hook string that names no hook of K's library, t405
  // (14)'s other case, is read by the same rules since LIBHOOK (2026-11-30): undClass gives it the
  // class undForeign ([t405-foreign-hook]), told by libraryHook, the library's hook names as data
  // (below); its residual is [t468-foreign-rest] (controls c2308, c2309, c2310; unsupported:hook-undescribed
  // retired). A declaration with sort parameters (the library's own
  // {Width1, Width2} and {Width} declarations of signExtendMInt and Bytes2MInt) is read at each
  // instance by section 16's KDPARAM (silentParamApp), by these rules, and one without function{}()
  // keeps the gate's ticket: t468's point is of a function (undSym).
  rule undClass("KREFLECTION.sort")      => undKrefl
  rule undClass("KREFLECTION.getKLabel") => undKrefl
  rule undClass("STRING.category")       => undStrCat
  rule undClass("STRING.directionality") => undStrCat
  rule undClass("MINT.sext")             => undMInt
  rule undClass("MINT.bytes2MInt")       => undMInt
  rule undClass(H) => undClassBy(foreignHook(H)) [owise]
  // A hook string that names no hook of K's library (LIBHOOK, kk:t405-hook-attribute reason (14), "or a
  // string that names no hook of the library"): no sentence of K's text describes it, so it is at every
  // argument of t405 B's third kind, as the six hooks above are, and is read by the same rules (undSym,
  // undOne, undRest; section 16's silentParamApp at a declaration with sort parameters). It is told by
  // libraryHook, below, the library's hook names as data. A hook string is foreign only where kore.k
  // has the string itself: "" (no hook attribute, one that holds no string, or two that differ:
  // hookOf) names no hook at all. hookOf's string is the attribute's decoded text since COLLWRITE
  // (attrText, section 10): an escape names the character it writes, so "BYTES.int2byte\x73" is the
  // library's BYTES.int2bytes (REV5-09) and a foreign name written with escapes is that name. A
  // backslash is left only in a text that is no escape of KORE's (decBad, which no lexed text
  // reaches) or in a name that holds one decoded; either keeps the gate's ticket, as before, since
  // the first names nothing known. A hook attribute that holds no string names no hook either; on a function{}() and
  // total{}() symbol without sort parameters it is read as no hook at all (fnSym, rule
  // [n3zero-stringless-hook-total], section 7), not here.
  rule [t405-foreign-hook]: undClassBy(true) => undForeign
  rule undClassBy(false) => undNone
  rule foreignHook(H) => H =/=String "" andBool findString(H, "\\", 0) ==Int -1 andBool notBool libraryHook(H)
  // The library's hook names (LIBHOOK, 2026-11-30): every hook string a sentence of the two universe
  // compiles declares (n1/universe.k and n1/universe-concrete.k, K 7.1.337's builtin modules; N1.json's
  // hook rows; n1/n1.ts treeHookSets(...).library), sort hooks and symbol hooks alike, 300 names, and
  // rat.md's 13 hooks, which K's builtin files declare but the compiles do not keep (rule
  // [t405-rat-library-hooks]). It is a fact of K's builtin files, not of kore.k's rules:
  // native/tools/undescribed.ts --check holds it true at every name of treeHookSets' library and false
  // at its off-library probes, none of which is a RAT name. A hook kore.k does not read is still a library hook (c994).
  rule libraryHook("BOOL.Bool") => true
  rule libraryHook("BOOL.and") => true
  rule libraryHook("BOOL.andThen") => true
  rule libraryHook("BOOL.eq") => true
  rule libraryHook("BOOL.implies") => true
  rule libraryHook("BOOL.ne") => true
  rule libraryHook("BOOL.not") => true
  rule libraryHook("BOOL.or") => true
  rule libraryHook("BOOL.orElse") => true
  rule libraryHook("BOOL.xor") => true
  rule libraryHook("BUFFER.StringBuffer") => true
  rule libraryHook("BUFFER.concat") => true
  rule libraryHook("BUFFER.empty") => true
  rule libraryHook("BUFFER.toString") => true
  rule libraryHook("BYTES.Bytes") => true
  rule libraryHook("BYTES.bytes2hex") => true
  rule libraryHook("BYTES.bytes2int") => true
  rule libraryHook("BYTES.bytes2string") => true
  rule libraryHook("BYTES.concat") => true
  rule libraryHook("BYTES.decodeBytes") => true
  rule libraryHook("BYTES.empty") => true
  rule libraryHook("BYTES.encodeBytes") => true
  rule libraryHook("BYTES.get") => true
  rule libraryHook("BYTES.getMInt") => true
  rule libraryHook("BYTES.int2bytes") => true
  rule libraryHook("BYTES.length") => true
  rule libraryHook("BYTES.lengthMInt") => true
  rule libraryHook("BYTES.memset") => true
  rule libraryHook("BYTES.padLeft") => true
  rule libraryHook("BYTES.padLeftMInt") => true
  rule libraryHook("BYTES.padRight") => true
  rule libraryHook("BYTES.padRightMInt") => true
  rule libraryHook("BYTES.replaceAt") => true
  rule libraryHook("BYTES.replaceAtMInt") => true
  rule libraryHook("BYTES.reverse") => true
  rule libraryHook("BYTES.string2bytes") => true
  rule libraryHook("BYTES.substr") => true
  rule libraryHook("BYTES.substrMInt") => true
  rule libraryHook("BYTES.update") => true
  rule libraryHook("BYTES.updateMInt") => true
  rule libraryHook("FFI.address") => true
  rule libraryHook("FFI.alloc") => true
  rule libraryHook("FFI.bytes_address") => true
  rule libraryHook("FFI.call") => true
  rule libraryHook("FFI.call_variadic") => true
  rule libraryHook("FFI.free") => true
  rule libraryHook("FFI.read") => true
  rule libraryHook("FFI.write") => true
  rule libraryHook("FLOAT.Float") => true
  rule libraryHook("FLOAT.abs") => true
  rule libraryHook("FLOAT.acos") => true
  rule libraryHook("FLOAT.add") => true
  rule libraryHook("FLOAT.asin") => true
  rule libraryHook("FLOAT.atan") => true
  rule libraryHook("FLOAT.atan2") => true
  rule libraryHook("FLOAT.ceil") => true
  rule libraryHook("FLOAT.cos") => true
  rule libraryHook("FLOAT.div") => true
  rule libraryHook("FLOAT.eq") => true
  rule libraryHook("FLOAT.exp") => true
  rule libraryHook("FLOAT.exponent") => true
  rule libraryHook("FLOAT.exponentBits") => true
  rule libraryHook("FLOAT.float2int") => true
  rule libraryHook("FLOAT.floor") => true
  rule libraryHook("FLOAT.ge") => true
  rule libraryHook("FLOAT.gt") => true
  rule libraryHook("FLOAT.int2float") => true
  rule libraryHook("FLOAT.isNaN") => true
  rule libraryHook("FLOAT.le") => true
  rule libraryHook("FLOAT.log") => true
  rule libraryHook("FLOAT.lt") => true
  rule libraryHook("FLOAT.max") => true
  rule libraryHook("FLOAT.maxValue") => true
  rule libraryHook("FLOAT.min") => true
  rule libraryHook("FLOAT.minValue") => true
  rule libraryHook("FLOAT.mul") => true
  rule libraryHook("FLOAT.neg") => true
  rule libraryHook("FLOAT.pow") => true
  rule libraryHook("FLOAT.precision") => true
  rule libraryHook("FLOAT.rat2float") => true
  rule libraryHook("FLOAT.rem") => true
  rule libraryHook("FLOAT.root") => true
  rule libraryHook("FLOAT.round") => true
  rule libraryHook("FLOAT.sign") => true
  rule libraryHook("FLOAT.sin") => true
  rule libraryHook("FLOAT.sub") => true
  rule libraryHook("FLOAT.tan") => true
  rule libraryHook("FLOAT.trunc") => true
  rule libraryHook("INT.Int") => true
  rule libraryHook("INT.abs") => true
  rule libraryHook("INT.add") => true
  rule libraryHook("INT.and") => true
  rule libraryHook("INT.bitRange") => true
  rule libraryHook("INT.ediv") => true
  rule libraryHook("INT.emod") => true
  rule libraryHook("INT.eq") => true
  rule libraryHook("INT.ge") => true
  rule libraryHook("INT.gt") => true
  rule libraryHook("INT.le") => true
  rule libraryHook("INT.log2") => true
  rule libraryHook("INT.lt") => true
  rule libraryHook("INT.max") => true
  rule libraryHook("INT.min") => true
  rule libraryHook("INT.mul") => true
  rule libraryHook("INT.ne") => true
  rule libraryHook("INT.not") => true
  rule libraryHook("INT.or") => true
  rule libraryHook("INT.pow") => true
  rule libraryHook("INT.powmod") => true
  rule libraryHook("INT.rand") => true
  rule libraryHook("INT.shl") => true
  rule libraryHook("INT.shr") => true
  rule libraryHook("INT.signExtendBitRange") => true
  rule libraryHook("INT.srand") => true
  rule libraryHook("INT.sub") => true
  rule libraryHook("INT.tdiv") => true
  rule libraryHook("INT.tmod") => true
  rule libraryHook("INT.xor") => true
  rule libraryHook("IO.accept") => true
  rule libraryHook("IO.close") => true
  rule libraryHook("IO.getc") => true
  rule libraryHook("IO.lock") => true
  rule libraryHook("IO.log") => true
  rule libraryHook("IO.logString") => true
  rule libraryHook("IO.mkstemp") => true
  rule libraryHook("IO.open") => true
  rule libraryHook("IO.putc") => true
  rule libraryHook("IO.read") => true
  rule libraryHook("IO.remove") => true
  rule libraryHook("IO.seek") => true
  rule libraryHook("IO.seekEnd") => true
  rule libraryHook("IO.shutdownWrite") => true
  rule libraryHook("IO.system") => true
  rule libraryHook("IO.tell") => true
  rule libraryHook("IO.time") => true
  rule libraryHook("IO.traceTerm") => true
  rule libraryHook("IO.unlock") => true
  rule libraryHook("IO.write") => true
  rule libraryHook("JSON.json2string") => true
  rule libraryHook("JSON.string2json") => true
  rule libraryHook("KEQUAL.eq") => true
  rule libraryHook("KEQUAL.ite") => true
  rule libraryHook("KEQUAL.ne") => true
  rule libraryHook("KREFLECTION.argv") => true
  rule libraryHook("KREFLECTION.configuration") => true
  rule libraryHook("KREFLECTION.fresh") => true
  rule libraryHook("KREFLECTION.getKLabel") => true
  rule libraryHook("KREFLECTION.getenv") => true
  rule libraryHook("KREFLECTION.kompiledDir") => true
  rule libraryHook("KREFLECTION.printKORE") => true
  rule libraryHook("KREFLECTION.sort") => true
  rule libraryHook("KVAR.KVar") => true
  rule libraryHook("LIST.List") => true
  rule libraryHook("LIST.concat") => true
  rule libraryHook("LIST.element") => true
  rule libraryHook("LIST.fill") => true
  rule libraryHook("LIST.get") => true
  rule libraryHook("LIST.getMInt") => true
  rule libraryHook("LIST.in") => true
  rule libraryHook("LIST.make") => true
  rule libraryHook("LIST.push") => true
  rule libraryHook("LIST.range") => true
  rule libraryHook("LIST.size") => true
  rule libraryHook("LIST.sizeMInt") => true
  rule libraryHook("LIST.unit") => true
  rule libraryHook("LIST.update") => true
  rule libraryHook("LIST.updateAll") => true
  rule libraryHook("LIST.updateMInt") => true
  rule libraryHook("MAP.Map") => true
  rule libraryHook("MAP.choice") => true
  rule libraryHook("MAP.concat") => true
  rule libraryHook("MAP.difference") => true
  rule libraryHook("MAP.element") => true
  rule libraryHook("MAP.in_keys") => true
  rule libraryHook("MAP.inclusion") => true
  rule libraryHook("MAP.keys") => true
  rule libraryHook("MAP.keys_list") => true
  rule libraryHook("MAP.lookup") => true
  rule libraryHook("MAP.lookupOrDefault") => true
  rule libraryHook("MAP.remove") => true
  rule libraryHook("MAP.removeAll") => true
  rule libraryHook("MAP.size") => true
  rule libraryHook("MAP.unit") => true
  rule libraryHook("MAP.update") => true
  rule libraryHook("MAP.updateAll") => true
  rule libraryHook("MAP.values") => true
  rule libraryHook("MINT.MInt") => true
  rule libraryHook("MINT.MInt2bytes") => true
  rule libraryHook("MINT.add") => true
  rule libraryHook("MINT.and") => true
  rule libraryHook("MINT.ashr") => true
  rule libraryHook("MINT.bitwidth") => true
  rule libraryHook("MINT.bytes2MInt") => true
  rule libraryHook("MINT.eq") => true
  rule libraryHook("MINT.integer") => true
  rule libraryHook("MINT.lshr") => true
  rule libraryHook("MINT.mul") => true
  rule libraryHook("MINT.ne") => true
  rule libraryHook("MINT.neg") => true
  rule libraryHook("MINT.not") => true
  rule libraryHook("MINT.or") => true
  rule libraryHook("MINT.pow") => true
  rule libraryHook("MINT.round") => true
  rule libraryHook("MINT.sdiv") => true
  rule libraryHook("MINT.sext") => true
  rule libraryHook("MINT.sge") => true
  rule libraryHook("MINT.sgt") => true
  rule libraryHook("MINT.shl") => true
  rule libraryHook("MINT.sle") => true
  rule libraryHook("MINT.slt") => true
  rule libraryHook("MINT.smax") => true
  rule libraryHook("MINT.smin") => true
  rule libraryHook("MINT.srem") => true
  rule libraryHook("MINT.sub") => true
  rule libraryHook("MINT.svalue") => true
  rule libraryHook("MINT.udiv") => true
  rule libraryHook("MINT.uge") => true
  rule libraryHook("MINT.ugt") => true
  rule libraryHook("MINT.ule") => true
  rule libraryHook("MINT.ult") => true
  rule libraryHook("MINT.umax") => true
  rule libraryHook("MINT.umin") => true
  rule libraryHook("MINT.urem") => true
  rule libraryHook("MINT.uvalue") => true
  rule libraryHook("MINT.xor") => true
  rule libraryHook("RANGEMAP.RangeMap") => true
  rule libraryHook("RANGEMAP.choice") => true
  rule libraryHook("RANGEMAP.concat") => true
  rule libraryHook("RANGEMAP.difference") => true
  rule libraryHook("RANGEMAP.elementRng") => true
  rule libraryHook("RANGEMAP.find_range") => true
  rule libraryHook("RANGEMAP.in_keys") => true
  rule libraryHook("RANGEMAP.inclusion") => true
  rule libraryHook("RANGEMAP.keys") => true
  rule libraryHook("RANGEMAP.keys_list") => true
  rule libraryHook("RANGEMAP.lookup") => true
  rule libraryHook("RANGEMAP.lookupOrDefault") => true
  rule libraryHook("RANGEMAP.removeAll") => true
  rule libraryHook("RANGEMAP.removeRng") => true
  rule libraryHook("RANGEMAP.size") => true
  rule libraryHook("RANGEMAP.unit") => true
  rule libraryHook("RANGEMAP.updateAll") => true
  rule libraryHook("RANGEMAP.updateRng") => true
  rule libraryHook("RANGEMAP.values") => true
  // rat.md's hooks (DEEPREVIEW K140, K40-01): K 7.1.337's builtin rat.md (universe.k requires it and
  // imports its modules) declares these 13 and describes each operation in prose beside its
  // production, so none is a string that names no hook of the library, nor a hook no sentence of
  // K's text describes (kk:t405-hook-attribute reason (14)); the compiles keep none, so N1's
  // library lacks them. Rat carries no sort hook (kk:t763-rat-sort), so every signature of such a
  // symbol fails t405 [ruling.kore] (2)'s reader's test and is kk:t207-hook-result-sort's point (7),
  // which keeps the gate's ticket here, except at foreign elements of RAT.add, RAT.mul and RAT.div
  // with their one value stated (ratForeignSym, section 11 below).
  rule [t405-rat-library-hooks]: libraryHook("RAT.add") => true
  rule libraryHook("RAT.div") => true
  rule libraryHook("RAT.eq") => true
  rule libraryHook("RAT.ge") => true
  rule libraryHook("RAT.gt") => true
  rule libraryHook("RAT.le") => true
  rule libraryHook("RAT.lt") => true
  rule libraryHook("RAT.max") => true
  rule libraryHook("RAT.min") => true
  rule libraryHook("RAT.mul") => true
  rule libraryHook("RAT.ne") => true
  rule libraryHook("RAT.pow") => true
  rule libraryHook("RAT.sub") => true
  rule libraryHook("SET.Set") => true
  rule libraryHook("SET.choice") => true
  rule libraryHook("SET.concat") => true
  rule libraryHook("SET.difference") => true
  rule libraryHook("SET.element") => true
  rule libraryHook("SET.in") => true
  rule libraryHook("SET.inclusion") => true
  rule libraryHook("SET.intersection") => true
  rule libraryHook("SET.list2set") => true
  rule libraryHook("SET.set2list") => true
  rule libraryHook("SET.size") => true
  rule libraryHook("SET.union") => true
  rule libraryHook("SET.unit") => true
  rule libraryHook("STRING.String") => true
  rule libraryHook("STRING.base2string") => true
  rule libraryHook("STRING.category") => true
  rule libraryHook("STRING.chr") => true
  rule libraryHook("STRING.concat") => true
  rule libraryHook("STRING.countAllOccurrences") => true
  rule libraryHook("STRING.directionality") => true
  rule libraryHook("STRING.eq") => true
  rule libraryHook("STRING.find") => true
  rule libraryHook("STRING.findChar") => true
  rule libraryHook("STRING.float2string") => true
  rule libraryHook("STRING.floatFormat") => true
  rule libraryHook("STRING.ge") => true
  rule libraryHook("STRING.gt") => true
  rule libraryHook("STRING.int2string") => true
  rule libraryHook("STRING.le") => true
  rule libraryHook("STRING.length") => true
  rule libraryHook("STRING.lt") => true
  rule libraryHook("STRING.ne") => true
  rule libraryHook("STRING.ord") => true
  rule libraryHook("STRING.replace") => true
  rule libraryHook("STRING.replaceAll") => true
  rule libraryHook("STRING.replaceFirst") => true
  rule libraryHook("STRING.rfind") => true
  rule libraryHook("STRING.rfindChar") => true
  rule libraryHook("STRING.string2base") => true
  rule libraryHook("STRING.string2float") => true
  rule libraryHook("STRING.string2int") => true
  rule libraryHook("STRING.string2token") => true
  rule libraryHook("STRING.substr") => true
  rule libraryHook("STRING.token2string") => true
  rule libraryHook("STRING.uuid") => true
  rule libraryHook("SUBSTITUTION.substMany") => true
  rule libraryHook("SUBSTITUTION.substOne") => true
  rule libraryHook("TIMER.timerStart") => true
  rule libraryHook("TIMER.timerStop") => true
  rule libraryHook("UNIFICATION.freezeVariables") => true
  rule libraryHook("UNIFICATION.metaVariables") => true
  rule libraryHook("UNIFICATION.rename") => true
  rule libraryHook("UNIFICATION.renameVariables") => true
  rule libraryHook("UNIFICATION.unifiable") => true
  rule libraryHook("UNIFICATION.variables") => true
  rule libraryHook("UNIFICATION.variablesMap") => true
  rule libraryHook(_) => false [owise]
  rule undescribedHook(H) => undClass(H) =/=K undNone
  // h1Sym's one call: an undescribed hook, or RAT.add, RAT.mul or RAT.div at foreign elements
  // (ratForeignSym, below), told by one reading of F's hook, so that a symbol of neither pays one
  // test more (c35-cell-map's polls).
  rule undSym(Sy, At, F:KoreSymbolId) => undSymBy(Sy, At, F, hookOf(At, F))
    requires F in_keys(Sy)
  rule undSymBy(Sy, At, F:KoreSymbolId, H)
    => (undescribedHook(H) andBool undDecl(Sy:Map [ F ] orDefault F) andBool fnAttr(At, F)) orBool (ratForeignHook(H) andThenBool ratForeignSym(Sy, At, F))
  rule undSym(Sy, _, F:KoreSymbolId) => false requires notBool F in_keys(Sy)
  rule undDecl(sym(.KoreSortVars, _, _, _)) => true
  rule undDecl(_) => false [owise]
  rule undArgs(noWhy) => hargsUndescribed
  rule undArgs(why(A:Answer)) => hargsStop(A)
  rule unnTotal(true, hargsUndescribed) => hargsUndOne
  rule unnTotal(false, hargsUndescribed) => hargsUndRest
  rule hookBy(true, H, R:KoreSort, hargsUndOne) => encodeH(R, undOne(undClass(H)))
  rule hookBy(true, H, R:KoreSort, hargsUndRest) => encodeH(R, undRest(undClass(H)))
  rule hookUnnamedBy(H, hargsUndOne) => undOne(undClass(H)) ==K hUnnamed   // its head's one value (section 12)
  rule [t296-undescribed-unnamed]: undOne(_) => hUnnamed
  rule [t792-kreflection-rest]: undRest(undKrefl) => hRest
  rule [t793-string-category-rest]: undRest(undStrCat) => hRest
  rule [t468-undescribed-rest]: undRest(undMInt) => hRest
  // A foreign hook string (t405 (14)'s other case) declared a function and not total: t468's point,
  // decided rest (registry parameter random-and-uuid-results), as at MINT.sext above.
  rule [t468-foreign-rest]: undRest(undForeign) => hRest
  rule undRest(undNone) => hNone   // no hook of the set: hookArgs gives hargsUndescribed at none

  // RAT.add, RAT.mul and RAT.div at foreign elements (owed-miss ledger (12); k-rust-a8's ruling at
  // lane KILLERS AB5, DECISIONS.md "KILLERS AB5": a hook's library graph at a declared argument sort
  // that is not the library's, at the library's arity, states nothing at a foreign element, and that
  // is not "no value"; grounds DEEPREVIEW Q21, Q26). Rat carries no sort hook (kk:t763-rat-sort), so
  // a RAT-hooked symbol's signature is kk:t207-hook-result-sort's point (7) (rule
  // [t405-rat-library-hooks]). The symbol F: hooked one of the three, declared a function with no
  // sort parameters at two arguments, each of a sort declared with no hook attribute and no
  // hasDomainValues (finPlainSort), no written sort below it, and not a sort that K's text names
  // by its KORE name (librarySortName: SortK{} and SortKItem{}, kk:t453-k-kitem-sort-hooks; the
  // sorts of kk:t798-hookless-library-sort-recognition [ruling.kore] (2), (5)). Such a sort is not
  // the library's Rat (no sort hook, and Rat is no sort K's text names by its KORE name), so by the
  // ruling its elements are foreign to the graph, a pair its own constructor builds from two Ints
  // included: that constructor is the text's, not rat.md's < I , J >Rat (probe r12). The test of no
  // sort below is narrower than the ruling asks: it leaves out a sort into which an Int is injected,
  // whose injected Ints would be the library's Int, below its Rat (rat.md:21). Every sentence of
  // rat.md with one of the three on its left side
  // has an Int or a pair < I , J >Rat at each argument (rat.md:142-155), and the prose speaks of
  // rational numbers (rat.md:28-31), so no description names a value at an argument of neither kind
  // and none is carried there (Q21 carries one that names no condition on the argument; these
  // name one at every argument). The other ten RAT hooks are not read here: each has a sentence
  // whose left side holds a bare variable at each Rat argument (R ==Rat S, R =/=Rat S, R -Rat S,
  // _ ^Rat 0, R >Rat S, R >=Rat S, R <Rat S, R <=Rat S, minRat(R, S), maxRat(R, S); rat.md:125-127,
  // 159, 186, 207-224), so what Q21's carrying gives them at a foreign element is not this
  // reading's; they keep the gate's ticket.
  //   The answer. Where the text states F's one value (oneValueWhy, unnTotal's Bool), F(Vs) is one
  // element no sentence names: the unnamed application, hUnnamed, as at t405 B's third kind
  // (kk:t296-total-silent-hook (1), (3); rule [t296-undescribed-unnamed]). It holds in every model:
  // the application has one value by the written fact, and the answer names none. Where no one
  // value is stated, whether F(Vs) has a value is the point Q26 names (kk:t468-rand-uuid-results's
  // kind), which this reader does not decide: the gate's ticket, as before. The arguments are read
  // as undArgs reads them (valuesInAll: each one element, else its answer).
  //   HOOKSENT (b). hUnnamed is no undetermined answer. An undetermined answer downstream of it
  // (a match of F(Vs) against a term the facts leave undecided) is decided by two models of the
  // text that give F(Vs) two values; each satisfies every sentence of the text (they agree off
  // F(Vs)) and add's, mul's or div's library graph, which states nothing at the foreign tuple.
  // The alternative, taken (MUTATIONS.toml): t405-rat-foreign-elements-ticket, the ticket kept.
  rule ratForeignHook("RAT.add") => true
  rule ratForeignHook("RAT.mul") => true
  rule ratForeignHook("RAT.div") => true
  rule ratForeignHook(_) => false [owise]
  rule ratForeignSym(Sy, At, F:KoreSymbolId)
    => ratForeignHook(hookOf(At, F)) andThenBool (fnAttr(At, F) andBool ratForeignSig(At, Sy:Map [ F ] orDefault F))
    requires F in_keys(Sy)
  rule ratForeignSym(Sy, _, F:KoreSymbolId) => false requires notBool F in_keys(Sy)
  rule ratForeignSig(At, sym(.KoreSortVars, `kore'Sorts`(A:KoreSort, `kore'Sorts`(B:KoreSort, .KoreSorts)), _:KoreSort, _))
    => ratForeignSort(At, writtenPairs(At), A) andBool ratForeignSort(At, writtenPairs(At), B)
  rule ratForeignSig(_, _) => false [owise]
  // The gate (h1Sym) reads the attributes before section 18 has recorded the written pairs
  // (subPairsKey absent, writtenPairs .List), so it admits a sort with a pair below it. Evaluation's
  // h1Sym reads the pairs, so such a symbol is no H1 hook there and keeps the gate's ticket (probe
  // r5, measured with and without the guard below). The guard (ratForeignRead) is defence only: no
  // probe reaches hookArgsOf with the pairs unknown, and where one did, the reading would not be
  // taken, hookArgs's general rule answering instead.
  rule ratForeignRead(Sy, At, F:KoreSymbolId) => subPairsKey in_keys(At) andThenBool ratForeignSym(Sy, At, F)
  rule ratForeignSort(At, Ps, `kore'Sort'App`(N:KoreId, .KoreSorts))
    => finPlainSort(At, `kore'Sort'App`(N, .KoreSorts)) andBool notBool keptHasBelow(Ps, `kore'Sort'App`(N, .KoreSorts)) andBool notBool librarySortName(N)
  rule ratForeignSort(_, _, _) => false [owise]
  rule librarySortName(N) => N ==K #token("SortK", "KoreId") orBool N ==K #token("SortKItem", "KoreId")
    orBool N ==K #token("SortEndianness", "KoreId") orBool N ==K #token("SortSignedness", "KoreId")
    orBool N ==K #token("SortRange", "KoreId") orBool N ==K #token("SortFFIType", "KoreId")
    orBool N ==K #token("SortJSON", "KoreId") orBool N ==K #token("SortJSONs", "KoreId") orBool N ==K #token("SortJSONKey", "KoreId")
    orBool N ==K #token("SortIOInt", "KoreId") orBool N ==K #token("SortIOString", "KoreId") orBool N ==K #token("SortIOFile", "KoreId")
  rule ratForeignArgs(noWhy) => hargsRatForeign
  rule ratForeignArgs(why(A:Answer)) => hargsStop(A)
  rule [t405-rat-foreign-elements-unnamed]: unnTotal(true, hargsRatForeign) => hargsRatForeignOne
  rule unnTotal(false, hargsRatForeign) => hargsStop(unsupported(ticketHook()))   // no one value stated: the gate's ticket
  rule hookBy(true, _, R:KoreSort, hargsRatForeignOne) => encodeH(R, hUnnamed)
  rule hookUnnamedBy(_, hargsRatForeignOne) => true   // its head's one value (section 12)

  // ---------------------------------------------------------------- KKWORLD: the world-dependent hooks
  //
  // native/HOOK-PLAN.md section 7 (KKWORLD). A world-dependent hook is one whose prose says what a run
  // reads from or does to something outside the text (a file, the clock, the shell, native memory, the
  // environment, the configuration at a call) and names no element of the theory. Each is declared
  // function, so an application at one argument has at most one value, the same at every occurrence
  // in one model (kk:t468-rand-uuid-results (1), kk:t771-io-world-hooks (1), kk:t775-kreflection-world
  // (2), kk:t781-timer-world (3), kk:t787-io-world-results (1), kk:t788-ffi-world-results (1),
  // kk:t789-unification-world-results (2)); impure is described by no sentence and lifts nothing. No
  // sentence names that element, so kore.k computes none and never asks the host: the arguments are
  // not read as literals, each must be one element (valuesIn, as undArgs reads them), else valuesIn's
  // answer stops the run (hargsStop), an argument with no value leaves none (hookApp at argNone), and a
  // sentence of the text that applies the symbol is hookBy's (HOOKSENT: the hook's answer, which no sentence blocks), as at every H1 hook. The
  // answer, by the decision that rules each hook (worldClass):
  //   a stated value, at K's signature: FFI.free is .K at every KItem (kk:t778-ffi-hooks-ffitype (2),
  //     ffi.md:178), whether or not a one-value fact is written, rule [t778-ffi-free-unit]. .K is the
  //     empty sequence dotk{}() of every text (kk:t104-kseq-attributes; prelude.kore:8-9), written
  //     only where the text declares dotk{}() : SortK{}; at K's signature (SortKItem{}) : SortK{},
  //     the sorts at which K's text states the hook (kk:t405-hook-attribute [ruling.kore] (2)), and at
  //     another declaration by kk:t207-hook-result-sort's registry row (freeSig, below);
  //   a written one-value fact (oneValueWhy, as section 11's unnTotal reads it) and no stated value:
  //     the unnamed application, hUnnamed (kk:t296-total-silent-hook (1), (3)), at IO.remove, the one
  //     world hook K's text declares total (kk:t771-io-world-hooks (1), (11): .K or an IOError, which
  //     one unnamed; rule [t771-remove-unnamed]), and at any other world hook an object text declares
  //     with that fact (rule [t296-world-unnamed]);
  //   none of these: whether the application has a value is kk:t468-rand-uuid-results's point (its
  //     (5)), which the settled entries leave to it (kk:t771-io-world-hooks (13),
  //     kk:t778-ffi-hooks-ffitype (10), kk:t782-unification-world (3)) and which the family entries
  //     take at their hooks with t468's readings, under the registry row random-and-uuid-results
  //     (kcore/open-points.toml), decided rest: the application stays a residual of unknown definedness
  //     (hRest, as [t468-undescribed-rest]; rule [t468-world-rest]). That is INT.rand, INT.srand and
  //     STRING.uuid (t468 itself), the IO hooks (kk:t787-io-world-results (4)), KREFLECTION's
  //     argv, configuration, fresh, getenv and kompiledDir (kk:t775-kreflection-world (8)), FFI's
  //     address, alloc, bytes_address, call, call_variadic, read and write (kk:t788-ffi-world-results
  //     (4)) and TIMER's two (kk:t781-timer-world (5)). IO.remove declared without its one-value fact
  //     is kk:t787-io-world-results's as well (its (1), (4); t771 (11), (13); k-rust-a8, 2026-12-11,
  //     DEEPREVIEW Q32 (b)): rule [t787-remove-not-total] gives it wIo's answer, under t787's row
  //     io-world-results. UNIFICATION's seven (kk:t789-unification-world-results (5)) the same, by a rule of
  //     their own (rule [t789-unification-rest]).
  // Signatures. Except FFI.free, no signature is tested: K's text states no value of these hooks at
  // any argument, so at the sorts where it states them the symbol convention adds nothing
  // (kk:t405-hook-attribute [ruling.kore] (2), its last sentence), as it adds nothing at any other
  // sort; only the declaration's own attributes and sentences constrain the application, the same
  // answer either way. The exception (DEEPREVIEW Q31 (a), K41-01; KRULES2): K's text does state the
  // values some of these hooks may have (IO.remove's .K or an IOError, IO.getc's Int, #EOF or IOError,
  // ...), and at a declared result sort that holds none of them kk:t207-hook-result-sort
  // [ruling.kore] (2) gives the application no value under hook-carries. Where the symbol's one-value
  // fact is written the text then has no model (c996), and [t771-remove-unnamed] and
  // [t296-world-unnamed]'s unnamed application stands beside the P3 record (P3_BESIDE): kore.k
  // computes no P3, and that answer is no wrong value there. Where it is not written, the
  // application has no value, which [t468-world-rest]'s residual would miss: worldOff, below the
  // table, reads that case first (rule [t207-world-off-sort-no-value]). A declaration with sort parameters (the library's own {Sort} declarations of
  // UNIFICATION.rename and UNIFICATION.freezeVariables) is read at each instance by section 16's
  // KDPARAM (silentParamApp), by these rules; one without function{}() keeps the gate's ticket:
  // t468's point is of a function. FFI.free at a declaration with no sort parameters and with
  // function{}() is read at every signature, its declaration passed in by hookArgsOf (section 10) and
  // classified by freeSig, below: at another signature than K's it is kk:t207-hook-result-sort's
  // point (7) (a hook at sorts where K's text does not state it), decided hook-carries by the
  // registry row hook-at-declared-sort (kcore/open-points.toml), whose reason reads, at FFI.free:
  //   "FFI.free declared at one argument of a sort N with the result SortK{}, which K's text does
  //   not state, is the library operation's graph at those sorts. That operation takes a KItem to .K
  //   (kk:t778-ffi-hooks-ffitype (2)), so where the text declares N below SortKItem, an element of N
  //   is a KItem and the application is .K. Where it does not, the application is .K as well:
  //   kk:t207-hook-result-sort's hook-carries reading carries the description's value to the
  //   declared argument sort's elements, ... (DEEPREVIEW Q21 (c); ...). At
  //   another arity hook-carries carries nothing: FFI.free is described as an operation of one
  //   argument, and a declaration of two names no operation of K's text. kk:t405-hook-attribute's
  //   signature test (2) fails there, ..., so the symbol is of kk:t405-hook-attribute B's third kind,
  //   a hook K's text describes nowhere at that signature. By kk:t405-hook-attribute (14) it then has
  //   one value no sentence names where declared total (kk:t296-total-silent-hook), and otherwise
  //   takes kk:t468-rand-uuid-results's point, decided rest by row random-and-uuid-results."
  // and, at one argument and a result sort other than SortK{}: "where the library operation's value
  // at the arguments is no element of the declared result sort, as FFI.free's .K at a signature
  // (N) : N, N hooked INT.Int, hook-carries gives the application no value."
  //   Which hooks are world-dependent is a fact of the catalogue, not of kore.k's rules: worldClass is
  // its explicit set, the 42 hooks N1.json's hook rows class W (n1/N1.json rows[].detail.class), each
  // under the entry N1's row names; native/tools/undescribed.ts --check compares this set with N1's by
  // evaluating the compiled kore.k at each of N1's library hooks, and checks it disjoint from undClass.
  // A hook kore.k does not read is no evidence that it is not world-dependent.
  rule worldClass("INT.rand")                    => wRand
  rule worldClass("INT.srand")                   => wRand
  rule worldClass("STRING.uuid")                 => wRand
  rule worldClass("IO.open")                     => wIo
  rule worldClass("IO.tell")                     => wIo
  rule worldClass("IO.seek")                     => wIo
  rule worldClass("IO.seekEnd")                  => wIo
  rule worldClass("IO.getc")                     => wIo
  rule worldClass("IO.read")                     => wIo
  rule worldClass("IO.putc")                     => wIo
  rule worldClass("IO.write")                    => wIo
  rule worldClass("IO.close")                    => wIo
  rule worldClass("IO.lock")                     => wIo
  rule worldClass("IO.unlock")                   => wIo
  rule worldClass("IO.accept")                   => wIo
  rule worldClass("IO.shutdownWrite")            => wIo
  rule worldClass("IO.time")                     => wIo
  rule worldClass("IO.system")                   => wIo
  rule worldClass("IO.mkstemp")                  => wIo
  rule worldClass("IO.remove")                   => wRemove
  rule worldClass("KREFLECTION.argv")            => wKrefl
  rule worldClass("KREFLECTION.configuration")   => wKrefl
  rule worldClass("KREFLECTION.fresh")           => wKrefl
  rule worldClass("KREFLECTION.getenv")          => wKrefl
  rule worldClass("KREFLECTION.kompiledDir")     => wKrefl
  rule worldClass("FFI.address")                 => wFfi
  rule worldClass("FFI.alloc")                   => wFfi
  rule worldClass("FFI.bytes_address")           => wFfi
  rule worldClass("FFI.call")                    => wFfi
  rule worldClass("FFI.call_variadic")           => wFfi
  rule worldClass("FFI.read")                    => wFfi
  rule worldClass("FFI.write")                   => wFfi
  rule worldClass("FFI.free")                    => wFree
  rule worldClass("TIMER.timerStart")            => wTimer
  rule worldClass("TIMER.timerStop")             => wTimer
  rule worldClass("UNIFICATION.freezeVariables") => wUnif
  rule worldClass("UNIFICATION.metaVariables")   => wUnif
  rule worldClass("UNIFICATION.rename")          => wUnif
  rule worldClass("UNIFICATION.renameVariables") => wUnif
  rule worldClass("UNIFICATION.unifiable")       => wUnif
  rule worldClass("UNIFICATION.variables")       => wUnif
  rule worldClass("UNIFICATION.variablesMap")    => wUnif
  rule worldClass(_) => wNone [owise]
  rule worldHook(H) => worldClass(H) =/=K wNone
  rule worldSym(Sy, At, F:KoreSymbolId)
    => worldHook(hookOf(At, F)) andBool worldDecl(worldClass(hookOf(At, F)), Sy, Sy:Map [ F ] orDefault F) andBool fnAttr(At, F)
    requires F in_keys(Sy)
  rule worldSym(Sy, _, F:KoreSymbolId) => false requires notBool F in_keys(Sy)
  // Every hook of the set, FFI.free included, at a declaration with no sort parameters; FFI.free's
  // signature is read at its arguments (freeSig, below), not here.
  rule worldDecl(_, _, D) => undDecl(D)
  // An entry that is no SymDecl answers false by undDecl's [owise], worldSym's answer at an absent
  // key (CASTS3, k-rust-a8's ruling 1 of 2026-12-04; a Bool carries no ticket). No text reaches it:
  // the symbol map's writer invariant beside readSentence.
  // FFI.free's declaration, classified (hookArgsOf, section 10, passes it in): at one argument of a
  // sort A and the result sort R,
  //   R not SortK{}: fsResOff, .K is no element of R ([t207-free-off-sort-no-value], below);
  //   R SortK{} and A SortKItem{}, K's signature: fsUnit, .K (kk:t778-ffi-hooks-ffitype (2));
  //   R SortK{} and A below SortKItem{} in the closed subsort relation (subBelow, section 18): fsUnit,
  //     .K, rule [t207-free-below-kitem-unit];
  //   R SortK{} and A neither: fsUnit, .K, rule [t207-free-not-kitem-unit];
  //   fsUnit due where the text declares no dotk{}() : SortK{}: fsNoDotk, the value stated and no
  //     symbol of the text to write it, the end unwritable (SCHEMA 2.3; freeArgs at fsNoDotk);
  // at another number of arguments: fsArity, t405 B's third kind, rule [t405-free-arity-third-kind].
  // The rows at one argument are kk:t207-hook-result-sort's hook-carries reading (decided default,
  // registry row hook-at-declared-sort): the description carried to the declared sorts, never to
  // another arity. fsNone, no value at an argument, is reached by no rule of the default: only the
  // mutation t207-free-not-kitem-no-value-taken writes it (MUTATIONS.toml).
  rule freeSig(Fu, Sy, sym(.KoreSortVars, `kore'Sorts`(A:KoreSort, .KoreSorts), R:KoreSort, _))
    => freeOne(R ==K `kore'Sort'App`(#token("SortK", "KoreId"), .KoreSorts), freeArgAt(Fu, A), dotkDecl(Sy))
  rule freeSig(_, _, _) => fsArity [owise]   // no other number of arguments one; worldDecl admits no sort parameters
  rule freeArgAt(_, A:KoreSort) => faKItem requires A ==K kitemSort()
  rule freeArgAt(Fu, A:KoreSort) => faBelow requires A =/=K kitemSort() andBool subBelow(A, kitemSort()) in Fu
  rule freeArgAt(Fu, A:KoreSort) => faNot requires A =/=K kitemSort() andBool notBool subBelow(A, kitemSort()) in Fu
  rule freeOne(false, _, _) => fsResOff
  rule freeOne(true, faKItem, true) => fsUnit
  // kk:t207-hook-result-sort (7), registry row hook-at-declared-sort, decided hook-carries: N below
  // SortKItem{}, so an element of N is a KItem, and the library operation's graph at (N) : K takes it
  // to .K (kk:t778-ffi-hooks-ffitype (2)). The alternative, taken (MUTATIONS.toml):
  // t207-free-below-kitem-rest-taken, rest's reading at (7), a residual where not total.
  rule [t207-free-below-kitem-unit]: freeOne(true, faBelow, true) => fsUnit
  // The same reading at N not below SortKItem{}: an element of N is an argument at the declared
  // signature (N) : K, and the description's value sentence, "The function returns `.K`"
  // (ffi.md:178), names no condition on the argument, so carried to N it is .K at every element of N
  // (kk:t207-hook-result-sort's hook-carries, "at an argument sort at which K's text does not state H,
  // the description's value is carried to the declared sort's elements"; k-rust-a8, 2026-12-11,
  // DEEPREVIEW Q21 (c)). The alternatives, taken (MUTATIONS.toml): t207-free-not-kitem-rest-taken,
  // rest's reading at (7), a residual where not total; t207-free-not-kitem-no-value-taken, no value,
  // the answer kore.k gave before Q21.
  rule [t207-free-not-kitem-unit]: freeOne(true, faNot, true) => fsUnit
  // The value .K due as at fsUnit, where the text declares no dotk{}() : SortK{} (fsNoDotk,
  // freeArgs below). At K's signature, (SortKItem{}) : SortK{}, kk:t778-ffi-hooks-ffitype (2) states
  // it. At any other argument sort it is hook-carries' at kk:t207-hook-result-sort (7), the registry's
  // decided default, as at [t207-free-below-kitem-unit] and [t207-free-not-kitem-unit]; the
  // alternatives, taken in the same mutants (t207-free-below-kitem-rest-taken,
  // t207-free-not-kitem-rest-taken), a residual where not total.
  rule freeOne(true, faKItem, false) => fsNoDotk
  rule [t207-free-below-kitem-unwritable]: freeOne(true, faBelow, false) => fsNoDotk
  rule [t207-free-not-kitem-unwritable]: freeOne(true, faNot, false) => fsNoDotk
  rule freeArgs(Fa, fsUnit, Vs:KorePatterns) => worldArgs(valuesInAll(Fa, Vs))
  rule freeArgs(Fa, fsResOff, Vs:KorePatterns) => worldArgs(valuesInAll(Fa, Vs))
  rule freeArgs(Fa, fsNone, Vs:KorePatterns) => freeNoneArgs(valuesInAll(Fa, Vs))
  // fsNoDotk: the value is .K, the empty sequence, an element of SortK{} (kk:t104-kseq-attributes),
  // the same in every model (kk:t778-ffi-hooks-ffitype (2); at another argument sort under the decided
  // default, above), and the text declares no dotk{}() : SortK{}, its one writing. No reading parts
  // the value, and no term of the text's own symbols denotes it: the end unwritable at SortK{} and
  // t778 (k-rust-a8's ruling of 2026-11-30; ../SCHEMA.md 2.3, unwritable), the run's terminal end,
  // never a ticket. The arguments' answers come first: an argument with no value, or a ticket in
  // one, is the application's answer (freeDotkArgs at why(A)), as at fsUnit's worldArgs.
  rule freeArgs(Fa, fsNoDotk, Vs:KorePatterns) => freeDotkArgs(valuesInAll(Fa, Vs))
  rule freeDotkArgs(noWhy) => hargsStop(unwritable(sortText(`kore'Sort'App`(#token("SortK", "KoreId"), .KoreSorts)), "kk:t778-ffi-hooks-ffitype"))
  rule freeDotkArgs(why(A:Answer)) => hargsStop(A)
  // kk:t207-hook-result-sort's registry row hook-at-declared-sort: at another arity hook-carries
  // carries nothing, kk:t405-hook-attribute's signature test (2) fails, and FFI.free there is of t405
  // B's third kind; by kk:t405-hook-attribute (14) the unnamed application where a one-value fact is
  // written (kk:t296-total-silent-hook; [t296-undescribed-unnamed]), and otherwise
  // kk:t468-rand-uuid-results's point, decided rest by row random-and-uuid-results ([t468-foreign-rest]):
  // the answers of a hook K's text describes nowhere (undForeign, HOOK-UNDESCRIBED). The alternative,
  // taken: t405-free-arity-carries-taken, the library's value .K at every arity.
  rule [t405-free-arity-third-kind]: freeArgs(Fa, fsArity, Vs:KorePatterns) => freeThirdArgs(valuesInAll(Fa, Vs))
  rule freeNoneArgs(noWhy) => hargsFreeNone
  rule freeNoneArgs(why(A:Answer)) => hargsStop(A)
  rule freeThirdArgs(noWhy) => hargsFreeThird
  rule freeThirdArgs(why(A:Answer)) => hargsStop(A)
  rule unnTotal(true, hargsFreeThird) => hargsFreeThirdOne
  rule unnTotal(false, hargsFreeThird) => hargsFreeThirdRest
  rule hookBy(true, _, _, hargsFreeNone) => vals(.List)
  rule hookBy(true, _, R:KoreSort, hargsFreeThirdOne) => encodeH(R, undOne(undForeign))
  rule hookBy(true, _, R:KoreSort, hargsFreeThirdRest) => encodeH(R, undRest(undForeign))
  rule hookUnnamedBy(_, hargsFreeThirdOne) => undOne(undForeign) ==K hUnnamed   // its head's one value (section 12)
  rule dotkDecl(Sy) => dotkIs(Sy:Map [ #token("dotk", "KoreId") ] orDefault #token("dotk", "KoreId")) requires #token("dotk", "KoreId") in_keys(Sy)
  rule dotkDecl(Sy) => false requires notBool (#token("dotk", "KoreId") in_keys(Sy))
  rule dotkIs(sym(.KoreSortVars, .KoreSorts, R:KoreSort, _)) => R ==K `kore'Sort'App`(#token("SortK", "KoreId"), .KoreSorts)
  rule dotkIs(_) => false [owise]
  rule worldArgs(noWhy) => hargsWorld
  rule worldArgs(why(A:Answer)) => hargsStop(A)
  rule unnTotal(true, hargsWorld) => hargsWorldOne
  rule unnTotal(false, hargsWorld) => hargsWorldRest
  rule hookBy(true, H, R:KoreSort, hargsWorldOne) => encodeH(R, worldOne(worldClass(H)))
  rule hookBy(true, H, R:KoreSort, hargsWorldRest) => encodeH(R, worldRest(worldClass(H)))
  rule hookUnnamedBy(H, hargsWorldOne) => worldOne(worldClass(H)) ==K hUnnamed   // its head's one value (section 12)
  rule encodeH(R:KoreSort, hDotK) => vals(ListItem(`kore'App`(#token("dotk", "KoreId"), .KoreSorts, .KorePatterns)))
    requires R ==K `kore'Sort'App`(#token("SortK", "KoreId"), .KoreSorts)
  // The library's value .K at a declared result sort other than SortK{}: FFI.free there
  // (freeSig's fsResOff), kk:t207-hook-result-sort's point (7), registry row hook-at-declared-sort, decided
  // hook-carries (native/DEFAULTS.toml): the hooked symbol is the library operation's graph at the
  // declared sorts, its result taken at the declared result sort. .K is an element of K's sort and of
  // no other (t207 (1): a value outside the declared sort is never the application's), so that graph
  // holds no pair at the argument, and the application has no value, as at an argument where an
  // operation has none (kk:t778-ffi-hooks-ffitype (2) states the operation's value, so the point is
  // not silent). The alternative, taken (MUTATIONS.toml): t207-free-off-sort-rest-taken, rest's
  // reading at (7), an element of the declared sort or none per interpretation (the residual). dedup
  // is hook-carries' at (7) and has no edit here.
  rule [t207-free-off-sort-no-value]: encodeH(R:KoreSort, hDotK) => vals(.List)
    requires R =/=K `kore'Sort'App`(#token("SortK", "KoreId"), .KoreSorts)
  rule [t771-remove-unnamed]: worldOne(wRemove) => hUnnamed
  rule [t296-world-unnamed]: worldOne(W) => hUnnamed requires W =/=K wRemove andBool W =/=K wFree andBool W =/=K wNone
  rule worldOne(wFree) => worldRest(wFree)   // the stated value, whether or not a one-value fact is written
  rule worldOne(wNone) => hNone
  rule [t778-ffi-free-unit]: worldRest(wFree) => hDotK
  rule [t468-world-rest]: worldRest(W) => hRest requires W =/=K wFree andBool W =/=K wNone andBool W =/=K wUnif andBool W =/=K wRemove
  // IO.remove declared function{}() without its one-value fact: kk:t787-io-world-results's point
  // (its (1), (4); kk:t771-io-world-hooks (11), (13); k-rust-a8, 2026-12-11, DEEPREVIEW Q32 (b)), so
  // wIo's answer, decided by t787's row io-world-results, and t787's mutants' edits reach it.
  rule [t787-remove-not-total]: worldRest(wRemove) => worldRest(wIo)
  // UNIFICATION's seven, at a declaration with or without sort parameters (KDPARAM, section 16):
  // kk:t789-unification-world-results (5) takes t468's point with t468's readings, decided rest by
  // t468's registry row; a rule of its own so that each of t789's readings has its own edit.
  rule [t789-unification-rest]: worldRest(wUnif) => hRest
  rule worldRest(wNone) => hNone   // no hook of the set: hookArgs gives hargsWorld at none

  // A world hook at a result sort that holds none of the values K's text allows it
  // (kk:t207-hook-result-sort [ruling.kore] (2), its result-side sentence; k-rust-a8, 2026-12-11,
  // DEEPREVIEW Q31 (a), K41-01). The hooks read here are those whose values K's text states as cases
  // (kk:t771-io-world-hooks statement (2), (3)): IO.open and IO.tell (an Int or an IOError),
  // IO.getc (an Int, #EOF or an IOError), IO.read (a String or an IOError), IO.putc, IO.write and
  // IO.close (.K where they succeed, an IOError where they fail), IO.time (an Int) and IO.remove
  // (.K or an IOError; t771 (11)). A hook whose entry states no value beyond a sort that may hold
  // any element of K (KREFLECTION.configuration and fresh, kk:t775-kreflection-world (4); IO.seek,
  // IO.lock, IO.system, ...) is not read here: what its value may be at another sort no sentence says.
  // Each of those values is an element of one of K's sorts: of an INT.Int or STRING.String domain,
  // of SortK{} (.K), or of K's IOError (#EOF among its constructors). The test reads a declared result
  // sort R that certainly holds none: R has no sort parameter, no attribute (so no sort hook, no
  // hasDomainValues{}()), is neither SortK{} nor SortKItem{}, has no sort below it and none above it
  // in the closed subsort relation (so no injection puts another sort's element in R, and R is below
  // no sort of K's), and no symbol of the text carries constructor{}() at R (so R is not a sort the
  // text builds as one of K's, its IOError among them: svNoCtorAt, section 3). Such an R holds no
  // element any of K's sorts holds, so the library operation's graph at the declared sorts holds no
  // pair at any argument. A sort that may hold some of the values but not all, t207 [ruling.kore] (2)
  // does not rule; a sort the test does not certainly clear keeps the rules above, as before; and a
  // declaration with sort parameters (KDPARAM, section 16) is not tested here (a limit, recorded).
  // Under hook-carries, the registry's decided default (parameter hook-at-declared-sort), the
  // application has no value where no one-value fact is written: rule [t207-world-off-sort-no-value].
  // Where the fact is written, the text has no model (above) and the unnamed application stands.
  // The alternative, taken (MUTATIONS.toml): t207-world-off-sort-rest-taken, t207's rest at (7), the
  // residual as before.
  rule worldOffHook("IO.open")   => true
  rule worldOffHook("IO.tell")   => true
  rule worldOffHook("IO.getc")   => true
  rule worldOffHook("IO.read")   => true
  rule worldOffHook("IO.putc")   => true
  rule worldOffHook("IO.write")  => true
  rule worldOffHook("IO.close")  => true
  rule worldOffHook("IO.time")   => true
  rule worldOffHook("IO.remove") => true
  rule worldOffHook(_) => false [owise]
  rule worldOff(Fu, At, Sy, H, F:KoreSymbolId) => worldOffHook(H) andThenBool worldOffDecl(Fu, At, Sy, Sy:Map [ F ] orDefault F)
  rule worldOffDecl(Fu, At, Sy, sym(.KoreSortVars, _:KoreSorts, R:KoreSort, _)) => worldResOff(Fu, At, Sy, R)
  rule worldOffDecl(_, _, _, _) => false [owise]
  rule worldResOff(Fu, At, Sy, `kore'Sort'App`(N:KoreId, .KoreSorts))
    => `kore'Sort'App`(N, .KoreSorts) =/=K kitemSort()
       andBool `kore'Sort'App`(N, .KoreSorts) =/=K `kore'Sort'App`(#token("SortK", "KoreId"), .KoreSorts)
       andBool sortValueless(At, N)   // no hook{}("H"), no hasDomainValues{}(); any other attribute states nothing (A2R-01, A2RR-01)
       andBool subNone(Fu, `kore'Sort'App`(N, .KoreSorts))
       andBool notBool schemaAny in Fu
       andBool notBool sortHasAbove(`kore'Sort'App`(N, .KoreSorts)) in Fu
       andBool svNoCtorAt(At, Sy, `kore'Sort'App`(N, .KoreSorts), symIds(At))
  rule worldResOff(_, _, _, _) => false [owise]
  rule worldOffArgs(noWhy) => hargsWorldOff
  rule worldOffArgs(why(A:Answer)) => hargsStop(A)
  rule unnTotal(true, hargsWorldOff) => hargsWorldOne   // the fact written: no model, the unnamed application beside it (above)
  rule unnTotal(false, hargsWorldOff) => hargsWorldOffRest
  rule [t207-world-off-sort-no-value]: hookBy(true, _, _, hargsWorldOffRest) => vals(.List)

  // ---------------------------------------------------------------- IOUNIT: IO.log and IO.traceTerm, .K at every argument
  //
  // kk:t740-io-logtofile-trace-unit (settled): #logToFile(N, V) (IO.log) is .K at every two strings,
  // the empty string included ((1)); #trace(I) and #traceK(K) (both IO.traceTerm) are .K at every
  // KItem and at every K ((3), (4)). The writing to a file and the printing are effects beside the
  // value, which the value does not depend on ((2)), so the value is stated at the argument with no
  // case left to the world: HOOK-PLAN section 7's first case, as FFI.free's (KKWORLD's wFree), but
  // these hooks are not world-dependent in their value (N1 classes them P, not W), so they are not of
  // worldClass's set and have a route of their own (unitHook, read by h1Sym and hookArgs). .K is the
  // empty sequence dotk{}() (kk:t104-kseq-attributes), written only where the text declares
  // dotk{}() : SortK{} (dotkDecl) and the symbol at a signature at which K's text states the hook
  // (kk:t405-hook-attribute [ruling.kore] (2)): IO.log at (String, String) : K (domains.md:2669),
  // String by its sort hook, and IO.traceTerm at (KItem) : K and at (K) : K (domains.md:2689-2690),
  // SortK{} and SortKItem{} by name (kk:t453-k-kitem-sort-hooks [ruling.kore] (2)), with no sort
  // parameter and function{}() (unitDecl). At another declaration kore.k does not read the symbol,
  // and it keeps the gate's ticket. The value is the same at every argument, so the arguments are not
  // read as literals: each must be one element (valuesIn, as KKWORLD reads them), else valuesIn's answer
  // stops the run; an argument with no value leaves none (hookApp at argNone, kk:t30-hooks-strict's
  // point taken as at every H1 hook), and a sentence of the text that applies the symbol is
  // hookBy's (HOOKSENT: the hook's answer, which no sentence blocks). The value is stated whether or not a one-value fact is written (t740 (1):
  // the prose, beside total). Rule [t740-log-trace-unit]. Control: c1302-io-t740-log-trace-unit.
  rule unitHook(H) => H ==String "IO.log" orBool H ==String "IO.traceTerm"
  rule unitSym(Sy, At, F:KoreSymbolId)
    => unitHook(hookOf(At, F)) andBool unitDecl(At, hookOf(At, F), Sy:Map [ F ] orDefault F) andBool dotkDecl(Sy) andBool fnAttr(At, F)
    requires F in_keys(Sy)
  rule unitSym(Sy, _, F:KoreSymbolId) => false requires notBool F in_keys(Sy)
  rule unitDecl(At, H, sym(.KoreSortVars, `kore'Sorts`(A:KoreSort, `kore'Sorts`(B:KoreSort, .KoreSorts)), R:KoreSort, _))
    => sigSort(At, A, "STRING.String") andBool sigSort(At, B, "STRING.String") andBool R ==K `kore'Sort'App`(#token("SortK", "KoreId"), .KoreSorts)
    requires H ==String "IO.log"
  rule unitDecl(_, H, sym(.KoreSortVars, `kore'Sorts`(A:KoreSort, .KoreSorts), R:KoreSort, _))
    => (A ==K `kore'Sort'App`(#token("SortKItem", "KoreId"), .KoreSorts) orBool A ==K `kore'Sort'App`(#token("SortK", "KoreId"), .KoreSorts))
       andBool R ==K `kore'Sort'App`(#token("SortK", "KoreId"), .KoreSorts)
    requires H ==String "IO.traceTerm"
  rule unitDecl(_, _, _) => false [owise]
  rule unitArgs(noWhy) => hargsUnit
  rule unitArgs(why(A:Answer)) => hargsStop(A)
  rule hookBy(true, H, R:KoreSort, hargsUnit) => encodeH(R, unitValue(H))
  rule hookUnnamedBy(H, hargsUnit) => unitValue(H) ==K hUnnamed   // its head's one value (section 12)
  rule [t740-log-trace-unit]: unitValue(H) => hDotK requires unitHook(H)
  rule unitValue(H) => hNone requires notBool unitHook(H)   // no hook of the set: hookArgs gives hargsUnit at none

  // ---------------------------------------------------------------- PRINTKORE: KREFLECTION.printKORE, one unnamed String at each term
  //
  // kk:t741-kreflection-unparsekore. #unparseKORE (hook KREFLECTION.printKORE, domains.md:2393) is
  // declared at every sort of its argument, of sort String, function and not total: in each model
  // #unparseKORE(T) is one String or nothing, the same at every occurrence at one T (t741 (1)). K's text
  // describes it, "Takes a K term and converts it to a string" (domains.md:2373; t741 (2)), so it is no
  // hook of HOOK-UNDESCRIBED's undClass; and no sentence names the string at any term, nor says that
  // two terms give two strings (t741 (3)). So the attribute states nothing beyond the declaration
  // (kk:t405-hook-attribute A), and no signature is tested: the answer is the same at every sort. Two
  // cases, by the Bool hookApp gives unnTotal (oneValueWhy: a written one-value fact, as kompile writes
  // for a symbol declared total):
  //   one value stated: exactly one String, which no sentence names (kk:t296-total-silent-hook): the
  //     unnamed application, hUnnamed (rule t296-printkore-unnamed);
  //   none stated, the symbol a function: at most one String, and whether there is one is
  //     kk:t468-rand-uuid-results's point at a further hook (t741 (4)), with t468's readings, decided
  //     by t741's own registry row unparsekore-results, default any-member (kcore/open-points.toml): one
  //     String at each term, the same at every occurrence, unnamed, so the unnamed application too (rule
  //     t741-unparsekore-any-member). hookUnnamedBy (section 12) reads the same value as the head's one
  //     value, so an application a later step inspects is one element. #sort and getsymbol
  //     (kk:t792-kreflection-sort-getsymbol) and categoryChar (kk:t793-string-category-results), at the
  //     same point, are rest by their own rows: the section's sentence names #unparseKORE among the
  //     functions it recommends and says it converts a term (domains.md:2366-2373), and leaves those out.
  //   The alternatives (MUTATIONS.toml), each one edit of t741-unparsekore-any-member, which both the
  //     value and hookUnnamedBy read: t741-closure-none-taken (no value at any term, hNoValue) and
  //     t741-rest-taken (a residual of unknown definedness, hRest).
  // The value is the same at every term, so the argument is not read as a literal: it must be one
  // element (valuesIn, as undArgs reads it), else valuesIn's answer stops the run (hargsStop); an
  // argument with no value leaves none (hookApp at argNone); a sentence of the text that applies the
  // symbol is hookBy's (HOOKSENT: the hook's answer, which no sentence blocks). The declaration: hook{}("KREFLECTION.printKORE") and function{}(),
  // with no sort parameter (printSym, read by h1Sym and hookArgs), or K's own {Sort} declaration at each
  // instance (section 16, KDPARAM, silentParamHook), where the head's one value is read by printHeadAt
  // (section 16, beside oneValueAt's readers) from the same value. One without function{}() keeps the
  // gate's ticket. Controls: c994-kdundesc-described-unread-ticket, c2105-kdt741print-dropped,
  // c2106-kdt741print-instance.
  rule printHook(H) => H ==String "KREFLECTION.printKORE"
  rule printSym(Sy, At, F:KoreSymbolId)
    => printHook(hookOf(At, F)) andBool undDecl(Sy:Map [ F ] orDefault F) andBool fnAttr(At, F)
    requires F in_keys(Sy)
  rule printSym(Sy, _, F:KoreSymbolId) => false requires notBool F in_keys(Sy)
  rule printArgs(noWhy) => hargsPrintIn
  rule printArgs(why(A:Answer)) => hargsStop(A)
  rule unnTotal(B, hargsPrintIn) => hargsPrint(B)
  rule hookBy(true, _, R:KoreSort, hargsPrint(B)) => encodeH(R, printValue(B))
  rule hookUnnamedBy(_, hargsPrint(B)) => printValue(B) ==K hUnnamed   // its head's one value (section 12)
  rule [t296-printkore-unnamed]: printValue(true) => hUnnamed
  rule [t741-unparsekore-any-member]: printValue(false) => hUnnamed

  // ---------------------------------------------------------------- LOGSTRING: IO.logString, one unnamed K at each string
  //
  // kk:t524-io-log-string (settled): #log(S) (IO.logString, domains.md:2678) is declared function and
  // total, and no sentence of K's text names its value at any string: the paragraph says how a string
  // is logged, an effect, and .K is stated of #logToFile and #trace (IOUNIT, above), not of #log; neither
  // impure nor returnsUnit is described by any sentence (t524 (2)-(5)). So the attribute states nothing
  // beyond the declaration (kk:t405-hook-attribute A), and, the value being unstated at every argument,
  // the symbol convention adds nothing at any sort: no signature is tested, the answer the same at every
  // declaration with no sort parameter and function{}() (logStrSym, read by h1Sym and hookArgs), as at
  // PRINTKORE. Two cases, by the Bool hookApp gives unnTotal (oneValueWhy: a written one-value fact, as
  // the functional axiom kompile writes for a symbol declared total, or total{}() beside function{}(),
  // rule [t465-bridge-attributes-signature]):
  //   one value stated: exactly one K, which no sentence names (t524's statement;
  //     kk:t296-total-silent-hook (1), (3)): the unnamed application, hUnnamed (rule
  //     t524-log-string-unnamed);
  //   none stated, the symbol a function: at most one value, and the text's own declaration does not
  //     say it has one, so whether it has one is kk:t468-rand-uuid-results's point, which
  //     kk:t851-io-log-string-not-total takes at IO.logString (DEEPREVIEW Q26 (b), carried to IO.logString
  //     by k-rust-a8, 2026-12-11, K114: the hook is described, so kk:t405-hook-attribute (14) does not
  //     route it), decided rest by its registry row log-string-not-total-results: a residual of unknown
  //     definedness, hRest (rule t851-log-string-rest), which denotes exactly the application's values.
  // The value is the same at every string, so the argument is not read as a literal: it must be one
  // element (valuesIn), else valuesIn's answer stops the run (hargsStop); an argument with no value
  // leaves none (hookApp at argNone); a sentence of the text that applies the symbol is hookBy's
  // (HOOKSENT: the hook's answer, which no sentence blocks). A declaration with sort parameters, or without function{}(), keeps the gate's ticket.
  // The alternative, a probe (MUTATIONS.toml): t524-returnsunit-unit-probe-taken, returnsUnit read as
  // stating .K, t524 (5)'s step most open to reversal; t851's readings closure-none and any-member at
  // t851-log-string-rest (t851-closure-none-taken, t851-any-member-taken).
  // Controls: c1121-world-t524-log-remove-unnamed, c4000-hook-t524-log-string-rest,
  // c4001-hook-t468-log-string-defined (go => c(lg("A")), c(X) => d: d conditioned on lg("A")),
  // c4002-hook-t524-log-string-dotk-declared (the probe's killer: dotk{}() declared, so .K is writable).
  rule logStrHook(H) => H ==String "IO.logString"
  rule logStrSym(Sy, At, F:KoreSymbolId)
    => logStrHook(hookOf(At, F)) andBool undDecl(Sy:Map [ F ] orDefault F) andBool fnAttr(At, F)
    requires F in_keys(Sy)
  rule logStrSym(Sy, _, F:KoreSymbolId) => false requires notBool F in_keys(Sy)
  rule logStrArgs(noWhy) => hargsLogStrIn
  rule logStrArgs(why(A:Answer)) => hargsStop(A)
  rule unnTotal(B, hargsLogStrIn) => hargsLogStr(B)
  rule hookBy(true, _, R:KoreSort, hargsLogStr(B)) => encodeH(R, logStrValue(B))
  rule hookUnnamedBy(_, hargsLogStr(B)) => logStrValue(B) ==K hUnnamed   // its head's one value (section 12)
  rule [t524-log-string-unnamed]: logStrValue(true) => hUnnamed
  rule [t851-log-string-rest]: logStrValue(false) => hRest

  // ---------------------------------------------------------------- JSONK: JSON.json2string at the terms of K's JSON sort
  //
  // JSON2String(JSON) (hook JSON.json2string, json.md:43) is a function, not total: at most one value
  // at each argument. kk:t475-json-string-conversions (settled) states one value, a string no sentence
  // names, at each term of the JSON sort as JSON-SYNTAX declares it for which JSON's syntax has a string
  // (its (2)-(4): null, a String, an Int, a finite Float, a Bool, a list of such values, an object of
  // entries of a string key and such a value; JSON2String(null), JSON2String([ 1 , "a" ]) and
  // JSON2String({ "k" : true }) among them). kk:t795-json2string-non-json-term asks whether there is a
  // value at a term JSON's syntax has no string for: an infinite or NaN Float (JSON excludes both as
  // numbers, t475 (4)), an entry standing alone (no kind of JSON value), and a term holding such a
  // Float as a part (t795 (6); t475's statement names "one holding an infinite or NaN Float" among the
  // terms it leaves to t795). The registry decides converted (parameter json2string-non-json-term):
  // one string no sentence names there too. At a Float part the decided answer is that string whether
  // or not the conversion of a whole is read from its parts' (t795 (6)): read so, it is t795's point,
  // decided converted; read otherwise, nothing contests json.md:35-37 there ((4)), which states the
  // same value. So both classes give the unnamed application itself, one element (unnamedValue, as
  // kk:t14-total-no-equation's shape gives an uncovered function: hUnnamed, rules
  // [t475-json2string-unnamed] and [t795-json2string-converted]). syntax, t795's text-reading mutant
  // t795-syntax-taken, gives no value at t795's class (hNoValue). rest, t795-rest-taken, is a residual
  // (hRest): converted's end where nothing inspects it (c1531), told apart where a step drops it (c1880).
  // A text whose only addition to the JSON sort is a subsort production from a sort with a constructor
  // of its own, syntax JSON ::= Foo with syntax Foo ::= foo(), is kk:t803-json-sort-subsort-only's
  // point: a subsort production is no constructor production of result sort JSON (t803 (2)), and the
  // registry decides own-sort-productions (parameter json-subsort-extension): the text is unextended
  // and t475 and t795 hold in it as at every unextended text (jsonSubOwn; rule
  // [t803-json-subsort-own-sort-productions]). inherited-constructors, the mutation
  // t803-inherited-constructors-taken, sets json.md:35-37 aside for the whole text, so no sentence
  // states JSON2String's value at any term of it, kk:t13-fn-no-equation's point, decided rest: the
  // residual (jRest, hRest). In such a text an injected term of Foo, inj{Foo, JSON}(foo(...)) with foo a
  // constructor of Foo, is a term of the unextended sort that JSON's syntax has no string for, foo
  // being none of a JSON value's kinds: t795's class (t803 (5), t795 (4)(a), (6)), decided converted,
  // one string no sentence names, alone or as a part (rule [t795-t803-json2string-injected-converted],
  // jNon). Where t795 (4)(a) is reversed nothing contests json.md:35-37 there, which states the same
  // value. The constructor's arguments do not matter: the term is an element of Foo injected whatever
  // they are. syntax at this site, the mutant t795-syntax-taken-injected, gives no value there (jNoVal).
  // A text with a constructor of its own at JSON, JSONs or JSONKey (t475 (7), k-rust-a8's Q33; json.md:35-36's assumption set aside:
  // jsonExtSyms) states no value at any term: t468's rest unless the one-value fact is written (jExt,
  // [t475-json2string-extended-declared], lane COLLRESID3). Not ruled, so the ticket
  // unsupported:json-arg (jOut): a text with no constructor of its own extended by a subsort t803 does not
  // rule (jsonExtSubs; [t475-json2string-constructor-text-subsorts]);
  // [ "k" : true ], an entry where a value stands (t795 (6); kk:t834-json2string-object-non-entry (5)
  // names it and does not rule it), an entry as an entry's value among them; a Float literal whose
  // readings part on whether it has a value (fMaybe; a thin format's literal is t795's class,
  // [t795-json2string-thin-format-literal]); and any value that is no term of JSON-SYNTAX's constructors over literals (an unnamed
  // value, a residual).
  //   An object one of whose items is no entry, { 1 } (kk:t834-json2string-object-non-entry): a term of
  // the unextended sort (t834 (1)) that no JSON object of RFC 8259 is (t834 (2)), where json.md:35-37
  // and json.md:8-12 contest each other (t834 (3)). The registry decides t834 (parameter
  // json2string-object-non-entry, default converted): JSON2String has a value there, one string no
  // sentence names, the unnamed application (jObjNon, rule [t834-json2string-object-non-entry-converted]).
  // Its existence basis is that decided reading (basis (c), k-rust-a8's ruling of 2026-12-01 23:50), so
  // a strict end there is open on t834. t834 (5) puts every object holding an item that is no entry in
  // the class ({ 1, "k" : 2 }, { [ ] }), and a whole holding such an object as a part ([ { 1 } ], { "k" : { 1 } }; t834 (5), k-rust-a8's Q34), which jsonJoin carries jObjNon to; the item itself is read as a value is (jsonVal), so an item
  // kore.k does not read keeps the ticket, unless an own item of the object is no entry, which makes the
  // object t834's whatever its other parts are ([t834-json2string-object-non-entry-whole]). Its alternative syntax, the mutation
  // t834-syntax-taken, gives no value there (hNoValueDecided). An array holding an entry, which t834 (5)
  // names and does not rule, keeps the ticket (jsonValAt's owise).
  //   The symbol: hooked JSON.json2string, function{}(), at (SortJSON{}) : S with no sort parameter,
  // SortJSON{} declared with no hook attribute and read by its whole name
  // (kk:t798-hookless-library-sort-recognition [ruling.kore] (2), (4)), S declared with STRING.String's
  // sort hook (jsonSym, read by h1Sym and hookArgs). At another declaration kore.k does not read it, and
  // it keeps the gate's ticket.
  //   The constructors: JSON-SYNTAX's null, entry, object and list at SortJSON{}, and the cons and nil of
  // JSONs (List{JSON, ","}, json.md:21-27) at SortJSONs{}, the sorts JSONs and JSONKey read by their KORE
  // names, Sort followed by the K name (t798 reason (4)). A symbol is one of them where its id is the
  // one kompile writes for it (Lbl followed by the mangled klabel), whatever its symbol'Kywd' holds, and
  // it is declared at the library's signature with no attribute ctorExcluded reads (jsonCtor). Which
  // symbol is the library's constructor is kk:t790-hook-constant-recognition's point (t790 (9),
  // kk:t798 (7)): where the marks agree every reading gives that constructor; where they part the
  // decided default by-id gives the one the id names ([t790-json-by-id]); a symbol whose id names none
  // is none of JSON-SYNTAX's, and the term no term of the unextended sort kore.k reads (jcNone, the
  // ticket). A String, Int, Float or Bool is an injection of a
  // \dv of a sort declared with that domain's sort hook, below SortJSON{} in the closed subsort relation
  // (subBelow); a key one of a String \dv below SortJSONKey{}.
  //   The unextended sort (jsonExtSyms false, jsonExtSubs false): no symbol of result SortJSON{}, SortJSONs{} or SortJSONKey{}
  // that ctorExcluded does not exclude (a constructor) other than JSON-SYNTAX's six, and no sort below
  // SortJSON{} other than the four domains' sorts and t803's sorts (a sort with a constructor of its
  // own, ctorSelected at that result sort, not above SortJSON{}: jsonOwnSort) with a written subsort
  // axiom into SortJSON{} (writtenPairs, [t803-json-subsort-written]), none below SortJSONKey{} but a
  // String sort, none below SortJSONs{} (the closed relation's subBelow items).
  // t803 (6) rules no other subsort: from a sort with no constructor, into JSONKey or JSONs, or with
  // syntax Foo ::= JSON beside it; each keeps the ticket.
  //   The argument must be one element (valuesIn), else valuesIn's answer stops the run; an argument
  // with no value leaves none (hookApp at argNone); a sentence of the text that applies the symbol is
  // hookBy's (HOOKSENT: the hook's answer, which no sentence blocks). The value is stated whether or not a one-value fact is written (t475 (2), the
  // prose). Controls: c6206-kdjsonk-t795-thin-infinity, c6208-kdjsonk-t795-entry-value-entry,
  // c6209-kdjsonk-t834-object-array-item, c6210-kdjsonk-t475-ctor-text-subsort,
  // c6211-kdjsonk-t803-subsort-below-foo, c1530-jsonk-t475-json2string-unnamed, c1531-jsonk-t795-converted,
  // c1532-jsonk-object-value-ticket, c1800-kdt803-json-subsort-null, c1880-kdjsoninj-injected-converted.
  rule jsonHook(H) => H ==String "JSON.json2string"
  rule jsonSym(Sy, At, F:KoreSymbolId)
    => jsonHook(hookOf(At, F)) andBool jsonDecl(At, Sy:Map [ F ] orDefault F) andBool fnAttr(At, F)
    requires F in_keys(Sy)
  rule jsonSym(Sy, _, F:KoreSymbolId) => false requires notBool F in_keys(Sy)
  rule jsonDecl(At, sym(.KoreSortVars, `kore'Sorts`(A:KoreSort, .KoreSorts), R:KoreSort, _))
    => A ==K jsonSort(jsJ) andBool jsonSortDecl(At, #token("SortJSON", "KoreId")) andBool sigSort(At, R, "STRING.String")
  rule jsonDecl(_, _) => false [owise]
  // SortJSON is declared and carries no hook in hook's form (hookForm; another form states nothing,
  // ATTRFORM-2).
  rule jsonSortDecl(At, N:KoreId) => N in_keys(At) andBool notBool hookForm(At, N)
  // JSON-SYNTAX's three sorts, by their whole KORE names.
  rule jsonSort(jsJ)  => `kore'Sort'App`(#token("SortJSON", "KoreId"), .KoreSorts)
  rule jsonSort(jsJs) => `kore'Sort'App`(#token("SortJSONs", "KoreId"), .KoreSorts)
  rule jsonSort(jsJk) => `kore'Sort'App`(#token("SortJSONKey", "KoreId"), .KoreSorts)
  // JSON-SYNTAX's constructors, by both marks and the library's signature; jcNone for any other symbol.
  rule jsonCtor(Sy, At, G:KoreSymbolId)
    => jsonCtorBy(jsonKwCtor(decodeLit(kwOf(At, G))), jsonIdCtor(symString(G)), Sy:Map [ G ] orDefault G, notBool ctorExcluded(At, G))
    requires G in_keys(Sy)
  rule jsonCtor(Sy, _, G:KoreSymbolId) => jcNone requires notBool G in_keys(Sy)
  // Under t790's decided by-id (kk:t790-hook-constant-recognition [default]; t790 (9) at
  // JSON.json2string) the symbol is the constructor its id names, at the library's signature,
  // whatever symbol'Kywd' holds. Alternatives: by-kywd, t790-by-kywd-taken-json (the one symbol'Kywd'
  // names); rest, t790-rest-taken-json (one only where both marks name it, else jcNone).
  rule [t790-json-by-id]: jsonCtorBy(_, N, D, X) => jsonCtorIf(N, X andBool jsonCtorSig(D, N))
  rule jsonCtorIf(C, true) => C
  rule jsonCtorIf(_, false) => jcNone
  rule jsonKwCtor(decOk(S)) => jcNull   requires S ==String "JSONnull"
  rule jsonKwCtor(decOk(S)) => jcEntry  requires S ==String "JSONEntry"
  rule jsonKwCtor(decOk(S)) => jcObject requires S ==String "JSONObject"
  rule jsonKwCtor(decOk(S)) => jcList   requires S ==String "JSONList"
  rule jsonKwCtor(decOk(S)) => jcCons   requires S ==String "JSONs"
  rule jsonKwCtor(decOk(S)) => jcNil    requires S ==String ".List{\"JSONs\"}"
  rule jsonKwCtor(_) => jcNone [owise]
  rule jsonIdCtor(S) => jcNull   requires S ==String "LblJSONnull"
  rule jsonIdCtor(S) => jcEntry  requires S ==String "LblJSONEntry"
  rule jsonIdCtor(S) => jcObject requires S ==String "LblJSONObject"
  rule jsonIdCtor(S) => jcList   requires S ==String "LblJSONList"
  rule jsonIdCtor(S) => jcCons   requires S ==String "LblJSONs"
  rule jsonIdCtor(S) => jcNil    requires S ==String "Lbl'Stop'List'LBraQuot'JSONs'QuotRBra'"
  rule jsonIdCtor(_) => jcNone [owise]
  rule jsonCtorSig(sym(.KoreSortVars, As:KoreSorts, R:KoreSort, _:Bool), C) => As ==K jsonCtorArgs(C) andBool R ==K jsonCtorRes(C)
    requires C =/=K jcNone
  // An entry that is no SymDecl is no constructor's signature, so jsonCtorBy answers jcNone, jsonCtor's
  // answer at an absent key (CASTS3, k-rust-a8's ruling 1 of 2026-12-04; a JCtor carries no ticket).
  // No text reaches it: the symbol map's writer invariant beside readSentence.
  rule jsonCtorSig(_, _) => false [owise]
  rule jsonCtorArgs(jcEntry)  => `kore'Sorts`(jsonSort(jsJk), `kore'Sorts`(jsonSort(jsJ), .KoreSorts))
  rule jsonCtorArgs(jcObject) => `kore'Sorts`(jsonSort(jsJs), .KoreSorts)
  rule jsonCtorArgs(jcList)   => `kore'Sorts`(jsonSort(jsJs), .KoreSorts)
  rule jsonCtorArgs(jcCons)   => `kore'Sorts`(jsonSort(jsJ), `kore'Sorts`(jsonSort(jsJs), .KoreSorts))
  rule jsonCtorArgs(_) => .KoreSorts [owise]   // null, nil (and none)
  rule jsonCtorRes(C) => jsonSort(jsJs) requires C ==K jcCons orBool C ==K jcNil
  rule jsonCtorRes(C) => jsonSort(jsJ) requires notBool (C ==K jcCons orBool C ==K jcNil)
  // Whether the text's JSON sort has constructors or subsorts of its own (t475 (7)).
  // The walks below are disjunctive folds: they visit the names in the text's order (symIds and
  // attrIds, section 2), never the open order of a map's keys_list, and stop at the first name that
  // decides. Each reaches the rest of the walk by one rule per value of the head's test (the By
  // functions), never as the skipped operand of an orElseBool, whose arguments (the symbol and
  // attribute maps, the facts) would leave its definedness an open condition of the run, a
  // short-circuit reading (ANDSC4, the file's header). A rule not taken discards nothing, and each
  // walk is total, so the value is the head's test orBool the rest's, as an orBool fold gives.
  rule jsonExtSyms(_, _, .List) => false
  rule jsonExtSyms(Sy:Map, At:Map, ListItem(F:KoreSymbolId) L:List) => jsonExtSymsBy(jsonExtSym(Sy, At, F), Sy, At, L)
  rule jsonExtSyms(Sy, At, ListItem(_) L) => jsonExtSyms(Sy, At, L) [owise]
  rule jsonExtSymsBy(true, _, _, _) => true
  rule jsonExtSymsBy(false, Sy:Map, At:Map, L:List) => jsonExtSyms(Sy, At, L)
  rule jsonExtSym(Sy, At, F:KoreSymbolId)
    => jsonAtSort(Sy:Map [ F ] orDefault F) andBool notBool ctorExcluded(At, F) andBool jsonCtor(Sy, At, F) ==K jcNone
    requires F in_keys(Sy)
  rule jsonExtSym(Sy, _, F:KoreSymbolId) => false requires notBool F in_keys(Sy)
  rule jsonAtSort(sym(.KoreSortVars, _, R:KoreSort, _)) => R ==K jsonSort(jsJ) orBool R ==K jsonSort(jsJs) orBool R ==K jsonSort(jsJk)
  rule jsonAtSort(_) => false [owise]
  // Each declared name N (a sort's, among the attribute map's keys) as the sort N{}: below one of the
  // three sorts in the closed relation (subBelow) where it is no sort that sort admits below it.
  // What each sort admits below it is stated by one rule per sort (jsonSubBad by the JSort), so the
  // test at one sort is never an operand a conditional discards at another: JSON's test reads the
  // facts (jsonOwnSort), and a discarded operand holding them leaves their definedness an open
  // condition of the run, which a backend that skips that operand never reads.
  rule jsonExtSubs(_, _, _, .List) => false
  rule jsonExtSubs(Sy:Map, At:Map, Fu:Set, ListItem(N:KoreId) L:List) => jsonExtSubsBy(jsonSubAt(Sy, At, Fu, `kore'Sort'App`(N, .KoreSorts)), Sy, At, Fu, L)
  rule jsonExtSubs(Sy, At, Fu, ListItem(_) L) => jsonExtSubs(Sy, At, Fu, L) [owise]
  rule jsonExtSubsBy(true, _, _, _, _) => true
  rule jsonExtSubsBy(false, Sy:Map, At:Map, Fu:Set, L:List) => jsonExtSubs(Sy, At, Fu, L)
  // JSON's test, the costly one (jsonOwnSort walks the symbols), is reached by one rule per value of
  // the cheaper tests (jsonSubAtBy, jsonSubBadBy), never as the operand of an andThenBool or
  // orElseBool: an operand they skip holding the facts (Fu, a Set) leaves its definedness an open
  // condition of the run, a short-circuit reading (ANDSC3, ANDSC4, the file's header). A rule not taken
  // discards nothing, so the value is (J andBool bad_J) orBool (Jk andBool bad_Jk) orBool Js as
  // before, and the walk is made only where it decides.
  //   JSON's test reads the written pairs (writtenPairs), not the closed relation: "extended" is read on
  // the written text, a production of result sort JSON beyond json.md:21-27
  // (kk:t803-json-sort-subsort-only (1)), and a written subsort axiom A < JSON is syntax JSON ::= A. A
  // sort below JSON only through t803's sort Foo (syntax Foo ::= Bar) adds no production of result sort
  // JSON, and t803 (6)'s first clause names as constructor-less the sort of syntax JSON ::= Foo itself.
  // JSONs's and JSONKey's tests keep the closed relation: every sort below JSONs, and a non-String sort
  // below JSONKey, is t803 (6)'s unruled case however it is reached.
  rule [t803-json-subsort-written]: jsonSubAt(Sy:Map, At:Map, Fu:Set, A:KoreSort)
    => jsonSubAtBy(subBelow(A, jsonSort(jsJs)) in Fu orBool (subBelow(A, jsonSort(jsJk)) in Fu andBool jsonSubBad(Sy, At, Fu, A, jsJk)),
                   subPair(A, jsonSort(jsJ)) in writtenPairs(At), Sy, At, Fu, A)
  rule jsonSubAtBy(true, _, _, _, _, _) => true
  rule jsonSubAtBy(false, false, _, _, _, _) => false
  rule jsonSubAtBy(false, true, Sy:Map, At:Map, Fu:Set, A:KoreSort) => jsonSubBad(Sy, At, Fu, A, jsJ)
  rule jsonSubBad(Sy:Map, At:Map, Fu:Set, A:KoreSort, jsJ) => jsonSubBadBy(jsonDomain(At, A), Sy, At, Fu, A)
  rule jsonSubBadBy(true, _, _, _, _) => false
  rule jsonSubBadBy(false, Sy:Map, At:Map, Fu:Set, A:KoreSort) => notBool jsonOwnSort(Sy, At, Fu, A)
  rule jsonSubBad(_, At, _, A:KoreSort, jsJk) => notBool domainSort(At, A, "STRING.String")
  rule jsonSubBad(_, _, _, _, jsJs) => true
  rule jsonDomain(At, A:KoreSort)
    => domainSort(At, A, "STRING.String") orBool domainSort(At, A, "INT.Int") orBool domainSort(At, A, "FLOAT.Float") orBool domainSort(At, A, "BOOL.Bool")
  // t803's sorts (kk:t803-json-sort-subsort-only (1), (2)): a sort A below SortJSON{} with a
  // constructor of its own, a symbol ctorSelected reads as a constructor at result sort A, and A not
  // above SortJSON{} (syntax Foo ::= JSON, t803 (6), is not ruled). jsonSubOwn: the text holds one,
  // no domain's sort.
  // As the walks above (ANDSC4), each costly test is reached by one rule per value of the cheap one,
  // never as an operand an andThenBool or orElseBool skips.
  rule jsonOwnSort(Sy:Map, At:Map, Fu:Set, A:KoreSort)
    => jsonOwnSortBy(notBool subBelow(jsonSort(jsJ), A) in Fu, Sy, At, A)
  rule jsonOwnSortBy(false, _, _, _) => false
  rule jsonOwnSortBy(true, Sy:Map, At:Map, A:KoreSort) => jsonOwnCtors(Sy, At, A, symIds(At))
  rule jsonOwnCtors(_, _, _, .List) => false
  rule jsonOwnCtors(Sy:Map, At:Map, A:KoreSort, ListItem(F:KoreSymbolId) L:List)
    => jsonOwnCtorsBy(ctorSelected(Sy, At, F) andBool jsonResIs(Sy:Map [ F ] orDefault F, A), Sy, At, A, L)
    requires F in_keys(Sy)
  rule jsonOwnCtors(Sy, At, A:KoreSort, ListItem(_) L) => jsonOwnCtors(Sy, At, A, L) [owise]
  rule jsonOwnCtorsBy(true, _, _, _, _) => true
  rule jsonOwnCtorsBy(false, Sy:Map, At:Map, A:KoreSort, L:List) => jsonOwnCtors(Sy, At, A, L)
  rule jsonResIs(sym(_, _, R:KoreSort, _), A:KoreSort) => R ==K A
  rule jsonResIs(_, _) => false [owise]
  rule jsonSubOwn(facts(Fu, _, _, At, Sy)) => jsonOwnSubs(Sy, At, Fu, attrIds(At))
  rule jsonOwnSubs(_, _, _, .List) => false
  rule jsonOwnSubs(Sy:Map, At:Map, Fu:Set, ListItem(N:KoreId) L:List)
    => jsonOwnSubsBy(subBelow(`kore'Sort'App`(N, .KoreSorts), jsonSort(jsJ)) in Fu andBool notBool jsonDomain(At, `kore'Sort'App`(N, .KoreSorts)),
                     Sy, At, Fu, `kore'Sort'App`(N, .KoreSorts), L)
  rule jsonOwnSubs(Sy, At, Fu, ListItem(_) L) => jsonOwnSubs(Sy, At, Fu, L) [owise]
  rule jsonOwnSubsBy(false, Sy:Map, At:Map, Fu:Set, _, L:List) => jsonOwnSubs(Sy, At, Fu, L)
  rule jsonOwnSubsBy(true, Sy:Map, At:Map, Fu:Set, A:KoreSort, L:List) => jsonOwnSort(Sy, At, Fu, A) orBool jsonOwnSubs(Sy, At, Fu, L)
  // The argument's class: jIn, a term JSON's syntax has a string for (t475); jNon, t795's class; jOut,
  // not ruled; jObjNon, t834's class. jsonJoin is commutative: jOut over jNoVal over jObjNon over jNon
  // over jIn. A whole holding both an object with an item that is no entry and t795's part ({ Infinity },
  // { 1, "k" : Infinity }, an entry standing alone whose value holds { 1 }) is t834's: t795 (6)'s "Not
  // ruled here" names a term whose JSON counterpart turns on the grammar of JSON's objects ({ 1 }), and
  // that exclusion takes the whole out of t795's class before its parts clause reaches it, so t834's
  // reading governs the whole; the Float inside is still t795's where the part is valued on its own
  // (k-rust-a8, 2026-12-11, DEEPREVIEW Q45 (a), K45-03, K143). Under the decided defaults (t795 and t834
  // both converted) the two classes give the unnamed application, so no end moves; only the -taken
  // mutants' answers at such a whole follow. jRest, the argument of a
  // text where no sentence states JSON2String's value (t803's inherited-constructors): no rule of kore.k
  // as written produces it, and jsonJoin never meets it (jsonSubRead reads the joined class). jNoVal, a
  // place JSON2String has no value at (t795's syntax at an injected term of t803's sort, the mutant
  // t795-syntax-taken-injected): no rule of kore.k as written produces it; a whole holding such a part
  // has none either.
  rule jsonJoin(jOut, _) => jOut
  rule jsonJoin(jIn, C) => C
  rule jsonJoin(jNon, C) => #if C ==K jOut orBool C ==K jNoVal orBool C ==K jObjNon #then C #else jNon #fi
  rule jsonJoin(jNoVal, C) => #if C ==K jOut #then jOut #else jNoVal #fi
  rule jsonJoin(jObjNon, C) => #if C ==K jOut orBool C ==K jNoVal #then C #else jObjNon #fi
  rule jsonTop(facts(Fu, Di, In, At, Sy), `kore'App`(G:KoreSymbolId, .KoreSorts, `kore'Patterns`(K:KorePattern, `kore'Patterns`(V:KorePattern, .KorePatterns))))
    => jsonJoin(jsonKey(facts(Fu, Di, In, At, Sy), K), jsonEntryAlone(jsonVal(facts(Fu, Di, In, At, Sy), V)))   // an entry standing alone: t795's
    requires jsonCtor(Sy, At, G) ==K jcEntry
  // An entry standing alone is t795's whatever its value: it is none of a JSON value's kinds
  // (kk:t795-json2string-non-json-term (2), (4)(a)), and t795 (6) puts "an entry standing alone" in the
  // class with no condition on its value. So a value the class reads as not ruled at its own level
  // (jOut: an entry, an array holding one) leaves the whole t795's; the argument is one element
  // (valuesIn), so that value is defined. A value of t834's class keeps the whole t834's (k-rust-a8's
  // Q45 (a), jsonJoin), and one with no value (jNoVal) leaves none.
  rule [t795-json2string-entry-alone-whatever-value]: jsonEntryAlone(jOut) => jNon
  rule jsonEntryAlone(C:JCls) => jsonJoin(jNon, C) [owise]
  rule jsonTop(Fa, P:KorePattern) => jsonVal(Fa, P) [owise]
  rule jsonVal(facts(Fu, Di, In, At, Sy), `kore'App`(G:KoreSymbolId, .KoreSorts, Ps:KorePatterns))
    => jsonValAt(facts(Fu, Di, In, At, Sy), jsonCtor(Sy, At, G), Ps)
  rule jsonVal(facts(Fu, _, _, At, Sy), `kore'App`(G:KoreSymbolId, `kore'Sorts`(A:KoreSort, `kore'Sorts`(B:KoreSort, .KoreSorts)), `kore'Patterns`(\dv { D:KoreSort } ( L:KoreString ), .KorePatterns)))
    => jsonLit(At, A, litOf(At, A, L))
    requires injSym(Sy, At, G) andBool B ==K jsonSort(jsJ) andBool D ==K A andBool subBelow(A, B) in Fu
  // An injection into SortJSON{} from t803's sort A (jsonOwnSort: a sort with a constructor of its own,
  // no domain's sort) of a term whose head F is a constructor of A: t795's class, as at an infinite
  // Float (the comment above, t803 (5)). A text holding such a sort is unextended only by t803's
  // decided own-sort-productions (jsonSubOwn, jsonSubRead), else jsonArgsBy answers the ticket.
  rule [t795-t803-json2string-injected-converted]: jsonVal(facts(Fu, _, _, At, Sy), `kore'App`(G:KoreSymbolId, `kore'Sorts`(A:KoreSort, `kore'Sorts`(B:KoreSort, .KoreSorts)), `kore'Patterns`(`kore'App`(F:KoreSymbolId, .KoreSorts, _:KorePatterns), .KorePatterns))) => jNon
    requires injSym(Sy, At, G) andBool B ==K jsonSort(jsJ) andBool subBelow(A, B) in Fu andBool notBool jsonDomain(At, A)
     andBool jsonOwnCtors(Sy, At, A, ListItem(F))
     andBool jsonOwnSort(Sy, At, Fu, A)   // andBool, not andThenBool: the skipped operand would hold the facts (ANDSC4, the file's header)
  rule jsonVal(_, _) => jOut [owise]
  rule jsonValAt(_, jcNull, .KorePatterns) => jIn
  rule jsonValAt(Fa, jcObject, `kore'Patterns`(M:KorePattern, .KorePatterns)) => jsonObjAt(jsonNonEntry(Fa, M), jsonItems(Fa, M, true))
  rule jsonValAt(Fa, jcList, `kore'Patterns`(M:KorePattern, .KorePatterns)) => jsonItems(Fa, M, false)
  rule jsonValAt(_, _, _) => jOut [owise]   // an entry where a value stands ([ "k" : true ], an entry's value), or no constructor of JSON-SYNTAX's
  rule jsonItems(facts(Fu, Di, In, At, Sy), `kore'App`(G:KoreSymbolId, .KoreSorts, Ps:KorePatterns), B)
    => jsonItemsAt(facts(Fu, Di, In, At, Sy), jsonCtor(Sy, At, G), Ps, B)
  rule jsonItems(_, _, _) => jOut [owise]
  rule jsonItemsAt(_, jcNil, .KorePatterns, _) => jIn
  rule jsonItemsAt(Fa, jcCons, `kore'Patterns`(X:KorePattern, `kore'Patterns`(Xs:KorePattern, .KorePatterns)), true)
    => jsonJoin(jsonMember(Fa, X), jsonItems(Fa, Xs, true))
  rule jsonItemsAt(Fa, jcCons, `kore'Patterns`(X:KorePattern, `kore'Patterns`(Xs:KorePattern, .KorePatterns)), false)
    => jsonJoin(jsonVal(Fa, X), jsonItems(Fa, Xs, false))
  rule jsonItemsAt(_, _, _, _) => jOut [owise]
  rule jsonMember(facts(Fu, Di, In, At, Sy), `kore'App`(G:KoreSymbolId, .KoreSorts, `kore'Patterns`(K:KorePattern, `kore'Patterns`(V:KorePattern, .KorePatterns))))
    => jsonJoin(jsonKey(facts(Fu, Di, In, At, Sy), K), jsonVal(facts(Fu, Di, In, At, Sy), V))
    requires jsonCtor(Sy, At, G) ==K jcEntry
  // { 1 }: an object's item that is no entry, t834's class, joined with the item's own class as a value
  rule [t834-json2string-object-non-entry-class]: jsonMember(Fa, X:KorePattern) => jsonJoin(jObjNon, jsonVal(Fa, X)) [owise]
  // An object one of whose own items is no entry is t834's whatever its other parts are
  // (kk:t834-json2string-object-non-entry (5): "an object any of whose items is no entry", { [ ] }
  // among them; its converted consequence: "a value ... at every object holding an item that is no
  // entry"): JSON2String's value there rests on json.md:35-37 at the whole term, not on a part's own
  // conversion. So a part the class reads as not ruled at its own level (jOut: [ "k" : true ], an
  // entry where a value stands) leaves the object t834's; the argument is one element (valuesIn), so
  // the part is defined. An item is no entry where it is null, an object or a list of JSON-SYNTAX's,
  // or an injection (jsonNoEntry); an item kore.k does not read (an unnamed value) may be an entry,
  // and the object keeps its parts' class. A whole that holds such an object only as a part
  // ([ { 1 }, [ "k" : true ] ]) is t834's by the parts clause alone, where a part that is not ruled
  // still keeps the ticket (jsonJoin).
  rule [t834-json2string-object-non-entry-whole]: jsonObjAt(true, C:JCls) => #if C ==K jOut #then jObjNon #else jsonJoin(jObjNon, C) #fi
  rule jsonObjAt(false, C:JCls) => C
  rule jsonNonEntry(facts(Fu, Di, In, At, Sy), `kore'App`(G:KoreSymbolId, .KoreSorts, `kore'Patterns`(X:KorePattern, `kore'Patterns`(Xs:KorePattern, .KorePatterns))))
    => jsonNoEntry(facts(Fu, Di, In, At, Sy), X) orBool jsonNonEntry(facts(Fu, Di, In, At, Sy), Xs)
    requires jsonCtor(Sy, At, G) ==K jcCons
  rule jsonNonEntry(_, _) => false [owise]
  rule jsonNoEntry(facts(_, _, _, At, Sy), `kore'App`(G:KoreSymbolId, .KoreSorts, _:KorePatterns))
    => jsonCtor(Sy, At, G) ==K jcNull orBool jsonCtor(Sy, At, G) ==K jcObject orBool jsonCtor(Sy, At, G) ==K jcList
  rule jsonNoEntry(facts(_, _, _, At, Sy), `kore'App`(G:KoreSymbolId, `kore'Sorts`(_:KoreSort, `kore'Sorts`(_:KoreSort, .KoreSorts)), _:KorePatterns)) => injSym(Sy, At, G)
  rule jsonNoEntry(_, _) => false [owise]
  rule jsonKey(facts(Fu, _, _, At, Sy), `kore'App`(G:KoreSymbolId, `kore'Sorts`(A:KoreSort, `kore'Sorts`(B:KoreSort, .KoreSorts)), `kore'Patterns`(\dv { D:KoreSort } ( L:KoreString ), .KorePatterns)))
    => jsonKeyLit(litOf(At, A, L))
    requires injSym(Sy, At, G) andBool B ==K jsonSort(jsJk) andBool D ==K A andBool subBelow(A, B) in Fu andBool domainSort(At, A, "STRING.String")
  rule jsonKey(_, _) => jOut [owise]
  rule jsonKeyLit(dvLitStr(_)) => jIn
  rule jsonKeyLit(_) => jOut [owise]
  rule jsonLit(At, A:KoreSort, dvLitStr(_)) => jIn requires domainSort(At, A, "STRING.String")
  rule jsonLit(At, A:KoreSort, dvLitInt(_)) => jIn requires domainSort(At, A, "INT.Int")
  rule jsonLit(At, A:KoreSort, dvLitBool(_)) => jIn requires domainSort(At, A, "BOOL.Bool")
  rule jsonLit(At, A:KoreSort, dvLitFloat(fVal(_))) => jIn requires domainSort(At, A, "FLOAT.Float")
  rule jsonLit(At, A:KoreSort, dvLitFloat(fInf(_, _, _))) => jNon requires domainSort(At, A, "FLOAT.Float")
  rule jsonLit(At, A:KoreSort, dvLitFloat(fNaN(_, _))) => jNon requires domainSort(At, A, "FLOAT.Float")
  rule jsonLit(At, A:KoreSort, dvLitFloat(fOvf(_, _, _, _, _))) => jNon requires domainSort(At, A, "FLOAT.Float")   // an infinity (t90's overflow-to-infinity), as a token
  // A literal of a format with a field of 1 (fSome of ticketFloatFormat, the format's datum not
  // computed): kk:t141-float-thin-formats (settled) gives it a value, Infinity and NaN included. A token
  // Infinity or NaN there is t795's class, "a Float term of every infinite or NaN value, whatever its
  // precision suffix" (kk:t795-json2string-non-json-term (6)); a decimal literal there names a finite
  // value (t475's: a string of JSON's syntax) or an infinity (t795's), as its format's data give, which
  // the class needs no datum to bound: jNon, the join of jIn and jNon. Under the decided defaults each
  // gives one string no sentence names. A decimal's class under t795's other readings would need the
  // datum (RULINGS-NEEDED, POSTJSON).
  rule [t795-json2string-thin-format-literal]: jsonLit(At, A:KoreSort, dvLitFloat(fSome(T))) => jNon requires domainSort(At, A, "FLOAT.Float") andBool T ==String ticketFloatFormat()
  rule jsonLit(At, A:KoreSort, dvLitFloat(fThin(_, _, _))) => jNon requires domainSort(At, A, "FLOAT.Float")
  rule jsonLit(_, _, _) => jOut [owise]   // fMaybe, a past-range literal under t90's rest (fSome of ticketFloatRange), or no literal of the sort's domain
  // The argument read, and the value.
  // The text's own constructor at JSON, JSONs or JSONKey sets json.md:35-36's assumption aside whatever
  // its subsorts are (kk:t475-json-string-conversions's statement: "Of a text that declares a
  // constructor production of result sort JSON, JSONs or JSONKey ... this entry states nothing of either
  // hook", with no condition on the subsorts). A subsort t803 (6) leaves unruled cannot bear there: read
  // as no extension the text is still extended by its constructor, read as one it is extended twice. So
  // such a subsort keeps the ticket only in a text with no constructor of its own (jExt otherwise).
  // The three walks over the text's declarations (jsonExtSyms, jsonExtSubs and jsonSubOwn, ExtSyms,
  // ExtSubs and Own below) are functions of Fu, At and Sy alone, read through jsonTextOf (below), once
  // a context where one is kept (cost only; the Bools are the walks' own).
  rule [t475-json2string-constructor-text-subsorts]: jsonArgsIn(facts(Fu, Di, In, At, Sy), V:KorePattern, jsonText(ExtSyms:Bool, ExtSubs:Bool, Own:Bool))
    => jsonArgsBy(valuesIn(facts(Fu, Di, In, At, Sy), V), ExtSubs andBool notBool ExtSyms,
         jsonExtCls(ExtSyms, jsonSubRead(Own, jsonTop(facts(Fu, Di, In, At, Sy), V))))
  rule jsonArgsIn(_, _, _) => hargsStop(unsupported(ticketUnbuilt())) [owise]   // not reached: jsonArgs passes facts(..) and jsonTextOf gives a jsonText
  rule jsonArgs(facts(Fu, Di, In, At, Sy), `kore'Patterns`(V:KorePattern, .KorePatterns))
    => jsonArgsIn(facts(Fu, Di, In, At, Sy), V, jsonTextOf(facts(Fu, Di, In, At, Sy)))
  // The walks, read once a context (review r18 inv-triage, insert-unused-declarations: each
  // application of JSON2String walked every declared name three times, about 17,700 polls a run per
  // unused declaration at native/controls/c4319). jsonTextRead reads them as jsonArgs did; jsonCx
  // keeps its value in the context's At under jsonTextKey, a key no KORE name is (as hbMemoKey), with
  // the Fu and Sy it was read at, and jsonTextOf reads it back only at those same two. The walks read
  // At only at symOrderKey, attrOrderKey and subPairsKey (symIds, attrIds, writtenPairs), at the
  // names' attribute Lists and at the attribute indexes putAttrs writes (symHas, symHasNamed, hookIs,
  // fnAttr, kwOf, domainSort), every one written while the theory is read (putAttrs through symAttrs
  // and sortAttrs, withSymOrder, convWith), before the context is built, and none after it: every
  // other writer of At (the list beside idxIn, section 3 of kore-theory.k: eqAxKey, eqOffKey,
  // attrIdx(ovlInvIdx), cplKey, cplSortsKey, stepTermsKey, keptMemoKey, ovlMemoKey, evalShareKey,
  // hbMemoKey, differencesKey, schemaKey(F)) writes a key the walks never read, and the context's
  // later changes to Fu (cxUnder's meets, factInst's instances) give an Fu that is no longer the
  // memo's, so the walks are read again there. So at an equal Fu and Sy the
  // walks give the memo's Bools, and elsewhere jsonTextRead gives them as before (cost only; no value
  // changes). String2JSON's reader (s2jArgs, JSONS2J) reads the same three walks through jsonTextOf.
  // The memo is kept only in a text that declares the sort SortJSON{} (a key of At), which both hooks'
  // declarations name (jsonDecl, s2jDecl: jsonSortDecl), so a text without it pays no walk.
  rule jsonTextOf(facts(Fu, Di, In, At, Sy)) => jsonTextBy(At:Map [ jsonTextKey ] orDefault jsonTextKey, facts(Fu, Di, In, At, Sy))
  rule jsonTextOf(Fa) => jsonTextRead(Fa) [owise]   // not reached: jsonArgs passes facts(..)
  rule jsonTextBy(jsonMemo(MFu:Set, MSy:Map, T:JsonText), facts(Fu, _, _, _, Sy)) => T requires MFu ==K Fu andBool MSy ==K Sy
  rule jsonTextBy(_, Fa) => jsonTextRead(Fa) [owise]   // no memo, or one read at another Fu or Sy
  rule jsonTextRead(facts(Fu, Di, In, At, Sy))
    => jsonText(jsonExtSyms(Sy, At, symIds(At)), jsonExtSubs(Sy, At, Fu, attrIds(At)), jsonSubOwn(facts(Fu, Di, In, At, Sy)))
  rule jsonTextRead(_) => jsonText(false, false, false) [owise]   // not reached: jsonTextOf passes facts(..)
  rule jsonCx(ectx(facts(Fu, Di, In, At, Sy), E:Map, Q:Map, U:Set, Us, L))
    => jsonCxBy(#token("SortJSON", "KoreId") in_keys(At), ectx(facts(Fu, Di, In, At, Sy), E, Q, U, Us, L))
  rule jsonCx(Cx) => Cx [owise]   // not reached: the context is an ectx
  rule jsonCxBy(true, ectx(facts(Fu, Di, In, At, Sy), E:Map, Q:Map, U:Set, Us, L))
    => ectx(facts(Fu, Di, In, At:Map [ jsonTextKey <- jsonMemo(Fu, Sy, jsonTextRead(facts(Fu, Di, In, At, Sy))) ], Sy), E, Q, U, Us, L)
  rule jsonCxBy(_, Cx) => Cx [owise]
  // A text that declares a constructor of its own at JSON, JSONs or JSONKey (jsonExtSyms: a symbol
  // there recognised as none of JSON-SYNTAX's, t790's decided by-id) (COLLRESID3, k-rust-a8's ruling (2)
  // of 2026-12-02 on COLLRESID2). The hook gives the operation "at every argument at which K's text
  // states its value, and nothing else" (kk:t405-hook-attribute A); K's text states JSON2String's value,
  // one string no sentence names, only at terms of the unextended sort (kk:t475-json-string-conversions
  // (2), (3); its (7) and statement: of a text that declares a constructor production of result sort JSON, JSONs or JSONKey (k-rust-a8's Q33) it states
  // nothing), and an element no production builds is unstated (kk:t761-library-constructor-sorts (5)).
  // So no sentence states a value there, and whether the application has one is
  // kk:t468-rand-uuid-results's point (kk:t405-hook-attribute (14); kk:t790-hook-constant-recognition
  // (9) at JSON.json2string), decided rest, unless a basis states existence: the class jExt, read as a
  // hook's point no sentence describes (hDeclSilent: the unnamed application where the symbol's
  // one-value fact is written, the residual where it is not). JSON2String is declared function and not
  // total (t475 (1)). A text extended only by subsorts t803 does not rule keeps unsupported:json-arg.
  rule [t475-json2string-extended-declared]: jsonExtCls(true, _) => jExt
  rule jsonExtCls(false, C:JCls) => C
  // In t803's text (jsonSubOwn), the argument's class as at an unextended text: own-sort-productions,
  // the registry's decided default (json-subsort-extension; kk:t803-json-sort-subsort-only (5)).
  rule [t803-json-subsort-own-sort-productions]: jsonSubRead(true, C:JCls) => C
  rule jsonSubRead(false, C:JCls) => C
  rule jsonArgs(_, _) => hargsStop(unsupported(ticketUnbuilt())) [owise]   // one argument, by the signature: none reaches it
  rule jsonArgsBy(why(A:Answer), _, _) => hargsStop(A)
  rule jsonArgsBy(noWhy, true, _) => hargsStop(unsupported(ticketJsonArg()))
  rule jsonArgsBy(noWhy, false, jOut) => hargsStop(unsupported(ticketJsonArg()))
  rule jsonArgsBy(noWhy, false, C:JCls) => hargsJson(C) requires C =/=K jOut
  rule hookBy(true, _, R:KoreSort, hargsJson(C:JCls)) => encodeH(R, jsonValue(C))
  rule hookUnnamedBy(_, hargsJson(C:JCls)) => jsonValue(C) ==K hUnnamed   // its head's one value (section 12)
  rule [t475-json2string-unnamed]: jsonValue(jIn) => hUnnamed
  rule [t795-json2string-converted]: jsonValue(jNon) => hUnnamed
  rule [t834-json2string-object-non-entry-converted]: jsonValue(jObjNon) => hUnnamed   // t834's decided converted (basis (c))
  rule jsonValue(jOut) => hNone   // jsonArgsBy gives hargsJson at no jOut
  rule jsonValue(jRest) => hRest   // kk:t13-fn-no-equation's point, decided rest: the residual
  rule [t468-json2string-extended-rest]: jsonValue(jExt) => hDeclSilent   // t468's rest unless the one-value fact is written (jsonExtCls, above)
  rule jsonValue(jNoVal) => hNoValueDecided   // t795's syntax: no value, a registry reading's (H2NONE2; reached under t795-syntax-taken-injected only)
  rule ticketJsonArg() => "unsupported:json-arg"

  // ---------------------------------------------------------------- JSONS2J: JSON.string2json at a String literal
  //
  // String2JSON(String) (hook JSON.string2json, json.md:45) is a function, not total: at most one value
  // at each argument. kk:t475-json-string-conversions (settled) states its domain, the Strings "written
  // in valid JSON" (json.md:34-35): at such a String, one value, a term of the JSON sort no sentence
  // names (t475 (2), (4): String2JSON("null")); at any other, none (t475 (6): String2JSON("") and
  // String2JSON("NaN") denote nothing, "not defined", domains.md:14-15). Which Strings are written in
  // valid JSON is a condition on a String's code points alone (kk:t838-string2json-valid-text-grammar
  // (1)), that they are one JSON text of RFC 8259's and ECMA-404 2nd edition's one grammar, settled at
  // every edge of it by t838 and by kk:t805-json-valid-text-edges (repeated names, a number past
  // binary64's range and an escaped lone surrogate are written in valid JSON, t805 (2)-(4)).
  //   kore.k decides that condition itself, by jsonValid below: a recogniser of t838's grammar written
  // in K over the String's code points (STRING's lengthString, substrString and ordChar, which kore.k
  // evaluates everywhere), with no host hook. The implementation under test supplies no part of the
  // meaning. Two cases, two rules by that Bool, apart (s2jValue):
  //   valid (true): one term no sentence names, the unnamed application itself, one element
  //     (hUnnamed, kk:t14-total-no-equation's shape, as JSONK's [t475-json2string-unnamed] gives
  //     JSON2String), rule [t475-t838-string2json-valid-unnamed]. Which term is a hypothesis, not a
  //     reading (t475 (4), t805 (2)-(4), t838 (12)), so no term is read;
  //   not valid (false): no value, stated by the settled t475 (6) (hNoValueStated, as at t466's and
  //     t470's off-syntax strings; DEEPREVIEW K136), so hookNoValueIn reads it beside the symbol's
  //     one-value fact: where one is stated the text has no model (t465, t836 (6)), rule
  //     [t475-t838-string2json-invalid-no-value].
  // hookUnnamedBy (section 12) reads the same value as the head's one value. The alternatives
  // (MUTATIONS.toml): t475-string2json-every-string-valid-taken and -invalid-taken (validity ignored,
  // each way), and one per grammar clause of t838 (t838-*-taken, at the labelled rules below).
  //   The symbol: hooked JSON.string2json, function{}(), at (S) : SortJSON{} with no sort parameter, S
  // declared with STRING.String's sort hook and SortJSON{} declared with no hook attribute and read by its
  // whole name (kk:t798-hookless-library-sort-recognition [ruling.kore] (2), as JSONK reads JSON2String's
  // argument sort) (s2jSym, read by h1Sym and hookArgs). At another declaration kore.k does not read it,
  // and it keeps the gate's ticket.
  //   The argument is read as argsOf reads a literal (hStr, the decoded String, its KORE escapes
  // decoded by decodeLit): one that is no \dv keeps argTicket (an unnamed value among them, whose datum,
  // and so whether it is written in valid JSON, no sentence names), and a \dv with no literal is held;
  // an argument with no value leaves none (hookApp at argNone); a sentence of the text that applies the
  // symbol is hookBy's (HOOKSENT: the hook's answer, which no sentence blocks).
  //   A text that declares a constructor production of its own of result sort JSON, JSONs or JSONKey
  // (jsonExtSyms): t475's statement states nothing of either hook there (json.md:35-36's assumption set
  // aside, t475 (7), Q33) and t838 (12) rules nothing, so the ticket unsupported:json-arg. A text whose
  // only addition to the JSON sort is subsort productions is read as an unextended text: t475's
  // statement gives String2JSON "these" values "also in a text whose only addition to the JSON sort is
  // subsort productions", its only set-aside a constructor production of result sort JSON, JSONs or
  // JSONKey. Its ground, t475 (7): the assumption "the user has not extended the syntax of the JSON
  // sort" stands in JSON2String's sentence (json.md:35-37), String2JSON's (json.md:34-35) carries none
  // (t803 (5)), and that ground does not turn on the subsort's kind. So a subsort from a sort with a
  // constructor of its own (kk:t803-json-sort-subsort-only's text, jsonSubOwn; a8's ruling of
  // 2026-12-02, rule [t475-t803-string2json-subsort-only-unextended]) and every other subsort into JSON,
  // JSONs or JSONKey (jsonExtSubs: a constructor-less or domain sort below JSON, any sort below JSONs,
  // a non-String sort below JSONKey; t475 (7) names the subsort into JSONs or JSONKey as no constructor
  // production; rule [t475-string2json-subsort-only-unextended], DEEPREVIEW K199) give t475's value at a
  // String written in valid JSON, none at any other. Controls:
  // c1304-depart-t475-string2json-invalid, c1320-sort-json-conversions, c1321-json-string-conversions,
  // c4100 to c4105 (kdjson1), c4170 to c4179 (kdjsonk, one or two per grammar clause),
  // c4275-kdjsonk-t803-subsort-only-string2json (t803's text), c6199-kdjsonk-t475-jsons-subsort-string2json
  // (a subsort into JSONs).
  rule s2jHook(H) => H ==String "JSON.string2json"
  rule s2jSym(Sy, At, F:KoreSymbolId)
    => s2jHook(hookOf(At, F)) andBool s2jDecl(At, Sy:Map [ F ] orDefault F) andBool fnAttr(At, F)
    requires F in_keys(Sy)
  rule s2jSym(Sy, _, F:KoreSymbolId) => false requires notBool F in_keys(Sy)
  rule s2jDecl(At, sym(.KoreSortVars, `kore'Sorts`(A:KoreSort, .KoreSorts), R:KoreSort, _))
    => R ==K jsonSort(jsJ) andBool jsonSortDecl(At, #token("SortJSON", "KoreId")) andBool sigSort(At, A, "STRING.String")
  rule s2jDecl(_, _) => false [owise]
  // The three walks are read through jsonTextOf (JSONK, above): the Bools jsonExtSyms, jsonExtSubs and
  // jsonSubOwn give at the facts, once a context (cost only).
  rule s2jArgs(facts(Fu, Di, In, At, Sy), Vs:KorePatterns)
    => s2jArgsIn(jsonTextOf(facts(Fu, Di, In, At, Sy)), argsOf(At, Sy, Vs))
  rule s2jArgsIn(jsonText(ExtSyms:Bool, ExtSubs:Bool, Own:Bool), A:HArgs) => s2jArgsBy(s2jAside(ExtSyms, Own, ExtSubs), A)
  rule s2jArgsIn(_, _) => hargsStop(unsupported(ticketUnbuilt())) [owise]   // not reached: jsonTextOf gives a jsonText
  // Whether String2JSON is set aside: a constructor production of the text's own at JSON, JSONs or
  // JSONKey (jsonExtSyms); else t803's subsort-only text (jsonSubOwn); else another subsort into JSON,
  // JSONs or JSONKey (jsonExtSubs). Only the first sets it aside.
  rule s2jAside(true, _, _) => true   // jsonExtSyms: a constructor of its own at JSON, JSONs or JSONKey (t475's statement and (7), Q33)
  rule [t475-t803-string2json-subsort-only-unextended]: s2jAside(false, true, _) => false   // t475 (7), t803 (5); a8 2026-12-02
  rule [t475-string2json-subsort-only-unextended]: s2jAside(false, false, true) => false   // t475's statement and (7); K199
  rule s2jAside(false, false, false) => false
  rule s2jArgsBy(true, _) => hargsStop(unsupported(ticketJsonArg()))
  rule s2jArgsBy(false, hargs(ListItem(hStr(T)))) => hargsS2j(jsonValid(T))
  rule s2jArgsBy(false, A:HArgs) => A [owise]   // no \dv (argTicket), no literal (litTicket), held
  rule hookBy(true, _, R:KoreSort, hargsS2j(B)) => encodeH(R, s2jValue(B))
  rule hookUnnamedBy(_, hargsS2j(B)) => s2jValue(B) ==K hUnnamed   // its head's one value (section 12)
  rule [t475-t838-string2json-valid-unnamed]: s2jValue(true) => hUnnamed
  rule [t475-t838-string2json-invalid-no-value]: s2jValue(false) => hNoValueStated

  // jsonValid(S): S's code points are one JSON text, kk:t838-string2json-valid-text-grammar's statement
  // (settled), clause by clause. A recursive-descent recogniser: each function takes the index it reads
  // at and gives the index after what it read, or -1 where what stands there is not what the grammar
  // writes; -1 propagates (jvCh gives -1 at every index outside S, which no rule reads as a code point).
  // Each function is total, its rules apart by complementary guards on one code point.
  //   t838 (2), one value: whitespace, one value, whitespace, and nothing after it ([t838-2-one-value]):
  //     "", whitespace alone, "1 2" and a value followed by U+0000 and more are none.
  //   t838 (3), whitespace: exactly U+0020, U+0009, U+000A, U+000D ([t838-3-whitespace]), at the text's
  //     two ends and before or after each structural character (jvWs at exactly those places): inside a
  //     number or a literal name none is read, so "- 1" and "tr ue" are none.
  //   t838 (4), a byte order mark: U+FEFF is no whitespace and begins no value, so U+FEFF followed by null is none;
  //     inside a string it is a code point like any other (jvStrAt).
  //   t838 (5), objects and arrays: brackets around items separated by single commas, none before the
  //     first or after the last ([t838-5-array-comma], [t838-5-object-comma], each requiring an item after
  //     a comma); a member a string, a colon and a value (jvMember, jvColon); no bound on nesting or
  //     length (the recursion has none).
  //   t838 (6), numbers: an optional minus, then 0 alone ([t838-6-int-zero]) or a digit 1-9 and digits,
  //     an optional fraction of a point and one or more digits ([t838-6-fraction]), an optional exponent
  //     of e or E, an optional sign and one or more digits ([t838-6-exponent-digits]); no bound on digits
  //     or magnitude (t805 (3)); no plus before the number, no bare fraction (jvValueAt reads a number
  //     only from a minus or a digit).
  //   t838 (7), strings: quotation marks around code points other than U+0022, U+005C and U+0000 to
  //     U+001F ([t838-7-control-escaped]), and escapes: a reverse solidus and one of " \ / b f n r t
  //     ([t838-7-escape-letter]; any other, [t838-7-escape-other]), or u and four hexadecimal digits of
  //     either case ([t838-7-hex-either-case]); an escaped surrogate, lone or paired, is four hexadecimal
  //     digits like any other (t805 (4)).
  //   t838 (8), a surrogate unescaped: every code point from U+0020 but U+0022 and U+005C stands in a
  //     string (jvStrAt), a surrogate among them, so the statement holds under each reading of
  //     kk:t802-string-surrogate-characters with no rule of its own; KORE's escapes write no surrogate
  //     (decodeLit, scalarValue), so no literal of a text holds one.
  //   t838 (9) and (10), the values: an object, an array, a string, a number, or the lowercase literal
  //     names true, false and null ([t838-10-literal-true], -false, -null), at every depth alike; nothing
  //     else begins a value ([t838-9-no-other-value]): Infinity, NaN, True, NULL, a comment.
  rule jvCh(S, I) => ordChar(substrString(S, I, I +Int 1)) requires I >=Int 0 andBool I <Int lengthString(S)
  rule jvCh(S, I) => -1 requires I <Int 0 orBool I >=Int lengthString(S)
  // (2) One value, whitespace around it, nothing else.
  rule jsonValid(S) => jvTop(S, jvWs(S, jvValue(S, jvWs(S, 0))))
  rule [t838-2-one-value]: jvTop(S, J) => J ==Int lengthString(S)
  // (3), (4) Whitespace: JSON's four code points, U+FEFF and U+00A0 not among them.
  rule [t838-3-whitespace]: jvIsWs(C) => C ==Int 32 orBool C ==Int 9 orBool C ==Int 10 orBool C ==Int 13
  rule jvWs(S, I) => jvWs(S, I +Int 1) requires jvIsWs(jvCh(S, I))
  rule jvWs(S, I) => I requires notBool jvIsWs(jvCh(S, I))
  // (9), (10) A value, by its first code point: { [ " - 0-9 t f n.
  rule jvValue(S, I) => jvValueAt(S, I, jvCh(S, I))
  rule jvValueAt(S, I, C) => jvObj(S, jvWs(S, I +Int 1)) requires C ==Int 123
  rule jvValueAt(S, I, C) => jvArr(S, jvWs(S, I +Int 1)) requires C ==Int 91
  rule jvValueAt(S, I, C) => jvStr(S, I +Int 1) requires C ==Int 34
  rule jvValueAt(S, I, C) => jvNum(S, I) requires C ==Int 45 orBool jvDigit(C)
  rule [t838-10-literal-true]: jvValueAt(S, I, C) => jvLit(S, I, "true") requires C ==Int 116
  rule [t838-10-literal-false]: jvValueAt(S, I, C) => jvLit(S, I, "false") requires C ==Int 102
  rule [t838-10-literal-null]: jvValueAt(S, I, C) => jvLit(S, I, "null") requires C ==Int 110
  rule [t838-9-no-other-value]: jvValueAt(_, _, _) => -1 [owise]
  rule jvLit(S, I, W) => jvLitIn(S, I, W) requires I >=Int 0 andBool I +Int lengthString(W) <=Int lengthString(S)
  rule jvLit(S, I, W) => -1 requires I <Int 0 orBool I +Int lengthString(W) >Int lengthString(S)
  rule jvLitIn(S, I, W) => I +Int lengthString(W) requires substrString(S, I, I +Int lengthString(W)) ==String W
  rule jvLitIn(S, I, W) => -1 requires substrString(S, I, I +Int lengthString(W)) =/=String W
  // (5) Arrays: ] at once, or values separated by single commas.
  rule jvArr(S, I) => I +Int 1 requires jvCh(S, I) ==Int 93
  rule jvArr(S, I) => jvArrItems(S, I) requires jvCh(S, I) =/=Int 93
  rule jvArrItems(S, I) => jvArrSep(S, jvWs(S, jvValue(S, I)))
  rule jvArrSep(S, J) => jvArrSepAt(S, J, jvCh(S, J))
  rule [t838-5-array-comma]: jvArrSepAt(S, J, C) => jvArrItems(S, jvWs(S, J +Int 1)) requires C ==Int 44
  rule jvArrSepAt(_, J, C) => J +Int 1 requires C ==Int 93
  rule jvArrSepAt(_, _, C) => -1 requires C =/=Int 44 andBool C =/=Int 93
  // (5) Objects: } at once, or members separated by single commas; a member a string, :, a value.
  rule jvObj(S, I) => I +Int 1 requires jvCh(S, I) ==Int 125
  rule jvObj(S, I) => jvMembers(S, I) requires jvCh(S, I) =/=Int 125
  rule jvMembers(S, I) => jvObjSep(S, jvMember(S, I))
  rule jvMember(S, I) => jvColon(S, jvWs(S, jvStr(S, I +Int 1))) requires jvCh(S, I) ==Int 34
  rule jvMember(S, I) => -1 requires jvCh(S, I) =/=Int 34
  rule jvColon(S, J) => jvWs(S, jvValue(S, jvWs(S, J +Int 1))) requires jvCh(S, J) ==Int 58
  rule jvColon(S, J) => -1 requires jvCh(S, J) =/=Int 58
  rule jvObjSep(S, J) => jvObjSepAt(S, J, jvCh(S, J))
  rule [t838-5-object-comma]: jvObjSepAt(S, J, C) => jvMembers(S, jvWs(S, J +Int 1)) requires C ==Int 44
  rule jvObjSepAt(_, J, C) => J +Int 1 requires C ==Int 125
  rule jvObjSepAt(_, _, C) => -1 requires C =/=Int 44 andBool C =/=Int 125
  // (7), (8) Strings: up to the closing quotation mark; no U+0000 to U+001F unescaped; the escapes.
  rule jvStr(S, I) => jvStrAt(S, I, jvCh(S, I))
  rule jvStrAt(_, I, C) => I +Int 1 requires C ==Int 34
  rule jvStrAt(S, I, C) => jvEsc(S, I +Int 1, jvCh(S, I +Int 1)) requires C ==Int 92
  rule jvStrAt(_, _, C) => -1 requires C <Int 0   // not closed
  rule [t838-7-control-escaped]: jvStrAt(_, _, C) => -1 requires C >=Int 0 andBool C <Int 32
  rule jvStrAt(S, I, C) => jvStr(S, I +Int 1) requires C >=Int 32 andBool C =/=Int 34 andBool C =/=Int 92
  rule [t838-7-escape-letter]: jvEscLetter(C) => C ==Int 34 orBool C ==Int 92 orBool C ==Int 47 orBool C ==Int 98 orBool C ==Int 102 orBool C ==Int 110 orBool C ==Int 114 orBool C ==Int 116
  rule jvEsc(S, J, C) => jvStr(S, J +Int 1) requires jvEscLetter(C)
  rule jvEsc(S, J, C) => jvHex4(S, J +Int 1) requires C ==Int 117
  rule [t838-7-escape-other]: jvEsc(_, _, C) => -1 requires notBool jvEscLetter(C) andBool C =/=Int 117
  rule jvHex4(S, K) => jvStr(S, K +Int 4) requires jvHex4At(S, K)
  rule jvHex4(S, K) => -1 requires notBool jvHex4At(S, K)
  rule jvHex4At(S, K) => jvHex(jvCh(S, K)) andBool jvHex(jvCh(S, K +Int 1)) andBool jvHex(jvCh(S, K +Int 2)) andBool jvHex(jvCh(S, K +Int 3))
  rule [t838-7-hex-either-case]: jvHex(C) => jvDigit(C) orBool (C >=Int 65 andBool C <=Int 70) orBool (C >=Int 97 andBool C <=Int 102)
  rule jvDigit(C) => C >=Int 48 andBool C <=Int 57
  // (6) Numbers.
  rule jvNum(S, I) => jvInt(S, I +Int 1, jvCh(S, I +Int 1)) requires jvCh(S, I) ==Int 45
  rule jvNum(S, I) => jvInt(S, I, jvCh(S, I)) requires jvCh(S, I) =/=Int 45
  rule [t838-6-int-zero]: jvInt(S, I, C) => jvFrac(S, I +Int 1) requires C ==Int 48
  rule jvInt(S, I, C) => jvFrac(S, jvDigits(S, I +Int 1)) requires C >=Int 49 andBool C <=Int 57
  rule jvInt(_, _, C) => -1 requires notBool jvDigit(C)
  rule jvDigits(S, I) => jvDigits(S, I +Int 1) requires jvDigit(jvCh(S, I))
  rule jvDigits(S, I) => I requires notBool jvDigit(jvCh(S, I))
  rule jvDigits1(S, I) => jvDigits(S, I) requires jvDigit(jvCh(S, I))
  rule jvDigits1(S, I) => -1 requires notBool jvDigit(jvCh(S, I))
  rule [t838-6-fraction]: jvFrac(S, I) => jvExp(S, jvDigits1(S, I +Int 1)) requires jvCh(S, I) ==Int 46
  rule jvFrac(S, I) => jvExp(S, I) requires jvCh(S, I) =/=Int 46
  rule jvIsE(C) => C ==Int 101 orBool C ==Int 69
  rule jvIsSign(C) => C ==Int 43 orBool C ==Int 45
  rule jvExp(S, I) => jvExpSign(S, I +Int 1) requires jvIsE(jvCh(S, I))
  rule jvExp(S, I) => I requires notBool jvIsE(jvCh(S, I))
  rule jvExpSign(S, I) => jvExpDigits(S, I +Int 1) requires jvIsSign(jvCh(S, I))
  rule jvExpSign(S, I) => jvExpDigits(S, I) requires notBool jvIsSign(jvCh(S, I))
  rule [t838-6-exponent-digits]: jvExpDigits(S, I) => jvDigits1(S, I)

  // A \dv in a left side (lhsGate, section 10): of a domain read, as ctorTerm reads it; else its ticket.
  rule dvLhsGate(true) => formed
  rule dvLhsGate(false) => notRead(ticketDvLhs())

  // ================================================================ 12b. the hooks whose value K's text leaves open (NDHOOKS)
  //
  // Node NDHOOKS, increment 1: SET.choice and MAP.choice, by their own hook attribute (hookOf) at
  // t405 [ruling.kore] (2)'s signature, (Set) : KItem and (Map) : KItem (cSigOf, section 12), read in a
  // right side or the start as section 12's hooks are (hookAt, collAt). The collection is read from
  // its term (dec): its items (a Map's keys, keysOf), each pair already decided apart, or no value, or
  // the answer of a pair or an operand dec could not decide. What is computed:
  //   - no value of the collection: none of choice (kk:t10-fn-innermost);
  //   - one member (key): that member. choice of a set (map) is a member (key) of it (domains.md:
  //     388-390, 799-801; kk:t206-collection-order-choice (1), kk:t451-collection-member-order (1)), so
  //     at a collection of one every reading of t206 and t451 gives that one; no choice is made;
  //   - no member: kk:t206-collection-order-choice (4), the registry's decided default empty-no-value
  //     (parameter collection-order-and-choice; native/DEFAULTS.toml): no value, rule
  //     [t206-choice-empty-no-value];
  //   - two or more: kk:t451-collection-member-order (2). Every reading of t451 states that choice of
  //     such a collection is exactly one member (key) of it, the same at every occurrence: value-order,
  //     the registry's decided default, the least under one total order on KItem it names none of;
  //     rest, "one of its members, the same at every occurrence"; least-first and greatest-first, the
  //     least or greatest integer where they speak, and as rest elsewhere. So the text states that
  //     exactly one value exists and names none, and the value is the unnamed application itself, rule
  //     [t451-choice-unnamed-member] (../SCHEMA.md 2.3, "A value the text names none of"; k-rust-a8's
  //     re-ruling of 2026-11-30, which reverses its KKCOLLQ2b ruling of 2026-11-29): ch(C), C the
  //     collection's standing term (standTerm, section 12: the collection as it stands in a
  //     configuration, each element's arguments evaluated). ch(C) denotes the chosen member in every
  //     model, so where no rule inspects it the end holds it and is the same under every reading and
  //     every interpretation of each. Where a rule's left side or a requires inspects it, SCHEMA 2.3
  //     conditions the end on it (kk:t423-unstated-fact-conditional-end): the application is a value
  //     like any other unnamed one, and the matcher and section 5b read it as they read those (no
  //     control measures that case yet). No order is read here, and whether a member is a named value
  //     plays no part.
  // Before (lanes NDHOOKS, KDCOLL4, KDCOLLQ2) kore.k gave the least member under ../SCHEMA.md 2.3's
  // order of patterns on named values (patOrder), an order kore.k named and KCore did not decide, and
  // answered unsupported:nondet-choice-unnamed at a member that is no named value; from lane KKCOLLQ2b
  // (2026-11-29) to the re-ruling it refused naming kk:t451-collection-member-order, an argument that
  // two apart members admit no list of patterns and forgot ch(C) itself, a pattern of the text that
  // denotes the member in every model. The ticket is retired (native/TICKETS.toml; its function
  // stays, total, for that row).
  // A sentence of the text that applies the symbol does not block the value, as at section 12's hooks
  // (plainHook, true since HOOKSENT); before HOOKSENT it was unsupported:hook-eq's.
  //
  // Where the readings agree on a named member, it is given: a collection of one, as above.
  // Set2List, keys_list and values (t451's order and values' multiplicity) are read below since lane
  // KDCOLLQ2.

  rule ticketChoiceUnnamed() => "unsupported:nondet-choice-unnamed"
  rule choiceOp(H) => H ==String "SET.choice" orBool H ==String "MAP.choice"
  rule choiceKind("MAP.choice") => collMap
  rule choiceKind(H) => collSet requires H =/=String "MAP.choice"
  // choiceAt carries the symbol F, and choiceDec, choiceBy, choiceIn and choiceOf the application
  // F(C'), C' the standing term of the collection's argument C (standTerm, section 12), so that the
  // answer at two or more members is that application, the unnamed member (rule
  // t451-choice-unnamed-member). standTerm reads its term as dec read it to items, and the application
  // is read only where dec gave items (choiceBy). At no member it is F applied to the standing term of
  // the empty collection, which the mutant t206-empty-some-value-taken (MUTATIONS.toml) answers there.
  // choiceIn answers at no member and passes one member or more to choiceOf.
  rule choiceAt(H, true, Cx, Sg, Stk, Th, F:KoreSymbolId, `kore'Patterns`(C:KorePattern, .KorePatterns))
    => choiceDec(Sg, Cx, `kore'App`(F, .KoreSorts, `kore'Patterns`(standTerm(choiceKind(H), Cx, Sg, Stk, Th, C), .KorePatterns)), choiceKind(H), dec(choiceKind(H), Cx, Sg, Stk, Th, C))
  rule choiceAt(_, _, _, _, _, _, _, _) => evStop(unsupported(ticketUnbuilt())) [owise]   // one argument, by the signature: none reaches it
  // The chosen member, where it holds each residual of unknown definedness the collection holds
  // (keptOf, section 12): a key the choice drops carries the collection's definedness with it.
  rule decodedItems(decItems(Es)) => Es
  rule decodedItems(_) => .List [owise]
  rule choiceDec(Sg, Cx, A, K, D) => collChecked(cxFa(Cx), Sg, decodedItems(D), decResids(cxAt(Cx), Sg, D), choiceBy(Cx, A, K, D))
  rule choiceBy(_, _, _, decNone) => vals(.List)
  rule choiceBy(_, _, _, decStop(E)) => E
  rule choiceBy(Cx, A, K, decItems(L)) => choiceIn(Cx, A, keysOf(K, L))
  rule [t206-choice-empty-no-value]: choiceIn(_, _, .List) => vals(.List)
  rule choiceIn(Cx, A, ListItem(M) Ms) => choiceOf(Cx, A, ListItem(M) Ms)
  rule choiceOf(_, _, ListItem(M:KorePattern)) => vals(ListItem(M))
  rule [t451-choice-unnamed-member]: choiceOf(_, A:KorePattern, ListItem(_:KorePattern) ListItem(_:KorePattern) _) => vals(ListItem(A))
  rule choiceOf(_, _, _) => evStop(unsupported(ticketUnbuilt())) [owise]   // dec's items are patterns, and choiceIn passes one or more: none reaches it

  // Lane KDCOLLQ2: SET.set2list, MAP.keys_list and MAP.values, by their own hook attribute (hookOf) at
  // t405 [ruling.kore] (2)'s signature, (Set) : List and (Map) : List (cSigOf, section 12; domains.md:
  // 349, 365, 1069), each read as choice is above (listingAt; until lane LISTRES through section 12
  // (c)'s route, queryAt, whose reading of a one-argument hook it keeps: the argument read by dec,
  // keptOf, a sentence applying the symbol no block since HOOKSENT, plainHook). A value kore.k computes is a List
  // written in the result sort's own unit, element and concatenation symbols (collOut at collList;
  // unsupported:list-unwritten where the sort names none). What every reading of
  // kk:t451-collection-member-order states:
  //   - Set2List(S) lists each member of S once, so its set is S, and has a value at every set (t451
  //     (1), domains.md:1051-1053, 1069); keys_list(M) lists each key of M once and values(M) the value
  //     of each binding, once per key, so a value two keys share twice (t451 (3), every reading);
  //   - at none or one member (key) no order is reached: .List, or the one item (t451 (1)); and values
  //     at bindings whose values are pairwise one element is the same list under every order (t451 (3):
  //     values((1 |-> 5) (2 |-> 5)) is ListItem(5) ListItem(5)), so no order is chosen there either;
  //   - at two or more members (keys), and at values where two bindings' values are apart, each is
  //     exactly one list of the collection's entries, the same at every occurrence (t34: one value of
  //     one collection), under every reading and every interpretation of each: value-order, the
  //     registry's decided default (parameter collection-member-order; native/DEFAULTS.toml), lists in
  //     increasing order under one total order on KItem it names none of; rest by an order it does not
  //     state; least-first and greatest-first by the integers' order where they speak, as rest
  //     elsewhere. Under the readings that speak (least-first at integers) the text names that list;
  //     under the default it names none, and the application itself, Set2List(S'), keys_list(M') or
  //     values(M') (S', M' the collection's standing term, standTerm, section 12), denotes that one list
  //     in every model, under the readings that name one too. So the value is the unnamed application,
  //     rule [t451-list-unnamed] (../SCHEMA.md 2.3, "A value the text names none of"; k-rust-a8's
  //     re-ruling of 2026-11-30, for the listings as for SET.choice and MAP.choice above). Where no rule
  //     inspects it the end holds it, settled; where a rule's left side or a requires inspects it (a
  //     match of ListItem(X) Rest), SCHEMA 2.3 conditions the end on it (kk:t423-unstated-fact-
  //     conditional-end), the application read as any other unnamed value (no control measures that
  //     case yet).
  // values at keys whose values are pairwise one element is computed (kSame); where a pair of values is
  // undecided, the facts' own answer (kUndec), as section 12 (c)'s tests answer (the residual would
  // denote the list there too; not built). From lane KKCOLLQ2b (k-rust-a8's ruling, 2026-11-29, option
  // (a)) to the re-ruling, a listing at two or more entries was refused naming the entry (rule
  // t451-list-order-refused, gone), the argument that no list of patterns denotes the finals in every
  // model forgetting the application itself; before KKCOLLQ2b kore.k listed by ../SCHEMA.md 2.3's order
  // of patterns, one interpretation's end given as the default's.
  rule listingOp(H) => H ==String "SET.set2list" orBool H ==String "MAP.keys_list" orBool H ==String "MAP.values"
  rule listingKind("SET.set2list") => collSet
  rule listingKind(H) => collMap requires H =/=String "SET.set2list"
  // listingAt carries the application F(C'), C' the standing term of the collection's argument C, as
  // choiceAt does, and the result sort; listingBy reads it only where dec gave items.
  rule listingAt(H, true, Cx, Sg, Stk, Th, F:KoreSymbolId, `kore'Patterns`(C:KorePattern, .KorePatterns))
    => listingDec(Sg, H, Cx, resultAt(cxSy(Cx), F), `kore'App`(F, .KoreSorts, `kore'Patterns`(standTerm(listingKind(H), Cx, Sg, Stk, Th, C), .KorePatterns)),
                  dec(listingKind(H), Cx, Sg, Stk, Th, C))
  rule listingAt(_, _, _, _, _, _, _, _) => evStop(unsupported(ticketUnbuilt())) [owise]   // one argument, by the signature: none reaches it
  rule listingDec(Sg, H, Cx, R:KoreSort, A:KorePattern, D) => collChecked(cxFa(Cx), Sg, decodedItems(D), decResids(cxAt(Cx), Sg, D), listingBy(H, Cx, R, A, D))
  rule listingBy(_, _, _, _, decNone) => vals(.List)
  rule listingBy(_, _, _, _, decStop(E)) => E
  rule [t451-set2list]: listingBy("SET.set2list", Cx, R:KoreSort, A:KorePattern, decItems(S)) => listOut("SET.set2list", Cx, R, A, S)
  rule [t451-map-keys-list]: listingBy("MAP.keys_list", Cx, R:KoreSort, A:KorePattern, decItems(M)) => listOut("MAP.keys_list", Cx, R, A, keysOf(collMap, M))
  rule [t451-map-values]: listingBy("MAP.values", Cx, R:KoreSort, A:KorePattern, decItems(M)) => valuesOut(Cx, R, A, sameAll(cxFa(Cx), valsOf(M)), valsOf(M))
  rule listingBy(_, _, _, _, _) => evStop(unsupported(ticketUnbuilt())) [owise]   // listingOp's hooks, dec's three answers: none reaches it
  rule memberOrder() => "kk:t451-collection-member-order"
  rule listOut(_, Cx, R:KoreSort, _, .List) => collOut(Cx, collList, R, .List)
  rule listOut(_, Cx, R:KoreSort, _, ListItem(I)) => collOut(Cx, collList, R, ListItem(I))
  rule [t451-list-unnamed]: listOut(_, _, _, A:KorePattern, ListItem(_) ListItem(_) _) => vals(ListItem(A))
  rule valsOf(.List) => .List
  rule valsOf(ListItem(pr(_, V:KorePattern)) L) => ListItem(V) valsOf(L)
  rule valsOf(ListItem(_) L) => valsOf(L) [owise]
  // values: every value one element with the first (kSame), one list under every order; a value apart
  // from the first, two lists (the keys' two orders); an undecided pair, its answer.
  rule sameAll(_, .List) => kSame
  // COLLWRITE2 (R2B-03): every pair, not each value against the first. Two values apart give two
  // orders whichever value is first in dec's order, and an undecided pair with the first does not
  // hide a pair of later values that is apart; so the verdict (allJoin: one apart decides, else
  // every pair one element, else the worse undecided answer) is the same at every order of the
  // map's entries, as the map is one element at every order of its concatenation's operands
  // (kk:t34-collection-values).
  rule [collwrite2-values-all-pairs]: sameAll(Fa, ListItem(V:KorePattern) Vs) => allJoin(qAll(Fa, qItemIn, Vs, ListItem(V)), sameAll(Fa, Vs))
  rule sameAll(_, _) => kNoItems [owise]   // valsOf's items are patterns: none reaches it
  rule valuesOut(Cx, R:KoreSort, _, kSame, Vs) => collOut(Cx, collList, R, Vs)
  rule valuesOut(Cx, R:KoreSort, A:KorePattern, kApart, Vs) => listOut("MAP.values", Cx, R, A, Vs)
  rule valuesOut(_, _, _, kUndec(why(A:Answer)), _) => evStop(A)
  rule valuesOut(_, _, _, _, _) => evStop(unsupported(ticketUnbuilt())) [owise]   // qAll's answers above, kUndec of a why: none reaches it
endmodule
