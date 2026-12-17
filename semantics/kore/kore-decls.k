// kore.k: KORE in K, read natively. Module KORE-NATIVE, over KORE's grammar (kore-syntax.k).
//
// The program is the real KORE text of a case, with no encoder. Four inputs:
//   $DEF    the text, a KoreDefinition;
//   $PGM    the start pattern, a KorePattern;
//   $MODULE the name of the module whose theory is read, a KoreId; $READINGS the hypotheses, a KorePattern (section 14).
//
// This is the reader (WAVE0-PLAN lanes L2 and L2b): the validity of the whole text, every module
// in its own scope, as far as the catalogue rules it; the theory of $MODULE, its module scope and
// its signature by name; and the kinds of its axioms. Then the step (lane L3): the final
// configurations from $PGM under that theory ("the step", below).
//
// The answer cell holds one of
//   done(Fs)        the final configurations from the start, a Set of KorePattern;
//   open(Ids)       a named silence: the Set of the catalogue entries whose readings give
//                   different ends (../SCHEMA.md 2.3, `open`), one id or several. No rule here
//                   gives it; it stays a declared end, since a document may state it and a
//                   mutation may write it;
//   nomodel(Ids)    the theory has no model at a point the run reaches, by the settled entries
//                   Ids, a Set of one id or several: where t409's classes all reach no model, the
//                   union of the ids each class's no model names (NOMODEL, k-rust-a8's ruling of
//                   2026-12-01; ../SCHEMA.md 2.3, `nomodel`);
//   refused(Id)     the text is invalid or the request cannot be answered (t462, t463).
//                   In default mode only, an unsettled entry's decided default may leave
//                   no end the same in every model, where its interpretations give different
//                   ends and none is fixed by the text. Refuse naming that entry (SCHEMA.md
//                   2.3, KDRULESITE, t409). The strict end there is open;
//   unsupported(T)  a construct this definition does not read yet, with its ticket T.
// Every Id is a full catalogue id (`kk:<id>`), so answers compare by exact string.
//
// Rules write KORE's concrete syntax for its sentences and connectives. A module and a claim are
// written by their symbols (`kore'Module`(..), `kore'Claim`(..)): the outer parser ends a
// sentence's text at a whitespace-delimited `endmodule` or `claim`. Sorts, applications,
// attributes and lists are written by their symbols too, where KORE's braces, brackets and commas
// would read as K's own. Every KORE name in a rule is a variable cast at its sort; no KORE name is
// written as text in a rule.
//
// ANDTHEN (k-rust-a8's ruling of 2026-12-03): where one operand of a conjunction or disjunction is a
// walk over the text (its sentences, rules, symbols or facts), a search over valuations or witnesses,
// or a closure, it is written with andThenBool or orElseBool, the cheap test on the left and the walk
// on the right; a fold over a List stops at the first element that decides. Every such operand is an
// application of a function total over values (defined there, not only declared total: ANDSC3, below),
// so it has one value, true or false, and
// B1 andThenBool B2 means B1 andBool B2 (orElseBool orBool): the interpreter reads both operands of
// andBool and orBool, and the right operand of andThenBool only at a left true (orElseBool at a left
// false), so the short circuit is evaluation order alone and no answer changes. A mixed chain is
// parenthesised, since the four operators share one priority level.
// The condition is definedness (ANDSC3; a8, 2026-12-14, ANDSC3 restated). In matching logic an
// application to an argument that denotes nothing denotes nothing, f(\bottom) = \bottom, so
// false andBool B is \bottom where B is, while false andThenBool B is false. A short circuit
// (andThenBool, orElseBool, or the branch an #if discards) therefore has the strict operator's value
// exactly where the operand it skips is defined. A declaration's total attribute is not that
// argument: each site states it, naming the functions of the skipped operand and why each is
// defined, that is total over values (each ends in an owise rule or has a rule for every production
// it is given, and calls no host function that can fail), applied to values; a concrete Set or Map
// value is a value, so it is defined. Where that is not shown the site keeps andBool or orBool, or
// reaches the costly test by one rule per value of the cheap one (a rule not taken discards no
// operand).
// ANDSC3 as first ruled (a8's ruling of 2026-12-03) read the skipped operand's definedness as an open
// condition and a recorded short-circuit reading: that was a record k-rust's interpreter made, and
// kayo's makes none (it returns false at a false left operand). The sites split by that ruling (written
// with andBool, or reaching the costly test by one rule per value of the cheap one, as section 11's
// JSON walks do, ANDSC4) stay valid, since the strict form is always correct.

requires "kore-syntax.k"

module KORE-NATIVE-DECLS
  imports KORE-NATIVE-SYNTAX
  imports BOOL
  imports INT
  imports STRING
  imports MAP
  imports SET
  imports LIST
  imports K-EQUAL
  imports MINT    // the host's machine integers, applied inside one application (MINTSLICE, section 11)
  imports BYTES
  imports FLOAT   // FLOATSLICE: the host's Float, applied inside one application (HOOK-PLAN rule 5)

  // ---------------------------------------------------------------- answers
  syntax Answer ::= done(Set)           [symbol(done)]
                  | open(Set)           [symbol(open)]
                  | nomodel(Set)        [symbol(nomodel)]
                  | refused(String)     [symbol(refused)]
                  | unsupported(String) [symbol(unsupported)]
  // unwritable(S, E): the run reaches a value of sort S that the entry E states, and S's signature
  // names no symbol to write it (k-rust-a8's ruling of 2026-11-30 on unsupported:list-unwritten and
  // -COLL-UNWRITTEN; ../SCHEMA.md 2.3, unwritable). S is the sort's KORE text (sortText), E the
  // entry's full id. A terminal end by design: the value is stated, so no readings part it (not
  // open) and the run does end (not a ticket); only its writing in the text's symbols is missing.
                  | unwritable(String, String) [symbol(unwritable)]
  // undetermined(E): the text's models disagree on the finals under every reading in play, so the
  // text determines no finals list (../SCHEMA.md 2.3, the undetermined row; k-rust-a8's ruling,
  // 2026-11-30). E is the entry that rules no other form holds there,
  // kk:t423-unstated-fact-conditional-end (7). A terminal end by design, the meaning and no ticket,
  // so it finishes (answerFinished), as nomodel(_) does.
  syntax Answer ::= undetermined(String) [symbol(undetermined)]
  syntax KItem ::= start(KoreDefinition, KorePattern, KoreId) [symbol(start)]
  configuration
    <kore>
      <k> start($DEF:KoreDefinition, $PGM:KorePattern, $MODULE:KoreId) </k>
      <start> .K </start>        // the start pattern, for the step
      <written> .K </written>    // the start pattern as written, before alias expansion (MINTCENSUS2, the verdict rule)
      <sorts> .Map </sorts>      // sort name |-> SortDecl
      <symbols> .Map </symbols>  // symbol name |-> SymDecl
      <rules> .List </rules>     // the rewrite axioms, held for the step: heldRule(..)
      <stated> .List </stated>   // the other axioms, stated, not executed: stated(..)
      <missing> .Set </missing>  // the module names in $MODULE's scope that no module of the text has
      <attrs> .Map </attrs>      // symbol or sort name |-> its attributes, a List of KoreApp; and the index of their facts (attrIdx, "attributes by name") and the cell declarations (cellsKey, section 12)
      <answer> .K </answer> <readings> $READINGS:KorePattern </readings>   // the hypotheses, never rewritten (section 14)
      <namesNoDatum> noFinalsRun </namesNoDatum>   // whether every final of each run names no datum (section 5, finalsNameNoDatum); decides no end
      <searchSpent> 0 </searchSpent>          // the run's charge: each state's weight and its evaluation's share (section 5, "the bounded search"); decides only whether the run ends at unsupported:search-bound
      <searchVisited> .Set </searchVisited>   // the states charged so far, each once, by stateKey (section 5, "the bounded search")
      <searchDispatched> .Set </searchDispatched>   // the states dispatched so far, by stateKey: a state's first dispatch takes its own share (section 5, "the bounded search")
      <searchDepths> .Map </searchDepths>     // each state queued, by stateKey, to its depth: a successor one past its parent's, a split its parent's own (section 5, "the bounded search")
      <searchAt> 0 </searchAt>                // the depth of the state dispatched last (section 5, "the bounded search")
      <searchFronted> .Set </searchFronted>   // the keys of the states the visit under way put at the queue's front, as deep as it (its splits; stoppedStep's final successor; injFinals' pair) (section 5, "the bounded search"; a bare false or -1 in this configuration fails the frontend's parse)
      <searchCap> 0 </searchCap>              // the run's budget, set at its start from the start's and the theory's weight (section 5, "the bounded search")
      <searchShare> 0 </searchShare>          // the share of the evaluations of the visit under way (section 5, "the bounded search")
      <searchPortion> 0 </searchPortion>      // the share a state of the level under way may reach (section 5, "the bounded search")
      <searchRetry> noRetry </searchRetry>    // the dispatch the visit under way is made again from where its evaluation is cut (section 5, "the bounded search")
      <ruleIndex> noRuleIx </ruleIndex>       // the rules by their left side's literal, for the rule list a visit reads (section 5, "the rules a visit tries"); cost only
    </kore>
  syntax Bool   ::= answerFinished(KoreCell)    [function, total, symbol(answerFinished)]
                  | answerRefused(KoreCell)     [function, total, symbol(answerRefused)]
                  | answerUnsupported(KoreCell) [function, total, symbol(answerUnsupported)]
                  | answerNamesNoDatum(KoreCell) [function, total, symbol(answerNamesNoDatum)]
  syntax String ::= answerReason(KoreCell)      [function, symbol(answerReason)]
  syntax String ::= answerKind(KoreCell)       [function, total, symbol(answerKind)]
                  | answerPoint(KoreCell)      [function, total, symbol(answerPoint)]
  syntax Int    ::= answerFinalCount(KoreCell) [function, total, symbol(answerFinalCount)]
  syntax String ::= ticketUnruled() [function, total, symbol(ticketUnruled)]
  syntax String ::= rawLiteral()           [function, total, symbol(rawLiteral)]
                  | rawControlLiteral()    [function, total, symbol(rawControlLiteral)]
                  | duplicateDeclaration() [function, total, symbol(duplicateDeclaration)]
                  | variableBinding()      [function, total, symbol(variableBinding)]
                  | importOrder()          [function, total, symbol(importOrder)]
                  | undeclaredInScope()    [function, total, symbol(undeclaredInScope)]
                  | undeclaredUse()        [function, total, symbol(undeclaredUse)]
                  | illSorted()            [function, total, symbol(illSorted)]
                  | aliasSentence()        [function, total, symbol(aliasSentence)]
                  | assocChain()           [function, total, symbol(assocChain)]
  syntax String ::= requestedModuleAbsent() [function, total, symbol(requestedModuleAbsent)]
                  | stringLiteralPattern()  [function, total, symbol(stringLiteralPattern)]
                  | startNotValidPattern()  [function, total, symbol(startNotValidPattern)]

  // ---------------------------------------------------------------- the order of the checks
  syntax KItem ::= rawChecked(Bool, KoreAttrs, KoreModules, KorePattern, KoreId) [symbol(rawChecked)]   // checks 0 and 0b together (rawChar)
                 | rawClassed(Bool)                           [symbol(rawClassed)]   // one of them fails: does 0 (nonAsciiChar)
                 | namesChecked(Bool, KoreModules, KoreId)    [symbol(namesChecked)]
                 | bindingsChecked(Bool, KoreModules, KoreId) [symbol(bindingsChecked)]
                 | importsChecked(Bool, KoreModules, KoreId)  [symbol(importsChecked)]
                 | modulesChecked(ModCheck, KoreModules, KoreId) [symbol(modulesChecked)]

  // ---------------------------------------------------------------- verdicts
  syntax Check ::= "pass"          [symbol(pass)]
                 | "undeclared"    [symbol(undeclared)]
                 | "noOperand"     [symbol(noOperand)]
                 | "ill"           [symbol(ill)]
                 | partial(String) [symbol(partial)]
  syntax Check ::= Check "&&C" Check [function, total, left, symbol(andCheck)]
  syntax Int ::= partialRank(String) [function, total, symbol(partialRank)]
  syntax Bool ::= partialBefore(String, String) [function, total, symbol(partialBefore)]

  // ---------------------------------------------------------------- 0. string literals (kk:t492, kk:t807)
  syntax RawKind ::= "nonAsciiChar" [symbol(nonAsciiChar)]   // at or above U+0080 (check 0)
                   | "rawChar"      [symbol(rawChar)]        // that, or U+0000 to U+001F, or U+007F (check 0 or 0b)
  syntax Bool ::= rawInText(RawKind, KoreAttrs, KoreModules) [function, total, symbol(rawInText)]   // the definition's literals, not the start's
                | rawInModules(RawKind, KoreModules)     [function, total, symbol(rawInModules)]
                | rawInSentences(RawKind, KoreSentences) [function, total, symbol(rawInSentences)]
                | rawInSentence(RawKind, KoreSentence)   [function, total, symbol(rawInSentence)]
                | rawInAttrs(RawKind, KoreAttrs)         [function, total, symbol(rawInAttrs)]
                | rawInPat(RawKind, KorePattern)         [function, total, symbol(rawInPat)]
                | rawInPats(RawKind, List)               [function, total, symbol(rawInPats)]   // a List of KorePattern
                | rawHere(RawKind, KorePattern)          [function, total, symbol(rawHere)]
                | rawIn(RawKind, String)                 [function, total, symbol(rawIn)]
                | rawBy(RawKind, String, Int)            [function, total, symbol(rawBy)]       // T, its length: by the walk or by counts
                | rawWalked(RawKind, Bool, String)       [function, total, symbol(rawWalked)]   // printableFrom(T, 0, N), T
                | rawCounted(RawKind, Int, String)       [function, total, symbol(rawCounted)]  // T's characters outside printable ASCII, T
                | rawCountedBy(RawKind, Int, Int)        [function, total, symbol(rawCountedBy)]     // those, T's C0 controls and DEL
                | nonAsciiCounted(Int, Int)              [function, total, symbol(nonAsciiCounted)]  // check 0 past 12 characters
                | controlCounted(Int)                    [function, total, symbol(controlCounted)]   // check 0b past 12 characters
                | printableFrom(String, Int, Int) [function, total, symbol(printableFrom)] // T, the index, T's length
                | printableCode(Int)            [function, total, symbol(printableCode)]
                | rawFrom(String, Int)          [function, total, symbol(rawFrom)]
                | controlFrom(String, Int)      [function, total, symbol(controlFrom)]
  syntax Bool ::= isControlCode(Int) [function, total, symbol(isControlCode)]   // a C0 control or DEL
  syntax Int ::= printableSum(String) [function, total, symbol(printableSum)]   // T's characters at codes U+0020 to U+007E
               | controlSum(String)   [function, total, symbol(controlSum)]     // T's characters at codes U+0000 to U+001F and U+007F

  // ---------------------------------------------------------------- 1. names (kk:t414)
  syntax DeclName ::= named(KoreSymbolId) [symbol(named)]
                    | "unnamed"           [symbol(unnamed)]
  syntax DeclName ::= declName(KoreSentence) [function, total, symbol(declName)]
  syntax KoreSortVars ::= sortVarList(KoreSentence) [function, total, symbol(sortVarList)]
  syntax Bool ::= repeats(KoreSortVars, Set) [function, total, symbol(repeats)]
  syntax Bool ::= declaredTwice(KoreModules, Set, Set)                 [function, total, symbol(declaredTwice)]
                | sentencesTwice(KoreSentences, KoreModules, Set, Set) [function, total, symbol(sentencesTwice)]
                | nameTwice(DeclName, KoreSentences, KoreModules, Set, Set) [function, total, symbol(nameTwice)]

  // ---------------------------------------------------------------- the structure of a pattern
  syntax List ::= sortsHere(KorePattern)   [function, total, symbol(sortsHere)]    // KoreSort items
                | subPatterns(KorePattern) [function, total, symbol(subPatterns)]  // KorePattern items
                | patList(KorePatterns)    [function, total, symbol(patList)]
                | sortList(KoreSorts)      [function, total, symbol(sortList)]
  syntax VarAt ::= isVar(KItem, KoreSort)    [symbol(isVar)]
                 | bindsVar(KItem, KoreSort) [symbol(bindsVar)]
                 | "notVar"                  [symbol(notVar)]
  syntax VarAt ::= varAt(KorePattern) [function, total, symbol(varAt)]
  syntax Set ::= freeSorts(KItem, KorePattern)            [function, total, symbol(freeSorts)]
               | freeSortsAt(KItem, VarAt, KorePattern)   [function, total, symbol(freeSortsAt)]
               | freeSortsAll(KItem, List)                [function, total, symbol(freeSortsAll)]
  syntax Set ::= freeVars(KorePattern, Set)          [function, total, symbol(freeVars)]
               | freeVarsAt(VarAt, KorePattern, Set) [function, total, symbol(freeVarsAt)]
               | freeVarsAll(List, Set)              [function, total, symbol(freeVarsAll)]

  // ---------------------------------------------------------------- 2. variable bindings (kk:t418)
  syntax Bool ::= bindingsFail(KoreModules)       [function, total, symbol(bindingsFail)]
                | sentencesBindFail(KoreSentences) [function, total, symbol(sentencesBindFail)]
                | sentenceBindFails(KoreSentence)  [function, total, symbol(sentenceBindFails)]
  syntax Set ::= varSet(KoreSortVars)       [function, total, symbol(varSet)]
               | sortVarsIn(List)           [function, total, symbol(sortVarsIn)]   // a List of KoreSort
               | sortVarsOf(KoreSort)       [function, total, symbol(sortVarsOf)]
               | patSortVars(KorePattern)   [function, total, symbol(patSortVars)]
               | patsSortVars(List)         [function, total, symbol(patsSortVars)]
  syntax Bool ::= bindersAgree(KorePattern)           [function, total, symbol(bindersAgree)]
                | bindersAgreeAt(VarAt, KorePattern)  [function, total, symbol(bindersAgreeAt)]
                | bindersAgreeIn(KItem, KoreSort, List) [function, total, symbol(bindersAgreeIn)]   // the bound name, its sort, the binder's operands
                | allBindersAgree(List)               [function, total, symbol(allBindersAgree)]

  // ---------------------------------------------------------------- 3. imports (kk:t415)
  syntax Bool ::= importsMisordered(KoreModules, Set)        [function, total, symbol(importsMisordered)]
                | importsMisplaced(KoreSentences, Set, Bool) [function, total, symbol(importsMisplaced)]  // whether another sentence came before

  // ---------------------------------------------------------------- module scope
  syntax ModEntry ::= mod(KoreSentences) [symbol(mod)]
  syntax Map ::= modulesOf(KoreModules) [function, total, symbol(modulesOf)]
  syntax Scope ::= scope(Set, Set, Check, List) [symbol(scope)]
  syntax Scope ::= visit(Map, List, Scope)                [function, symbol(visit)]  // a List of KoreId
                 | visitEntry(Map, List, ModEntry, Scope) [function, symbol(visitEntry)]   // partial as visit is: no value at a List item that is no KoreId
  syntax Scope ::= inTextOrder(Scope, KoreModules) [function, total, symbol(inTextOrder)]
  syntax List ::= scopeText(KoreModules, Set)      [function, total, symbol(scopeText)]   // the text's modules, those visited
  syntax List ::= importsOf(KoreSentences)    [function, total, symbol(importsOf)]
                | sentenceList(KoreSentences) [function, total, symbol(sentenceList)]
                | patternsOf(KoreSentences)   [function, total, symbol(patternsOf)]

  // ---------------------------------------------------------------- signature by name
  syntax SortDecl ::= srt(KoreSortVars, Bool)                      [symbol(srt)]  // parameters, hooked
  syntax SymDecl  ::= sym(KoreSortVars, KoreSorts, KoreSort, Bool) [symbol(sym)]  // parameters, arguments, result, hooked
                    | ali(KoreSortVars, KoreSorts, KoreSort)       [symbol(ali)]  // an alias: parameters, arguments, result
  syntax Int ::= varCount(KoreSortVars) [function, total, symbol(varCount)]
               | sortCount(KoreSorts)   [function, total, symbol(sortCount)]
               | arityOf(SortDecl)      [function, total, symbol(arityOf)]
  syntax Sig ::= sig(Map, Map, List, Check) [symbol(sig)]
  syntax Sig ::= readSentences(List, Sig)        [function, symbol(readSentences)]  // a List of KoreSentence
               | readSentence(KoreSentence, Sig) [function, total, symbol(readSentence)]
  syntax List ::= canonAxioms(Map, List) [function, total, symbol(canonAxioms)]
                | axiomsOnce(List, Set)  [function, total, symbol(axiomsOnce)]   // each axiom at its first place (theoryHeld)
                | axiomsOnceBy(KItem, KItem, List, Set) [function, total, symbol(axiomsOnceBy)]   // the axiom, its key, the rest, the keys seen
                | axVars(KorePattern, List)     [function, total, symbol(axVars)]
                | axVarsAll(List, List)         [function, total, symbol(axVarsAll)]
                | axRenAll(Map, List)           [function, total, symbol(axRenAll)]
  syntax KItem ::= axAlpha(KItem)               [function, total, symbol(axAlpha)]   // an axiom with its variables named by first occurrence: the key axiomsOnce compares
  syntax Map ::= axIdx(List, Int, Map)          [function, total, symbol(axIdx)]
  syntax String ::= axName(Map, KItem)          [function, total, symbol(axName)]
  syntax KorePattern ::= axRen(Map, KorePattern) [function, total, symbol(axRen)]
                       | axRebuilt(Exp, KorePattern) [function, total, symbol(axRebuilt)]
                       | axRename(KorePattern)          [function, total, symbol(axRename)]
                       | axKey(KorePattern, Int)        [function, total, symbol(axKey)]
                       | axKeyBy(KorePattern, KorePattern, Int) [function, total, symbol(axKeyBy)]
                       | axResort(KorePattern)          [function, total, symbol(axResort)]
  syntax List ::= axResortAll(List)             [function, total, symbol(axResortAll)]
  syntax List ::= axLeaves(Bool, KoreSort, KorePattern) [function, total, symbol(axLeaves)]   // a chain's operands: true for \and, false for \or
                | axSorted(List)                [function, total, symbol(axSorted)]
                | axSortedBy(Ops, List)         [function, total, symbol(axSortedBy)]
  syntax KorePattern ::= axSpine(Bool, KoreSort, List) [function, total, symbol(axSpine)]
                       | axResult(KorePattern) [function, total, symbol(axResult)]   // a rewrite's right side: its top \and's operands in written order, each re-sorted
  syntax Map ::= svNames(KoreSortVars, Int, Map, String) [function, total, symbol(svNames)]   // the list, the next place, the renaming so far, the prefix
  syntax Set    ::= svUnlisted(KoreSortVars, KorePattern, KoreAppList) [function, total, symbol(svUnlisted)]   // the bare sort names written and not listed
  syntax String ::= svPrefix(String, KoreSortVars, Set)                 [function, total, symbol(svPrefix)]
  syntax Bool   ::= svClash(String, Int, KoreSortVars, Set)             [function, total, symbol(svClash)]     // some generated name is written unlisted
  syntax KoreSortVars ::= svRenamed(Map, KoreSortVars) [function, total, symbol(svRenamed)]
  syntax KoreId ::= svOne(Map, KoreId) [function, total, symbol(svOne)]
  syntax KoreSentence ::= canonAxiom(Map, Map, KoreSortVars, KorePattern, KoreAttrs)     [function, total, symbol(canonAxiom)]
                        | canonAxiomBy(Exp, Exps, KoreSortVars, KorePattern, KoreAttrs, Map, Map) [function, total, symbol(canonAxiomBy)]   // ..., sort renaming, attributes
  syntax Exps ::= renameAttrs(Map, List) [function, total, symbol(renameAttrs)]
  syntax Exp ::= renameAttr(Map, KorePattern) [function, total, symbol(renameAttr)]
  syntax KoreAppList ::= appsOf(List) [function, total, symbol(appsOf)]   // KoreApp items, each attribute rebuilt
  syntax Exp ::= canonSentence(Map, Map, KorePattern) [function, total, symbol(canonSentence)]
               | canonResult(Map, Map, KoreSort, EnsSplit) [function, total, symbol(canonResult)]
               | ordinaryResult(Map, Exp) [function, total, symbol(ordinaryResult)]
  syntax Exp ::= canonPat(Map, Map, KorePattern) [function, total, symbol(canonPat)]
               | canonJoin(Bool, KoreSort, Exps) [function, total, symbol(canonJoin)]
               | canonSorted(Bool, KoreSort, Ops) [function, total, symbol(canonSorted)]
               | canonImp(Map, Exp) [function, total, symbol(canonImp)]   // the attributes, the \implies rebuilt (OWEDFIX A2)
               | canonNot(Exp) [function, total, symbol(canonNot)]         // the \not rebuilt (OWEDFIX A2)
               | canonRw(Exp) [function, total, symbol(canonRw)]           // a rewrite axiom rebuilt (OWEDFIX A2)
  syntax Ops ::= opsOnce(Ops) [function, total, symbol(opsOnce)]     // each operand once (NORMREAD-IDEM)
  syntax List ::= opsOnceIn(List, List) [function, total, symbol(opsOnceIn)]   // the operands left, those kept
  syntax Bool ::= opsHas(List, KItem) [function, total, symbol(opsHas)]          // the operands kept, one more: a copy of one kept, up to its bound names where a binder
                | opsBinder(KItem) [function, total, symbol(opsBinder)]          // an \exists, \forall, \mu or \nu
                | isBindsVar(VarAt) [function, total, symbol(isBindsVar)]
                | opsHasAlpha(List, KItem) [function, total, symbol(opsHasAlpha)]
                | alphaEq(List, List, KorePattern, KorePattern) [function, total, symbol(alphaEq)]   // the binders around each side, innermost last; the two sides
                | alphaEqAll(List, List, List, List) [function, total, symbol(alphaEqAll)]
                | alphaVarEq(Int, Int, KorePattern, KorePattern) [function, total, symbol(alphaVarEq)]   // the binding depths (-1 free), the two variables
                | alphaShellOk(Exp) [function, total, symbol(alphaShellOk)]
                | orKept(KorePattern) [function, total, symbol(orKept)]         // a generator's form: a sentence of it is written as a one-operand \or
  syntax List ::= orBare(Map, List) [function, total, symbol(orBare)]                 // the symbols; the axioms read (canonAxioms)
  syntax KorePattern ::= orBareAt(Map, KorePattern) [function, total, symbol(orBareAt)]
  syntax KorePattern ::= wkPick(Map, Map, Bool, KorePatterns) [function, total, symbol(wkPick)]   // true: an \and's operands; false: an \or's. The first whose read form is not the unit
  syntax Bool ::= wkUnit(Bool, Exp) [function, total, symbol(wkUnit)]
  syntax KorePattern ::= ensOps(Map, Map, KorePattern) [function, total, symbol(ensOps)]   // attributes, sort renaming, a written right side
                       | ensOpsBy(KoreSort, Exp, Exp, KorePattern) [function, total, symbol(ensOpsBy)]
  syntax Int ::= alphaIdx(List, KorePattern) [function, total, symbol(alphaIdx)]   // the depth of the innermost binder of the variable, -1 where free
  syntax Exp ::= alphaShell(KorePattern) [function, total, symbol(alphaShell)]     // the node with its operands blanked
  syntax List ::= alphaBlanks(List) [function, total, symbol(alphaBlanks)]
  syntax Bool ::= canonZero(Bool, List) [function, total, symbol(canonZero)]   // true: a \bottom among an \and's operands; false: a \top among an \or's
  syntax Bool ::= impKeyed(Map, KorePattern) [function, total, symbol(impKeyed)]   // the attributes, the conclusion
                | impFnApp(Map, KorePattern) [function, total, symbol(impFnApp)]   // the attributes, an operand
  syntax Exps ::= canonAll(Map, Map, List) [function, total, symbol(canonAll)]
  syntax KorePattern ::= canonFold(Bool, KoreSort, List) [function, total, symbol(canonFold)]
                       | canonMeet(KoreSort, KorePattern, KorePattern) [function, total, symbol(canonMeet)]
                       | canonDv(Map, KoreSort, KoreString, DecLit) [function, total, symbol(canonDv)]
  syntax DvLit ::= canonLit(Map, KoreSort, KoreString, String) [function, total, symbol(canonLit)]   // attributes, sort, text, decoded text
  syntax KorePattern ::= writtenKind(Map, Map, KorePattern, KorePattern) [function, total, symbol(writtenKind)]   // attributes, sort renaming, written, read
                       | unrankedBody(KoreSort, KorePattern) [function, total, symbol(unrankedBody)]
                       | wkMark(Map, Map, KorePattern, KoreSort, KorePattern, KoreSort, KoreApp, KorePattern) [function, total, symbol(wkMark)]
                       | wkMarkIn(KorePattern, KoreSort, KorePattern, KoreSort, KoreApp, KorePattern) [function, total, symbol(wkMarkIn)]
  // a sentence's kind, read on its written form (OWEDFIX): rewrite axiom, equation, neither
  syntax WKind ::= "wkRewrite" | "wkEquation" | "wkPlain"
  syntax WKind ::= wkOf(KorePattern) [function, total, symbol(wkOf)]

  // ---------------------------------------------------------------- 4. declarations in scope (kk:t416)
  syntax Bool ::= declsUndeclared(Map, KoreSentences) [function, total, symbol(declsUndeclared)]
                | sortsUndeclared(Map, KoreSorts)     [function, total, symbol(sortsUndeclared)]
                | sortUndeclared(Map, KoreSort)       [function, total, symbol(sortUndeclared)]

  // ---------------------------------------------------------------- every module in its own scope
  syntax ModCheck ::= modCheck(Bool, Check, Bool) [symbol(modCheck)]
  syntax ModCheck ::= checkModules(Map, KoreModules, Set)        [function, total, symbol(checkModules)]
                    | checkModulesBy(Map, KoreModules, Set, Map) [function, total, symbol(checkModulesBy)]   // the modules, $MODULE's scope, each module read so far by name to its scope signature
                    | checkModulesAt(Map, KoreId, KoreSentences, Sig, KoreModules, Set, Map) [function, total, symbol(checkModulesAt)]
                    | checkModuleSig(KoreSentences, Sig, Bool)   [function, total, symbol(checkModuleSig)]
                    | andMod(ModCheck, ModCheck)           [function, total, symbol(andMod)]
  syntax Sig ::= scopeSig(Map, KoreId, KoreSentences, Map, Bool) [function, total, symbol(scopeSig)]   // the module's scope signature; whether every import's is kept
               | checkScope(Scope)                [function, symbol(checkScope)]
               | importedSig(List, Map, Sig)      [function, total, symbol(importedSig)]
               | sigJoin(Sig, Sig)                [function, total, symbol(sigJoin)]
  syntax Bool ::= importsKept(List, Map)          [function, total, symbol(importsKept)]
  syntax Set ::= scopeNames(Scope) [function, total, symbol(scopeNames)]   // the modules visited

  // ---------------------------------------------------------------- 7. alias sentences (kk:t419)
  syntax Bool ::= aliasesFail(Names, KoreSentences)     [function, total, symbol(aliasesFail)]
                | aliasFails(Names, KoreSentence)        [function, total, symbol(aliasFails)]
                | lhsVars(List, List, Set)               [function, total, symbol(lhsVars)]  // the Xi, the Ai, the names so far
                | lhsVarAt(VarAt, KoreSort, Set, List, List) [function, total, symbol(lhsVarAt)]
                | resultIs(SortOf, KoreSort)             [function, total, symbol(resultIs)]
                | lhsHead(KoreSymbolId, KoreSortVars, KoreSymbolId, KoreSorts) [function, total, symbol(lhsHead)]  // the alias's name and parameters, L's head and sort arguments
                | sortsAreVars(KoreSortVars, KoreSorts)  [function, total, symbol(sortsAreVars)]
  syntax Set ::= patSet(KorePatterns) [function, total, symbol(patSet)]

  // ---------------------------------------------------------------- sort parameters
  syntax Inst ::= theta(Map)      [symbol(theta)]
                | "paramCount"    [symbol(paramCount)]     // another number of sort parameters
  syntax Inst ::= instOf(KoreSortVars, KoreSorts, Map) [function, total, symbol(instOf)]
  syntax KoreSort  ::= substSort(Map, KoreSort)   [function, total, symbol(substSort)]
  syntax KoreSorts ::= substSorts(Map, KoreSorts) [function, total, symbol(substSorts)]

  // ---------------------------------------------------------------- 5, 6. validity of a pattern (kk:t417, kk:t412)
  syntax Names ::= names(Map, Map) [symbol(names)]  // sorts, symbols
  syntax SortOf ::= sorted(KoreSort, Check) [symbol(sorted)]
                  | unsorted(Check)         [symbol(unsorted)]
  syntax SortOf ::= sortOf(Names, KorePattern)                              [function, total, symbol(sortOf)]
                  | appSort(Names, KoreSymbolId, KoreSorts, KorePatterns)   [function, total, symbol(appSort)]
                  | declSort(Names, KItem, KoreSorts, KorePatterns)         [function, total, symbol(declSort)]   // .., F's entry, ..
                  | instSort(Names, Inst, KoreSorts, KoreSort, KorePatterns) [function, total, symbol(instSort)]
                  | withCheck(SortOf, Check)                                [function, total, symbol(withCheck)]  // C added to the parts' verdict
  syntax Check ::= checkAt(Names, KorePattern, KoreSort)         [function, total, symbol(checkAt)]     // P at the sort E an operand must have
                 | checkAllAt(Names, KorePatterns, KoreSort)     [function, total, symbol(checkAllAt)]
                 | checkSorted(SortOf, KoreSort)                 [function, total, symbol(checkSorted)]
                 | checkAny(Names, KorePattern)                  [function, total, symbol(checkAny)]    // P's parts, at no sort
                 | checkAll(Names, KorePatterns)                 [function, total, symbol(checkAll)]
                 | partsOf(SortOf)                               [function, total, symbol(partsOf)]
                 | argCount(KoreSorts, KorePatterns)             [function, total, symbol(argCount)]    // 1b, the number
                 | argSorts(Names, Map, KoreSorts, KorePatterns) [function, total, symbol(argSorts)]    // 1b, the sorts
                 | sortKnown(Names, KoreSort)                    [function, total, symbol(sortKnown)]   // conditions 3 and 2, a sort
                 | sortsKnown(Names, KoreSorts)                  [function, total, symbol(sortsKnown)]
                 | checkPatterns(Names, List)                    [function, total, symbol(checkPatterns)]  // a List of KorePattern
  syntax Check ::= sentenceCheck(Names, KorePattern) [function, total, symbol(sentenceCheck)]
  syntax SortOf ::= fixSort(Names, KoreSetVar, KorePattern) [function, total, symbol(fixSort)]
  syntax Bool ::= identityBody(KoreSetVar, KorePattern) [function, total, symbol(identityBody)]
  syntax SortOf ::= noneSort(Names, KoreSymbolId, KoreSorts) [function, total, symbol(noneSort)]
  syntax Bool ::= binaryHead(Names, KoreSymbolId, KoreSorts) [function, total, symbol(binaryHead)]
  syntax Check ::= writtenHead(Names, AssocHead, KoreSymbolId, KoreSorts) [function, total, symbol(writtenHead)]
                 | headCheck(Names, KoreSymbolId, KoreSorts)            [function, total, symbol(headCheck)]
                 | paramsAgree(KItem, KoreSorts)                        [function, total, symbol(paramsAgree)]   // F's entry, ..
  syntax KorePattern ::= chainOf(KorePattern)                                [function, total, symbol(chainOf)]
                       | leftChain(KoreSymbolId, KoreSorts, KorePattern, KorePatterns)  [function, total, symbol(leftChain)]   // .., the chain so far, the operands left
                       | rightChain(KoreSymbolId, KoreSorts, KorePattern, KorePatterns) [function, total, symbol(rightChain)]  // .., the first operand, the rest
  syntax SortOf ::= chainSort(Names, AssocHead, KorePattern, KorePatterns) [function, total, symbol(chainSort)]   // .., the chain, the operands
  syntax AssocHead ::= binHead(KoreSort, KoreSort, KoreSort) [symbol(binHead)]
                     | bareHead(KoreSymbolId, KoreSorts)     [symbol(bareHead)]
                     | "noBinHead"                           [symbol(noBinHead)]
  syntax AssocHead ::= assocHead(Names, KoreSymbolId, KoreSorts)   [function, total, symbol(assocHead)]
                     | assocHeadAt(KoreSymbolId, SymDecl, KoreSorts, Check) [function, total, symbol(assocHeadAt)]
                     | assocHeadInst(KoreSymbolId, KoreSorts, Inst, KoreSort, KoreSort, KoreSort) [function, total, symbol(assocHeadInst)]
  syntax AssocHead ::= assocHeadDecl(KoreSymbolId, KItem, KoreSorts, Check) [function, total, symbol(assocHeadDecl)]
  syntax SortOf ::= oneSort(Names, AssocHead, KorePattern) [function, total, symbol(oneSort)]

  // ---------------------------------------------------------------- axiom kinds
  syntax Held ::= heldRule(KoreSortVars, KoreSort, KorePattern, KorePattern, List) [symbol(heldRule)]
                | stated(KoreSortVars, KorePattern, List)                          [symbol(stated)]
  syntax Held ::= classify(Map, KoreSentence) [function, symbol(classify)]
  syntax KorePattern ::= anywhereBody(Map, KorePattern, List) [function, total, symbol(anywhereBody)]
                       | entailedCeil(Map, KoreSort, KorePattern, KorePattern, List) [function, total, symbol(entailedCeil)]
  syntax Bool ::= hasMember(Map, List, KoreSort, KorePattern) [function, total, symbol(hasMember)]
  syntax KorePattern ::= senBody(KorePattern) [function, total, symbol(senBody)]
  syntax Bool ::= isOr(KorePattern) [function, total, symbol(isOr)]
  syntax KorePattern ::= andTop(KorePattern) [function, total, symbol(andTop)]
  syntax Bool ::= isEquality(KorePattern)    [function, total, symbol(isEquality)]
  syntax List ::= conjNoTop(KorePattern) [function, total, symbol(conjNoTop)]
                | dropTops(List)         [function, total, symbol(dropTops)]
  syntax Bool ::= oneConjOk(KorePattern) [function, total, symbol(oneConjOk)]
  syntax KorePattern ::= oneConj(KorePattern) [function, total, symbol(oneConj)]
                       | oneConjOf(KorePattern, List) [function, total, symbol(oneConjOf)]
  syntax KorePattern ::= topless(KorePattern) [function, total, symbol(topless)]
                       | toplessOf(KoreSort, List) [function, total, symbol(toplessOf)]
  syntax List ::= disjOf(KorePattern)      [function, total, symbol(disjOf)]
                | disjAll(KorePatterns)    [function, total, symbol(disjAll)]
                | dropBottoms(List)        [function, total, symbol(dropBottoms)]
                | disjNoBot(KorePattern)   [function, total, symbol(disjNoBot)]
  syntax List ::= attrList(KoreAppList) [function, total, symbol(attrList)]
                | rulesOf(Map, List)    [function, symbol(rulesOf)]   // attributes and a List of axiom sentences
                | statedOf(Map, List)   [function, symbol(statedOf)]
                | heldOf(Held)          [function, total, symbol(heldOf)]
                | notHeldOf(Held)       [function, total, symbol(notHeldOf)]
  syntax Bool ::= isRule(Held) [function, total, symbol(isRule)]

  // ---------------------------------------------------------------- errata: written sentences the theory leaves out
  syntax ErrCx    ::= errCx(Map, Map, List)         [symbol(errCx)]     // symbols, attributes, the cell declarations in scope
  syntax CellDecl ::= cellDecl(KoreSorts, KoreSort) [symbol(cellDecl)]  // a symbol declared with cell{}(): argument sorts, result sort
  syntax MaybeSort ::= someSort(KoreSort) [symbol(someSort)]
                     | "noSort"           [symbol(noSort)]
  syntax String ::= erratumOf(ErrCx, KoreSentence) [function, total, symbol(erratumOf)]
  syntax List   ::= keptAxioms(ErrCx, List)        [function, total, symbol(keptAxioms)]   // a List of axiom sentences
                  | cellDecls(List)                [function, total, symbol(cellDecls)]    // a List of KoreSentence
  syntax Bool ::= orderedAnds(KorePatterns, KorePatterns, KorePatterns) [function, total, symbol(orderedAnds)]
  syntax Bool  ::= errVarsDistinct(KorePatterns, Set) [function, total, symbol(errVarsDistinct)]   // the variables seen, by errVarKey
  syntax Set   ::= errVarsOf(KorePatterns)            [function, total, symbol(errVarsOf)]
  syntax KItem ::= errVarKey(KoreId, KoreSort)        [function, total, symbol(errVarKey)]
  syntax UnitMark ::= "markNone"    [symbol(markNone)]
                    | "markNamed"   [symbol(markNamed)]
                    | "markShape"   [symbol(markShape)]
                    | "markUnnamed" [symbol(markUnnamed)]
  syntax UnitMark ::= unitMark(Map, Map, KoreSymbolId)  [function, total, symbol(unitMark)]   // symbols, attributes
                    | markIn(Map, List, UnitMark)        [function, total, symbol(markIn)]
                    | markOf(Bool)                       [function, total, symbol(markOf)]
  syntax UnitMark ::= UnitMark "|M" UnitMark             [function, total, left, symbol(joinMark)]
  syntax String ::= t100Of(UnitMark) [function, total, symbol(t100Of)]
  syntax UnitMark ::= erratumMark(Map, Map, KoreSymbolId) [function, total, symbol(erratumMark)]   // symbols, attributes
                    | voidMark(UnitMark, UnitLaw)          [function, total, symbol(voidMark)]
  syntax UnitMark ::= shapeMark(UnitMark, UnitLaw, Map, Map, KoreSymbolId) [function, total, symbol(shapeMark)]
                    | schemaMark(Map, KItem, List, Set, List) [function, total, symbol(schemaMark)]
                    | placesMark(Bool, Bool) [function, total, symbol(placesMark)]
  syntax Check ::= errataCheck(ErrCx, List) [function, total, symbol(errataCheck)]   // a List of axiom sentences
  syntax Bool  ::= errataTicket(String)     [function, total, symbol(errataTicket)]
  syntax Bool ::= sigSSS(Map, KoreSymbolId, KoreSort) [function, total, symbol(sigSSS)]
                | declSSS(KItem, KoreSort)          [function, total, symbol(declSSS)]
  syntax MaybeSort ::= instanceSort(Map, Map, List, KoreSort)     [function, total, symbol(instanceSort)]
                     | instanceBy(Map, List, KoreSort, String, ElemOf) [function, total, symbol(instanceBy)]
                     | instanceAt(List, KoreSort, String, KItem) [function, total, symbol(instanceAt)]
  syntax CellInsts ::= cellInsts(Map, Map)                       [symbol(cellInsts)]   // the symbols, sort |-> instanceSort's MaybeSort at it
                     | cellInstsIn(Map, Map, List)               [function, total, symbol(cellInstsIn)]   // symbols, attributes, the cell declarations
  syntax Map ::= cellInstsAll(Map, Map, List, List, Map)         [function, total, symbol(cellInstsAll)]   // .., the cell declarations, those left, the answers so far
               | cellInstPut(Map, Map, Map, List)                [function, total, symbol(cellInstPut)]    // the attributes written, symbols, attributes, the cell declarations
  syntax KItem ::= "cellInstKey"                                 [symbol(cellInstKey)]
  syntax MaybeSort ::= cellInstOf(Map, Map, KoreSort)            [function, total, symbol(cellInstOf)]   // symbols, attributes, the sort
                     | cellInstBy(KItem, Map, Map, KoreSort)     [function, total, symbol(cellInstBy)]   // At's cellInstKey entry (cellInstKey itself at none), ..
                     | cellInstIs(KItem, Map, Map, KoreSort)     [function, total, symbol(cellInstIs)]   // the sort's entry (cellInstKey at none), ..
  syntax Bool ::= collCell(List, KoreSort)             [function, total, symbol(collCell)]
                | keyedInst(List, MaybeSort, KoreSort) [function, total, symbol(keyedInst)]
                | firstIs(KoreSorts, MaybeSort)        [function, total, symbol(firstIs)]

  // ---------------------------------------------------------------- the unit law (kk:t100-ctor-unit [ruling.kore] (2))
  syntax UnitLaw ::= "noUnit"               [symbol(noUnit)]
                   | unitLaw(KoreSymbolId)  [symbol(unitLaw)]
                   | "unitOther"            [symbol(unitOther)]
                   | "unitVoid"             [symbol(unitVoid)]
                   | "unitUndeclared"       [symbol(unitUndeclared)]
  syntax UnitLaw ::= unitOf(Map, Map, KoreSymbolId)       [function, total, symbol(unitOf)]   // symbols, attributes
                   | unitAt(Map, SymDecl, List)            [function, total, symbol(unitAt)]
  syntax List ::= unitAttrs(List) [function, total, symbol(unitAttrs)]
  syntax UnitLaw ::= unitBy(Map, KItem, List) [function, total, symbol(unitBy)]   // symbols, F's entry (its declaration), its unit attributes
  syntax List ::= namedUnits(Map, List) [function, total, symbol(namedUnits)]   // the unit attributes but those naming an undeclared symbol
  syntax UnitLaw ::= unitSplit(UnitLaw, Map, KItem, List, KItem, List) [function, total, symbol(unitSplit)]   // unitBy's answer, symbols, F's entry, its named unit attributes, unitSubKey's entry, the sorts with a written supersort
  syntax Bool ::= unitArgFits(KoreSorts, MaybeSort, Set) [function, total, symbol(unitArgFits)]   // c's argument sorts, a sort, the closed subsort relation
  syntax MaybeSort ::= unitSortOf(KItem) [function, total, symbol(unitSortOf)]   // e's entry
  syntax Map ::= unitContext(Map, List) [function, total, symbol(unitContext)]   // attributes, subsort pairs before errata
  syntax KItem ::= "unitSubKey" [symbol(unitSubKey)]
  syntax KItem ::= unitQuery(Set, List, Bool) [symbol(unitQuery)]
  syntax MaybeSort ::= opLow(KoreSort, List) [symbol(opLow)]   // the operand: a pattern of a sort at or below the result sort and the place, sought among the sorts listed
  syntax Bool ::= unitLowFits(KoreSort, KoreSort, List, KItem) [function, total, symbol(unitLowFits)]
  syntax Bool ::= unitFormSorted(Map, KoreSorts, KoreSort, List, KItem, List) [function, total, symbol(unitFormSorted)]
                | unitTwoPlaces(KoreSorts, MaybeSort, MaybeSort, KItem) [function, total, symbol(unitTwoPlaces)]
                | unitPlace(KoreSort, MaybeSort, KItem)                 [function, total, symbol(unitPlace)]
                | unitSomePlace(KoreSorts, MaybeSort, KItem)           [function, total, symbol(unitSomePlace)]
  syntax MaybeSort ::= unitAttrSort(Map, KItem) [function, total, symbol(unitAttrSort)]   // symbols, a unit attribute
  syntax Set ::= unitSubBy(List)      [function, total, symbol(unitSubBy)]   // the written pairs
               | unitSubAt(Map, List) [function, total, symbol(unitSubAt)]   // each sort's written supersorts, the written pairs
               | closePairs(List)     [function, total, symbol(closePairs)]
  syntax List ::= unitPairs(List) [function, total, symbol(unitPairs)]
  syntax String ::= ticketUnitShape() [function, total, symbol(ticketUnitShape)]   // t100 states no form of the law at the declaration
                  | ticketUnitFn()    [function, total, symbol(ticketUnitFn)]      // the law at a function symbol, which the equations do not read
                  | ticketUnitMatch() [function, total, symbol(ticketUnitMatch)]   // a pattern with a variable under a unit symbol
                  | ticketUnitUndeclared() [function, total, symbol(ticketUnitUndeclared)]   // unit{}(e{}()) with e declared nowhere in scope

  // ---------------------------------------------------------------- the theory of $MODULE
  syntax KItem ::= read(Scope, Check)  [symbol(read)]
                 | judge(Sig, Check, Map, List) [symbol(judge)]   // KK-ALIAS: the alias definitions in scope (section 15); the cell declarations in scope, for the errata
                 | verdict(Check, List) [symbol(verdict)]
  syntax KItem ::= theoryHeld(List) [symbol(theoryHeld)]   // the axioms read
  syntax KItem ::= theoryRanked(Bool, List) [symbol(theoryRanked)]   // whether a rank mark stands on a rewrite off t02's form, the axioms
  syntax String ::= ticketPriorityOffForm() [function, total, symbol(ticketPriorityOffForm)]
  syntax Bool ::= rankOffForm(Map, List)              [function, total, symbol(rankOffForm)]     // attributes, the axioms as written
                | rankOffAt(Bool, Map, KorePattern)   [function, total, symbol(rankOffAt)]       // whether rank-marked, attributes, the sentence
                | rwOffForm(Map, KorePattern)         [function, total, symbol(rwOffForm)]
                | rwOnSpine(KorePattern)              [function, total, symbol(rwOnSpine)]
                | rwOnSpineAll(KorePatterns)          [function, total, symbol(rwOnSpineAll)]
                | rwSideOff(Map, KorePattern)         [function, total, symbol(rwSideOff)]       // attributes, a side as written
                | rwRead(Map, KorePattern, Exp)       [function, total, symbol(rwRead)]          // attributes, the side less t02's unit, its read form
                | rwSame(Map, KorePattern, KorePattern) [function, total, symbol(rwSame)]        // attributes, written, read
                | rwSameAll(Map, List, List)          [function, total, symbol(rwSameAll)]
                | rwNary(Bool, KorePatterns)          [function, total, symbol(rwNary)]          // \and (true) or \or, a written node's operands
                | rwNaryAll(Bool, KorePatterns)       [function, total, symbol(rwNaryAll)]
                | rwNaryIn(Bool, KorePattern)         [function, total, symbol(rwNaryIn)]
                | rwMatch(Map, List, List)            [function, total, symbol(rwMatch)]         // attributes, a run's written operands, its read operands
                | rwMatchBy(Map, List, List, RwLeft)  [function, total, symbol(rwMatchBy)]
  syntax KorePattern ::= rwUnitless(KorePattern)      [function, total, symbol(rwUnitless)]      // a side less t02's unit
                       | rwUnitlessBy(KoreSort, List, List, KorePattern) [function, total, symbol(rwUnitlessBy)]
  syntax List ::= rwDropTop(List)                     [function, total, symbol(rwDropTop)]
  syntax RwLeft ::= rwLeft(List) [symbol(rwLeft)]     // the read operands no written one has taken
                  | "rwUnmatched" [symbol(rwUnmatched)]
                  | rwTake(Map, KorePattern, List, List) [function, total, symbol(rwTake)]
  syntax KItem ::= normalTheory(List) [symbol(normalTheory)]
  syntax KItem ::= "theoryPairsKey" [symbol(theoryPairsKey)]
  syntax Map ::= theoryAttrs(List, List, Map, Map) [function, total, symbol(theoryAttrs)]
               | theorySubs(Map, List) [function, total, symbol(theorySubs)]
               | theoryCands(List, List, Map, Map) [function, total, symbol(theoryCands)]
  syntax List ::= theoryPairs(Map) [function, total, symbol(theoryPairs)]
  syntax Set ::= theoryClosure(Map) [function, total, symbol(theoryClosure)]
  syntax Map ::= symAttrs(List) [function, total, symbol(symAttrs)]  // a List of KoreSentence
  syntax KItem ::= "symOrderKey" [symbol(symOrderKey)]
  syntax Map  ::= withSymOrder(Map, List)  [function, total, symbol(withSymOrder)]   // attributes, the scope's sentences
  syntax List ::= symIdsOf(List, Set)      [function, total, symbol(symIdsOf)]       // the sentences to read, the names met
                | symIdsNew(Bool, KoreSymbolId, List, Set) [function, total, symbol(symIdsNew)]   // whether met, the name, ..
                | symIds(Map)              [function, total, symbol(symIds)]         // attributes
  syntax KItem ::= "attrOrderKey" [symbol(attrOrderKey)]
  syntax List ::= attrIdsOf(List, Set)      [function, total, symbol(attrIdsOf)]       // the sentences to read, the names met
                | attrIdsNew(Bool, KoreSymbolId, List, Set) [function, total, symbol(attrIdsNew)]   // whether met, the name, ..
                | attrIds(Map)              [function, total, symbol(attrIds)]         // attributes
  syntax List ::= keysAmong(List, Map)      [function, total, symbol(keysAmong)]       // the names in order, the map

  // ================================================================ the step (lane L3)
  syntax String ::= ticketUnstated()      [function, total, symbol(ticketUnstated)]
                  | priorityNotNumeral()  [function, total, symbol(priorityNotNumeral)]
                  | twoPriorities()       [function, total, symbol(twoPriorities)]
                  | owiseBeside()         [function, total, symbol(owiseBeside)]
                  | ticketSetVarRhs()     [function, total, symbol(ticketSetVarRhs)]
                  | ticketSetVarLhs()     [function, total, symbol(ticketSetVarLhs)]
                  | ctorAlone()           [function, total, symbol(ctorAlone)]
  syntax String ::= ticketT409Rules() [function, total, symbol(ticketT409Rules)]

  // ---------------------------------------------------------------- attributes by name
  syntax Bool ::= attrNamed(KoreApp, KoreId)      [function, total, symbol(attrNamed)]
                | hasNamed(List, KoreId)          [function, total, symbol(hasNamed)]   // any form
                | hasBare(List, KoreId)           [function, total, symbol(hasBare)]    // the form N{}()
                | symHas(Map, KoreSymbolId, KoreId) [function, total, symbol(symHas)]   // a symbol's attribute, N{}()
                | symHasNamed(Map, KoreSymbolId, KoreId) [function, total, symbol(symHasNamed)]  // any form
  syntax Bool ::= senInTheory(List) [function, total, symbol(senInTheory)]   // a sentence's attributes
  syntax Bool ::= claimAttr(List)    [function, total, symbol(claimAttr)]    // a sentence's attributes: simplification in its declared form
                | claimForm(KoreApp) [function, total, symbol(claimForm)]
                | claimFormString(KoreApp) [function, total, symbol(claimFormString)]   // simplification{}("N")
                | simpNumeral(String) [function, total, symbol(simpNumeral)]   // the string literal's text, undecoded
                | simpDec(DecLit)     [function, total, symbol(simpDec)]
  syntax List ::= theoryIn(List) [function, total, symbol(theoryIn)]   // a List of axiom sentences
  syntax Bool ::= anywhereMark(List) [function, total, symbol(anywhereMark)]
  syntax KItem ::= attrIdx(AttrFact) [symbol(attrIdx)]
  syntax AttrFact ::= "bareIdx" [symbol(bareIdx)] | "namedIdx" [symbol(namedIdx)] | "hookIdx" [symbol(hookIdx)]
  syntax Map ::= putAttrs(Map, KoreSymbolId, List)      [function, total, symbol(putAttrs)]   // At, the name, its attributes
               | hookPut(Map, KoreSymbolId, List, String) [function, total, symbol(hookPut)]  // hookIdx's map, the name, its attributes, hookCand of them
               | hookPutBy(Map, KoreSymbolId, String) [function, total, symbol(hookPutBy)]  // hookIdx's map, the name, the hook its attributes name beside foreign ones
               | idxIn(Map, AttrFact)                  [function, total, symbol(idxIn)]
  syntax Set ::= bareNames(List)  [function, total, symbol(bareNames)]
               | attrNames(List)  [function, total, symbol(attrNames)]
  syntax List   ::= listOr(KItem, List)        [function, total, symbol(listOr)]     // the entry, its default
                  | attrsAt(Map, KoreSymbolId) [function, total, symbol(attrsAt)]    // At, a name: its attributes
  syntax Set    ::= setOr(KItem, Set)          [function, total, symbol(setOr)]      // the entry, its default
  syntax Map    ::= mapOr(KItem, Map)          [function, total, symbol(mapOr)]      // the entry, its default
  syntax String ::= stringOr(KItem, String)    [function, total, symbol(stringOr)]   // the entry, its default
  syntax Bool ::= symHasIdx(Map, KoreSymbolId, KoreId, KItem)      [function, total, symbol(symHasIdx)]        // At, F, N, bareIdx's entry
                | symHasNamedIdx(Map, KoreSymbolId, KoreId, KItem) [function, total, symbol(symHasNamedIdx)]   // At, F, N, namedIdx's entry
  syntax Map ::= attrsFor(Map, KoreSymbolId)                           [function, total, symbol(attrsFor)]        // At, F: what symHas and symHasNamed read at F
               | attrsForName(KoreSymbolId, KItem)                     [function, total, symbol(attrsForName)]    // F, At's entry at F
               | attrsForIdx(Map, Map, KoreSymbolId, AttrFact)         [function, total, symbol(attrsForIdx)]     // the part, At, F, the index
               | attrsForIdxBy(Map, KoreSymbolId, AttrFact, KItem)     [function, total, symbol(attrsForIdxBy)]   // the part, F, the index, its entry
               | attrsForRow(KoreSymbolId, KItem)                      [function, total, symbol(attrsForRow)]     // F, the index's entry at F
  syntax Bool ::= fnAttr(Map, KoreSymbolId) [function, total, symbol(fnAttr)]   // the attributes, the symbol
  // A semantic attribute read in its declared form, N{}() (section "attributes by name"): one test per
  // family of conventions, so every reader of a family reads one predicate.
  syntax Bool ::= lawAttr(Map, KoreSymbolId, KoreId)  [function, total, symbol(lawAttr)]    // assoc, comm or idem
                | injAttr(Map, KoreSymbolId)          [function, total, symbol(injAttr)]    // sortInjection
                | ctorAttr(Map, KoreSymbolId, KoreId) [function, total, symbol(ctorAttr)]   // constructor, functional, total or injective
                | attrInert(KoreApp)                  [function, total, symbol(attrInert)]  // one of those heads, not in its declared form
                | attrInertDeclared(KoreApp)          [function, total, symbol(attrInertDeclared)]  // one of ATTR2's five heads
                | attrInertForm(KoreApp)              [function, total, symbol(attrInertForm)]  // ATTR2's head, not in its declared form
                | sortValueless(Map, KoreSymbolId)    [function, total, symbol(sortValueless)]  // no hook{}("H"), no hasDomainValues{}()
                | hookForm(Map, KoreSymbolId)         [function, total, symbol(hookForm)]  // the name's declaration carries some hook{}("H")
                | hookFormIn(List)                    [function, total, symbol(hookFormIn)]  // some hook{}("H")
                | hookAttrForm(KoreApp)               [function, total, symbol(hookAttrForm)]  // the attribute is hook{}("H")
                | plainSen(List)                      [function, total, symbol(plainSen)]  // no mark: claim, owise, anywhere, priority
                | binderAttr(Map, KoreSymbolId)       [function, total, symbol(binderAttr)]  // binder{}()
                | macroAliasAttr(Map, KoreSymbolId)   [function, total, symbol(macroAliasAttr)]  // macro{}(), macro-rec{}(), alias'Kywd'{}(), alias-rec{}()
                | unitForm(KoreApp)                   [function, total, symbol(unitForm)]  // unit{}(E{}())
                | elemForm(KoreApp)                   [function, total, symbol(elemForm)]  // element{}(E{}())
                | unitFormOf(KoreApp, KoreId)         [function, total, symbol(unitFormOf)]
                | unitAttr(Map, KoreSymbolId)         [function, total, symbol(unitAttr)]  // F carries unit{}(E{}())
                | unitIn(List)                        [function, total, symbol(unitIn)]
  // The overload attribute in its declared form symbol-overload{}(app, app) (a8's ruling of 2026-12-15,
  // B1M extended): one attribute, an attribute List, two arguments.
  syntax Bool ::= ovlForm(KoreApp)                    [function, total, symbol(ovlForm)]
                | ovlAttrIn(List)                     [function, total, symbol(ovlAttrIn)]
                | ovlTwoApps(KorePatterns)            [function, total, symbol(ovlTwoApps)]
  // hasDomainValues in its declared form hasDomainValues{}() (a8's ruling of 2026-12-15, B1M extended):
  // one attribute; a sort's attributes in the attribute map.
  syntax Bool ::= dvAttr(KoreApp)                     [function, total, symbol(dvAttr)]
                | dvSortAttr(Map, KoreSymbolId)       [function, total, symbol(dvSortAttr)]

  // ---------------------------------------------------------------- 1. a rule's number (t02 (1))
  syntax Span ::= "noSpan"       [symbol(noSpan)]
                | span(Int, Int) [symbol(span)]   // the least and the largest, under numLess
  syntax Num ::= nums(Set, Int, Span) [symbol(nums)]
               | withOwise(Set, Span) [symbol(withOwise)]
               | "badNum"             [symbol(badNum)]
               | "unreadNum"          [symbol(unreadNum)]
  syntax String ::= kstring(KoreString) [function, total, hook(STRING.token2string), symbol(kstring)]
  syntax String ::= unquote(String)     [function, total, symbol(unquote)]
  syntax Bool ::= digitsOnly(String) [function, total, symbol(digitsOnly)]
                | allDigits(String)  [function, total, symbol(allDigits)]
                | digitsScan(String) [function, total, symbol(digitsScan)]   // allDigits by a scan, at a short string
  syntax Num ::= priorityArg(KoreSorts, KorePatterns) [function, total, symbol(priorityArg)]
               | priorityText(String)               [function, total, symbol(priorityText)] | priorityEsc(Bool, String) [function, total, symbol(priorityEsc)]   // whether a backslash stands, the text
  syntax Num ::= priorityDec(DecLit) [function, total, symbol(priorityDec)]
  syntax Bool ::= signedNonneg(String)          [function, total, symbol(signedNonneg)]
                | signedRest(String, String)    [function, total, symbol(signedRest)]   // the sign, the rest
                | zerosOnly(String)             [function, total, symbol(zerosOnly)]
                | allZeros(String)              [function, total, symbol(allZeros)]
                | zerosScan(String)             [function, total, symbol(zerosScan)]   // allZeros by a scan, at a short string
  syntax Marks ::= marks(Num, Bool) [symbol(marks)]   // the priority attributes, owise{}()
  syntax Marks ::= marksOf(List, Marks) [function, total, symbol(marksOf)]
  syntax Num ::= addNum(Num, Num) [function, total, symbol(addNum)]
  syntax Num ::= numOf(List)      [function, total, symbol(numOf)]   // an axiom's attributes
               | numOfMarks(Marks) [function, total, symbol(numOfMarks)]
  syntax Bool ::= numLess(Int, Int) [function, total, symbol(numLess)]
  syntax Span ::= joinSpan(Span, Span) [function, total, symbol(joinSpan)]
  syntax Int  ::= lesser(Int, Int)     [function, total, symbol(lesser)]
                | greater(Int, Int)    [function, total, symbol(greater)]
  syntax Set  ::= candsOf(Num) [function, total, symbol(candsOf)]
  syntax Span ::= spanOf(Num)  [function, total, symbol(spanOf)]
  syntax Int  ::= leastOf(Span) [function, total, symbol(leastOf)]
                | mostOf(Span)  [function, total, symbol(mostOf)]

  // ---------------------------------------------------------------- 2. the rules at a sort
  syntax NRule ::= nrule(Num, KorePattern, KorePattern) [symbol(nrule)]  // number, left, right
  syntax StepRule ::= rl(Int, KorePattern, KorePattern) [symbol(rl)]
  syntax SortMatch ::= sortMatch(Map) [symbol(sortMatch)]
                     | "noSortMatch"  [symbol(noSortMatch)]
  syntax SortMatch ::= matchSort(KoreSort, KoreSort, Map)       [function, total, symbol(matchSort)]
                     | matchSorts(KoreSorts, KoreSorts, Map)    [function, total, symbol(matchSorts)]
                     | matchSortsAt(SortMatch, KoreSorts, KoreSorts) [function, total, symbol(matchSortsAt)]
                     | sortBoundAs(KItem, KoreSort, Map)        [function, total, symbol(sortBoundAs)]
  syntax List ::= rulesAt(List, KoreSort) [function, total, symbol(rulesAt)]   // nrule items
                | instRule(SortMatch, List, KorePattern, KorePattern) [function, total, symbol(instRule)]
                | instOut(Num, Exp, Exp) [function, total, symbol(instOut)]
  syntax Bool ::= instStopIn(List, KoreSort)                         [function, total, symbol(instStopIn)]
                | instStops(SortMatch, KorePattern, KorePattern)     [function, total, symbol(instStops)]
                | expBuilt(Exp)                                      [function, total, symbol(expBuilt)]
  syntax Bool ::= residSortVarIn(List, KoreSort)             [function, total, symbol(residSortVarIn)]   // held rules, the start's sort
                | residSortVarAt(Set, Held, KoreSort)       [function, total, symbol(residSortVarAt)]   // the listed variables beyond the sort's
                | residSortVarBy(SortMatch, Held)           [function, total, symbol(residSortVarBy)]
  syntax List ::= finiteRules(List, Map, Map) [function, total, symbol(finiteRules)]
                | finiteRule(Held, KoreSortVars, Set, Map, Map) [function, total, symbol(finiteRule)]
                | finiteApart(Held, Map, List, Map) [function, total, symbol(finiteApart)]
                | finiteAt(Held, List, Map) [function, total, symbol(finiteAt)]
                | finiteBuilt(Held, Exp, Exp) [function, total, symbol(finiteBuilt)]
  syntax Held ::= nameApart(Held, Map) [function, total, symbol(nameApart)]
  syntax Bool ::= allNullary(List, Map) [function, total, symbol(allNullary)]
                | nullarySort(KItem) [function, total, symbol(nullarySort)]
  syntax Bool ::= anyNum(List, Num)  [function, total, symbol(anyNum)]
                | anySetVar(List)    [function, total, symbol(anySetVar)]
                | allFormed(Map, Map, List) [function, total, symbol(allFormed)]
  syntax Bool ::= freeSetVar(KorePattern, Set)          [function, total, symbol(freeSetVar)]
                | freeSetVarAt(VarAt, KorePattern, Set) [function, total, symbol(freeSetVarAt)]
                | freeSetVarAll(List, Set)              [function, total, symbol(freeSetVarAll)]
                | isSetVar(KorePattern)                 [function, total, symbol(isSetVar)]

  // ---------------------------------------------------------------- 2a. set variables in a rule's sides (SETVARSLICE)
  syntax List ::= setVarRules(Ctx, List) [function, total, symbol(setVarRules)]   // nrule items
                | countedRule(Ctx, NRule) [function, total, symbol(countedRule)]
                | setVarRule(NRule) [function, total, symbol(setVarRule)]

  // ---------------------------------------------------------------- 2b. a right side's variable its left side lacks (N3S2)
  syntax List ::= rhsOnlyRules(List, Map, List)  [function, total, symbol(rhsOnlyRules)]   // the stated axioms, the symbols, nrule items
                | rhsOnlyRule(List, Map, NRule)  [function, total, symbol(rhsOnlyRule)]
                | rhsInsts(List, Map, Num, KorePattern, KorePattern, List, NRule) [function, total, symbol(rhsInsts)]   // .., the number, L, R read, the right-only variables, the axiom
                | rhsInstsBy(List, Num, KorePattern, KorePattern, NRule, List)   [function, total, symbol(rhsInstsBy)]   // the valuations, .., the instances so far
                | rhsVals(List, Map, List, List) [function, total, symbol(rhsVals)]   // .., the variables left, the valuations so far
                | rhsValsExt(List, KorePattern, List) [function, total, symbol(rhsValsExt)]   // the valuations, Y, its generators
                | rhsValsOne(Map, KorePattern, List)  [function, total, symbol(rhsValsOne)]
                | rhsGens(List, Map, KorePattern)     [function, total, symbol(rhsGens)]     // the stated axioms, the symbols, Y
                | rhsGensIn(List, List, Map, KoreSort, Bool) [function, total, symbol(rhsGensIn)]   // the sentences left, all of them, .., only those whose ci have a written one value
                | rhsGensOr(List, List)               [function, total, symbol(rhsGensOr)]
                | rhsConstList(List)                  [function, total, symbol(rhsConstList)]   // the disjuncts' nullary applications
                | rhsVarsIn(Set, KorePattern, List)   [function, total, symbol(rhsVarsIn)]   // the left side's free variables, a right side, those found so far
                | rhsVarsAll(Set, KorePatterns, List) [function, total, symbol(rhsVarsAll)]
  syntax KorePattern ::= exUnconf(KorePattern) [function, total, symbol(exUnconf)]
  syntax Bool ::= plainNum(Num)                 [function, total, symbol(plainNum)]
                | rhsConstAt(KItem, KoreSort)   [function, total, symbol(rhsConstAt)]   // a symbol's entry, the sort
                | rhsAllConsts(Map, KoreSort, List) [function, total, symbol(rhsAllConsts)]   // the symbols, the sort, the disjuncts
  syntax Bool ::= rhsOneVals(List, List)          [function, total, symbol(rhsOneVals)]   // the stated axioms, the constants
                | rhsOneValIn(List, KoreSymbolId) [function, total, symbol(rhsOneValIn)]
  syntax Bool ::= negOnly(KorePattern)     [function, total, symbol(negOnly)]
                | negOnlyAll(KorePatterns) [function, total, symbol(negOnlyAll)]
  syntax KorePattern  ::= negTop(KorePattern)     [function, total, symbol(negTop)]
  syntax KorePatterns ::= negTopAll(KorePatterns) [function, total, symbol(negTopAll)]
  syntax Bool ::= besideOnly(KorePattern, KorePattern) [function, total, symbol(besideOnly)]
                | posOnly(KorePattern)                 [function, total, symbol(posOnly)]
                | posOnlyAll(KorePatterns)             [function, total, symbol(posOnlyAll)]
  syntax Set ::= elemNames(KorePattern) [function, total, symbol(elemNames)]
               | elemNamesAll(List)     [function, total, symbol(elemNamesAll)]
  syntax KoreId ::= koreIdOf(String) [function, total, hook(STRING.string2token), symbol(koreIdOf)]
  syntax String ::= occName(Int) [function, total, symbol(occName)]
  syntax Int ::= freeIndex(Set, Int) [function, total, symbol(freeIndex)]
  syntax RenP  ::= renP(KorePattern, Int)   [symbol(renP)]
  syntax RenPs ::= renPs(KorePatterns, Int) [symbol(renPs)]
  syntax RenP  ::= occRen(Set, KorePattern, Int)                 [function, total, symbol(occRen)]
                 | appRen(KoreSymbolId, KoreSorts, RenPs)        [function, total, symbol(appRen)]
                 | andRen(KoreSort, RenPs)                       [function, total, symbol(andRen)]
  syntax RenPs ::= occRenAll(Set, KorePatterns, Int)             [function, total, symbol(occRenAll)]
                 | consRen(RenP, Set, KorePatterns)              [function, total, symbol(consRen)]
                 | consRenTail(KorePattern, RenPs)               [function, total, symbol(consRenTail)]
  syntax KorePattern ::= renOf(RenP) [function, total, symbol(renOf)]
  syntax Bool   ::= anySetVarRhs(List)  [function, total, symbol(anySetVarRhs)]
  syntax String ::= setVarTicket(List)  [function, total, symbol(setVarTicket)]
  syntax Prep ::= setVarStop(List) [symbol(setVarStop)]   // nrule items
  syntax Answer ::= setVarEnd(Map, Map, Map, List, List, List, KorePattern) [function, total, symbol(setVarEnd)]   // sorts, symbols, attributes, stated, rewrite axioms, rules at S, start
  syntax Answer ::= svImage(Map, Map, List, KorePattern) [function, total, symbol(svImage)]
                  | svRange(Map, KItem, KoreSymbolId, KoreSymbolId, KoreSort, Answer) [function, total, symbol(svRange)]
  syntax KorePattern ::= svAt(KoreSymbolId, KoreId, KoreSort) [function, total, symbol(svAt)]
  syntax Bool ::= svPair(Map, Map, Map, List, List, List, KorePattern) [function, total, symbol(svPair)]
                | svSym(Map, Map, Map, KoreSymbolId, KoreSorts, KoreSort) [function, total, symbol(svSym)]   // sorts, symbols, attributes, the name, its arguments, its result
                | svSortFree(Map, KoreSort)                [function, total, symbol(svSortFree)]
                | svDeclIs(Map, KoreSymbolId, SymDecl)     [function, total, symbol(svDeclIs)]
                | svOneValues(List)                        [function, total, symbol(svOneValues)]
                | svOneValueOf(List, KoreSymbolId)         [function, total, symbol(svOneValueOf)]
  syntax Bool ::= svOthersOff(Map, KoreSort, Set, List) [function, total, symbol(svOthersOff)]   // symbols, S, {f, g, c}, every symbol
                | svOffS(KItem, KoreSort)               [function, total, symbol(svOffS)]
  syntax Bool ::= svNoCtorAt(Map, Map, KoreSort, List) [function, total, symbol(svNoCtorAt)]   // attributes, symbols, S, symIds
  syntax Bool ::= nameAttrsOnly(List) [function, total, symbol(nameAttrsOnly)]   // a declaration's attributes
  syntax Set ::= svConstOf(KorePattern) [function, total, symbol(svConstOf)]
  syntax KorePattern ::= side(KorePattern) [function, total, symbol(side)]
  syntax Req ::= "noReq"          [symbol(noReq)]
               | req(KorePattern) [symbol(req)]
  syntax KorePattern ::= lhsTerm(KorePattern) [function, total, symbol(lhsTerm)]
  syntax Req ::= lhsReq(KorePattern) [function, total, symbol(lhsReq)]
  syntax KorePattern ::= reqLitLast(KorePattern) [function, total, symbol(reqLitLast)]   // a requires; \equals(\dv, E), E a predicate, written \equals(E, \dv)
  syntax KorePattern  ::= cutTerm(KorePattern)                                          [function, total, symbol(cutTerm)]
                        | cutAnd(Bool, Bool, KoreSort, KorePattern, KorePattern)        [function, total, symbol(cutAnd)]
                        | predAt(KoreSort, KorePattern)                                 [function, total, symbol(predAt)]
  syntax KorePatterns ::= cutAll(KorePatterns)                                          [function, total, symbol(cutAll)]
                        | predAtAll(KoreSort, KorePatterns)                             [function, total, symbol(predAtAll)]
  syntax Req ::= reqsIn(KorePattern, Req)                                               [function, total, symbol(reqsIn)]
               | reqsAnd(Bool, Bool, KoreSort, KorePattern, KorePattern, Req)           [function, total, symbol(reqsAnd)]
               | reqsAll(KorePatterns, Req)                                             [function, total, symbol(reqsAll)]
               | addPred(Req, KoreSort, KorePattern)                                    [function, total, symbol(addPred)]
               | joinReq(Req, KoreSort, KorePattern)                                    [function, total, symbol(joinReq)]
  syntax Bool ::= cutPred(KorePattern) [function, total, symbol(cutPred)]
  syntax Bool ::= reqRead(Map, Map, Req, KorePattern) [function, total, symbol(reqRead)]   // the requires, the term part
                | eqReqRead(Bool, Map, Map, KorePattern, KorePattern) [function, total, symbol(eqReqRead)]   // reqAtBool's verdict, .., the \equals, the term part
  syntax Bool ::= predRead(Map, Map, KorePattern) [function, total, symbol(predRead)]
  syntax Bool ::= floorRead(Bool, Map, Map, KorePattern) [function, total, symbol(floorRead)]
  syntax KorePattern ::= dropNotNot(KorePattern) [function, total, symbol(dropNotNot)]
  syntax KorePattern  ::= ceilVarTop(KoreElemVar, KorePattern)   [function, total, symbol(ceilVarTop)]
  syntax KorePatterns ::= ceilVarTopAll(KoreElemVar, KorePatterns) [function, total, symbol(ceilVarTopAll)]
  syntax KorePattern  ::= ceilVarIf(Bool, KorePattern)          [function, total, symbol(ceilVarIf)]
  syntax Bool ::= reqAtBool(Map, KorePattern) [function, total, symbol(reqAtBool)]
  syntax EnsSplit ::= ensNone(KorePattern)              [symbol(ensNone)]
                    | ensPart(KorePattern, KorePattern) [symbol(ensPart)]   // R0, the term part, and the ensures
                    | ensPlain(KorePattern, KorePattern) [symbol(ensPlain)]   // a plain meet of a term and an ensures-form predicate, not written as an ensures
  syntax EnsSplit ::= ensSplit(Map, KorePattern) [function, total, symbol(ensSplit)]   // attributes, a right side
  syntax Bool ::= ensForm(Map, KorePattern)      [function, total, symbol(ensForm)]
                | ensFormW(Map, KorePattern)     [function, total, symbol(ensFormW)]   // the ensures form as written, the literal second
                | ensRead(Map, Map, EnsSplit)    [function, total, symbol(ensRead)]
  syntax KorePattern ::= ensSwap(KorePattern)            [function, total, symbol(ensSwap)]      // an \equals with its operands swapped
                       | ensLitLast(Map, KorePattern)    [function, total, symbol(ensLitLast)]   // an ensures with the literal second
  syntax Bool ::= ctorSym(Map, Map, KoreSymbolId)            [function, total, symbol(ctorSym)]
                | ctorTerm(Map, Map, KorePattern, Bool)      [function, total, symbol(ctorTerm)]   // variables allowed
                | ctorTerms(Map, Map, KorePatterns, Bool)    [function, total, symbol(ctorTerms)]
  syntax Bool ::= isPlainSym(KItem) [function, total, symbol(isPlainSym)]
  syntax List ::= ruleList(List) [function, total, symbol(ruleList)]

  // ---- the decided defaults of a rule's number (KDEFAULTS, k-rust-a8's ruling, 2026-11-27)
  syntax Int ::= ruleNum(Num) [function, total, symbol(ruleNum)]
  syntax Bool ::= badBears(List) [function, total, symbol(badBears)]   // a List of nrule
  syntax Prep ::= ready(List)      [symbol(ready)]   // rl items
                | stopWith(Answer) [symbol(stopWith)]
  syntax Prep ::= prepare(Ctx, Map, Map, List, List, KoreSort) [function, total, symbol(prepare)]
                | prepareAt(Map, Map, List)         [function, total, symbol(prepareAt)]
  // A ground function application in a rewrite axiom's left side (section 2, rule
  // [t02-lhs-function-read]): the retry after the gate's ticketFnLhs, the heads read, the hidden rules.
  syntax Prep ::= lhsReady(List)                              [symbol(lhsReady)]   // rl items whose left-side values the run's start evaluates
                | prepareWith(Ctx, Map, Map, List)            [function, total, symbol(prepareWith)]
                | lhsFnRetry(Ctx, Map, Map, List, Prep)       [function, total, symbol(lhsFnRetry)]
                | lhsFnRetryBy(Ctx, Map, Map, List, List)     [function, total, symbol(lhsFnRetryBy)]   // the rules, the hidden rules
                | lhsReadyOf(Prep)                            [function, total, symbol(lhsReadyOf)]
  syntax List ::= lhsReadyAll(List)                           [function, total, symbol(lhsReadyAll)]
                | lhsHideRules(Ctx, Map, Map, List)           [function, total, symbol(lhsHideRules)]
  syntax Bool ::= lhsFnHead(Map, Map, KoreSymbolId)           [function, total, symbol(lhsFnHead)]
                | lhsFnRead(Ctx, Map, Map, KoreSymbolId)      [function, total, symbol(lhsFnRead)]
                | lhsFnByValue(Ctx, KoreSymbolId)             [function, total, symbol(lhsFnByValue)]
                | lhsFnByFacts(Ctx, KoreSymbolId)             [function, total, symbol(lhsFnByFacts)]
                | lhsFnGround(Ctx, Map, Map, KorePattern)     [function, total, symbol(lhsFnGround)]
                | lhsFnGroundBy(Bool, Ctx, Map, Map, KorePatterns) [function, total, symbol(lhsFnGroundBy)]
                | lhsFnGroundAll(Ctx, Map, Map, KorePatterns) [function, total, symbol(lhsFnGroundAll)]
                | lhsFnOpenAll(Ctx, Map, Map, KorePatterns)   [function, total, symbol(lhsFnOpenAll)]   // each argument an element variable or ground
                | lhsValueRead(Ctx, KorePattern)              [function, total, symbol(lhsValueRead)]
                | lhsValueReadBy(Bool, Ctx, KorePatterns)     [function, total, symbol(lhsValueReadBy)]
                | lhsValueReadAll(Ctx, KorePatterns)          [function, total, symbol(lhsValueReadAll)]
  // The same reading at an equation's argument patterns (kore-eval.k, eqArgsRead; a8's FORCEDEQ ruling R1)
  syntax Bool ::= eqArgsRead(Ctx, KorePatterns)               [function, total, symbol(eqArgsRead)]
                | eqArgFn(Ctx, KoreSymbolId)                  [function, total, symbol(eqArgFn)]
  syntax KorePattern ::= eqArgHide(Ctx, KorePattern)          [function, total, symbol(eqArgHide)]
                       | eqArgHideBy(Bool, Ctx, KoreSymbolId, KorePatterns) [function, total, symbol(eqArgHideBy)]
  syntax KorePatterns ::= eqArgHideAll(Ctx, KorePatterns)     [function, total, symbol(eqArgHideAll)]
  syntax KorePattern ::= lhsHide(Ctx, Map, Map, KorePattern)                  [function, total, symbol(lhsHide)]
                       | lhsHideAt(Bool, Ctx, Map, Map, KorePattern)          [function, total, symbol(lhsHideAt)]
                       | lhsHideBy(Bool, Ctx, Map, Map, KorePattern)          [function, total, symbol(lhsHideBy)]
                       | lhsHideUnder(Bool, Ctx, Map, Map, KorePattern)       [function, total, symbol(lhsHideUnder)]
                       | lhsHideGround(Bool, KorePattern)                     [function, total, symbol(lhsHideGround)]
  syntax KorePatterns ::= lhsHideAll(Ctx, Map, Map, KorePatterns)             [function, total, symbol(lhsHideAll)]
  // The run's start: each left-side application read by its value, evaluated (section 5, lhsReady).
  syntax LhsVals ::= lhsValsOk(List) [symbol(lhsValsOk)]
                   | "lhsValsStop"   [symbol(lhsValsStop)]
                   | lhsVals(Ctx, Map, List, List)                                    [function, total, symbol(lhsVals)]
                   | lhsValsRule(Ctx, Map, Int, LhsPat, KorePattern, List, List)      [function, total, symbol(lhsValsRule)]
  syntax LhsPat ::= lpOk(KorePattern) [symbol(lpOk)]
                  | "lpStop"          [symbol(lpStop)]
                  | lhsValPat(Ctx, Map, KorePattern)                [function, total, symbol(lhsValPat)]
                  | lhsValPatBy(Bool, Ctx, Map, KorePattern)        [function, total, symbol(lhsValPatBy)]
                  | lhsValApp(Bool, Ctx, Map, KorePattern)          [function, total, symbol(lhsValApp)]
                  | lhsValOf(Ctx, EvRes)                            [function, total, symbol(lhsValOf)]
                  | lpAnd(KoreSort, LhsPats)                        [function, total, symbol(lpAnd)]
                  | lpApp(KoreSymbolId, KoreSorts, LhsPats)         [function, total, symbol(lpApp)]
  syntax LhsPats ::= lpsOk(KorePatterns) [symbol(lpsOk)]
                   | "lpsStop"           [symbol(lpsStop)]
                   | lhsValPats(Ctx, Map, KorePatterns)             [function, total, symbol(lhsValPats)]
                   | lpCons(LhsPat, LhsPats)                        [function, total, symbol(lpCons)]
  syntax KItem ::= lhsBegin(LhsVals, Ctx, Map, KorePattern) [symbol(lhsBegin)]
  syntax Prep ::= orders(List)                [symbol(orders)]   // ready(..) items, one per class
                | ruleOrders(List)            [function, total, symbol(ruleOrders)]
  syntax List ::= orderNums(List)             [function, total, symbol(orderNums)]
                | fixedNums(List)             [function, total, symbol(fixedNums)]
                | readyAt(List, List)         [function, total, symbol(readyAt)]
                | ruleListAt(List, Int)       [function, total, symbol(ruleListAt)]
  syntax Int  ::= badCount(List)              [function, total, symbol(badCount)]

  // ---------------------------------------------------------------- 3. the facts the text writes
  syntax Facts ::= facts(Set, Set, Set, Map, Map) [symbol(facts)]  // one value, apart pairs (and overload pairs), one way, attributes, symbols
  syntax Facts ::= factsOf(List, Facts)          [function, total, symbol(factsOf)]   // a List of Held
                 | factOf(Facts, KorePattern)    [function, total, symbol(factOf)]
  syntax DPair ::= dpair(KoreSymbolId, KoreSymbolId) [symbol(dpair)]
                 | ovlPair(KoreSymbolId, KoreSymbolId) [symbol(ovlPair)]   // Q, P: P a more specific overload of Q (section 3b)
                 | ovlMember(KoreSymbolId)             [symbol(ovlMember)] // a symbol of an overload family (section 3b)
                 | ovlInj(KoreSymbolId, KoreSymbolId, KoreSymbolId) [symbol(ovlInj)]   // Q, P, I: Q and P's overload axiom writes the injection I (section 3b, t841)
  syntax Bool ::= distinctVars(KorePatterns, Set)              [function, total, symbol(distinctVars)]  // names seen
                | pairedAnds(KorePatterns, KorePatterns, KorePatterns) [function, total, symbol(pairedAnds)]
  syntax Set  ::= varNames(KorePatterns)                       [function, total, symbol(varNames)]
  syntax Why ::= "noWhy"     [symbol(noWhy)]
               | why(Answer) [symbol(why)]
  syntax Int ::= whyRank(Why) [function, total, symbol(whyRank)]
  syntax Why ::= worse(Why, Why) [function, total, symbol(worse)]
  syntax Bool ::= ticketBefore(String, String) [function, total, symbol(ticketBefore)]
                | factTicket(String)           [function, total, symbol(factTicket)]
  syntax Why ::= oneValueWhy(Facts, KoreSymbolId)            [function, total, symbol(oneValueWhy)]
               | apartWhy(Facts, KoreSymbolId, KoreSymbolId) [function, total, symbol(apartWhy)]
               | oneWayWhy(Facts, KoreSymbolId)              [function, total, symbol(oneWayWhy)]
               | oneWayIn(Facts, KorePattern)                [function, total, symbol(oneWayIn)]
               | oneWayInAll(Facts, KorePatterns)            [function, total, symbol(oneWayInAll)]
               | valuesIn(Facts, KItem)                      [function, total, symbol(valuesIn)]   // a KItem: mergeSub's valuation value (CASTST2)
               | valuesInAll(Facts, KorePatterns)            [function, total, symbol(valuesInAll)]
               | termsValuesWhy(Facts, List)                 [function, total, symbol(termsValuesWhy)]
  syntax Bool ::= totalFunction(Map, Map, KoreSymbolId) [function, total, symbol(totalFunction)]   // symbols, attributes
                | unparamSym(KItem)                    [function, total, symbol(unparamSym)]      // no sort parameters, hooked or not
                | totalFnAttrs(Map, KoreSymbolId)        [function, total, symbol(totalFnAttrs)]    // function (by name) and total{}()
  syntax Bool ::= apartStated(Set, Set, Map, KoreSymbolId, KoreSymbolId) [function, total, symbol(apartStated)]
                | carrierApart(Set, Set, Map, KoreSymbolId, KoreSymbolId) [function, total, symbol(carrierApart)]

  // ---- an anywhere symbol apart by root class (ANYWHERE2; kk:t818-kore-anywhere-apart, decided
  syntax EqItem  ::= t818Pair(KoreSymbolId, KoreSymbolId)        [symbol(t818Pair)]
  syntax AnySide ::= aside(AnyRoot, AnyRoot, KoreSort, Set)     [symbol(aside)]   // an equation's two sides' roots, its sort, the symbols below the roots and in its premise
                   | akey(KoreSymbolId)                          [symbol(akey)]    // F heads the left side of an anywhere equation
  syntax AnyRoot ::= anyRoot(KoreSymbolId)                       [symbol(anyRoot)]
                   | "anyNoRoot"                                 [symbol(anyNoRoot)]
  syntax Facts   ::= t818Record(List, Facts)                     [function, total, symbol(t818Record)]   // the statements, the facts
                   | t818With(List, Facts)                       [function, total, symbol(t818With)]     // the sides, the facts
  syntax Set     ::= t818Pairs(List, List, Set, Map, Map)        [function, total, symbol(t818Pairs)]    // the sides, the keyed symbols, Fu, attributes, symbols
                   | t818PairsIn(KoreSymbolId, RootClass, List, Set, Map, Map) [function, total, symbol(t818PairsIn)]   // F, R(F), the sides, ..
                   | t818PairsAt(KoreSymbolId, Set, List, Set, Map, Map) [function, total, symbol(t818PairsAt)]   // F, R(F), the symbols to try as C, ..
  syntax RootClass ::= rclass(Set, List)                         [symbol(rclass)]  // R(F) as a Set, its members as a List
                     | rootClass(List, List, Set, List)          [function, total, symbol(rootClass)]    // the sides, the worklist, the class, its members
  syntax List    ::= anySidesOf(List, Map)                       [function, total, symbol(anySidesOf)]   // the statements, attributes
                   | anyKeys(List)                               [function, total, symbol(anyKeys)]      // the sides: the keyed symbols, once each
                   | anyKeysOf(List, Set)                        [function, total, symbol(anyKeysOf)]
                   | rootNext(List, KoreSymbolId)                [function, total, symbol(rootNext)]
                   | anySentence(KorePattern, Bool, Map)         [function, total, symbol(anySentence)]  // a sentence (closedSen), keyed, attributes
                   | anyConcl(KorePattern, Bool, List, Set, Map) [function, total, symbol(anyConcl)]     // a conclusion, keyed, the premise (none or one), its symbols, attributes
                   | anyConcls(KorePatterns, Bool, List, Set, Map) [function, total, symbol(anyConcls)]
                   | anyConclBy(Bool, Bool, KorePattern, KorePattern, KoreSort, Bool, Set, Map) [function, total, symbol(anyConclBy)]   // A bound, B bound, the two sides, ..
                   | anyConclAt(KorePattern, KorePattern, KoreSort, Bool, Set, Map) [function, total, symbol(anyConclAt)]   // the two sides, the sort, ..
  syntax Bool    ::= anyBinds(List, KorePattern)                 [function, total, symbol(anyBinds)]     // the premise (none or one), a side
                   | anyBindsIn(KorePattern, Set)                [function, total, symbol(anyBindsIn)]   // a premise conjunct, the side's argument variable names
                   | anyVarIn(KorePattern, Set)                  [function, total, symbol(anyVarIn)]
                   | anyOneHead(KorePattern, KorePattern)        [function, total, symbol(anyOneHead)]
  syntax Set     ::= anyBelow(KorePattern)                       [function, total, symbol(anyBelow)]     // the symbols applied below a side's root
  syntax AnyRoot ::= anyRootOf(KorePattern)                      [function, total, symbol(anyRootOf)]
  syntax Bool    ::= anySidesBound(List, Set, KoreSort, Set, Map) [function, total, symbol(anySidesBound)]  // the sides, R(F), F's result sort, Fu, attributes
                   | anyNamedBound(AnyRoot, AnyRoot, Set, Map)   [function, total, symbol(anyNamedBound)]
                   | anySideBound(AnyRoot, AnyRoot, KoreSort, Set, Set, KoreSort) [function, total, symbol(anySideBound)]
                   | anySortAt(KoreSort, KoreSort)               [function, total, symbol(anySortAt)]      // an equation's sort, F's: it may hold F's terms
                   | anyRootsFree(List, Set, Map)                [function, total, symbol(anyRootsFree)]   // R(F)'s members, Fu, attributes
                   | anyLawFree(List, Map, Map, KoreSort)        [function, total, symbol(anyLawFree)]     // the symbols, attributes, symbols, F's result sort
                   | t818Partner(Set, Map, Map, KoreSymbolId, KoreSymbolId) [function, total, symbol(t818Partner)]   // Fu, attributes, symbols, F, C
  syntax KItem ::= identityAt(KoreSymbolId) [symbol(identityAt)]
  syntax Facts ::= recordSides(List, List, Facts) [function, total, symbol(recordSides)]
                 | identityOnly(List, Facts) [function, total, symbol(identityOnly)]
                 | identitySide(List, List, Facts) [function, total, symbol(identitySide)]
  syntax List ::= anywhereAxioms(List) [function, total, symbol(anywhereAxioms)]

  // ---------------------------------------------------------------- 3b. overload families (OVLSLICE, increment 1)
  syntax Bool  ::= ovlAxiom(Facts, KorePattern, List)                  [function, total, symbol(ovlAxiom)]
                 | ovlAttr(List, KoreSymbolId, KoreSymbolId)           [function, total, symbol(ovlAttr)]
                 | ovlArgs(Map, KorePatterns, KorePatterns, KoreSorts, KoreSorts) [function, total, symbol(ovlArgs)]
                 | ovlArg(Map, KorePattern, KorePattern, KoreSort, KoreSort)      [function, total, symbol(ovlArg)]
                 | ovlBoth(Set, KoreSymbolId, KoreSymbolId)            [function, total, symbol(ovlBoth)]
  syntax Facts ::= ovlRecord(Facts, KorePattern)                       [function, total, symbol(ovlRecord)]
  syntax List ::= ovlOriented(List, Map, Map)                          [function, total, symbol(ovlOriented)]   // the theory's axioms (theoryHeld), attributes, symbols
  syntax KorePattern ::= ovlOrient(Map, Map, KorePattern, List)        [function, total, symbol(ovlOrient)]     // attributes, symbols, an axiom's pattern, its attributes
  syntax Bool ::= ovlRoles(Map, Map, KorePattern, List)                [function, total, symbol(ovlRoles)]
  syntax KoreSorts ::= ovlSorts(Map, KoreSymbolId)                     [function, total, symbol(ovlSorts)]   // a symbol's argument sorts
  syntax KoreSorts ::= declArgSorts(KItem) [function, total, symbol(declArgSorts)]   // F's entry
  syntax Facts ::= ovlTopRecord(Facts, KorePattern, List) [function, total, symbol(ovlTopRecord)]   // .., the sentence, its attributes
                 | ovlTopAttrs(Facts, List)              [function, total, symbol(ovlTopAttrs)]
  syntax Set ::= ovlInjsWritten(KoreSymbolId, KoreSymbolId, KorePatterns) [function, total, symbol(ovlInjsWritten)]
  syntax String ::= ticketOvlUncovered() [function, total, symbol(ticketOvlUncovered)]
  syntax Bool ::= ovlOutsideApart(Facts, KoreSymbolId, KoreSymbolId)   [function, total, symbol(ovlOutsideApart)]
                | ovlOutsideUndecided(Facts, KoreSymbolId, KoreSymbolId)    [function, total, symbol(ovlOutsideUndecided)]
                | ovlOutside(Facts, KoreSymbolId, KoreSymbolId)        [function, total, symbol(ovlOutside)]   // .., the member, the constructor outside
                | ovlFamClosed(Facts, KoreSymbolId)                    [function, total, symbol(ovlFamClosed)]
                | ovlFamClosedIn(Facts, KoreSymbolId, List)            [function, total, symbol(ovlFamClosedIn)]   // .., M, M's family (ovlFamOf)
                | ovlFamOpen(Facts, KoreSymbolId)                      [function, total, symbol(ovlFamOpen)]
  syntax List ::= ovlFamOf(Facts, KoreSymbolId)                        [function, total, symbol(ovlFamOf)]
  syntax String ::= apartTicket(Facts, KoreSymbolId, KoreSymbolId)     [function, total, symbol(apartTicket)]
  syntax Bool ::= ovlApartAt(Bool, Facts, KoreSymbolId)          [function, total, symbol(ovlApartAt)]       // ovlOutside's value, .., the member
                | ovlUndecidedAt(Bool, Facts, KoreSymbolId)      [function, total, symbol(ovlUndecidedAt)]   // ovlOutside's value, .., the member
                | ovlUndecidedBy(Bool, Facts, KoreSymbolId)      [function, total, symbol(ovlUndecidedBy)]   // ovlFamClosed's value, .., the member
                | ovlOutsideBy(Bool, Bool, Facts, KoreSymbolId)  [function, total, symbol(ovlOutsideBy)]     // the guards, equatedSym(M) in Fu, .., M
  syntax EqItem ::= ovlOtherEq(KoreSymbolId) [symbol(ovlOtherEq)]   // F occurs in a sentence that is no overload axiom ovlRecord reads (heading it, or anywhere in a sentence of no ovlStatesNoEq form)
  syntax Facts ::= ovlEqRecord(Facts, KorePattern) [function, total, symbol(ovlEqRecord)]
  syntax Set ::= ovlOccTag(List)                   [function, total, symbol(ovlOccTag)]
  syntax List ::= ovlOccurs(KorePattern)           [function, total, symbol(ovlOccurs)]
  syntax Bool ::= ovlOneValue(KorePattern)         [function, total, symbol(ovlOneValue)]
                | ovlStatesNoEq(KorePattern)       [function, total, symbol(ovlStatesNoEq)]
                | ovlApartSen(KorePattern)         [function, total, symbol(ovlApartSen)]
                | ovlOneWaySen(KorePattern)        [function, total, symbol(ovlOneWaySen)]
  syntax Bool ::= ovlFamClean(Facts, KoreSymbolId)    [function, total, symbol(ovlFamClean)]
                | ovlOutsideFam(Facts, KoreSymbolId)   [function, total, symbol(ovlOutsideFam)]
                | ovlAllClean(Facts, List)            [function, total, symbol(ovlAllClean)]
  syntax EqItem ::= ovlVarAt(KoreSort) [symbol(ovlVarAt)]   // a sentence counted toward ovlFamClean has a variable side of this sort
  syntax List ::= ovlVarsOf(KorePattern)                     [function, total, symbol(ovlVarsOf)]
                | ovlVarSides(KorePattern)                   [function, total, symbol(ovlVarSides)]
                | ovlVarSidesAll(List)                       [function, total, symbol(ovlVarSidesAll)]
                | ovlVarSort(KorePattern)                    [function, total, symbol(ovlVarSort)]
                | ovlVarSortBut(KorePattern, KoreId, KoreSort) [function, total, symbol(ovlVarSortBut)]   // a side, the variable \exists binds around it
                | ovlResultCone(Map, Map, Set, KoreSymbolId) [function, total, symbol(ovlResultCone)]   // symbols, attributes, the one-way symbols, a member: every sort its terms reach
                | ovlConeOf(Map, KoreSorts)                  [function, total, symbol(ovlConeOf)]       // the edges, the result sort (one item) or none
  syntax Set ::= ovlVarTag(List)                             [function, total, symbol(ovlVarTag)]
  syntax KoreSorts ::= ovlResultOf(KItem)                    [function, total, symbol(ovlResultOf)]    // F's entry: its result sort, one item, or none
  syntax Bool ::= ovlVarAbove(Set, List)                     [function, total, symbol(ovlVarAbove)]
  syntax List ::= ovlWholeSide(KorePattern, KoreSort)       [function, total, symbol(ovlWholeSide)]   // a side, the operand sort of its \equals or \in
                | ovlWholeSideBut(KorePattern, KorePattern, KoreId, KoreSort, KoreSort) [function, total, symbol(ovlWholeSideBut)]   // a side, the other side, the variable \exists binds around them, its sort, the operand sort
  syntax Bool ::= ovlOneTerm(KorePattern, KoreId)            [function, total, symbol(ovlOneTerm)]   // an application of distinct element variables, none the bound one
  syntax OvlPos ::= ovlAppPos(KoreSymbolId, KoreSorts) [symbol(ovlAppPos)]   // an application's position, its sort read with the symbols
                  | "ovlAnyPos"                          [symbol(ovlAnyPos)]   // a position whose sort is not read: every member reached
  syntax EqItem ::= "ovlVarAny"                          [symbol(ovlVarAny)]   // a sentence counted toward ovlFamClean has a position at every sort
  syntax List ::= ovlSideAt(KorePattern, KoreSort)       [function, total, symbol(ovlSideAt)]     // a side, the operand sort of its \equals or \in
                | ovlInner(KorePattern)                  [function, total, symbol(ovlInner)]      // the positions strictly below a pattern
                | ovlInnerAll(List)                      [function, total, symbol(ovlInnerAll)]
                | ovlPosOf(KorePattern)                  [function, total, symbol(ovlPosOf)]      // a pattern's own position
                | ovlPosSorts(Map, List)                 [function, total, symbol(ovlPosSorts)]   // the symbols, the positions: each application's sort read
                | ovlAppSort(KItem, KoreSorts)           [function, total, symbol(ovlAppSort)]    // F's entry, its sort arguments
                | ovlInstSort(Inst, KoreSort)            [function, total, symbol(ovlInstSort)]
  syntax KItem ::= "ovlAnySrc"  [symbol(ovlAnySrc)]    // the edges' key of a symbol's argument at a sort variable: from every sort
                 | "ovlConeAll" [symbol(ovlConeAll)]   // a cone item: every sort reached
  syntax Map  ::= ovlReachEdges(Map, Map, Set, List, Map) [function, total, symbol(ovlReachEdges)]   // symbols, attributes, the one-way symbols, symIds, the written supersorts
                | ovlReachFold(Map, Map, Set, List, Map)  [function, total, symbol(ovlReachFold)]
                | ovlReachPut(Map, List, KItem)           [function, total, symbol(ovlReachPut)]    // edges, the sources, the target
  syntax Bool ::= ovlReachSym(Map, Set, KoreSymbolId)     [function, total, symbol(ovlReachSym)]
  // The overload-named symbols and ovlReachEdges' map, read once a context (ovlCx) and kept in At
  // under ovlMemoKey with the Fu, Sy and In they were read at (section 3b).
  syntax KItem ::= ovlMemo(Set, Map, Set, List, KItem)    [symbol(ovlMemo)]   // Fu, Sy, In, the overload-named symbols in symIds' order, ovlReachEdges' map (ovlMemoKey where none is kept)
                 | "ovlMemoKey"                           [symbol(ovlMemoKey)]
  syntax List ::= ovlScanIds(Facts)                       [function, total, symbol(ovlScanIds)]     // the symbols ovlScan visits
                | ovlScanIdsBy(KItem, Set, Map)           [function, total, symbol(ovlScanIdsBy)]   // At's ovlMemoKey entry (ovlMemoKey itself at none), Fu, At
                | ovlNamedIds(Set, List)                  [function, total, symbol(ovlNamedIds)]    // Fu, symIds: the overload-named ones
  syntax Map  ::= ovlReachOf(Map, Map, Set)               [function, total, symbol(ovlReachOf)]     // symbols, attributes, In: ovlReachEdges' map
                | ovlReachBy(KItem, Map, Map, Set)        [function, total, symbol(ovlReachBy)]     // At's ovlMemoKey entry, ..
  syntax Ctx  ::= ovlCx(Ctx)                              [function, total, symbol(ovlCx)]
                | ovlCxBy(List, Ctx)                      [function, total, symbol(ovlCxBy)]        // the overload-named symbols, ..
  syntax List ::= ovlReachSrcs(KItem)                     [function, total, symbol(ovlReachSrcs)]   // F's entry: a source per argument
                | ovlReachSrcsOf(KoreSorts)               [function, total, symbol(ovlReachSrcsOf)]
                | ovlReachList(Map, List, Set)            [function, total, symbol(ovlReachList)]   // edges, to visit, seen
  syntax KItem ::= ovlReachDst(KItem)                     [function, total, symbol(ovlReachDst)]    // F's entry: its result sort, or every sort
  syntax KItem ::= "ovlNjKey" [symbol(ovlNjKey)]
                 | ovlNj(KoreSort, KorePatterns, List)     [symbol(ovlNj)]         // a no-junk sentence: S, its disjuncts, the symbols it applies
                 | ovlNjListed(KoreSymbolId, KoreSorts)    [symbol(ovlNjListed)]   // a generator a disjunct lists: the symbol, its sort arguments
  syntax Map ::= ovlNjPut(Map, KorePattern)                 [function, total, symbol(ovlNjPut)]
               | ovlNjPutB(Map, KorePattern, KorePattern)   [function, total, symbol(ovlNjPutB)]   // At, the body, the sentence
  syntax KorePattern ::= ovlNjBody(KorePattern)             [function, total, symbol(ovlNjBody)]
  syntax List ::= ovlNjOccurs(KorePattern)                  [function, total, symbol(ovlNjOccurs)]
                | ovlNjGens(KorePatterns)                   [function, total, symbol(ovlNjGens)]
                | ovlNjGen(KorePattern, Set)                [function, total, symbol(ovlNjGen)]   // a disjunct, the variables its prefix binds
  syntax Bool ::= ovlNjShape(KorePattern)                   [function, total, symbol(ovlNjShape)]
                | ovlNjOr(KorePattern)                      [function, total, symbol(ovlNjOr)]
                | ovlNjCounts(Facts, KoreSymbolId, List)    [function, total, symbol(ovlNjCounts)]   // the facts, a member, the no-junk sentences
                | ovlNjBy(Bool, Facts, KoreSort, KorePatterns) [function, total, symbol(ovlNjBy)]   // the sentence applies the member, the facts, S, the disjuncts
                | ovlNjComplete(Facts, KoreSort, List)      [function, total, symbol(ovlNjComplete)]   // the facts, S, the listed generators
                | ovlNjCtors(Map, Map, Set, KoreSort, List, List) [function, total, symbol(ovlNjCtors)]   // attributes, symbols, the facts' first Set, S, the listed, the symbols
                | ovlNjPairs(Map, Set, KoreSort, List, List) [function, total, symbol(ovlNjPairs)]   // attributes, the facts' first Set, S, the listed, the written pairs
                | ovlNjVia(Map, Set, KoreSort, KoreSort, List) [function, total, symbol(ovlNjVia)]   // .., S, B, the listed
                | ovlNjIn(KItem, List)                      [function, total, symbol(ovlNjIn)]
  syntax LinvSide ::= linvAt(KoreSort) [symbol(linvAt)]
  syntax EqItem ::= ovlVarLinv(KoreSort)  [symbol(ovlVarLinv)]    // a left inverse's variable side at this sort
                  | ovlLinvGood(KoreSort) [symbol(ovlLinvGood)]   // a sentence there read as a left inverse
                  | ovlLinvBad(KoreSort)  [symbol(ovlLinvBad)]    // a sentence there of the shape that is none
  syntax List ::= ovlLinvSides(KorePattern)               [function, total, symbol(ovlLinvSides)]
                | linvSide(KorePattern)                   [function, total, symbol(linvSide)]
                | linvAtOf(KorePattern)                   [function, total, symbol(linvAtOf)]
                | linvPremL(KorePattern)                  [function, total, symbol(linvPremL)]
                | linvIms(KorePatterns, List)             [function, total, symbol(linvIms)]
                | linvMemIn(List, KoreId)                 [function, total, symbol(linvMemIn)]
                | linvMemP(KorePattern, KoreId)           [function, total, symbol(linvMemP)]
                | linvMemPs(List, KoreId)                 [function, total, symbol(linvMemPs)]
                | linvMemOr(List, KorePattern)            [function, total, symbol(linvMemOr)]
  syntax KorePattern ::= linvEqOf(KorePattern)            [function, total, symbol(linvEqOf)]
  syntax Bool ::= ovlLinvCounts(Set, KoreSort)            [function, total, symbol(ovlLinvCounts)]
                | linvShape(KorePattern)                  [function, total, symbol(linvShape)]
                | linvIsVar(KorePattern)                  [function, total, symbol(linvIsVar)]
                | linvOk(Facts, List, KorePattern)        [function, total, symbol(linvOk)]
                | linvOkEq(Facts, List, KorePattern, List, KorePattern) [function, total, symbol(linvOkEq)]
                | linvDet(Facts, List, KorePattern)       [function, total, symbol(linvDet)]       // the image patterns, K
                | linvHas(KorePattern, KoreId)            [function, total, symbol(linvHas)]
                | linvHasAll(List, KoreId)                [function, total, symbol(linvHasAll)]
                | linvInj(Facts, KorePattern, KoreId)     [function, total, symbol(linvInj)]
                | linvInjAll(Facts, List, KoreId)         [function, total, symbol(linvInjAll)]
                | linvInjSym(Facts, KoreSymbolId, KoreSorts) [function, total, symbol(linvInjSym)]
                | linvListHas(List, KoreSymbolId)         [function, total, symbol(linvListHas)]
                | linvApplies(KorePattern, KoreSymbolId)  [function, total, symbol(linvApplies)]
                | linvOthers(List, List, KoreSymbolId, KorePattern, List, KorePattern, Set) [function, total, symbol(linvOthers)]   // to read, all, f, the sentence itself, its image (or none), K, the symbols seen
                | linvOther(List, KoreSymbolId, KorePattern, List, KorePattern, Set) [function, total, symbol(linvOther)]
                | linvDom(KorePattern, KoreSymbolId, List, KorePattern, Bool) [function, total, symbol(linvDom)]   // a sentence, f, the image, K, whether the exact domain is read
                | linvDomRhs(KorePattern, KoreId, List, KorePattern, Bool) [function, total, symbol(linvDomRhs)]
                | linvDomAny(List, KoreId, List, KorePattern, Bool) [function, total, symbol(linvDomAny)]
                | linvAnyUse(List, KoreSymbolId, KorePattern) [function, total, symbol(linvAnyUse)]
  syntax Facts ::= ovlLinvRecord(List, List, Facts)       [function, total, symbol(ovlLinvRecord)]   // to read, the stated sentences, the facts
                 | ovlLinvRecordAll(List, Facts)          [function, total, symbol(ovlLinvRecordAll)]   // the stated sentences, the facts
                 | ovlLinvRecordIdx(List, List, Facts)    [function, total, symbol(ovlLinvRecordIdx)]   // the stated sentences, linvSens of them, the facts
                 | linvPut(Facts, List, Bool)             [function, total, symbol(linvPut)]
  syntax KItem ::= linvPrem(List) [symbol(linvPrem)]   // a left inverse's premise positions, their application sorts not yet read
  syntax List ::= linvPremSides(KorePattern)          [function, total, symbol(linvPremSides)]
                | linvPremOf(List)                    [function, total, symbol(linvPremOf)]
  syntax Facts ::= linvRead(Facts, KorePattern, Bool) [function, total, symbol(linvRead)]   // the facts, the sentence, whether it is read as a left inverse
                 | linvSidesPut(Facts, List)          [function, total, symbol(linvSidesPut)]
  syntax KItem ::= linvSen(KorePattern, List, List) [symbol(linvSen)]   // a stated sentence, its attributes, symsList of it
                 | linvIdx(Map)     [symbol(linvIdx)]
  syntax List ::= linvSens(List)    [function, total, symbol(linvSens)]
                | linvFor(List, KoreSymbolId) [function, total, symbol(linvFor)]
  syntax Map ::= linvIdxOf(List, Map)            [function, total, symbol(linvIdxOf)]
               | linvIdxPut(Map, List, KItem, Set) [function, total, symbol(linvIdxPut)]   // the index, the item's symbols, the item, the symbols put
  syntax List ::= linvImg(KorePatterns, List) [function, total, symbol(linvImg)]
  syntax KorePattern ::= linvKey(KorePattern) [function, total, symbol(linvKey)]
  syntax List ::= linvPremSyms(KorePattern) [function, total, symbol(linvPremSyms)]
  syntax Bool ::= linvAnyUseIn(List, KoreSymbolId, KorePattern) [function, total, symbol(linvAnyUseIn)]
  syntax Bool ::= linvIsUseOf(KorePattern, KoreSymbolId, KorePattern) [function, total, symbol(linvIsUseOf)]
  syntax Bool ::= ovlLeaf(Facts, KoreSymbolId) [function, total, symbol(ovlLeaf)]
                | ovlLeafAll(Facts, KoreSymbolId, List, List) [function, total, symbol(ovlLeafAll)]
                | ovlAllLawFree(Facts, List) [function, total, symbol(ovlAllLawFree)]   // .., the family: no member a law cell
                | ovlFamLaw(Facts, KoreSymbolId) [function, total, symbol(ovlFamLaw)]   // .., M: a member, its family holding a law cell
                | attrInjOneWay(Facts, KoreSymbolId) [function, total, symbol(attrInjOneWay)]   // .., F: injective{}()'s one way, withheld under a family law
                | ovlNotBelow(Set, KoreSorts, KoreSorts) [function, total, symbol(ovlNotBelow)]
  syntax Bool ::= injOvlApart(Facts, KoreSymbolId, KoreSorts, KoreSymbolId, KoreSorts) [function, total, symbol(injOvlApart)]   // facts, I, its sorts, M, its sorts
  syntax Bool ::= ovlInjUndecided(Facts, KoreSymbolId, KoreSymbolId)  [function, total, symbol(ovlInjUndecided)]
                | ovlInjUnclean(Facts, KoreSymbolId, KoreSymbolId)    [function, total, symbol(ovlInjUnclean)]   // .., the injection, the member
  syntax Bool ::= ovlInjUncleanBy(Bool, Facts, KoreSymbolId)  [function, total, symbol(ovlInjUncleanBy)]   // the guards, .., the member
  syntax Bool ::= ovlFnEqual()                                         [function, total, symbol(ovlFnEqual)]
                | ovlFnAxiom(Map, Map, KorePattern, List)              [function, total, symbol(ovlFnAxiom)]   // symbols, attributes, the axiom, its attributes
                | ovlFnRight(Map, Map, KoreSymbolId, KorePatterns, KorePattern, List) [function, total, symbol(ovlFnRight)]
                | ovlFnPair(Map, Map, KoreSymbolId, KoreSymbolId, KorePatterns, KorePatterns, List) [function, total, symbol(ovlFnPair)]
  syntax DPair ::= ovlFnHead(KoreSymbolId) [symbol(ovlFnHead)]
  syntax Facts ::= ovlFnRecord(Facts, KorePattern, List) [function, total, symbol(ovlFnRecord)]
  syntax MaybeSort ::= ovlResult(Map, KoreSymbolId) [function, total, symbol(ovlResult)]
                     | declResult(KItem)          [function, total, symbol(declResult)]
  syntax AttrFact ::= "ovlInvIdx" [symbol(ovlInvIdx)]
  syntax InvHit ::= invHit(KoreSymbolId, KoreSymbolId, KoreSort, KoreSort, Int, Bool) [symbol(invHit)]   // Q, the injection, S1, S2, c, G
                  | "noInvHit" [symbol(noInvHit)]
                  | "invTwo"   [symbol(invTwo)]
  syntax InvFactor ::= someFactor(Int) [symbol(someFactor)]
                     | "noFactor"      [symbol(noFactor)]
  syntax Facts ::= ovlInvRecord(List, List, Facts, Map, Map) [function, total, symbol(ovlInvRecord)]   // to read, the stated sentences, the facts, equations, equalities
                 | ovlInvPut(Facts, InvHit)                  [function, total, symbol(ovlInvPut)]
  syntax InvHit ::= ovlInvOf(List, Set, Map, Map, KorePattern, KorePattern, Map, Map) [function, total, symbol(ovlInvOf)]   // St, Fu, At, Sy, ..
                  | ovlInvItem(KoreSymbolId, KoreSymbolId, KoreSort, KoreSort, InvFactor, Bool) [function, total, symbol(ovlInvItem)]
                  | ovlInvAt(Map, KoreSymbolId)               [function, total, symbol(ovlInvAt)]   // attributes, Q
                  | ovlInvIn(Map, KoreSymbolId)               [function, total, symbol(ovlInvIn)]   // ovlInvIdx's map, Q
  syntax Map ::= ovlInvIdxOf(Map) [function, total, symbol(ovlInvIdxOf)]
               | ovlInvPutIn(Map, KoreSymbolId, InvHit) [function, total, symbol(ovlInvPutIn)]   // ovlInvIdx's map, Q, its record
  syntax InvFactor ::= invFactor(Map, List, List)            [function, total, symbol(invFactor)]   // attributes, P's equations, P's equalities
                     | litFactor(DvLit)                       [function, total, symbol(litFactor)]
  syntax DvLit ::= invLit(Map, List, List)                   [function, total, symbol(invLit)]      // attributes, P's equations, P's equalities
                 | invLitBy(Map, KorePattern, List, List)    [function, total, symbol(invLitBy)]    // attributes, X, the premise's conjuncts, the right side's
                 | mulLit(Map, KorePattern, KorePattern)     [function, total, symbol(mulLit)]
  syntax Bool ::= ovlGenIn(List, KoreSymbolId, KoreSymbolId, KoreSort, KoreSort) [function, total, symbol(ovlGenIn)]
                | genQ(KorePattern, KoreSymbolId, KoreSort)                    [function, total, symbol(genQ)]
                | genInj(KorePattern, KoreSymbolId, KoreSort, KoreSort)        [function, total, symbol(genInj)]
  syntax Bool ::= ovlGensOnly(Map, Set, Map, KoreSymbolId, KoreSymbolId, KoreSort, List) [function, total, symbol(ovlGensOnly)]
                | ovlGenOk(Set, Map, KoreSymbolId, KoreSymbolId, KoreSort, KItem, KItem) [function, total, symbol(ovlGenOk)]
                | ovlLowsOnly(KoreSort, KoreSort, List)                          [function, total, symbol(ovlLowsOnly)]   // S1, S2, the written pairs
                | ovlOffRelNoGen()                                               [function, total, symbol(ovlOffRelNoGen)]
  syntax Bool ::= ovlGenOne(KorePattern, KoreSymbolId, KoreSymbolId, KoreSort, KoreSort) [function, total, symbol(ovlGenOne)]
  syntax Bool ::= ovlGenTwo(KoreSort, List, KoreSymbolId, KoreSymbolId, KoreSort, KoreSort) [function, total, symbol(ovlGenTwo)]
  syntax Set ::= ovlInvSens(List, List, Facts, Map, Map) [function, total, symbol(ovlInvSens)]   // to read, the stated sentences, the recorded facts, equations, equalities
  syntax Bool ::= ovlInvRead(Facts, List, Map, Map, KorePattern, List) [function, total, symbol(ovlInvRead)]   // the recorded facts, the stated sentences, equations, equalities, the sentence, its attributes
                | ovlGenRead(Facts, KorePattern, KorePattern)          [function, total, symbol(ovlGenRead)]   // the recorded facts, a disjunct, the sentence
                | ovlGenBy(Facts, InvHit, KorePattern)                 [function, total, symbol(ovlGenBy)]
                | ovlInvDecides(Facts, InvHit)                         [function, total, symbol(ovlInvDecides)]
  syntax Bool ::= ovlInvReadOr(Facts, List, KorePattern) [function, total, symbol(ovlInvReadOr)]
  syntax Match ::= ovlUncoveredMatch(Bool) [function, total, symbol(ovlUncoveredMatch)]
  syntax Bool ::= ovlUncoveredClean(Facts, KoreSymbolId) [function, total, symbol(ovlUncoveredClean)]
  syntax Match ::= ovlCoveredOnly(Match, Bool) [function, total, symbol(ovlCoveredOnly)]
  syntax Bool ::= ovlUncovered(Facts, MaybeSym, KoreSorts, KoreSorts, KorePatterns) [function, total, symbol(ovlUncovered)]
                | ovlInjApart(Match)                                                [function, total, symbol(ovlInjApart)]
  syntax Bool ::= ovlMeetClosed(Facts, KoreSymbolId, KoreSymbolId) [function, total, symbol(ovlMeetClosed)]
                | ovlAllMeet(Facts, List, List)                     [function, total, symbol(ovlAllMeet)]
                | ovlMeetsWith(Facts, List, KoreSymbolId, List)     [function, total, symbol(ovlMeetsWith)]
                | ovlPairMeets(Facts, List, MaybeSorts)             [function, total, symbol(ovlPairMeets)]
                | ovlHasAt(Facts, List, KoreSorts)                  [function, total, symbol(ovlHasAt)]
  syntax List ::= ovlFamily(Facts, List, Set, List)                 [function, total, symbol(ovlFamily)]   // .., to visit, seen, the members found
                | ovlScan(Facts, KoreSymbolId, List, List, Set, List) [function, total, symbol(ovlScan)]   // .., a member, the symbols left, ..
  syntax MaybeSorts ::= someSorts(KoreSorts) [symbol(someSorts)]
                      | "noSorts"            [symbol(noSorts)]
  syntax MaybeSorts ::= ovlMeet(Set, List, KoreSorts, KoreSorts)    [function, total, symbol(ovlMeet)]
                      | ovlMeetCons(KoreSort, MaybeSorts)           [function, total, symbol(ovlMeetCons)]
  syntax Bool ::= ovlMeetOpen(Facts, KoreSymbolId, KoreSymbolId) [function, total, symbol(ovlMeetOpen)]
                | ovlAllDecided(Facts, List)                       [function, total, symbol(ovlAllDecided)]
                | ovlDecidedWith(Facts, KoreSymbolId, List)        [function, total, symbol(ovlDecidedWith)]
  syntax Bool ::= ovlAllRead(Facts, List) [function, total, symbol(ovlAllRead)]
  syntax Bool ::= ovlAdjacent(Facts, KoreSymbolId, KoreSymbolId) [function, total, symbol(ovlAdjacent)]
  syntax MaybeSorts ::= "noMeet" [symbol(noMeet)]
  syntax Bool ::= ovlNoLower(Set, KoreSort, KoreSort) [function, total, symbol(ovlNoLower)]
  syntax List ::= ovlBounds(Set, KoreSort, KoreSort, List) [function, total, symbol(ovlBounds)]
                | ovlGreatest(Set, List, List) [function, total, symbol(ovlGreatest)]
  syntax Bool ::= ovlAboveAll(Set, KoreSort, List) [function, total, symbol(ovlAboveAll)]
  syntax MaybeSorts ::= ovlMeetBound(Set, List, MaybeSorts) [function, total, symbol(ovlMeetBound)]
                      | ovlUniqueBound(List, MaybeSorts) [function, total, symbol(ovlUniqueBound)]
  syntax Set ::= cxFuOf(Facts) [function, total, symbol(cxFuOf)]
  syntax OvlArgs ::= ovlArgsOf(KorePatterns) [symbol(ovlArgsOf)]
                   | "noOvlArgs"             [symbol(noOvlArgs)]
                   | "ovlOtherInj"           [symbol(ovlOtherInj)]
                   | ovlCons(KorePattern, OvlArgs) [function, total, symbol(ovlCons)]
                   | ovlOther(OvlArgs)             [function, total, symbol(ovlOther)]
  syntax KorePatterns ::= ovlUp(KoreSymbolId, KoreSorts, KoreSorts, KorePatterns) [function, total, symbol(ovlUp)]
  syntax OvlArgs ::= ovlDown(Map, MaybeSym, KoreSorts, KoreSorts, KorePatterns) [function, total, symbol(ovlDown)]
  syntax MaybeSym ::= someSym(KoreSymbolId) [symbol(someSym)]
                    | "noSym"               [symbol(noSym)]
                    | "severalSyms"         [symbol(severalSyms)]
  syntax MaybeSym ::= ovlInjOf(Facts, KoreSymbolId, KoreSymbolId) [function, total, symbol(ovlInjOf)]   // .., Q, P
  syntax List ::= ovlInjsIn(Set, KoreSymbolId, KoreSymbolId, List) [function, total, symbol(ovlInjsIn)]   // the apart pairs' Set, Q, P, the declared injections
  syntax MaybeSym ::= injSymIn(Map, List)  [function, total, symbol(injSymIn)]   // attributes, the declared symbols
                    | injSymOne(List)      [function, total, symbol(injSymOne)]   // the declared injections
  syntax List ::= injSymsIn(Map, List)     [function, total, symbol(injSymsIn)]
                | injSymsOf(KItem, Map, List) [function, total, symbol(injSymsOf)]   // At's resMemoKey entry (resMemoKey itself at none), At, the symbols
  syntax String ::= ticketSeveralInj() [function, total, symbol(ticketSeveralInj)]

  // ---- the decided defaults kore.k reads (KDEFAULTS, k-rust-a8's ruling, 2026-11-27)
  syntax Bool ::= injectiveOneValue(Map, KoreSymbolId)    [function, total, symbol(injectiveOneValue)]
                | injectiveOneWay(Set, Map, KoreSymbolId) [function, total, symbol(injectiveOneWay)]   // the facts' first Set, attributes
  syntax EqItem ::= equatedSym(KoreSymbolId)  [symbol(equatedSym)]
  syntax Set ::= equatedOf(List, Map, Map)    [function, total, symbol(equatedOf)]   // stated, symbols, attributes
               | unitEquated(Map, Map, List)  [function, total, symbol(unitEquated)]   // symbols, attributes, symbols to visit
  syntax Bool ::= unitEquates(UnitLaw)        [function, total, symbol(unitEquates)]
  syntax List ::= eqConjs(KorePattern)   [function, total, symbol(eqConjs)]
                | eqsOnly(List)          [function, total, symbol(eqsOnly)]
  syntax EqItem ::= sameHeadSym(KoreSymbolId)  [symbol(sameHeadSym)]
  syntax SpineHead ::= "noSpineHead"                [symbol(noSpineHead)]
                     | "spineHeadVar"               [symbol(spineHeadVar)]
                     | spineHeadIs(KoreSymbolId)    [symbol(spineHeadIs)]
  syntax SpineHead ::= spineHead(KorePattern)       [function, total, symbol(spineHead)]
                     | spineHeadOne(KorePattern)    [function, total, symbol(spineHeadOne)]   // the side as andTop reads it
  syntax Set ::= sameHeadBy(Map, KorePattern)       [function, total, symbol(sameHeadBy)]    // attributes, an anywhere axiom's body
               | sameHeadEqn(Map, KorePattern)      [function, total, symbol(sameHeadEqn)]   // attributes, the body after the \forall prefix and the premise
               | sameHeadEq(Map, SpineHead, SpineHead) [function, total, symbol(sameHeadEq)]
  syntax Set ::= sameHeadEqs(Map, List) [function, total, symbol(sameHeadEqs)]
  syntax Set ::= convEquated(Map, Map, List)          [function, total, symbol(convEquated)]   // symbols, attributes, symbols to visit
  syntax Bool ::= convLawAt(Map, Map, KoreSymbolId)   [function, total, symbol(convLawAt)]     // symbols, attributes
                | convNamed(Map, KoreSymbolId)        [function, total, symbol(convNamed)]     // attributes
                | convDecl(KItem)                     [function, total, symbol(convDecl)]
  syntax KItem ::= "convLowsKey" [symbol(convLowsKey)]
  syntax Bool ::= convFormed(KItem, Map, KoreSymbolId, KItem, KItem)  [function, total, symbol(convFormed)]   // F's entry, attributes, F, unitSubKey's entry, convLowsKey's entry
                | convFormOf(String, KItem, KItem, KItem)             [function, total, symbol(convFormOf)]   // the law, F's entry, the relation, the lower sorts
                | convCommPair(KoreSorts, List, Set)                  [function, total, symbol(convCommPair)]  // argument sorts, candidates, relation
                | convCommWith(KoreSort, KoreSorts, List, Set)        [function, total, symbol(convCommWith)]
                | convBelowAll(List, List, Set)                       [function, total, symbol(convBelowAll)]  // candidates, the sorts each is to be at or below, relation
                | convAtOrBelow(KoreSort, List, Set)                  [function, total, symbol(convAtOrBelow)]
  syntax List ::= convSortList(KoreSorts)                             [function, total, symbol(convSortList)]
  syntax EqItem ::= equatedPair(KoreSymbolId, KoreSymbolId)  [symbol(equatedPair)]
                  | equatedVar(KoreSymbolId)                 [symbol(equatedVar)]
  syntax Set ::= pairedBy(Map, KorePattern)                  [function, total, symbol(pairedBy)]      // attributes, a stated axiom's body
               | pairedHead(Map, KorePattern, KorePattern)   [function, total, symbol(pairedHead)]    // attributes, a side, the other side
               | pairedSide(Map, KoreSymbolId, KorePattern)  [function, total, symbol(pairedSide)]    // attributes, the side's head, the other side
               | unitPaired(Map, Map, List)                  [function, total, symbol(unitPaired)]    // symbols, attributes, symbols to visit
  syntax Set ::= pairedEqs(Map, List) [function, total, symbol(pairedEqs)]
  syntax Set ::= convPaired(Map, Map, List)              [function, total, symbol(convPaired)]     // symbols, attributes, symbols to visit
               | convPairOf(KItem, Map, KoreSymbolId)    [function, total, symbol(convPairOf)]     // F's entry, attributes, F
  syntax Bool ::= injFunctionOneWay(Set, Map, KoreSymbolId) [function, total, symbol(injFunctionOneWay)]   // the facts' first Set, attributes
  syntax Bool ::= oneValueStated(Bool, Map, Map, KoreSymbolId) [function, total, symbol(oneValueStated)]  // written, symbols, attributes
                | ctorSelected(Map, Map, KoreSymbolId)         [function, total, symbol(ctorSelected)]
                | ctorDecl(KItem)                            [function, total, symbol(ctorDecl)]
                | ctorExcluded(Map, KoreSymbolId)              [function, total, symbol(ctorExcluded)]
                | ctorSelectedBy(Bool, Map, KoreSymbolId)      [function, total, symbol(ctorSelectedBy)]   // ctorDecl's value, attributes, F
  syntax Bool ::= ctorOneWay(Set, Map, KoreSymbolId)               [function, total, symbol(ctorOneWay)]   // the facts' first Set, attributes
                | ctorApart(Set, Map, KoreSymbolId, KoreSymbolId)  [function, total, symbol(ctorApart)]
  syntax Bool ::= t396Reaches(Set, KoreSymbolId)                     [function, total, symbol(t396Reaches)]   // the facts' first Set
                | ctorOneWayAt(Set, Map, KoreSymbolId)               [function, total, symbol(ctorOneWayAt)]
                | ctorApartAt(Set, Map, KoreSymbolId, KoreSymbolId)  [function, total, symbol(ctorApartAt)]

  // ---- decided facts beside written equations (TIEP3, 2026-12-10)
  syntax Bool ::= valuedAt(Facts, KoreSymbolId)                       [function, total, symbol(valuedAt)]
                | sameResult(Map, KoreSymbolId, KoreSymbolId)         [function, total, symbol(sameResult)]
                | unitSameResult(KItem, KItem)                    [function, total, symbol(unitSameResult)]

  // ---- finite hooked carriers and sorts with no finite term: P3 (P3CUT3, 2026-12-10)
  syntax Bool ::= ovlMemberParametric(Facts)                    [function, total, symbol(ovlMemberParametric)]
                | ovlParIn(Set, Map, Map, List)                 [function, total, symbol(ovlParIn)]     // facts' Fu, attributes, symbols, the symbols to read
                | ovlParDecl(KItem)                             [function, total, symbol(ovlParDecl)]   // the member's entry
  syntax String ::= ticketOvlParam() [function, total, symbol(ticketOvlParam)]
  syntax Bool ::= finPlainSort(Map, KoreSort)                   [function, total, symbol(finPlainSort)]
                | finPlainAt(KItem)                             [function, total, symbol(finPlainAt)]     // the sort's attribute entry
                | finPlainAttrs(List)                           [function, total, symbol(finPlainAttrs)]
                | finVarResult(KItem)                         [function, total, symbol(finVarResult)]
  syntax Bool ::= totalAtLeastOne(Map, KoreSymbolId) [function, total, symbol(totalAtLeastOne)]
  syntax Why ::= someIn(Facts, KorePattern)                         [function, total, symbol(someIn)]
               | someInAll(Facts, KorePatterns)                     [function, total, symbol(someInAll)]
               | someHead(Bool, Facts, KoreSymbolId, KorePatterns)  [function, total, symbol(someHead)]
  syntax Int ::= symArity(Map, KoreSymbolId) [function, total, symbol(symArity)]
  syntax Int ::= arityOfSym(KItem) [function, total, symbol(arityOfSym)]   // F's entry

  // ---------------------------------------------------------------- 4. matching
  syntax Match ::= matched(Map)      [symbol(matched)]
                 | matchedAll(List)  [symbol(matchedAll)]
                 | "apart"           [symbol(apart)]
                 | undecided(Answer) [symbol(undecided)]
  syntax Acc ::= acc(Map, Bool, Bool, Why) [symbol(acc)]   // the valuation, an argument apart, two occurrences apart, why undecided
               | accs(List)                [symbol(accs)]  // at least two alternatives, each an acc
  syntax MAcc ::= mAcc(List, Why) [symbol(mAcc)]           // the valuations joined so far; the worse undecided Why
  syntax MAcc ::= mAdd(MAcc, Match) [function, total, symbol(mAdd)]
  syntax Match ::= mDone(MAcc)      [function, total, symbol(mDone)]
  syntax List ::= addVal(List, Map)  [function, total, symbol(addVal)]
                | addVals(List, List) [function, total, symbol(addVals)]
  syntax Acc ::= accsOf(List)          [function, total, symbol(accsOf)]
  syntax List ::= flatAccs(List)       [function, total, symbol(flatAccs)]
                | addEach(Facts, Acc, List, KorePattern)  [function, total, symbol(addEach)]   // .., the pattern matched
                | addAll(Facts, List, Match, KorePattern) [function, total, symbol(addAll)]    // .., the pattern matched
  syntax Acc ::= accsNorm(List) [function, total, symbol(accsNorm)]
  syntax Match ::= match(Facts, KItem, KItem)                        [function, total, symbol(match)]   // KItems: bindBy's and merged's valuation values (CASTST2)
                 | argsDone(Facts, KorePattern, Acc)                 [function, total, symbol(argsDone)]
                 | headsApart(Why)                                   [function, total, symbol(headsApart)]
  syntax Acc   ::= matchArgs(Facts, KorePatterns, KorePatterns, Acc) [function, total, symbol(matchArgs)]
                 | addMatch(Facts, Acc, Match, KorePattern)          [function, total, symbol(addMatch)]   // .., the pattern matched
                 | mergeBy(Facts, Acc, Map, List)                    [function, total, symbol(mergeBy)]
                 | mergeSub(Facts, Acc, Map, List)                   [function, total, symbol(mergeSub)]
                 | conflict(Acc, Match)                              [function, total, symbol(conflict)]
  syntax Match ::= injWitness(Facts, KoreSymbolId, KoreSorts, KorePatterns, KorePattern, Match) [function, total, symbol(injWitness)]
  syntax InvCase ::= invPre(KoreSymbolId, KoreSort, KoreSort, Int) [symbol(invPre)]   // the injection, its sorts, the preimage i
                   | "invNone" [symbol(invNone)]
                   | "invOff"  [symbol(invOff)]
  syntax InvCase ::= ovlCase(Facts, KorePattern, KorePattern) [function, total, symbol(ovlCase)]
                   | ovlCaseBy(Facts, InvHit, KorePattern)    [function, total, symbol(ovlCaseBy)]
                   | ovlCaseN(Facts, InvHit, DvLit)           [function, total, symbol(ovlCaseN)]
  syntax Bool ::= isInvPre(InvCase) [function, total, symbol(isInvPre)]
  syntax Match ::= ovlPreMatch(Facts, KorePatterns, InvCase) [function, total, symbol(ovlPreMatch)]
  syntax Bool ::= ovlLinked(Facts, KoreSymbolId, KoreSymbolId) [function, total, symbol(ovlLinked)]
  syntax Match ::= ovlSibling(Facts, KorePattern, KorePattern, Match) [function, total, symbol(ovlSibling)]
                 | ovlVia(Facts, KorePattern, KoreSymbolId, KorePatterns, MaybeSym) [function, total, symbol(ovlVia)]
                 | ovlLifted(Facts, KorePattern, KoreSymbolId, KoreSymbolId, KorePatterns, MaybeSym) [function, total, symbol(ovlLifted)]
                 | ovlSiblingResult(Facts, KoreSymbolId, Match) [function, total, symbol(ovlSiblingResult)]
  syntax List ::= ovlParents(Facts, KoreSymbolId, KoreSymbolId, List) [function, total, symbol(ovlParents)]
  syntax Map ::= cxAtOf(Facts) [function, total, symbol(cxAtOf)]
               | cxSyOf(Facts) [function, total, symbol(cxSyOf)]
  syntax Match ::= ovlUpMatch(Facts, KorePattern, KoreSymbolId, MaybeSym, KoreSorts, KoreSorts, KorePatterns) [function, total, symbol(ovlUpMatch)]
                 | ovlDownMatch(Facts, KorePattern, KoreSymbolId, KoreSymbolId, KorePatterns, OvlArgs) [function, total, symbol(ovlDownMatch)]
  syntax Match ::= ovlDownBy(Facts, KoreSymbolId, KoreSymbolId, KorePatterns, MaybeSym) [function, total, symbol(ovlDownBy)]
  syntax Bool ::= unitDrops(UnitLaw, KorePattern, KorePattern)       [function, total, symbol(unitDrops)]   // c's unit law, its two arguments
                | headedBy(KorePattern, KoreSymbolId)               [function, total, symbol(headedBy)]
  syntax KorePattern ::= unitRest(UnitLaw, KorePattern, KorePattern) [function, total, symbol(unitRest)]
  syntax Bool    ::= chHead(Facts, KorePattern)                [function, total, symbol(chHead)]
                   | chHookAt(Bool, Map, Map, KoreSymbolId)    [function, total, symbol(chHookAt)]   // F hooked SET.choice or MAP.choice, at c1Sym's signature
                   | chPair(Facts, KorePattern, KorePattern)   [function, total, symbol(chPair)]
                   | chPairBy(Bool, Bool, Facts, KorePattern, KorePattern) [function, total, symbol(chPairBy)]
                   | chPairAt(Facts, KorePattern, KorePattern) [function, total, symbol(chPairAt)]   // ch(C), Q
                   | chPairGround(Bool, Facts, KorePattern, KorePattern) [function, total, symbol(chPairGround)]
                   | chPairMembers(Facts, List, KorePattern)   [function, total, symbol(chPairMembers)]
                   | chDecided(Facts, List, KorePattern)       [function, total, symbol(chDecided)]
                   | chDecidedBy(Bool, Facts, List, KorePattern) [function, total, symbol(chDecidedBy)]
                   | chDec(Match)                              [function, total, symbol(chDec)]
  syntax List    ::= chMembers(Facts, KorePattern)             [function, total, symbol(chMembers)]
                   | chMembersOf(ItemsOf)                      [function, total, symbol(chMembersOf)]
  syntax Int     ::= chHits(Facts, List, KorePattern)          [function, total, symbol(chHits)]
                   | chHit(Match)                              [function, total, symbol(chHit)]
  syntax Match   ::= chMatch(Facts, KorePattern, KorePattern)  [function, total, symbol(chMatch)]
                   | chVerdict(Int)                            [function, total, symbol(chVerdict)]
  syntax Bool ::= lawGround(Facts, KoreSymbolId, KorePattern, KorePattern) [function, total, symbol(lawGround)]
  syntax Bool ::= unitOpen(Facts, KorePattern) [function, total, symbol(unitOpen)]
  syntax Bool ::= unitStates(UnitLaw) [function, total, symbol(unitStates)]
  syntax Bool ::= t764Pair(Facts, KorePattern, KorePattern) [function, total, symbol(t764Pair)]
                | t764Arr(Facts, KorePattern, Bool)          [function, total, symbol(t764Arr)]    // the pair's term; its list .List (true) or ListItem(0) (false)
                | t764ArrHead(Facts, KoreSymbolId)           [function, total, symbol(t764ArrHead)]
                | t764ArrDecl(Map, KItem)                  [function, total, symbol(t764ArrDecl)]
                | t764List(Facts, KorePattern, Bool)         [function, total, symbol(t764List)]
                | t764Items(Facts, ItemsOf, Bool)            [function, total, symbol(t764Items)]
                | t764IntIs(Facts, KorePattern, Int)         [function, total, symbol(t764IntIs)]
                | t764ZeroItem(Facts, KorePattern)           [function, total, symbol(t764ZeroItem)]
                | t764Held(Facts, KorePattern, KorePattern)  [function, total, symbol(t764Held)]
                | t764HeldAll(Facts, KorePatterns, KorePatterns) [function, total, symbol(t764HeldAll)]
  syntax Bool  ::= rmElemPair(Facts, KorePattern, KorePattern) [function, total, symbol(rmElemPair)]
                 | rmElemProper(Facts, KorePattern)            [function, total, symbol(rmElemProper)]
                 | rmOneItem(Dec)                              [function, total, symbol(rmOneItem)]
                 | rmCountApart(Facts, KorePattern, KorePattern) [function, total, symbol(rmCountApart)]   // two ground range map terms of different heads binding different numbers of keys
                 | rmTermHead(Map, Map, KoreSymbolId)          [function, total, symbol(rmTermHead)]
                 | rmCountsDiffer(Dec, Dec)                    [function, total, symbol(rmCountsDiffer)]
  syntax Dec   ::= rmGroundShown(Bool, Facts, KorePattern)     [function, total, symbol(rmGroundShown)]   // whether the term is ground, the facts, the term
  syntax Acc   ::= rmElemArgs(Facts, KorePattern, KorePattern) [function, total, symbol(rmElemArgs)]
  syntax Match ::= rmElemMatch(Facts, KorePattern, Acc)        [function, total, symbol(rmElemMatch)]
  syntax Bool  ::= unnamedSym(Facts, KoreSymbolId) [function, total, symbol(unnamedSym)]
  syntax Match ::= headsAt(Bool, Bool, Why)        [function, total, symbol(headsAt)]
                 | unnamedApart(Why)               [function, total, symbol(unnamedApart)]
                 | sameHead(Bool, Match)           [function, total, symbol(sameHead)]
  syntax Match ::= sameHeadMatch(Facts, KorePattern, KorePatterns)       [function, total, symbol(sameHeadMatch)]   // .., the pattern, the term's arguments
                 | commOther(Facts, KorePattern, KorePatterns, Match)    [function, total, symbol(commOther)]       // .., the pattern, the term's arguments, the written order's verdict
                 | commPick(Match, Match)                                [function, total, symbol(commPick)]        // the written order's verdict, the other order's
  syntax Bool ::= commMatched(Match)                    [function, total, symbol(commMatched)]
                | commEquated(Facts, KoreSymbolId)      [function, total, symbol(commEquated)]
                | commLawBy(Facts, KoreSymbolId, Set)   [function, total, symbol(commLawBy)]   // .., the head, the members met
                | commUp(Facts, KoreSymbolId, Set, List) [function, total, symbol(commUp)]     // .., P, the members met, symIds left
                | commTwoSame(KoreSorts)                [function, total, symbol(commTwoSame)]
                | commInjOne(MaybeSym)                  [function, total, symbol(commInjOne)]
  syntax List ::= patVars(KorePattern, List) [function, total, symbol(patVars)]   // the pattern, the variables met
                | patVarsAll(List, List)     [function, total, symbol(patVarsAll)]
                | patVarNew(KorePattern, List) [function, total, symbol(patVarNew)]
  syntax NoValuation ::= noValuation() [symbol(noValuation)]
  syntax MAcc ::= argsEach(Facts, KorePattern, List, MAcc) [function, total, symbol(argsEach)]
                | andEach(Facts, KorePattern, List, MAcc)  [function, total, symbol(andEach)]
  syntax Why ::= oneWayBelow(Facts, KoreSymbolId, KorePattern, Bool) [function, total, symbol(oneWayBelow)]
  syntax Match ::= apartBelow(Why, Why) [function, total, symbol(apartBelow)]
  syntax Match ::= undecidedOf(Why) [function, total, symbol(undecidedOf)]
  syntax Match ::= andDone(Facts, KorePattern, Acc) [function, total, symbol(andDone)]
  syntax Match ::= oneBind(Facts, KorePattern, KorePattern, Match)  [function, total, symbol(oneBind)]   // facts, the rule's left side and right side, the verdict
                 | oneBindBy(Why, Match)                             [function, total, symbol(oneBindBy)]
                 | guardOne(Facts, KorePattern, KorePattern, Match)  [function, total, symbol(guardOne)]   // facts, the rule's left side and right side, the verdict
                 | guardOneBy(Why, Match)                            [function, total, symbol(guardOneBy)]
  syntax Why ::= guardValsEach(Facts, List, List)                   [function, total, symbol(guardValsEach)]   // facts, the variables read, the valuations: one element asked of each value
               | guardValsAt(Facts, List, Map)                      [function, total, symbol(guardValsAt)]
               | guardMostWhy(Facts, List, Match)                   [function, total, symbol(guardMostWhy)]   // facts, the variables the guards read, the verdict: at most one element asked
               | guardMostEach(Facts, List, List)                   [function, total, symbol(guardMostEach)]
               | guardMostAt(Facts, List, Map)                      [function, total, symbol(guardMostAt)]
               | guardMost(Facts, KItem)                            [function, total, symbol(guardMost)]   // a KItem: a valuation's value, as valuesIn
               | guardMostAll(Facts, KorePatterns)                  [function, total, symbol(guardMostAll)]
  syntax List ::= reqReadList(Req)                                  [function, total, symbol(reqReadList)]
  syntax Why ::= bindWhy(Facts, KorePattern, Set)                   [function, total, symbol(bindWhy)]   // facts, L's term part, the variables read
               | bindAt(Facts, KorePattern, Set, Set, Why)          [function, total, symbol(bindAt)]    // .., the variables bound one way, the path's Why
               | bindAtAll(Facts, KorePatterns, Set, Set, Why)      [function, total, symbol(bindAtAll)]
               | bindAtEls(Facts, List, Set, Set, Why)              [function, total, symbol(bindAtEls)]
               | bindAtParts(Facts, PatParts, Set, Set, Why)        [function, total, symbol(bindAtParts)]   // a collection pattern's parts
               | bindAtFrames(Facts, List, Set, Set, Why)           [function, total, symbol(bindAtFrames)]
  syntax Set ::= owVars(Facts, KorePattern)                         [function, total, symbol(owVars)]    // the variables with an occurrence on a one-way path
               | owVarsAll(Facts, KorePatterns)                     [function, total, symbol(owVarsAll)]
               | owVarsEls(Facts, List)                             [function, total, symbol(owVarsEls)]
               | owVarsBy(Why, Facts, KorePatterns)                 [function, total, symbol(owVarsBy)]
               | reqVars(Req)                                       [function, total, symbol(reqVars)]
  syntax Match ::= stepBind(Facts, KorePattern, KorePattern, Match)  [function, total, symbol(stepBind)]   // facts, the rule's left side and right side, the verdict
                 | stepBindBy(Why, Why, Match)                       [function, total, symbol(stepBindBy)]   // R's reads' Why, R's and the requires' reads' Why, the verdict
                 | reqMark(Why, Match)                               [function, total, symbol(reqMark)]
                 | reqMarkAt(Answer, Match)                          [function, total, symbol(reqMarkAt)]
  syntax List ::= reqMarkEach(Answer, List)                         [function, total, symbol(reqMarkEach)]
  syntax ReqLoose ::= "reqLoose" [symbol(reqLoose)]   // the mark's key
  syntax Why ::= reqLooseOf(Map)                                    [function, total, symbol(reqLooseOf)]
               | reqLooseAs(KItem)                                  [function, total, symbol(reqLooseAs)]
  syntax Map ::= reqUnmark(Map)                                     [function, total, symbol(reqUnmark)]
  syntax Jd ::= reqLooseJd(Why, Jd)                                 [function, total, symbol(reqLooseJd)]
  syntax KorePattern  ::= subst(Map, KorePattern)    [function, total, symbol(subst)]
  syntax KorePatterns ::= substAll(Map, KorePatterns) [function, total, symbol(substAll)]

  // ---------------------------------------------------------------- 4b. a start with free variables (NONGROUND)
  syntax Bool ::= ngStart(Map, Map, KorePattern)   [function, total, symbol(ngStart)]
                | ngCtor(Map, Map, KorePattern)    [function, total, symbol(ngCtor)]
                | ngCtors(Map, Map, KorePatterns)  [function, total, symbol(ngCtors)]
  syntax Map ::= startVals(KorePattern)          [function, total, symbol(startVals)]
               | selfVals(KorePattern, Map)      [function, total, symbol(selfVals)]
               | selfValsAll(KorePatterns, Map)  [function, total, symbol(selfValsAll)]
  syntax Bool ::= ngSteps(Map, Map, Set, List, Least)  [function, total, symbol(ngSteps)]
                | ngPend(List)                         [function, total, symbol(ngPend)]
                | ngSuccs(Map, Map, Set, List, Int)    [function, total, symbol(ngSuccs)]
                | ngSucc(Map, Map, Set, KorePattern)   [function, total, symbol(ngSucc)]
  syntax Match ::= sameAt(Facts, KItem, KItem)                         [function, total, symbol(sameAt)]   // KItems: mergeSub's valuation values (CASTST2)
                 | sameAtBy(Bool, Facts, KorePattern, KorePattern)     [function, total, symbol(sameAtBy)]
                 | sameGround(Bool, Facts, KorePattern, KorePattern)   [function, total, symbol(sameGround)]
                 | sameGroundBack(Bool, Facts, KorePattern, KorePattern) [function, total, symbol(sameGroundBack)]
                 | cycleVerdict(Bool)                                  [function, total, symbol(cycleVerdict)]
  syntax Bool ::= unnCycle(Facts, KorePattern, KorePattern)            [function, total, symbol(unnCycle)]
                | unnCyclePath(Bool, Facts, KorePattern, KorePattern)  [function, total, symbol(unnCyclePath)]
                | unnCycleBy(Bool, Facts, KorePattern)                 [function, total, symbol(unnCycleBy)]
  syntax Match ::= sameByLaw(Facts, KorePattern, KorePattern, Match) [function, total, symbol(sameByLaw)]
  syntax Match ::= sameElement(Match, Facts, KorePattern, KorePattern) [function, total, symbol(sameElement)]
                 | sameElementBy(Why, Match) [function, total, symbol(sameElementBy)]
  syntax Split ::= ngSplit(Ctx, Map, List, KorePattern, List, Least)                       [function, total, symbol(ngSplit)]
                 | ngSplitIf(Bool, Ctx, Map, List, KorePattern, Least)                     [function, total, symbol(ngSplitIf)]
                 | ngSplitAt(Ctx, Map, List, KorePattern, Least)                           [function, total, symbol(ngSplitAt)]
                 | ngSplitRule(Bool, Ctx, Map, KorePattern, KorePattern, KorePattern)      [function, total, symbol(ngSplitRule)]
                 | ngSplitWhere(Ctx, Map, KorePattern, KorePattern, KorePattern, Match)    [function, total, symbol(ngSplitWhere)]
                 | ngSplitTake(Bool, Ctx, Map, KorePattern, KorePattern, Answer)           [function, total, symbol(ngSplitTake)]
                 | ngSplitBy(CondSort, Map, KorePattern, KorePattern, Answer)              [function, total, symbol(ngSplitBy)]
                 | ngSplitKnown(Bool, KorePattern, KoreSort, Answer)                       [function, total, symbol(ngSplitKnown)]
  syntax Bool ::= ngCover(KorePattern, KorePattern)                                        [function, total, symbol(ngCover)]
                | ngCoverAll(KorePatterns, KorePatterns)                                   [function, total, symbol(ngCoverAll)]
  syntax Bool ::= ngCoverAt(Bool, KorePattern, KorePattern)                                [function, total, symbol(ngCoverAt)]
                | ngCoverApp(Bool, KorePatterns, KorePatterns)                             [function, total, symbol(ngCoverApp)]
  syntax Bool ::= cycleIn(Facts, KorePattern, KorePattern)                 [function, total, symbol(cycleIn)]
                | cycBelow(Facts, KorePattern, KorePattern, Bool)            [function, total, symbol(cycBelow)]
                | cycAt(Bool, Bool, Facts, KorePattern, KorePatterns, Bool)  [function, total, symbol(cycAt)]
                | cycArgs(Facts, KorePattern, KorePatterns, Bool)            [function, total, symbol(cycArgs)]
                | cycFam(Facts, KoreSymbolId)                                [function, total, symbol(cycFam)]
                | cycInj(Facts, KoreSymbolId, KoreSorts)                     [function, total, symbol(cycInj)]
                | cycSortClean(List, Facts, KoreSort)                        [function, total, symbol(cycSortClean)]
                | cycResIs(Map, KoreSymbolId, KoreSort)                      [function, total, symbol(cycResIs)]
                | cycResDecl(KItem, KoreSort)                                [function, total, symbol(cycResDecl)]   // G's entry, S
  syntax Bool ::= cycDecl(KItem) [function, total, symbol(cycDecl)]
  syntax Bool ::= cycInjParted(Facts, KoreSymbolId, KoreSort)   [function, total, symbol(cycInjParted)]       // .., c, S
                | cycInjFree(Facts, KoreSort)                    [function, total, symbol(cycInjFree)]         // .., B
                | cycCtorsSelected(Facts, KoreSort, List)        [function, total, symbol(cycCtorsSelected)]   // .., B, the symbols
                | cycCtorsSelBy(Bool, Facts, KoreSort, KoreSymbolId, List) [function, total, symbol(cycCtorsSelBy)]   // H of B (cycResIs or varCtor), .., B, H, the rest
                | cycOneInj(MaybeSym)                            [function, total, symbol(cycOneInj)]
  syntax Bool ::= cycMidFree(Facts, KoreSort, KoreSort, List)   [function, total, symbol(cycMidFree)]   // .., A, B, the written pairs
                | cycMidAt(Facts, KoreSort)                      [function, total, symbol(cycMidAt)]     // .., M
                | cycMidOrSib(Set, KoreSort, KoreSort)           [function, total, symbol(cycMidOrSib)]  // Fu, A, M
  syntax Bool ::= cycSibAt(Facts, KoreSort, KoreSort)            [function, total, symbol(cycSibAt)]        // .., B, M
                | cycSibPlain(Facts, KoreSort)                    [function, total, symbol(cycSibPlain)]     // .., M
                | cycSibNoMember(Set, Map, Map, KoreSort, List)   [function, total, symbol(cycSibNoMember)]  // Fu, At, Sy, M, the symbols
                | cycSibNoJunk(Facts, KoreSort)                   [function, total, symbol(cycSibNoJunk)]    // .., M
                | cycSibCtorIn(Map, Map, KoreSort, List)          [function, total, symbol(cycSibCtorIn)]    // At, Sy, M, the symbols
  syntax Bool ::= cycUnhooked(Map, KoreSort)  [function, total, symbol(cycUnhooked)]
  syntax Bool ::= cycWrittenFree(Bool, Bool, Bool, Bool)                           [function, total, symbol(cycWrittenFree)]   // G in In, cycWrittenApart's, cycOthersApart's and cycOvlFree's Bools at G, S
                | cycCleanAt(KoreSymbolId, List, Facts, KoreSort, Bool, Bool, Bool)  [function, total, symbol(cycCleanAt)]       // G, the rest, .., S, the same three Bools at G, S
                | cycSortCleanBy(Bool, KoreSymbolId, List, Facts, KoreSort)         [function, total, symbol(cycSortCleanBy)]   // G of S (cycResIs or varCtor), G, the rest, .., S
                | cycWrittenApart(Set, Map, Map, KoreSymbolId, KoreSort, List)      [function, total, symbol(cycWrittenApart)]
                | cycOthersApart(Set, Set, Map, Map, KoreSymbolId, KoreSort)        [function, total, symbol(cycOthersApart)]   // Fu, Di, At, Sy, G, S
                | cycMembersApart(Set, Set, Map, KoreSymbolId, KoreSort, List)      [function, total, symbol(cycMembersApart)]  // Fu, Di, Sy, G, S, ..
                | cycMemberOpen(Facts, KoreSymbolId, KoreSort, Bool, Bool, Bool)    [function, total, symbol(cycMemberOpen)]    // .., G, S, the same three Bools at G, S
  syntax Bool ::= cycOvlFree(Facts, KoreSymbolId, KoreSort)                       [function, total, symbol(cycOvlFree)]     // .., G, S
                | cycOvlFreeIn(Facts, KoreSymbolId, KoreSort, List)               [function, total, symbol(cycOvlFreeIn)]   // .., G, S, G's family (ovlFamOf)
                | cycOvlFreeBy(Bool, Facts, KoreSymbolId, KoreSort, List)         [function, total, symbol(cycOvlFreeBy)]   // ovlMember(G) in Di, ..
                | cycOvlOthers(Set, Set, Map, KoreSymbolId, KoreSort, List, List)  [function, total, symbol(cycOvlOthers)]   // Fu, Di, Sy, G, S, G's family, the symbols
  syntax Bool ::= cycInFam(KoreSymbolId, List) [function, total, symbol(cycInFam)]   // membership alone, no order read
  syntax Bool ::= varCtor(Map, Map, KoreSymbolId)   [function, total, symbol(varCtor)]   // attributes, symbols, H
  // The declared symbols by result sort, read once a context (resCx; section 4, beside cycResIs) and
  // kept in At under resMemoKey with the Sy and symIds they were read at.
  syntax KItem ::= resMemo(Map, List, Map, List, List) [symbol(resMemo)]   // Sy, symIds, a result sort |-> its symbols, those of a sort-variable result, the injection symbols (injSymsIn)
                 | "resMemoKey"                        [symbol(resMemoKey)]
  syntax Ctx  ::= resCx(Ctx)                              [function, total, symbol(resCx)]
  syntax List ::= resSymsAt(Map, Map, KoreSort)           [function, total, symbol(resSymsAt)]   // Sy, At, S: the symbols a walk over S's symbols reads
                | resSymsBy(KItem, Map, Map, KoreSort)    [function, total, symbol(resSymsBy)]   // At's resMemoKey entry (resMemoKey itself at none), Sy, At, S
                | resVarIds(Map, List)                    [function, total, symbol(resVarIds)]   // Sy, symIds: those of a sort-variable result
  syntax Map  ::= resByIds(Map, List, Map)                [function, total, symbol(resByIds)]    // Sy, symIds, the Map so far
                | resPut(Map, KoreSymbolId, KItem)        [function, total, symbol(resPut)]      // the Map, H, H's entry in Sy
  syntax Bool ::= resVarAt(KItem)                         [function, total, symbol(resVarAt)]    // H's entry in Sy

  // ---------------------------------------------------------------- 5. the search
  syntax Least ::= "noLeast" [symbol(noLeast)]
                 | least(Int) [symbol(least)]
  syntax Res ::= res(Int, Match, KorePattern) [symbol(res)]   // a rule's number, verdict, right side
  syntax List ::= results(Ctx, Map, List, KorePattern) [function, total, symbol(results)]
  // The rules a visit tries (section 5, "the rules a visit tries"; cost only). RuleIx: the rules and
  // the facts it was built from and its groups, ixGroup(F, Ss, S) |-> ixGrp(base, by value); ixr(P, X): the item
  // X at its place P in the rules; ixKey(G, N): a rule's (or a state's) group and Int value.
  syntax RuleIx ::= "noRuleIx" [symbol(noRuleIx)]
                  | ruleIx(List, Facts, Map) [symbol(ruleIx)]
  syntax Int ::= ixLitMax() [function, total, symbol(ixLitMax)]   // the longest literal spelling keyed
  syntax KItem ::= ixGroup(KoreSymbolId, KoreSorts, KoreSort) [symbol(ixGroup)]
                 | ixGrp(List, Map) [symbol(ixGrp)]
                 | ixr(Int, KItem) [symbol(ixr)]
                 | ixKey(KItem, Int) [symbol(ixKey)]
                 | "noIxKey" [symbol(noIxKey)]
                 | ixk(Int, KItem, KItem) [symbol(ixk)]   // the place, the item, its key
  syntax RuleIx ::= ixFor(RuleIx, Ctx, List) [function, total, symbol(ixFor)]
                  | ruleIndexOf(Ctx, List) [function, total, symbol(ruleIndexOf)]
                  | ruleIndexBy(List, Facts, List) [function, total, symbol(ruleIndexBy)]   // the rules, the facts, their keyed items
  syntax List ::= ixKeyed(Ctx, List, Int) [function, total, symbol(ixKeyed)]   // the context, the rules, the next place
                | ixCands(RuleIx, List, Map, KorePattern) [function, total, symbol(ixCands)]
                | ixPick(Map, List, KItem, Map, KorePattern) [function, total, symbol(ixPick)]   // the groups, the rules, the state's group, the attributes, the state
                | ixPickAt(KItem, List, DvLit) [function, total, symbol(ixPickAt)]
                | ixMerge(List, List) [function, total, symbol(ixMerge)]
                | ixStrip(List) [function, total, symbol(ixStrip)]
                | ixBase(KItem, List) [function, total, symbol(ixBase)]   // a group, the keyed items: those not of it
  syntax KItem ::= ixKeyOf(Ctx, KItem) [function, total, symbol(ixKeyOf)]
                 | ixKeyAt(Facts, KorePattern) [function, total, symbol(ixKeyAt)]   // the facts, a left side's term
                 | ixValKey(KItem, DvLit) [function, total, symbol(ixValKey)]
                 | ixStateGroup(KorePattern) [function, total, symbol(ixStateGroup)]
  syntax Bool ::= ixApartBy(Facts, KorePattern) [function, total, symbol(ixApartBy)]   // the facts, a left side's term
  syntax Facts ::= ixFacts(Facts) [function, total, symbol(ixFacts)]   // the facts without At's evalShareKey entry
  syntax List ::= ixGroupsIn(List, List) [function, total, symbol(ixGroupsIn)]   // the keyed items, the groups so far
  syntax Map ::= ixGroups(List, List) [function, total, symbol(ixGroups)]   // the groups (a List of them), the keyed items
               | ixVals(KItem, List, Map) [function, total, symbol(ixVals)]   // a group, the keyed items, the Map so far
  syntax Match ::= stepMeet(Ctx, KorePattern, KorePattern, KorePattern, Match) [function, total, symbol(stepMeet)]
                 | argMeet(Ctx, KoreSymbolId, KorePatterns, KorePatterns, Match) [function, total, symbol(argMeet)]
  syntax Match ::= sumMeet(Ctx, KorePatterns, KorePatterns, Match) [function, total, symbol(sumMeet)]
  syntax Bool ::= singletonCover(Ctx, KorePattern) [function, total, symbol(singletonCover)]
                | soleGenerator(List, KorePattern) [function, total, symbol(soleGenerator)]
  syntax Bool ::= coversValue(Ctx, KorePattern, KorePattern) [function, total, symbol(coversValue)]
                | imageCover(Facts, List, KoreSymbolId, KoreSort, KoreSort) [function, total, symbol(imageCover)]
                | coversSort(Facts, InvHit, KoreSymbolId, KoreSort, KoreSort) [function, total, symbol(coversSort)]
                | coversImage(Ctx, InvHit, KorePattern) [function, total, symbol(coversImage)]
  syntax Bool ::= fixedImage(Ctx, List, KoreSymbolId, KoreSort, KorePattern) [function, total, symbol(fixedImage)]
                | atZero(Map, List, KorePattern) [function, total, symbol(atZero)]
  syntax List ::= resOf(Int, Req, Match, KorePattern)   [function, total, symbol(resOf)]
                | resEach(Int, Req, List, KorePattern)  [function, total, symbol(resEach)]
  syntax Res ::= resStop(Int, EvRes) [symbol(resStop)]   // a rule's number, the requires' answer that is no value
               | pend(Int, KorePattern, Map, KorePattern) [symbol(pend)]   // a rule's number, its requires, the match's valuation, its right side: not judged yet
  syntax Res ::= reqRes(Int, Req, Match, KorePattern)    [function, total, symbol(reqRes)]
               | reqBy(Int, Map, Jd, KorePattern)         [function, total, symbol(reqBy)]
               | reqStopBy(Int, EvRes, KorePattern)       [function, total, symbol(reqStopBy)]
  syntax List ::= judgeReqs(Ctx, Map, List)       [function, total, symbol(judgeReqs)]
                | judgeNext(Ctx, Map, List, Least) [function, total, symbol(judgeNext)]
                | judgeAt(Ctx, Map, List, Int)     [function, total, symbol(judgeAt)]
  syntax Jd ::= reqJdg(Bool, Ctx, Map, Map, KorePattern) [function, total, symbol(reqJdg)]
  syntax Bool ::= settledBelow(List, Int) [function, total, symbol(settledBelow)]
  syntax Least ::= leastPend(List, Least)    [function, total, symbol(leastPend)]
                 | leastBound(List)          [function, total, symbol(leastBound)]
                 | leastOfTwo(Least, Least)  [function, total, symbol(leastOfTwo)]
  syntax EvRes ::= reqStopsAt(List, Least) [function, total, symbol(reqStopsAt)]
                 | whyEv(Why)              [function, total, symbol(whyEv)]
  syntax Least ::= leastMatched(List, Least) [function, total, symbol(leastMatched)]
  syntax Why ::= relevantWhy(List, Least) [function, total, symbol(relevantWhy)]
  syntax Bool ::= relevantAt(Int, Least) [function, total, symbol(relevantAt)]
  syntax StepEv ::= succs(List)     [symbol(succs)]
                  | "stepEmpty"     [symbol(stepEmpty)]
                  | "stepDead"      [symbol(stepDead)]
                  | stepStop(EvRes) [symbol(stepStop)]
  syntax StepEv ::= stepEv(Ctx, Map, List, Int)  [function, total, symbol(stepEv)]
                  | stepAdd(StepEv, EvRes)        [function, total, symbol(stepAdd)]
  syntax StepEv ::= stepRule(StepEv, Ctx, Map, Map, EnsSplit) [function, total, symbol(stepRule)]
                  | stepEns(StepEv, Jd, EvRes)                [function, total, symbol(stepEns)]
                  | stepFailed(StepEv, EvRes)                 [function, total, symbol(stepFailed)]
                  | stepPlainMeet(StepEv, Jd, EvRes)          [function, total, symbol(stepPlainMeet)]
                  | stepDeadAdd(StepEv)                       [function, total, symbol(stepDeadAdd)]
  syntax Bool ::= isStepStop(StepEv) [function, total, symbol(isStepStop)]
  syntax List ::= unseen(List, Set) [function, total, symbol(unseen)]
  syntax Set ::= listSet(List) [function, total, symbol(listSet)]
  syntax Answer ::= whyAnswer(Why) [function, total, symbol(whyAnswer)]
  syntax RunEnd ::= finalsEnd(Set, List)  [symbol(finalsEnd)]
                  | "noModelEnd"          [symbol(noModelEnd)]
                  | noModelEndAt(Set)     [symbol(noModelEndAt)]
                  | stopEnd(Answer)       [symbol(stopEnd)]
  syntax RunEnd ::= endOfEv(EvRes) [function, total, symbol(endOfEv)]
  syntax NoDatum ::= "noFinalsRun"    [symbol(noFinalsRun)]
                   | noDatum(Bool)    [symbol(noDatum)]
  syntax NoDatum ::= noDatumJoin(NoDatum, Bool) [function, total, symbol(noDatumJoin)]
  syntax Bool ::= finalsNameNoDatum(Facts, Map, List)                               [function, total, symbol(finalsNameNoDatum)]
                | everyNamesNoDatum(Facts, Map, List)                               [function, total, symbol(everyNamesNoDatum)]
                | namesNone(Facts, Map, KorePattern)                                [function, total, symbol(namesNone)]
                | namesNoneAll(Facts, Map, KorePatterns)                            [function, total, symbol(namesNoneAll)]
                | namesNoneAt(Bool, Facts, Map, KorePatterns)                       [function, total, symbol(namesNoneAt)]
  syntax Answer ::= endAnswer(RunEnd) [function, total, symbol(endAnswer)]
  syntax KItem ::= "stepFrom"                                        [symbol(stepFrom)]
                 | sortChecked(SortOf, KorePattern)                  [symbol(sortChecked)]
                 | groundChecked(Bool, KoreSort, KorePattern)        [symbol(groundChecked)]
                 | ngChecked(Bool, KoreSort, KorePattern)            [symbol(ngChecked)]
                 | prepared(Prep, Ctx, KorePattern)                  [symbol(prepared)]
                 | begin(Ctx, List, Map, KorePattern)                [symbol(begin)]     // context, rules, readings, the start
                 | begun(Ctx, List, Map, KorePattern, EvRes)         [symbol(begun)]
                 | explore(Ctx, List, Map, List, Set, Set, List)     [symbol(explore)]   // context, rules, readings, to visit, seen, finals (Set, List)
                 | visitQueue(Ctx, List, Map, List, Set, Set, List)  [symbol(visitQueue)]
                 | visitIx(RuleIx, Bool, Ctx, List, Map, KorePattern, List, Set, Set, List) [symbol(visitIx)]   // the index for the rules, ground, then visitQueue's
                 | judging(Ctx, List, Map, KorePattern, List, List, Set, Set, List)       [symbol(judging)]
                 | judged(Ctx, List, Map, KorePattern, List, Least, List, Set, Set, List) [symbol(judged)]
                 | ngJudged(Ctx, List, Map, KorePattern, List, List, Set, Set, List)      [symbol(ngJudged)]
                 | stepAt(Ctx, List, Map, KorePattern, List, Int, StepEv, List, Set, Set, List) [symbol(stepAt)]
                 | stepped(Ctx, List, Map, KorePattern, List, List, Set, Set, List)       [symbol(stepped)]
                 | ended(RunEnd)                                     [symbol(ended)]
                 | fork(Param, List, KItem)                          [symbol(fork)]      // the parameter, its readings, the state each runs from
                 | branch(Param, List, KItem, List)                  [symbol(branch)]    // .., the readings left, the state, the ends of those run
  syntax Bool ::= writtenBindFault(K) [function, total, symbol(writtenBindFault)]
  syntax KItem ::= checkedStart(KoreSort, KorePattern) [symbol(checkedStart)]
  syntax KItem ::= modelOf(Ctx, KoreSort, KorePattern)            [symbol(modelOf)]
  syntax String ::= totalWithFnEntry() [function, total, symbol(totalWithFnEntry)]
  syntax String ::= convLawEntry()                                  [function, total, symbol(convLawEntry)]
  syntax KorePattern ::= wtFlat(KorePattern) [function, total, symbol(wtFlat)]
  syntax List ::= wtFlatL(KoreSort, List)   [function, total, symbol(wtFlatL)]
  syntax List ::= writtenPairs(Map) [function, total, symbol(writtenPairs)]
  syntax Bool ::= njCellPair(Map, Map, KoreSort, KoreSort)   [function, total, symbol(njCellPair)]    // symbols, attributes, S, L
                | njOnlyBelow(KoreSort, KoreSort, List)      [function, total, symbol(njOnlyBelow)]   // S, L, the written pairs
                | t260OneCell()                              [function, total, symbol(t260OneCell)]
  syntax List ::= njOneGens(KorePatterns)                      [function, total, symbol(njOneGens)]
                | njOneAdd(KorePattern, List)                  [function, total, symbol(njOneAdd)]   // a disjunct, those after it
  syntax KorePattern ::= njOneBare(KorePattern)                [function, total, symbol(njOneBare)]  // the disjunct, its vacuous \exists prefix dropped
  syntax CbPair ::= cbPr(Int, Int)                              [symbol(cbPr)]   // quantifier positions i < j
                  | cbAp(KoreSymbolId, KoreSymbolId)            [symbol(cbAp)]   // a written apart pair, both ways
                  | "cbNoPair"                                  [symbol(cbNoPair)]
  syntax CbPair ::= cbPairOf(KorePattern, List, KoreSort)       [function, total, symbol(cbPairOf)]    // a disjunct, the binders' names, D
                  | cbPairIdx(Int, Int)                         [function, total, symbol(cbPairIdx)]   // the two operands' positions, as written
  syntax Bool ::= cbBodyOk(List, List, KoreSort, Int)           [function, total, symbol(cbBodyOk)]    // the disjuncts, the names, D, n + 1
                | cbPairsOk(List, List, KoreSort, Set, Int, Int) [function, total, symbol(cbPairsOk)]  // the disjuncts, the binders' names, D, the pairs seen, how many, n + 1
                | cbPairsAt(CbPair, List, List, KoreSort, Set, Int, Int) [function, total, symbol(cbPairsAt)]
                | cbNullaryAt(Map, KoreSymbolId, KoreSort)      [function, total, symbol(cbNullaryAt)]
                | cbNullaryDecl(KItem, KoreSort)              [function, total, symbol(cbNullaryDecl)]
  syntax List ::= cbDisj(KorePattern)                           [function, total, symbol(cbDisj)]
                | cbDisjs(KorePatterns)                         [function, total, symbol(cbDisjs)]
                | cbHeads(Map, KoreSort, List)                  [function, total, symbol(cbHeads)]     // the symbols, D, the sentences left
                | cbOneVal(Map, KoreSort, KorePattern)          [function, total, symbol(cbOneVal)]
                | cbAddNew(List, List)                          [function, total, symbol(cbAddNew)]
                | cbPick(Set, KoreSymbolId, List)               [function, total, symbol(cbPick)]
  syntax Set ::= cbAparts(KoreSort, List)                       [function, total, symbol(cbAparts)]    // D, the sentences left
  syntax Int ::= cbIdx(List, KoreId, Int)                       [function, total, symbol(cbIdx)]       // a binder's position, -1 where none
               | cbBest(Set, List, Int, Int, Int)               [function, total, symbol(cbBest)]      // apart pairs, patterns left, the chosen set's count, best so far, cap
               | cbBestAt(Bool, Set, KoreSymbolId, List, Int, Int, Int) [function, total, symbol(cbBestAt)]
  syntax DPair ::= forcedEq(KorePattern, KorePattern) [symbol(forcedEq)]
  syntax Bool ::= forcedMeets(Facts, KorePattern, KorePattern)  [function, total, symbol(forcedMeets)]   // forcedeq-meet's condition (kore-match.k)
  syntax FcPair ::= fcPair(KorePattern, KorePattern)  [symbol(fcPair)]
  syntax Facts ::= forcedRecord(Facts, List)                    [function, total, symbol(forcedRecord)]   // the facts, the stated sentences
                 | forcedWith(Facts, List, List)                [function, total, symbol(forcedWith)]     // .., the stated sentences, the seeds
                 | forcedPut(Facts, Set)                        [function, total, symbol(forcedPut)]      // .., the closure's pairs
  syntax List ::= fcSeeds(Facts, List)                          [function, total, symbol(fcSeeds)]
                | fcWritten(Facts, List)                        [function, total, symbol(fcWritten)]
                | fcBounds(Map, List, List)                     [function, total, symbol(fcBounds)]       // the symbols, all stated, those to scan
                | fcPeel(Map, List, KorePattern, List, KoreSort, Int, Bool) [function, total, symbol(fcPeel)]
                | fcPigeon(Bool, Set, List, Int)                [function, total, symbol(fcPigeon)]       // .., the apart pairs, the heads, n
                | fcPigeonOf(Set, List, List, Int)              [function, total, symbol(fcPigeonOf)]
                | fcPigeonWith(Set, List, KoreSymbolId, List, Int) [function, total, symbol(fcPigeonWith)]
                | fcCommon(Set, KoreSymbolId, KoreSymbolId, List) [function, total, symbol(fcCommon)]
                | fcNj(Facts, List)                             [function, total, symbol(fcNj)]
                | fcNjSort(Facts, KoreSort, List)               [function, total, symbol(fcNjSort)]       // .., D, the generators
                | fcNjWith(Facts, KoreSort, KoreSymbolId, List) [function, total, symbol(fcNjWith)]
                | fcNullPair(Bool, KoreSymbolId, KoreSymbolId)  [function, total, symbol(fcNullPair)]
                | fcPairIf(Bool, KorePattern, KorePattern)      [function, total, symbol(fcPairIf)]
                | fcTermsOf(FcCls)                              [function, total, symbol(fcTermsOf)]
                | fcReps(KorePatterns, Map)                     [function, total, symbol(fcReps)]         // the arguments, each term's representative
                | fcMembers(Map, KItem)                         [function, total, symbol(fcMembers)]      // each representative's members, a representative
                | fcList(KItem)                                 [function, total, symbol(fcList)]
  // the forced equalities' classes: the terms U, each term's representative, each representative's
  // members (a List), each representative's holders (the terms with a member as an argument, a List),
  // and the readings (a term's reading for congruence, its head, its sort arguments and its
  // arguments' representatives, to a term read so); a merge still to make
  syntax FcCls ::= fcCls(List, Map, Map, Map, Map)              [symbol(fcCls)]
                 | fcTerms(List, FcCls)                         [function, total, symbol(fcTerms)]        // the seeds, the classes so far
                 | fcAddSub(KorePattern, FcCls)                 [function, total, symbol(fcAddSub)]
                 | fcAddSubs(KorePatterns, FcCls)               [function, total, symbol(fcAddSubs)]
                 | fcRead(List, FcCls, List)                    [function, total, symbol(fcRead)]         // the merges to make, the classes, the terms to read
                 | fcReadBy(List, FcCls, List, KorePattern, FcSig) [function, total, symbol(fcReadBy)]    // .., a term, its reading
                 | fcRun(List, FcCls)                           [function, total, symbol(fcRun)]          // the merges to make, the classes
                 | fcJoin(List, FcCls, KItem, KItem)            [function, total, symbol(fcJoin)]         // .., two representatives
                 | fcInto(List, FcCls, KItem, KItem, List, List) [function, total, symbol(fcInto)]        // .., and their members
  syntax FcMerge ::= fcMerge(KItem, KItem)                      [symbol(fcMerge)]
  syntax FcSig ::= fcSig(KoreSymbolId, KoreSorts, List)         [symbol(fcSig)]
  syntax Map ::= fcRelabel(Map, List, KItem)                    [function, total, symbol(fcRelabel)]      // the representatives, the members moved, their new one
               | fcHolders(Map, KorePatterns, KItem)            [function, total, symbol(fcHolders)]      // the holders, a term's arguments, the term
  syntax FcCls ::= fcClassesOf(List)                            [function, total, symbol(fcClassesOf)]    // the seeds
                 | fcStart(List, FcCls)                         [function, total, symbol(fcStart)]        // the seeds, their terms as classes
  // derived one-value facts (kore-step.k, a8's FORCEDEQ ruling (1a), (1b))
  syntax FcOne ::= fcOne(KoreSymbolId)                          [symbol(fcOne)]
  syntax Bool ::= fcOneHeld(Set, KoreSymbolId)                  [function, total, symbol(fcOneHeld)]      // Fu, a symbol
                | fcAnyOne(Facts, List)                         [function, total, symbol(fcAnyOne)]       // .., a class's members
                | fcCand(Facts, KoreSymbolId)                   [function, total, symbol(fcCand)]
                | fcClsOne(Facts, Map, KItem)                   [function, total, symbol(fcClsOne)]       // .., the members, a representative
                | fcHeldNonEmpty(Facts, Map, Map, Map, List, Set) [function, total, symbol(fcHeldNonEmpty)] // .., Cl, Mb, Ho, the holders to read, the classes read
  syntax List ::= fcCandsIn(Facts, List)                        [function, total, symbol(fcCandsIn)]      // .., the terms U
  syntax Facts ::= forcedFrom(Facts, FcCls)                     [function, total, symbol(forcedFrom)]     // the facts, the closed classes
                 | fcOnes(Facts, FcCls)                         [function, total, symbol(fcOnes)]
                 | fcOnesBy(Facts, FcCls, Set)                  [function, total, symbol(fcOnesBy)]       // .., the facts derived this round
  syntax Set ::= fcOnesNew(Facts, FcCls, List)                  [function, total, symbol(fcOnesNew)]      // .., the candidates
               | fcOneAt(Facts, FcCls, KorePattern)             [function, total, symbol(fcOneAt)]        // .., a candidate's term
  syntax Set ::= fcClose(FcCls)                               [function, total, symbol(fcClose)]        // the closed classes
               | fcPairsOf(List, Map, Set)                      [function, total, symbol(fcPairsOf)]      // the terms left, the members, the pairs so far
               | fcClassPairs(List)                             [function, total, symbol(fcClassPairs)]   // a class's members
               | fcHalves(List, List)                           [function, total, symbol(fcHalves)]       // its two halves
               | fcCross(List, List)                            [function, total, symbol(fcCross)]        // members of two disjoint parts
               | fcCrossBy(List, List, List)                    [function, total, symbol(fcCrossBy)]      // the first's halves, the second
               | fcRow(KorePattern, List)                       [function, total, symbol(fcRow)]          // one member, those of another part
               | fcRowBy(KorePattern, List, List)               [function, total, symbol(fcRowBy)]        // .., the other part's halves
  syntax List ::= fcLeft(List)                                  [function, total, symbol(fcLeft)]         // a List's first half (the larger)
                | fcRight(List)                                 [function, total, symbol(fcRight)]        // and its second
  syntax Bool ::= fcPlain(Facts, KorePattern)                   [function, total, symbol(fcPlain)]
                | fcPlainAll(Facts, KorePatterns)               [function, total, symbol(fcPlainAll)]
  syntax Prep ::= unformedRule(List, Answer) [function, total, symbol(unformedRule)]
                | rightImage(KorePattern, KorePattern, Answer) [symbol(rightImage)]
  syntax KItem ::= imageOr(RunEnd, Answer, Ctx, KorePattern) [symbol(imageOr)]
  syntax RunEnd ::= universalImage(Ctx, KorePattern, KorePattern, KorePattern, List, Answer) [function, total, symbol(universalImage)]
  syntax Bool ::= imageApart(Facts, KoreSymbolId, KorePattern) [function, total, symbol(imageApart)]
  syntax Bool ::= totalPath(Ctx, KorePattern, KoreElemVar) [function, total, symbol(totalPath)]
  syntax Answer ::= paramEnd(Answer, Ctx, Map, List, List, KorePattern) [function, total, symbol(paramEnd)]
  syntax Bool ::= widthPair(Map, Map, KoreSort, KorePattern, KeptMemo, List) [function, total, symbol(widthPair)]
                | widthHead(KItem) [function, total, symbol(widthHead)]
                | widthTrees(Map, Map, KoreSort, KoreSort, KoreSymbolId, Set, List) [function, total, symbol(widthTrees)]
                | widthFacts(List, List, KoreSymbolId) [function, total, symbol(widthFacts)]
                | widthAttrs(List, Bool) [function, total, symbol(widthAttrs)]
  syntax Answer ::= setImage(Ctx, List, KorePattern, Map, Answer) [function, total, symbol(setImage)]
  syntax KItem ::= runOrders(List, Ctx, KorePattern) [symbol(runOrders)]
  syntax List ::= possibleOrders(List, Map, Map, List) [function, total, symbol(possibleOrders)]
                | ordersKept(List, List) [function, total, symbol(ordersKept)]
  syntax Bool ::= forcedLoop(List, List, Map, Map, List) [function, total, symbol(forcedLoop)]
                | leastRule(Int, List) [function, total, symbol(leastRule)]
                | forbidsLoop(KItem, List) [function, total, symbol(forbidsLoop)]
  syntax RunEnd ::= orderShown(Bool, RunEnd) [function, total, symbol(orderShown)]
  syntax KItem ::= ordersRun(List, Ctx, KorePattern, List) [symbol(ordersRun)]   // the classes left, the context, the start, the ends so far
  syntax RunEnd ::= orderEnds(Facts, List)          [function, total, symbol(orderEnds)]
                  | orderEndsBy(Facts, List, List)  [function, total, symbol(orderEndsBy)]
                  | orderBy(List, Cmp)              [function, total, symbol(orderBy)]
  syntax List ::= noModelsOf(List) [function, total, symbol(noModelsOf)]
  syntax Bool ::= anyStopEnd(List) [function, total, symbol(anyStopEnd)]
  syntax EvRes ::= stopsOf(List)   [function, total, symbol(stopsOf)]
  syntax Answer ::= stopAnswerOf(EvRes) [function, total, symbol(stopAnswerOf)]
  syntax Cmp ::= "cmpSame" [symbol(cmpSame)] | "cmpDiffer" [symbol(cmpDiffer)] | "cmpUndecided" [symbol(cmpUndecided)]
  syntax Cmp ::= allSame(Facts, List)                  [function, total, symbol(allSame)]
               | allSameAs(Facts, RunEnd, List)        [function, total, symbol(allSameAs)]
               | finalsCmp(Facts, RunEnd, RunEnd)      [function, total, symbol(finalsCmp)]
               | covers(Facts, List, List)             [function, total, symbol(covers)]
               | elemIn(Facts, KorePattern, List, Cmp) [function, total, symbol(elemIn)]
               | elemAt(Facts, KorePattern, List, Cmp, Match) [function, total, symbol(elemAt)]
               | cmpAnd(Cmp, Cmp)                      [function, total, symbol(cmpAnd)]
  syntax Bool ::= finalTerms(List) [function, total, symbol(finalTerms)]
  syntax Match ::= finalMatch(Facts, KorePattern, KorePattern)               [function, total, symbol(finalMatch)]
                 | finalMatchBy(Bool, Bool, Facts, KorePattern, KorePattern) [function, total, symbol(finalMatchBy)]
                 | finalMatchHeld(Match)                                     [function, total, symbol(finalMatchHeld)]
  syntax Bool ::= zeroStepHeld(Ctx, List, KorePattern, EvRes) [function, total, symbol(zeroStepHeld)]
  syntax Bool ::= startConstants(Facts, KorePatterns) [function, total, symbol(startConstants)]
  syntax RunEnd ::= heldStartEnd(KorePattern, List) [function, total, symbol(heldStartEnd)]
  syntax Bool ::= emptyImage(KorePattern, List) [function, total, symbol(emptyImage)]
                | emptyArgument(KorePatterns, List) [function, total, symbol(emptyArgument)]
                | emptyUnaryAt(KoreSymbolId, KoreSorts, List) [function, total, symbol(emptyUnaryAt)]
  syntax KItem ::= startStop(Ctx, List, Map, List, KorePattern, EvRes) [function, total, symbol(startStop)]
                 | collFinal(Ctx, Map, KorePattern) [function, total, symbol(collFinal)]
  syntax Bool ::= hasListWriter(Map, KorePatterns) [function, total, symbol(hasListWriter)]
  syntax KItem ::= listSuccessor(Ctx, Map, KoreSymbolId, KoreSymbolId, Bool) [function, total, symbol(listSuccessor)]
  syntax KItem ::= rangeStopped(Ctx, Map, KorePattern, Bool) [function, total, symbol(rangeStopped)]
  syntax Bool ::= emptyArgumentIn(List, KorePatterns) [function, total, symbol(emptyArgumentIn)]
                | emptyInstance(List, KoreSymbolId, KoreSorts) [function, total, symbol(emptyInstance)]
  syntax Bool ::= rawFunctional(Ctx, KoreSymbolId) [function, total, symbol(rawFunctional)]
                | rawSingle(Ctx, KorePattern) [function, total, symbol(rawSingle)]
                | rawSingles(Ctx, KorePatterns) [function, total, symbol(rawSingles)]
                | listIsEmpty(Ctx, KorePattern) [function, total, symbol(listIsEmpty)]
                | emptyListOp(Ctx, KoreSymbolId, String) [function, total, symbol(emptyListOp)]
  syntax Bool ::= rawInt(DvLit) [function, total, symbol(rawInt)]
  syntax KItem ::= listStopped(Ctx, Map, String, KorePattern, KorePattern) [function, total, symbol(listStopped)]
  syntax KorePattern ::= listRead(Ctx, List, KorePattern) [function, total, symbol(listRead)]
                       | listUse(Ctx, List, KoreSymbolId, KorePattern) [function, total, symbol(listUse)]
                       | listUnique(Set, KorePattern) [function, total, symbol(listUnique)]
  syntax Set ::= listEquation(List) [function, total, symbol(listEquation)]
               | listEqualities(Ctx, List, KoreSymbolId, KoreSort) [function, total, symbol(listEqualities)]
               | listSide(Ctx, KoreSymbolId, KoreSort, KorePattern, KorePattern) [function, total, symbol(listSide)]
               | listConstant(KorePattern) [function, total, symbol(listConstant)]
  syntax Bool ::= listPremise(KorePattern) [function, total, symbol(listPremise)]
  // The bounded search (section 5, "the bounded search").
  syntax Int ::= searchBudget()                      [function, total, symbol(searchBudget)]   // the charge one run may total, before its input's share (searchCapOf)
               | evalBudget()                        [function, total, symbol(evalBudget)]     // the share of an evaluation no state or start charges
               | evalFactor()                        [function, total, symbol(evalFactor)]     // a state's evaluation share per unit of its weight
               | evalMax()                           [function, total, symbol(evalMax)]        // the most share a visit may reach per unit of its state's weight
               | litUnit()                           [function, total, symbol(litUnit)]        // the characters of a literal's read text one unit weighs
               | pairUnit()                          [function, total, symbol(pairUnit)]       // the weight of one pair of items a Set or Map concatenation reads
               | patWeight(Map, KorePattern)         [function, total, symbol(patWeight)]
               | patWeightAll(Map, List)             [function, total, symbol(patWeightAll)]
               | readLen(KoreString)                 [function, total, symbol(readLen)]
               | inputFactor()                       [function, total, symbol(inputFactor)]    // the budget per unit the start and the theory weigh
               | searchCapOf(Map, KorePattern, List, List) [function, total, symbol(searchCapOf)]   // attributes, the start, the rules, the stated axioms
               | theoryWeight(Map, List)             [function, total, symbol(theoryWeight)]
               | wtSum(List)                         [function, total, symbol(wtSum)]
               | stateWeight(Map, KItem)             [function, total, symbol(stateWeight)]
               | stateSize(Map, KItem)               [function, total, symbol(stateSize)]
               | stateShare(Map, KItem)              [function, total, symbol(stateShare)]
               | stateCharge(Map, KItem)             [function, total, symbol(stateCharge)]
               | keysCharge(Map, List)               [function, total, symbol(keysCharge)]
               | stateBase()                         [function, total, symbol(stateBase)]
               | cxShare(Ctx)                        [function, total, symbol(cxShare)]
               | shareAfter(Map, Set, Int, KItem)    [function, total, symbol(shareAfter)]
               | portionAfter(Bool, List, Int, Int)  [function, total, symbol(portionAfter)]
               | depthOf(Map, KItem, Int)            [function, total, symbol(depthOf)]
               | intOr(KItem, Int)                   [function, total, symbol(intOr)]
               | fanOut(Ctx, KoreSymbolId, KorePatterns, List) [function, total, symbol(fanOut)]
               | fanOf(Ctx, List)                    [function, total, symbol(fanOf)]
               | fanSites(Ctx, List)                 [function, total, symbol(fanSites)]
               | eqSites(Ctx, KItem)                 [function, total, symbol(eqSites)]
               | pushSites(Ctx, KorePattern)         [function, total, symbol(pushSites)]
               | pushSitesAll(Ctx, List)             [function, total, symbol(pushSitesAll)]
               | lawFan(Ctx, List)                   [function, total, symbol(lawFan)]
               | shareSites(Ctx, KorePattern)        [function, total, symbol(shareSites)]   // the push sites of no leaf head
               | shareSitesAll(Ctx, List)            [function, total, symbol(shareSitesAll)]
  syntax Bool ::= leafHead(Ctx, KoreSymbolId)        [function, total, symbol(leafHead)]
                | leafAll(Ctx, List)                 [function, total, symbol(leafAll)]      // a head's sentences: none holds a push site, and each is an equation
  syntax Wt ::= wt(Int, Int)                         [symbol(wt)]   // a pattern's weight, and the items it stands for in a Set or Map concatenation
              | pw(Map, KorePattern)                 [function, total, symbol(pw)]
              | pwApp(String, List)                  [function, total, symbol(pwApp)]
  syntax List ::= pwList(Map, List)                  [function, total, symbol(pwList)]
  syntax Bool ::= retryable(RunEnd, KItem, Int, Int) [function, total, symbol(retryable)]   // the end, the retry cell, the share, the level's part
  syntax Bool ::= pairedConcat(String)               [function, total, symbol(pairedConcat)]
                | pairedUnit(String)                 [function, total, symbol(pairedUnit)]
  syntax KItem ::= stateKey(Map, KItem)              [function, total, symbol(stateKey)]   // the readings, a queued item: the state it is judged as
                 | condKey(KorePattern, CondSet)     [function, total, symbol(condKey)]
                 | startEv(KorePattern)              [symbol(startEv)]   // the key of the start's evaluation share
                 | "noRetry"                         [symbol(noRetry)]
                 | retryAt(KItem, Int)               [symbol(retryAt)]   // the item a cut visit is made again from, the most share its visit may reach
                 | startEval(Ctx, List, Map, KorePattern) [symbol(startEval)]   // the start's evaluation, at the share the run holds
                 | "evalShareKey"                    [symbol(evalShareKey)]   // At's entry: the share of the evaluations of the visit under way
                 | depthsAt(Map, Ctx, List, Map, List, Set, Set, List) [symbol(depthsAt)]   // the depths with the queue's new states, then explore's arguments
                 | charged(Bool, List, Int, Ctx, List, Map, List, Set, Set, List) [symbol(charged)]   // whether a level starts, the keys charged, the state's depth, then explore's arguments
  syntax Bool ::= grew(Map, List, Map, Set)           [function, total, symbol(grew)]   // whether the queue holds a state the depths do not and the visit did not put at the front (a successor queued since the last dispatch)
  syntax Map ::= depthsAdd(Map, List, Map, Set, Int) [function, total, symbol(depthsAdd)]   // the readings, the queue, the depths, the keys put at the front, the depth of the state visited last
  syntax Set ::= frontKeys(Map, List)                [function, total, symbol(frontKeys)]   // the keys of the items a visit puts at the queue's front
               | stopFront(Map, KorePattern, List)   [function, total, symbol(stopFront)]   // stoppedStep's successor's key, from the state and the right side's one value
  syntax List ::= searchCharge(Bool, Map, List, Map, Int, Set)  [function, total, symbol(searchCharge)]   // whether a level starts, the readings, the queue, the depths, the level's depth, the states charged
                | levelOf(Map, List, Map, Int, Set, List)  [function, total, symbol(levelOf)]
  syntax Ctx ::= cxShared(Ctx, Int)                  [function, total, symbol(cxShared)]
               | rootCx(Ctx, KorePattern)            [function, total, symbol(rootCx)]
  syntax List ::= liveEqs(Ctx, KorePatterns, List)   [function, total, symbol(liveEqs)]
  syntax KorePatterns ::= inArgs(KorePatterns, List) [function, total, symbol(inArgs)]   // an equation's arguments, each variable an \in premise binds read as its pattern
  syntax KorePattern ::= inBound(KorePattern, List)  [function, total, symbol(inBound)]
  syntax Bool ::= pushHead(Ctx, KoreSymbolId)        [function, total, symbol(pushHead)]
  syntax KItem ::= frameMark(Int, Int)               [symbol(frameMark)]   // a Stk item: the share each child frame may spend, the weight of the path to here
                 | lastFrame(Ctx, List)              [function, total, symbol(lastFrame)]
  syntax Framed ::= framedOk(List) [symbol(framedOk)]   // the stack with the frame pushed
                  | "framedCut"    [symbol(framedCut)]  // the frame is past its share: unsupported:search-bound
  syntax Framed ::= framed(Ctx, List, KorePattern, List)          [function, total, symbol(framed)]   // context, stack, the application, its equations
                  | framedBy(KItem, Ctx, List, KorePattern, List) [function, total, symbol(framedBy)]
  syntax String ::= ticketSearchBound() [function, total, symbol(ticketSearchBound)]
  syntax List ::= residResults(Ctx, Map, List, KorePattern)    [function, total, symbol(residResults)]
                | residResultsBy(Ctx, Map, KItem, List, KorePattern) [function, total, symbol(residResultsBy)]
  syntax Match ::= residMatch(Facts, KorePattern, KItem, Match) [function, total, symbol(residMatch)]
                 | residApart(Bool, Match)                       [function, total, symbol(residApart)]
  syntax Bool  ::= apartAll(Facts, KorePattern, List)            [function, total, symbol(apartAll)]
  syntax KItem ::= reqStopped(EvRes, KItem) [symbol(reqStopped)]   // the answer, the state a fork runs from
  syntax KItem ::= fixedStop(Ctx, List, Map, KorePattern, List, EvRes, List, Set, Set, KItem) [function, total, symbol(fixedStop)]
  syntax Bool ::= fixedFinal(Ctx, List, KorePattern) [function, total, symbol(fixedFinal)]
  syntax KItem ::= stoppedStep(Ctx, List, Map, KorePattern, List, EvRes, List, Set, Set, List) [function, total, symbol(stoppedStep)]
  syntax EvRes ::= stateStop(Ctx, List, List, EvRes) [function, total, symbol(stateStop)]
  syntax Bool ::= finalTops(Ctx, List, List)          [function, total, symbol(finalTops)]
                | noRuleAt(Ctx, List, KoreSymbolId)   [function, total, symbol(noRuleAt)]
                | lhsApart(Ctx, KorePattern, KoreSymbolId) [function, total, symbol(lhsApart)]
  syntax List ::= rhsAt(List, Int)                    [function, total, symbol(rhsAt)]
  syntax Bool ::= srcShown(Ctx, Map, KorePattern) [function, total, symbol(srcShown)]
  syntax EvRes ::= srcStop(Bool, EvRes)           [function, total, symbol(srcStop)]
  syntax Param ::= "pNoModelDropped" [symbol(pNoModelDropped)]   // a branch under conditions was closed as having no model
  syntax Bool ::= condNoModel(Map, EvRes)  [function, total, symbol(condNoModel)]
                | isNoModelEv(EvRes)       [function, total, symbol(isNoModelEv)]
                | isBranchFact(EvRes)      [function, total, symbol(isBranchFact)]
                | condsHeld(CondSet)       [function, total, symbol(condsHeld)]
                | reqNoModel(EvRes, KItem) [function, total, symbol(reqNoModel)]
  syntax EvRes ::= branchEv(Map, EvRes)    [function, total, symbol(branchEv)]
                 | reqBranchEv(EvRes, KItem) [function, total, symbol(reqBranchEv)]
  syntax KItem ::= terminalMake(Ctx, List, Map, KorePattern, List, List, Set, Set, KItem) [function, total, symbol(terminalMake)]
                 | terminalList(Ctx, KoreSymbolId, KorePattern, KItem) [function, total, symbol(terminalList)]
                 | terminalSize(Ctx, KoreSymbolId, KoreSymbolId, KorePattern, CondSort, KItem) [function, total, symbol(terminalSize)]
  syntax Bool ::= madeZero(Ctx, KorePattern) [function, total, symbol(madeZero)]
  syntax KItem ::= terminalUnary(Ctx, List, KorePattern, KoreSymbolId, KorePattern, KItem) [function, total, symbol(terminalUnary)]
                 | coveredEnd(Bool, Ctx, List, KorePattern, KoreSymbolId, KorePattern, KItem) [function, total, symbol(coveredEnd)]
  syntax Bool ::= emptyFamily(Ctx, KoreSymbolId, KItem) [function, total, symbol(emptyFamily)]
                | allEmptyEq(Ctx, List) [function, total, symbol(allEmptyEq)]
                | singleInput(Ctx, KorePatterns) [function, total, symbol(singleInput)]
                | pointArgs(Ctx, List) [function, total, symbol(pointArgs)]
  syntax Bool ::= hasCover(List, KoreSort, List) [function, total, symbol(hasCover)]
                | emptyCases(List, List) [function, total, symbol(emptyCases)]
                | coveredCase(List, KorePattern) [function, total, symbol(coveredCase)]
                | coversArm(KorePattern, List, KorePattern) [function, total, symbol(coversArm)]
  syntax KItem ::= terminalCount(CondSort, KoreSort, KorePattern, KorePattern, KItem) [function, total, symbol(terminalCount)]
  syntax Bool ::= blocksDefault() [function, total, symbol(blocksDefault)]
  syntax List ::= dropAt(List, Int) [function, total, symbol(dropAt)]
  syntax KItem ::= nextStates(Ctx, List, Map, List, Set, Set, List) [function, total, symbol(nextStates)]
  syntax Set ::= sourceHeads(List) [function, total, symbol(sourceHeads)]
  syntax Bool ::= resultsCovered(List, Set) [function, total, symbol(resultsCovered)]
  syntax Bool ::= totalResult(Ctx, EnsSplit, KoreElemVar) [function, total, symbol(totalResult)]
  syntax Why ::= steppedWhy(Facts, Map, KorePattern, List)  [function, total, symbol(steppedWhy)]
               | residsKeptWhy(Map, List, List)               [function, total, symbol(residsKeptWhy)]
  syntax List ::= unknownResids(Map, KorePattern)            [function, total, symbol(unknownResids)]
                | unknownResidsAll(Map, KorePatterns)        [function, total, symbol(unknownResidsAll)]
  syntax Bool ::= heldIn(Map, KorePattern, KorePattern)       [function, total, symbol(heldIn)]
                | heldBelow(Map, KorePattern, KorePattern)    [function, total, symbol(heldBelow)]
                | heldInAll(Map, KorePattern, KorePatterns)   [function, total, symbol(heldInAll)]
                | allHeldIn(Map, List, KorePattern)           [function, total, symbol(allHeldIn)]
  syntax Why ::= stepValuesWhy(Facts, Map, List)          [function, total, symbol(stepValuesWhy)]
               | stepValuesIn(Facts, Map, KorePattern)    [function, total, symbol(stepValuesIn)]
               | stepValuesInAll(Facts, Map, KorePatterns) [function, total, symbol(stepValuesInAll)]
               | residStepBy(KItem, KItem)                [function, total, symbol(residStepBy)]

  // ---------------------------------------------------------------- 5a. a held \dv at the step's result (L3COND)
  syntax String ::= heldEntry() [function, total, symbol(heldEntry)]
  syntax Answer ::= heldEnd(Bool, Answer) [function, total, symbol(heldEnd)]
  syntax RunEnd ::= heldResult(Ctx, List, Map, KorePattern, List, List, Set, Answer) [function, total, symbol(heldResult)]
                  | heldCarrier(Ctx, CondSort, KorePattern, KorePattern, Answer) [function, total, symbol(heldCarrier)]
  syntax Bool ::= noEdges(List, KoreSort) [function, total, symbol(noEdges)]
  syntax RunEnd ::= injectionEnd(Ctx, List, KorePattern, List, Answer) [function, total, symbol(injectionEnd)]
                  | imageEnd(Facts, List, KorePattern, KorePattern, Answer) [function, total, symbol(imageEnd)]
  syntax Bool ::= emptyLink(Set, Map, KoreSymbolId, KoreSort, KoreSort, List) [function, total, symbol(emptyLink)]
                | emptyPair(Map, KoreSymbolId, KoreSort, KoreSort, List) [function, total, symbol(emptyPair)]
                | disjointDiagonal(Map, KoreSymbolId, KoreSort, KoreSort, KorePattern, KorePattern) [function, total, symbol(disjointDiagonal)]
  syntax Bool ::= fixedApart(Ctx, KorePattern, KorePattern) [function, total, symbol(fixedApart)]
                | fixedTerm(Ctx, KorePattern) [function, total, symbol(fixedTerm)]
                | fixedArgs(Ctx, KorePatterns) [function, total, symbol(fixedArgs)]
                | pinnedBy(Ctx, KorePattern, List) [function, total, symbol(pinnedBy)]
                | pinsValue(Ctx, KoreSymbolId, KorePattern, List) [function, total, symbol(pinsValue)]
  syntax RunEnd ::= namedResult(Ctx, KorePattern, KorePattern, Answer) [function, total, symbol(namedResult)]
  syntax Bool ::= namedSingle(Ctx, KorePattern) [function, total, symbol(namedSingle)]
                | namedSingles(Ctx, KorePatterns) [function, total, symbol(namedSingles)]
                | namesDv(Ctx, List, KoreSort, KoreString) [function, total, symbol(namesDv)]
                | namesDvEq(Map, List, KoreSort, KoreString) [function, total, symbol(namesDvEq)]
  syntax KItem ::= heldStopped(Bool, KItem) [function, total, symbol(heldStopped)]
  syntax Bool ::= heldStopEnd(Ctx, List, Map, KorePattern, List, Int, EvRes, List, Set, Set, List, List) [function, total, symbol(heldStopEnd)]   // context, rules, readings, T, verdicts, number, stop, queue, seen, finals, stated, every rewrite axiom
                | heldStopRes(List, Int)                                        [function, total, symbol(heldStopRes)]
                | heldStopOne(Ctx, List, Map, List, List)                       [function, total, symbol(heldStopOne)]
                | heldStopArgs(Ctx, Map, KorePatterns)                          [function, total, symbol(heldStopArgs)]
                | heldStopVaries(Ctx, Map, KorePatterns, Int)                   [function, total, symbol(heldStopVaries)]
                | heldStopApart(Ctx, Map, KorePatterns, Int, Bool)              [function, total, symbol(heldStopApart)]
                | heldStopWit(Ctx, Map, EvRes, EvRes, KorePatterns, Int, Bool)  [function, total, symbol(heldStopWit)]
  syntax Bool ::= heldDvEnd(Ctx, List, Map, KorePattern, List, List, Set, List, Map, List) [function, total, symbol(heldDvEnd)]   // context, rules, readings, T, successors, queue, finals, stated, sorts, every rewrite axiom
                | heldOne(Ctx, List, Map, KorePattern, List, List, Map, List)   [function, total, symbol(heldOne)]
                | heldDv(Map, KoreSort, KoreString)                             [function, total, symbol(heldDv)]
                | heldFree(Map, KorePattern, List, List)                        [function, total, symbol(heldFree)]
                | heldMentionedAll(Map, KorePatterns, List, List)               [function, total, symbol(heldMentionedAll)]
                | heldInStated(KorePattern, List)                               [function, total, symbol(heldInStated)]
                | heldInRules(KorePattern, List)                                [function, total, symbol(heldInRules)]
                | occursIn(KorePattern, KorePattern)                            [function, total, symbol(occursIn)]
                | occursInList(KorePattern, List)                               [function, total, symbol(occursInList)]
                | heldFinal(List)                                               [function, total, symbol(heldFinal)]
                | heldVaries(Ctx, Map, Bool, KorePattern, EvRes, Int)           [function, total, symbol(heldVaries)]   // .., whether an undecided meet shows the pair (heldSplitShown), ..
                | heldApart(Ctx, Map, Bool, KorePattern, EvRes)                 [function, total, symbol(heldApart)]
                | splitTaken(Split)                                             [function, total, symbol(splitTaken)]
  syntax Bool ::= stepsByRules(List, List)   [function, total, symbol(stepsByRules)]   // stated, every rewrite axiom
                | modalIn(KorePattern)       [function, total, symbol(modalIn)]
                | modalInList(List)          [function, total, symbol(modalInList)]
  syntax Bool ::= emptyAll(KorePattern)      [function, total, symbol(emptyAll)]
                | emptyAny(KorePatterns)     [function, total, symbol(emptyAny)]
                | emptyEvery(KorePatterns)   [function, total, symbol(emptyEvery)]
  syntax Why ::= heldWhy(Facts, Map, KorePattern)               [function, total, symbol(heldWhy)]
               | heldWhyBy(Bool, Facts, Map, KorePattern)       [function, total, symbol(heldWhyBy)]
               | heldWhyAll(Facts, Map, KorePatterns)           [function, total, symbol(heldWhyAll)]
  syntax Why ::= headOneAt(Facts, KoreSymbolId, KoreSorts, KorePatterns) [function, total, symbol(headOneAt)]
  syntax Bool ::= tdivNonzeroAt(Facts, KoreSymbolId, KorePatterns) [function, total, symbol(tdivNonzeroAt)]
                | nonzeroIntLit(DvLit)                             [function, total, symbol(nonzeroIntLit)]
  syntax Why ::= heldHeadAt(Bool, Why) [function, total, symbol(heldHeadAt)]   // whether the arguments hold a held \dv, the head's one value at them
  syntax Bool ::= heldSome(Map, KorePattern)        [function, total, symbol(heldSome)]
                | heldSomeAll(Map, KorePatterns)    [function, total, symbol(heldSomeAll)]
  syntax Bool ::= sameDv(KorePattern, KorePattern) [function, total, symbol(sameDv)]
  syntax Bool ::= sortInstOf(KoreSort, KoreSort)     [function, total, symbol(sortInstOf)]
                | sortsInstOf(KoreSorts, KoreSorts)  [function, total, symbol(sortsInstOf)]
  syntax Bool ::= heldSplitShown(Ctx, List, Map, KorePattern) [function, total, symbol(heldSplitShown)]   // context, stated, sorts, U
                | heldSplitStated(List)                      [function, total, symbol(heldSplitStated)]
                | heldLawFree(Map, KorePattern)              [function, total, symbol(heldLawFree)]
                | heldLawFreeAll(Map, KorePatterns)          [function, total, symbol(heldLawFreeAll)]
                | heldLitArgs(Map, KorePattern, KorePattern) [function, total, symbol(heldLitArgs)]
                | heldLitPairs(Map, KorePatterns, KorePatterns, Bool) [function, total, symbol(heldLitPairs)]   // .., one pair apart so far
                | heldLitsApart(Map, KorePattern, KorePattern) [function, total, symbol(heldLitsApart)]
  syntax Bool ::= appConj(KorePatterns) [function, total, symbol(appConj)]
  syntax KorePattern ::= heldSub(Map, KorePattern, Int)          [function, total, symbol(heldSub)]
                       | heldWit(KoreSort, KoreString, List, Int) [function, total, symbol(heldWit)]
  syntax KorePatterns ::= heldSubAll(Map, KorePatterns, Int)     [function, total, symbol(heldSubAll)]
  syntax List ::= heldWits(Map, KoreSort) [function, total, symbol(heldWits)]
                | intWits()   [function, total, symbol(intWits)]
                | boolWits()  [function, total, symbol(boolWits)]
                | floatWits() [function, total, symbol(floatWits)]
  syntax List ::= mintWits(WidthRd) [function, total, symbol(mintWits)]
  syntax String ::= mintWit(Int, Int) [function, total, symbol(mintWit)]   // the width, the value

  // ---------------------------------------------------------------- 5a'. a held application (UNSTATED2)
  syntax Bool ::= heldAppEnd(Ctx, List, Map, KorePattern, KorePattern, List, Map, List) [function, total, symbol(heldAppEnd)]   // context, rules, readings, T, U, stated, sorts, every rewrite axiom
                | appFreeDecl(Map, Map, KoreSymbolId, KItem)             [function, total, symbol(appFreeDecl)]   // attributes, sorts, F, its declaration
                | appSortFree(Map, Map, KoreSort)                          [function, total, symbol(appSortFree)]
                | appSortAlone(Map, Map, KoreSymbolId, KoreSort, List)     [function, total, symbol(appSortAlone)]  // attributes, symbols, F, S, the symbol ids
                | appAloneDecl(Map, Map, KoreSymbolId, KoreSort, KoreSymbolId, KItem, List) [function, total, symbol(appAloneDecl)]  // .., G, G's entry, the symbol ids left
                | appOther(Map, KoreSymbolId, KoreSort, KItem)           [function, total, symbol(appOther)]
                | appStated(KoreSymbolId, List)                            [function, total, symbol(appStated)]
                | appSentence(KoreSymbolId, KorePattern)                   [function, total, symbol(appSentence)]
                | appApartPair(KoreSymbolId, List)                         [function, total, symbol(appApartPair)]
                | appRules(KoreSymbolId, List)                             [function, total, symbol(appRules)]
                | appRight(KoreSymbolId, KorePattern)                      [function, total, symbol(appRight)]
                | symIn(KoreSymbolId, KorePattern)                         [function, total, symbol(symIn)]
                | symInList(KoreSymbolId, List)                            [function, total, symbol(symInList)]
                | sortIn(KoreSort, KoreSorts)                              [function, total, symbol(sortIn)]
  syntax Bool ::= appLawFree(Map, KoreSymbolId) [function, total, symbol(appLawFree)]
  syntax Bool ::= sortCan(KoreSort, KoreSort)    [function, total, symbol(sortCan)]   // S, a declared sort: some instance is S
                | sortCanIn(KoreSort, KoreSorts) [function, total, symbol(sortCanIn)]
  syntax Bool ::= appTerm(KorePattern, Bool)    [function, total, symbol(appTerm)]    // a term, whether element variables are admitted
                | appTerms(KorePatterns, Bool)  [function, total, symbol(appTerms)]

  // ---------------------------------------------------------------- 5a''. a held application at a held start (UNSTATED3)
  syntax Bool ::= heldAppStartEnd(Ctx, List, Map, KorePattern, KorePattern, List, Map, List) [function, total, symbol(heldAppStartEnd)]   // context, rules, readings, T, U, stated, sorts, every rewrite axiom
                | appStart(Ctx, Map, KorePattern, KoreSymbolId, KoreSorts, KorePatterns) [function, total, symbol(appStart)]   // context, readings, T, F, Ss, U's arguments
                | appStartDecl(Map, Map, KoreSymbolId, KItem, KoreSorts) [function, total, symbol(appStartDecl)]   // attributes, sorts, F, its declaration, Ss
                | argsApart(Facts, KorePatterns, KorePatterns)          [function, total, symbol(argsApart)]
                | appStartRules(KoreSymbolId, KoreSorts, List)          [function, total, symbol(appStartRules)]
                | appLeftShape(KoreSymbolId, KoreSorts, KorePattern)    [function, total, symbol(appLeftShape)]
                | appStepRules(Ctx, KoreSymbolId, KoreSorts, KorePattern, KorePattern, List) [function, total, symbol(appStepRules)]   // context, F, Ss, T, U, the step's rules
                | appStepRule(Ctx, KoreSymbolId, KoreSorts, KorePattern, KorePattern, KorePattern, KorePattern) [function, total, symbol(appStepRule)]
                | appLeftApart(Facts, KoreSymbolId, KoreSorts, KorePattern, KorePattern, KorePattern) [function, total, symbol(appLeftApart)]
  syntax Bool ::= heldSubFree(KoreSorts, List, Set) [function, total, symbol(heldSubFree)]   // Ss, the written pairs, their closure
                | pairsGround(List)             [function, total, symbol(pairsGround)]
                | sortGround(KoreSort)          [function, total, symbol(sortGround)]
                | sortsGround(KoreSorts)        [function, total, symbol(sortsGround)]

  // ---------------------------------------------------------------- 5b. conditioned ends (CONDNF)
  syntax Param ::= "pCond" [symbol(pCond)]
  syntax CondSet ::= conds(KoreSort, List, List, Answer) [symbol(conds)]   // the end's sort, the predicates (sorted), the left sides T is cut by, the cut verdict's ticket
                   | "noConds"                          [symbol(noConds)]
  syntax CState ::= cst(KorePattern, CondSet) [symbol(cst)]   // a state of the search under conditions
  syntax Split ::= "noSplit"                         [symbol(noSplit)]
                 | split(KorePattern, KoreSort, Answer) [symbol(split)]   // the left side, the end's sort, the verdict's answer
                 | splitReq(KorePattern, KoreSort, Answer) [symbol(splitReq)]   // W3: the requires instantiated, the end's sort, the verdict's answer
  syntax CondSort ::= condSortOf(KoreSort) [symbol(condSortOf)]
                    | "noCondSort"          [symbol(noCondSort)]
  syntax KItem ::= undecidedAt(Split, Answer, Ctx, List, Map, KorePattern, List, Set, Set, List) [symbol(undecidedAt)]
  syntax CondSet ::= condsOf(Map) [function, total, symbol(condsOf)]
  syntax List ::= condResults(Ctx, Map, List, KorePattern) [function, total, symbol(condResults)]
                | condRes(CondSet, Ctx, Map, Int, KorePattern, KorePattern, KorePattern) [function, total, symbol(condRes)]
  syntax CondReq ::= crTaken(Map) [symbol(crTaken)]   // the requires holds under the state's predicates, at the match's valuation
                   | "crCut"      [symbol(crCut)]     // it does not hold
                   | "crOpen"     [symbol(crOpen)]    // the predicates say nothing of it
  syntax CondReq ::= condReqAt(List, KoreSort, Req, Match)  [function, total, symbol(condReqAt)]
                   | condReqBy(List, KoreSort, ReqEq, Map)  [function, total, symbol(condReqBy)]
  syntax List ::= condReqRes(Ctx, Map, Int, KorePattern, KorePattern, KorePattern, CondReq) [function, total, symbol(condReqRes)]
  syntax ReqEq ::= reqEq(KoreSort, KorePattern) [symbol(reqEq)]
                 | "noReqEq"                    [symbol(noReqEq)]
  syntax ReqEq ::= reqInst(Map, KorePattern)                                    [function, total, symbol(reqInst)]
                 | reqEqBy(KoreSort, KoreSort, Ops, KorePattern, KorePattern)   [function, total, symbol(reqEqBy)]
  syntax Bool ::= condTaken(KorePattern) [function, total, symbol(condTaken)]
                | condRhsOk(KorePattern, KorePattern) [function, total, symbol(condRhsOk)]
                | listHas(List, KItem)   [function, total, symbol(listHas)]
  syntax Int ::= openVerdicts(List, Least) [function, total, symbol(openVerdicts)]
  syntax Split ::= splitOnly(Int, Int, Split, Split)                  [function, total, symbol(splitOnly)]
                 | splitAt(Ctx, Map, List, KorePattern, Least)        [function, total, symbol(splitAt)]
                 | splitOne(Split, Split)                             [function, total, symbol(splitOne)]
                 | splitWhere(Ctx, Map, KorePattern, KorePattern, KorePattern) [function, total, symbol(splitWhere)]
                 | splitTest(Facts, Map, KorePattern, KorePattern, CondSort) [function, total, symbol(splitTest)]
                 | splitVerdict(KorePattern, KoreSort, Match)         [function, total, symbol(splitVerdict)]
  // The left side splitAt keeps so far ([split-rule-order-free]): its rule's number and its split.
  syntax SplitPick ::= "noKept"             [symbol(noKept)]
                     | splitKept(Int, Split) [symbol(splitKept)]
  syntax SplitPick ::= splitPick(Ctx, Map, List, KorePattern, Least, SplitPick) [function, total, symbol(splitPick)]
                     | pickBy(Int, Split, SplitPick)                         [function, total, symbol(pickBy)]
  syntax Split ::= splitPicked(SplitPick)                                    [function, total, symbol(splitPicked)]
  syntax Bool ::= splitFirst(Int, KorePattern, Int, KorePattern)            [function, total, symbol(splitFirst)]
  syntax Int ::= splitCount(Ctx, Map, List, KorePattern, Least) [function, total, symbol(splitCount)]
               | splitHas(Split)                                [function, total, symbol(splitHas)]
  syntax Bool ::= ovlResidual(Facts, KorePattern, KorePattern) [function, total, symbol(ovlResidual)]
                | ovlResidualAt(InvHit, KoreSymbolId, KoreSort, KoreSort, DvLit) [function, total, symbol(ovlResidualAt)]
  syntax Bool ::= splitRead(Ctx, KorePattern, KorePattern) [function, total, symbol(splitRead)]
  syntax Facts ::= readSupplied(Facts, List, List) [function, total, symbol(readSupplied)]   // the unread symbols, the symbols of L and T
  syntax Bool ::= hookSilentSym(Ctx, KoreSymbolId) [function, total, symbol(hookSilentSym)]   // the symbol's hook states nothing at any of its applications
  syntax List ::= symsList(KorePattern)         [function, total, symbol(symsList)]   // the symbols a pattern applies, as symsIn's Set, listed (repeats kept)
                | symsListAll(List)             [function, total, symbol(symsListAll)]
                | unreadOf(Ctx, List)           [function, total, symbol(unreadOf)]
                | apartWith(List, List)         [function, total, symbol(apartWith)]
                | apartOne(KoreSymbolId, List)  [function, total, symbol(apartOne)]
  syntax ReadSen ::= readSen(KorePattern, SenInfo) [symbol(readSen)]   // the sentence, what the gates read of it (senInfo, section 6)
  syntax EverySort ::= everySort() [symbol(everySort)]
  syntax Rel ::= rel(Set, Set)                        [symbol(rel)]   // symbols, sorts
               | factRel(Ctx, KorePattern, KorePattern) [function, total, symbol(factRel)]   // the context, L, T
               | factRelBy(Ctx, Cpl, KorePattern, KorePattern) [function, total, symbol(factRelBy)]   // .., the coupling
  syntax Cpl ::= cpl(Map, List)                       [symbol(cpl)]   // attributes, the collection sorts
               | cplOf(Map)                           [function, total, symbol(cplOf)]
  syntax Set ::= coupleClose(Cpl, Map, Set)           [function, total, symbol(coupleClose)]   // the coupling, symbols, sorts
               | coupleNext(Cpl, Map, Set, Set)       [function, total, symbol(coupleNext)]    // .., the sorts, with their partners
               | couplePart(Map, Map, List, Set)      [function, total, symbol(couplePart)]    // attributes, symbols, collection sorts left, sorts
               | coupleOne(KoreSort, Set, Set)        [function, total, symbol(coupleOne)]     // a collection sort, its element sorts, sorts
               | collArgs(Map, Map, KoreSort)         [function, total, symbol(collArgs)]      // attributes, symbols, a collection sort
               | collArgsAt(Map, KItem)               [function, total, symbol(collArgsAt)]    // symbols, the sort's attribute entry
               | collArgsBy(Map, ElemOf)              [function, total, symbol(collArgsBy)]
               | collArgsDecl(KItem)                  [function, total, symbol(collArgsDecl)]  // the element symbol's entry
               | collArgsList(List)                   [function, total, symbol(collArgsList)]
  syntax List ::= collSortsIn(Map, List)              [function, total, symbol(collSortsIn)]   // attributes, the names with attributes
                | cplSortsOf(Map)                     [function, total, symbol(cplSortsOf)]    // attributes: collSortsIn over attrIds, kept at cplSortsKey (cplCx)
                | cplSortsBy(KItem, Map)              [function, total, symbol(cplSortsBy)]    // At's cplSortsKey entry (cplSortsKey itself at none), At
  syntax KItem ::= "cplSortsKey" [symbol(cplSortsKey)]
  syntax Bool ::= unreadBearsOn(List, Map, Rel)         [function, total, symbol(unreadBearsOn)]
  syntax KItem ::= "cplKey" [symbol(cplKey)]
  syntax Ctx ::= cplCx(Ctx) [function, total, symbol(cplCx)]
  syntax List ::= cplGroups(Facts, List)             [function, total, symbol(cplGroups)]    // the facts, the symbols left (symIds)
                | cplGroupOf(Facts, KoreSymbolId, KItem) [function, total, symbol(cplGroupOf)]   // the facts, F, F's entry in the symbols
                | cplGroupsIn(Map)                   [function, total, symbol(cplGroupsIn)]  // attributes
  syntax Set ::= injCouple(List, Set)                [function, total, symbol(injCouple)]    // the groups, the sorts
  syntax Bool ::= injEvery(Set, Set) [function, total, symbol(injEvery)]
  syntax Bool ::= unreadBears(List, Map, Set, Set) [function, total, symbol(unreadBears)]   // the unread sentences, the symbols, L's and T's symbols, their sorts
                | sortsTouch(Bool, Set, Set)         [function, total, symbol(sortsTouch)]   // the sentence writes a sort variable, its factSorts, the closure's sorts
  syntax Set ::= declSorts(Map, KorePattern)        [function, total, symbol(declSorts)]
               | factSorts(Map, KorePattern)        [function, total, symbol(factSorts)]   // symbols, a term
               | factSortsAll(Map, List)            [function, total, symbol(factSortsAll)]
               | termSortVars(KorePattern)          [function, total, symbol(termSortVars)]
               | termSortVarsHere(KorePattern)      [function, total, symbol(termSortVarsHere)]
               | termSortVarsAll(List)              [function, total, symbol(termSortVarsAll)]
  syntax Set ::= declSortsOf(KItem) [function, total, symbol(declSortsOf)]
  syntax List ::= njKeep(List, List, Facts, Rel)              [function, total, symbol(njKeep)]   // the gate's sentences, all of them, the facts, the element closure
  syntax Rel ::= elemClose(List, Map, Cpl, Rel)               [function, total, symbol(elemClose)]
               | elemPass(List, Map, Cpl, Rel, List, Bool)    [function, total, symbol(elemPass)]
  syntax Set ::= elemSorts(Map, KorePattern)                  [function, total, symbol(elemSorts)]
               | elemFactSorts(Map, KorePattern)              [function, total, symbol(elemFactSorts)]
               | elemFactSortsAll(Map, List)                  [function, total, symbol(elemFactSortsAll)]
               | noVarSorts(List)                             [function, total, symbol(noVarSorts)]
  syntax Bool ::= elemMeets(SenInfo, Set, Set)                [function, total, symbol(elemMeets)]   // a sentence's senInfo, the closure's symbols, its sorts
                | njAt(KorePattern)                           [function, total, symbol(njAt)]
                | njDisjs(KoreSort, KorePatterns)             [function, total, symbol(njDisjs)]
                | njDisj(KoreSort, KorePattern, Set)          [function, total, symbol(njDisj)]
                | njArgs(KorePatterns, Set)                   [function, total, symbol(njArgs)]
                | njBase(Facts, KorePattern)                  [function, total, symbol(njBase)]
                | njOnlyGens(Facts, KorePattern)              [function, total, symbol(njOnlyGens)]
                | njNoOther(Map, Map, KoreSort, Set, List)    [function, total, symbol(njNoOther)]
                | njNoOtherDecl(Map, Map, KoreSort, Set, KoreSymbolId, KItem, List) [function, total, symbol(njNoOtherDecl)]   // .., D, D's entry, the keys left
                | njBaseIn(Facts, KoreSort, KorePatterns)     [function, total, symbol(njBaseIn)]
                | njBaseOne(Facts, KoreSort, KorePattern)     [function, total, symbol(njBaseOne)]   // .., S, the disjunct
                | njArgsIn(KoreSort, KorePatterns)            [function, total, symbol(njArgsIn)]   // S, the generator's arguments
  syntax Bool ::= njReadsAt(Set, Map, Map, KorePattern, List)   [function, total, symbol(njReadsAt)]   // the facts' first Set (equatedSym items), attributes, symbols, the sentence, the List
                | njReadForms(Set, Map, Map, KoreSort, List) [function, total, symbol(njReadForms)]
                | njReadBy(Bool, Set, Map, Map, KoreSort, KorePattern) [function, total, symbol(njReadBy)]   // njAtS at S, the facts' first Set, attributes, symbols, S, the sentence
                | njCollFree(Map, Map, KoreSort, KorePattern)   [function, total, symbol(njCollFree)]   // attributes, symbols, S, the sentence
                | njInjIntoA(Map, KoreSort, KorePattern) [function, total, symbol(njInjIntoA)]
                | njFormOk(KorePattern)               [function, total, symbol(njFormOk)]
                | njOneValInst(Set, Map, KoreSort, KorePattern) [function, total, symbol(njOneValInst)]   // the facts' first Set, symbols, S, the sentence
                | njOneValAt(Set, Map, KoreSort, KoreSort, KoreSymbolId, KoreSorts, KorePatterns) [function, total, symbol(njOneValAt)]   // .., S, the witness's sort, the symbol, its sort arguments and arguments
                | njOneValDecl(Set, KoreSort, KoreSort, KoreSymbolId, KoreSorts, KorePatterns, KItem) [function, total, symbol(njOneValDecl)]   // .., the symbol's entry
                | njOneWayOk(Set, KorePattern)        [function, total, symbol(njOneWayOk)]
                | njOneWayFree(Set, KoreSymbolId)     [function, total, symbol(njOneWayFree)]
                | njInjIntoAll(Map, KoreSort, List) [function, total, symbol(njInjIntoAll)]
                | njInjAt(KoreSort, KItem, KoreSorts) [function, total, symbol(njInjAt)]   // S, F's entry, its sort arguments
  syntax Bool ::= njWitAt(Bool, Map, Map, KoreSort, KorePattern) [function, total, symbol(njWitAt)] // at S or at a collection over S (njAtS orBool njCollAt), attributes, symbols, S, the sentence
                | njWit(Map, Map, KoreSort, KorePattern)      [function, total, symbol(njWit)]
                | njWitTop(Map, Map, List, KorePattern)       [function, total, symbol(njWitTop)]   // .., the restricted sorts, the sentence
                | wtResT(Map, Map, List, KoreSort)            [function, total, symbol(wtResT)]     // .., the restricted sorts, a sort
  syntax Int ::= wtCl(Map, Map, List, KorePattern)           [function, total, symbol(wtCl)]
               | wtClMin(Map, Map, List, List)               [function, total, symbol(wtClMin)]
               | wtClMax(Map, Map, List, List)               [function, total, symbol(wtClMax)]
               | wtUp(Map, Map, List, KoreSort, Int)         [function, total, symbol(wtUp)]
               | wtClH(Int)                                  [function, total, symbol(wtClH)]
               | wtClPred(Int)                               [function, total, symbol(wtClPred)]
               | wtClAnd(Int, Int)                           [function, total, symbol(wtClAnd)]
               | wtClBind(Bool, Map, Map, List, KoreSort, Int) [function, total, symbol(wtClBind)]
  syntax Bool ::= wtDvGen(Map, KoreSort) [function, total, symbol(wtDvGen)]   // attributes, a sort: its domain values are generators
  syntax Bool ::= wtOnePoint(KoreId, KoreSort, KorePattern)    [function, total, symbol(wtOnePoint)]      // the bound variable, its sort, the body
                | wtOnePointAll(KoreId, KoreSort, List)       [function, total, symbol(wtOnePointAll)]   // .., an \and's operands
                | wtOnePointAt(KoreId, KoreSort, KorePattern) [function, total, symbol(wtOnePointAt)]    // .., one operand
  syntax Bool ::= njAtS(Map, KoreSort, KorePattern)         [function, total, symbol(njAtS)]   // symbols, S, the sentence
                | njVarAtHere(Map, KoreSort, KorePattern)   [function, total, symbol(njVarAtHere)]
                | njSortsMayBe(List, KoreSort)              [function, total, symbol(njSortsMayBe)]
                | njSortMayBe(KoreSort, KoreSort)           [function, total, symbol(njSortMayBe)]
                | njHeadMayBe(KoreSort, KoreSort)           [function, total, symbol(njHeadMayBe)]
                | njDeclMayBe(KItem, KoreSorts, KoreSort) [function, total, symbol(njDeclMayBe)]   // the declaration, the sort arguments, S
                | njVarAtDecl(KItem, KoreSorts, KoreSort) [function, total, symbol(njVarAtDecl)]   // the symbol's entry, the sort arguments, S
                | njInstMayBe(Inst, List, KoreSort, KoreSorts) [function, total, symbol(njInstMayBe)]
                | njAtWalk(Map, KoreSort, Bool, KorePattern)   [function, total, symbol(njAtWalk)]      // symbols, S, S has no sort variable, a subpattern
                | njAtWalkAll(Map, KoreSort, Bool, List)       [function, total, symbol(njAtWalkAll)]
                | njAtHere(Map, KoreSort, Bool, KorePattern)   [function, total, symbol(njAtHere)]
  syntax Set ::= njInjTargets(KItem, KoreSorts) [function, total, symbol(njInjTargets)]
               | njTarget(KoreSort)             [function, total, symbol(njTarget)]
  syntax Bool ::= njTargetsSort(Set, KoreSort)  [function, total, symbol(njTargetsSort)]
  syntax Bool ::= njGrounded(Facts, KorePattern, List, Rel)     [function, total, symbol(njGrounded)]   // facts, the sentence, the gate's List, the closure
                | njBaseG(Facts, KoreSort, KorePatterns, Set, Set) [function, total, symbol(njBaseG)]   // .., S, the disjuncts, the cut sorts, the grounded ones
                | njArgsG(KorePattern, Set, Set)                [function, total, symbol(njArgsG)]       // a disjunct, ..
                | njArgsGAll(KorePatterns, Set, Set)            [function, total, symbol(njArgsGAll)]
  syntax Set ::= njCutSorts(List, Map, Set, Set)                [function, total, symbol(njCutSorts)]    // the List, attributes, the closure's symbols, its sorts
               | njCutOf(Map, Set)                              [function, total, symbol(njCutOf)]
               | njGround(Facts, List, Set, Set)                [function, total, symbol(njGround)]      // facts, the List, the cut sorts, the grounded ones
               | njGroundNext(Facts, List, Set, Set, Set)       [function, total, symbol(njGroundNext)]
               | njGroundStep(Facts, List, Set, Set)            [function, total, symbol(njGroundStep)]
  syntax Set ::= njSortOf(KorePattern) [function, total, symbol(njSortOf)]
  syntax Bool ::= njMcClosed(Facts, KorePattern)                    [function, total, symbol(njMcClosed)]
                | njMcBase(Facts, KoreSort, KorePatterns)           [function, total, symbol(njMcBase)]       // .., S, the disjuncts
                | njMcFixed(Map, KorePattern)                       [function, total, symbol(njMcFixed)]      // attributes, a disjunct
                | njMcFixedArgs(Map, KorePatterns)                  [function, total, symbol(njMcFixedArgs)]
                | njMcFixedSort(Map, KoreSort)                      [function, total, symbol(njMcFixedSort)]
                | njMcBelow(Set, KoreSort, Set, List, List)         [function, total, symbol(njMcBelow)]      // the facts' first Set, S, the generators, the lower sorts, the injections
                | njMcLows(Set, KoreSort, Set, List, List)          [function, total, symbol(njMcLows)]
                | njMcLowInjs(KoreSort, KoreSort, Set, List)        [function, total, symbol(njMcLowInjs)]    // X, S, the generators, the injections
                | njMcNoOther(Map, Map, KoreSort, Set, List)        [function, total, symbol(njMcNoOther)]
                | njMcNoOtherDecl(Map, Map, KoreSort, Set, KoreSymbolId, KItem, List) [function, total, symbol(njMcNoOtherDecl)]
                | njMcReads(Set, Map, Map, KorePattern, List)       [function, total, symbol(njMcReads)]      // the facts' first Set, attributes, symbols, the sentence, the List
                | njMcForms(Set, Map, Map, KoreSort, Set, List)     [function, total, symbol(njMcForms)]      // .., S, the generators, the List
                | njMcReadBy(Bool, Set, Map, Map, KoreSort, Set, KorePattern) [function, total, symbol(njMcReadBy)]
                | njMcOneValGen(KoreSort, Set, KorePattern)         [function, total, symbol(njMcOneValGen)]  // S, the generators, the sentence
                | njMcInjInto(Map, KoreSort, Set, KorePattern)      [function, total, symbol(njMcInjInto)]    // symbols, S, the generators, a pattern
                | njMcInjAll(Map, KoreSort, Set, List)              [function, total, symbol(njMcInjAll)]
  syntax CcVerdict ::= "ccMerged" [symbol(ccMerged)] | "ccOpen" [symbol(ccOpen)] | "ccOff" [symbol(ccOff)]
  syntax CcSen ::= ccEqn(KorePattern, KorePattern) [symbol(ccEqn)]
                 | "ccFact" [symbol(ccFact)]
                 | "ccBad"  [symbol(ccBad)]
  syntax CcScan ::= ccScan(Bool, List) [symbol(ccScan)]   // every sentence meeting the set of the three kinds, the equations
                  | ccScanU(List) [symbol(ccScanU)]       // every read one of the three kinds, the equations; an unread one meets the set (OWEDFIX A1)
  syntax CcSen ::= ccSenOf(Facts, KorePattern)            [function, total, symbol(ccSenOf)]
                 | ccEqnOf(KorePattern, KorePattern)      [function, total, symbol(ccEqnOf)]
  syntax CcScan ::= ccScanRel(Facts, Map, List, Map, Rel)      [function, total, symbol(ccScanRel)]   // the facts, the equation axioms Ex, ..
                  | ccScanOf(Facts, Map, List, Map, Set, Set)  [function, total, symbol(ccScanOf)]
                  | ccScanAdd(CcSen, CcScan)              [function, total, symbol(ccScanAdd)]
                  | ccScanUn(CcScan)                      [function, total, symbol(ccScanUn)]
  syntax CcVerdict ::= ccVerdict(Ctx, KorePattern, KorePattern)                 [function, total, symbol(ccVerdict)]
                     | ccVerdictAt(Ctx, Ctx, KorePattern, KorePattern)          [function, total, symbol(ccVerdictAt)]   // the context, ccCx of it, L, T
                     | ccVerdictRel(Ctx, Ctx, Rel, KorePattern, KorePattern)    [function, total, symbol(ccVerdictRel)]  // .., the closure of ccCx's sentences
                     | ccVerdictBy(Facts, CcScan, KorePattern, KorePattern)     [function, total, symbol(ccVerdictBy)]
                     | ccUnreadOff(CcVerdict)                                   [function, total, symbol(ccUnreadOff)]
                     | ccJudge(Facts, Map, List, KorePattern, KorePattern)      [function, total, symbol(ccJudge)]
                     | ccJudgeBy(Bool, Bool, Facts, Map, List, KorePattern, KorePattern) [function, total, symbol(ccJudgeBy)]
  syntax Bool ::= ccGround(KorePattern)                   [function, total, symbol(ccGround)]
                | ccGroundAll(KorePatterns)               [function, total, symbol(ccGroundAll)]
                | ccSymsOk(Facts, List)                   [function, total, symbol(ccSymsOk)]
                | ccSymOk(Facts, KoreSymbolId)            [function, total, symbol(ccSymOk)]
                | ccDeclOk(Facts, KoreSymbolId, KItem)  [function, total, symbol(ccDeclOk)]
                | ccArgsSame(Map, KorePatterns, KorePatterns) [function, total, symbol(ccArgsSame)]
                | ccClash(Facts, Map, List, List)         [function, total, symbol(ccClash)]
                | ccClashOne(Facts, Map, KorePattern, List) [function, total, symbol(ccClashOne)]
                | ccClashPair(Facts, Map, KorePattern, KorePattern) [function, total, symbol(ccClashPair)]
  syntax List ::= ccSensOf(List)                          [function, total, symbol(ccSensOf)]
                | ccSubs(KorePattern)                     [function, total, symbol(ccSubs)]
                | ccSubsAll(KorePatterns)                 [function, total, symbol(ccSubsAll)]
                | ccEqSubs(List)                          [function, total, symbol(ccEqSubs)]
  syntax Ctx ::= ccCx(Ctx)                                [function, total, symbol(ccCx)]
  syntax KorePattern ::= ccRep(Map, KorePattern)          [function, total, symbol(ccRep)]
  syntax Map ::= ccPut(Map, KorePattern, KorePattern)     [function, total, symbol(ccPut)]
               | ccInit(List)                             [function, total, symbol(ccInit)]
               | ccUnion(Map, List, KorePattern, KorePattern) [function, total, symbol(ccUnion)]
               | ccRen(Map, List, KorePattern, KorePattern)   [function, total, symbol(ccRen)]
               | ccRenAt(Map, KorePattern, KorePattern, KorePattern) [function, total, symbol(ccRenAt)]
               | ccEqs(Map, List, List)                   [function, total, symbol(ccEqs)]
               | ccClose(Map, List)                       [function, total, symbol(ccClose)]
               | ccCloseBy(Map, Map, List)                [function, total, symbol(ccCloseBy)]
               | ccCong(Map, List, List)                  [function, total, symbol(ccCong)]
               | ccCongOne(Map, KorePattern, List, List)  [function, total, symbol(ccCongOne)]
               | ccCongPair(Map, KorePattern, KorePattern, List) [function, total, symbol(ccCongPair)]
  syntax CcSen ::= ccSenRanked(Map, KorePattern, CcSen)                          [function, total, symbol(ccSenRanked)]   // Ex, the sentence, its written reading
                 | ccRestr(EqRestr, CcSen)                                       [function, total, symbol(ccRestr)]
  syntax EqRestr ::= ccRestrOf(List, List, KorePatterns, KorePattern, EqRestr)  [function, total, symbol(ccRestrOf)]   // to search, f's equation axioms, T1..Tn, Q, so far
  syntax Bool ::= ccTopPrem(KorePattern) [function, total, symbol(ccTopPrem)]
  syntax Bool ::= gatePass(Ctx, KorePattern, KorePattern)             [function, total, symbol(gatePass)]
                | gatePassBy(Bool, Ctx, KorePattern, KorePattern)     [function, total, symbol(gatePassBy)]
                | gateBears(Ctx, Rel, KorePattern, KorePattern)       [function, total, symbol(gateBears)]   // the context, the closure, L, T
  syntax KorePattern ::= oneValFirst(KorePattern)            [function, total, symbol(oneValFirst)]   // a read sentence; a one-value sentence with its bound variable first
  syntax Bool ::= hookBears(Ctx, Rel, KorePattern, KorePattern)   [function, total, symbol(hookBears)]   // the context, the closure, L, T
                | hookReadOpen(Map, Map, List, Rel, Set)     [function, total, symbol(hookReadOpen)]  // attributes, symbols, cxSens, the closure, (b')'s P
                | hookOneValue(KorePattern)                  [function, total, symbol(hookOneValue)]
                | hookOpen(Map, Map, KorePattern)            [function, total, symbol(hookOpen)]    // attributes, symbols, a pattern
                | hookOpenL(Map, Map, List)                  [function, total, symbol(hookOpenL)]
                | hookValArgs(Map, Map, List, Bool)          [function, total, symbol(hookValArgs)]  // .., the arguments, a variable taken as a value
                | hookVal(Map, Map, KorePattern, Bool)       [function, total, symbol(hookVal)]
                | hookCollOwn(Map, Map, KoreSymbolId)        [function, total, symbol(hookCollOwn)]
                | hookSortAt(Map, KoreSort)                  [function, total, symbol(hookSortAt)]
  syntax Set ::= ovlEqSet(Ctx, List, List, KorePattern, KorePattern) [function, total, symbol(ovlEqSet)]   // the context, to read, cxSens, L, T
  syntax Bool ::= ovlEqFree(Ctx, InvHit, KorePattern, KorePattern, List, KorePattern, KorePattern) [function, total, symbol(ovlEqFree)]   // .., the record, the axiom's sides, cxSens, L, T
                | ovlEqOnly(Map, List, KoreSymbolId, KoreSymbolId, KoreSymbolId, KoreSort, KoreSort) [function, total, symbol(ovlEqOnly)]
                | ovlEqKept(Map, KorePattern, Set, KoreSymbolId, KoreSymbolId, KoreSymbolId, KoreSort, KoreSort) [function, total, symbol(ovlEqKept)]
                | ovlEqAxiom(Map, KorePattern, KoreSymbolId, KoreSymbolId, KoreSymbolId, KoreSort, KoreSort) [function, total, symbol(ovlEqAxiom)]   // an instance of the overload axiom of Q, P, inj{S1, S2}
                | ovlEqOf(KorePattern, Set)                 [function, total, symbol(ovlEqOf)]   // an equation axiom of a symbol of the Set
                | ovlFaced(Map, KorePattern, KorePattern, KoreSymbolId, KoreSymbolId, KoreSort, KoreSort) [function, total, symbol(ovlFaced)]
                | ovlFaceArg(KorePattern, KoreSymbolId, KoreSymbolId) [function, total, symbol(ovlFaceArg)]   // a, Q, inj
                | ovlNone(KorePattern, KoreSymbolId, KoreSymbolId) [function, total, symbol(ovlNone)]   // applies neither Q nor inj
  syntax Int ::= ovlFace(Map, KorePattern, KorePattern, KoreSymbolId, KoreSymbolId, KoreSort, KoreSort) [function, total, symbol(ovlFace)]   // L's and T's subterms, ..: the faces, -1 off the shape
               | ovlFaceAll(Map, KorePatterns, KorePatterns, KoreSymbolId, KoreSymbolId, KoreSort, KoreSort) [function, total, symbol(ovlFaceAll)]
               | ovlFaceAdd(Int, Int)                        [function, total, symbol(ovlFaceAdd)]
  syntax List ::= ovlVarOccs(KorePattern)                    [function, total, symbol(ovlVarOccs)]   // the variables, each occurrence
                | ovlVarOccsAll(List)                        [function, total, symbol(ovlVarOccsAll)]
  syntax KItem ::= ovlEqP(KorePattern) [function, total, symbol(ovlEqP)]   // P of the right side inj(P(K))
  syntax Match ::= ccMatch(Ctx, KorePattern, KorePattern, Match)           [function, total, symbol(ccMatch)]
                 | ccMatchBy(CcVerdict, Facts, KorePattern, KorePattern, Match) [function, total, symbol(ccMatchBy)]
  syntax Set ::= njGens(KorePatterns)                         [function, total, symbol(njGens)]
               | njGenOf(KorePattern)                         [function, total, symbol(njGenOf)]
  syntax Bool ::= njStepInjFree(Map, Map, KoreSort, Set) [function, total, symbol(njStepInjFree)]   // attributes, symbols, S, the generators
  syntax KItem ::= "stepTermsKey" [symbol(stepTermsKey)]
  syntax Ctx ::= stepTermsCx(Ctx, List, KorePattern) [function, total, symbol(stepTermsCx)]   // the context, the axioms of the scope (Held items), the start
  syntax List ::= stepTermsOf(List) [function, total, symbol(stepTermsOf)]
                | stepTermsIn(Map)  [function, total, symbol(stepTermsIn)]
  syntax Bool ::= njCollOver(Map, Map, KoreSort, KoreSort)     [function, total, symbol(njCollOver)]     // attributes, symbols, S, a symbol's result sort
                | njCollOverAt(Map, Map, KoreSort, KItem)      [function, total, symbol(njCollOverAt)]   // .., the sort's attribute entry
                | njCollElem(Map, Map, KoreSort, ElemOf)       [function, total, symbol(njCollElem)]     // .., the collection's element symbol
                | njCollElemDecl(Map, KoreSort, KItem)         [function, total, symbol(njCollElemDecl)] // attributes, S, the element symbol's entry
                | njCollArgs(Map, KoreSort, List)              [function, total, symbol(njCollArgs)]     // attributes, S, the element's argument sorts
                | njCollSortHooked(Map, KoreSort)              [function, total, symbol(njCollSortHooked)]
                | njCollHooked(Map, KoreId)                    [function, total, symbol(njCollHooked)]
                | njCollHook(String)                           [function, total, symbol(njCollHook)]     // a hook string
                | njCollOwn(Map, KoreSymbolId, KoreSort)       [function, total, symbol(njCollOwn)]      // attributes, the symbol, its result sort
  syntax List ::= njDeclArgs(KItem)                          [function, total, symbol(njDeclArgs)]
  syntax Bool ::= njCollInj(Map, Map, KoreSort, KorePattern)   [function, total, symbol(njCollInj)]      // attributes, symbols, S, the sentence
                | njCollInjAll(Map, Map, KoreSort, List)       [function, total, symbol(njCollInjAll)]
                | njCollInjRes(Map, Map, KoreSort, KoreSort)   [function, total, symbol(njCollInjRes)]   // .., the instance's result
  syntax Bool ::= njCollAt(Map, Map, KoreSort, KorePattern)    [function, total, symbol(njCollAt)]      // attributes, symbols, S, the sentence
                | njCollAtAll(Map, Map, KoreSort, List)        [function, total, symbol(njCollAtAll)]
                | njCollIn(Map, Map, KoreSort, List)           [function, total, symbol(njCollIn)]      // .., sorts
  syntax List ::= njAppSorts(Map, KorePattern)                 [function, total, symbol(njAppSorts)]
  syntax List ::= njAppDeclSorts(KItem) [function, total, symbol(njAppDeclSorts)]
  syntax Set ::= njGenIn(KorePattern, Set)                     [function, total, symbol(njGenIn)]   // the disjunct, the variables its \exists prefix binds so far
  syntax Bool ::= njWhole(KorePatterns, Set, Set)              [function, total, symbol(njWhole)]   // the arguments, the variables bound, the names of the arguments before
  syntax KItem ::= njInst(KoreSymbolId, KoreSorts) [symbol(njInst)]   // a listed instance: the head, its sort arguments
  syntax Bool ::= njStated(Set, Map, Map, KoreSymbolId)     [function, total, symbol(njStated)]   // one-value facts, attributes, symbols, F
                | njOtherSort(KoreSort, KoreSort)          [function, total, symbol(njOtherSort)]   // S, an argument sort T
  syntax Bool ::= condKnown(CondSet, KoreSort, KorePattern, KorePattern) [function, total, symbol(condKnown)]
                | condHas(List, KorePattern)                    [function, total, symbol(condHas)]        // the conditions, one asked: held up to renaming
                | condHasAlpha(List, KorePattern)               [function, total, symbol(condHasAlpha)]
                | condSame(KorePattern, KorePattern)            [function, total, symbol(condSame)]       // one pattern up to a renaming of bound variables
                | condWalked(KorePattern)                       [function, total, symbol(condWalked)]     // built only of the constructs alphaApply renames under
                | condWalkedAll(KorePatterns)                   [function, total, symbol(condWalkedAll)]
                | condCutHas(KoreSort, List, KorePattern)       [function, total, symbol(condCutHas)]     // the sort, the cuts, a left side
                | condCutAlpha(KoreSort, List, KorePattern)     [function, total, symbol(condCutAlpha)]   // the sort, the cuts, the left side bound
  syntax Least ::= openNum(List, Least) [function, total, symbol(openNum)]
  syntax Split ::= reqSplitAt(Ctx, Map, List, Least, KorePattern)                [function, total, symbol(reqSplitAt)]
                 | reqSplitWhere(Ctx, Map, Req, Match, KorePattern)              [function, total, symbol(reqSplitWhere)]
                 | reqSplitBy(ReqEq, CondSort, Jd, CondSet)                      [function, total, symbol(reqSplitBy)]
  syntax Bool ::= condReqKnown(CondSet, KoreSort, KorePattern) [function, total, symbol(condReqKnown)]
  syntax CondSort ::= stateSort(Map, KorePattern) [function, total, symbol(stateSort)]
                    | condDeclSort(KItem)       [function, total, symbol(condDeclSort)]
  syntax RunEnd ::= lastMeet(Ctx, List, Map, KorePattern, List, Set, Set, Answer) [function, total, symbol(lastMeet)]
                  | frameStep(Ctx, CondSort, KorePattern, List, Answer) [function, total, symbol(frameStep)]
                  | frameRule(Ctx, KoreSort, KorePattern, KorePattern, KorePattern, List, Answer) [function, total, symbol(frameRule)]
                  | frameEnds(Ctx, KoreSort, KorePattern, KorePattern, KorePattern, KorePattern, List, Match, Answer) [function, total, symbol(frameEnds)]
  syntax RunEnd ::= singletonStep(Ctx, CondSort, List, RunEnd) [function, total, symbol(singletonStep)]
  syntax Bool ::= singletonAxiom(KoreSort, List) [function, total, symbol(singletonAxiom)]
  syntax RunEnd ::= lastImage(Ctx, List, Map, KorePattern, List, Set, Set, Answer) [function, total, symbol(lastImage)]
  syntax Bool ::= onlySource(Map, KorePattern, Set) [function, total, symbol(onlySource)]
  syntax RunEnd ::= singleFinalEnd(KorePattern) [function, total, symbol(singleFinalEnd)]
  syntax List ::= otherVars(List, KorePattern) [function, total, symbol(otherVars)]
  syntax Bool ::= frameHit(Match) [function, total, symbol(frameHit)]
                | nonemptyLists(Ctx, KorePattern, KorePattern) [function, total, symbol(nonemptyLists)]
  syntax RunEnd ::= emptyFrame(Ctx, KoreSort, KorePattern, KorePattern, KorePattern, KorePattern, KorePattern, ElemOf, Answer) [function, total, symbol(emptyFrame)]
                  | framePair(KorePattern, KorePattern) [function, total, symbol(framePair)]
  syntax Split ::= injEnd(Split, Answer, Ctx, List, Map, KorePattern) [function, total, symbol(injEnd)]
                 | injEndAt(CondSort, KorePattern, KorePattern) [function, total, symbol(injEndAt)]
                 | injFinals(KoreSort, KorePattern, KorePattern) [symbol(injFinals)]
  syntax CState ::= condCut(CondSet, KoreSort, KorePattern, KorePattern, Answer)  [function, total, symbol(condCut)]
                  | condTake(CondSet, KoreSort, KorePattern, KorePattern, Answer) [function, total, symbol(condTake)]
  syntax CState ::= condUnder(CondSet, KoreSort, KorePattern, KorePattern, Answer) [function, total, symbol(condUnder)]
  syntax Param ::= "pEqProbe" [symbol(pEqProbe)]   // the right side evaluated once more to name the undecided premise (evCondOn)
  syntax Split ::= splitEq(List, KoreSort) [symbol(splitEq)]   // the premise's equalities at the end's sort, the end's sort
  syntax KItem ::= eqCondAt(Split, Ctx, List, Map, KorePattern, List, Set, Set, List) [symbol(eqCondAt)]
  syntax Split ::= eqCondOf(Ctx, Map, KorePattern, StepEv)   [function, total, symbol(eqCondOf)]
                 | eqCondBy(CondSort, CondSet, KorePattern, List) [function, total, symbol(eqCondBy)]
  syntax Split ::= productEnd(Split, Ctx, List, Map, KorePattern) [function, total, symbol(productEnd)]
                 | productFinal(KorePattern) [symbol(productFinal)]
  syntax Bool ::= boolProduct(Ctx, KoreSymbolId, KorePattern) [function, total, symbol(boolProduct)]
                | boolCovered(Ctx, KorePattern) [function, total, symbol(boolCovered)]
                | boolEquations(Ctx, KorePattern, List) [function, total, symbol(boolEquations)]
  syntax BoolTest ::= tested(KorePattern, DvLit) [symbol(tested)]
                    | "noTest" [symbol(noTest)]
                    | boolTest(Map, Map, KorePattern) [function, total, symbol(boolTest)]
  syntax Bool ::= exhaustiveTests(Ctx, BoolTest, BoolTest) [function, total, symbol(exhaustiveTests)]
                | literalArgs(Map, KorePatterns) [function, total, symbol(literalArgs)]
  syntax CState ::= condUnderAll(CondSet, KoreSort, List, KorePattern, Answer) [function, total, symbol(condUnderAll)]
  syntax List ::= condAddAll(List, List)      [function, total, symbol(condAddAll)]
                | condPremAt(KoreSort, List)  [function, total, symbol(condPremAt)]
  syntax Bool ::= premHoldsIn(CondSet, List)           [function, total, symbol(premHoldsIn)]
                | premFailsIn(CondSet, KoreSort, List) [function, total, symbol(premFailsIn)]
                | listHasAll(List, List)               [function, total, symbol(listHasAll)]
  syntax RhsSplit ::= rhsSplit(List, KorePattern, KoreSort) [symbol(rhsSplit)]   // the \ceil's, the successor unmarked, the end's sort
                    | "rhsNot"                              [symbol(rhsNot)]
                    | "noRhsSplit"                          [symbol(noRhsSplit)]
                    | rhsSplitOf(Ctx, Map, KorePattern, List)                   [function, total, symbol(rhsSplitOf)]
                    | rhsSplitAt(CondSort, Ctx, Map, KorePattern, KorePattern, List) [function, total, symbol(rhsSplitAt)]
                    | rhsSplitBy(CondSet, KoreSort, KorePattern, List)          [function, total, symbol(rhsSplitBy)]
  syntax KItem ::= rhsUndefAt(RhsSplit, Ctx, List, Map, KorePattern, List, Int, List, Set, Set, List) [symbol(rhsUndefAt)]
  syntax List ::= rhsNew(Map, CondSet, KorePattern, List, List) [function, total, symbol(rhsNew)]
  syntax CondSet ::= condsWith(CondSet, KoreSort, List)    [function, total, symbol(condsWith)]
  syntax Bool ::= ceilHeld(Map, CondSet, KorePattern)       [function, total, symbol(ceilHeld)]
                | ceilIn(Map, List, KorePattern)            [function, total, symbol(ceilIn)]
  syntax List ::= condQueue(KoreSort, Answer, List) [function, total, symbol(condQueue)]
  syntax Set ::= condSeen(Map, Set, List) [function, total, symbol(condSeen)]
  syntax Param ::= pMeet(KoreSort, KorePattern, KorePattern) [symbol(pMeet)]   // the sort, the two terms
  syntax Bool ::= isMeetAsk(Param) [function, total, symbol(isMeetAsk)]
  syntax MeetFact ::= meetIs(KorePattern, Bool) [symbol(meetIs)]   // the \and of the pair, whether they meet
                    | "meetsHeld"                [symbol(meetsHeld)]   // the facts hold some meetIs
  syntax MeetPair ::= mpair(KoreSort, KorePattern, KorePattern) [symbol(mpair)]
                    | "noPair"   [symbol(noPair)]     // no pair is nameable
                    | "pairNone" [symbol(pairNone)]   // none met yet, below a shared head
                    | "pairMany" [symbol(pairMany)]   // two or more met below a shared head (UNSTG7)
  syntax Ask ::= ask(Param) [symbol(ask)]
               | "noAsk"    [symbol(noAsk)]
  syntax KorePattern ::= meetKey(KoreSort, KorePattern, KorePattern) [function, total, symbol(meetKey)]
  syntax MeetPair ::= meetPairOf(Facts, KorePattern, KorePattern)                              [function, total, symbol(meetPairOf)]
                    | meetArgs(Facts, KorePatterns, KorePatterns, MeetPair)                     [function, total, symbol(meetArgs)]
                    | meetArgBy(Facts, KorePatterns, KorePatterns, MeetPair, KorePattern, KorePattern, Match) [function, total, symbol(meetArgBy)]
                    | meetSorts(CondSort, CondSort, KorePattern, KorePattern)                  [function, total, symbol(meetSorts)]
  syntax Bool ::= isMpair(MeetPair) [function, total, symbol(isMpair)]
  syntax MeetPair ::= meetWhole(Facts, KorePattern, KorePattern, MeetPair) [function, total, symbol(meetWhole)]
  syntax Match ::= condMatch(Facts, KorePattern, KorePattern)            [function, total, symbol(condMatch)]
                 | condMatchBy(Facts, KorePattern, KorePattern, Match)   [function, total, symbol(condMatchBy)]
                 | meetRead(Facts, MeetPair, Match)                      [function, total, symbol(meetRead)]
  syntax Ask ::= meetAskOf(Facts, KorePattern, KorePattern) [function, total, symbol(meetAskOf)]
               | meetAskBy(Facts, MeetPair)                  [function, total, symbol(meetAskBy)]
  syntax Ctx ::= cxUnder(Ctx, Map)   [function, total, symbol(cxUnder)]
               | cxUnderBy(Ctx, Set) [function, total, symbol(cxUnderBy)]
  syntax Set ::= meetFacts(CondSet) [function, total, symbol(meetFacts)]
               | meetFactsIn(List)  [function, total, symbol(meetFactsIn)]
  syntax Split ::= meetSplit(Ctx, Map, KoreSort, KorePattern, KorePattern, KorePattern, CondSort) [function, total, symbol(meetSplit)]
  syntax KorePattern ::= condMeet(KoreSort, KorePattern, KorePattern) [function, total, symbol(condMeet)]
                       | condAnd(OrdKey, KoreSort, List)               [function, total, symbol(condAnd)]
                       | condAndOf(KoreSort, Ops, List)                [function, total, symbol(condAndOf)]
                       | condFinal(Set, Map, Map, CondSet, KorePattern) [function, total, symbol(condFinal)]
                       | canonState(Canon, KorePattern)                [function, total, symbol(canonState)]
  syntax KorePatterns ::= condPats(List) [function, total, symbol(condPats)]
  syntax List ::= condAdd(KorePattern, List)       [function, total, symbol(condAdd)]
                | condAddBy(Ops, KorePattern, List) [function, total, symbol(condAddBy)]
                | condNots(KoreSort, List)          [function, total, symbol(condNots)]
                | condSuccs(CondSet, List)          [function, total, symbol(condSuccs)]
  syntax KorePattern ::= condBound(KoreSort, KorePattern)       [function, total, symbol(condBound)]
                       | condBind(KoreSort, List, KorePattern)  [function, total, symbol(condBind)]
  syntax List ::= termVars(KorePattern, List)                   [function, total, symbol(termVars)]
                | termVarsAll(KorePatterns, List)               [function, total, symbol(termVarsAll)]
  syntax List ::= canonPreds(Map, Map, List, List) [function, total, symbol(canonPreds)]
  syntax KorePattern ::= canonPred(Map, Map, KorePattern) [function, total, symbol(canonPred)]
  syntax List ::= canonPredOps(Map, Map, KorePatterns) [function, total, symbol(canonPredOps)]
  syntax List ::= canonPredsBy(Map, Map, KorePattern, List, List) [function, total, symbol(canonPredsBy)]
  syntax List ::= condAbsorbed(Map, KorePattern, List) [function, total, symbol(condAbsorbed)]
  syntax KorePattern ::= condAlpha(Set, KorePattern)            [function, total, symbol(condAlpha)]
                       | condBody(Set, Map, Map, CondSet, KorePattern) [function, total, symbol(condBody)]
                       | alphaApply(Map, Map, KorePattern)      [function, total, symbol(alphaApply)]
  syntax KorePatterns ::= alphaApplyAll(Map, Map, KorePatterns) [function, total, symbol(alphaApplyAll)]
  syntax List ::= alphaBound(KorePattern, List)                 [function, total, symbol(alphaBound)]
                | alphaBoundAll(KorePatterns, List)             [function, total, symbol(alphaBoundAll)]
  syntax Map ::= alphaNames(List, Int, Map, Set)                [function, total, symbol(alphaNames)]
  syntax Set ::= freeNames(KorePattern, Set)          [function, total, symbol(freeNames)]
               | freeNamesAt(VarAt, KorePattern, Set) [function, total, symbol(freeNamesAt)]
               | freeNamesAll(List, Set)              [function, total, symbol(freeNamesAll)]
  syntax KoreId ::= alphaId(KItem, KoreId) [function, total, symbol(alphaId)]
  syntax List ::= condCuts(CondSet)    [function, total, symbol(condCuts)]
  syntax Answer ::= condTicket(CondSet) [function, total, symbol(condTicket)]
  syntax Bool ::= cutsGround(List) [function, total, symbol(cutsGround)]
  syntax CondSet ::= condCarry(CondSet, KorePattern) [function, total, symbol(condCarry)]
  syntax List ::= condCutPreds(KoreSort, List, KorePattern, List) [function, total, symbol(condCutPreds)]
  syntax Bool ::= dropStated(Ctx, Map, KorePattern, List) [function, total, symbol(dropStated)]
                | dropSorted(Ctx, List, List)             [function, total, symbol(dropSorted)]
                | residSortedAll(Map, List)               [function, total, symbol(residSortedAll)]
                | condSortKnown(CondSort)                    [function, total, symbol(condSortKnown)]
  syntax List ::= dropsAt(Map, List, KorePattern)         [function, total, symbol(dropsAt)]
                | dropSuccs(Ctx, List, CondSet, List)     [function, total, symbol(dropSuccs)]
                | dropCeils(Map, KoreSort, List, List)    [function, total, symbol(dropCeils)]
  syntax KorePattern ::= residCeil(CondSort, KoreSort, KorePattern) [function, total, symbol(residCeil)]
  syntax KItem ::= droppedAt(CondSort, Ctx, List, Map, KorePattern, List, List, Set, Set, List) [symbol(droppedAt)]
  syntax Bool ::= dropStatedBy(Why, Ctx, Map, KorePattern, List) [function, total, symbol(dropStatedBy)]
  syntax CondSort ::= residSort(Map, KorePattern)         [function, total, symbol(residSort)]
                    | residInstSort(KItem, KoreSorts)   [function, total, symbol(residInstSort)]
                    | instCondSort(Inst, KoreSort)        [function, total, symbol(instCondSort)]
  syntax KItem ::= markStepAt(Ctx, List, Map, KorePattern, StepEv, List, Int, List, Set, Set, List) [symbol(markStepAt)]   // .., the marked evaluation, the verdicts and the number it stepped at, ..
  syntax Bool ::= markStepGo(Ctx, Map, KorePattern, StepEv)   [function, total, symbol(markStepGo)]
                | markStated(Ctx, Map, KorePattern, List)     [function, total, symbol(markStated)]
  syntax List ::= succsOf(StepEv)                             [function, total, symbol(succsOf)]
  syntax Answer ::= shownEnd(Map, Map, Answer)              [function, total, symbol(shownEnd)]
                  | writerShown(Map, Map, List, Answer) [function, total, symbol(writerShown)]   // symbols, attributes, every symbol, the answer
  syntax Bool ::= paramWriter(Map, Map, KoreSymbolId, String) [function, total, symbol(paramWriter)]
                | paramWriterDecl(KItem, String)            [function, total, symbol(paramWriterDecl)]
  syntax RunEnd ::= wellFormedEnd(Names, SortOf, RunEnd) [function, total, symbol(wellFormedEnd)]
  syntax SortOf ::= runSortOf(Names, K)          [function, total, symbol(runSortOf)]
  syntax Bool ::= finalsFormed(Names, SortOf, List) [function, total, symbol(finalsFormed)]
                | checkFormed(Check)             [function, total, symbol(checkFormed)]
  syntax Check ::= checkRoot(Names, SortOf, KorePattern) [function, total, symbol(checkRoot)]
  syntax String ::= ticketIllFormedFinal()       [function, total, symbol(ticketIllFormedFinal)]

  // ================================================================ equations (KORE-K-EQUATIONS)
  syntax String ::= ticketEqS1()            [function, total, symbol(ticketEqS1)]
                  | ticketNoModel()         [function, total, symbol(ticketNoModel)]
                  | ticketCycle()           [function, total, symbol(ticketCycle)]
                  | ticketOffForm()         [function, total, symbol(ticketOffForm)]
                  | ticketSilent()          [function, total, symbol(ticketSilent)]
                  | ticketLinkUnwalked()    [function, total, symbol(ticketLinkUnwalked)]
                  | ticketEndsUndecided()   [function, total, symbol(ticketEndsUndecided)]
  syntax String ::= ticketOffSort() [function, total, symbol(ticketOffSort)]
  syntax String ::= eqOwiseBeside()      [function, total, symbol(eqOwiseBeside)]
                  | appliedBlocks()      [function, total, symbol(appliedBlocks)]
                  | writtenFactsNoDen()  [function, total, symbol(writtenFactsNoDen)]
  syntax EvRes ::= unnamedValue(KoreSymbolId, KorePatterns) [function, total, symbol(unnamedValue)]
  syntax ResDef ::= "resUnknown"      [symbol(resUnknown)]
                  | resDefined(List)  [symbol(resDefined)]
                  | "resUnnamed"      [symbol(resUnnamed)]
  syntax EvRes ::= residual(KoreSymbolId, KorePatterns, ResDef) [function, total, symbol(residual)]
  syntax Answer ::= silentAnswer() [function, total, symbol(silentAnswer)]
  syntax Answer ::= noModelAnswer() [function, total, symbol(noModelAnswer)]

  // ---------------------------------------------------------------- 6. equation axioms
  syntax EqAx ::= eqn(Int, KoreSymbolId, KorePatterns, KorePattern, KorePattern, List) [symbol(eqn)]
  syntax Map  ::= eqsOf(List, Int, Map, Map) [function, total, symbol(eqsOf)]   // stated, the next place, attributes, f |-> its eqn List
  syntax List ::= eqOriented(List, List, Map) [function, total, symbol(eqOriented)]   // stated, still to read; stated, whole; attributes
  syntax Bool ::= eqMirrorOk(List, Map, KoreSymbolId, KorePattern, List) [function, total, symbol(eqMirrorOk)]   // stated, attributes, f, the other operand, the axiom's attributes
                | eqUnordered(List, Map, KoreSymbolId, Num) [function, total, symbol(eqUnordered)]   // stated, attributes, f, the mirrored sentence's number
                | eqPlainNum(List, Num)                      [function, total, symbol(eqPlainNum)]   // an axiom's attributes, the number to meet
                | eqMirrorSide(Map, KorePattern)             [function, total, symbol(eqMirrorSide)]   // attributes, the other operand read through andTop
  syntax List ::= eqsAt(Map, KoreSymbolId)   [function, total, symbol(eqsAt)]
  syntax Map ::= equalitiesOf(List, Int, Map, Map, Map)                  [function, total, symbol(equalitiesOf)]   // stated, the next place, symbols, attributes, ..
               | bareEquality(Bool, Map, Int, KorePattern, KorePattern, List, KoreSort, Map) [function, total, symbol(bareEquality)]   // an overload equality of Q, attributes, the place, A, B, ..
               | addEquality(Map, Map, Int, KorePattern, KorePattern, KorePattern, List, KoreSort) [function, total, symbol(addEquality)]
  syntax Bool ::= leftAndTop(KorePattern) [function, total, symbol(leftAndTop)]
  syntax KorePattern ::= closedSen(KorePattern) [function, total, symbol(closedSen)]
  syntax Map ::= closedEquality(KorePattern, Map, Map, Int, List, Map) [function, total, symbol(closedEquality)]   // φ, symbols, attributes, the place, ..
  syntax KorePattern ::= impBody(KorePattern) [function, total, symbol(impBody)]
  syntax Map ::= impEquality(KorePattern, Map, Map, Int, KorePattern, List, KoreSort, Map) [function, total, symbol(impEquality)]   // the equality, symbols, attributes, the place, the premise, ..
  // A conclusion read as the equalities it states, each under its premise (CONJREAD, section 6).
  syntax ImpPart ::= impPart(KorePattern, KorePattern) [symbol(impPart)]   // the premise, the \equals
  syntax ImpParts ::= impParts(List) [symbol(impParts)]   // impPart items, in the order written
                    | "impNoParts" [symbol(impNoParts)]   // a conjunct that is no \equals
                    | impPartsOf(KoreSort, KorePattern, KorePattern) [function, total, symbol(impPartsOf)]   // R, the premise, the conclusion
                    | impPartsAll(KoreSort, KorePattern, List) [function, total, symbol(impPartsAll)]   // R, the premise, the conjuncts
                    | impPartsJoin(ImpParts, ImpParts) [function, total, symbol(impPartsJoin)]
  syntax Bool ::= impSplit(KoreSort, KorePattern, KorePattern) [function, total, symbol(impSplit)]   // R, the premise, the conclusion: read by its parts
                | impSplitForm(KorePattern) [function, total, symbol(impSplitForm)]   // the conclusion: an \implies, or an \and no one equality
                | impPartsOk(ImpParts) [function, total, symbol(impPartsOk)]
                | partsRead(ImpParts, Map, Map) [function, total, symbol(partsRead)]   // .., attributes, symbols
                | partsCtor(KoreSort, ImpParts, Map, Map) [function, total, symbol(partsCtor)]   // R, .., attributes, symbols
                | partsHook(KoreSort, ImpParts, Map, Map) [function, total, symbol(partsHook)]   // R, .., attributes, symbols
  syntax Int ::= partPlace(Int, Int) [function, total, symbol(partPlace)]   // the place of a part: the place it is a part at, the parts listed after it
               | placeCode(Int) [function, total, symbol(placeCode)]
               | placePair(Int, Int) [function, total, symbol(placePair)]
  syntax Map ::= partsEquality(ImpParts, Map, Map, Int, List, KoreSort, Map) [function, total, symbol(partsEquality)]   // .., symbols, attributes, the place, the axiom's attributes, R, ..
  // A bare \and of two or more closed equality forms, each read as the sentence it is (CONJREAD).
  syntax Bool ::= conjSens(List, Map, Map) [function, total, symbol(conjSens)]   // the conjuncts, attributes, symbols
                | conjSensAll(List, Map, Map) [function, total, symbol(conjSensAll)]
                | conjSen(KorePattern, Map, Map) [function, total, symbol(conjSen)]
                | conjRead(List, Map, Map) [function, total, symbol(conjRead)]   // the conjuncts, attributes, symbols
                | conjCtor(List, Map, Map) [function, total, symbol(conjCtor)]
                | conjHook(List, Map, Map) [function, total, symbol(conjHook)]
  syntax Map ::= conjEquality(List, Map, Map, Int, List, Map) [function, total, symbol(conjEquality)]   // the conjuncts, symbols, attributes, the place, ..
  syntax Map ::= ctorEquality(Map, Map, Map, Int, KorePattern, KorePattern, KorePattern, List) [function, total, symbol(ctorEquality)]   // equalities, symbols, attributes, the place, premise, A, B, ..
               | ctorHold(Map, Int, KorePattern, KorePattern, KorePattern, List)              [function, total, symbol(ctorHold)]
               | ctorHoldRep(RepSide, Map, Int, KorePattern, KorePattern, KorePattern, List) [function, total, symbol(ctorHoldRep)]
  // The canonical representative of a written equation between constructor terms (section 6).
  syntax RepSide ::= "repWritten" [symbol(repWritten)] | "repMirror" [symbol(repMirror)] | "repNone" [symbol(repNone)]
  syntax Bool ::= repCanon()                                  [function, total, symbol(repCanon)]
  // Which sides' arguments a constructor equation's premise binds (section 6, premSide).
  syntax PremSide ::= "premLeft" [symbol(premLeft)] | "premRight" [symbol(premRight)] | "premBoth" [symbol(premBoth)] | "premNeither" [symbol(premNeither)]
  syntax PremSide ::= premSide(Map, Map, KorePattern, KorePattern, KorePattern) [function, total, symbol(premSide)]   // symbols, attributes, the premise, A, B
                    | premSideBy(Bool, Bool)                                     [function, total, symbol(premSideBy)]   // A bound, B bound
  syntax Bool ::= premBinds(Map, Map, KorePattern, KorePattern)                  [function, total, symbol(premBinds)]    // symbols, attributes, the premise, a side
  syntax RepSide ::= repSide(Map, KorePattern, PremSide, KorePattern, KorePattern) [function, total, symbol(repSide)]   // attributes, the premise, the bound sides, A, B
                   | repBy(Bool, Bool, Int, Int)              [function, total, symbol(repBy)]
  syntax RepSide ::= repCover(Map, KorePattern, KorePattern, Set, Set) [function, total, symbol(repCover)]   // attributes, A, B, A's free variables, B's
                   | repCoverBy(Map, KorePattern, KorePattern, Bool, Bool) [function, total, symbol(repCoverBy)]   // attributes, A, B, B's variables among A's, A's among B's
  syntax Bool ::= ctorOnly(Map, KorePattern, Bool)            [function, total, symbol(ctorOnly)]      // attributes, the term, whether a variable passes
                | ctorOnlyAll(Map, KorePatterns, Bool)        [function, total, symbol(ctorOnlyAll)]
  syntax Int ::= patNodes(KorePattern)                        [function, total, symbol(patNodes)]
               | patNodesAll(KorePatterns)                    [function, total, symbol(patNodesAll)]
  syntax Bool ::= ctorEqRead()                                                    [function, total, symbol(ctorEqRead)]
                | ctorEqForm(Map, Map, KorePattern, KorePattern, KorePattern)     [function, total, symbol(ctorEqForm)]   // symbols, attributes, premise, A, B
                | ctorEqSide(Map, Map, KorePattern)                               [function, total, symbol(ctorEqSide)]
                | ctorPremise(KorePattern, KorePattern)                           [function, total, symbol(ctorPremise)]  // the premise, A
                | anyPremise(Map, Map, KorePattern, KorePattern)                  [function, total, symbol(anyPremise)]   // symbols, attributes, the premise, A
                | anyConjuncts(Map, Map, KorePattern, Set)                        [function, total, symbol(anyConjuncts)] // .., a conjunct, A's variable names
                | anyConjunctsAll(Map, Map, KorePatterns, Set)                    [function, total, symbol(anyConjunctsAll)]
                | anyInVar(Map, Map, KorePattern, KorePattern, Set)               [function, total, symbol(anyInVar)]     // .., an operand, the other, A's variable names
  syntax KorePattern ::= premVarFirst(KorePattern, KorePattern)                   [function, total, symbol(premVarFirst)] // the premise, A: the premise with A's argument variable first
  syntax KItem ::= "dvNamedKey" [symbol(dvNamedKey)]
  syntax Bool ::= dvCtorRead()                                  [function, total, symbol(dvCtorRead)]
                | dvNamedEq(Map, Map, KorePattern, KorePattern) [function, total, symbol(dvNamedEq)]   // attributes, symbols, A, B
                | dvEqHead(Map, Map, KoreSort, KoreString, KoreSymbolId) [function, total, symbol(dvEqHead)]   // attributes, symbols, S, L, c
                | dvOneLit(DvLit)                               [function, total, symbol(dvOneLit)]
  syntax Set ::= dvNamed(Map)                                   [function, total, symbol(dvNamed)]
               | dvEqPair(Map, Map, KorePattern, KorePattern)   [function, total, symbol(dvEqPair)]   // attributes, symbols, A, B
               | dvEqOf(Map, Map, KorePattern)                  [function, total, symbol(dvEqOf)]     // attributes, symbols, the sentence
               | dvEqSyms(List, Map, Map)                       [function, total, symbol(dvEqSyms)]   // stated, attributes, symbols
               | dvNamedOf(List, Map, Map)                      [function, total, symbol(dvNamedOf)]
               | dvNamedIn(List, Set, List, Map, Map, Set)      [function, total, symbol(dvNamedIn)]  // symbols to visit, candidates, stated, attributes, symbols, those attributes mention
               | dvNamedOne(Bool, KoreSymbolId, List, Map, Map, Set) [function, total, symbol(dvNamedOne)]
  syntax Int ::= dvMentions(List, Map, Map, KoreSymbolId)       [function, total, symbol(dvMentions)]
               | dvGoodEqs(List, Map, Map, KoreSymbolId)        [function, total, symbol(dvGoodEqs)]
  syntax KItem ::= "gr2Key" [symbol(gr2Key)]
  syntax KItem ::= injEqAt(KorePattern, KorePattern)  [symbol(injEqAt)]     // the sentence, T
                 | injEqSame(KorePattern)             [symbol(injEqSame)]   // the sentence
                 | nextImp(KorePattern, KorePattern)  [symbol(nextImp)]     // the sentence, Q
  syntax List ::= gr2Cands(List, List, Map, Map)                            [function, total, symbol(gr2Cands)]    // stated, rules, attributes, symbols
                | gr2CandsIn(List, List, List, Map, Map)                    [function, total, symbol(gr2CandsIn)]  // to visit, stated, rules, attributes, symbols
                | gr2Cand(KoreSortVars, KorePattern, List, List, List, Map, Map) [function, total, symbol(gr2Cand)]   // the sentence's sort variables, pattern and attributes, stated, rules, attributes, symbols
                | gr2EqBy(Bool, Bool, KorePattern, KorePattern, KorePattern, List, List, Map, Map) [function, total, symbol(gr2EqBy)]   // left an injection's, right one's, the sentence, its sides, ..
                | gr2InjEq(KorePattern, KorePattern, KorePattern, List, List, Map, Map) [function, total, symbol(gr2InjEq)]   // the sentence, inj{A, B}(T), U, ..
                | gr2InjItem(Bool, KorePattern, KorePattern)                [function, total, symbol(gr2InjItem)]
                | gr2NextBy(Bool, KorePattern, KorePattern)                 [function, total, symbol(gr2NextBy)]
                | gr2Of(Map)                                                [function, total, symbol(gr2Of)]
  syntax Set  ::= gr2Sens(List, Facts)                                      [function, total, symbol(gr2Sens)]
                | gr2Keep(Facts, KItem)                                     [function, total, symbol(gr2Keep)]
  syntax Bool ::= gr2Claim(List)                                            [function, total, symbol(gr2Claim)]
                | gr2IsInj(Map, KorePattern)                                [function, total, symbol(gr2IsInj)]      // attributes
                | gr2InjOnly(Map, Map, KoreSymbolId)                        [function, total, symbol(gr2InjOnly)]    // symbols, attributes
                | gr2Ground(KoreSort)                                       [function, total, symbol(gr2Ground)]
                | gr2GroundAll(KoreSorts)                                   [function, total, symbol(gr2GroundAll)]
                | gr2Term(KorePattern)                                      [function, total, symbol(gr2Term)]
                | gr2Terms(KorePatterns)                                    [function, total, symbol(gr2Terms)]
                | gr2InstIn(KorePattern, KoreSymbolId, KoreSorts)           [function, total, symbol(gr2InstIn)]
                | gr2InstInAll(List, KoreSymbolId, KoreSorts)               [function, total, symbol(gr2InstInAll)]
                | gr2RulesMention(List, KoreSymbolId, KoreSorts)            [function, total, symbol(gr2RulesMention)]
                | gr2Implied(Map, List, List, KoreSort, KorePattern, KorePattern) [function, total, symbol(gr2Implied)]   // attributes, to visit, rules, S, P, Q
                | gr2Least(List, Held, KoreSort, Int)                       [function, total, symbol(gr2Least)]      // rules, the rule, S, its number
  syntax Int  ::= gr2StatedMention(List, KoreSymbolId, KoreSorts)           [function, total, symbol(gr2StatedMention)]
                | gr2Num(Num)                                               [function, total, symbol(gr2Num)]
  syntax Set ::= symsIn(KorePattern)          [function, total, symbol(symsIn)]
               | symsInAll(List)              [function, total, symbol(symsInAll)]
  syntax Bool ::= readAxiom(KorePattern, Map, Map) [function, total, symbol(readAxiom)]   // the sentence, attributes, symbols
                | fnApp(KorePattern, Map)     [function, total, symbol(fnApp)]
  syntax Bool ::= impRead(KorePattern, KorePattern, Map, Map) [function, total, symbol(impRead)]   // the equality, the premise, attributes, symbols
  syntax Bool ::= closedRead(KorePattern, KorePattern, Map, Map) [function, total, symbol(closedRead)]   // φ, the sentence, attributes, symbols
  syntax Bool ::= eqDefines(KorePattern, Map) [function, total, symbol(eqDefines)]
  syntax Facts ::= noFacts() [function, total, symbol(noFacts)]
  syntax SenInfo ::= senInfo(Set, Set, Set, Bool, Bool) [symbol(senInfo)]   // symsIn(P), factSorts(Sy, P), elemFactSorts(Sy, P), termSortVars(P) =/=K .Set, ctorEqAx(P, As, At, Sy)
                   | senInfoOf(KorePattern, List, Map, Map) [function, total, symbol(senInfoOf)]   // the sentence, its attributes, attributes, symbols
  syntax UnreadSen ::= unreadSen(KoreSortVars, KorePattern, List, SenInfo) [symbol(unreadSen)]
  syntax SenCls ::= senCls(Set, List, List) [symbol(senCls)]   // cxUnread's symbols, the gate's unread sentences, its read ones
                  | senClass(List, Map, Map, Set) [function, total, symbol(senClass)]   // stated, attributes, symbols, those ovlInvRecord reads
                  | senRead(KoreSortVars, KorePattern, List, Bool, SenInfo, Map, Map, Set, SenCls) [function, total, symbol(senRead)]   // .., readAxiom, its info, ..
                  | senPut(KoreSortVars, KorePattern, List, Bool, Bool, SenInfo, SenCls) [function, total, symbol(senPut)]   // .., readAxiom, gate-read, its info, the rest's
  syntax Bool ::= gateRead(Bool, Bool, KorePattern, List, Map, Map) [function, total, symbol(gateRead)]   // readAxiom, ctorEqAx, the sentence, its attributes, attributes, symbols
                | ctorEqAx(KorePattern, List, Map, Map)            [function, total, symbol(ctorEqAx)]
                | ctorEqShape(KorePattern, Map, Map)               [function, total, symbol(ctorEqShape)]
  syntax Bool ::= hookEqAx(KorePattern, List, Map, Map)            [function, total, symbol(hookEqAx)]      // the sentence, its attributes, attributes, symbols
                | hookEqShape(KorePattern, Map, Map)               [function, total, symbol(hookEqShape)]
                | hookEqForm(Map, Map, KorePattern, KorePattern)   [function, total, symbol(hookEqForm)]    // attributes, symbols, the two sides
                | hookHead(KorePattern, Map)                       [function, total, symbol(hookHead)]
  syntax Ctx ::= freePremCx(Ctx, List, KorePattern)          [function, total, symbol(freePremCx)]   // the context, the axioms of the scope (Held items), the start
  syntax List ::= freePremSens(List, Facts, List, KorePattern) [function, total, symbol(freePremSens)]
  syntax Bool ::= freePrem(Facts, KorePattern, List, List, KorePattern) [function, total, symbol(freePrem)]   // facts, the sentence, its attributes, the axioms, the start
                | freePremBy(Facts, KoreSymbolId, KorePattern, KorePattern, List, KorePattern) [function, total, symbol(freePremBy)]
  syntax Int ::= heldApplying(List, KoreSymbolId)            [function, total, symbol(heldApplying)]
  syntax Bool ::= freePremOf(Facts, KorePattern, List, KorePattern) [function, total, symbol(freePremOf)]
  syntax Ctx ::= ectx(Facts, Map, Map, Set, List, Set) [symbol(ectx)]
  syntax Ctx ::= ctxOf(List, Map, Map, KoreSort) [function, total, symbol(ctxOf)]   // stated, attributes, symbols, start sort
               | ctxOfBy(List, List, Map, Map, KoreSort) [function, total, symbol(ctxOfBy)]   // stated, stated for the equation readers (eqOriented), attributes, symbols, start sort
               | ctxBy(List, Map, Map, Map, Map) [function, total, symbol(ctxBy)]   // stated, attributes, symbols, the equation axioms and the equalities as written
               | ctxWith(List, Map, Map, Map, Map, Map) [function, total, symbol(ctxWith)]   // the same, the kept equation axioms
               | ctxRead(List, Map, Map, Map, Map, Map, Facts) [function, total, symbol(ctxRead)]   // the same, the facts
               | ctxSens(List, Map, Map, Map, Map, Map, Facts, Set) [function, total, symbol(ctxSens)]   // the same, the sentences ovlInvRecord reads
  syntax KItem ::= "withdrawnIte" [symbol(withdrawnIte)]
  syntax List ::= iteLive(List, List, Map, Map) [function, total, symbol(iteLive)]
  syntax Bool ::= iteWithdrawn(KItem, List, Map, Map) [function, total, symbol(iteWithdrawn)]
                | iteEarlier(List, KorePattern, Num) [function, total, symbol(iteEarlier)]
                | iteLiteralArgs(Map, KorePatterns) [function, total, symbol(iteLiteralArgs)]
  syntax List ::= bareInstances(List, KoreSort, Map) [function, total, symbol(bareInstances)]
  syntax KorePattern ::= bareOperand(Map, KoreSortVars, KoreSort, KorePattern, KorePattern) [function, total, symbol(bareOperand)]
                       | bareBuilt(Exp, KorePattern) [function, total, symbol(bareBuilt)]
  syntax Map ::= bareSorts(KoreSortVars, KoreSort) [function, total, symbol(bareSorts)]
  syntax Ctx ::= ctxCls(Facts, Map, Map, SenCls) [function, total, symbol(ctxCls)]   // the facts, the equation axioms, the equalities, the classes
  syntax Facts ::= cxFa(Ctx) [function, total, symbol(cxFa)]
  syntax Map   ::= cxAt(Ctx) [function, total, symbol(cxAt)]
                 | cxSy(Ctx) [function, total, symbol(cxSy)]
  syntax Map   ::= cxEx(Ctx)                       [function, total, symbol(cxEx)]   // the equation axioms as written (eqsOf; eqAxKey)
  syntax List  ::= cxEqs(Ctx, KoreSymbolId)        [function, total, symbol(cxEqs)]
                 | cxEqualities(Ctx, KoreSymbolId) [function, total, symbol(cxEqualities)]
  syntax Bool  ::= cxUnread(Ctx, KoreSymbolId)     [function, total, symbol(cxUnread)]
  syntax List  ::= cxSens(Ctx)                     [function, total, symbol(cxSens)]
  syntax KItem ::= "eqAxKey" [symbol(eqAxKey)]
  syntax Facts ::= exFa(Facts, Map, Set) [function, total, symbol(exFa)]   // the facts, the equation axioms, the places eqsOf leaves out
  syntax KItem ::= "eqOffKey" [symbol(eqOffKey)]
  syntax Set ::= eqOffOf(List, Int, Map, Set) [function, total, symbol(eqOffOf)]   // stated, the next place, attributes, so far
               | cxEqOff(Ctx)                 [function, total, symbol(cxEqOff)]
  syntax Set ::= eqOffSet(KItem) [function, total, symbol(eqOffSet)]
  syntax Bool ::= fnSym(Map, Map, KoreSymbolId)          [function, total, symbol(fnSym)]
                | fnTerm(Map, Map, KorePattern, Bool)     [function, total, symbol(fnTerm)]   // variables allowed
                | fnTerms(Map, Map, KorePatterns, Bool)   [function, total, symbol(fnTerms)]
  syntax Num  ::= eqNum(EqAx)           [function, total, symbol(eqNum)]
  syntax Bool ::= anyEqNum(List, Num)   [function, total, symbol(anyEqNum)]
                | anyEqOpen(List)       [function, total, symbol(anyEqOpen)]
                | isNonExec(EqAx)       [function, total, symbol(isNonExec)]
  syntax Int ::= eqNumber(EqAx, Map) [function, total, symbol(eqNumber)]
  syntax Int ::= eqDecidedNum(Num) [function, total, symbol(eqDecidedNum)]
  syntax Bool ::= numOpen(EqAx) [function, total, symbol(numOpen)]
  syntax Bool ::= rankUnread(EqAx) [function, total, symbol(rankUnread)]
  syntax String ::= numEntryOf(List) [function, total, symbol(numEntryOf)]   // an equation's attributes
  syntax Param ::= numParam(EqAx) [function, total, symbol(numParam)]

  // ---------------------------------------------------------------- 7. evaluation
  syntax EvRes ::= vals(List)             [symbol(vals)]
                 | evStop(Answer)         [symbol(evStop)]
                 | "evNoModel"            [symbol(evNoModel)]
                 | evNoModelAt(Set)       [symbol(evNoModelAt)]
                 | evNeeds(Param, List)   [symbol(evNeeds)]
                 | "evNoMember"           [symbol(evNoMember)]
                 | evCondOn(List)         [symbol(evCondOn)]   // under pEqProbe only: an equation's premise left undecided, its equalities (ReqEq) instantiated (section 5b)
  syntax Bool ::= isValue(EvRes) [function, total, symbol(isValue)]
                | isNeeds(EvRes) [function, total, symbol(isNeeds)]
  syntax Int ::= sizeOfVals(EvRes) [function, total, symbol(sizeOfVals)]
  syntax Int ::= evRank(EvRes) [function, total, symbol(evRank)]
  syntax Bool ::= noModelByText(Set) [function, total, symbol(noModelByText)]
  syntax Set  ::= textAloneIds()     [function, total, symbol(textAloneIds)]
  syntax Bool ::= isUnsupported(Answer) [function, total, symbol(isUnsupported)]
  syntax EvRes ::= worseEv(EvRes, EvRes) [function, total, symbol(worseEv)]
  syntax Bool ::= condPremFirst(List, List)          [function, total, symbol(condPremFirst)]   // two undecided premises' equalities: the first is SCHEMA 2.3's lesser
                | condPremFirstBy(Ord, List, List) [function, total, symbol(condPremFirstBy)]
  syntax EvRes ::= ev(Ctx, Map, List, Map, KorePattern) [function, total, symbol(ev)]
  syntax ExWit ::= exWit(KorePattern) [symbol(exWit)]
                 | exShut(KorePattern) [symbol(exShut)]   // EQWIT: the mark closed (wFreeze, below)
  syntax Map ::= exBind(Map, KorePattern)  [function, total, symbol(exBind)]
               | exMark(Map, KorePattern)  [function, total, symbol(exMark)]
  syntax Map ::= wShut(Map, KorePattern) [function, total, symbol(wShut)]
  syntax List ::= unvaluedOf(Map, List)  [function, total, symbol(unvaluedOf)]
  syntax Bool ::= wLive(Map, KorePattern)   [function, total, symbol(wLive)]
                | wClosedIn(Map, List)      [function, total, symbol(wClosedIn)]
  syntax Map ::= wFreeze(Map, List)         [function, total, symbol(wFreeze)]   // Th, the scope's binders (exScope)
  syntax EvRes ::= evPredicate(Jd) [function, total, symbol(evPredicate)]
  syntax EvRes ::= evAnd(Ctx, Map, List, Map, KorePattern, KorePattern) [function, total, symbol(evAnd)]
                 | andJd(Jd, EvRes)                                     [function, total, symbol(andJd)]
  syntax EvRes ::= evAndSplit(Ctx, Map, List, Map, KoreSort, List, List) [function, total, symbol(evAndSplit)]   // .., the sort, the terms, the predicates
  syntax List ::= andTerms(List) [function, total, symbol(andTerms)]
                | andPreds(List) [function, total, symbol(andPreds)]
  syntax EvRes ::= evOr(Ctx, Map, List, Map, KorePatterns) [function, total, symbol(evOr)]
                 | unionEv(EvRes, EvRes)                   [function, total, symbol(unionEv)]
  syntax EvArgs ::= argVals(KorePatterns) [symbol(argVals)]
                  | "argNone"             [symbol(argNone)]
                  | argStop(EvRes)        [symbol(argStop)]
  syntax EvArgs ::= evArgs(Ctx, Map, List, Map, KorePatterns) [function, total, symbol(evArgs)]
                  | evArgsKept(Ctx, Map, List, Map, KorePatterns) [function, total, symbol(evArgsKept)]
                  | evArgsAt(Bool, Ctx, Map, List, Map, KoreSymbolId, KorePatterns) [function, total, symbol(evArgsAt)]
                  | argRead(EvArgs)                           [function, total, symbol(argRead)]
                  | consArg(EvRes, EvArgs)                    [function, total, symbol(consArg)]
                  | argsFrom(KorePatterns, Map)               [function, total, symbol(argsFrom)]
  syntax Map    ::= argsValued(Ctx, Map, List, Map, KorePatterns, Map) [function, total, symbol(argsValued)]
  syntax EvRes  ::= argValIn(KItem)                           [function, total, symbol(argValIn)]
  syntax EvArgs ::= keptArgs(EvArgs, Ctx, Map, List, Map, KoreSymbolId, KorePatterns) [function, total, symbol(keptArgs)]
  syntax EvRes  ::= keptBy(Bool, Bool, Ctx, KoreSymbolId, EvRes)               [function, total, symbol(keptBy)]
  syntax Bool   ::= keepsStop(Ctx, KoreSymbolId)                                [function, total, symbol(keepsStop)]
                  | sibsHold(Ctx, Map, List, Map, KorePatterns)                 [function, total, symbol(sibsHold)]
                  | sibHolds(Ctx, Map, EvRes)                                   [function, total, symbol(sibHolds)]
                  | plainUnit(UnitLaw)                                          [function, total, symbol(plainUnit)]
  syntax Bool ::= keptSingleton(Facts, KItem) [function, total, symbol(keptSingleton)]
                | keptNullary(KItem, KoreSort) [function, total, symbol(keptNullary)]
  syntax List ::= keptNames(Facts, KoreSort, List) [function, total, symbol(keptNames)]
  syntax EvRes ::= keptNamed(List, EvRes) [function, total, symbol(keptNamed)]
  syntax Bool ::= keptBears(Map, List, List, KoreSymbolId, Set)         [function, total, symbol(keptBears)]   // symbols, keptWhole, cxSens left, F, the component
                | keptBearsBy(Bool, Map, List, List, KoreSymbolId, Set) [function, total, symbol(keptBearsBy)] // the sentence's verdict, then as keptBears
                | keptOne(Bool, SenInfo, List, KoreSymbolId, Set)       [function, total, symbol(keptOne)]     // set aside by form, its info, its sorts (keptPatSorts), F, the component
                | keptMeets(List, Set)                                  [function, total, symbol(keptMeets)]
                | keptGround(KoreSort)                                  [function, total, symbol(keptGround)]
                | keptGroundAll(KoreSorts)                              [function, total, symbol(keptGroundAll)]
                | keptGroundBoth(Bool, KoreSorts)                       [function, total, symbol(keptGroundBoth)]
                | keptMeetsBy(Bool, List, Set)                          [function, total, symbol(keptMeetsBy)]
                | keptOneBy(Bool, Bool, Bool)                           [function, total, symbol(keptOneBy)]   // applies F, a sort variable, a sort of the component
                | keptForm(List, KorePattern, KoreSymbolId)             [function, total, symbol(keptForm)]     // keptWhole, the sentence, F
                | keptNjWhole(Map, Map, Set, KorePattern)               [function, total, symbol(keptNjWhole)]  // attributes, symbols, injection targets, the sentence
                | keptHasBelow(List, KoreSort)                          [function, total, symbol(keptHasBelow)] // the written pairs, S
                | keptWholeOne(Bool, Map, Map, Set, KorePattern)        [function, total, symbol(keptWholeOne)] // njAt, then as keptNjWhole
                | isTopSen(KorePattern)                                 [function, total, symbol(isTopSen)]
                | keptDeclared(Map, KoreSymbolId)                       [function, total, symbol(keptDeclared)]
                | keptDeclOf(KItem)                                     [function, total, symbol(keptDeclOf)]
                | keptAsideBy(Bool, Bool, Map, Map, Set, KorePattern)   [function, total, symbol(keptAsideBy)]    // a fact form, a whole no-junk sentence, attributes, symbols, keptFree's Set, the sentence
                | keptScan(Ctx, KoreSymbolId, KeptMemo, Set)            [function, total, symbol(keptScan)]       // F, the scan's part F does not change, the component
                | keptScanBy(Bool, Ctx, KoreSymbolId, KeptMemo, Set)    [function, total, symbol(keptScanBy)]
                | keptFree(Map, Map, Set, KoreSymbolId)                 [function, total, symbol(keptFree)]       // attributes, symbols, injection targets, G
                | keptFreeBy(Bool, Map, Set, KItem)                     [function, total, symbol(keptFreeBy)]     // no hook and no equation attribute, attributes, targets, G's declaration
                | keptFreeAttrs(Map, KoreSymbolId)                      [function, total, symbol(keptFreeAttrs)]
                | keptFreeAttrsIn(Map, KoreSymbolId)                    [function, total, symbol(keptFreeAttrsIn)]   // attrsFor(At, G), G
                | keptOneVal(Map, Map, KoreSymbolId)                    [function, total, symbol(keptOneVal)]     // attributes, symbols, G: a one-value fact at G is aside (rows R2 and R4)
                | keptConstBy(Bool, Map, KItem)                         [function, total, symbol(keptConstBy)]
                | keptPlain(Map, Set, KoreSort)                         [function, total, symbol(keptPlain)]
                | keptFreeAll(Map, Map, Set, List, Bool)                [function, total, symbol(keptFreeAll)]    // attributes, symbols, keptFree's Set, the symbols it applies, a one-value sentence
                | keptFreeAllBy(Bool, Map, Map, Set, List, Bool)        [function, total, symbol(keptFreeAllBy)]
                | keptFreeAt(Map, Map, Set, KoreSymbolId, Bool)         [function, total, symbol(keptFreeAt)]
                | keptHookOne(Map, Map, KoreSymbolId)                   [function, total, symbol(keptHookOne)]    // symbols, attributes, G
                | keptHookOneRow(String)                                [function, total, symbol(keptHookOneRow)]
                | keptOneValSen(KorePattern)                            [function, total, symbol(keptOneValSen)]
                | keptAttrs(Map, Map, Set, Set, List, Set)              [function, total, symbol(keptAttrs)]      // attributes, symbols, keptFree's Set, keptCtorWhole, symIds left, the component
                | keptAttrsBy(Bool, Map, Map, Set, Set, List, Set)      [function, total, symbol(keptAttrsBy)]
                | keptAttrsMeet(Bool, Map, Map, Set, Set, KoreSymbolId, List, Set) [function, total, symbol(keptAttrsMeet)]   // keptHookMeets at G, .., G, ..
                | keptAttrBy(Bool, Bool)                                [function, total, symbol(keptAttrBy)]
                | keptAttrStates(Map, Map, Set, Set, KoreSymbolId)      [function, total, symbol(keptAttrStates)] // .., keptFree's Set, keptCtorWhole, G
                | keptAttrStatesBy(Bool, Bool, Bool, Bool)              [function, total, symbol(keptAttrStatesBy)] // G keptFree, the M component, the O component, constructor{}() at G bearing
                | keptHookMeets(KItem, Set)                             [function, total, symbol(keptHookMeets)]
  syntax KeptMemo ::= keptMemo(Set, List, Set)                          [symbol(keptMemo)]        // keptFree's Set, keptWhole, keptCtorWhole
  syntax KItem    ::= "keptMemoKey"                                     [symbol(keptMemoKey)]
  syntax KeptMemo ::= keptMemoOf(Ctx)                                   [function, total, symbol(keptMemoOf)]
                    | keptMemoAt(KItem, Ctx)                            [function, total, symbol(keptMemoAt)]    // At's keptMemoKey entry (keptMemoKey itself at none), the context
                    | keptMemoBuild(Ctx)                                [function, total, symbol(keptMemoBuild)]
                    | keptMemoFor(Map, Map, List)                       [function, total, symbol(keptMemoFor)]     // attributes, symbols, sentence patterns
                    | keptMemoTargets(Map, Map, List, Set)              [function, total, symbol(keptMemoTargets)] // .., injection targets
                    | keptMemoWith(Map, Map, List, Set, Set)            [function, total, symbol(keptMemoWith)]    // .., keptFree's Set
  syntax Ctx      ::= keptCx(Ctx)                                       [function, total, symbol(keptCx)]
                    | keptCxBy(Ctx, KeptMemo)                           [function, total, symbol(keptCxBy)]
  syntax Set      ::= keptCtorWhole(Map, Map, Set, List)                [function, total, symbol(keptCtorWhole)]  // attributes, symbols, keptFree's Set, symIds
                    | keptCtorPick(Map, List, Set)                      [function, total, symbol(keptCtorPick)]   // symbols, the R1 symbols carrying constructor{}() left, the sorts taken
                    | keptCtorOff(Map, Map, Set, List)                  [function, total, symbol(keptCtorOff)]    // attributes, symbols, the R1 symbols carrying constructor{}(), symIds left
                    | keptCtorOffDecl(Map, KoreSymbolId, KItem)         [function, total, symbol(keptCtorOffDecl)] // attributes, D, D's entry
  syntax List     ::= keptCtors(Map, Set, List)                         [function, total, symbol(keptCtors)]      // attributes, keptFree's Set, symIds left
  syntax KItem    ::= "keptAnySort"                                     [symbol(keptAnySort)]
  syntax Set  ::= keptTargets(Map, List)                                [function, total, symbol(keptTargets)]
                | keptTarget(Map, KorePattern)                          [function, total, symbol(keptTarget)]
                | keptFrees(Map, Map, Set, List)                        [function, total, symbol(keptFrees)]      // attributes, symbols, injection targets, symIds left
                | keptFreeAdd(Bool, KoreSymbolId, Set)                  [function, total, symbol(keptFreeAdd)]
  syntax List ::= keptSenPats(List)                                     [function, total, symbol(keptSenPats)]
                | keptPatSorts(Map, KorePattern)                        [function, total, symbol(keptPatSorts)]   // symbols, the sentence: its sorts with no sort variable
                | keptPatSortsAll(Map, List)                            [function, total, symbol(keptPatSortsAll)]
                | keptGroundIn(List)                                    [function, total, symbol(keptGroundIn)]
                | keptDeclList(Map, KorePattern)                        [function, total, symbol(keptDeclList)]
                | keptDeclListOf(KItem)                                 [function, total, symbol(keptDeclListOf)]
                | keptInstList(KItem, KoreSorts)                        [function, total, symbol(keptInstList)]   // the declaration, the instance's sort arguments
                | keptInstBy(Inst, KoreSorts, KoreSort)                 [function, total, symbol(keptInstBy)]     // instOf's answer, the declared argument sorts, the declared result
                | keptWholeIn(Map, Map, Set, List, Set)                 [function, total, symbol(keptWholeIn)]    // attributes, symbols, injection targets, sentences left, keptFree's Set
                | keptWholeAdd(Bool, KorePattern, List)                 [function, total, symbol(keptWholeAdd)]
  syntax Set  ::= keptSorts(Map, Map, List, KoreSymbolId)               [function, total, symbol(keptSorts)]   // attributes, symbols, cxSens, F
                | keptSeed(KItem)                                       [function, total, symbol(keptSeed)]
                | keptGrow(List, Set)                                   [function, total, symbol(keptGrow)]
                | keptGrowTo(List, Set, Set)                            [function, total, symbol(keptGrowTo)]
                | keptPass(List, Set)                                   [function, total, symbol(keptPass)]
                | keptJoin(Set, Set)                                    [function, total, symbol(keptJoin)]
  syntax List ::= symEdges(Map, List)                                   [function, total, symbol(symEdges)]   // symbols, symIds (K224D: not values(Sy), whose Map k-rust leaves open)
                | pairEdges(List)                                       [function, total, symbol(pairEdges)]
                | senEdges(Map, List)                                   [function, total, symbol(senEdges)]
  syntax Bool ::= keptTreeFact(KorePattern) [function, total, symbol(keptTreeFact)]
  syntax Bool ::= keptSeparation(KorePattern) [function, total, symbol(keptSeparation)]
  syntax EvRes ::= readStop(EvRes) [function, total, symbol(readStop)]
  syntax String ::= unwrittenOf(String) [function, total, symbol(unwrittenOf)]
  syntax Bool ::= argNoModel(EvArgs) [function, total, symbol(argNoModel)]
  syntax SymKind ::= "ctorKind"  [symbol(ctorKind)]
                   | "fnKind"    [symbol(fnKind)]
                   | "otherKind" [symbol(otherKind)]
  syntax SymKind ::= symKind(Map, Map, KoreSymbolId) [function, total, symbol(symKind)]
  syntax EvRes ::= evApp(SymKind, Ctx, Map, List, KoreSymbolId, EvArgs) [function, total, symbol(evApp)]
  syntax EvRes ::= ctorUnreadBy(Ctx, KoreSymbolId, Bool, EvRes) [function, total, symbol(ctorUnreadBy)]
                 | ctorOffBy(Bool, Bool, EvRes)                 [function, total, symbol(ctorOffBy)]
  syntax Bool  ::= ctorOffApplies(List, Facts, KoreSymbolId, Bool) [function, total, symbol(ctorOffApplies)]   // cxSens, the facts, F, cxUnread
                 | ctorOffOne(Bool, Bool, KorePattern, KoreSymbolId, List, Map, Map) [function, total, symbol(ctorOffOne)]   // cxUnread, njAt, the sentence, F, it as a List, attributes, symbols
                 | ctorNjOne(Bool, KorePattern, KoreSymbolId, Map) [function, total, symbol(ctorNjOne)]   // njLists, the sentence, F, symbols
                 | njLists(KorePattern, KoreSymbolId)           [function, total, symbol(njLists)]
  syntax EvRes ::= ctorEqs(Ctx, Map, List, KoreSymbolId, List, EvRes)              [function, total, symbol(ctorEqs)]
                 | ctorEqsBy(Bool, Ctx, Map, List, KoreSymbolId, KorePatterns, List) [function, total, symbol(ctorEqsBy)]
                 | ctorFramed(Framed, Ctx, Map, KoreSymbolId, KorePatterns, List) [function, total, symbol(ctorFramed)]
                 | applyFramed(Framed, Ctx, Map, KoreSymbolId, KorePatterns, List) [function, total, symbol(applyFramed)]
  syntax EqAx ::= written(EqAx) [symbol(written)]
  syntax List ::= ovlEqsOnly(List)  [function, total, symbol(ovlEqsOnly)]
                | writtenOnly(List) [function, total, symbol(writtenOnly)]
  syntax EvRes ::= ctorEqsVal(EvRes, Ctx, Map, List, KoreSymbolId, KorePatterns, List) [function, total, symbol(ctorEqsVal)]
                 | writtenVal(Ctx, Map, List, KoreSymbolId, KorePatterns, List)          [function, total, symbol(writtenVal)]
                 | heldWalk(Bool, Ctx, Map, List, KoreSymbolId, KorePatterns, List)      [function, total, symbol(heldWalk)]
                 | heldClasses(Ctx, Map, List, KoreSymbolId, KorePatterns, List, List)   [function, total, symbol(heldClasses)]   // .., the keyed equations left, the answers so far
                 | heldClass(Ctx, Map, List, KoreSymbolId, KorePatterns, HeldKey, List, List, List, List) [function, total, symbol(heldClass)]   // .., the class's key, the keyed equations to part, the class's answers, the rest, the answers so far
                 | heldClassAt(Bool, Ctx, Map, List, KoreSymbolId, KorePatterns, HeldKey, KItem, List, List, List, List) [function, total, symbol(heldClassAt)]
                 | heldNext(Bool, Bool, Ctx, Map, List, KoreSymbolId, KorePatterns, List, List) [function, total, symbol(heldNext)]   // a value met, a cut met, .., the rest, the answers
                 | writtenMeet(Ctx, KorePattern, List, List, List)                       [function, total, symbol(writtenMeet)]
                 | writtenTerms(Ctx, KorePattern, List)                                  [function, total, symbol(writtenTerms)]
                 | writtenTermsBy(Bool, Ctx, KorePattern, List)                          [function, total, symbol(writtenTermsBy)]   // past the class budget, ..
                 | writtenStops(Ctx, List, EvRes)                                        [function, total, symbol(writtenStops)]
                 | repPick(Map, KorePattern, KorePattern, Bool, List)                    [function, total, symbol(repPick)]
                 | repPickBy(RepSide, Map, KorePattern, KorePattern, KorePattern, Bool, List) [function, total, symbol(repPickBy)]
                 | writtenBy(EqJd, Ctx, Map, List, KoreSymbolId, KorePatterns, EqAx, List) [function, total, symbol(writtenBy)]
                 | ctorStandBy(Bool, EvRes, Ctx, Map, List, KoreSymbolId, KorePatterns, List) [function, total, symbol(ctorStandBy)]   // whether the verdict's reason is no model, the reason, ..
  syntax EvRes ::= ctorPremBy(Bool, EvRes, Ctx, Map, List, KoreSymbolId, KorePatterns, List) [function, total, symbol(ctorPremBy)]
  syntax Bool ::= writtenOrderFree()                                                     [function, total, symbol(writtenOrderFree)]
  syntax Int ::= heldClassBudget()                                                       [function, total, symbol(heldClassBudget)]   // the distinct values past which a class's apart test is not asked
  // A held equation's place in the canonical order (section 7, heldClasses): whether its right
  // side's variables are among its left side's, whether the right side is built only from
  // constructors and domain values, and the right side's node count.
  syntax HeldKey ::= heldKey(Bool, Bool, Int) [symbol(heldKey)]
                   | heldKeyOf(Map, EqAx)     [function, total, symbol(heldKeyOf)]
                   | heldBest(HeldKey, List)  [function, total, symbol(heldBest)]
  syntax KItem ::= keyedEq(HeldKey, EqAx) [symbol(keyedEq)]
  syntax List ::= heldKeyed(Map, List)        [function, total, symbol(heldKeyed)]
                | heldStopsKept(Bool, List)   [function, total, symbol(heldStopsKept)]   // a value met, the answers that are no term
                | heldDropStops(List)         [function, total, symbol(heldDropStops)]
  syntax Bool ::= heldKeyBefore(HeldKey, HeldKey) [function, total, symbol(heldKeyBefore)]
                | heldValued(KorePattern, List)   [function, total, symbol(heldValued)]
                | heldCut(List)                   [function, total, symbol(heldCut)]
                | heldEmpty(List)                 [function, total, symbol(heldEmpty)]
  syntax Bool  ::= ctorMatchStands(Ctx, EqAx, KorePatterns) [function, total, symbol(ctorMatchStands)]
                 | ctorMatchWhy(Acc)                        [function, total, symbol(ctorMatchWhy)]
                 | matchFactAnswer(Answer)                  [function, total, symbol(matchFactAnswer)]
  syntax EvRes ::= evUnit(UnitLaw, Facts, KoreSymbolId, EvArgs)                [function, total, symbol(evUnit)]
                 | unitVal(Map, Map, KoreSymbolId, KoreSymbolId, KorePatterns) [function, total, symbol(unitVal)]
                 | evFnUnit(UnitLaw, Ctx, Map, List, KoreSymbolId, EvArgs)    [function, total, symbol(evFnUnit)]
  syntax EvRes ::= unitGenerated(Facts, KoreSymbolId, KoreSymbolId, KorePatterns) [function, total, symbol(unitGenerated)]
  syntax Bool ::= lowUnitHolds(Map, Map, KItem, List, KorePattern, KorePattern) [function, total, symbol(lowUnitHolds)]   // symbols, attributes, c's entry, its unit attributes, its two argument values
                | lowOperand(Map, Map, KoreSort, KoreSort, KorePattern)       [function, total, symbol(lowOperand)]     // symbols, attributes, the operand's place, c's result sort, the argument value
                | lowSorts(Set, KoreSort, KoreSort, KoreSort)                  [function, total, symbol(lowSorts)]       // the closed relation, D, the place, c's result sort
  syntax KorePattern ::= lowUnitSide(Map, Map, KItem, List, KorePattern, KorePattern) [function, total, symbol(lowUnitSide)]
                       | lowImage(KorePattern, KoreSort)                             [function, total, symbol(lowImage)]   // inj{D, A}(V) at R: inj{D, R}(V)
  syntax Bool ::= unitElement(Set, Map, Map, KorePattern) [function, total, symbol(unitElement)]
                | unitFamily(Map, Map, KoreSymbolId, KoreSymbolId, KoreSort, List) [function, total, symbol(unitFamily)]
  syntax Bool ::= unnamedVal(Map, Map, KorePattern) [function, total, symbol(unnamedVal)]
  syntax EvRes ::= evCtor(KoreSymbolId, EvArgs)                    [function, total, symbol(evCtor)]
                 | evApply(Ctx, Map, List, KoreSymbolId, EvArgs)   [function, total, symbol(evApply)]
  syntax Bool ::= isPred(KorePattern)   [function, total, symbol(isPred)]
                | allPred(KorePatterns) [function, total, symbol(allPred)]

  // ---- applying a function symbol
  syntax EvRes ::= apply(Ctx, Map, List, KoreSymbolId, KorePatterns) [function, total, symbol(apply)]
                 | applyEqs(Ctx, Map, List, KoreSymbolId, KorePatterns, List) [function, total, symbol(applyEqs)]
  syntax EvRes ::= applyBy(Bool, Why, Ctx, Map, List, KoreSymbolId, KorePatterns) [function, total, symbol(applyBy)]

  // ---- the conventions' laws at an equation's left side (ACFIX)
  syntax EvRes ::= lawApply(Set, Set, Ctx, Map, List, KoreSymbolId, KorePatterns, List)          [function, total, symbol(lawApply)]   // the law symbols, the hard ones, ..
                 | lawBy(Bool, Set, Ctx, Map, List, KoreSymbolId, KorePatterns, List)           [function, total, symbol(lawBy)]      // not read, the law symbols, ..
                 | lawJoin(List, Int, EvRes)                                                    [function, total, symbol(lawJoin)]    // the variants' answers, the apart level, the stops
  syntax Set ::= lawSymsOf(Ctx, KoreSymbolId, List, Bool)        [function, total, symbol(lawSymsOf)]    // .., f's equations, the hard ones only
               | lawSymsEqs(Map, Map, Bool, List)                [function, total, symbol(lawSymsEqs)]   // symbols, attributes, hard only, the eqns
               | lawSymsIn(Map, Map, Bool, KorePattern)          [function, total, symbol(lawSymsIn)]
               | lawSymsInAll(Map, Map, Bool, List)              [function, total, symbol(lawSymsInAll)]
               | lawIds(Int)                                     [function, total, symbol(lawIds)]
  syntax Bool ::= lawSym(Map, Map, KoreSymbolId)                 [function, total, symbol(lawSym)]
                | lawComm(Map, Map, KoreSymbolId)                [function, total, symbol(lawComm)]
                | lawCommDecl(KItem)                             [function, total, symbol(lawCommDecl)]
                | lawKeep(Map, Map, Bool, KoreSymbolId)          [function, total, symbol(lawKeep)]
                | lawLeafOk(Set, KorePattern)                    [function, total, symbol(lawLeafOk)]
                | lawLeafOkAll(Set, KorePatterns)                [function, total, symbol(lawLeafOkAll)]
                | lawSame(EvRes, List)                           [function, total, symbol(lawSame)]
                | lawOneNumOf(List, Map)                         [function, total, symbol(lawOneNumOf)]
                | lawOneNum(List, Map, Int)                      [function, total, symbol(lawOneNum)]
  syntax Int ::= lawNodes(Set, KorePattern)                      [function, total, symbol(lawNodes)]
               | lawNodesAll(Set, KorePatterns)                  [function, total, symbol(lawNodesAll)]
               | lawLevel(Bool, Facts, KorePatterns, List)       [function, total, symbol(lawLevel)]     // one number, the facts, the arguments, the answers
               | lawPairs(Facts, List)                           [function, total, symbol(lawPairs)]
               | lawPairsWith(Facts, KorePattern, List)          [function, total, symbol(lawPairsWith)]
               | lawApart(Facts, KorePattern, KorePattern)       [function, total, symbol(lawApart)]
               | lawApartArgs(Facts, KorePatterns, KorePatterns) [function, total, symbol(lawApartArgs)]
               | lawHeads(Facts, KoreSymbolId, KoreSymbolId)     [function, total, symbol(lawHeads)]
               | lawOneWay(Facts, KoreSymbolId)                  [function, total, symbol(lawOneWay)]
               | lawMin(Int, Int)                                [function, total, symbol(lawMin)]
               | lawBelow(Int, Int)                              [function, total, symbol(lawBelow)]
  syntax List ::= lawVariants(Map, Set, KoreSymbolId, KorePatterns) [function, total, symbol(lawVariants)]
                | lawVars(Map, Set, KorePattern)                 [function, total, symbol(lawVars)]
                | lawVarsAll(Map, Set, KorePatterns)             [function, total, symbol(lawVarsAll)]
                | lawCross(List, List)                           [function, total, symbol(lawCross)]
                | lawCrossOne(KorePattern, List)                 [function, total, symbol(lawCrossOne)]
                | lawAppVars(Map, Set, KoreSymbolId, KoreSorts, List) [function, total, symbol(lawAppVars)]
                | lawSwapIf(Map, Bool, KorePatterns)             [function, total, symbol(lawSwapIf)]
                | lawTops(Map, Bool, List)                       [function, total, symbol(lawTops)]
                | lawApps(KoreSymbolId, List)                    [function, total, symbol(lawApps)]
                | lawEvs(Ctx, Map, List, KoreSymbolId, List, List) [function, total, symbol(lawEvs)]   // .., the tuples, f's equations
                | lawVals(Facts, List)                           [function, total, symbol(lawVals)]
  syntax EvRes ::= lawStops(List, EvRes)                         [function, total, symbol(lawStops)]
                 | lawStopsBy(Bool, List, EvRes)                [function, total, symbol(lawStopsBy)]   // one number, the answers, the stops
  syntax String ::= ticketEqConvLaw()                            [function, total, symbol(ticketEqConvLaw)]
  syntax List ::= lawRun(Ctx, Map, List, KoreSymbolId, List, List)  [function, total, symbol(lawRun)]   // .., the tuples, f's equations
  syntax EvRes ::= lawJoinOf(Bool, Facts, KorePatterns, List)      [function, total, symbol(lawJoinOf)] // one number, the facts, the arguments, the answers
  syntax LawVal ::= lawVal(KorePattern) [symbol(lawVal)]
                  | "lawNoVal"          [symbol(lawNoVal)]
  syntax EvRes ::= lawValued(Map, List, Bool, Facts, KorePatterns) [function, total, symbol(lawValued)]   // attributes, the answers, one number, the facts, the arguments
                 | lawPrefer(LawVal, EvRes)                        [function, total, symbol(lawPrefer)]   // the variants' value, the join
                 | lawPreferBy(Bool, KorePattern, EvRes)           [function, total, symbol(lawPreferBy)] // the join a no model, the value, the join
  syntax LawVal ::= lawBest(Map, List)                             [function, total, symbol(lawBest)]     // attributes, the answers
                  | lawBestBy(Map, List)                           [function, total, symbol(lawBestBy)]   // attributes, the one-element values
                  | lawTop(Map, KorePattern, List)                 [function, total, symbol(lawTop)]      // attributes, the best so far, the values left
                  | lawTopBy(RepSide, Map, KorePattern, KorePattern, List) [function, total, symbol(lawTopBy)]
  syntax List ::= lawValList(List)                                 [function, total, symbol(lawValList)]
  syntax List ::= lawAppsOf(KoreSymbolId, KoreSorts, List) [function, total, symbol(lawAppsOf)]
  syntax List ::= openOf(List, List) [function, total, symbol(openOf)]
  syntax EvRes ::= numNeed(Ctx, Map, List, KoreSymbolId, KorePatterns, List, List)  [function, total, symbol(numNeed)]
  syntax EvRes ::= numNeedBy(Bool, Bool, Ctx, Map, List, KoreSymbolId, KorePatterns, List, EqAx) [function, total, symbol(numNeedBy)]
  syntax Int ::= placeOf(EqAx) [function, total, symbol(placeOf)]
  syntax Param ::= liveParam(EqAx) [function, total, symbol(liveParam)]
  syntax List ::= liveOf(EqAx, List, Map) [function, total, symbol(liveOf)]
  syntax ClassEv ::= cls(KItem, EvRes) [symbol(cls)]   // a class's number and the value under it
  syntax List ::= classVals(Ctx, Map, List, KoreSymbolId, KorePatterns, List, Param, List) [function, total, symbol(classVals)]
  syntax EvRes ::= classesAt(Ctx, KoreSymbolId, KorePatterns, EqAx, Bool, List, List) [function, total, symbol(classesAt)]
                 | classesLive(Map, KoreSymbolId, KorePatterns, EqAx, Bool, List, List, List) [function, total, symbol(classesLive)]
                 | classesBy(Map, KoreSymbolId, KorePatterns, List) [function, total, symbol(classesBy)]
                 | needsOf(List)                                   [function, total, symbol(needsOf)]
                 | stopsOfClasses(List)                            [function, total, symbol(stopsOfClasses)]
                 | evOfEnd(RunEnd)                                 [function, total, symbol(evOfEnd)]
  syntax List ::= liveClasses(List)  [function, total, symbol(liveClasses)]
                | classNums(List)    [function, total, symbol(classNums)]
                | classValues(List)  [function, total, symbol(classValues)]
                | classEnds(List)    [function, total, symbol(classEnds)]
  syntax Bool ::= anyNeeds(List)     [function, total, symbol(anyNeeds)]
                | anyStopClass(List) [function, total, symbol(anyStopClass)]
                | sameVals(Map, List) [function, total, symbol(sameVals)]
                | sameClassValue(Map, EvRes, EvRes) [function, total, symbol(sameClassValue)]
                | allOneVal(List)    [function, total, symbol(allOneVal)]
  syntax List ::= deadClasses(List) [function, total, symbol(deadClasses)]
  syntax Param ::= narrowParam(EqAx, List) [function, total, symbol(narrowParam)]
  syntax Bool ::= atMostOneVal(List) [function, total, symbol(atMostOneVal)]
  syntax EvRes ::= valued(Ctx, Map, List, KoreSymbolId, KorePatterns, List)    [function, total, symbol(valued)]
                 | outside(Ctx, Map, List, KorePatterns, List, EvRes)          [function, total, symbol(outside)]
                 | oneOf(Ctx, EvRes)                                           [function, total, symbol(oneOf)]
                 | settled(Ctx, KoreSymbolId, KorePatterns, EvRes)             [function, total, symbol(settled)]
  syntax Bool ::= nonExecInOrder() [function, total, symbol(nonExecInOrder)]
  syntax List ::= execOnly(List) [function, total, symbol(execOnly)]
                | nonExecOnly(List) [function, total, symbol(nonExecOnly)]
  syntax EvRes ::= ordered(Bool, Ctx, Map, List, KoreSymbolId, KorePatterns, List) [function, total, symbol(ordered)]
  syntax EvRes ::= eqValue(Ctx, Map, List, EqAx, EqJd) [function, total, symbol(eqValue)]
  syntax EvRes ::= settledAt(Bool, Ctx, KoreSymbolId, KorePatterns, EvRes) [function, total, symbol(settledAt)]
                 | linkedBy(Bool, Bool, KoreSymbolId, KorePatterns)       [function, total, symbol(linkedBy)]
  syntax EvRes ::= coveredBy(Ctx, KoreSymbolId, Bool, EvRes) [function, total, symbol(coveredBy)]
                 | offCovered(Bool, Bool, EvRes)              [function, total, symbol(offCovered)]
  syntax Bool  ::= coveredVal(EvRes)                          [function, total, symbol(coveredVal)]
  syntax Set   ::= offSyms(List, Map, Map)                    [function, total, symbol(offSyms)]   // cxSens, attributes, symbols
  syntax EvRes ::= withEqualities(Ctx, Map, List, KorePatterns, List, EvRes)   [function, total, symbol(withEqualities)]
                 | equalities(Ctx, Map, List, KorePatterns, List, EvRes, Bool) [function, total, symbol(equalities)]   // .., whether R is the equations'
                 | against(Ctx, EvRes, EvRes, Bool)                       [function, total, symbol(against)]
                 | agreed(Jd, EvRes, Bool, Facts, EvRes)                  [function, total, symbol(agreed)]
  syntax List ::= offStack(List, List) [function, total, symbol(offStack)]
  // The equalities met free of sentence order (kore-eval.k section 6, rule [equalities-order-free]).
  syntax Bool ::= eqlsOrderFree() [function, total, symbol(eqlsOrderFree)]
  syntax List ::= eqlsAnswers(Ctx, Map, List, KorePatterns, List) [function, total, symbol(eqlsAnswers)]   // each equality's own answer, evNoMember dropped
  syntax List ::= eqlsKeep(EvRes)                           [function, total, symbol(eqlsKeep)]
  syntax List ::= eqlsValues(List)                        [function, total, symbol(eqlsValues)]
  syntax List ::= eqlsStops(List)                           [function, total, symbol(eqlsStops)]
  syntax List ::= eqlsPairStops(Ctx, List)                  [function, total, symbol(eqlsPairStops)]
  syntax List ::= eqlsStopsAgainst(Ctx, EvRes, List)        [function, total, symbol(eqlsStopsAgainst)]
  syntax List ::= eqlsJdStop(Jd)                            [function, total, symbol(eqlsJdStop)]
  syntax Bool ::= eqlsApartFrom(Ctx, EvRes, List)           [function, total, symbol(eqlsApartFrom)]
  syntax Bool ::= eqlsAnyApart(Ctx, List)                   [function, total, symbol(eqlsAnyApart)]
  syntax EvRes ::= eqlsMeet(Ctx, EvRes, List)               [function, total, symbol(eqlsMeet)]
  syntax EvRes ::= eqlsSettle(List, EvRes)                  [function, total, symbol(eqlsSettle)]   // stops, the value
  syntax EvRes ::= eqlsWorst(EvRes, List)                   [function, total, symbol(eqlsWorst)]
  syntax EvRes ::= eqlsFirst(EvRes, List)                   [function, total, symbol(eqlsFirst)]
  syntax Least ::= nextAbove(List, Map, Least, Least) [function, total, symbol(nextAbove)]   // equations, readings, Lo, the least found
  syntax Bool  ::= above(Int, Least)                  [function, total, symbol(above)]
  syntax List  ::= eqsNumbered(List, Map, Int)        [function, total, symbol(eqsNumbered)]
  syntax Mem ::= mem(Map, KorePattern) [symbol(mem)]
  syntax Lv  ::= lv(List, Jd)          [symbol(lv)]
  syntax EqJd ::= eqHolds(Map) [symbol(eqHolds)]
                | "eqFails"    [symbol(eqFails)]
                | eqStop(EvRes) [symbol(eqStop)]
  syntax EvRes ::= walk(Ctx, Map, List, KoreSymbolId, KorePatterns, List, Least)      [function, total, symbol(walk)]
                 | walkAt(Ctx, Map, List, KoreSymbolId, KorePatterns, List, Least)    [function, total, symbol(walkAt)]
                 | levelDone(Ctx, Map, List, KoreSymbolId, KorePatterns, List, Int, Lv) [function, total, symbol(levelDone)]
  syntax Lv ::= judgeLevel(Ctx, Map, List, KorePatterns, List, Lv) [function, total, symbol(judgeLevel)]
              | addLv(Lv, EqAx, EqJd)                             [function, total, symbol(addLv)]
  syntax EvRes ::= readLevel(Ctx, Map, List, KoreSymbolId, KorePatterns, List, Int, List) [function, total, symbol(readLevel)]
                 | pointDone(Ctx, Map, List, KoreSymbolId, KorePatterns, List, Int, Lv) [function, total, symbol(pointDone)]
  syntax List ::= pointEqs(List, Bool) [function, total, symbol(pointEqs)]
  syntax Bool ::= unionEq(EqAx) [function, total, symbol(unionEq)]
                | coversTop(List, Map, Int, Map, Map) [function, total, symbol(coversTop)]
  syntax List ::= unionLiterals(List, Map) [function, total, symbol(unionLiterals)]
  syntax EvRes ::= unionLevel(Ctx, Map, List, KoreSymbolId, KorePatterns, List, Int, List, List) [function, total, symbol(unionLevel)]
  syntax EvRes ::= topBelowBy(Bool, EvRes)  [function, total, symbol(topBelowBy)]
  syntax Bool  ::= topLevel(List)           [function, total, symbol(topLevel)]
                 | someBelow(List, Map, Int) [function, total, symbol(someBelow)]
  syntax EvRes ::= emptyAt(Bool, Ctx, Map, List, KoreSymbolId, List, EvRes) [function, total, symbol(emptyAt)]
                 | emptyTieBy(Bool)                                          [function, total, symbol(emptyTieBy)]
                 | emptyOneBy(Bool)                                          [function, total, symbol(emptyOneBy)]
                 | emptyStopBy(Bool, EvRes)                                  [function, total, symbol(emptyStopBy)]
  syntax Bool ::= rhsNothing(KorePattern)                        [function, total, symbol(rhsNothing)]
                | anyRhsNothing(List)                            [function, total, symbol(anyRhsNothing)]
                | allRhsNothing(List)                            [function, total, symbol(allRhsNothing)]
                | anyWrittenSome(Ctx, Map, List, List)           [function, total, symbol(anyWrittenSome)]
                | writtenSomeVal(Facts, EvRes)                   [function, total, symbol(writtenSomeVal)]
                | writtenSome(Facts, KorePattern)                [function, total, symbol(writtenSome)]
                | writtenSomeAll(Facts, KorePatterns)            [function, total, symbol(writtenSomeAll)]
                | writtenOne(Facts, KoreSymbolId)                [function, total, symbol(writtenOne)]
  syntax Bool ::= emptyTotalAt(Ctx, KoreSymbolId) [function, total, symbol(emptyTotalAt)]
  syntax Bool ::= attrOne(Facts, KoreSymbolId) [function, total, symbol(attrOne)]
  syntax EvRes ::= apartTie(Bool, Ctx, Map, List, List, EvRes) [function, total, symbol(apartTie)]
                 | apartTieBy(Bool, EvRes, EvRes, Facts)       [function, total, symbol(apartTieBy)]
  syntax Set ::= levelIds(Int) [function, total, symbol(levelIds)]
  syntax Int ::= tieLevel(Facts, List)                         [function, total, symbol(tieLevel)]
               | tieLevelWith(Facts, KorePattern, List)        [function, total, symbol(tieLevelWith)]
               | factLevel(Int)                                [function, total, symbol(factLevel)]
               | eqlsLevel(Ctx, EvRes, List)                   [function, total, symbol(eqlsLevel)]
               | setsLevel(Facts, EvRes, EvRes)                [function, total, symbol(setsLevel)]
  syntax Bool ::= tieMembersRead(List) [function, total, symbol(tieMembersRead)]
  syntax EvRes ::= owiseTie(Bool, Ctx, Map, List, List, EvRes) [function, total, symbol(owiseTie)]
                 | owiseTieBy(Bool, EvRes, EvRes)              [function, total, symbol(owiseTieBy)]
  syntax Bool ::= allOwiseOnly(List)                        [function, total, symbol(allOwiseOnly)]
                | owiseOnly(EqAx)                           [function, total, symbol(owiseOnly)]
                | eachOneElement(Ctx, Map, List, List)      [function, total, symbol(eachOneElement)]
                | oneElement(EvRes)                         [function, total, symbol(oneElement)]
  syntax String ::= severalOwise() [function, total, symbol(severalOwise)]
  syntax EvRes ::= levelValue(Ctx, Map, List, KoreSymbolId, KorePatterns, List, Int, EvRes) [function, total, symbol(levelValue)]
  syntax EqJd ::= jdgEq(Ctx, Map, List, EqAx, KorePatterns)       [function, total, symbol(jdgEq)]
                | argsJd(Ctx, Map, List, KorePatterns, KorePattern, Acc) [function, total, symbol(argsJd)]   // .., the argument patterns, the premise, ..
                | argsPrem(Ctx, Map, List, KorePattern, Map)      [function, total, symbol(argsPrem)]
                | eqUnmark(List, EqJd)                            [function, total, symbol(eqUnmark)]
                | eqOf(PJ)                                        [function, total, symbol(eqOf)]
  syntax Acc ::= manyAcc(Facts, List, KorePattern, KorePattern, Acc) [function, total, symbol(manyAcc)]   // facts, the argument variables, P, Q, the matching
  syntax Why ::= manyWhy(Facts, Map, List, KorePattern, KorePattern)  [function, total, symbol(manyWhy)]
               | manyOne(Facts, KorePattern, KItem, KorePattern, KorePattern) [function, total, symbol(manyOne)]
  syntax Int ::= occCount(KorePattern, KorePattern) [function, total, symbol(occCount)]
               | occCountList(KorePattern, List)    [function, total, symbol(occCountList)]
  syntax EqJd ::= topJd(Bool, EqJd)                    [function, total, symbol(topJd)]
  syntax EqJd ::= rhsOneJd(Facts, List, EqJd)          [function, total, symbol(rhsOneJd)]   // facts, the premise-bound variables the right side reads, the verdict
                | rhsOneBy(Why, EqJd)                  [function, total, symbol(rhsOneBy)]
                | someJd(Facts, List, EqJd)            [function, total, symbol(someJd)]   // facts, the variables Q does not read, ..
                | someJdBy(Why, EqJd)                  [function, total, symbol(someJdBy)]
  syntax Bool ::= topIn(KorePattern)                   [function, total, symbol(topIn)]
                | topInAll(KorePatterns)               [function, total, symbol(topInAll)]
  syntax List ::= droppedVars(List, Set)               [function, total, symbol(droppedVars)]
  syntax Why  ::= boundSome(Facts, Map, List)          [function, total, symbol(boundSome)]
                | boundSomeOf(Facts, KItem)            [function, total, symbol(boundSomeOf)]
  syntax EqJd ::= wholePrem(Ctx, Map, List, KorePatterns, KorePattern, KorePattern, Acc) [function, total, symbol(wholePrem)]
                | retryPrem(Ctx, Map, List, KorePatterns, KorePattern, KorePattern, Acc, EqJd) [function, total, symbol(retryPrem)]
                | tryWitness(Ctx, Map, List, Map, KorePattern, List, EqJd) [function, total, symbol(tryWitness)]
                | retryMarked(Ctx, Map, List, KorePattern, Map) [function, total, symbol(retryMarked)]   // .., the premise, the match's valuation marked (markArgs)
  syntax List ::= sharedConjs(List) [function, total, symbol(sharedConjs)]
                | sharedDisj(KorePattern, List) [function, total, symbol(sharedDisj)]
  syntax Bool ::= hasWitness(Ctx, Map, List, Map, KorePattern, KorePattern, List) [function, total, symbol(hasWitness)]
  syntax List ::= witnessTerms(Facts, List, KoreSort, Bool) [function, total, symbol(witnessTerms)]
                | witnessHead(Facts, KoreSymbolId, KoreSort, Bool, KItem) [function, total, symbol(witnessHead)]
                | witnessImages(KoreSymbolId, List) [function, total, symbol(witnessImages)]
  syntax EqJd ::= eqPremBy(Ctx, Map, List, Map, KorePattern, EqJd) [function, total, symbol(eqPremBy)]
  syntax PremParts ::= premParts(List, List) [symbol(premParts)]   // the \in conjuncts, the equalities
                     | "noPremParts"         [symbol(noPremParts)]
                     | premSplit(List, List, List) [function, total, symbol(premSplit)]
  syntax PremCond ::= premKnown(EqJd)   [symbol(premKnown)]
                    | premOpen(List)    [symbol(premOpen)]
                    | "premNone"        [symbol(premNone)]
                    | premOf(Ctx, Map, List, Map, PremParts)        [function, total, symbol(premOf)]
                    | premCondOf(Ctx, Map, List, PJ, List)          [function, total, symbol(premCondOf)]
                    | premCondAt(Ctx, Map, List, Map, List, CondSet) [function, total, symbol(premCondAt)]
                    | premProbe(Bool, Map, List)                    [function, total, symbol(premProbe)]
  syntax EqJd ::= eqPremAt(PremCond, EqJd) [function, total, symbol(eqPremAt)]
  syntax List ::= premReqs(Map, List) [function, total, symbol(premReqs)]
  syntax Bool ::= eachSilent(Ctx, Map, List, Map, List) [function, total, symbol(eachSilent)]
                | premGround(List)                      [function, total, symbol(premGround)]
  syntax Bool ::= premApartIn(Facts, List, List)               [function, total, symbol(premApartIn)]
                | eqApartIn(Facts, List, KorePattern)          [function, total, symbol(eqApartIn)]
                | eqsApart(Facts, KorePattern, KorePattern)    [function, total, symbol(eqsApart)]
                | litsApart(Facts, KorePattern, KorePattern)   [function, total, symbol(litsApart)]
  syntax EqJd ::= eqAll(List) [symbol(eqAll)]   // the valuations of two or more splits where the premise holds
                | eqJoin(List, List)        [function, total, symbol(eqJoin)]   // the splits' judgments, the valuations held so far
                | eqJoinStop(List, EvRes)   [function, total, symbol(eqJoinStop)]
  syntax List ::= eqOfEach(List)            [function, total, symbol(eqOfEach)]
                | unmarkEach(List, List)    [function, total, symbol(unmarkEach)]
                | memsOf(List, KorePattern) [function, total, symbol(memsOf)]
  syntax EvRes ::= memberVals(Ctx, Map, List, List)            [function, total, symbol(memberVals)]
                 | memberVal(Ctx, Map, List, Map, KorePattern) [function, total, symbol(memberVal)]
                 | onlyValue(Ctx, List)                        [function, total, symbol(onlyValue)]
                 | twoValues(Why, Match)                       [function, total, symbol(twoValues)]
                 | twoValuesAll(Facts, Why, List)              [function, total, symbol(twoValuesAll)]   // the facts, every term's one-value answer, the terms
                 | pairsEv(Facts, List)                        [function, total, symbol(pairsEv)]
                 | pairsWith(Facts, KorePattern, List)         [function, total, symbol(pairsWith)]
  syntax Bool ::= anyApart(Facts, List)                        [function, total, symbol(anyApart)]
                | apartWithAny(Facts, KorePattern, List)       [function, total, symbol(apartWithAny)]
                | apartPairs(Facts, List)                      [function, total, symbol(apartPairs)]
  syntax List ::= oneElemTerms(Facts, List)                    [function, total, symbol(oneElemTerms)]
  syntax EvRes ::= meetEv(Ctx, EvRes, EvRes) [function, total, symbol(meetEv)]
                 | meetJd(Jd)                [function, total, symbol(meetJd)]
  syntax EvRes ::= memberValAt(Ctx, Map, List, Map, KorePattern, EvArgs)      [function, total, symbol(memberValAt)]
                 | memberValCut(Bool, Ctx, Map, List, Map, KorePattern)       [function, total, symbol(memberValCut)]
                 | cutLinked(KItem)                                           [function, total, symbol(cutLinked)]
  syntax KItem ::= covLink(KorePattern) [symbol(covLink)]   // a Stk item: this application is linked to a covered member
                 | "noApp" [symbol(noApp)]   // no application: topOf and appAt where none stands
  syntax Bool ::= linkCov(Ctx, List, KItem) [function, total, symbol(linkCov)]
  syntax KItem ::= topOf(List) [function, total, symbol(topOf)]
                 | appAt(KorePattern, EvArgs) [function, total, symbol(appAt)]
  syntax List ::= linkPush(Ctx, List, KorePattern, EvArgs) [function, total, symbol(linkPush)]
  syntax EvRes ::= memberValBy(Bool, Ctx, Map, List, Map, KorePattern) [function, total, symbol(memberValBy)]
                 | memberValOf(Bool, Ctx, Map, List, Map, KorePattern, EvArgs) [function, total, symbol(memberValOf)]
  syntax Bool ::= plainFnApp(Ctx, KorePattern) [function, total, symbol(plainFnApp)]
  syntax KorePattern ::= bareRhs(KorePattern) [function, total, symbol(bareRhs)]
  syntax EvArgs ::= evArgsOf(Ctx, Map, List, Map, KorePattern) [function, total, symbol(evArgsOf)]
  syntax Bool ::= selfRef(Ctx, List, KorePattern, EvArgs) [function, total, symbol(selfRef)]
  syntax List ::= distinct(Map, List, List) [function, total, symbol(distinct)]
  syntax Bool ::= readMember(Map, KorePattern, List) [function, total, symbol(readMember)]
  syntax EvRes ::= uncovered(Ctx, KoreSymbolId, KorePatterns) [function, total, symbol(uncovered)]
  syntax EvRes ::= linkRest(Ctx, KoreSymbolId, EvRes)  [function, total, symbol(linkRest)]
                 | linkRestBy(Bool, EvRes)             [function, total, symbol(linkRestBy)]
  syntax Bool ::= linkRootsAt(Ctx, KoreSymbolId, KoreSymbolId, List) [function, total, symbol(linkRootsAt)]
                | linkPathAt(Ctx, KoreSymbolId, KoreSymbolId, List, Set) [function, total, symbol(linkPathAt)]
  syntax Bool ::= linkReach(Ctx, KoreSymbolId) [function, total, symbol(linkReach)]
  syntax Set  ::= linkClose(Ctx, List, Set)    [function, total, symbol(linkClose)]   // to visit, seen
  syntax List ::= linkRoots(Ctx, List)         [function, total, symbol(linkRoots)]
                | bareHeads(Ctx, List)         [function, total, symbol(bareHeads)]
                | bareHeadOf(Ctx, KorePattern) [function, total, symbol(bareHeadOf)]
  syntax Ctx  ::= linkCx(Ctx)                  [function, total, symbol(linkCx)]
  syntax Set  ::= cxLinked(Ctx)                [function, total, symbol(cxLinked)]
  syntax Ctx  ::= linkCxBy(Ctx, Set)           [function, total, symbol(linkCxBy)]
  syntax EvRes ::= uncoveredBy(KoreSymbolId, KorePatterns, Bool, Bool, Bool, Bool) [function, total, symbol(uncoveredBy)]

  // ---- premises
  syntax Jd ::= "jHolds"     [symbol(jHolds)]
              | "jFails"     [symbol(jFails)]
              | jStop(EvRes) [symbol(jStop)]
  syntax Jd ::= jAnd(Jd, Jd) [function, total, symbol(jAnd)]
              | jOr(Jd, Jd)  [function, total, symbol(jOr)]
              | jNot(Jd)     [function, total, symbol(jNot)]
  syntax Bool ::= jNoModel(Jd) [function, total, symbol(jNoModel)]
  syntax PJ ::= pj(Map, Jd) [symbol(pj)]
  syntax PJ ::= conj(Ctx, Map, List, Map, List)               [function, total, symbol(conj)]
              | bindIns(Ctx, Map, List, Map, List, List, Jd)  [function, total, symbol(bindIns)]   // .., Th, to read, the rest, verdict
              | bindTo(Ctx, Map, List, List, List, PJ)        [function, total, symbol(bindTo)]
              | merged(Facts, Map, Map, KorePattern, Why, List, Jd) [function, total, symbol(merged)]   // .., Th2, the term matched, its element's Why, ..
              | judgeRest(Ctx, Map, List, List, PJ)           [function, total, symbol(judgeRest)]
  syntax Jd ::= premOneJd(Why, Ctx, Map, List, Map, KorePattern, List) [function, total, symbol(premOneJd)]   // the one-value Why of the values C reads, .., Th, C, C's free variables
  syntax List ::= conjOf(KorePattern)  [function, total, symbol(conjOf)]
                | conjAll(KorePatterns) [function, total, symbol(conjAll)]
  syntax PJ ::= bound(Map, List, Jd)                      [symbol(bound)]   // a pass's end: Th, the conjuncts left, the verdict
              | conjIn(Ctx, Map, List, Map, List, List)   [function, total, symbol(conjIn)]   // .., Th, the conjuncts, Bs
              | passes(Ctx, Map, List, List, Map, PJ)     [function, total, symbol(passes)]   // .., Bs, Th when the pass began, its result
  syntax List ::= passesEach(Ctx, Map, List, List, Map, List)   [function, total, symbol(passesEach)]
  syntax Map ::= fixLiteral(Map, Map, KorePattern, KorePattern) [function, total, symbol(fixLiteral)]
  syntax Map ::= fixEq(Map, Map, KItem, KItem) [function, total, symbol(fixEq)]   // attributes, Th, the two operands of the \equals
  syntax Map ::= fixLoose(Map, KItem, KItem) [function, total, symbol(fixLoose)]   // Th, the variable fixed, the one fixing it
  syntax PJ ::= bindBy(Bool, Bool, Ctx, Map, List, Map, KorePattern, List, List, Jd) [function, total, symbol(bindBy)]
              | bindOneIn(Ctx, Map, List, Map, KorePattern, KorePattern, List, List, Jd, EvRes) [function, total, symbol(bindOneIn)]   // .., the conjunct read \in(X, T), the conjunct as written, .., T's value
  syntax Bool ::= inOneBindable(Map, KorePattern, KorePattern) [function, total, symbol(inOneBindable)]   // Th, X, T
  syntax PJ ::= bindMirror(Bool, Bool, Ctx, Map, List, Map, KorePattern, KorePattern, List, List, Jd) [function, total, symbol(bindMirror)]   // bindBy's Bools, .., the conjunct read, the conjunct as written, ..
              | bindVars(Bool, Ctx, Map, List, Map, KorePattern, List, List, Jd) [function, total, symbol(bindVars)]   // the first operand valued, .., the conjunct \in(A, B), ..
              | twoWay(Facts, PJ, KorePattern, KorePattern) [function, total, symbol(twoWay)]   // .., the first merge's result, A, B
  syntax Map ::= rebound(Facts, Map, KItem, KItem, Why, KorePattern, Why) [function, total, symbol(rebound)]   // .., Th, V, its new value, its entry's mark, T, T's element's Why
               | reboundBy(Map, KItem, KItem, Why) [function, total, symbol(reboundBy)]   // Th, V, its new value, the new binding's Why
               | fixedOff(Map, KItem)  [function, total, symbol(fixedOff)]   // Th, the variable whose loose mark is taken off
               | seedFixed(Map, Map, List) [function, total, symbol(seedFixed)]   // the conjunction's Th, a pass's Th, the conjunction's variables
  syntax Loose ::= refixed() [symbol(refixed)]   // Th's key: the Set of variables a pass took a loose mark off
                 | touched() [symbol(touched)]   // Th's key: the Set of variables an entry was derived from while loose
                 | looseHeld() [symbol(looseHeld)]   // Th's key: a binding read from a loose entry was put off this pass
                 | looseNow() [symbol(looseNow)]   // Th's key: the passes bind from loose entries now
  syntax Map ::= touchLoose(Map, KItem) [function, total, symbol(touchLoose)]   // Th, the variable an entry is derived from
  syntax Set ::= touchedOf(Map) [function, total, symbol(touchedOf)]
               | bookKeys() [function, total, symbol(bookKeys)]   // the passes' own keys of Th
  syntax Bool ::= looseHeldIn(Ctx, Map, KorePattern) [function, total, symbol(looseHeldIn)]   // .., Th, the conjunct read
                | hasBook(Map) [function, total, symbol(hasBook)]
  syntax PJ ::= rederive(Map, Jd) [symbol(rederive)]   // a pass's Th, to bind the conjunction again from, and its verdict
              | withFirst(Jd, PJ) [function, total, symbol(withFirst)]   // the first run's verdict, the run again's result
              | conjRedo(Ctx, Map, List, Map, List, List, PJ) [function, total, symbol(conjRedo)]   // conjIn's arguments, its passes' result
              | redoPjs(List, List) [function, total, symbol(redoPjs)]   // the items kept, the runs again's items
  syntax List ::= dropRedo(List) [function, total, symbol(dropRedo)]   // a pjs's items without those to run again
                | pjItems(PJ) [function, total, symbol(pjItems)]
                | redoSeeds(Map, List, List, List) [function, total, symbol(redoSeeds)]   // the start Th, the conjunction's variables, the items, the seeds met
                | addSeed(List, Map, Jd) [function, total, symbol(addSeed)]   // the seeds met, a seeded Th, its first-run verdict
                | redoRuns(Ctx, Map, List, List, List, List) [function, total, symbol(redoRuns)]   // .., the conjuncts, Bs, the seeds
                | withFirstEach(Jd, List) [function, total, symbol(withFirstEach)]
  syntax SeedJ ::= seedJ(Map, Jd) [symbol(seedJ)]   // a seeded start Th, the first-run verdict of the splits that seeded it
  syntax Set ::= refixedOf(Map) [function, total, symbol(refixedOf)]   // the variables a pass took a loose mark off
  syntax PJ ::= boundBy(Facts, Map, Match, Jd, KorePattern, Why) [function, total, symbol(boundBy)]   // .., the term matched, ..
              | mergedBy(Bool, Facts, Map, Map, KorePattern, Why, List, Jd) [function, total, symbol(mergedBy)]   // every binding listed, ..
  syntax PJ ::= pjs(List) [symbol(pjs)]   // one PJ per split of a collection pattern's match
  syntax List ::= boundEach(Facts, Map, List, Jd, KorePattern, Why)  [function, total, symbol(boundEach)]
                | bindToEach(Ctx, Map, List, List, List, List)       [function, total, symbol(bindToEach)]
                | judgeEach(Ctx, Map, List, List, List)              [function, total, symbol(judgeEach)]
  syntax Jd ::= twiceHeld(Why, Jd) [function, total, symbol(twiceHeld)]   // the two values' one-value Why, their agreement's verdict
  syntax Jd ::= sameBound(Facts, KItem, KItem) [function, total, symbol(sameBound)]
              | sameReverse(Match, Facts, KItem, KItem) [function, total, symbol(sameReverse)]
  syntax Jd ::= sameOne(Match) [function, total, symbol(sameOne)]
  syntax Loose ::= loose(KItem) [symbol(loose)]   // the variable, an element variable
  syntax VOcc ::= "occNone"   [symbol(occNone)]   // no occurrence of the variable
                | occAt(Why)  [symbol(occAt)]     // its occurrences' Why: noWhy where one is on a one-way path
  syntax VOcc ::= occIn(Facts, KorePattern, KItem, Why)           [function, total, symbol(occIn)]   // facts, the term, the variable, the path's Why
                | occInAll(Facts, KorePatterns, KItem, Why)       [function, total, symbol(occInAll)]
                | occJoin(VOcc, VOcc)                             [function, total, symbol(occJoin)]
  syntax Why ::= looseOf(Map, KItem)                       [function, total, symbol(looseOf)]
               | looseAs(KItem)                            [function, total, symbol(looseAs)]
               | looseIn(Map, List)                        [function, total, symbol(looseIn)]
               | varWhy(Facts, KorePattern, KItem, Why)    [function, total, symbol(varWhy)]   // facts, T, the variable, its element's Why
               | occWhy(VOcc)                              [function, total, symbol(occWhy)]
  syntax Map ::= markLoose(Map, KItem, Why)                [function, total, symbol(markLoose)]
               | markArgs(Facts, Map, KorePatterns, List)  [function, total, symbol(markArgs)]   // facts, Th, the argument patterns, their variables
               | unmarkLoose(Map, List)                    [function, total, symbol(unmarkLoose)]
  syntax List ::= varsOfAll(KorePatterns, List)            [function, total, symbol(varsOfAll)]
                | varsOfL(List, List)                      [function, total, symbol(varsOfL)]
  syntax Jd ::= looseJd(Why, Jd)                           [function, total, symbol(looseJd)]
              | looseFails(Why)                            [function, total, symbol(looseFails)]
  syntax VOcc ::= occInEls(Facts, List, KItem, Why) [function, total, symbol(occInEls)]
                | occInFrames(List, KItem, Why)    [function, total, symbol(occInFrames)]   // the collection's frames, the variable, the path's Why
  syntax Acc ::= twiceArgs(Facts, KorePatterns, KorePatterns, Acc) [function, total, symbol(twiceArgs)]   // facts, the argument patterns, the arguments, matchArgs's verdict
               | twiceBy(Map, Why, PJ)                             [function, total, symbol(twiceBy)]
  syntax PJ ::= argsMerged(Facts, PJ, KorePatterns, KorePatterns)  [function, total, symbol(argsMerged)]
  syntax List ::= freeIn(List, Set) [function, total, symbol(freeIn)]   // the variables listed, those free
  syntax Jd ::= jdg(Ctx, Map, List, Map, KorePattern)       [function, total, symbol(jdg)]
              | jdgOr(Ctx, Map, List, Map, KorePatterns)    [function, total, symbol(jdgOr)]
              | jdOf(PJ)                                    [function, total, symbol(jdOf)]
  syntax Jd ::= jdAny(List) [function, total, symbol(jdAny)]
  syntax Jd ::= jNotAt(Map, KorePattern, Jd) [function, total, symbol(jNotAt)]   // the valuation, P, P's verdict
              | jNotBy(List, Jd)             [function, total, symbol(jNotBy)]   // P's variables the valuation leaves unbound
  syntax List ::= unboundOf(Map, List) [function, total, symbol(unboundOf)]
  syntax List ::= freeVarList(KorePattern, Set)          [function, total, symbol(freeVarList)]
                | freeVarListAt(VarAt, KorePattern, Set) [function, total, symbol(freeVarListAt)]
                | freeVarListAll(List, Set)              [function, total, symbol(freeVarListAll)]
  syntax PJ ::= exScope(Ctx, Map, List, Map, List, List, List) [function, total, symbol(exScope)]   // .., Th, Bs, the conjuncts kept, the conjuncts to read
  syntax PJ ::= exBody(Ctx, Map, List, Map, List, List) [function, total, symbol(exBody)]
  syntax List ::= exNeeds(List) [function, total, symbol(exNeeds)]
                | exFactors(List) [function, total, symbol(exFactors)]
                | exOnly(List) [function, total, symbol(exOnly)]
  syntax Bool ::= exDifferent(Ctx, Map, KorePattern, List) [function, total, symbol(exDifferent)]
                | exOther(Ctx, Map, KorePattern, KorePattern, KorePattern, KoreSort) [function, total, symbol(exOther)]
                | exNamed(Ctx, KItem, KoreSort) [function, total, symbol(exNamed)]
  syntax PJ ::= exApart(Ctx, Map, List, Map, List, List, List, KorePattern, KorePattern)        [function, total, symbol(exApart)]     // .., Th, Bs, Ks, Cs, the conjunct, its binder's new variable
              | exApartBy(Ctx, Map, List, Map, List, List, List, KorePattern, KorePattern, Exp) [function, total, symbol(exApartBy)]   // .., the body renamed
  syntax Jd ::= jdgFloor(Bool, Ctx, Map, List, Map, KoreSort, KoreSort, KorePattern) [function, total, symbol(jdgFloor)]
              | floorTerm(Ctx, KoreSort, EvRes, KorePattern)                      [function, total, symbol(floorTerm)]
              | floorWit(Bool, KorePattern)                                       [function, total, symbol(floorWit)]
              | jdgIff(Bool, Ctx, Map, List, Map, KorePattern)                     [function, total, symbol(jdgIff)]
              | jdgForall(Bool, Ctx, Map, List, Map, KorePattern, KorePattern)     [function, total, symbol(jdgForall)]
  syntax Bool ::= witApart(Facts, KorePattern, KoreSort, Map, List)        [function, total, symbol(witApart)]
                | witIs(Facts, KorePattern, KoreSort, KoreSymbolId, KItem) [function, total, symbol(witIs)]
                | witAt(Facts, KorePattern, KorePattern)                   [function, total, symbol(witAt)]
  syntax Jd ::= sameSets(Facts, EvRes, EvRes)  [function, total, symbol(sameSets)]
              | inSets(Facts, EvRes, EvRes)    [function, total, symbol(inSets)]
              | ceilOf(Facts, EvRes)           [function, total, symbol(ceilOf)]
              | sameTerms(Facts, KorePattern, KorePattern) [function, total, symbol(sameTerms)]
              | someOf(Why)                    [function, total, symbol(someOf)]
              | noneOf(Why)                    [function, total, symbol(noneOf)]
  syntax Bool ::= sameReadTerm(Map, KorePattern, KorePattern) [function, total, symbol(sameReadTerm)]
                | sameReadBy(Map, KorePattern, KorePattern) [function, total, symbol(sameReadBy)]
                | sameReadArgs(Map, KorePatterns, KorePatterns) [function, total, symbol(sameReadArgs)]
  syntax Bool ::= sameBinding(Map, KItem, KItem) [function, total, symbol(sameBinding)]
  syntax Jd ::= inSetsAt(Bool, Facts, EvRes, EvRes) [function, total, symbol(inSetsAt)]   // P an element variable, ..
  syntax Bool ::= isElemVar(KorePattern) [function, total, symbol(isElemVar)]
  syntax KItem ::= "differencesKey" [symbol(differencesKey)]
  syntax List ::= differences(Map) [function, total, symbol(differences)]
  syntax Jd ::= statedDifference(Match, Facts, KorePattern, KorePattern) [function, total, symbol(statedDifference)]
  syntax Bool ::= differsAt(Map, List, KorePattern, KorePattern) [function, total, symbol(differsAt)]
                | differenceInstance(Map, Map, KorePattern, KorePattern, KorePattern, KorePattern) [function, total, symbol(differenceInstance)]
  syntax Map ::= diffBindings(KorePattern, KorePattern, Map) [function, total, symbol(diffBindings)]
               | diffArguments(KorePatterns, KorePatterns, Map) [function, total, symbol(diffArguments)]
  syntax Jd ::= gateJd(Why, Jd) [function, total, symbol(gateJd)]

  // ---------------------------------------------------------------- 8. readings and ends
  syntax Param ::= pNum(Int, String) [symbol(pNum)]
                 | "pBlocks"         [symbol(pBlocks)]
  // pResid(T) is no open point: it marks the application T as a residual (section 7, residual),
  // its one reading the residual's definedness. It is set by a fork of one reading, the one way an
  // evaluation passes a fact up to the readings the rest of the run is under.
                 | pResid(KorePattern) [symbol(pResid)]
  // pLive(I, Id) is no parameter: the readings hold under it the List of the classes of the number
  // of the equation at place I (Id kk:t409-priority-not-numeral) under which the run so far has a
  // model (section 7, [t409-unstated-ends]). pNarrow(I, Id, Ds) is no open point either: a fork of
  // one reading, as pResid's, whose reading is that List; it sets pLive(I, Id), and pAnyNum, so
  // that a second open number is unsupported:eq-non-ground as before. Ds are the no-model ends of the classes it
  // leaves out: where the run under the live classes ends in no model too, every class has none,
  // and the end's id is NOMODEL's over all of them (keptEnd), the left-out classes' first, in the
  // order the classes were evaluated.
                 | pLive(Int, String)  [symbol(pLive)]
                 | pNarrow(Int, String, List) [symbol(pNarrow)]
  // pAnyNum is no parameter: the readings hold under it the place of the equation whose number a
  // reading fixed, so that a second open number is told without reading the keys in an order
  // (keys_list's order is the implementation's).
                 | "pAnyNum"         [symbol(pAnyNum)]
  // The decided defaults (section 3, KDEFAULTS): no fork reads these; a hypothesis naming the
  // default fixes them (section 14), so a second reading of the point is a clash.
                 | "pTotalAttr"      [symbol(pTotalAttr)]
                 | "pInjectiveAttr"  [symbol(pInjectiveAttr)]
                 | "pCtorAttr"       [symbol(pCtorAttr)]
  // pRootInexact: kk:t843-float-root-inexact's point (registry parameter float-root-inexact-rounding,
  // decided nearest-even), fixed by a hypothesis alone (section 14) to the hypothesis read; with none,
  // or with nearest-even, an inexact root is the datum nearest it (hookAtBy, section 9b's nearBy).
                 | "pRootInexact"    [symbol(pRootInexact)]
  syntax Map ::= withParam(Map, Param, KItem) [function, total, symbol(withParam)]
  syntax String ::= entryOf(Param) [function, total, symbol(entryOf)]
  syntax KItem ::= withReading(KItem, Param, KItem) [function, symbol(withReading)]
  syntax Param ::= "pMarkLog" [symbol(pMarkLog)]   // the marks the forks made, in order, each with its predicates
  syntax KItem ::= markAt(Param, KItem, List) [symbol(markAt)]   // the fork's parameter, its reading, the predicates it was made under
  syntax List ::= markLog(Map)      [function, total, symbol(markLog)]
                | predsOf(CondSet)  [function, total, symbol(predsOf)]
  syntax Param ::= markKey(Param)   [function, total, symbol(markKey)]
  syntax Bool ::= markHolds(List, List) [function, total, symbol(markHolds)]
  syntax Map ::= markLogged(Map, Param, KItem, CondSet) [function, total, symbol(markLogged)]
               | branchSg(Map, CondSet)                 [function, total, symbol(branchSg)]
               | marksDropped(Map, List)                [function, total, symbol(marksDropped)]
               | marksKept(Map, List, List)             [function, total, symbol(marksKept)]
               | marksAll(Map)                          [function, total, symbol(marksAll)]
               | marksAllBy(Map, List)                  [function, total, symbol(marksAllBy)]
               | markKept(Bool, Map, Param, KItem)      [function, total, symbol(markKept)]
  syntax List ::= numReadings(EqAx, List, Map)  [function, total, symbol(numReadings)]
                | addInt(List, Int)             [function, total, symbol(addInt)]
                | siblingNums(EqAx, List, Map)  [function, total, symbol(siblingNums)]
                | sortInts(List, List)          [function, total, symbol(sortInts)]
                | insertInt(Int, List)          [function, total, symbol(insertInt)]
                | classes(List)                 [function, total, symbol(classes)]
                | between(List)                 [function, total, symbol(between)]
                | asIntOf(List)                 [function, total, symbol(asIntOf)]
                | signedInt(String)             [function, total, symbol(signedInt)] | signedIntOf(String, String) [function, total, symbol(signedIntOf)]
                | allInts(List, List)           [function, total, symbol(allInts)]
  syntax RunEnd ::= endsOf(Param, List)              [function, total, symbol(endsOf)]
  syntax RunEnd ::= narrowEnd(RunEnd, List) [function, total, symbol(narrowEnd)]
  syntax Bool ::= isNoModelEnd(RunEnd) [function, total, symbol(isNoModelEnd)]

  // ---------------------------------------------------------------- NOMODEL
  syntax RunEnd ::= keptEnd(RunEnd, List)       [function, total, symbol(keptEnd)]
                  | noModelKept(Set, List)      [function, total, symbol(noModelKept)]

  // ================================================================ 9. hooks: the INT and BOOL hooks (H0, H1, H2)
  syntax KoreString ::= koreString(String) [function, total, hook(STRING.string2token), symbol(koreString)]
  syntax Map ::= sortAttrs(List, Map) [function, total, symbol(sortAttrs)]   // a List of KoreSentence
  syntax Bool ::= hookIs(Map, KoreSymbolId, String) [function, total, symbol(hookIs)]
                | hooksAre(List, String, Bool)      [function, total, symbol(hooksAre)]   // attributes, H, one seen
                | hooksAreAt(Bool, KoreApp, List, String, Bool) [function, total, symbol(hooksAreAt)]   // A is a hook attribute, A, the rest, H, one seen
                | hookAttrIs(KoreApp, String)       [function, total, symbol(hookAttrIs)]
  syntax Bool ::= hookIsIdx(Map, KoreSymbolId, String, KItem) [function, total, symbol(hookIsIdx)]   // At, N, H, hookIdx's entry
  syntax Bool ::= domainSort(Map, KoreSort, String)                    [function, total, symbol(domainSort)]
                | h1Sym(Map, Map, KoreSymbolId)                        [function, total, symbol(h1Sym)]
                | sigPasses(Map, KItem, HookSig)                     [function, total, symbol(sigPasses)]
  syntax EvRes ::= evAppAt(Bool, SymKind, Ctx, Map, List, Map, KoreSymbolId, KorePatterns) [function, total, symbol(evAppAt)]
  syntax IntLit ::= intVal(Int)  [symbol(intVal)]
                  | "noIntLit"   [symbol(noIntLit)]
  syntax IntLit ::= intLit(String)            [function, total, symbol(intLit)]
                  | signedLit(String, String) [function, total, symbol(signedLit)]   // the first character, the rest
                  | digitsLit(String, Bool)   [function, total, symbol(digitsLit)] | escLit(Bool, String) [function, total, symbol(escLit)]   // the digits, negated; whether a backslash stands, the text
  syntax EvRes ::= hookApp(Ctx, KoreSymbolId, EvArgs)         [function, total, symbol(hookApp)]
                 | hookBy(Bool, String, KoreSort, HArgs)      [function, total, symbol(hookBy)]
  syntax KoreSort ::= resultOf(SymDecl) [function, total, symbol(resultOf)]
  syntax KoreSort ::= resultIn(KItem) [function, total, symbol(resultIn)]
  syntax EvRes ::= declEv(KItem, EvRes) [function, total, symbol(declEv)]
  syntax EvRes ::= "evHookNoValueStated"                   [symbol(evHookNoValueStated)]
                 | hookNoValueIn(Bool, Bool, Bool, Bool, EvRes)  [function, total, symbol(hookNoValueIn)]   // the one value stated, F a total function with no sentence written, the one value functional{}()'s alone (KDC1345, below), F a total function with its sentence written (KDHOOKTOTAL), the marker
                 | hookNoValueBy(Bool, Bool)               [function, total, symbol(hookNoValueBy)]
                 | totalBeside(Bool, EvRes)                [function, total, symbol(totalBeside)]
  syntax Bool ::= totalWritten(Facts, KoreSymbolId, KoreSorts) [function, total, symbol(totalWritten)]   // the facts, F, the instance's sorts (none at a plain symbol)
  syntax Bool ::= totalUnwritten(Facts, KoreSymbolId, KoreSorts) [function, total, symbol(totalUnwritten)]   // the facts, F, the instance's sorts (none at a plain symbol)
  syntax EvRes ::= "evHookNoValueDecided"               [symbol(evHookNoValueDecided)]
                 | hookNoValueDecBy(Bool, Bool, Bool)   [function, total, symbol(hookNoValueDecBy)]   // the one value stated, F a total function, the one value functional{}()'s alone
  syntax Bool ::= fnAxiomAlone(Facts, KoreSymbolId, KoreSorts) [function, total, symbol(fnAxiomAlone)]   // the facts, F, the instance's sorts (none at a plain symbol)
  syntax EvRes ::= "evHookRest" [symbol(evHookRest)]
                 | hookRestBy(KoreSymbolId, KorePatterns, EvRes) [function, total, symbol(hookRestBy)]
  syntax EvRes ::= "evHookUnnamed" [symbol(evHookUnnamed)]
  syntax EvRes ::= "evHookHeld" [symbol(evHookHeld)]
  syntax HVal ::= "hDeclSilent" [symbol(hDeclSilent)]
  syntax EvRes ::= "evHookDeclSilent" [symbol(evHookDeclSilent)]
                 | declSilentEv(Bool, EvRes) [function, total, symbol(declSilentEv)]   // the one-value fact written, the answer
  syntax KorePattern ::= intDv(KoreSort, Int) [function, total, symbol(intDv)]

  // ---------------------------------------------------------------- a BOOL hook's own sentences (HOOKEQB)
  // hookEqFalse is read (hbFalseIn: nomodel t340 where a run applies F); the other four record a no
  // model no rule answers (blind round 3's B3HC-05; kore-hooks.k, the HOOKEQB note of section 9).
  syntax EqAx ::= "hookEqFalse" [symbol(hookEqFalse)]   // on F's list, where a hook's own sentence is false of the hook (t340)
                | "hookEqVoid"  [symbol(hookEqVoid)]    // on F's list, where one side of a hook's own sentence has no value and the other one (t35's absence; at a ground sentence its no model is t836's, Q39)
                | "hookEqDiv"   [symbol(hookEqDiv)]     // on F's list, where one side has no value by a zero divisor and the other one (t31's absence, HOOKSUP2; its no model t836's, Q39)
                | "hookEqStrict" [symbol(hookEqStrict)] // on F's list, where one side has no value through an application and the other one (t30; T30)
                | "hookEqBit"   [symbol(hookEqBit)]     // on F's list, where one side has no value by t201's stated absence and the other one (t201; HOOKREAD-B2)
  syntax HbEq ::= "hbHolds" [symbol(hbHolds)]
                | "hbFails" [symbol(hbFails)]   // false at a valuation: two values (t340)
                | "hbVoids" [symbol(hbVoids)]   // false at a valuation: no value against a value (t35)
                | "hbBoth"  [symbol(hbBoth)]    // false both ways, at two valuations or two sentences
                | hbDivs(Bool, Bool) [symbol(hbDivs)]   // false at a valuation: no value by a zero divisor against a value (t31's absence; t836's no model, Q39), and whether t340's, t35's falsity too (HOOKSUP2)
                | hbStrict(Set)      [symbol(hbStrict)] // false at a valuation: no value through an application (T30), or by t201's stated absence (HOOKREAD-B2), against a value; the ids of the entries stating each falsity met
                | "hbOpen"  [symbol(hbOpen)]
  syntax HbSift ::= hbSifted(List, Bool) [symbol(hbSifted)]   // the sentences kept, one false
  syntax HbVals ::= hbVals(List)  [symbol(hbVals)]
                  | "hbNoVals"    [symbol(hbNoVals)]
  syntax Map ::= hbKeep(Map, Map, Map, Map)                       [function, total, symbol(hbKeep)]   // f |-> its eqn List, the equation axioms, attributes, symbols
               | hbKeepKeys(Map, Map, Map, Map, List)             [function, total, symbol(hbKeepKeys)]
               | hbKeepAt(Bool, Map, Map, Map, Map, KoreSymbolId) [function, total, symbol(hbKeepAt)]
               | hbSet(Map, KoreSymbolId, HbSift)                 [function, total, symbol(hbSet)]
               | hbSetTo(Map, KoreSymbolId, List)                 [function, total, symbol(hbSetTo)]
  syntax List ::= hbMark(Bool, EqAx)                  [function, total, symbol(hbMark)]
  syntax Bool ::= hbHookSym(Map, Map, KoreSymbolId) [function, total, symbol(hbHookSym)]   // symbols, attributes
                | boolHook(String)                    [function, total, symbol(boolHook)]
                | intTotalHook(String)                [function, total, symbol(intTotalHook)]
                | intDivHook(String)                  [function, total, symbol(intDivHook)]
                | intBitHook(String)                  [function, total, symbol(intBitHook)]
                | hbListHook(String)                  [function, total, symbol(hbListHook)]
                | hbSetHook(String)                   [function, total, symbol(hbSetHook)]
                | hbFalseIn(List)                     [function, total, symbol(hbFalseIn)]
                | hbHasMark(List, EqAx)               [function, total, symbol(hbHasMark)]
                | hb340(HbEq)                         [function, total, symbol(hb340)]
                | hb35(HbEq)                          [function, total, symbol(hb35)]
                | hb31(HbEq)                          [function, total, symbol(hb31)]
                | hbVarsOk(Map, List)                 [function, total, symbol(hbVarsOk)]
                | hbVarsOwn(Map, List)                [function, total, symbol(hbVarsOwn)]   // the sentence's own: Bool's or Int's
  syntax Int ::= hbIntVars(Map, List) [function, total, symbol(hbIntVars)]   // how many are of a sort hooked INT.Int
  syntax HbEq ::= hbSeed(Int)         [function, total, symbol(hbSeed)]
  syntax HbEq ::= hpTopBy(Bool, Map, Map, HbRk, KoreSymbolId, KorePatterns, KorePattern, KorePattern, List)     [function, total, symbol(hpTopBy)]   // whether the premise is \top, .., the variables
                | hpRead(List, Int, Map, Map, HbRk, KoreSymbolId, KorePatterns, KorePattern, KorePattern, List)     [function, total, symbol(hpRead)]   // the counts, the size, .., the variables
                | hpBy(Bool, List, Int, Map, Map, HbRk, KoreSymbolId, KorePatterns, KorePattern, KorePattern, List) [function, total, symbol(hpBy)]   // whether read by the bound, the counts, the size, .., the variables
                | hbWitness(Bool, Map, Map, HbRk, KoreSymbolId, KorePatterns, KorePattern, KorePattern, List)      [function, total, symbol(hbWitness)]   // whether the witnesses' reads are within the cap, .., the variables
  syntax Bool ::= hbReadsOk(List, Int, Int) [function, total, symbol(hbReadsOk)]   // the variables, the valuations read, the sentence's size
  syntax Int ::= hbReadMax()               [function, total, symbol(hbReadMax)]
               | hbSize(List)              [function, total, symbol(hbSize)]      // the patterns left
               | hbSizeIf(List, List)      [function, total, symbol(hbSizeIf)]    // the variables, the patterns
               | hbNodeSize(KorePattern)   [function, total, symbol(hbNodeSize)]
               | hbValCount(Map, List)     [function, total, symbol(hbValCount)]  // attributes, the variables
               | hpGridSize(List, Int)     [function, total, symbol(hpGridSize)]  // the counts, the product so far
               | hpPasses(HbRk)            [function, total, symbol(hpPasses)]
  syntax HbEq ::= hpFirst(HbRk, HbEq, Int, Map, Map, List, KoreSymbolId, KorePatterns, KorePattern, KorePattern) [function, total, symbol(hpFirst)]   // the restriction, the first verdict other than holds, the seed, .., the grid, ..
                | hpProof(HbEq, Map, Map, HbRk, List, KoreSymbolId, KorePatterns, KorePattern, KorePattern, List) [function, total, symbol(hpProof)]   // the written sentence's verdict on the grid, .., the grid, .., the variables
                | hpRaw(Map, Map, List, KorePattern, KorePattern, HbEq)                                          [function, total, symbol(hpRaw)]   // the valuations left, F(T1..Tn), the right side
  syntax Bool ::= hpTop(KorePattern)   [function, total, symbol(hpTop)]
                | hpGridOk(List, Int)  [function, total, symbol(hpGridOk)]   // the counts, the grid's size so far
  syntax List ::= hpNs(Map, Map, KorePattern, KorePattern, List) [function, total, symbol(hpNs)]   // attributes, symbols, F(T1..Tn), the right side, the variables
                | hpRhos(List, List)                             [function, total, symbol(hpRhos)]   // the variables, their counts
                | hpPts(Int, Int)                                [function, total, symbol(hpPts)]
  syntax Int ::= hpN(Int, Int)                                   [function, total, symbol(hpN)]   // the larger degree, the smaller
               | hpDeg(Map, Map, KorePattern, KorePattern)        [function, total, symbol(hpDeg)]   // attributes, symbols, the variable, the term
               | hpLit(HVal)                                     [function, total, symbol(hpLit)]
               | hpDegApp(String, Int, Int)                      [function, total, symbol(hpDegApp)]
  syntax HbSift ::= hbSiftOf(Map, Map, Map, List, List, Bool)              [function, total, symbol(hbSiftOf)]   // attributes, symbols, the equation axioms, to read, kept, one false
                  | hbSiftBy(HbEq, EqAx, Map, Map, Map, List, List, Bool)  [function, total, symbol(hbSiftBy)]
  syntax HbEq ::= hbEqn(Map, Map, HbRk, EqAx)                                                          [function, total, symbol(hbEqn)]
                | hbEqnVs(Map, Map, HbRk, KoreSymbolId, KorePatterns, KorePattern, KorePattern, List)       [function, total, symbol(hbEqnVs)]   // its variables
                | hbEqnBy(Bool, Map, Map, HbRk, KoreSymbolId, KorePatterns, KorePattern, KorePattern, List) [function, total, symbol(hbEqnBy)]
  // A sentence's heads and literals, read once (hbMemoIn): kept in At under hbMemoKey.
  syntax HbMemo ::= hbMemo(Map, Map)                             [symbol(hbMemo)]   // head |-> hbHookSym's Bool, \dv |-> litOf's DvLit
                  | hbMemoWalk(Map, Map, List, Map, Map)         [function, total, symbol(hbMemoWalk)]   // attributes, symbols, to visit, the heads, the literals
                  | hbMemoNode(Map, Map, KorePattern, List, Map, Map) [function, total, symbol(hbMemoNode)]
  syntax KItem  ::= "hbMemoKey"                                  [symbol(hbMemoKey)]
  syntax Map    ::= hbMemoIn(Map, Map, List)                     [function, total, symbol(hbMemoIn)]     // attributes, symbols, the sentence's patterns
                  | hbMemoHead(Map, Map, KoreSymbolId, Map)      [function, total, symbol(hbMemoHead)]
                  | hbMemoLit(Map, KoreSort, KoreString, Map)    [function, total, symbol(hbMemoLit)]
  syntax Bool   ::= hbSymOf(Map, Map, KoreSymbolId)              [function, total, symbol(hbSymOf)]      // attributes, symbols, the head: hbHookSym's value
                  | hbSymBy(KItem, Map, Map, KoreSymbolId)       [function, total, symbol(hbSymBy)]      // At's hbMemoKey entry (hbMemoKey itself at none), ..
                  | hbSymIs(KItem, Map, Map, KoreSymbolId)       [function, total, symbol(hbSymIs)]      // the head's entry (hbMemoKey at none), ..
  syntax DvLit  ::= hbLitOf(Map, KoreSort, KoreString)           [function, total, symbol(hbLitOf)]      // attributes, the \dv's sort and text: litOf's value
                  | hbLitBy(KItem, Map, KoreSort, KoreString)    [function, total, symbol(hbLitBy)]
                  | hbLitIs(KItem, Map, KoreSort, KoreString)    [function, total, symbol(hbLitIs)]
  syntax HbEq ::= hbAll(Map, Map, HbRk, List, KoreSymbolId, KorePatterns, KorePattern, KorePattern, HbEq)   [function, total, symbol(hbAll)]    // the valuations left
                | hbAt(Map, Map, Map, HbRk, KoreSymbolId, KorePatterns, KorePattern, KorePattern)           [function, total, symbol(hbAt)]     // one valuation
                | hbAtBy(HVal, HVal, HVal) [function, total, symbol(hbAtBy)]   // the premise, F(T1..Tn), the right side
                | hbRanked(HbEq, Map, Map, Map, HbRk) [function, total, symbol(hbRanked)]   // the written sentence's verdict at one valuation, attributes, symbols, the valuation
                | hbBelowBy(HbEq, HVal)              [function, total, symbol(hbBelowBy)]   // the written verdict, whether an equation of a smaller number applies there
                | hbSame(Bool)             [function, total, symbol(hbSame)]
                | hbJoin(HbEq, HbEq)       [function, total, symbol(hbJoin)]
                | hbJoinBy(Bool, Bool, HbEq, HbEq) [function, total, symbol(hbJoinBy)]   // false two values somewhere, no value against one somewhere
                | hbJoinDiv(Bool, Bool, Bool, HbEq, HbEq) [function, total, symbol(hbJoinDiv)]   // t31's falsity somewhere, then as hbJoinBy
  syntax List ::= hbRhos(Map, List)            [function, total, symbol(hbRhos)]   // attributes, the variables: their valuations (hbDomOf)
                | hbExtend(KItem, List, List)  [function, total, symbol(hbExtend)]   // the variable, its values, the valuations so far
                | hbExtendAt(KItem, List, Map) [function, total, symbol(hbExtendAt)]
                | hbDomOf(Map, KItem)          [function, total, symbol(hbDomOf)]   // attributes, a variable: the values it is read at
                | hbDomBy(Bool, Bool)          [function, total, symbol(hbDomBy)]   // of Bool's sort, of Int's
                | hbVarsIn(List, Set, List)                     [function, total, symbol(hbVarsIn)]   // to visit, seen, found
                | hbVarsAt(VarAt, KorePattern, List, Set, List) [function, total, symbol(hbVarsAt)]
  syntax HVal ::= hbTerm(Map, Map, Map, KorePattern)  [function, total, symbol(hbTerm)]   // attributes, symbols, the valuation
                | hbPred(Map, Map, Map, KorePattern)  [function, total, symbol(hbPred)]
                | hbConj(Map, Map, Map, KorePatterns) [function, total, symbol(hbConj)]
                | hbAnd(HVal, HVal)                   [function, total, symbol(hbAnd)]
                | hbEqv(HVal, HVal)                   [function, total, symbol(hbEqv)]
                | hbVar(Map, KorePattern)             [function, total, symbol(hbVar)]
                | hbLit(DvLit)                        [function, total, symbol(hbLit)]
                | hbApp(Bool, String, HbVals)         [function, total, symbol(hbApp)]
                | hbAppBy(Bool, String, List)         [function, total, symbol(hbAppBy)]   // a LIST hook of hbListHook, the hook, the values
                | hbList(String, List)                [function, total, symbol(hbList)]
                | hSeq(List)                          [symbol(hSeq)]   // a list value: its items in order (HOOKEQ4)
                | hSet(List)                          [symbol(hSet)]   // a set value: its items, each once, as written (HOOKEQSET)
                | "hVoid"                             [symbol(hVoid)]  // an application with no value (HOOKEQSET)
                | "hWit"                              [symbol(hWit)]   // one element of KItem's carrier, unnamed, one only with itself (HOOKEQSET)
                | "hDivNone"                          [symbol(hDivNone)]   // an application of a division hook at a zero divisor: no value (t31; HOOKSUP2)
                | hbIntVal(Bool, HVal)                [function, total, symbol(hbIntVal)]   // whether a division hook of intDivHook, its hookValue
                | hbBitVal(Bool, HVal)                [function, total, symbol(hbBitVal)]   // whether a bit-range hook of intBitHook, its hookValue (HOOKREAD-B2)
                | hsConcat(Bool, List, List)          [function, total, symbol(hsConcat)]   // whether the two sets have no item in common, their items
                | hAbs(Set)                           [symbol(hAbs)]   // an application with no value because an argument has none (T30), or a bit-range hook's where t201 states none (HOOKREAD-B2): the ids of the entries stating it
                | hStrict(Set)                        [function, total, symbol(hStrict)]   // an application at an argument with no value: the arguments' absence ids
  syntax HbVals ::= hbTerms(Map, Map, Map, KorePatterns) [function, total, symbol(hbTerms)]
                  | hbCons(HVal, HbVals)                 [function, total, symbol(hbCons)]
                  | hbAbsArgs(Set)                       [symbol(hbAbsArgs)]   // an argument with no value: the ids of the entries stating each absence (T30)
  syntax Set ::= hbAbsOf(HbVals)  [function, total, symbol(hbAbsOf)]
               | hbIdsOf(HbEq)   [function, total, symbol(hbIdsOf)]     // a verdict: the entries stating its falsity
  syntax Bool ::= hbIsNone(HVal)  [function, total, symbol(hbIsNone)]    // no value: hDivNone, hVoid or hAbs
                | hbIsAbs(HVal)   [function, total, symbol(hbIsAbs)]
                | hbHasVal(HVal)  [function, total, symbol(hbHasVal)]    // one element: a Boolean, an integer, a list or a set
                | hbIsStrict(HbEq) [function, total, symbol(hbIsStrict)]
  syntax HbEq ::= hbJoinCarry(Bool, HbEq, HbEq) [function, total, symbol(hbJoinCarry)]   // whether either is hbStrict
  syntax String ::= hooksStrictEntry() [function, total, symbol(hooksStrictEntry)]
  syntax EvRes ::= hbFalseBy(Bool, EvRes) [function, total, symbol(hbFalseBy)]
  syntax String ::= hookEqValues() [function, total, symbol(hookEqValues)]
  syntax Bool ::= allTop(List) [function, total, symbol(allTop)]
  syntax HbRk ::= "hbRankOpen"              [symbol(hbRankOpen)]
                | hbBelow(KorePatterns, List) [symbol(hbBelow)]   // f's arguments, f's equation axioms of a smaller number
                | hbRankOf(Map, Map, Int)                [function, total, symbol(hbRankOf)]   // attributes, Ex, the place
                | hbRankKeys(Map, Int, List)             [function, total, symbol(hbRankKeys)]
                | hbRankIn(List, Int, List, Map, List)   [function, total, symbol(hbRankIn)]   // to search, the place, f's equation axioms, Ex, the keys left
                | hbRankBy(EqAx, List)                   [function, total, symbol(hbRankBy)]
                | hbBelowOf(EqAx, List, List)            [function, total, symbol(hbBelowOf)]  // the axiom, to read, smaller
  syntax HbRk ::= eqRankAt(Map, KorePattern, Int) [function, total, symbol(eqRankAt)]   // Ex, the left side, the place
  syntax EqRestr ::= "restNone" [symbol(restNone)] | "restNothing" [symbol(restNothing)] | "restOpen" [symbol(restOpen)]
                   | "restAbsent" [symbol(restAbsent)]   // no equation axiom met (joinRestr's unit)
                   | eqRestrStatic(HbRk)          [function, total, symbol(eqRestrStatic)]
                   | joinRestr(EqRestr, EqRestr)  [function, total, symbol(joinRestr)]
  syntax Bool ::= anyTopSib(List)                 [function, total, symbol(anyTopSib)]
  syntax EqJd ::= rankedJd(Ctx, Map, List, EqAx, KorePatterns)           [function, total, symbol(rankedJd)]
                | rankedAt(Ctx, Map, List, Int, KorePattern, KorePatterns, KorePatterns, EqJd) [function, total, symbol(rankedAt)]
                | rankedBy(Ctx, Map, List, Map, KorePattern, HbRk)       [function, total, symbol(rankedBy)]   // .., Th, f(T1..Tn), its rank
                | rankedArgs(Ctx, Map, List, Map, KorePatterns, List)    [function, total, symbol(rankedArgs)]   // .., f's arguments at Th, the siblings
                | rankedSibs(Ctx, Map, List, Map, KorePatterns, List, EqJd) [function, total, symbol(rankedSibs)]   // .., the arguments' values, the siblings left, a stop met
  syntax RankMark ::= rankMark(Int) [symbol(rankMark)]
  syntax Map ::= directBindings(Facts, KorePatterns, KorePatterns, Map) [function, total, symbol(directBindings)]
  syntax List ::= rankedEach(Ctx, Map, List, KorePattern, HbRk, List) [function, total, symbol(rankedEach)]   // .., f(T1..Tn), its rank, the valuations
  syntax HbRk ::= eqRankOff(Set, Int, HbRk) [function, total, symbol(eqRankOff)]
  syntax Bool ::= rankedElems(Facts, KorePatterns)   [function, total, symbol(rankedElems)]
  syntax Bool ::= rankedNoAnd(KorePattern)         [function, total, symbol(rankedNoAnd)]
                | rankedNoAnds(KorePatterns)       [function, total, symbol(rankedNoAnds)]
  syntax EqJd ::= rankedSib(EqJd, EqJd) [function, total, symbol(rankedSib)]   // this sibling's verdict, the rest's
  syntax Bool ::= rankedStop(EqJd) [function, total, symbol(rankedStop)]
  syntax HVal ::= hbBelowAt(Map, Map, Map, HbRk)                        [function, total, symbol(hbBelowAt)]   // attributes, symbols, the valuation, the rank
                | hbSibs(Map, Map, HbVals, List)                        [function, total, symbol(hbSibs)]      // the arguments' values, the siblings
                | hbSibVs(Map, Map, HbVals, KorePatterns, KorePattern, List)   [function, total, symbol(hbSibVs)]   // .., the sibling's arguments, premise, variables
                | hbSib(Map, Map, HbVals, KorePatterns, KorePattern, List)     [function, total, symbol(hbSib)]     // .., its valuations left
                | hbArgsEq(HbVals, HbVals) [function, total, symbol(hbArgsEq)]
                | hbOr(HVal, HVal)         [function, total, symbol(hbOr)]
  syntax Bool ::= hbValsEq(List, List) [function, total, symbol(hbValsEq)]
                | hbValEq(HVal, HVal)  [function, total, symbol(hbValEq)]
  syntax List ::= hsNotIn(List, Set) [function, total, symbol(hsNotIn)]   // the items, those to leave out
  syntax HVal ::= hbInAt(Map, Map, Map, HVal, KorePattern) [function, total, symbol(hbInAt)]   // attributes, symbols, the valuation, X's value, the set
                | hbInAll(Map, Map, Map, HVal, List)      [function, total, symbol(hbInAll)]  // .., the set's conjuncts other than \top, two or more
  syntax Bool ::= hbTopP(KorePattern) [function, total, symbol(hbTopP)]
  syntax String ::= setOverlapEntry() [function, total, symbol(setOverlapEntry)]
  syntax String ::= intDivEntry() [function, total, symbol(intDivEntry)]
  syntax String ::= intBitEntry() [function, total, symbol(intBitEntry)]

  // ---------------------------------------------------------------- a collection concatenation's own order sentences (HOOKEQC)
  syntax Map ::= ccKeep(Map, Map, Map)                       [function, total, symbol(ccKeep)]   // f |-> its eqn List, attributes, symbols
               | ccKeepKeys(Map, Map, Map, List)             [function, total, symbol(ccKeepKeys)]
               | ccKeepAt(Bool, Map, Map, Map, KoreSymbolId) [function, total, symbol(ccKeepAt)]
               | ccSet(Map, KoreSymbolId, List)              [function, total, symbol(ccSet)]
  syntax List ::= ccSift(Map, Map, KoreSymbolId, List)        [function, total, symbol(ccSift)]   // attributes, symbols, F, its list
  syntax Bool ::= ccConcat(Map, Map, KoreSymbolId)            [function, total, symbol(ccConcat)]   // symbols, attributes
                | ccConcatHook(String)                        [function, total, symbol(ccConcatHook)]
                | ccOrder(Map, Map, KoreSymbolId, KItem)      [function, total, symbol(ccOrder)]
                | ccShape(Map, Map, KoreSymbolId, KorePatterns, KorePattern) [function, total, symbol(ccShape)]
                | ccUnitL(Map, Map, KoreSymbolId, KorePattern, KorePattern, KorePattern) [function, total, symbol(ccUnitL)]
                | ccUnitR(Map, Map, KoreSymbolId, KorePattern, KorePattern, KorePattern) [function, total, symbol(ccUnitR)]
                | ccAssocL(KoreSymbolId, KorePattern, KorePattern, KorePattern) [function, total, symbol(ccAssocL)]
                | ccAssocR(KoreSymbolId, KorePattern, KorePattern, KorePattern) [function, total, symbol(ccAssocR)]
                | ccUnit(Map, Map, KoreSymbolId, KoreSymbolId) [function, total, symbol(ccUnit)]   // symbols, attributes, F, U
                | ccSameResult(Map, KoreSymbolId, KoreSymbolId) [function, total, symbol(ccSameResult)]
                | ccSameDecl(KItem, KItem)                      [function, total, symbol(ccSameDecl)]   // F's entry, U's entry
                | ccVar(KorePattern)                          [function, total, symbol(ccVar)]
  syntax String ::= ccUnitHook(String) [function, total, symbol(ccUnitHook)]   // a concat hook's unit hook

  // ---------------------------------------------------------------- KEQUAL.ite's own sentences, per sentence (ITEINST2)
  syntax Bool ::= iteHead(Map, Map, KorePattern)                         [function, total, symbol(iteHead)]   // attributes, symbols, the left operand
                | iteTrue(Map, Map, KorePattern, KorePattern, KorePattern) [function, total, symbol(iteTrue)]   // .., the premise, the left operand, the right side
                | iteVarsOk(List)                                      [function, total, symbol(iteVarsOk)]
                | iteAll(Map, Map, List, KorePatterns, KorePattern, KorePattern) [function, total, symbol(iteAll)]   // the valuations left
                | iteAtRho(Map, Map, Map, KorePatterns, KorePattern, KorePattern) [function, total, symbol(iteAtRho)]
                | iteAtBy(Map, Map, Map, IteP, KorePattern, KorePattern, KorePattern, KorePattern) [function, total, symbol(iteAtBy)]   // .., the premise read, C, X, Y, the right side
                | iteBranch(Map, Map, Map, Map, HVal, KorePattern, KorePattern, KorePattern) [function, total, symbol(iteBranch)]
                | iteSame(Map, Map, Map, Map, KorePattern, KorePattern) [function, total, symbol(iteSame)]
                | iteSameVal(HVal, HVal)                               [function, total, symbol(iteSameVal)]
  syntax List ::= iteBoolVars(Map, List)                               [function, total, symbol(iteBoolVars)]
  syntax IteP ::= ipOk(Bool, Map) [symbol(ipOk)]   // the premise holds or fails there, the variables read as others
                | "ipOpen"        [symbol(ipOpen)]
                | itePrem(Map, Map, Map, KorePattern, Map)    [function, total, symbol(itePrem)]   // attributes, symbols, the valuation, a conjunct, X |-> V
                | iteConj(Map, Map, Map, KorePatterns, Map)   [function, total, symbol(iteConj)]
                | ipAnd(IteP, Map, Map, Map, KorePatterns)    [function, total, symbol(ipAnd)]
                | ipAfterOpen(IteP)                           [function, total, symbol(ipAfterOpen)]
                | ipBind(Map, KorePattern, KorePattern)       [function, total, symbol(ipBind)]
                | ipHb(HVal, Map)                             [function, total, symbol(ipHb)]
  syntax KorePattern ::= iteRen(Map, KorePattern)             [function, total, symbol(iteRen)]

  // ---------------------------------------------------------------- KEQUAL's own ground sentences (KEQREAD)
  syntax Map ::= keqKeep(Map, Facts, Map, Map, Map)                       [function, total, symbol(keqKeep)]       // f |-> its eqn List, the facts, the equation axioms as written, attributes, symbols
               | keqKeepKeys(Map, Facts, Map, Map, Map, List)             [function, total, symbol(keqKeepKeys)]
               | keqKeepAt(Bool, Map, Facts, Map, Map, Map, KoreSymbolId) [function, total, symbol(keqKeepAt)]
  syntax HbSift ::= keqSiftOf(Facts, Map, Map, Map, List, List, Bool)         [function, total, symbol(keqSiftOf)]   // the facts, Ex, attributes, symbols, to read, kept, one false
                  | keqSiftBy(HbEq, EqAx, Facts, Map, Map, Map, List, List, Bool) [function, total, symbol(keqSiftBy)]
  syntax HbEq ::= keqEqn(Facts, Map, Map, HbRk, EqAx)                                               [function, total, symbol(keqEqn)]
                | keqEqnBy(Bool, Facts, Map, Map, HbRk, KoreSymbolId, KorePatterns, KorePattern, KorePattern) [function, total, symbol(keqEqnBy)]   // ground, ..
  syntax HVal ::= keqVal(String, HArgs) [function, total, symbol(keqVal)]   // the hook, keqArgs' verdict
  syntax Bool ::= keqHookSym(Map, Map, KoreSymbolId) [function, total, symbol(keqHookSym)]   // symbols, attributes
  syntax Bool ::= keqGround(Map, Map, KItem) [function, total, symbol(keqGround)]   // symbols, attributes, an item of F's list

  // ---------------------------------------------------------------- the library's own lemmas over its hooks (HOOKKEPT)
  syntax Map ::= plKeep(Map, Map, Map, Map)        [function, total, symbol(plKeep)]   // f |-> its eqn List, the equation axioms, attributes, symbols
               | plDrop(Map, Set, List)            [function, total, symbol(plDrop)]   // .., the numbers proven, the keys
  syntax List ::= plDropL(List, Set)               [function, total, symbol(plDropL)]
                | plBindsC(List, List, List)       [function, total, symbol(plBindsC)]  // the premise's conjuncts, the Xi left, the Vi so far
                | plBindsBy(List, List, List, List) [function, total, symbol(plBindsBy)] // the Vi plInsFor found, ..
                | plInsFor(List, KorePattern)      [function, total, symbol(plInsFor)]  // the conjuncts, an Xi
                | plRest(List, List)               [function, total, symbol(plRest)]    // the conjuncts, the Xi
  syntax Set ::= plProven(Map, Map, Map, List)     [function, total, symbol(plProven)] // attributes, symbols, the equation axioms, the keys left
               | plProvenAt(Map, Map, List)        [function, total, symbol(plProvenAt)]
  syntax Bool ::= plLemma(Map, Map, EqAx)          [function, total, symbol(plLemma)]
                | plLemmaBy(Map, Map, KoreSymbolId, List, KorePattern, KorePattern) [function, total, symbol(plLemmaBy)]   // .., F, the Vi, Req, T
                | plLemmaReq(Map, Map, KoreSymbolId, List, List, KoreSort, KorePattern) [function, total, symbol(plLemmaReq)] // .., F, the Vi, the conjuncts left, the premise's sort, T
                | plTab(String, Int, String, String) [function, total, symbol(plTab)]   // F's hook, its arity, Req's skeleton, T's
                | plSigOk(Map, Map, KoreSymbolId)  [function, total, symbol(plSigOk)]
                | plDistinct(List)                 [function, total, symbol(plDistinct)]
  syntax String ::= plSk(Map, Map, List, KorePattern)   [function, total, symbol(plSk)]   // attributes, symbols, the Vi, the pattern
                  | plSks(Map, Map, List, KorePatterns) [function, total, symbol(plSks)]
                  | plApp(Bool, String, String)         [function, total, symbol(plApp)]
                  | plDv(Bool, Bool, String)            [function, total, symbol(plDv)]   // a sort hooked INT.Int, BOOL.Bool, the literal
                  | plEq(String, String)                [function, total, symbol(plEq)]   // an \equals's operands' skeletons, in either order
  syntax Int ::= plIdx(List, KorePattern, Int)          [function, total, symbol(plIdx)]
  syntax String ::= plLit(DvLit, String) [function, total, symbol(plLit)]
  syntax Map ::= hlKeep(Map, Map, Map, Map)                        [function, total, symbol(hlKeep)]   // f |-> its eqn List, the equation axioms, attributes, symbols
               | hlKeepKeys(Map, Map, Map, Map, List)              [function, total, symbol(hlKeepKeys)]
               | hlKeepAt(Bool, Map, Map, Map, Map, KoreSymbolId)  [function, total, symbol(hlKeepAt)]
               | hlSet(HbEq, Map, KoreSymbolId)                    [function, total, symbol(hlSet)]
  syntax Bool ::= hlConcat(Map, Map, KoreSymbolId)                 [function, total, symbol(hlConcat)]   // symbols, attributes
                | hlVarsOk(Map, KoreSort, List)                    [function, total, symbol(hlVarsOk)]   // attributes, F's sort, the variables
                | hsElemIn(Map, Map, KoreSort, List)               [function, total, symbol(hsElemIn)]   // symbols, attributes, S, the symbols to visit
  syntax HbEq ::= hlEqn(Map, Map, HbRk, KoreSort, EqAx)            [function, total, symbol(hlEqn)]
                | hlEqnVs(Map, Map, HbRk, KoreSort, KoreSymbolId, KorePatterns, KorePattern, KorePattern, List)       [function, total, symbol(hlEqnVs)]
                | hlEqnBy(Bool, Map, Map, HbRk, KoreSort, KoreSymbolId, KorePatterns, KorePattern, KorePattern, List) [function, total, symbol(hlEqnBy)]
                | hlNoIn(Map, Map, Map, KoreSort, List)            [function, total, symbol(hlNoIn)]   // attributes, symbols, the equation axioms, F's sort, F's list
                | hlNo(HbEq)                                       [function, total, symbol(hlNo)]     // a falsity, else holds
  syntax List ::= hlRhos(Map, KoreSort, List, List)  [function, total, symbol(hlRhos)]    // attributes, F's sort, its values read, the variables
                | hlDomOf(Map, KoreSort, List, KItem) [function, total, symbol(hlDomOf)]
                | hlCollVals(Map, Map, KoreSort)     [function, total, symbol(hlCollVals)]   // attributes, symbols, F's sort: the values read
                | hlCollBy(Bool, Map, Map, KoreSort) [function, total, symbol(hlCollBy)]     // F's sort hooked SET.Set
                | hlLists(List)                  [function, total, symbol(hlLists)]   // KItem's items read: the lists of none and of one
                | hlItems(Map)                   [function, total, symbol(hlItems)]
                | hsSets(List)                   [function, total, symbol(hsSets)]    // the items read: the sets of none and of one
                | hsItemsBy(Bool, Map)           [function, total, symbol(hsItemsBy)] // S's element symbol declared, attributes

  // ================================================================ 10. the tickets of a construct not read (H0b)
  syntax String ::= ticketFixpoint()  [function, total, symbol(ticketFixpoint)]   // \mu, \nu
                  | ticketAssoc()     [function, total, symbol(ticketAssoc)]      // \left-assoc, \right-assoc
                  | ticketString()    [function, total, symbol(ticketString)]     // a string literal as a pattern
                  | ticketAlias()     [function, total, symbol(ticketAlias)]      // an alias at the head of assoc sugar, but one operand at a binary alias (KK-ALIAS: section 15, with -REC and -CAPTURE)
                  | ticketClaim()     [function, total, symbol(ticketClaim)]      // retired by CLAIM: no rule produces it (readSentence, t692-claim-no-axiom)
                  | ticketSortVar()   [function, total, symbol(ticketSortVar)]    // a rule at the start's sort that still writes a sort variable (section 2, t02-sort-residual; NAMING3)
                  | ticketAttr()      [function, total, symbol(ticketAttr)]       // a rewrite or equation axiom's mark not read (unreadNum, section 1; prepareAt, applyEqs)
                  | ticketPrioPair()  [function, total, symbol(ticketPrioPair)]   // two forms whose candidates order each other
                  | ticketDv()        [function, total, symbol(ticketDv)]         // a \dv not read: another sort, or an escape
                  | ticketDvLhs()     [function, total, symbol(ticketDvLhs)]      // a \dv in a left side, not read: another sort (H3)
                  | ticketHookLhs()   [function, total, symbol(ticketHookLhs)]    // a hooked symbol in a left side
                  | ticketFnLhs()     [function, total, symbol(ticketFnLhs)]      // a function symbol in a left side
                  | ticketHook()      [function, total, symbol(ticketHook)]       // a hooked symbol no row of the table reads (H1, H2, H3), no C1 hook
                  | ticketParam()     [function, total, symbol(ticketParam)]      // an application with sort parameters
                  | ticketConnective() [function, total, symbol(ticketConnective)] // a connective or quantifier no reader reads where it stands (formTicket)
                  | ticketSetVar()    [function, total, symbol(ticketSetVar)]     // a set variable no reader reads (formTicket)
                  | ticketUnboundVar() [function, total, symbol(ticketUnboundVar)] // an element variable nothing binds (formTicket, varsGate, reqVarsGate)
                  | ticketExistsWitness() [function, total, symbol(ticketExistsWitness)] // a premise's \exists-bound variable no \in conjunct binds (ev's [exists-witness], section 7)
                  | ticketNonGround() [function, total, symbol(ticketNonGround)]  // a start with free variables, not read (section 4b)
                  | ticketAddArg()    [function, total, symbol(ticketAddArg)]     // INT.add at a value that is no \dv
                  | ticketAddTwoUnn() [function, total, symbol(ticketAddTwoUnn)]  // INT.add at two unnamed values (KDHOURS2)
                  | ticketAddSig()    [function, total, symbol(ticketAddSig)]     // INT.add at a failing signature
                  | ticketAddLit()    [function, total, symbol(ticketAddLit)]     // INT.add at a text with a backslash or no literal
                  | ticketAddEq()     [function, total, symbol(ticketAddEq)]      // INT.add applied by a sentence of the text
                  | ticketDvMatch()   [function, total, symbol(ticketDvMatch)]    // a \dv matched against an application
                  | ticketUnbuilt()   [function, total, symbol(ticketUnbuilt)]    // a case no rule builds
                  | ticketUnboundName() [function, total, symbol(ticketUnboundName)] // a final's free variable the start lacks
  syntax String ::= ticketFreeSig()             [function, total, symbol(ticketFreeSig)]
                  | hookTicket(Map, KoreSymbolId) [function, total, symbol(hookTicket)]
  syntax String ::= formTicket(KorePattern, String) [function, total, symbol(formTicket)]
  syntax String ::= ticketSubstUnread() [function, total, symbol(ticketSubstUnread)]
  syntax Gate ::= "formed"        [symbol(formed)]
                | notRead(String) [symbol(notRead)]
  syntax Gate ::= Gate "&&G" Gate [function, total, left, symbol(andGate)]
  syntax String ::= gateTicket(Gate) [function, total, symbol(gateTicket)]
  syntax Gate ::= rulesGate(Map, Map, List)                                   [function, total, symbol(rulesGate)]   // nrule items
                | varsGate(Bool)                                              [function, total, symbol(varsGate)]
                | lhsGate(Map, Map, KorePattern)                              [function, total, symbol(lhsGate)]
                | lhsGates(Map, Map, KorePatterns)                            [function, total, symbol(lhsGates)]
                | lhsAppGate(Bool, Map, Map, KoreSymbolId, KorePatterns)      [function, total, symbol(lhsAppGate)]
                | rhsGate(Map, Map, KorePattern, Bool)                        [function, total, symbol(rhsGate)]     // variables allowed
                | rhsGates(Map, Map, KorePatterns, Bool)                      [function, total, symbol(rhsGates)]
                | rhsAppGate(Bool, Bool, Bool, Map, Map, KoreSymbolId, KorePatterns, Bool) [function, total, symbol(rhsAppGate)]
                | addGate(Bool, Map, Map, KoreSymbolId)                       [function, total, symbol(addGate)]
                | symGate(Map, Map, KoreSymbolId, String, String)             [function, total, symbol(symGate)]
                | symGateDecl(Bool, Bool, KItem, String, String)              [function, total, symbol(symGateDecl)]   // declGate's, at F's entry
                | declGate(Bool, Bool, SymDecl, String, String)               [function, total, symbol(declGate)]
  syntax Gate ::= reqGate(Map, Map, Req, KorePattern) [function, total, symbol(reqGate)]
                | reqVarsGate(Bool)                   [function, total, symbol(reqVarsGate)]
  syntax Gate ::= predGate(Map, Map, KorePattern) [function, total, symbol(predGate)]
  syntax Gate ::= floorGate(Bool, Map, Map, KorePattern) [function, total, symbol(floorGate)]
  syntax Gate ::= predGateIf(Bool, Gate, KorePattern) [function, total, symbol(predGateIf)]
  syntax Gate ::= eqReqGate(Bool, Map, Map, KorePattern, KorePattern) [function, total, symbol(eqReqGate)]
  syntax Gate ::= ensGate(Map, Map, EnsSplit) [function, total, symbol(ensGate)]
  syntax Gate ::= appGate(Map, Map, KoreSymbolId) [function, total, symbol(appGate)]

  // ================================================================ 11. hooks: the H1 table, the values of a domain, the literal facts (H1)
  syntax String ::= ticketHookLit() [function, total, symbol(ticketHookLit)]   // an H1 or H2 hook but INT.add at a \dv with a backslash or no literal
                  | ticketHookArg() [function, total, symbol(ticketHookArg)]   // an H1 or H2 hook but INT.add at a value that is no \dv
                  | ticketHookEq()  [function, total, symbol(ticketHookEq)]    // an H1 or H2 hook but INT.add applied by a sentence of the text
  syntax String ::= litTicket(String) [function, total, symbol(litTicket)]
                  | argTicket(String) [function, total, symbol(argTicket)]
                  | eqTicket(String)  [function, total, symbol(eqTicket)]
  syntax String ::= hookOf(Map, KoreSymbolId)               [function, total, symbol(hookOf)]
                  | hookOfAt(Map, KoreSymbolId, String)     [function, total, symbol(hookOfAt)]   // the candidate
                  | hookOfBy(Bool, String)                  [function, total, symbol(hookOfBy)]
                  | hookCand(List)                          [function, total, symbol(hookCand)]   // the attributes
                  | hookBeside(List)                        [function, total, symbol(hookBeside)]   // the attributes
                  | hookBesideBy(HookNames)                 [function, total, symbol(hookBesideBy)]   // the names of the hook attributes in their form that are not foreign
  syntax HookNames ::= "hookNoName" [symbol(hookNoName)]   // no name
                     | hookName(String) [symbol(hookName)]   // one name, written once or more
                     | "hookNames" [symbol(hookNames)]   // two names or more
                     | hookOneIn(List, HookNames) [function, total, symbol(hookOneIn)]   // hook names left, the names so far
                     | hookOneBy(Bool, String, List, HookNames) [function, total, symbol(hookOneBy)]   // the name is foreign, the name, the rest, the names so far
  syntax String ::= hookOfIdx(Map, KoreSymbolId, KItem)   [function, total, symbol(hookOfIdx)]   // At, F, hookIdx's entry
  syntax String ::= attrText(KoreString)    [function, total, symbol(attrText)]
                  | decText(DecLit, String) [function, total, symbol(decText)]
  syntax String ::= attrTextBy(String) [function, total, symbol(attrTextBy)]
  syntax HookSig ::= hsig(List, String) [symbol(hsig)]   // the argument sorts' sort hooks, the result's
                   | "noSig"            [symbol(noSig)]
  syntax HookSig ::= hookSig(String) [function, total, symbol(hookSig)]
  syntax Bool ::= sortsAre(Map, KoreSorts, List) [function, total, symbol(sortsAre)]   // the argument sorts, their sort hooks
  syntax HVal ::= hInt(Int)   [symbol(hInt)]
                | hBool(Bool) [symbol(hBool)]
                | "hNone"     [symbol(hNone)]
  syntax HVal ::= hookValue(String, List) [function, total, symbol(hookValue)]   // the hook, the HVal arguments
  syntax HArgs ::= hargs(List)  [symbol(hargs)]
                 | "hargsNoDv"  [symbol(hargsNoDv)]
                 | "hargsNoLit" [symbol(hargsNoLit)]
  syntax HArgs ::= argsOf(Map, Map, KorePatterns)      [function, total, symbol(argsOf)]   // attributes, symbols, the arguments
                 | argIn(Map, Map, KorePattern, HArgs) [function, total, symbol(argIn)]
                 | argOf(Map, KorePattern, HArgs) [function, total, symbol(argOf)]
                 | litArg(DvLit, HArgs)           [function, total, symbol(litArg)]
  syntax Bool ::= longDecimal(String) [function, total, symbol(longDecimal)]
                | decimalChars(String) [function, total, symbol(decimalChars)]
  syntax HArgs ::= "hargsHeld" [symbol(hargsHeld)]   // an argument a \dv with no literal, none that is no \dv
  syntax HArgs ::= heldArg(HArgs)         [function, total, symbol(heldArg)]   // one argument's own reading, beside a held one
                 | stopArg(HArgs, Answer) [function, total, symbol(stopArg)]   // one argument's own reading, beside a stopped one
  syntax EvRes ::= encodeH(KoreSort, HVal) [function, total, symbol(encodeH)]
  syntax KorePattern ::= boolDv(KoreSort, Bool) [function, total, symbol(boolDv)]
  syntax DvLit ::= dvLitInt(Int)   [symbol(dvLitInt)]
                 | dvLitBool(Bool) [symbol(dvLitBool)]
                 | "dvLitEsc"      [symbol(dvLitEsc)]
                 | "dvLitNone"     [symbol(dvLitNone)]
  syntax DvLit ::= litOf(Map, KoreSort, KoreString)     [function, total, symbol(litOf)]
                 | litDec(DecLit, Bool, Bool)           [function, total, symbol(litDec)]    // the decoded text, Int's domain, Bool's
                 | litText(Bool, Bool, String)          [function, total, symbol(litText)]   // Int's domain, Bool's, the decoded text
                 | litOfInt(IntLit)                     [function, total, symbol(litOfInt)]
  syntax EvRes ::= evOther(Ctx, Bool, KorePattern)     [function, total, symbol(evOther)]
                 | dvValue(DvLit, KoreSort, KoreString) [function, total, symbol(dvValue)]
  // The one spelling of a literal's element (section 11): the literal read, its sort, the \dv as held.
  // The held \dv is passed unbuilt (DvHeld) and built (heldPat) only where dvSpell keeps it: a \dv as
  // the text wrote it (heldWritten), or the decoded string of one read from a sentence (heldDec, written
  // by strDv, a step per character).
  syntax DvHeld ::= heldWritten(KoreSort, KoreString) [symbol(heldWritten)]
                  | heldDec(KoreSort, String)         [symbol(heldDec)]
  syntax KorePattern ::= dvSpell(DvLit, KoreSort, DvHeld) [function, total, symbol(dvSpell)]
                       | spellOf(EvRes, DvHeld)           [function, total, symbol(spellOf)]
                       | heldPat(DvHeld)                  [function, total, symbol(heldPat)]
  syntax String ::= heldText(DvHeld)                      [function, total, symbol(heldText)]
                  | decodedOf(DecLit)                     [function, total, symbol(decodedOf)]
  syntax EvRes ::= dvStated(Ctx, DvLit, KoreSort, KoreString) [function, total, symbol(dvStated)]
  syntax DvLit ::= dvPin(Map, List, KoreSort, KoreString) [function, total, symbol(dvPin)]
                 | dvPinSide(Map, KoreSort, KoreString, KoreString, KoreString, DvLit) [function, total, symbol(dvPinSide)]
  syntax DvLit ::= dvPinPair(Map, KoreSort, KoreString, KoreSort, KorePattern, KorePattern, DvLit) [function, total, symbol(dvPinPair)]
  syntax List ::= theoryBodies(List) [function, total, symbol(theoryBodies)]
  syntax EvRes ::= dvValueIn(Map, DvLit, KoreSort, KoreString) [function, total, symbol(dvValueIn)]
                 | dvNone(Bool, KoreSort, KoreString)          [function, total, symbol(dvNone)]   // the sort one t405 settles, the sort, the text
  syntax Bool ::= settledSort(Map, KoreSort) [function, total, symbol(settledSort)]
  syntax Bool ::= dvRead(Map, KoreSort)     [function, total, symbol(dvRead)]
                | dvTerm(Map, KorePattern)  [function, total, symbol(dvTerm)]
  syntax Gate ::= dvGate(Bool) [function, total, symbol(dvGate)]
  syntax Why ::= dvValuesWhy(Facts, KorePattern) [function, total, symbol(dvValuesWhy)]
               | litWhy(DvLit)                   [function, total, symbol(litWhy)]
  syntax Match ::= dvMatch(Facts, KorePattern, KorePattern) [function, total, symbol(dvMatch)]
                 | readDvMatch(Map, KoreSort, KoreString, KoreString) [function, total, symbol(readDvMatch)]
                 | dvMatchBy(Bool, DvLit, DvLit)            [function, total, symbol(dvMatchBy)]
                 | litMatch(Why, DvLit, DvLit)              [function, total, symbol(litMatch)]
  syntax Match ::= dvAppMatch(Bool, Why, Facts, KorePattern, DvLit) [function, total, symbol(dvAppMatch)]   // unnamedSym, oneValueWhy, the facts, the application, the literal
  syntax Match ::= unnClassMatch(HVal, DvLit) [function, total, symbol(unnClassMatch)]
                 | unnWhich(Bool)             [function, total, symbol(unnWhich)]   // the verdict rests on which member an unnamed value is
  syntax Match ::= unnNaNVs(Int, Int, FDat)  [function, total, symbol(unnNaNVs)]
                 | unnZeroVs(Int, Int, FDat) [function, total, symbol(unnZeroVs)]

  // ---------------------------------------------------------------- H2: partial INT hooks
  syntax HDom ::= "h2In"         [symbol(h2In)]
                | "h2None"       [symbol(h2None)]
                | "h2NoneStated" [symbol(h2NoneStated)]   // no value, stated by the text (below)
                | "h2NoneDecided" [symbol(h2NoneDecided)]   // no value, a registry row's decided reading's (below)
                | h2Open(String) [symbol(h2Open)]
                | h2Val(Int)     [symbol(h2Val)]
                | "h2Rest"       [symbol(h2Rest)]   // a point whose decided default is rest: the application stays, a residual
                | h2From(Int, HDom) [symbol(h2From)]   // the answer D at the index J in place of the third argument's
                | "h2Past"       [symbol(h2Past)]   // a point inside the domain whose value the text names, past hostIntBits: held as written
  syntax HDom ::= divDom(List)      [function, total, symbol(divDom)]
                | shiftDom(List)    [function, total, symbol(shiftDom)]
                | log2Dom(List)     [function, total, symbol(log2Dom)]
                | bitRangeDom(List) [function, total, symbol(bitRangeDom)]
                | sextDom(List)     [function, total, symbol(sextDom)]
                | powDom(List)      [function, total, symbol(powDom)]
                | powmodDom(List)   [function, total, symbol(powmodDom)]
  syntax HDom ::= shlBox(HDom, List) [function, total, symbol(shlBox)]
  syntax Int ::= hostIntBits() [function, total, symbol(hostIntBits)]
               | intBits(Int)  [function, total, symbol(intBits)]
               | powBits(Int, Int) [function, total, symbol(powBits)]
  syntax Int ::= magBits(Int) [function, total, symbol(magBits)]
  syntax String ::= ticketHostSize() [function, total, symbol(ticketHostSize)]

  // ---- the decided defaults at INT.pow and INT.powmod (KDEFAULTS, k-rust-a8's ruling (A), 2026-11-27)
  syntax HDom ::= powNeg(Int, Int) [function, total, symbol(powNeg)]
  syntax HDom ::= powmodNeg(HDom, Int) [function, symbol(powmodNeg)]
  syntax HVal ::= "hNoValue"     [symbol(hNoValue)]
                | "hNoValueStated" [symbol(hNoValueStated)]
                | "hNoValueDecided" [symbol(hNoValueDecided)]
                | hTicket(String) [symbol(hTicket)]
                | "hRest"        [symbol(hRest)]
                | "hPast"        [symbol(hPast)]   // h2Past's value: one element the text names, not built (hookApp writes the application)
  syntax HVal ::= h2Value(HDom, String, List) [function, symbol(h2Value)]
  syntax Bool ::= hookPastAt(Bool, Facts, KoreSymbolId, KorePatterns) [function, total, symbol(hookPastAt)]   // h1Sym, the facts, F, its arguments
                | hookPastBy(String, HArgs)                           [function, total, symbol(hookPastBy)]
                | pastHead(Facts, KoreSymbolId, KorePatterns)         [function, total, symbol(pastHead)]   // F(Ps) is held past the bound: F's hook one pastHook names, or LIST.make at a count past it
                | pastHook(String)                                    [function, total, symbol(pastHook)]
                | pastAny(List)                                       [function, total, symbol(pastAny)]   // some argument's reading (pastRds) a held value past the bound
  // One argument's reading past the bound, read once per argument (pastRd) and passed along.
  syntax PastRd ::= "prNone"                                          [symbol(prNone)]   // no value held past the bound: a literal, a variable, an application not held
                  | prHeld(Int)                                       [symbol(prHeld)]   // held past the bound: its Bytes length, -1 where it is not read
                  | pastRd(Facts, KorePattern)                        [function, total, symbol(pastRd)]
                  | pastRdAt(Bool, Facts, KoreSymbolId, KorePatterns) [function, total, symbol(pastRdAt)]   // h1Sym, the facts, G, its arguments
                  | pastRdBy(String, HArgs)                           [function, total, symbol(pastRdBy)]   // G's hook, hookArgsOf's one reading of G's arguments
  syntax List ::= pastRds(Facts, KorePatterns)                        [function, total, symbol(pastRds)]   // ListItem(PastRd) per argument
  syntax HArgs ::= hargsPastArg(List)                 [symbol(hargsPastArg)]   // some argument held: the readings (pastRds), for the hook's own reader (pastIn)
                 | hargsPastVal(HVal)                 [symbol(hargsPastVal)]   // the hook's value read from held arguments without their data
                 | hargsPastCat(Int)                  [symbol(hargsPastCat)]   // BYTES.concat held past the bound: its length, -1 where it is not read
                 | pastIn(String, Facts, KorePatterns, HArgs) [function, total, symbol(pastIn)]   // the hook, the facts, its arguments, unnArgs' reading
                 | unnArgsBy(Facts, KorePatterns, List)       [function, total, symbol(unnArgsBy)]   // the facts, the arguments, their readings (pastRds)
                 | pastCatOut(Int)                    [function, total, symbol(pastCatOut)]   // pastLens' answer at BYTES.concat
                 | pastLenOut(Int)                    [function, total, symbol(pastLenOut)]   // pastLens' answer at BYTES.length
  syntax Int ::= pastBudget()                          [function, total, symbol(pastBudget)]   // the node budget of a held concatenation's reading
               | pastNodes(KorePatterns, Int)          [function, total, symbol(pastNodes)]   // the budget left once the patterns' nodes are counted, negative once past it
  syntax Int ::= pastLens(Facts, KorePatterns, List)  [function, total, symbol(pastLens)]   // the arguments' summed Bytes length from their readings: -1 where a held length is not read, -2 where an argument is neither a Bytes literal nor held
               | pastLenBy(String, HArgs)       [function, total, symbol(pastLenBy)]
               | pastSum(Int, Int)              [function, total, symbol(pastSum)]
               | bytesLitLen(HArgs)             [function, total, symbol(bytesLitLen)]
  syntax String ::= ticketPowNeg()    [function, total, symbol(ticketPowNeg)]      // INT.pow at B < 0 (kk:t202-int-pow-negative)
                  | ticketPowmodNeg() [function, total, symbol(ticketPowmodNeg)]   // INT.powmod at B < 0, C not 0 (kk:t208-int-powmod-negative)

  // ---------------------------------------------------------------- MINTSLICE: machine integers, MInt{W}
  syntax DvLit ::= dvLitMInt(Int, Int)  [symbol(dvLitMInt)]    // the width N, the unsigned reading U
                 | dvLitWide(Int)       [symbol(dvLitWide)]    // suffix for the census, no computed residue
                 | dvLitTicket(String)  [symbol(dvLitTicket)]  // a literal whose point answers a ticket
  syntax DvLit ::= mintDec(DecLit)                  [function, total, symbol(mintDec)]
                 | mintLit(String)                  [function, total, symbol(mintLit)]
                 | mintLitAt(Int, String)           [function, total, symbol(mintLitAt)]   // the suffix's index, the text
                 | mintLitOf(IntLit, String)        [function, total, symbol(mintLitOf)]   // V read, the width's digits
                 | mintIn(Int, Int)                 [function, total, symbol(mintIn)]      // the width N, V
                 | mintInBy(Bool, Bool, Int, Int)   [function, total, symbol(mintInBy)]    // in the allowance, in the common range, N, V
  syntax Bool ::= hostMIntWidth(Int) [function, total, symbol(hostMIntWidth)]
                | mintCommon(Int, Int) [function, total, symbol(mintCommon)]
  syntax KorePattern ::= mintDv(KoreSort, Int, Int) [function, total, symbol(mintDv)]
  syntax Bool ::= widthsPart(DvLit, DvLit) [function, total, symbol(widthsPart)]
  syntax DvLit ::= mintMarked(Map, KoreSort, DvLit) [function, total, symbol(mintMarked)]
  syntax Bool ::= marksPart(Map, KoreSort, Int)     [function, total, symbol(marksPart)]    // the sort argument X, the width N
                | nameMarkPart(String, Int)         [function, total, symbol(nameMarkPart)]
                | nameMarkAt(String, String, Int)   [function, total, symbol(nameMarkAt)]   // the name's first four characters, the rest
                | natMarkPart(Map, KoreId, Int)     [function, total, symbol(natMarkPart)]
                | natMarksPart(List, Int)           [function, total, symbol(natMarksPart)]
                | natAttrPart(KoreApp, Int)         [function, total, symbol(natAttrPart)]
  syntax Bool ::= markUnruled(KoreSort) [function, total, symbol(markUnruled)]   // X's name is t800 (8)'s unruled spelling of a numeral
  syntax HVal ::= hAtWidth(String, List)       [symbol(hAtWidth)]   // the hook, its held arguments: its value needs the result's width
  syntax WidthRd ::= rwN(Int) [symbol(rwN)] | "rwNone" [symbol(rwNone)] | "rwUnruled" [symbol(rwUnruled)]
  syntax WidthRd ::= sortWidth(Map, KoreSort)                  [function, total, symbol(sortWidth)]
                   | sortWidthBy(WidthRd, Map, KoreSort)       [function, total, symbol(sortWidthBy)]   // the name's width, the attributes, the sort
  syntax EvRes ::= evAtWidth(Bool, KoreSort, String, List)   [symbol(evAtWidth)]   // read under hookDecided (removed; always false since HOOKSENT), the result sort, the hook, its held arguments
                 | atWidthIn(Map, EvRes)                     [function, total, symbol(atWidthIn)]
                 | atWidthDecided(Bool, String, EvRes)       [function, total, symbol(atWidthDecided)]
  syntax WidthRd ::= resultWidth(KoreSort)     [function, total, symbol(resultWidth)]
                   | nameWidth(String)         [function, total, symbol(nameWidth)]
                   | nameWidthAt(String, String) [function, total, symbol(nameWidthAt)]   // the name's first four characters, the rest
                   | digitsWidth(String, String) [function, total, symbol(digitsWidth)]   // the rest's first character, the rest
  syntax HVal ::= widthValue(String, WidthRd, List) [function, total, symbol(widthValue)]   // the hook, the result's width, the held arguments
  syntax HVal ::= hMInt(Int, Int) [symbol(hMInt)]   // the width, the unsigned reading
  syntax HookSig ::= msig(List, String) [symbol(msig)]
  syntax Set ::= mintSorts(Map, KoreSorts) [function, total, symbol(mintSorts)]
  syntax HVal ::= mintRound(Int, Int, Int)   [function, total, symbol(mintRound)]   // the result's width, the argument's width, its unsigned reading
                | mintRoundAt(Int, Int, Int) [function, total, symbol(mintRoundAt)] // the same, two widths that differ
  syntax MInt{4}   ::= mr8to4(MInt{8})     [function, total, symbol(mr8to4)]
  syntax MInt{16}  ::= mr8to16(MInt{8})    [function, total, symbol(mr8to16)]
  syntax MInt{64}  ::= mr8to64(MInt{8})    [function, total, symbol(mr8to64)]
                     | mr256to64(MInt{256}) [function, total, symbol(mr256to64)]
  syntax MInt{256} ::= mr8to256(MInt{8})   [function, total, symbol(mr8to256)]
                     | mr64to256(MInt{64}) [function, total, symbol(mr64to256)]
  syntax MInt{8}   ::= mr64to8(MInt{64})   [function, total, symbol(mr64to8)]
                     | mr256to8(MInt{256}) [function, total, symbol(mr256to8)]
                     | mr16to8(MInt{16})   [function, total, symbol(mr16to8)]
  syntax MInt{16}  ::= mi16(Int)           [function, total, symbol(mi16)]
  syntax HVal ::= mintBytes256(Int) [function, total, symbol(mintBytes256)]   // the unsigned reading of a held MInt of width 256
  syntax HVal ::= mintBin(String, List)          [function, total, symbol(mintBin)]
                | mintOp(String, Int, Int, Int)  [function, total, symbol(mintOp)]   // the hook, the width, the two unsigned readings
  syntax Bool ::= isMintDiv(String) [function, total, symbol(isMintDiv)]
                | isMintSDiv(String) [function, total, symbol(isMintSDiv)]
                | mintSignedNeg(Int, Int, Int) [function, total, symbol(mintSignedNeg)]   // the width, the two unsigned readings
  syntax Int ::= mintSigned(Int, Int) [function, total, symbol(mintSigned)]   // the width, the unsigned reading: the signed reading
  syntax HVal ::= mintSDivNeg(String, Int, Int, Int) [function, total, symbol(mintSDivNeg)]   // the hook, the width, the two signed readings
  syntax MInt{8}   ::= mi8(Int)   [function, total, symbol(mi8)]
  syntax MInt{64}  ::= mi64(Int)  [function, total, symbol(mi64)]
  syntax MInt{256} ::= mi256(Int) [function, total, symbol(mi256)]
  syntax HVal ::= mint1(String, Int, Int)       [function, total, symbol(mint1)]   // the hook, the width, the unsigned reading
                | mint2(String, Int, Int, Int)  [function, total, symbol(mint2)]   // the hook, the width, the two unsigned readings
  syntax HVal ::= mintAt8(String, MInt{8}, MInt{8})       [function, total, symbol(mintAt8)]
                | mintAt64(String, MInt{64}, MInt{64})    [function, total, symbol(mintAt64)]
                | mintAt256(String, MInt{256}, MInt{256}) [function, total, symbol(mintAt256)]
  syntax MInt{13} ::= mi13(Int) [function, total, symbol(mi13)]
  syntax HVal ::= mintAt13(String, MInt{13}, MInt{13}) [function, total, symbol(mintAt13)]

  // ---- the decided default at a zero divisor (kk:t441-mint-division-by-zero, unsettled in the text)
  syntax HVal ::= mintDivZero(String, Int, Int) [function, total, symbol(mintDivZero)]   // the hook, the width, the dividend
  syntax String ::= ticketMIntWidth()     [function, total, symbol(ticketMIntWidth)]      // two widths at one sort (t427 (4))
                  | ticketMIntSignedNeg() [function, total, symbol(ticketMIntSignedNeg)]  // /sMInt, %sMInt at a negative operand (t441, not ruled)
                  | ticketMIntLitRange()  [function, total, symbol(ticketMIntLitRange)]   // the mutant t427-rest-taken's answer wherever [t427-mint-literal-residue] reads: t427's point (out of range under both readings) and the half-range literals kk:t810-mint-carrier names (DEEPREVIEW K105)
                  | ticketMIntDivZero()   [function, total, symbol(ticketMIntDivZero)]    // t441's quotients under modulus-dividend (t441-modulus-dividend-taken)
                  | ticketMIntUnnamed()   [function, total, symbol(ticketMIntUnnamed)]    // t441's point under some-value (t441-some-value-taken)
                  | ticketMIntHostWidth() [function, total, symbol(ticketMIntHostWidth)]  // the host call needs the width written as a sort

  // ---------------------------------------------------------------- H3: KEQUAL and left-side literals
  syntax SortName ::= sortNamed(KoreId) [symbol(sortNamed)]
  syntax HVal ::= hEqK(Bool) [symbol(hEqK)]   // whether the two arguments are one element
  syntax HArgs ::= hargsStop(Answer) [symbol(hargsStop)]   // the facts leave the verdict to this answer
  syntax HArgs ::= hookArgs(Facts, String, KorePatterns) [function, total, symbol(hookArgs)]
                 | keqArgs(Facts, KorePatterns)          [function, total, symbol(keqArgs)]
                 | keqBy(Why, Match)                     [function, total, symbol(keqBy)]   // one value of both, their match
  syntax Bool ::= isKequal(String) [function, total, symbol(isKequal)]
  syntax HArgs ::= hookArgsOf(Facts, KoreSymbolId, String, KorePatterns) [function, total, symbol(hookArgsOf)]
  syntax HArgs ::= declHArgs(KItem, HArgs) [function, total, symbol(declHArgs)]
  syntax HArgs ::= hargsAsk(Param)          [symbol(hargsAsk)]   // the value rests on the fact asked
                 | keqAskBy(Ask, HArgs)     [function, total, symbol(keqAskBy)]
  syntax HArgs ::= "hargsUnnamed" [symbol(hargsUnnamed)]   // each argument a literal or an unnamed value, one at least unnamed
                 | hargsUnnKeq(Answer) [symbol(hargsUnnKeq)]   // ==K over an unnamed value the facts leave undecided, the matcher's answer
  syntax Bool ::= unnLeafAnswer(Answer) [function, total, symbol(unnLeafAnswer)]
  syntax HArgs ::= unnArgs(Facts, KorePatterns, HArgs)  [function, total, symbol(unnArgs)]
                 | unnTotal(Bool, HArgs)                [function, total, symbol(unnTotal)]   // F's one value stated, its arguments read
                 | keqUnnBy(Bool, Why, Match)           [function, total, symbol(keqUnnBy)]   // an unnamed value held, one value of both, their match
  syntax Bool ::= unnAll(Facts, KorePatterns)    [function, total, symbol(unnAll)]
                | unnOne(Facts, KorePattern)     [function, total, symbol(unnOne)]
                | unnamedArg(Facts, KorePattern) [function, total, symbol(unnamedArg)]
                | unnHeld(Facts, KorePattern)    [function, total, symbol(unnHeld)]
                | unnHeldIn(Facts, KorePattern)  [function, total, symbol(unnHeldIn)]
                | unnHeldAll(Facts, KorePatterns) [function, total, symbol(unnHeldAll)]
                | hargsRead(HArgs)               [function, total, symbol(hargsRead)]
                | unnamedThrough(String)         [function, total, symbol(unnamedThrough)]
  syntax HVal ::= unnValue(String) [function, total, symbol(unnValue)]
  syntax Bool ::= rmChUnnamed(Facts, KorePattern)         [function, total, symbol(rmChUnnamed)]
                | rmChUnnamedBy(Bool, Facts, KorePattern) [function, total, symbol(rmChUnnamedBy)]
  syntax HArgs ::= "hargsUnnTwo" [symbol(hargsUnnTwo)]   // INT.add with two unnamed arguments
                 | addArgs(String, Facts, KorePatterns, HArgs) [function, total, symbol(addArgs)]
                 | addCount(Int)                               [function, total, symbol(addCount)]
  syntax Bool ::= addUnnAll(Facts, KorePatterns) [function, total, symbol(addUnnAll)]
                | addUnnOne(Facts, KorePattern)  [function, total, symbol(addUnnOne)]
                | intCtorUnn(Facts, KorePattern) [function, total, symbol(intCtorUnn)]
  syntax Int ::= addUnnCount(Facts, KorePatterns) [function, total, symbol(addUnnCount)]
  syntax EqItem ::= unmentionedSym(KoreSymbolId) [symbol(unmentionedSym)]
  syntax Set ::= unmentionedOf(List, Set)   [function, total, symbol(unmentionedOf)]   // the symbols to visit, the mentioned ones
               | mentionedOf(List)          [function, total, symbol(mentionedOf)]     // stated
               | mentionedBy(KorePattern)   [function, total, symbol(mentionedBy)]
               | oneValueFu(Facts)          [function, total, symbol(oneValueFu)]
  syntax Set ::= attrMentionedOf(Map, Map, List)                  [function, total, symbol(attrMentionedOf)]   // symbols, attributes, symbols to visit
               | unitMentioned(UnitLaw, Map, KoreSymbolId)        [function, total, symbol(unitMentioned)]     // F's unit law, attributes, F
               | attrArgSyms(List)                                [function, total, symbol(attrArgSyms)]
  syntax Set ::= convMentioned(Map, Map, KoreSymbolId) [function, total, symbol(convMentioned)]   // symbols, attributes, F
  syntax Set ::= ctorMentioned(Map, KoreSymbolId) [function, total, symbol(ctorMentioned)]
  syntax HVal ::= "hNoRead" [symbol(hNoRead)]
                | unnReadAs(String, HVal)                       [function, total, symbol(unnReadAs)]
                | headHVal(Facts, KorePattern)                  [function, total, symbol(headHVal)]
                | headHValAt(Bool, Facts, KoreSymbolId, KorePatterns) [function, total, symbol(headHValAt)]
                | hookHValBy(String, HArgs)                     [function, total, symbol(hookHValBy)]
  syntax Bool ::= readsUnn(String)  [function, total, symbol(readsUnn)]
                | isUnnHVal(HVal)   [function, total, symbol(isUnnHVal)]   // a value hookApp writes as the unnamed application
  syntax HArgs ::= unnReads(Facts, String, KorePatterns, HArgs) [function, total, symbol(unnReads)]
                 | unnReadAll(Facts, String, KorePatterns)      [function, total, symbol(unnReadAll)]
                 | unnReadBy(HVal, HArgs, HArgs)                [function, total, symbol(unnReadBy)]   // H's reading, argsOf's, the rest's
                 | identityBy(HArgs)                            [function, total, symbol(identityBy)]   // keqArgs' reading of the two arguments
  syntax Bool ::= identityHook(String) [function, total, symbol(identityHook)]   // a hook whose value is whether its two arguments are one element
  syntax HVal ::= declSilentHV(Bool, HVal) [function, total, symbol(declSilentHV)]   // the one-value fact written, the value

  // ---------------------------------------------------------------- HOOK-UNDESCRIBED: hooks K's text describes nowhere
  syntax UndClass ::= "undKrefl" [symbol(undKrefl)]   // kk:t792-kreflection-sort-getsymbol's hooks
                    | "undStrCat" [symbol(undStrCat)] // kk:t793-string-category-results's hooks
                    | "undMInt"   [symbol(undMInt)]   // MINT.sext and MINT.bytes2MInt (t563 (3), t473 (3))
                    | "undForeign" [symbol(undForeign)] // a hook string that names no hook of K's library (t405 (14))
                    | "undNone"   [symbol(undNone)]   // no hook of the set
  syntax UndClass ::= undClass(String) [function, total, symbol(undClass)]
                    | undClassBy(Bool) [function, total, symbol(undClassBy)]
  syntax Bool ::= foreignHook(String) [function, total, symbol(foreignHook)]
  syntax Bool ::= libraryHook(String) [function, total, symbol(libraryHook)]
  syntax Bool ::= undescribedHook(String)        [function, total, symbol(undescribedHook)]
                | undSym(Map, Map, KoreSymbolId) [function, total, symbol(undSym)]
                | undSymBy(Map, Map, KoreSymbolId, String) [function, total, symbol(undSymBy)]   // F's hook
                | undDecl(KItem)               [function, total, symbol(undDecl)]
  syntax HArgs ::= "hargsUndescribed" [symbol(hargsUndescribed)]   // an undescribed hook's arguments, each one element
                 | "hargsUndOne"      [symbol(hargsUndOne)]        // those, and the symbol's one value stated
                 | "hargsUndRest"     [symbol(hargsUndRest)]       // those, and no one value stated
                 | undArgs(Why)       [function, total, symbol(undArgs)]
  syntax HVal ::= undOne(UndClass)  [function, total, symbol(undOne)]
                | undRest(UndClass) [function, total, symbol(undRest)]
  // RAT.add, RAT.mul and RAT.div at two arguments of sorts that are not the library's (section 11)
  syntax Bool ::= ratForeignHook(String)                  [function, total, symbol(ratForeignHook)]
                | ratForeignSym(Map, Map, KoreSymbolId)   [function, total, symbol(ratForeignSym)]   // the symbol map, the attributes, F
                | ratForeignRead(Map, Map, KoreSymbolId)  [function, total, symbol(ratForeignRead)]  // the same, the written pairs known
                | ratForeignSig(Map, KItem)               [function, total, symbol(ratForeignSig)]   // the attributes, F's declaration
                | ratForeignSort(Map, List, KoreSort)     [function, total, symbol(ratForeignSort)]  // the attributes, the written pairs, an argument sort
                | librarySortName(KoreId)                 [function, total, symbol(librarySortName)] // a sort name whose sort is K's by its name
  syntax HArgs ::= "hargsRatForeign"    [symbol(hargsRatForeign)]      // such a symbol's arguments, each one element
                 | "hargsRatForeignOne" [symbol(hargsRatForeignOne)]   // those, and the symbol's one value stated
                 | ratForeignArgs(Why)  [function, total, symbol(ratForeignArgs)]

  // ---------------------------------------------------------------- KKWORLD: the world-dependent hooks
  syntax WorldClass ::= "wRand"   [symbol(wRand)]    // kk:t468-rand-uuid-results's hooks
                      | "wIo"     [symbol(wIo)]      // kk:t787-io-world-results's hooks
                      | "wKrefl"  [symbol(wKrefl)]   // kk:t775-kreflection-world's hooks
                      | "wFfi"    [symbol(wFfi)]     // kk:t788-ffi-world-results's hooks
                      | "wTimer"  [symbol(wTimer)]   // kk:t781-timer-world's hooks
                      | "wUnif"   [symbol(wUnif)]    // kk:t789-unification-world-results's hooks
                      | "wFree"   [symbol(wFree)]    // FFI.free, kk:t778-ffi-hooks-ffitype (2)
                      | "wRemove" [symbol(wRemove)]  // IO.remove, kk:t771-io-world-hooks (11); not total, t787's (Q32)
                      | "wNone"   [symbol(wNone)]    // no hook of the set
  syntax WorldClass ::= worldClass(String) [function, total, symbol(worldClass)]
  syntax Bool ::= worldHook(String)                       [function, total, symbol(worldHook)]
                | worldSym(Map, Map, KoreSymbolId)        [function, total, symbol(worldSym)]
                | worldDecl(WorldClass, Map, KItem)       [function, total, symbol(worldDecl)]   // .., F's entry
                | dotkDecl(Map)                           [function, total, symbol(dotkDecl)]
                | dotkIs(KItem)                         [function, total, symbol(dotkIs)]
  syntax FreeSig ::= "fsUnit"   [symbol(fsUnit)]
                   | "fsNoDotk" [symbol(fsNoDotk)]
                   | "fsNone"   [symbol(fsNone)]   // the mutation's class only, above
                   | "fsResOff" [symbol(fsResOff)]
                   | "fsArity"  [symbol(fsArity)]
                   | freeSig(Set, Map, KItem)       [function, total, symbol(freeSig)]
                   | freeOne(Bool, FreeArg, Bool)     [function, total, symbol(freeOne)]   // R is SortK{}, A's place, dotk{}() declared
  syntax FreeArg ::= "faKItem" [symbol(faKItem)]   // A is SortKItem{}
                   | "faBelow" [symbol(faBelow)]   // A is below SortKItem{}
                   | "faNot"   [symbol(faNot)]     // A is neither
                   | freeArgAt(Set, KoreSort) [function, total, symbol(freeArgAt)]
  syntax HArgs ::= "hargsFreeNone"           [symbol(hargsFreeNone)]    // FFI.free's arguments, each one element, at fsNone (the mutation's class only)
                 | "hargsFreeThird"          [symbol(hargsFreeThird)]   // FFI.free's arguments at another arity, each one element
                 | "hargsFreeThirdOne"       [symbol(hargsFreeThirdOne)]    // those, and the symbol's one value stated
                 | "hargsFreeThirdRest"      [symbol(hargsFreeThirdRest)]   // those, and no one value stated
                 | freeArgs(Facts, FreeSig, KorePatterns) [function, total, symbol(freeArgs)]
                 | freeNoneArgs(Why)         [function, total, symbol(freeNoneArgs)]
                 | freeThirdArgs(Why)        [function, total, symbol(freeThirdArgs)]
                 | freeDotkArgs(Why)         [function, total, symbol(freeDotkArgs)]
  syntax HArgs ::= "hargsWorld"     [symbol(hargsWorld)]       // a world-dependent hook's arguments, each one element
                 | "hargsWorldOne"  [symbol(hargsWorldOne)]    // those, and the symbol's one value stated
                 | "hargsWorldRest" [symbol(hargsWorldRest)]   // those, and no one value stated
                 | worldArgs(Why)   [function, total, symbol(worldArgs)]
  syntax HVal ::= "hDotK"               [symbol(hDotK)]   // .K, the empty sequence dotk{}() (kk:t104-kseq-attributes)
                | worldOne(WorldClass)  [function, total, symbol(worldOne)]
                | worldRest(WorldClass) [function, total, symbol(worldRest)]
  syntax Bool ::= worldOffHook(String)                           [function, total, symbol(worldOffHook)]
                | worldOff(Set, Map, Map, String, KoreSymbolId)  [function, total, symbol(worldOff)]   // Fu, At, Sy, H, F
                | worldOffDecl(Set, Map, Map, KItem)             [function, total, symbol(worldOffDecl)]
                | worldResOff(Set, Map, Map, KoreSort)           [function, total, symbol(worldResOff)]
  syntax HArgs ::= "hargsWorldOff"     [symbol(hargsWorldOff)]       // such a hook's arguments, each one element, at such an R
                 | "hargsWorldOffRest" [symbol(hargsWorldOffRest)]   // those, and no one value stated
                 | worldOffArgs(Why)   [function, total, symbol(worldOffArgs)]

  // ---------------------------------------------------------------- IOUNIT: IO.log and IO.traceTerm, .K at every argument
  syntax Bool ::= unitHook(String)                [function, total, symbol(unitHook)]
                | unitSym(Map, Map, KoreSymbolId) [function, total, symbol(unitSym)]
                | unitDecl(Map, String, KItem)  [function, total, symbol(unitDecl)]
  syntax HArgs ::= "hargsUnit"   [symbol(hargsUnit)]       // IO.log's or IO.traceTerm's arguments, each one element
                 | unitArgs(Why) [function, total, symbol(unitArgs)]
  syntax HVal ::= unitValue(String) [function, total, symbol(unitValue)]

  // ---------------------------------------------------------------- PRINTKORE: KREFLECTION.printKORE, one unnamed String at each term
  syntax Bool ::= printHook(String)                [function, total, symbol(printHook)]
                | printSym(Map, Map, KoreSymbolId) [function, total, symbol(printSym)]
  syntax HArgs ::= "hargsPrintIn"   [symbol(hargsPrintIn)]               // printKORE's argument, one element
                 | hargsPrint(Bool) [symbol(hargsPrint)]                 // that, and whether its one value is stated
                 | printArgs(Why)   [function, total, symbol(printArgs)]
  syntax HVal ::= printValue(Bool) [function, total, symbol(printValue)]

  // ---------------------------------------------------------------- LOGSTRING: IO.logString, one unnamed K at each string
  syntax Bool ::= logStrHook(String)                [function, total, symbol(logStrHook)]
                | logStrSym(Map, Map, KoreSymbolId) [function, total, symbol(logStrSym)]
  syntax HArgs ::= "hargsLogStrIn"     [symbol(hargsLogStrIn)]   // IO.logString's argument, one element
                 | hargsLogStr(Bool)   [symbol(hargsLogStr)]     // that, and whether its one value is stated
                 | logStrArgs(Why)     [function, total, symbol(logStrArgs)]
  syntax HVal ::= logStrValue(Bool) [function, total, symbol(logStrValue)]

  // ---------------------------------------------------------------- JSONK: JSON.json2string at the terms of K's JSON sort
  syntax Bool ::= jsonHook(String)                [function, total, symbol(jsonHook)]
                | jsonSym(Map, Map, KoreSymbolId) [function, total, symbol(jsonSym)]
                | jsonDecl(Map, KItem)          [function, total, symbol(jsonDecl)]
                | jsonSortDecl(Map, KoreId)       [function, total, symbol(jsonSortDecl)]
  syntax JSort ::= "jsJ"  [symbol(jsJ)]    // JSON
                 | "jsJs" [symbol(jsJs)]   // JSONs
                 | "jsJk" [symbol(jsJk)]   // JSONKey
  syntax KoreSort ::= jsonSort(JSort) [function, total, symbol(jsonSort)]
  syntax JCtor ::= "jcNull" [symbol(jcNull)] | "jcEntry" [symbol(jcEntry)] | "jcObject" [symbol(jcObject)]
                 | "jcList" [symbol(jcList)] | "jcCons" [symbol(jcCons)] | "jcNil" [symbol(jcNil)]
                 | "jcNone" [symbol(jcNone)]
  syntax JCtor ::= jsonCtor(Map, Map, KoreSymbolId)  [function, total, symbol(jsonCtor)]
                 | jsonCtorBy(JCtor, JCtor, KItem, Bool) [function, total, symbol(jsonCtorBy)]   // symbol'Kywd''s, the id's, the symbol's entry (its declaration), not excluded
                 | jsonCtorIf(JCtor, Bool)           [function, total, symbol(jsonCtorIf)]
                 | jsonKwCtor(DecLit)                [function, total, symbol(jsonKwCtor)]
                 | jsonIdCtor(String)                [function, total, symbol(jsonIdCtor)]
  syntax Bool ::= jsonCtorSig(KItem, JCtor) [function, total, symbol(jsonCtorSig)]   // the symbol's entry, ..
  syntax KoreSorts ::= jsonCtorArgs(JCtor) [function, total, symbol(jsonCtorArgs)]
  syntax KoreSort ::= jsonCtorRes(JCtor)   [function, total, symbol(jsonCtorRes)]
  syntax Bool ::= jsonExtSyms(Map, Map, List)        [function, total, symbol(jsonExtSyms)]
                | jsonExtSym(Map, Map, KoreSymbolId) [function, total, symbol(jsonExtSym)]
                | jsonAtSort(KItem)                [function, total, symbol(jsonAtSort)]
                | jsonExtSubs(Map, Map, Set, List)   [function, total, symbol(jsonExtSubs)]   // the symbols, the attributes, the facts, the declared names
                | jsonSubBad(Map, Map, Set, KoreSort, JSort) [function, total, symbol(jsonSubBad)]
                | jsonSubAt(Map, Map, Set, KoreSort) [function, total, symbol(jsonSubAt)]
                | jsonSubAtBy(Bool, Bool, Map, Map, Set, KoreSort) [function, total, symbol(jsonSubAtBy)]   // JSONs's or JSONKey's test, below JSON, ..
                | jsonSubBadBy(Bool, Map, Map, Set, KoreSort) [function, total, symbol(jsonSubBadBy)]        // a domain's sort, ..
                | jsonDomain(Map, KoreSort)          [function, total, symbol(jsonDomain)]    // one of the four domains' sorts
                | jsonExtSymsBy(Bool, Map, Map, List)   [function, total, symbol(jsonExtSymsBy)]    // the head's test, ..
                | jsonExtSubsBy(Bool, Map, Map, Set, List) [function, total, symbol(jsonExtSubsBy)] // the head's test, ..
  syntax Bool ::= jsonOwnSort(Map, Map, Set, KoreSort)   [function, total, symbol(jsonOwnSort)]    // the symbols, the attributes, the facts, the sort
                | jsonOwnCtors(Map, Map, KoreSort, List) [function, total, symbol(jsonOwnCtors)]
                | jsonResIs(KItem, KoreSort)           [function, total, symbol(jsonResIs)]
                | jsonSubOwn(Facts)                      [function, total, symbol(jsonSubOwn)]
                | jsonOwnSubs(Map, Map, Set, List)       [function, total, symbol(jsonOwnSubs)]
                | jsonOwnSortBy(Bool, Map, Map, KoreSort)       [function, total, symbol(jsonOwnSortBy)]    // A not above JSON, ..
                | jsonOwnCtorsBy(Bool, Map, Map, KoreSort, List) [function, total, symbol(jsonOwnCtorsBy)]  // the head's test, ..
                | jsonOwnSubsBy(Bool, Map, Map, Set, KoreSort, List) [function, total, symbol(jsonOwnSubsBy)]  // below JSON and no domain's sort, ..
  syntax JCls ::= "jIn" [symbol(jIn)] | "jNon" [symbol(jNon)] | "jOut" [symbol(jOut)] | "jRest" [symbol(jRest)]
                | "jNoVal" [symbol(jNoVal)]
                | "jExt" [symbol(jExt)]   // an argument in a text that declares a constructor of its own at JSON's sorts (jsonExtCls); jsonJoin never meets it
                | "jObjNon" [symbol(jObjNon)]   // t834's class: an object holding an item that is no entry, and a whole holding such an object (t834 (5), Q34)
  syntax JCls ::= jsonJoin(JCls, JCls)                         [function, total, symbol(jsonJoin)]
                | jsonTop(Facts, KorePattern)                  [function, total, symbol(jsonTop)]      // the argument: a value, or an entry alone
                | jsonVal(Facts, KorePattern)                  [function, total, symbol(jsonVal)]      // a place a value stands
                | jsonValAt(Facts, JCtor, KorePatterns)        [function, total, symbol(jsonValAt)]
                | jsonItems(Facts, KorePattern, Bool)          [function, total, symbol(jsonItems)]    // a JSONs: an object's members (true), a list's elements (false)
                | jsonItemsAt(Facts, JCtor, KorePatterns, Bool) [function, total, symbol(jsonItemsAt)]
                | jsonMember(Facts, KorePattern)               [function, total, symbol(jsonMember)]   // an object's member: an entry
                | jsonKey(Facts, KorePattern)                  [function, total, symbol(jsonKey)]
                | jsonKeyLit(DvLit)                            [function, total, symbol(jsonKeyLit)]
                | jsonLit(Map, KoreSort, DvLit)                [function, total, symbol(jsonLit)]
  syntax JCls ::= jsonEntryAlone(JCls) [function, total, symbol(jsonEntryAlone)]   // the value's class
  syntax JCls ::= jsonObjAt(Bool, JCls) [function, total, symbol(jsonObjAt)]   // an own item no entry, the items' class
  syntax Bool ::= jsonNonEntry(Facts, KorePattern) [function, total, symbol(jsonNonEntry)]   // a JSONs: some item is no entry
                | jsonNoEntry(Facts, KorePattern)  [function, total, symbol(jsonNoEntry)]    // an item: no entry
  syntax HArgs ::= hargsJson(JCls)                 [symbol(hargsJson)]   // the one argument, one element, of a ruled class
                 | jsonArgs(Facts, KorePatterns)   [function, total, symbol(jsonArgs)]
                 | jsonArgsBy(Why, Bool, JCls)     [function, total, symbol(jsonArgsBy)]   // its one value, the text extended, its class
                 | jsonArgsIn(Facts, KorePattern, JsonText) [function, total, symbol(jsonArgsIn)]   // .., the argument, the text's three walks
  // The text's three JSON walks (jsonExtSyms, jsonExtSubs, jsonSubOwn), read once a context
  // (jsonCx) and kept in At under jsonTextKey with the Fu and Sy they were read at (jsonMemo).
  syntax JsonText ::= jsonText(Bool, Bool, Bool)             [symbol(jsonText)]   // jsonExtSyms's, jsonExtSubs's, jsonSubOwn's Bool
                    | jsonTextOf(Facts)                      [function, total, symbol(jsonTextOf)]
                    | jsonTextBy(KItem, Facts)               [function, total, symbol(jsonTextBy)]     // At's jsonTextKey entry (jsonTextKey itself at none), ..
                    | jsonTextRead(Facts)                    [function, total, symbol(jsonTextRead)]
  syntax KItem ::= jsonMemo(Set, Map, JsonText)              [symbol(jsonMemo)]   // Fu, Sy, the walks' Bools at them
                 | "jsonTextKey"                             [symbol(jsonTextKey)]
  syntax Ctx ::= jsonCx(Ctx)                                 [function, total, symbol(jsonCx)]
               | jsonCxBy(Bool, Ctx)                         [function, total, symbol(jsonCxBy)]   // the text declares SortJSON{}, ..
  syntax JCls ::= jsonExtCls(Bool, JCls) [function, total, symbol(jsonExtCls)]
  syntax JCls ::= jsonSubRead(Bool, JCls) [function, total, symbol(jsonSubRead)]
  syntax HVal ::= jsonValue(JCls) [function, total, symbol(jsonValue)]
  syntax String ::= ticketJsonArg() [function, total, symbol(ticketJsonArg)]   // JSON.json2string at an argument no entry rules

  // ---------------------------------------------------------------- JSONS2J: JSON.string2json at a String literal
  syntax Bool ::= s2jHook(String)                [function, total, symbol(s2jHook)]
                | s2jSym(Map, Map, KoreSymbolId) [function, total, symbol(s2jSym)]
                | s2jDecl(Map, KItem)          [function, total, symbol(s2jDecl)]
  syntax HArgs ::= hargsS2j(Bool)               [symbol(hargsS2j)]   // the one argument a String literal; whether it is written in valid JSON
                 | s2jArgs(Facts, KorePatterns) [function, total, symbol(s2jArgs)]
                 | s2jArgsBy(Bool, HArgs)       [function, total, symbol(s2jArgsBy)]   // String2JSON set aside in the text; the argument read
                 | s2jArgsIn(JsonText, HArgs)   [function, total, symbol(s2jArgsIn)]   // the text's three walks (jsonTextOf); the argument read
  syntax Bool ::= s2jAside(Bool, Bool, Bool) [function, total, symbol(s2jAside)]
  syntax HVal ::= s2jValue(Bool) [function, total, symbol(s2jValue)]
  syntax Bool ::= jsonValid(String)       [function, total, symbol(jsonValid)]
                | jvTop(String, Int)      [function, total, symbol(jvTop)]
                | jvIsWs(Int)             [function, total, symbol(jvIsWs)]
                | jvDigit(Int)            [function, total, symbol(jvDigit)]
                | jvHex(Int)              [function, total, symbol(jvHex)]
                | jvEscLetter(Int)        [function, total, symbol(jvEscLetter)]
                | jvIsE(Int)              [function, total, symbol(jvIsE)]
                | jvIsSign(Int)           [function, total, symbol(jvIsSign)]
                | jvHex4At(String, Int)   [function, total, symbol(jvHex4At)]
  syntax Int ::= jvCh(String, Int)                 [function, total, symbol(jvCh)]        // the code point at the index; -1 outside S
               | jvWs(String, Int)                 [function, total, symbol(jvWs)]
               | jvValue(String, Int)              [function, total, symbol(jvValue)]
               | jvValueAt(String, Int, Int)       [function, total, symbol(jvValueAt)]   // and the code point there
               | jvLit(String, Int, String)        [function, total, symbol(jvLit)]
               | jvLitIn(String, Int, String)      [function, total, symbol(jvLitIn)]
               | jvArr(String, Int)                [function, total, symbol(jvArr)]       // after [ and whitespace
               | jvArrItems(String, Int)           [function, total, symbol(jvArrItems)]
               | jvArrSep(String, Int)             [function, total, symbol(jvArrSep)]
               | jvArrSepAt(String, Int, Int)      [function, total, symbol(jvArrSepAt)]
               | jvObj(String, Int)                [function, total, symbol(jvObj)]       // after { and whitespace
               | jvMembers(String, Int)            [function, total, symbol(jvMembers)]
               | jvMember(String, Int)             [function, total, symbol(jvMember)]
               | jvColon(String, Int)              [function, total, symbol(jvColon)]
               | jvObjSep(String, Int)             [function, total, symbol(jvObjSep)]
               | jvObjSepAt(String, Int, Int)      [function, total, symbol(jvObjSepAt)]
               | jvStr(String, Int)                [function, total, symbol(jvStr)]       // after the opening quotation mark
               | jvStrAt(String, Int, Int)         [function, total, symbol(jvStrAt)]
               | jvEsc(String, Int, Int)           [function, total, symbol(jvEsc)]       // the index after the reverse solidus, its code point
               | jvHex4(String, Int)               [function, total, symbol(jvHex4)]      // the index after u
               | jvNum(String, Int)                [function, total, symbol(jvNum)]
               | jvInt(String, Int, Int)           [function, total, symbol(jvInt)]
               | jvDigits(String, Int)             [function, total, symbol(jvDigits)]    // zero or more digits
               | jvDigits1(String, Int)            [function, total, symbol(jvDigits1)]   // one or more
               | jvFrac(String, Int)               [function, total, symbol(jvFrac)]
               | jvExp(String, Int)                [function, total, symbol(jvExp)]
               | jvExpSign(String, Int)            [function, total, symbol(jvExpSign)]
               | jvExpDigits(String, Int)          [function, total, symbol(jvExpDigits)]
  syntax Gate ::= dvLhsGate(Bool) [function, total, symbol(dvLhsGate)]

  // ---------------------------------------------------------------- STRSLICE: STRING values and hooks
  syntax HVal ::= hStr(String)     [symbol(hStr)]
  syntax DvLit ::= dvLitStr(String) [symbol(dvLitStr)]
  syntax HDom ::= h2Str(String)    [symbol(h2Str)]   // a value stated off the described domain (t171's edges; the -taken mutations)
  syntax HDom ::= "h2Unnamed"      [symbol(h2Unnamed)]
  syntax DecLit ::= decOk(String) [symbol(decOk)]
                  | "decBad"      [symbol(decBad)]
  syntax DvLit ::= strLit(DecLit) [function, total, symbol(strLit)]
  syntax DecLit ::= decodeLit(String)                  [function, total, symbol(decodeLit)]
                  | decFrom(String, Int, String)       [function, total, symbol(decFrom)]
                  | decEsc(String, Int, String)        [function, total, symbol(decEsc)]          // the index after the backslash
                  | decAt(String, Int, String, String) [function, total, symbol(decAt)]           // and the escape's letter
                  | decHex(String, Int, Int, String)   [function, total, symbol(decHex)]          // the digits' index, their number
                  | decCode(Int, String, Int, String)  [function, total, symbol(decCode)]         // the number, the index after it
                  | decWin(String, Int, Int, String)   [function, total, symbol(decWin)]          // the text, its length, the index, the decoded prefix
                  | decRun(String, Int, Int, String, Int) [function, total, symbol(decRun)]       // and the next backslash
                  | decStep(String, Int, Int, String, String) [function, total, symbol(decStep)]  // and the window
                  | decCutGo(String, Int, Int, String, String, Int) [function, total, symbol(decCutGo)]  // and the window's cut
                  | decNext(String, Int, Int, String, DecLit) [function, total, symbol(decNext)]  // and the window's decoding
                  | decJoin(String, DecLit)            [function, total, symbol(decJoin)]
  syntax Int ::= decCut(String, Int)          [function, total, symbol(decCut)]     // the window, an escape boundary in it
               | decCutAt(String, Int)        [function, total, symbol(decCutAt)]   // the window, the next backslash
               | escTail(String)              [function, total, symbol(escTail)]    // the characters an escape takes after its letter
  syntax Int ::= escCode(String)              [function, total, symbol(escCode)]
               | hexWidth(String)             [function, total, symbol(hexWidth)]
               | hexVal(String, Int, Int)     [function, total, symbol(hexVal)]     // the digits, the index, the value so far; -1 at no hex digit
               | hexValBy(String, Int, Int, Int) [function, total, symbol(hexValBy)]
               | hexDigit(String)             [function, total, symbol(hexDigit)]
               | hexIdx(Int)                  [function, total, symbol(hexIdx)]
  syntax Bool ::= scalarValue(Int) [function, total, symbol(scalarValue)]
  syntax KorePattern ::= strDv(KoreSort, String) [function, total, symbol(strDv)]
  syntax String ::= encStr(String, Int, String) [function, total, symbol(encStr)]
                  | encHalves(String, Int)      [function, total, symbol(encHalves)]   // a text, its length
                  | encChar(Int)                [function, total, symbol(encChar)]
                  | hexN(Int, Int)              [function, total, symbol(hexN)]   // the number, the digits
                  | escLetter(Int)              [function, total, symbol(escLetter)]   // escCode's inverse; "" at another code point
  syntax HDom ::= chrDom(List)     [function, total, symbol(chrDom)]
                | ordDom(List)     [function, total, symbol(ordDom)]
                | substrDom(List)  [function, total, symbol(substrDom)]
                | findDom(List)    [function, total, symbol(findDom)]
                | replaceDom(List) [function, total, symbol(replaceDom)]
                | countDom(List)   [function, total, symbol(countDom)]
  syntax Bool ::= substrEdge(String, Int) [function, total, symbol(substrEdge)]   // the string, B = E
  syntax LenPick ::= "lenOccurs" [symbol(lenOccurs)]
                   | "lenNotAt"  [symbol(lenNotAt)]
                   | "lenOffset" [symbol(lenOffset)]
                   | "lenRest"   [symbol(lenRest)]
  syntax LenPick ::= searchAtLength() [function, total, symbol(searchAtLength)]
  syntax HDom ::= findAtLength(LenPick, Int)  [function, total, symbol(findAtLength)]    // the reading, n
                | rfindAtLength(LenPick, Int) [function, total, symbol(rfindAtLength)]   // the reading, n
                | replaceFirstAtLength(LenPick, String) [function, total, symbol(replaceFirstAtLength)]   // the reading, R
  syntax RepPick ::= "repDescription" [symbol(repDescription)]
                   | "repRest"        [symbol(repRest)]
                   | "repEquation"    [symbol(repEquation)]
                   | "repNotPast"     [symbol(repNotPast)]
  syntax RepPick ::= replaceEmptyPick(String, Int) [function, total, symbol(replaceEmptyPick)]    // S, k
  syntax HDom ::= replaceEmpty(String, String, Int)            [function, total, symbol(replaceEmpty)]     // S, R, k
                | replaceEmptyBy(RepPick, String, String, Int) [function, total, symbol(replaceEmptyBy)]   // the pick, S, R, k
  syntax String ::= beforeEach(String, String, Int) [function, total, symbol(beforeEach)]   // R before each of S's first k indices, 0 to n
                  | repeatStr(String, Int)           [function, total, symbol(repeatStr)]    // R repeated k times
  syntax Bool ::= overlapIn(String, String)          [function, total, symbol(overlapIn)]
                | overlapNext(String, String, Int)   [function, total, symbol(overlapNext)]   // R, T, J
  syntax Int ::= countEach(String, String, Int)        [function, total, symbol(countEach)]        // the count so far
               | countEachAt(String, String, Int, Int) [function, total, symbol(countEachAt)]      // S, T, its first occurrence, the count
  syntax HDom ::= rfindDom(List)        [function, total, symbol(rfindDom)]
                | findCharDom(List)     [function, total, symbol(findCharDom)]
                | rfindCharDom(List)    [function, total, symbol(rfindCharDom)]
                | replaceAllDom(List)   [function, total, symbol(replaceAllDom)]
                | replaceFirstDom(List) [function, total, symbol(replaceFirstDom)]
                | rfindDir(HDom, Int, Int) [function, total, symbol(rfindDir)]   // the last position, the last at or before the index, the index
  syntax HDom ::= rfindBelowZero() [function, total, symbol(rfindBelowZero)]
  syntax HDom ::= replaceAllAt(HDom, String, String) [function, total, symbol(replaceAllAt)]   // the count's answer, S, R
  syntax Int ::= lastUpTo(String, String, Int)            [function, total, symbol(lastUpTo)]
               | lastScan(String, String, Int, Int, Int)  [function, total, symbol(lastScan)]       // the index, the last found, B
               | charLastUpTo(String, String, Int)        [function, total, symbol(charLastUpTo)]
               | findCharEq(String, String, Int)          [function, total, symbol(findCharEq)]
               | firstOf(Int, Int)                        [function, total, symbol(firstOf)]        // 1891's choice: the lesser found, -1 where neither is
  syntax Int ::= firstAt(String, String)       [function, total, symbol(firstAt)]
               | countN(String, String, Int)   [function, total, symbol(countN)]   // the count so far
  syntax String ::= replaceN(String, String, String, Int) [function, total, symbol(replaceN)]
                  | prefixOf(String, Int)                 [function, total, symbol(prefixOf)]   // the first I characters
                  | suffixFrom(String, Int)               [function, total, symbol(suffixFrom)] // from index I on
  syntax HDom ::= string2IntDom(List)               [function, total, symbol(string2IntDom)]
                | string2IntBy(IntLit)              [function, total, symbol(string2IntBy)]
                | int2StringDom(List)               [function, total, symbol(int2StringDom)]
                | base2StringDom(List)              [function, total, symbol(base2StringDom)]
                | string2BaseDom(List)              [function, total, symbol(string2BaseDom)]
                | string2BaseBy(Int, String, Int)   [function, total, symbol(string2BaseBy)]   // the sign (0 none, 1 +, -1 -), the rest, the radix
  syntax Bool ::= radixIn(Int)              [function, total, symbol(radixIn)]
                | hasSign(String)           [function, total, symbol(hasSign)]
                | allRadix(String, Int)     [function, total, symbol(allRadix)]
  syntax Int ::= digitOf(String)            [function, total, symbol(digitOf)]       // one character's digit value, either case; -1 where none
               | radixSign(String)          [function, total, symbol(radixSign)]     // a sign character's: -1 at -, 1 else
  syntax String ::= b2sCase(String)              [function, total, symbol(b2sCase)]       // the host's numeral in the decided letter case
  syntax String ::= ticketChrOrd()         [function, total, symbol(ticketChrOrd)]          // t174's settled point, only under t174-rest-evidence
                  | ticketReplaceNeg()     [function, total, symbol(ticketReplaceNeg)]      // t175's point, under its rest
                  | ticketStrUnnamed()     [function, total, symbol(ticketStrUnnamed)]      // a value no sentence names, under some-value

  // ---------------------------------------------------------------- BYTESSLICE: BYTES values and hooks
  syntax HVal ::= hBytes(Bytes) [symbol(hBytes)]    // a host Bytes, inside one application only
                | hEnum(String) [symbol(hEnum)]     // an Endianness or Signedness constructor, by its keyword, both marks naming it (constMark)
  syntax DvLit ::= dvLitBytes(String) [symbol(dvLitBytes)]   // the carrier's text, one character per byte
  syntax HDom ::= h2Bytes(Bytes) [symbol(h2Bytes)]   // a value a rule of kore.k's own states (t178's description)
                | "h2Dest"       [symbol(h2Dest)]    // the value is dest, the first argument, as it is (t478 (2))
  syntax Bytes ::= textBytes(String, Int) [function, total, symbol(textBytes)]   // the text, the index
                 | textHalves(String, Int) [function, total, symbol(textHalves)]   // a text, its length
  syntax String ::= bytesText(Bytes, Int) [function, total, symbol(bytesText)]   // the Bytes, the index
                  | bytesHalves(Bytes, Int) [function, total, symbol(bytesHalves)]   // a Bytes, its length
  syntax DvLit ::= bytesLit(DecLit) [function, total, symbol(bytesLit)]
  syntax Bool ::= allBytes(String, Int) [function, total, symbol(allBytes)]
                | allHalves(String, Int) [function, total, symbol(allHalves)]   // a text, its length
  syntax Set ::= kwEnumsIn(List)            [function, total, symbol(kwEnumsIn)]   // a symbol's attributes
               | kwEnumsOf(Map, KoreSymbolId) [function, total, symbol(kwEnumsOf)]
  syntax String ::= kwOne(Set) [function, total, symbol(kwOne)]
  syntax Bool ::= enumSorted(Map, KoreSort) [function, total, symbol(enumSorted)]   // attributes, the constant's declared result sort
  syntax HArgs ::= enumArg(HVal, HArgs) [function, total, symbol(enumArg)]
                 | enumReread(HArgs) [function, total, symbol(enumReread)]   // the arguments read again at a conversion, or hargsNoDv
                 | argsEnumOf(Map, Map, KorePatterns) [function, total, symbol(argsEnumOf)]   // argsOf, a foreign constructor constant read as hEnum
                 | argInE(Map, Map, KorePattern, HArgs) [function, total, symbol(argInE)]
  syntax HVal ::= constMark(String, String) [function, total, symbol(constMark)]   // symbol'Kywd''s constant, the id's
                | "hEnumParted" [symbol(hEnumParted)]                          // a constant symbol whose two marks part (rest)
  syntax String ::= idKw(String) [function, total, symbol(idKw)]
  syntax String ::= kwOf(Map, KoreSymbolId) [function, total, symbol(kwOf)]
                  | kwCand(List)            [function, total, symbol(kwCand)]
  syntax Bool ::= isEnumKw(String) [function, total, symbol(isEnumKw)]
                | isEndian(String) [function, total, symbol(isEndian)]
                | isSign(String)   [function, total, symbol(isSign)]
  syntax Bool ::= hexLetter(Bytes, Int) [function, total, symbol(hexLetter)]   // the Bytes, the index
  syntax HVal ::= described2(HVal, HVal) [function, total, symbol(described2)]   // the values at the two treatments
  syntax HVal ::= b2iVal(Bytes, String, String) [function, total, symbol(b2iVal)]
  syntax Bool ::= endOrForeign(String)  [function, total, symbol(endOrForeign)]   // a constant of the order's place, or no constant ("")
                | signOrForeign(String) [function, total, symbol(signOrForeign)]
                | b2iConsts(String, String) [function, total, symbol(b2iConsts)]   // the order and the signedness each name a constant of its place
  syntax HVal ::= b2iDesc(Bytes, String, String) [function, total, symbol(b2iDesc)]
  syntax Endianness ::= endOf(String) [function, symbol(endOf)]
  syntax Signedness ::= signOf(String) [function, symbol(signOf)]
  syntax HDom ::= bSubstrDom(List)   [function, total, symbol(bSubstrDom)]
                | bGetDom(List)      [function, total, symbol(bGetDom)]
                | bUpdateDom(List)   [function, total, symbol(bUpdateDom)]
                | replaceAtDom(List) [function, total, symbol(replaceAtDom)]
                | memsetDom(List)    [function, total, symbol(memsetDom)]
                | padDom(List)       [function, total, symbol(padDom)]
                | replAtDom(Int, Int, Int, Bytes, Bytes) [function, total, symbol(replAtDom)]   // L, index, N, dest, src
                | msDom(Int, Int, Int, Int)              [function, total, symbol(msDom)]       // L, index, count, v
  syntax HArgs ::= getArgs(String, Map, Map, KorePatterns, HArgs) [function, total, symbol(getArgs)]   // the hook, attributes, symbols, the arguments, as read
                 | "hargsGetEmpty" [symbol(hargsGetEmpty)]   // BYTES.get at the empty Bytes, its index no literal
  syntax Bool ::= msByte(Int) [function, total, symbol(msByte)]
  syntax HDom ::= padSize(Bytes, Int) [function, total, symbol(padSize)]
  syntax HVal ::= bMInt(String, List)         [function, total, symbol(bMInt)]     // the MInt hook, its arguments
                | bMIntAt(String, HDom, List) [function, total, symbol(bMIntAt)]   // the MInt hook, the Int variant's domain, the arguments read
  syntax HDom ::= bIntDom(String, List)       [function, total, symbol(bIntDom)]   // the Int variant's domain
  syntax String ::= bIntOf(String)            [function, total, symbol(bIntOf)]    // the Int variant's hook
  syntax List ::= mintInts(List)              [function, total, symbol(mintInts)]
  syntax Set ::= mintWidths(List)             [function, total, symbol(mintWidths)]
  syntax Int ::= mintArg(Int, Int)            [function, total, symbol(mintArg)]   // the width, the unsigned reading
  syntax HVal ::= bMIntCall(String, List) [function, total, symbol(bMIntCall)]   // the MInt hook, the held arguments
                | getMIntByte8(Int)       [function, total, symbol(getMIntByte8)]   // getMInt's byte value at MInt{8}
  syntax LenBand ::= "lbLow" [symbol(lbLow)] | "lbMid" [symbol(lbMid)] | "lbHigh" [symbol(lbHigh)]
  syntax LenBand ::= lenBand(Int, Int) [function, total, symbol(lenBand)]   // the width, the length
  syntax HVal ::= bLenMInt(Int, Int, Bytes)     [function, total, symbol(bLenMInt)]   // the width, the length, the Bytes
                | bLenBand(LenBand, Int, Bytes) [function, total, symbol(bLenBand)]   // the band, the width, the Bytes
                | bLenCall(Int, Bytes)          [function, total, symbol(bLenCall)]   // the width, the Bytes
  syntax MInt{8}   ::= ml8(Bytes)   [function, total, symbol(ml8)]
  syntax MInt{64}  ::= ml64(Bytes)  [function, total, symbol(ml64)]
  syntax MInt{256} ::= ml256(Bytes) [function, total, symbol(ml256)]
  syntax Bool ::= codecName(String) [function, total, symbol(codecName)]
  syntax Int ::= cuSize(String) [function, total, symbol(cuSize)]   // the bytes of one code unit
  syntax Endianness ::= cuEnd(String) [function, total, symbol(cuEnd)]
  syntax HDom ::= decDom(String, Bytes)   [function, total, symbol(decDom)]
                | decUnits(String, Bytes) [function, total, symbol(decUnits)]
  syntax Int ::= cuAt(Bytes, Endianness, Int, Int) [function, total, symbol(cuAt)]   // the Bytes, the order, K, J
  syntax Bool ::= cuAll32(Bytes, Endianness, Int) [function, total, symbol(cuAll32)]   // every unit from J a scalar value
                | u16Ok(Bytes, Endianness, Int)   [function, total, symbol(u16Ok)]     // the 16-bit units from J partition by Table 3-5
                | u8Ok(Bytes, Int)                [function, total, symbol(u8Ok)]      // the bytes from J partition by Table 3-7
                | u8In(Bytes, Int, Int, Int)      [function, total, symbol(u8In)]      // the byte at J in Lo..Hi
                | cuScalar(Int) [function, total, symbol(cuScalar)]
                | cuSur(Int)    [function, total, symbol(cuSur)]
                | cuHigh(Int)   [function, total, symbol(cuHigh)]
                | cuLow(Int)    [function, total, symbol(cuLow)]
  syntax Int ::= u8Row(Bytes, Int) [function, total, symbol(u8Row)]
  syntax String ::= ticketDecodeSubst()     [function, total, symbol(ticketDecodeSubst)]   // only under t541-maximal-subparts-taken
  syntax String ::= ticketBytesEnum()        [function, total, symbol(ticketBytesEnum)]
                  | ticketBytesStringMap()   [function, total, symbol(ticketBytesStringMap)]
                  | ticketMemsetEmptyOff()   [function, total, symbol(ticketMemsetEmptyOff)]

  // ================================================================ 12. collections (C1)
  syntax String ::= ticketCollArg()   [function, total, symbol(ticketCollArg)]     // a collection read at a value no unit, element or concatenation term builds
  syntax CollSort ::= "collMap"   [symbol(collMap)]
                    | "collSet"   [symbol(collSet)]
                    | "collKItem" [symbol(collKItem)]
                    | "collList"  [symbol(collList)]
                    | "collInt"   [symbol(collInt)]
                    | "collBool"  [symbol(collBool)]
                    | "collMInt"  [symbol(collMInt)]   // lane KDLIST: an MInt index place, a sort hooked MINT.MInt
                    | "collRMap"  [symbol(collRMap)]    // a RangeMap place (section 12 (d))
                    | "collRange" [symbol(collRange)]   // a Range place (section 12 (d))
                    | "collBuf"   [symbol(collBuf)]   // a StringBuffer place (section 12 (e))
                    | "collStr"   [symbol(collStr)]   // a String place (section 12 (e))
  syntax CollSig  ::= csig(List, CollSort) [symbol(csig)]   // the argument places, the result's
                    | "noCSig"             [symbol(noCSig)]
  syntax CollSig  ::= cSigOf(String) [function, total, symbol(cSigOf)]
  syntax Bool ::= c1Hook(String) [function, total, symbol(c1Hook)]
  syntax Bool ::= c1Sym(Map, Map, KoreSymbolId)               [function, total, symbol(c1Sym)]
                | c1Sig(Map, Map, KItem, CollSig)            [function, total, symbol(c1Sig)]
                | collSortsAre(Map, Map, KoreSorts, List)      [function, total, symbol(collSortsAre)]
                | collSortIs(Map, Map, KoreSort, CollSort)     [function, total, symbol(collSortIs)]
                | collSortBy(Bool, Map, Map, KoreId, CollSort) [function, total, symbol(collSortBy)]
                | elemPasses(Map, ElemOf, CollSort)            [function, total, symbol(elemPasses)]
                | elemDeclPasses(KItem, CollSort)            [function, total, symbol(elemDeclPasses)]
  syntax String ::= collDomain(CollSort) [function, total, symbol(collDomain)]
  syntax KoreSort ::= kitemSort() [function, total, symbol(kitemSort)]
  syntax KoreSort ::= rangeSort() [function, total, symbol(rangeSort)]
  syntax Bool ::= c1Or(Bool, Map, Map, KoreSymbolId, String)       [function, total, symbol(c1Or)]
                | c1SymBy(Map, Map, KoreSymbolId, String)          [function, total, symbol(c1SymBy)]
                | cellSym(Map, Map, KoreSymbolId)                  [function, total, symbol(cellSym)]
                | cellSymBy(Map, Map, KoreSymbolId, String)        [function, total, symbol(cellSymBy)]
                | cellSymKind(Map, Map, KoreSymbolId, String, CollSort) [function, total, symbol(cellSymKind)]
                | cellSig(Map, Map, KItem, CollRole, CollSort)   [function, total, symbol(cellSig)]
                | cellSort(Map, Map, KoreSort, CollSort)           [function, total, symbol(cellSort)]
                | cellSortBy(Bool, Map, Map, KoreSort)             [function, total, symbol(cellSortBy)]
                | cellElemAt(Map, ElemOf, KoreSorts)               [function, total, symbol(cellElemAt)]
                | declArgsAre(KItem, KoreSorts)                  [function, total, symbol(declArgsAre)]
  syntax Bool ::= c1Decl(Bool, Map, Map, KoreSymbolId, String) [function, total, symbol(c1Decl)]
                | declElemRng(Bool, Map, Map, KoreSymbolId)  [function, total, symbol(declElemRng)]
                | declElemSig(Map, KoreSymbolId, KItem)    [function, total, symbol(declElemSig)]
                | oneInjSym(MaybeSym)                        [function, total, symbol(oneInjSym)]
  syntax KItem ::= "cellsKey" [symbol(cellsKey)]
  syntax List ::= cellsIn(Map) [function, total, symbol(cellsIn)]   // a List of CellDecl
  syntax CollSort ::= "collCellSet" [symbol(collCellSet)]
  syntax CollSort ::= concatKind(CollSort, Ctx, KoreSymbolId) [function, total, symbol(concatKind)]
  syntax ElemOf ::= "noElem"               [symbol(noElem)]
                  | elemIs(KoreSymbolId)   [symbol(elemIs)]
                  | "elemBad"              [symbol(elemBad)]
  syntax ElemOf ::= elemOf(List, ElemOf)     [function, total, symbol(elemOf)]   // the attributes
                  | elemStep(ElemOf, ElemOf) [function, total, symbol(elemStep)]
  syntax EvRes ::= hookAt(Bool, Ctx, Map, List, Map, KoreSymbolId, KorePatterns)   [function, total, symbol(hookAt)]
                 | collAt(String, Ctx, Map, List, Map, KoreSymbolId, KorePatterns) [function, total, symbol(collAt)]
                 | lookupAt(Bool, Ctx, Map, List, Map, KoreSymbolId, KorePatterns) [function, total, symbol(lookupAt)]
                 | standing(Dec, CollSort, Ctx, Map, List, Map, KorePattern)       [function, total, symbol(standing)]
  syntax EvRes ::= hookAtBy(Ctx, Map, KoreSymbolId, EvArgs) [function, total, symbol(hookAtBy)]
  syntax Bool ::= mulZeroHeld(Map, KorePatterns) [function, total, symbol(mulZeroHeld)]
  syntax EvRes ::= evHookNear(EvRes)                        [symbol(evHookNear)]
                 | nearBy(Bool, KoreSymbolId, EvArgs, EvRes) [function, total, symbol(nearBy)]   // unnamed-or-none assumed, F, its arguments, hookApp's answer
  syntax EvRes ::= holdColl(EvRes, Map, KoreSymbolId, KoreSorts, KorePatterns) [function, total, symbol(holdColl)]
  syntax KorePattern ::= standTerm(CollSort, Ctx, Map, List, Map, KorePattern) [function, total, symbol(standTerm)]
                       | standBy(CollRole, CollSort, Ctx, Map, List, Map, KoreSymbolId, KorePatterns) [function, total, symbol(standBy)]
                       | standArgs(KoreSymbolId, EvArgs, KorePatterns) [function, total, symbol(standArgs)]
  syntax KorePattern ::= standVal(CollSort, Ctx, Map, List, Map, EvRes, KorePattern) [function, total, symbol(standVal)]
  syntax CollSort ::= collKindOf(String) [function, total, symbol(collKindOf)]   // a unit, element or concatenation hook
  syntax Bool ::= plainHook(Ctx, KoreSymbolId) [function, total, symbol(plainHook)]
  syntax Pair ::= pr(KorePattern, KorePattern) [symbol(pr)]
  syntax Dec  ::= decItems(List)  [symbol(decItems)]
                | "decNone"       [symbol(decNone)]
                | decStop(EvRes)  [symbol(decStop)]
                | decTally(Int, List) [symbol(decTally)]   // a list known by its number of items and the items it holds, each at least once (makeItems, tallyCat)
  syntax Dec  ::= "decNoneStated"     [symbol(decNoneStated)]
                | "decNoneDecided"    [symbol(decNoneDecided)]
                | decStated(Ctx, KoreSymbolId, Dec) [function, total, symbol(decStated)]   // .., the concatenation symbol, its Dec
                | decStatedBy(EvRes)  [function, total, symbol(decStatedBy)]
  syntax CollRole ::= "roleUnit"   [symbol(roleUnit)]
                    | "roleElem"   [symbol(roleElem)]
                    | "roleConcat" [symbol(roleConcat)]
                    | "roleOther"  [symbol(roleOther)]
  syntax CollRole ::= collRole(CollSort, String) [function, total, symbol(collRole)]
  syntax Dec ::= dec(CollSort, Ctx, Map, List, Map, KorePattern) [function, total, symbol(dec)]
               | decHead(CollSort, CollRole, Bool, Ctx, Map, List, Map, KoreSymbolId, KorePatterns) [function, total, symbol(decHead)]
               | decVal(CollSort, Ctx, Map, List, Map, EvRes)   [function, total, symbol(decVal)]
               | elemDec(CollSort, EvArgs)                      [function, total, symbol(elemDec)]
               | concatDec(Facts, CollSort, Dec, Dec)           [function, total, symbol(concatDec)]
               | crossed(CollSort, KeyV, List, List)            [function, total, symbol(crossed)]
  syntax Dec ::= foreignUnit(CollSort, Ctx, KoreSymbolId, KItem) [function, total, symbol(foreignUnit)]
  syntax EvArgs ::= collImageArgs(CollSort, Ctx, Map, List, Map, KorePatterns) [function, total, symbol(collImageArgs)]
                  | collImageVals(Facts, Map, EvArgs) [function, total, symbol(collImageVals)]
  syntax Bool ::= collImages(Facts, Map, KorePatterns) [function, total, symbol(collImages)]
                | collImage(Facts, Map, KorePattern) [function, total, symbol(collImage)]
  syntax Dec ::= checkedConcat(CollSort, Ctx, KoreSymbolId, Dec, Dec) [function, total, symbol(checkedConcat)]
  syntax Bool ::= collTermAt(CollSort, Ctx, KorePattern) [function, total, symbol(collTermAt)]
  syntax List ::= keysOf(CollSort, List) [function, total, symbol(keysOf)]   // the keys of pairs, or the items
  syntax KeyV ::= "kSame"      [symbol(kSame)]
                | "kApart"     [symbol(kApart)]
                | kUndec(Why)  [symbol(kUndec)]
  syntax KeyV ::= crossAll(Facts, List, List)                 [function, total, symbol(crossAll)]
                | crossOne(Facts, KorePattern, List)          [function, total, symbol(crossOne)]
                | keyJoin(KeyV, KeyV)                         [function, total, symbol(keyJoin)]
                | keyBy(Facts, KorePattern, KorePattern)      [function, total, symbol(keyBy)]
                | keyOf(Match, Why)                           [function, total, symbol(keyOf)]
  syntax KeyV ::= kAsk(Param)            [symbol(kAsk)]
                | keyAskBy(Ask, KeyV)    [function, total, symbol(keyAskBy)]
                | crossAsk(Facts, List, List)          [function, total, symbol(crossAsk)]
                | crossAskOne(Facts, KorePattern, List) [function, total, symbol(crossAskOne)]
  syntax Ord ::= askOrder(Param, Param) [function, total, symbol(askOrder)]
  syntax KeyV ::= askLesser(Param, Param, Ord) [function, total, symbol(askLesser)]
  syntax Bool ::= collPat(Facts, KorePattern)       [function, total, symbol(collPat)]
                | collPatSA(Map, Map, KorePattern)  [function, total, symbol(collPatSA)]
  syntax Bool ::= collValues(Facts, KorePattern, KorePattern) [function, total, symbol(collValues)]
                | listCountApart(Facts, KorePattern, KorePattern) [function, total, symbol(listCountApart)]   // two List terms of different counts, a make on one's spine
                | madeOn(Facts, KorePattern)                    [function, total, symbol(madeOn)]           // a LIST.make application on the term's concatenation spine
                | collValueSA(Map, Map, KorePattern)          [function, total, symbol(collValueSA)]
                | collWhole(PatParts)                         [function, total, symbol(collWhole)]
  syntax Int ::= listTally(Facts, KorePattern)                  [function, total, symbol(listTally)]        // the term's number of items, -1 where unread
               | tallyCount(IdxOf)                              [function, total, symbol(tallyCount)]
               | tallySum(Int, Int)                             [function, total, symbol(tallySum)]
  syntax CollRole ::= lhsRole(Map, Map, KoreSymbolId)     [function, total, symbol(lhsRole)]
                    | lhsRoleBy(CollSort, Bool, String)   [function, total, symbol(lhsRoleBy)]
  syntax Bool ::= libSig(Map, Map, KoreSymbolId)          [function, total, symbol(libSig)]
                | framesRuled(CollSort, Bool, PatParts)   [function, total, symbol(framesRuled)]
  syntax PatParts ::= pp(List, List, Bool)                     [symbol(pp)]
  syntax PatParts ::= patParts(Map, Map, KorePattern)          [function, total, symbol(patParts)]
                    | ppRole(CollRole, Map, Map, KorePattern)  [function, total, symbol(ppRole)]
                    | ppJoin(PatParts, PatParts)               [function, total, symbol(ppJoin)]
  syntax List ::= ppEls(PatParts) [function, total, symbol(ppEls)]
                | ppFrames(PatParts) [function, total, symbol(ppFrames)]
  syntax Why ::= oneWayEls(Facts, List) [function, total, symbol(oneWayEls)]
  syntax KorePattern  ::= collHide(Map, Map, KorePattern)            [function, total, symbol(collHide)]
                        | collHideBy(Bool, Map, Map, KorePattern)    [function, total, symbol(collHideBy)]
                        | hideParts(Map, Map, PatParts, KorePattern) [function, total, symbol(hideParts)]
                        | hideChain(Map, Map, List)                  [function, total, symbol(hideChain)]
  syntax KorePatterns ::= collHideAll(Map, Map, KorePatterns)        [function, total, symbol(collHideAll)]
  syntax List ::= elsArgs(List)          [function, total, symbol(elsArgs)]
                | patsList(KorePatterns) [function, total, symbol(patsList)]
  syntax Bool ::= collRead(Map, Map, KorePattern) [function, total, symbol(collRead)]
  syntax ItemsOf ::= termPairs(Map, Map, KorePattern)          [function, total, symbol(termPairs)]
                   | pairsBy(CollRole, Map, Map, KorePattern)  [function, total, symbol(pairsBy)]
  syntax RestB ::= rb(KoreSymbolId, ElemOf)                 [symbol(rb)]
  syntax RestB ::= restB(Map, Map, KoreSymbolId)            [function, total, symbol(restB)]
                 | restBDecl(Map, Map, KoreSymbolId, KItem) [function, total, symbol(restBDecl)]   // .., G's entry
  syntax Match ::= collMatch(Facts, KorePattern, KorePattern)               [function, total, symbol(collMatch)]
                 | collMatchAt(CollSort, Facts, RestB, Why, KorePattern, ItemsOf) [function, total, symbol(collMatchAt)]
                 | listMatchBy(Facts, RestB, Why, ItemsOf, ItemsOf)         [function, total, symbol(listMatchBy)]
                 | collMatchBy(Facts, RestB, Why, PatParts, ItemsOf)        [function, total, symbol(collMatchBy)]
                 | collDone(Why, Acc)                                       [function, total, symbol(collDone)]
                 | frameMatch(KorePattern, RestB, List)                     [function, total, symbol(frameMatch)]
  syntax MAcc ::= assign(Facts, RestB, Why, List, List, List, Acc, MAcc)                     [function, total, symbol(assign)]   // .., element patterns, pairs left, frames, ..
                | pick(Facts, RestB, Why, KorePattern, List, List, List, List, Acc, MAcc)    [function, total, symbol(pick)]     // .., the pattern, the others, pairs to try, pairs passed, frames, ..
                | frames(Facts, RestB, Why, List, List, Acc, MAcc)                           [function, total, symbol(frames)]   // .., frames, pairs left, ..
                | frameSplit(Facts, RestB, Why, KorePattern, List, List, List, List, Acc, MAcc) [function, total, symbol(frameSplit)]   // .., the frame, the frames after it, pairs to place, its pairs, theirs, ..
                | collEach(Why, List, MAcc)                                                  [function, total, symbol(collEach)]
  syntax Acc ::= pairAcc(Facts, Acc, KorePattern, KItem) [function, total, symbol(pairAcc)]
  syntax KorePattern ::= restOf(KoreSymbolId, KorePattern, List) [function, total, symbol(restOf)]
  syntax ItemsOf ::= listParts(Map, Map, KorePattern)             [function, total, symbol(listParts)]
                   | listPartsBy(CollRole, Map, Map, KorePattern) [function, total, symbol(listPartsBy)]
  syntax MAcc ::= listWalk(Facts, RestB, Why, List, List, Acc, MAcc)                       [function, total, symbol(listWalk)]     // .., parts left, items left, ..
                | listFrame(Facts, RestB, Why, KorePattern, List, List, Acc, MAcc)         [function, total, symbol(listFrame)]    // .., the frame, parts after it, items left, ..
                | listSuffix(Facts, RestB, Why, KorePattern, List, List, List, Acc, MAcc)  [function, total, symbol(listSuffix)]   // .., the frame, its items, parts after it, items left, ..
  syntax MAcc ::= listFrameBy(Bool, Facts, RestB, Why, KorePattern, List, List, Acc, MAcc)   [function, total, symbol(listFrameBy)]   // a frame after it, ..
                | listCut(Facts, RestB, Why, KorePattern, List, List, List, Acc, MAcc)     [function, total, symbol(listCut)]       // .., the frame, parts after it, its items, items left, ..
  syntax Bool ::= framesIn(List) [function, total, symbol(framesIn)]
  syntax List ::= takeL(Int, List) [function, total, symbol(takeL)]
                | dropL(Int, List) [function, total, symbol(dropL)]
  syntax Why ::= headValueWhy(Facts, KoreSymbolId, KorePatterns)       [function, total, symbol(headValueWhy)]
               | headGuard(Why, Bool, Facts, KoreSymbolId, KorePatterns) [function, total, symbol(headGuard)]
               | guardBy(Why, KeyV)                                     [function, total, symbol(guardBy)]
               | unnamedBy(Why, Bool)                                   [function, total, symbol(unnamedBy)]
  syntax Bool ::= concatGuarded(Facts, KoreSymbolId)                    [function, total, symbol(concatGuarded)]
                | c1SymIf(Bool, Map, Map, KoreSymbolId)                 [function, total, symbol(c1SymIf)]   // c1Sym where the Bool, a test of F's hook name, holds
                | setMapConcatHook(String)                              [function, total, symbol(setMapConcatHook)]
                | unitElemHook(String)                                  [function, total, symbol(unitElemHook)]
                | rmGuardHook(String)                                   [function, total, symbol(rmGuardHook)]
                | hookUnnamedAt(Bool, Facts, KoreSymbolId, KorePatterns) [function, total, symbol(hookUnnamedAt)]   // F an H1 hook (h1Sym)
                | hookUnnamedBy(String, HArgs)                          [function, total, symbol(hookUnnamedBy)]
  syntax Bool ::= declSilentUnn(Bool, String, HArgs) [function, total, symbol(declSilentUnn)]   // the one-value fact written, the hook, its arguments
                | declSilentUnnV(Bool, HVal)         [function, total, symbol(declSilentUnnV)]
  syntax EqItem ::= fnBoundSym(KoreSymbolId) [symbol(fnBoundSym)]
  syntax FnRen  ::= fnRen(Map)   [symbol(fnRen)]   // Vi |-> Xi, read from the premise's \in conjuncts
                  | "fnRenNone"  [symbol(fnRenNone)]
  syntax Set ::= fnBoundOf(Map, Map, Map, List)               [function, total, symbol(fnBoundOf)]   // f |-> its kept eqn List, symbols, attributes, the fs to visit
               | fnBoundEq(Map, Map, KoreSymbolId, List)      [function, total, symbol(fnBoundEq)]   // symbols, attributes, f, its eqn List
               | fnBoundRhs(KorePatterns, FnRen, List)        [function, total, symbol(fnBoundRhs)]  // the argument variables, the premise's names, the right side's conjuncts
  syntax FnRen ::= fnBoundRen(List, Set, Map)                 [function, total, symbol(fnBoundRen)]  // the premise's conjuncts, the argument variables' names, Vi |-> Xi
  syntax KorePatterns ::= fnRenAll(KorePatterns, Map)         [function, total, symbol(fnRenAll)]
  syntax Bool ::= fnBoundAt(Facts, KoreSymbolId)              [function, total, symbol(fnBoundAt)]
  syntax Why  ::= fnBoundSome(Why, Why)                       [function, total, symbol(fnBoundSome)]
  syntax Bool ::= unitElemHooked(Facts, KoreSymbolId)          [function, total, symbol(unitElemHooked)]
  syntax Bool ::= rmGuarded(Facts, KoreSymbolId)               [function, total, symbol(rmGuarded)]
  syntax Why  ::= rmGuardBy(Why, Dec)                          [function, total, symbol(rmGuardBy)]
  syntax Dec  ::= rmShown(Why, Facts, KorePattern)             [function, total, symbol(rmShown)]
                | rmShownBy(Why, Facts, CollRole, KorePatterns) [function, total, symbol(rmShownBy)]
  syntax Ctx  ::= rmFactsCx(Facts)                             [function, total, symbol(rmFactsCx)]
  syntax Bool ::= rmChGuarded(Facts, KoreSymbolId) [function, total, symbol(rmChGuarded)]
  syntax Why  ::= rmChGuardBy(Why, Dec)            [function, total, symbol(rmChGuardBy)]
  syntax Bool ::= chGuarded(Facts, KoreSymbolId) [function, total, symbol(chGuarded)]
  syntax Why  ::= chGuardBy(Why, ItemsOf)        [function, total, symbol(chGuardBy)]
  syntax ItemsOf ::= itemsOk(List) [symbol(itemsOk)]
                   | "itemsNone"   [symbol(itemsNone)]
  syntax ItemsOf ::= collItems(Facts, CollSort, KorePattern)            [function, total, symbol(collItems)]
                   | itemsBy(Facts, CollSort, CollRole, KorePatterns)   [function, total, symbol(itemsBy)]
                   | itemsJoin(ItemsOf, ItemsOf)                        [function, total, symbol(itemsJoin)]
  syntax KeyV ::= "kNoItems" [symbol(kNoItems)]
  syntax KeyV ::= crossItems(Facts, ItemsOf, ItemsOf) [function, total, symbol(crossItems)]
  syntax EvRes ::= keptOf(Map, List, EvRes)                         [function, total, symbol(keptOf)]
                 | lookupDec(Map, Facts, KoreSort, Dec, EvArgs)      [function, total, symbol(lookupDec)]
  syntax List  ::= itemResids(Map, Map, List)                        [function, total, symbol(itemResids)]   // the attributes, the readings, ..
                 | decResids(Map, Map, Dec)                          [function, total, symbol(decResids)]
                 | argResids(Map, Map, EvArgs)                       [function, total, symbol(argResids)]
                 | evResids(Map, Map, EvRes)                         [function, total, symbol(evResids)]
                 | keptResids(Map, Map, KorePattern)                 [function, total, symbol(keptResids)]
                 | keptResidsAll(Map, Map, KorePatterns)             [function, total, symbol(keptResidsAll)]
                 | heldDvsIn(Map, Map, KorePattern)                  [function, total, symbol(heldDvsIn)]
                 | heldDvsInAll(Map, Map, KorePatterns)              [function, total, symbol(heldDvsInAll)]
                 | heldDvBy(Why, KorePattern)                        [function, total, symbol(heldDvBy)]
  syntax EvRes ::= keptStop(List, EvRes) [function, total, symbol(keptStop)]
                 | appMarked(List, EvRes) [function, total, symbol(appMarked)]
  syntax Param ::= "pDropMark" [symbol(pDropMark)]
  syntax KorePattern ::= dropMark(KorePattern, List) [symbol(dropMark)]
  syntax EvRes ::= keptIn(Map, Map, List, EvRes) [function, total, symbol(keptIn)]
  syntax List ::= dvUniq(List, List) [function, total, symbol(dvUniq)]   // the kept, the rest
  syntax Bool ::= sameDvIn(KorePattern, List) [function, total, symbol(sameDvIn)]
  syntax Bool ::= isOneVal(EvRes) [function, total, symbol(isOneVal)]
  syntax Bool ::= isDropMark(KorePattern)       [function, total, symbol(isDropMark)]
                | marksIn(List)                 [function, total, symbol(marksIn)]
  syntax KorePattern  ::= unmark(KorePattern)       [function, total, symbol(unmark)]
  syntax KorePatterns ::= unmarkAll(KorePatterns)   [function, total, symbol(unmarkAll)]
  syntax List ::= unmarkList(List)                  [function, total, symbol(unmarkList)]
                | markDs(KorePattern)               [function, total, symbol(markDs)]
                | markDsAll(KorePatterns)           [function, total, symbol(markDsAll)]
  syntax LookV ::= lookFound(KorePattern) [symbol(lookFound)]
                 | "lookNone"             [symbol(lookNone)]
                 | lookUndec(Why)         [symbol(lookUndec)]
  syntax LookV ::= lookIn(Facts, List, KorePattern) [function, total, symbol(lookIn)]
                 | lookJoin(LookV, LookV)           [function, total, symbol(lookJoin)]
                 | lookOf(KeyV, KorePattern)        [function, total, symbol(lookOf)]
  syntax EvRes ::= lookupBy(Facts, KoreSort, Dec, EvArgs) [function, total, symbol(lookupBy)]
                 | lookAt(KoreSort, LookV)                [function, total, symbol(lookAt)]
  syntax Bool ::= listOp(String) [function, total, symbol(listOp)]
  syntax IdxOf ::= idx(Int)        [symbol(idx)]
                 | idxStop(EvRes)  [symbol(idxStop)]
  syntax IdxOf ::= idxOf(Map, String, KorePattern) [function, total, symbol(idxOf)]
                 | idxLit(String, DvLit)            [function, total, symbol(idxLit)]
  syntax Bool ::= makePast(Int)                     [function, total, symbol(makePast)]          // a LIST.make count past hostIntBits (read at N >= 0)
                | makePastCount(Bool, IdxOf)        [function, total, symbol(makePastCount)]     // h1Sym, the count's reading
                | heldMakePast(Ctx, KItem)          [function, total, symbol(heldMakePast)]      // a bound value: LIST.make held past hostIntBits
  syntax Dec ::= itemDec(Bool, Ctx, Map, List, Map, KorePattern)                    [function, total, symbol(itemDec)]
               | makeArgsDec(EvArgs, Ctx, Map, List, Map, KorePattern)              [function, total, symbol(makeArgsDec)]
               | makeItems(IdxOf, KorePattern, Bool, Ctx, Map, List, Map, KorePattern) [function, total, symbol(makeItems)]
  syntax Bool ::= makeArgsHold(Ctx, Map, KorePatterns)                              [function, total, symbol(makeArgsHold)]
  syntax List ::= madeOnce(Int, KorePattern)                                        [function, total, symbol(madeOnce)]      // the items make(N, V) holds, each once
  syntax Dec ::= tallyCat(Dec, Dec, Ctx, Map, List, Map, KorePattern)               [function, total, symbol(tallyCat)]      // the operands' readings, .., the concatenation
  syntax Bool ::= madeIn(Ctx, Map, KorePattern)                                     [function, total, symbol(madeIn)]        // a LIST.make application on L's concatenation spine
                | heldPastIn(Ctx, Map, KorePattern)                                 [function, total, symbol(heldPastIn)]    // L, or the value L is bound to, held past hostIntBits
  syntax EvRes ::= catHeldBy(Ctx, Map, KoreSymbolId, EvArgs)                        [function, total, symbol(catHeldBy)]     // a concatenation with a held operand, at its operands' reading
                 | catHeldOut(Why, Ctx, Map, KoreSymbolId, KorePatterns)            [function, total, symbol(catHeldOut)]    // the operands' one-value Why, .., the operands' values
  syntax EvRes ::= getTallyAt(IdxOf, Int, KorePattern)                              [function, total, symbol(getTallyAt)]    // the index, the number of items, their one item
  syntax ItemsOf ::= matchPairs(Facts, KorePattern, KorePattern)                    [function, total, symbol(matchPairs)]    // the pattern, the term
                   | madePairs(Facts, ItemsOf, KorePattern)                         [function, total, symbol(madePairs)]     // the pattern's parts, the held application
                   | madeSplit(IdxOf, KorePattern, List, Int, Int)                  [function, total, symbol(madeSplit)]     // the count, the application, the parts, leading element patterns, frames
  syntax Bool ::= madeHeld(Facts, KorePattern)                                      [function, total, symbol(madeHeld)]
  syntax Int ::= leadEls(List)                                                      [function, total, symbol(leadEls)]
               | frameCount(List)                                                   [function, total, symbol(frameCount)]
  syntax List ::= madeEls(List, KorePattern, Int)                                   [function, total, symbol(madeEls)]       // the parts (the first element pattern's head), the item, how many
  syntax EvRes ::= listAt(String, Bool, Ctx, Map, List, Map, KoreSymbolId, KorePatterns)               [function, total, symbol(listAt)]
                 | listBy(String, Ctx, Map, List, Map, KoreSymbolId, KorePattern, Dec, EvArgs)         [function, total, symbol(listBy)]
                 | listVal(String, Ctx, Map, List, Map, KoreSymbolId, KorePattern, List, KorePatterns) [function, total, symbol(listVal)]
                 | getAt(IdxOf, List)                                                                  [function, total, symbol(getAt)]
                 | updAt(IdxOf, List, Map, KorePattern, KorePattern)                                   [function, total, symbol(updAt)]
  syntax ItemsKept ::= itemsKept(List) [symbol(itemsKept)]   // the items a list hook's value holds, in order
                     | "itemsKeptAll" [symbol(itemsKeptAll)]   // not known item by item: every item may be held
  syntax ItemsKept ::= listKept(String, Ctx, List, KorePatterns) [function, total, symbol(listKept)]
                     | rangeKept(IdxOf, IdxOf, List)           [function, total, symbol(rangeKept)]
  syntax EvRes ::= droppedHeldBy(ItemsKept, Ctx, Map, List, Map, KoreSymbolId, KorePattern, KorePatterns, List, List, EvRes) [function, total, symbol(droppedHeldBy)]
  syntax Bool ::= keptHold(Facts, Map, List) [function, total, symbol(keptHold)]
  syntax List ::= listDropArgs(String, KorePatterns) [function, total, symbol(listDropArgs)]
  syntax List ::= listArgResids(String, Map, Map, KorePatterns) [function, total, symbol(listArgResids)]
  syntax EvRes ::= collChecked(Facts, Map, List, List, EvRes) [function, total, symbol(collChecked)]
                 | writtenHeld(Facts, Map, List, EvRes) [function, total, symbol(writtenHeld)]
                 | unwrHeld(Why, EvRes) [function, total, symbol(unwrHeld)]
  syntax Why ::= itemsWhy(Facts, Map, List, EvRes) [function, total, symbol(itemsWhy)]
               | dropWhy(Map, Why, KorePattern, EvRes) [function, total, symbol(dropWhy)]
  syntax EvRes ::= "evCollRest" [symbol(evCollRest)]
                 | "evCollHeld" [symbol(evCollHeld)]
                 | collRestBy(EvRes, Ctx, Map, List, Map, KoreSymbolId, KorePattern, KorePatterns) [function, total, symbol(collRestBy)]
                 | collRestOf(EvRes, Map, KoreSymbolId, KorePatterns)                           [function, total, symbol(collRestOf)]
                 | collResidBy(Bool, KoreSymbolId, KorePatterns)                               [function, total, symbol(collResidBy)]
  syntax Bool ::= collKept(EvRes) [function, total, symbol(collKept)]
  syntax EvRes ::= rangeSorted(Ctx, KoreSort, List, IdxOf, IdxOf, EvRes) [function, total, symbol(rangeSorted)]
  syntax Bool ::= termAtSort(Map, KorePattern, KoreSort)                [function, total, symbol(termAtSort)]
  syntax Bool ::= sameAsFirst(KItem) [function, total, symbol(sameAsFirst)]
  syntax Repl ::= repl(KorePattern, Int) [symbol(repl)]
  syntax Repl ::= replAt(Map, KorePattern, Int, KorePattern)                         [function, total, symbol(replAt)]
                | replBy(CollRole, Map, KoreSymbolId, KorePatterns, Int, KorePattern) [function, total, symbol(replBy)]
                | replCat(KoreSymbolId, Repl, Map, KorePattern, KorePattern)          [function, total, symbol(replCat)]
                | replJoin(KoreSymbolId, KorePattern, Repl)                           [function, total, symbol(replJoin)]
  syntax KorePattern ::= replOut(Repl) [function, total, symbol(replOut)]
  syntax String ::= ticketListUnwritten() [function, total, symbol(ticketListUnwritten)]   // a List value the sort names no unit, element or concatenation to write
  syntax Bool ::= sameFirstAt(Map, KoreSymbolId)  [function, total, symbol(sameFirstAt)]
                | sameSecondAt(Map, KoreSymbolId) [function, total, symbol(sameSecondAt)]
                | sameSecond(KItem)             [function, total, symbol(sameSecond)]
  syntax KoreSort ::= resultAt(Map, KoreSymbolId) [function, total, symbol(resultAt)]
  syntax ElemOf ::= "elemMistyped" [symbol(elemMistyped)]
  syntax ElemOf ::= roleSym(Map, Map, CollSort, KoreSort, CollRole, Bool)               [function, total, symbol(roleSym)]
                  | roleSymIn(Map, Map, CollSort, KoreSort, CollRole, Bool, List, ElemOf) [function, total, symbol(roleSymIn)]
                  | roleLeast(Map, ElemOf, KoreSymbolId)                               [function, total, symbol(roleLeast)]
                  | roleKept(Map, ElemOf, KoreSymbolId, Bool)                          [function, total, symbol(roleKept)]
  syntax Bool ::= roleShape(CollRole, KoreSort, CollSig, KItem) [function, total, symbol(roleShape)]   // .., the hook's csig, G's entry
  syntax CollSig ::= roleSigOf(Map, CollSort, CollRole, KoreSymbolId) [function, total, symbol(roleSigOf)]
                   | roleSigIn(CollSort, CollRole, List)              [function, total, symbol(roleSigIn)]
  syntax Bool ::= roleHookIn(Map, Map, CollSort, CollRole, Bool, KoreSymbolId, List) [function, total, symbol(roleHookIn)]   // .., G, G's hook names left
  syntax List ::= hookNamesIn(List) [function, total, symbol(hookNamesIn)]
  syntax String ::= unwrittenBy(String, List)      [function, total, symbol(unwrittenBy)]
                  | ticketWriterShape()            [function, total, symbol(ticketWriterShape)]
  syntax Bool ::= roleBefore(Map, KoreSymbolId, KoreSymbolId) [function, total, symbol(roleBefore)]   // G2 before G1
                | roleOne(Map, KoreSymbolId)                  [function, total, symbol(roleOne)]      // a writer of one hook: hookOf names it and one hook attribute is written
  syntax ElemOf ::= listSym(Ctx, KoreSort, CollRole) [function, total, symbol(listSym)]
  syntax EvRes ::= rangeAt(IdxOf, IdxOf, Int, Ctx, KoreSort, KorePattern) [function, total, symbol(rangeAt)]
                 | rangeOut(Ctx, KoreSort, Cut)                           [function, total, symbol(rangeOut)]
                 | listUnitOut(ElemOf)                                    [function, total, symbol(listUnitOut)]
  syntax Slice ::= slTerm(KorePattern) [symbol(slTerm)]
                 | "slNone"            [symbol(slNone)]
                 | "slBad"             [symbol(slBad)]
  syntax Cut ::= cutR(Slice, Int) [symbol(cutR)]
  syntax Cut ::= cutAt(Map, KorePattern, Int, Int)                             [function, total, symbol(cutAt)]
               | cutBy(CollRole, Map, KoreSymbolId, KorePatterns, Int, Int)    [function, total, symbol(cutBy)]
               | cutCat(KoreSymbolId, Cut, Map, KorePattern, Int, Int)         [function, total, symbol(cutCat)]
               | cutJoin(KoreSymbolId, Slice, Int, Cut)                        [function, total, symbol(cutJoin)]
  syntax EvRes ::= pushAt(Bool, Ctx, Map, List, Map, KoreSymbolId, KorePatterns)              [function, total, symbol(pushAt)]
                 | pushBy(Ctx, Map, List, Map, KoreSymbolId, KorePattern, Dec, EvArgs)       [function, total, symbol(pushBy)]
                 | pushOut(ElemOf, ElemOf, KorePattern, KorePattern)                         [function, total, symbol(pushOut)]
  syntax EvRes ::= pushOutAt(List, ElemOf, ElemOf, KorePattern, KorePattern) [function, total, symbol(pushOutAt)]   // L's decoded items, the concatenation, the element, V, L's term
  syntax EvRes ::= makeAt(Bool, Ctx, Map, List, Map, KoreSymbolId, KorePatterns)   [function, total, symbol(makeAt)]
                 | makeBy(Ctx, Map, KoreSymbolId, EvArgs)                          [function, total, symbol(makeBy)]
                 | makeOut(Ctx, KoreSort, IdxOf, KorePattern)                      [function, total, symbol(makeOut)]
  syntax EvRes ::= makeFacts(Map, Why, KorePattern, EvRes) [function, total, symbol(makeFacts)]
  syntax Bool  ::= dropsArg(Map, KorePattern, EvRes)       [function, total, symbol(dropsArg)]
  syntax EvRes ::= copyHeld(Why, IdxOf, EvRes) [function, total, symbol(copyHeld)]
  syntax Bool ::= writesCopies(EvRes) [function, total, symbol(writesCopies)]
  syntax Why ::= copyValuesIn(Facts, Map, KorePattern)     [function, total, symbol(copyValuesIn)]
               | copyValuesInAll(Facts, Map, KorePatterns) [function, total, symbol(copyValuesInAll)]
  syntax EvRes ::= updAllAt(IdxOf, List, Dec, Map, KorePattern)             [function, total, symbol(updAllAt)]
                 | fillAt(IdxOf, IdxOf, List, Map, KorePattern, KorePattern) [function, total, symbol(fillAt)]
  syntax KorePattern ::= replAll(Map, KorePattern, Int, List)              [function, total, symbol(replAll)]
  syntax IdxOf ::= midx(Int, Int)                        [symbol(midx)]   // the width N, the unsigned reading U
  syntax IdxOf ::= mIdxOf(Map, String, KorePattern)      [function, total, symbol(mIdxOf)]
                 | mIdxLit(String, DvLit)                [function, total, symbol(mIdxLit)]
  syntax EvRes ::= mGetAt(IdxOf, List)                                [function, total, symbol(mGetAt)]
                 | mUpdAt(IdxOf, List, Map, KorePattern, KorePattern) [function, total, symbol(mUpdAt)]
  syntax EvRes ::= sizeMIntAt(Bool, Ctx, Map, List, Map, KoreSort, KorePatterns) [function, total, symbol(sizeMIntAt)]
                 | sizeMIntBy(Facts, Map, KoreSort, WidthRd, Dec)              [function, total, symbol(sizeMIntBy)]
                 | sizeMIntOut(KoreSort, WidthRd, Int)                         [function, total, symbol(sizeMIntOut)]
  syntax EvRes ::= inAt(Bool, Ctx, Map, List, Map, KoreSymbolId, KorePatterns) [function, total, symbol(inAt)]
                 | inBy(Ctx, Map, KoreSymbolId, Dec, EvArgs)                   [function, total, symbol(inBy)]

  // ---------------------------------------------------------------- 12 (c). the total MAP and SET operations (lane KKCOLLQ)
  syntax String ::= ticketCollUnwritten() [function, total, symbol(ticketCollUnwritten)]   // a Map or Set value the sort names no unit, element or concatenation to write
  syntax Bool ::= queryOp(String) [function, total, symbol(queryOp)]
  syntax List ::= csigArgs(CollSig)                                  [function, total, symbol(csigArgs)]
                | decsOf(List, Ctx, Map, List, Map, KorePatterns)    [function, total, symbol(decsOf)]
                | decsResids(Map, Map, List)                         [function, total, symbol(decsResids)]
  syntax Dec ::= argDec(EvArgs) [function, total, symbol(argDec)]
  syntax DecsV ::= dsItems(List)  [symbol(dsItems)]
                 | "dsNone"       [symbol(dsNone)]
                 | dsStop(EvRes)  [symbol(dsStop)]
  syntax DecsV ::= decsJoin(List)        [function, total, symbol(decsJoin)]
                 | decsStep(Dec, DecsV)  [function, total, symbol(decsStep)]
  syntax EvRes ::= queryAt(String, Bool, Ctx, Map, List, Map, KoreSymbolId, KorePatterns) [function, total, symbol(queryAt)]
                 | queryDecs(String, Ctx, Map, KoreSymbolId, List)                       [function, total, symbol(queryDecs)]
                 | queryBy(String, Ctx, KoreSymbolId, DecsV)                             [function, total, symbol(queryBy)]
                 | queryVal(String, Ctx, Facts, KoreSort, List)                          [function, total, symbol(queryVal)]
  syntax EvRes ::= diffSize(Ctx, Map, List, Map, KoreSymbolId, KoreSymbolId, KorePatterns, DecsV) [function, total, symbol(diffSize)]
                 | selectedSize(Ctx, KoreSymbolId, Sel) [function, total, symbol(selectedSize)]
  syntax Bool ::= singleSetItems(Facts, List) [function, total, symbol(singleSetItems)]
                | singleSetTerm(Facts, KorePattern) [function, total, symbol(singleSetTerm)]
                | singleSetArgs(Facts, KorePatterns) [function, total, symbol(singleSetArgs)]
  syntax List ::= queryItems(DecsV) [function, total, symbol(queryItems)]
  syntax Sel ::= setDiff(Facts, List, List) [function, total, symbol(setDiff)]
  syntax EvRes ::= orDefaultAt(LookV, KorePattern) [function, total, symbol(orDefaultAt)]
  syntax QTest ::= "qItemIn" [symbol(qItemIn)]
                 | "qKeyIn"  [symbol(qKeyIn)]
                 | "qPairIn" [symbol(qPairIn)]
  syntax KeyV ::= qTest(Facts, QTest, KItem, List)     [function, total, symbol(qTest)]
                | pairBy(Facts, KorePattern, LookV)    [function, total, symbol(pairBy)]
  syntax Sel ::= selOk(List)   [symbol(selOk)]
               | selStop(Why)  [symbol(selStop)]
  syntax Sel ::= qSelect(Facts, QTest, Bool, List, List)  [function, total, symbol(qSelect)]
               | qSelBy(Bool, KItem, KeyV, Sel)            [function, total, symbol(qSelBy)]
  syntax Sel ::= qDedup(Facts, List, List)                      [function, total, symbol(qDedup)]
               | qDedupBy(Facts, KItem, KeyV, List, List)       [function, total, symbol(qDedupBy)]
  syntax KeyV ::= qAll(Facts, QTest, List, List) [function, total, symbol(qAll)]
                | allJoin(KeyV, KeyV)            [function, total, symbol(allJoin)]
  syntax EvRes ::= inclOut(KoreSort, KeyV)                  [function, total, symbol(inclOut)]
                 | selOut(Ctx, CollSort, KoreSort, Sel, List) [function, total, symbol(selOut)]
  syntax ElemOf ::= collSym(Ctx, CollSort, KoreSort, CollRole)     [function, total, symbol(collSym)]
  syntax EvRes ::= collOut(Ctx, CollSort, KoreSort, List)                [function, total, symbol(collOut)]
                 | collOutBy(ElemOf, ElemOf, ElemOf, CollSort, List)      [function, total, symbol(collOutBy)]
  syntax KorePattern ::= collWrite(KoreSymbolId, KoreSymbolId, CollSort, List) [function, total, symbol(collWrite)]
  syntax KorePatterns ::= elemArgs(CollSort, KItem)                       [function, total, symbol(elemArgs)]
  syntax String ::= unwrittenTicket(CollSort)                             [function, total, symbol(unwrittenTicket)]
  syntax RoleNeeds ::= needs(CollSort, Bool, Bool, Bool) [symbol(needs)]
                     | "needsAny"                       [symbol(needsAny)]
  syntax RoleNeeds ::= makeNeeds(Int) [function, total, symbol(makeNeeds)]
  syntax EvRes ::= unwrAt(Ctx, RoleNeeds, String, KoreSort, EvRes) [function, total, symbol(unwrAt)]
  syntax Bool ::= otherWriterAt(Map, Map, RoleNeeds, KoreSort, List) [function, total, symbol(otherWriterAt)]
                | mixedConcatAt(Map, KoreSymbolId, KoreSort, KItem) [function, total, symbol(mixedConcatAt)]
                | roleNotNeeded(CollRole, RoleNeeds)                [function, total, symbol(roleNotNeeded)]
                | paramRoleOff(Map, KoreSymbolId, RoleNeeds)        [function, total, symbol(paramRoleOff)]
                | offSigWriter(Map, Map, RoleNeeds, KoreSort, KoreSymbolId) [function, total, symbol(offSigWriter)]
                | offSigDecl(KItem, KoreSort)                       [function, total, symbol(offSigDecl)]
                | roleHookNeeded(RoleNeeds, List)                   [function, total, symbol(roleHookNeeded)]
                | roleHookAny(String)                               [function, total, symbol(roleHookAny)]
  syntax String ::= queryEntry(String) [function, total, symbol(queryEntry)]
  syntax String ::= sortText(KoreSort)    [function, total, symbol(sortText)]
                  | sortsText(KoreSorts)  [function, total, symbol(sortsText)]

  // ================================================================ 12 (d). RANGEMAP (lane RANGEBUF2)
  syntax Bool ::= rangeOp(String) [function, total, symbol(rangeOp)]
  syntax String ::= ticketRangeArg()   [function, total, symbol(ticketRangeArg)]     // a range no constructor of Range's, or a bound or key not known an Int literal or no Int (t806)
                  | ticketRangeMarks() [function, total, symbol(ticketRangeMarks)]   // a range whose constructor's two marks part, under t790's rest (only t790-rest-taken-range reaches it)
                  | ticketRangeRest()  [function, total, symbol(ticketRangeRest)]    // a RANGEMAP point decided rest, its residual unbuilt on this path
  syntax RItem ::= ri(Int, KorePattern, Int, KorePattern, KorePattern, KoreSymbolId) [symbol(ri)]
  syntax KorePattern ::= rVal(RItem) [function, total, symbol(rVal)]
  syntax RKey ::= rk(Int)         [symbol(rk)]
                | "rkNonInt"      [symbol(rkNonInt)]
                | rkStop(EvRes)   [symbol(rkStop)]
  syntax RKey ::= rmKey(Ctx, KorePattern)                  [function, total, symbol(rmKey)]
                | rmKeyIn(Ctx, KorePattern, KorePattern)   [function, total, symbol(rmKeyIn)]
                | rmKeyOther(Ctx, KorePattern, KoreSort)   [function, total, symbol(rmKeyOther)]
                | rmKeyLit(DvLit)                          [function, total, symbol(rmKeyLit)]
                | rmKeyIntAt(MaybeSym, DvLit)              [function, total, symbol(rmKeyIntAt)]
  syntax Bool ::= rmImage(Facts, KoreSymbolId, KoreSorts) [function, total, symbol(rmImage)]
  syntax RKey ::= rmKeyAt(Ctx, KoreSymbolId, KoreSort, KoreSort, List)   [function, total, symbol(rmKeyAt)]    // .., F, S, T, the Int sorts
                | rmKeyApart(Ctx, List, Bool)                            [function, total, symbol(rmKeyApart)] // .., the Int sorts, rmApartInt
                | rmKeyInjSym(MaybeSym)                                  [function, total, symbol(rmKeyInjSym)]
  syntax List ::= intSortsIn(Map, List) [function, total, symbol(intSortsIn)]   // the sorts declared with hook{}("INT.Int")
  syntax Bool ::= rmApartInt(Facts, KoreSymbolId, KoreSort, KoreSort, List) [function, total, symbol(rmApartInt)]   // facts, inj, S, T, the Int sorts
  syntax RMark ::= "rmIsRange" [symbol(rmIsRange)] | "rmNotRange" [symbol(rmNotRange)] | "rmParted" [symbol(rmParted)]
  syntax RMark ::= rangeMark(Ctx, KoreSymbolId) [function, total, symbol(rangeMark)]
                 | rmMarks(Bool, Bool)         [function, total, symbol(rmMarks)]
  syntax Dec ::= rmDec(Ctx, Map, List, Map, KorePattern) [function, total, symbol(rmDec)]
               | rmDecHead(CollRole, Bool, Ctx, Map, List, Map, KoreSymbolId, KorePatterns) [function, total, symbol(rmDecHead)]
               | rmDecVal(Ctx, Map, List, Map, EvRes)  [function, total, symbol(rmDecVal)]
               | rmDecTerm(Bool, Ctx, Map, List, Map, KorePattern) [function, total, symbol(rmDecTerm)]
               | rmDecStop(EvRes)                      [function, total, symbol(rmDecStop)]
               | rmElem(Ctx, EvArgs)                   [function, total, symbol(rmElem)]
               | rmValForeign(Bool, Ctx, EvArgs)       [function, total, symbol(rmValForeign)]   // r|->'s one value stated, its arguments' values
               | rmRange(Ctx, KorePattern, KorePattern) [function, total, symbol(rmRange)]
               | rmBounds(RKey, KorePattern, RKey, KorePattern, KorePattern, KoreSymbolId) [function, total, symbol(rmBounds)]
               | rmCat(Dec, Dec)                       [function, total, symbol(rmCat)]
               | rmCross(Bool, List, List)             [function, total, symbol(rmCross)]
  syntax Bool ::= rmValAt(Facts, KoreSymbolId) [function, total, symbol(rmValAt)]
                | rmValSort(Set, KItem)      [function, total, symbol(rmValSort)]
  syntax Dec ::= rmRangeAt(RMark, Ctx, KoreSymbolId, KorePatterns, KorePattern) [function, total, symbol(rmRangeAt)]
  syntax EvRes ::= "evRangeForeign" [symbol(evRangeForeign)]   // a value at an element no production builds, each hook read so far with an existence basis
  syntax Bool ::= rmExists(Facts, KoreSymbolId) [function, total, symbol(rmExists)]
  syntax Dec ::= rmExist(Bool, Dec) [function, total, symbol(rmExist)]          // at r|->, the element
               | rmExistCat(Bool, Dec) [function, total, symbol(rmExistCat)]    // at the concatenation
  syntax EvRes ::= rmForeignAt(Bool, String, EvRes) [function, total, symbol(rmForeignAt)]   // the reading application's existence basis and hook, the answer
  syntax Bool ::= t850Hook(String) [function, total, symbol(t850Hook)]   // t850 (6)'s three hooks
  syntax EvRes ::= rmWorse(EvRes, EvRes) [function, total, symbol(rmWorse)]
  syntax Bool ::= rmMeetAny(List, List)   [function, total, symbol(rmMeetAny)]
                | rmMeetOne(RItem, List)  [function, total, symbol(rmMeetOne)]
                | rmMeet(RItem, RItem)    [function, total, symbol(rmMeet)]
  syntax EvRes ::= rmAt(String, Bool, Ctx, Map, List, Map, KoreSymbolId, KorePatterns) [function, total, symbol(rmAt)]
                 | rmStand(Dec, Ctx, Map, List, Map, KorePattern)    [function, total, symbol(rmStand)]
                 | rmBy(String, Ctx, Map, KoreSymbolId, Dec, EvArgs)  [function, total, symbol(rmBy)]
                 | rmVal(String, Ctx, KoreSort, List, KorePatterns)   [function, total, symbol(rmVal)]
  syntax EvRes ::= rmUnnOf(KorePattern) [function, total, symbol(rmUnnOf)]
  syntax EvRes ::= rmByAt(String, Ctx, Map, List, Map, KoreSymbolId, KorePattern, EvArgs)            [function, total, symbol(rmByAt)]
                 | rmRestBy(EvRes, Ctx, Map, List, Map, String, KoreSymbolId, KorePattern, EvArgs) [function, total, symbol(rmRestBy)]
                 | rmResidOf(Map, KorePattern)                                                     [function, total, symbol(rmResidOf)]
                 | rmResidBy(Bool, KoreSymbolId, KorePatterns)                                     [function, total, symbol(rmResidBy)]
  syntax KorePatterns ::= rmRestPs(String, KorePattern, KorePatterns) [function, total, symbol(rmRestPs)]
  syntax List ::= rmResids(Map, Map, List) [function, total, symbol(rmResids)]   // the attributes, the readings, the items
  syntax RRng ::= rr(Int, KorePattern, Int, KorePattern, KoreSymbolId) [symbol(rr)]
                | "rrNonInt"                                            [symbol(rrNonInt)]
                | rrStop(EvRes)                                         [symbol(rrStop)]
  syntax RRng ::= rmRng(Ctx, KorePattern)                               [function, total, symbol(rmRng)]
                | rmRngBy(RKey, KorePattern, RKey, KorePattern, KoreSymbolId) [function, total, symbol(rmRngBy)]
                | rmRngAt(RMark, Ctx, KoreSymbolId, KorePatterns)              [function, total, symbol(rmRngAt)]
  syntax EvRes ::= rmUpd(Ctx, KoreSort, RRng, List, KorePattern) [function, total, symbol(rmUpd)]
                 | rmRem(Ctx, KoreSort, RRng, List)              [function, total, symbol(rmRem)]
                 | rmOut(Ctx, KoreSort, List)                    [function, total, symbol(rmOut)]
  syntax List ::= rmCut(List, Int, KorePattern, Int, KorePattern)       [function, total, symbol(rmCut)]
                | rmCutOne(RItem, Int, KorePattern, Int, KorePattern)   [function, total, symbol(rmCutOne)]
                | rmPiece(Int, KorePattern, Int, KorePattern, KorePattern, KoreSymbolId) [function, total, symbol(rmPiece)]
  syntax RHit ::= rHit(RItem)    [symbol(rHit)]
                | "rMiss"        [symbol(rMiss)]
                | "rNonInt"      [symbol(rNonInt)]   // a key that is no Int, in no range map (kk:t806-rangemap-non-int-arguments)
                | rStop(EvRes)   [symbol(rStop)]
  syntax RHit ::= rmFind(RKey, List) [function, total, symbol(rmFind)]
  syntax EvRes ::= rmInKeys(KoreSort, RHit)       [function, total, symbol(rmInKeys)]
                 | rmOrDefault(RHit, KorePattern) [function, total, symbol(rmOrDefault)]
                 | rmLookup(RHit)                 [function, total, symbol(rmLookup)]
                 | rmFindRange(RHit)              [function, total, symbol(rmFindRange)]
  syntax RHit ::= rmGrow(Facts, RHit, List)                 [function, total, symbol(rmGrow)]
                | rmGrowR(Facts, RItem, RHit, List)          [function, total, symbol(rmGrowR)]
                | rmGrowL(Facts, RItem, RHit, List)          [function, total, symbol(rmGrowL)]
                | rmJoinR(Facts, RItem, RItem, KeyV, List)   [function, total, symbol(rmJoinR)]
                | rmJoinL(Facts, RItem, RItem, KeyV, List)   [function, total, symbol(rmJoinL)]
                | rmAfter(RItem, List)                       [function, total, symbol(rmAfter)]
                | rmBefore(RItem, List)                      [function, total, symbol(rmBefore)]
  syntax Bool ::= rmOnOp(String) [function, total, symbol(rmOnOp)]
  syntax EvRes ::= "evRangeRest" [symbol(evRangeRest)]
                 | "evRangeUnnamed" [symbol(evRangeUnnamed)]   // the value is one element the text names none of: F(Vs) itself
  syntax EvRes ::= rmOn(String, Ctx, Map, List, Map, KoreSymbolId, EvArgs)       [function, total, symbol(rmOn)]
                 | rmOnBy(String, Ctx, Map, List, Map, KoreSort, KorePatterns)   [function, total, symbol(rmOnBy)]
                 | rmRestOf(KoreSymbolId, KorePatterns, EvRes)                   [function, total, symbol(rmRestOf)]
                 | rmRemD(Ctx, KoreSort, RRng, Dec)                              [function, total, symbol(rmRemD)]
                 | rmTwo(String, Ctx, KoreSort, Dec, Dec)                        [function, total, symbol(rmTwo)]
                 | rmTwoVal(String, Ctx, KoreSort, List, List)                   [function, total, symbol(rmTwoVal)]
                 | rmDiffOut(Ctx, KoreSort, Dec)                                 [function, total, symbol(rmDiffOut)]
                 | rmInclBy(KoreSort, Dec)                                       [function, total, symbol(rmInclBy)]
                 | rmRemAll(Ctx, KoreSort, Dec, Dec)                             [function, total, symbol(rmRemAll)]
                 | rmRemSet(Ctx, KoreSort, List, List)                           [function, total, symbol(rmRemSet)]
                 | rmRemOne(Ctx, KoreSort, RRng, List, List)                     [function, total, symbol(rmRemOne)]
                 | rmSizeBy(KoreSort, Dec)                                       [function, total, symbol(rmSizeBy)]
  syntax EvRes ::= rmDecEnd(Dec) [function, total, symbol(rmDecEnd)]
  syntax RRng ::= rmSetRng(Ctx, KorePattern) [function, total, symbol(rmSetRng)]
  syntax List ::= rmCutAll(List, List) [function, total, symbol(rmCutAll)]
  syntax Dec ::= rmDiff(Facts, List, List)          [function, total, symbol(rmDiff)]
               | rmDiffNext(Facts, Dec, List)       [function, total, symbol(rmDiffNext)]
               | rmDiffBy(Facts, List, RItem)       [function, total, symbol(rmDiffBy)]
               | rmDiffOne(Facts, RItem, RItem)     [function, total, symbol(rmDiffOne)]
               | rmDiffKey(RItem, RItem, KeyV)      [function, total, symbol(rmDiffKey)]
               | rmDiffCons(Dec, Dec)               [function, total, symbol(rmDiffCons)]
  syntax Dec ::= rmMerge(Facts, Dec)                                  [function, total, symbol(rmMerge)]
               | rmMergeAt(Facts, List, List)                         [function, total, symbol(rmMergeAt)]
               | rmMergeTry(Facts, List, RItem, List, RHit)           [function, total, symbol(rmMergeTry)]
               | rmMergeJoin(Facts, List, RItem, RItem, List, KeyV)   [function, total, symbol(rmMergeJoin)]
  syntax RItem ::= rmJoin(RItem, RItem) [function, total, symbol(rmJoin)]
  syntax List ::= rmDrop(RItem, List) [function, total, symbol(rmDrop)]
  syntax EvRes ::= rmListBy(String, Ctx, KoreSort, Dec)                 [function, total, symbol(rmListBy)]
                 | rmRangesOut(Ctx, CollSort, KoreSort, MaybeSym, List) [function, total, symbol(rmRangesOut)]
                 | rmRangeOne(Ctx, MaybeSym, RItem)                     [function, total, symbol(rmRangeOne)]
                 | rmValuesOut(Ctx, KoreSort, KeyV, List)               [function, total, symbol(rmValuesOut)]
                 | rmChoiceBy(Ctx, Dec)                                 [function, total, symbol(rmChoiceBy)]
  syntax MaybeSym ::= rmInjSym(Ctx) [function, total, symbol(rmInjSym)]
                    | rmInjAt(Map, KItem) [function, total, symbol(rmInjAt)]
  syntax KorePattern ::= rmInjRange(Ctx, KoreSymbolId, RItem) [function, total, symbol(rmInjRange)]
                       | rLow(RItem)                          [function, total, symbol(rLow)]
  syntax KoreSorts ::= rmInjSorts(Ctx, RItem) [function, total, symbol(rmInjSorts)]
  syntax List ::= rmInjAll(Ctx, KoreSymbolId, List) [function, total, symbol(rmInjAll)]
                | rmVals(List)                      [function, total, symbol(rmVals)]
  syntax Bool ::= rmInjOk(Ctx, KoreSymbolId, List) [function, total, symbol(rmInjOk)]
  syntax Int ::= rmKeyCount(List) [function, total, symbol(rmKeyCount)]
  syntax RItem ::= rmLeast(RItem, List) [function, total, symbol(rmLeast)]   // the entry of least lower bound (t716's least-first)
  syntax RmChSide ::= rmChApp(List) [symbol(rmChApp)]   // ch(M) at M of these entries, two or more keys
                    | rmChKey(RKey) [symbol(rmChKey)]   // a key: rk(I)
                    | rmChNonInt(KorePattern) [symbol(rmChNonInt)]   // a value rmKey reads as rkNonInt, as written
                    | "rmChOther"   [symbol(rmChOther)]
  syntax RmChSame ::= "rmChSame" [symbol(rmChSame)] | "rmChDiffer" [symbol(rmChDiffer)] | rmChUnknown(Answer) [symbol(rmChUnknown)]
  syntax RmChHit ::= rmChUpTo(Int) [symbol(rmChUpTo)] | "rmChNoHit" [symbol(rmChNoHit)]
  syntax Bool ::= rmChPair(Facts, KorePattern, KorePattern)            [function, total, symbol(rmChPair)]
                | rmChBoth(Bool, Facts, KorePattern, KorePattern)      [function, total, symbol(rmChBoth)]
                | rmChPairOf(RmChSide, RmChSide)                       [function, total, symbol(rmChPairOf)]
                | rmChHead(Facts, KorePattern)                         [function, total, symbol(rmChHead)]
                | rmChHolds(List, Int)                                 [function, total, symbol(rmChHolds)]
                | rmChSameKeys(List, List)                             [function, total, symbol(rmChSameKeys)]
                | rmChCoversAll(List, List)                            [function, total, symbol(rmChCoversAll)]
                | rmChCovers(Int, Int, List)                           [function, total, symbol(rmChCovers)]
                | rmChCoversFrom(RmChHit, Int, List)                   [function, total, symbol(rmChCoversFrom)]
                | rmChRangeApart(Facts, List, KorePattern)             [function, total, symbol(rmChRangeApart)]
  syntax RmChSide ::= rmChSide(Facts, KorePattern)                     [function, total, symbol(rmChSide)]
                    | rmChSideBy(Bool, Facts, KorePattern)             [function, total, symbol(rmChSideBy)]
                    | rmChAppOf(Dec)                                   [function, total, symbol(rmChAppOf)]
                    | rmChKeyOf(RKey, KorePattern)                     [function, total, symbol(rmChKeyOf)]
  syntax Match ::= rmChMatch(Facts, RmChSide, RmChSide)                [function, total, symbol(rmChMatch)]
                 | rmChMaps(Bool, Bool, RmChSame)                      [function, total, symbol(rmChMaps)]
  syntax RmChSame ::= rmChSameMap(Facts, List, List)                   [function, total, symbol(rmChSameMap)]
                    | rmChDiffSide(Dec)                                [function, total, symbol(rmChDiffSide)]
                    | rmChSameAnd(RmChSame, RmChSame)                  [function, total, symbol(rmChSameAnd)]
  syntax RmChHit ::= rmChHolder(Int, List)                             [function, total, symbol(rmChHolder)]

  // ================================================================ 12 (e). BUFFER (lane BUFFER)
  syntax Bool ::= bufOp(String) [function, total, symbol(bufOp)]
  syntax String ::= ticketBufArg() [function, total, symbol(ticketBufArg)]   // a buffer term whose content is not read
  syntax BufC ::= bufC(String) [symbol(bufC)]
                | "bufNo"      [symbol(bufNo)]
  syntax BufC ::= bufContent(Facts, KorePattern)                         [function, total, symbol(bufContent)]
                | bufContentBy(String, Facts, KorePatterns)              [function, total, symbol(bufContentBy)]
                | bufApp(BufC, DvLit)                                    [function, total, symbol(bufApp)]
  syntax DvLit ::= bufStrLit(Map, KorePattern)                           [function, total, symbol(bufStrLit)]
  syntax EvRes ::= bufAt(String, Bool, Ctx, Map, List, Map, KoreSymbolId, KorePatterns) [function, total, symbol(bufAt)]
                 | bufBy(String, Ctx, KoreSymbolId, EvArgs)                          [function, total, symbol(bufBy)]
                 | bufStand(BufC, KorePattern)                                       [function, total, symbol(bufStand)]
                 | bufStr(BufC, KoreSort)                                            [function, total, symbol(bufStr)]
  syntax Bool ::= bufHead(Facts, KorePattern) [function, total, symbol(bufHead)]
  syntax Match ::= bufSame(BufC, BufC) [function, total, symbol(bufSame)]

  // ================================================================ 12b. the hooks whose value K's text leaves open (NDHOOKS)
  syntax String ::= ticketChoiceUnnamed() [function, total, symbol(ticketChoiceUnnamed)]   // choice at two or more members, one no named value
  syntax Bool ::= choiceOp(String) [function, total, symbol(choiceOp)]
  syntax CollSort ::= choiceKind(String) [function, total, symbol(choiceKind)]
  syntax EvRes ::= choiceAt(String, Bool, Ctx, Map, List, Map, KoreSymbolId, KorePatterns) [function, total, symbol(choiceAt)]
                 | choiceBy(Ctx, KorePattern, CollSort, Dec)                               [function, total, symbol(choiceBy)]
                 | choiceIn(Ctx, KorePattern, List)                                        [function, total, symbol(choiceIn)]
                 | choiceOf(Ctx, KorePattern, List)                                        [function, total, symbol(choiceOf)]
  syntax EvRes ::= choiceDec(Map, Ctx, KorePattern, CollSort, Dec) [function, total, symbol(choiceDec)]
  syntax List ::= decodedItems(Dec) [function, total, symbol(decodedItems)]
  syntax Bool ::= listingOp(String) [function, total, symbol(listingOp)]
  syntax CollSort ::= listingKind(String) [function, total, symbol(listingKind)]
  syntax EvRes ::= listingAt(String, Bool, Ctx, Map, List, Map, KoreSymbolId, KorePatterns) [function, total, symbol(listingAt)]
                 | listingDec(Map, String, Ctx, KoreSort, KorePattern, Dec)                [function, total, symbol(listingDec)]
                 | listingBy(String, Ctx, KoreSort, KorePattern, Dec)                      [function, total, symbol(listingBy)]
  syntax String ::= memberOrder() [function, total, symbol(memberOrder)]
  syntax EvRes ::= listOut(String, Ctx, KoreSort, KorePattern, List)   [function, total, symbol(listOut)]
                 | valuesOut(Ctx, KoreSort, KorePattern, KeyV, List)   [function, total, symbol(valuesOut)]
  syntax List ::= valsOf(List)                            [function, total, symbol(valsOf)]   // the values of pairs, in order
  syntax KeyV ::= sameAll(Facts, List)                    [function, total, symbol(sameAll)]

  // ================================================================ 13. canonical order of comm collections in ends (D1)
  syntax String ::= idString(KoreId)         [function, total, hook(STRING.token2string), symbol(idString)]
                  | slashString(KoreSlashId) [function, total, hook(STRING.token2string), symbol(slashString)]
                  | setVarString(KoreSetVarId) [function, total, hook(STRING.token2string), symbol(setVarString)]
                  | symString(KoreSymbolId)  [function, total, symbol(symString)]
  syntax String ::= lesserTicket(String, String) [function, total, symbol(lesserTicket)]
  syntax NfKind ::= nfComm(String, KoreSort) [symbol(nfComm)]
                    | nfSeq(String, KoreSort)  [symbol(nfSeq)]
                    | "nfNone"                   [symbol(nfNone)]
  syntax NfKind ::= nfKindOf(Map, Map, KoreSymbolId)          [function, total, symbol(nfKindOf)]
                    | nfKindBy(Map, Map, String, KItem)        [function, total, symbol(nfKindBy)]
                    | nfKindAt(Bool, String, Map, Map, KoreSort) [function, total, symbol(nfKindAt)]
                    | nfKindIf(Bool, NfKind)                   [function, total, symbol(nfKindIf)]
  syntax NfElem ::= nfElemSym(KoreSymbolId) [symbol(nfElemSym)]
                    | "nfNoElem"              [symbol(nfNoElem)]
  syntax NfElem ::= nfElemOf(Map, KoreId) [function, total, symbol(nfElemOf)]
                    | nfElemAttr(List)      [function, total, symbol(nfElemAttr)]   // the sort's attributes
  syntax Bool ::= nfSort(Map, Map, KoreSort, String, Int)   [function, total, symbol(nfSort)]
                | nfElem(Map, KoreSort, NfElem, Int)       [function, total, symbol(nfElem)]
                | nfElemDecl(KItem, KoreSort, Int)         [function, total, symbol(nfElemDecl)]
  syntax KoreSorts ::= kitemSorts(Int) [function, total, symbol(kitemSorts)]
  syntax Bool ::= nfIsUnit(Map, Map, String, KoreSort, KorePattern) [function, total, symbol(nfIsUnit)]
                | nfUnitDecl(KItem, KoreSort)                     [function, total, symbol(nfUnitDecl)]
  syntax Canon  ::= canonOk(KorePattern)   [symbol(canonOk)]
                  | canonStop(String)      [symbol(canonStop)]
  syntax Canons ::= canonsOk(KorePatterns) [symbol(canonsOk)]
                  | canonsStop(String)     [symbol(canonsStop)]
  syntax Ops    ::= opsOk(List)            [symbol(opsOk)]      // a List of KorePattern
                  | opsStop(String)        [symbol(opsStop)]
  syntax Canon  ::= canonP(Map, Map, KorePattern)                                  [function, total, symbol(canonP)]
                  | canonApp(Map, Map, NfKind, KoreSymbolId, KoreSorts, Canons)  [function, total, symbol(canonApp)]
                  | nfForm(KoreSymbolId, Ops, Ops)                               [function, total, symbol(nfForm)]   // F, the operands kept, the units dropped
  syntax Canons ::= canonPs(Map, Map, KorePatterns) [function, total, symbol(canonPs)]
                  | canonCons(Canon, Canons)        [function, total, symbol(canonCons)]
  syntax KorePattern ::= nfNest(KoreSymbolId, KorePattern, List) [function, total, symbol(nfNest)]
  syntax List ::= nfFlat(KoreSymbolId, KorePatterns)            [function, total, symbol(nfFlat)]
                | nfKept(Map, Map, String, KoreSort, List)      [function, total, symbol(nfKept)]
                | nfUnits(Map, Map, String, KoreSort, List)     [function, total, symbol(nfUnits)]
                | nfRest(List, Bool)                            [function, total, symbol(nfRest)]   // the rest variables (true) or the others
  syntax Bool ::= isRestVar(KorePattern) [function, total, symbol(isRestVar)]
  syntax Ops ::= nfSorted(List)                           [function, total, symbol(nfSorted)]
               | opsJoin(Ops, Ops)                          [function, total, symbol(opsJoin)]
               | opsSort(OrdKey, List)                      [function, total, symbol(opsSort)]
               | opsInsertInto(OrdKey, KorePattern, Ops)    [function, total, symbol(opsInsertInto)]
               | opsInsert(OrdKey, KorePattern, List)       [function, total, symbol(opsInsert)]
               | opsInsertBy(OrdKey, KorePattern, KorePattern, List, Ord) [function, total, symbol(opsInsertBy)]
               | opsCons(KorePattern, Ops)                  [function, total, symbol(opsCons)]
  syntax OrdKey ::= "noKey"        [symbol(noKey)]
                  | keyFixing(Set) [symbol(keyFixing)]
  syntax KorePattern ::= ordKey(OrdKey, KorePattern) [function, total, symbol(ordKey)]
  syntax Ord ::= "ordLt"         [symbol(ordLt)]
               | "ordEq"         [symbol(ordEq)]
               | "ordGt"         [symbol(ordGt)]
               | ordStop(String) [symbol(ordStop)]
  syntax Rank ::= ranked(Int) [symbol(ranked)]
                | "unranked"  [symbol(unranked)]
  syntax Rank ::= patRank(KorePattern) [function, total, symbol(patRank)]
  syntax Ord ::= patOrder(KorePattern, KorePattern)       [function, total, symbol(patOrder)]
               | patFields(KorePattern, KorePattern)      [function, total, symbol(patFields)]
               | ordThen(Ord, Ord)                        [function, total, symbol(ordThen)]
               | ordRank(Rank, Rank)                      [function, total, symbol(ordRank)]
               | ordStr(String, String)                   [function, total, symbol(ordStr)]
               | ordStrBy(Bool, Bool)                     [function, total, symbol(ordStrBy)]   // A <String B, B <String A
               | ordInt(Int, Int)                         [function, total, symbol(ordInt)]
               | ordKids(KorePatterns, KorePatterns)      [function, total, symbol(ordKids)]
               | ordSort(KoreSort, KoreSort)              [function, total, symbol(ordSort)]
               | ordSorts(KoreSorts, KoreSorts)           [function, total, symbol(ordSorts)]
               | ordText(KoreString, KoreString)          [function, total, symbol(ordText)]
               | ordTextBy(Bool, DecLit, DecLit)          [function, total, symbol(ordTextBy)]   // one token, the two texts decoded
  syntax RunEnd ::= endInOrder(Map, Map, RunEnd) [function, total, symbol(endInOrder)]
                  | orderedFinals(Ops)           [function, total, symbol(orderedFinals)]
  syntax Ops ::= canonFinals(Map, Map, List)     [function, total, symbol(canonFinals)]
               | canonFinalsCons(Canon, Ops)     [function, total, symbol(canonFinalsCons)]
  syntax List ::= endsInOrder(Map, Map, List) [function, total, symbol(endsInOrder)]

  // ================================================================ 14. readings: the hypotheses an end is taken under (DD-S1)
  syntax String ::= ticketReadingsUnread()       [function, total, symbol(ticketReadingsUnread)]
                  | ticketReadingsInadmissible() [function, total, symbol(ticketReadingsInadmissible)]
  syntax String ::= hypAppliedBlocks() [function, total, symbol(hypAppliedBlocks)]
                  | hypRhsNoBlock()    [function, total, symbol(hypRhsNoBlock)]
  syntax String ::= hypTotalAtLeastOne()   [function, total, symbol(hypTotalAtLeastOne)]
                  | hypInjUnlessEquated()  [function, total, symbol(hypInjUnlessEquated)]
                  | hypCtorsUnlessEquated() [function, total, symbol(hypCtorsUnlessEquated)]
  syntax String ::= hypRootNearest()  [function, total, symbol(hypRootNearest)]
                  | hypRootNone()     [function, total, symbol(hypRootNone)]
  syntax Bool ::= hypRead(String) [function, total, symbol(hypRead)]
  syntax Param ::= hypParam(String) [function, symbol(hypParam)]
  syntax KItem ::= hypReading(String) [function, symbol(hypReading)]
  syntax RdCheck ::= "rdPass"       [symbol(rdPass)]
                   | rdStop(String) [symbol(rdStop)]
  syntax RdCheck ::= readingsCheck(KorePattern) [function, total, symbol(readingsCheck)]
                   | hypsCheck(Bool, List)      [function, total, symbol(hypsCheck)]
  syntax Bool ::= hypsUnread(List)          [function, total, symbol(hypsUnread)]
                | hypsClash(List, Map)      [function, symbol(hypsClash)]
                | hypClashAt(String, List, Map) [function, symbol(hypClashAt)]
  syntax KItem ::= rdStopped(RdCheck) [symbol(rdStopped)]
  syntax Map ::= readingsMap(KorePattern) [function, symbol(readingsMap)]
               | hypsMap(List, Map)       [function, symbol(hypsMap)]

  // ================================================================ 15. aliases, read by their meaning (KK-ALIAS; its section 12 on its own branch)
  syntax String ::= recursiveAlias()     [function, total, symbol(recursiveAlias)]       // a recursive alias applied: kk:t481's id
                  | ticketValidity4c()   [function, total, symbol(ticketValidity4c)]     // 4c undecided: a sort of an alias's right side not read
  syntax AliasDef ::= aliasDef(KoreSortVars, KorePatterns, KorePattern) [symbol(aliasDef)]
  syntax Map ::= aliasDefs(List) [function, total, symbol(aliasDefs)]   // a List of KoreSentence
  syntax List ::= axiomPatternsOf(KoreSentences) [function, total, symbol(axiomPatternsOf)]
  syntax Check ::= aliasBodiesCheck(Names, KoreSentences, Bool) [function, total, symbol(aliasBodiesCheck)]
                 | aliasBody(Names, KorePattern, Bool)    [function, total, symbol(aliasBody)]
                 | bodyCheck(SortOf)                      [function, total, symbol(bodyCheck)]
                 | validity4c(Check)                      [function, total, symbol(validity4c)]
                 | constructsOf(Check)                    [function, total, symbol(constructsOf)]
                 | leftNone(Names, KorePattern)           [function, total, symbol(leftNone)]
                 | leftNones(Names, List)                 [function, total, symbol(leftNones)]   // a List of KorePattern
  syntax SortOf ::= fixBodySort(Names, KoreSetVar, KorePattern) [function, total, symbol(fixBodySort)]
  syntax LazyStop ::= lazyStop(KoreSort, String) [symbol(lazyStop)]   // a rule's written sort, its ticket
  syntax AxExp ::= axExp(List, Check, List) [symbol(axExp)]
  syntax AxExp ::= axiomsRead(Names, Map, List)                      [function, total, symbol(axiomsRead)]
                 | expandAxioms(Names, Map, List, List, Check, List) [function, total, symbol(expandAxioms)]   // .., the axioms left, those read, .., the lazy stops
                 | axiomRead(Names, Map, KoreSentence, Exp, List, List, Check, List) [function, total, symbol(axiomRead)]
  syntax Bool ::= claimAttrs(KoreAttrs) [function, total, symbol(claimAttrs)]
  syntax Bool ::= lazyForm(KorePattern) [function, total, symbol(lazyForm)]
  syntax KItem ::= aliasRead(AxExp, Check, Map, ErrCx) [symbol(aliasRead)]   // the expansion, the verdict, the aliases, the errata context
                 | startRead(Exp, Check, List, List, Check)  [symbol(startRead)]
                 | aliasVerdict(Check, List, Check)   [symbol(aliasVerdict)]
  syntax Bool ::= writtenRaw(K) [function, total, symbol(writtenRaw)]
  syntax Check ::= aliasLiterals(Map, List) [function, total, symbol(aliasLiterals)]   // AliasDefs by name, the keys to visit
                 | aliasLiteral(AliasDef)   [function, total, symbol(aliasLiteral)]
  syntax Bool ::= recRefused(Check) [function, total, symbol(recRefused)]
  syntax Check ::= literalAxioms(List) [function, total, symbol(literalAxioms)]   // axiom sentences
                 | recLifted(Check)    [function, total, symbol(recLifted)]
  syntax Bool ::= litRefused(Check) [function, total, symbol(litRefused)]
                | litStands(Check, List, Check) [function, total, symbol(litStands)]
  syntax Check ::= lazyRead(SortOf, List) [function, total, symbol(lazyRead)]
                 | stopsAt(KoreSort, List) [function, total, symbol(stopsAt)]
                 | stopsAll(List)          [function, total, symbol(stopsAll)]
  syntax List ::= appliedIn(Map, KorePattern)       [function, total, symbol(appliedIn)]   // KoreSymbolId items
                | appliedAll(Map, List)             [function, total, symbol(appliedAll)]
                | aliasHere(Map, KoreSymbolId)      [function, total, symbol(aliasHere)]
                | sugarApplied(Map, KoreSymbolId, KorePatterns) [function, total, symbol(sugarApplied)]
                | rightApplied(Map, KoreSymbolId)   [function, total, symbol(rightApplied)]
                | defApplied(Map, AliasDef)         [function, total, symbol(defApplied)]
                | reach(Map, List, Set, List)       [function, total, symbol(reach)]       // .., to visit, seen, reached in order
  syntax Bool ::= recReached(Map, KorePattern)      [function, total, symbol(recReached)]
                | recAmong(Map, List)               [function, total, symbol(recAmong)]
  syntax Exp ::= startExp(Names, Map, KorePattern) [function, total, symbol(startExp)]
  syntax Bool ::= faulty(Check) [function, total, symbol(faulty)]
  syntax Exp  ::= expd(KorePattern) [symbol(expd)]
                | expStop(String)   [symbol(expStop)]
  syntax Exps ::= expl(List)        [symbol(expl)]       // KorePattern items
                | expsStop(String)  [symbol(expsStop)]
  syntax Bind ::= binds(Map, Set)   [symbol(binds)]
                | "bindCount"       [symbol(bindCount)]
  syntax Exp  ::= expand(Map, Set, Map, Map, Set, KorePattern)         [function, total, symbol(expand)]
                | expOf(ExpM)                                           [function, total, symbol(expOf)]
                | rebuild(KorePattern, Map, Exps)                       [function, total, symbol(rebuild)]
  // The walks with the table of applications read (aliasExp): each gives its result and the table.
  syntax ExpM  ::= em(Exp, Map)   [symbol(em)]
  syntax ExpsM ::= esm(Exps, Map) [symbol(esm)]
  syntax ShareKey ::= shareKey(KoreSymbolId, KoreSorts, List)    [symbol(shareKey)]   // an application's pattern: F, Ss, As
                    | stopKey(Set, KoreSymbolId, KoreSorts, List) [symbol(stopKey)]    // an application's stop: Vi's aliases that F's right side reaches, F, Ss, As
                    | stoppedKey(KoreSymbolId, KoreSorts, List)    [symbol(stoppedKey)] // some stop of F at Ss, As is kept
                    | reachKey(KoreSymbolId)                       [symbol(reachKey)]   // the aliases F's right side reaches
  syntax ReachM ::= rm(Set, Map)                                       [symbol(rm)]
                  | reachIn(Map, KoreSymbolId, Map)                    [function, total, symbol(reachIn)]
                  | reachKept(KoreSymbolId, Set, Map)                  [function, total, symbol(reachKept)]
  syntax ExpM ::= expandIn(Map, Set, Map, Map, Set, KorePattern, Map)         [function, total, symbol(expandIn)]
                | expandAt(Map, Set, Map, Map, Set, VarAt, KorePattern, Map) [function, total, symbol(expandAt)]
                | renamedAt(Map, Set, Map, Map, Set, KItem, KorePattern, Map) [function, total, symbol(renamedAt)]
                | aliasExp(Map, Set, KoreSymbolId, KoreSorts, ExpsM)     [function, total, symbol(aliasExp)]
                | shared(Map, Set, KoreSymbolId, KoreSorts, List, ExpM)  [function, total, symbol(shared)]
                | stopKept(Map, Set, KoreSymbolId, KoreSorts, List, ReachM) [function, total, symbol(stopKept)]
                | stopStored(Set, KoreSymbolId, KoreSorts, List, String, ReachM) [function, total, symbol(stopStored)]
                | bodyOf(Map, Set, AliasDef, KoreSorts, List, Map)       [function, total, symbol(bodyOf)]
                | bodyAt(Map, Set, Inst, Bind, KorePattern, Map)         [function, total, symbol(bodyAt)]
                | rebuiltIn(KorePattern, Map, ExpsM)                     [function, total, symbol(rebuiltIn)]
  syntax ExpsM ::= expandAll(Map, Set, Map, Map, Set, List, Map)         [function, total, symbol(expandAll)]
                 | expRest(Map, Set, Map, Map, Set, ExpM, List)          [function, total, symbol(expRest)]
                 | expConsIn(Exp, ExpsM)                                 [function, total, symbol(expConsIn)]
  syntax Exps ::= expCons(Exp, Exps)                                    [function, total, symbol(expCons)]
  syntax Bind ::= paramsOf(List, List, Map, Set)                        [function, total, symbol(paramsOf)]
                | paramAt(VarAt, KorePattern, List, List, Map, Set)     [function, total, symbol(paramAt)]
  syntax String ::= lesserTicket(String, String)                        [function, total, symbol(lesserTicket)]
  syntax KorePatterns ::= toPats(List)                                  [function, total, symbol(toPats)]
  syntax Set ::= writtenNames(KorePattern)        [function, total, symbol(writtenNames)]
               | writtenAt(VarAt, KorePattern)    [function, total, symbol(writtenAt)]
               | writtenAll(List)                 [function, total, symbol(writtenAll)]
  syntax KoreSetVarId ::= setVarIdOf(String) [function, total, hook(STRING.string2token), symbol(setVarIdOf)]
  syntax String ::= boundName(Int) [function, total, symbol(boundName)]
  syntax Int ::= elemIndex(Set, Int) [function, total, symbol(elemIndex)]
               | setIndex(Set, Int)  [function, total, symbol(setIndex)]
  syntax KorePattern ::= freshBinder(KorePattern, Set) [function, total, symbol(freshBinder)]
                       | binderOf(KorePattern)         [function, total, symbol(binderOf)]
                       | varAtInst(Map, KorePattern)   [function, total, symbol(varAtInst)]
  syntax Exp ::= expandedBody(Exp) [function, total, symbol(expandedBody)]
  syntax Bool ::= oneAtBinAlias(Map, KoreSymbolId, KorePatterns) [function, total, symbol(oneAtBinAlias)]
                | binAliasDef(AliasDef)                          [function, total, symbol(binAliasDef)]
                | sugarStop(Map, KoreSymbolId, KorePatterns)     [function, total, symbol(sugarStop)]
                | chainAtBinAlias(Map, KoreSymbolId, KorePatterns) [function, total, symbol(chainAtBinAlias)]
  syntax List ::= oneReadAll(Names, List) [function, total, symbol(oneReadAll)]   // axiom sentences
  syntax KorePattern ::= oneRead(Names, KorePattern)                       [function, total, symbol(oneRead)]
                       | oneReadBy(Bool, Names, KorePattern)               [function, total, symbol(oneReadBy)]   // oneChainIn(P), .., P
                       | oneReadAt(Names, KorePattern)                     [function, total, symbol(oneReadAt)]
                       | oneHead(Names, AssocHead, KorePattern, KorePattern) [function, total, symbol(oneHead)]   // .., the chain, its operand
                       | oneBuilt(Exp, KorePattern)                        [function, total, symbol(oneBuilt)]
                       | chainRead(Names, AssocHead, KorePattern)          [function, total, symbol(chainRead)]   // .., the construct of two or more operands
  syntax Exps ::= oneReadList(Names, List) [function, total, symbol(oneReadList)]
  syntax Bool ::= oneChainIn(KorePattern) [function, total, symbol(oneChainIn)]
                | oneChainAny(List)       [function, total, symbol(oneChainAny)]
  syntax KorePattern ::= muRead(Names, KoreSetVar, KorePattern) [function, total, symbol(muRead)]
                       | nuRead(Names, KoreSetVar, KorePattern) [function, total, symbol(nuRead)]
  syntax Set ::= freeNames(KorePattern, Set)          [function, total, symbol(freeNames)]
               | freeNamesAt(VarAt, KorePattern, Set) [function, total, symbol(freeNamesAt)]
               | freeNamesAll(List, Set)              [function, total, symbol(freeNamesAll)]

  // ---------------------------------------------------------------- FLOATSLICE: FLOAT values and hooks
  syntax FDat ::= fVal(Float)           [symbol(fVal)]
                | fNaN(Int, Int)        [symbol(fNaN)]   // its format, N and M
                | fInf(Bool, Int, Int)  [symbol(fInf)]   // negative, its format
                | fSome(String)  [symbol(fSome)]
                | fThin(Bool, Int, Int) [symbol(fThin)] // finite p1xM, sign, M, exponent code (0 for zero)
                | fMaybe(String) [symbol(fMaybe)]
                | fOvf(Bool, Int, Int, Int, Int)  [symbol(fOvf)]   // a literal at or above its format's overflow threshold: negative, its format (t90's overflow-to-infinity), its rational's digits D and exponent of ten X (the writer's, fOvfText)
  syntax HVal ::= hFl(FDat)          [symbol(hFl)]         // an argument, as read
                | hFloat(Float)      [symbol(hFloat)]      // a result, the host's
                | hPosZero(Int, Int) [symbol(hPosZero)]    // the positive zero of a format, written by kore.k
                | "hUnnamed"         [symbol(hUnnamed)]    // one value the text states, of a datum it does not name (hookApp writes the application)
                | hInf(Bool, Int, Int) [symbol(hInf)]      // the token Infinity of a format, negative, written by kore.k (t143's decided neg-infinity, abs-infinity)
                | hNaNLit(Int, Int)  [symbol(hNaNLit)]     // the NaN literal's element of a format, written by kore.k (t470 (2) with t90 (3); FLOATNAN)
  syntax DvLit ::= dvLitFloat(FDat) [symbol(dvLitFloat)]
  syntax FDat ::= fArg(FDat) [function, total, symbol(fArg)]
  syntax Why ::= fInfMatchWhy(FDat) [function, total, symbol(fInfMatchWhy)]
  syntax Bool ::= fInfMet(FDat) [function, total, symbol(fInfMet)]
  syntax Match ::= fInfNum() [function, total, symbol(fInfNum)]
  syntax Match ::= fInfOvf(Bool, Int, Int, Bool, Int, Int) [function, total, symbol(fInfOvf)]   // the token's sign and format, the literal's
  syntax Bool ::= isFRange(FDat) [function, total, symbol(isFRange)]
                | isFOvf(FDat)   [function, total, symbol(isFOvf)]
  syntax String ::= fOvfText(Int, Int) [function, total, symbol(fOvfText)]   // D, X
  syntax Bool ::= fOvfFar(Int, Int) [function, total, symbol(fOvfFar)]   // D, X: the exact decimal needs a power of ten past the allowance
  syntax Int ::= fOvfScale(Int, Int) [function, total, symbol(fOvfScale)]   // D, X: X once D's trailing zeros are cancelled (X < 0 only)
  syntax String ::= fSciText(Int, Int) [function, total, symbol(fSciText)]   // D, X: the canonical scientific spelling of D * 10^X, no sign, no suffix
                  | fSciS(String, Int) [function, total, symbol(fSciS)]   // D's digits, X
                  | fSciBy(String, Int, Int) [function, total, symbol(fSciBy)]   // D's digits, the index of the last non-zero one, X
                  | fExpText(Int) [function, total, symbol(fExpText)]   // a decimal exponent, its sign always written
  syntax Bool ::= fSame(Float, Float) [function, total, symbol(fSame)]
  syntax String ::= ticketFloatForm()     [function, total, symbol(ticketFloatForm)]      // t90's readings part
                  | ticketFloatRound()    [function, total, symbol(ticketFloatRound)]     // t90 (3): a literal midway, settled since FLOATZERO's tie (rule t90-midway-ties-to-even); no rule raises it
                  | ticketFloatRange()    [function, total, symbol(ticketFloatRange)]     // t90 (3): a literal past the format's range
                  | ticketFloatInfinity() [function, total, symbol(ticketFloatInfinity)]  // t144; t143's infinities
                  | ticketFloatNaN()      [function, total, symbol(ticketFloatNaN)]       // t90 (3); t143's NaN points
                  | ticketFloatFormat()   [function, total, symbol(ticketFloatFormat)]    // a format the host does not compute
                  | ticketFloatUnnamed()  [function, total, symbol(ticketFloatUnnamed)]   // a datum no sentence names: t290-rest-taken
  syntax String ::= fTk(FDat) [function, total, symbol(fTk)]   // the ticket of a literal kore.k does not fix; "" at one it does
  syntax Bool ::= fNaNPair(FDat, FDat) [function, total, symbol(fNaNPair)]
                | fNaNLit(FDat)        [function, total, symbol(fNaNLit)]
                | fHeldDat(FDat)       [function, total, symbol(fHeldDat)]
  syntax Bool ::= fNaNOne(FDat, FDat) [function, total, symbol(fNaNOne)]
  syntax Int ::= fDatP(FDat) [function, total, symbol(fDatP)]
               | fDatE(FDat) [function, total, symbol(fDatE)]
  syntax String ::= tLess(String, String) [function, total, symbol(tLess)]   // the lesser ticket, "" none
  syntax DvLit ::= floatLit(DecLit)                    [function, total, symbol(floatLit)]
                 | fLit(String, Int)                   [function, total, symbol(fLit)]         // the text, the suffix's index
                 | fFmt(String, FmtOf)                 [function, total, symbol(fFmt)]         // the body, the format
                 | fBody(Bool, Bool, String, Int, Int) [function, total, symbol(fBody)]        // a sign written, negative, the rest, N, M
                 | fBodyAt(Bool, Bool, String, Int, Int, Int)       [function, total, symbol(fBodyAt)]   // signed, negative, the rest, the index of its e or E (-1 none), N, M
                 | fMant(Bool, Bool, String, String, Int, Int, Int) [function, total, symbol(fMant)]   // signed, negative, the mantissa, the exponent text, N, M, the point
                 | fPoint(Bool, Bool, String, String, String, Int, Int) [function, total, symbol(fPoint)]   // signed, negative, the integer part, the fractional part, the exponent text, N, M
                 | fNoPoint(Bool, Bool, String, String, Int, Int)   [function, symbol(fNoPoint)]   // digits and an exponent read, negative, the digits, the exponent text, N, M
                 | fPointInt(Bool, Bool, String, String, String, Int, Int) [function, symbol(fPointInt)]   // the parts read, negative, I, F, the exponent text, N, M
                 | fPointFrac(Bool, Bool, Bool, String, String, Int, Int) [function, symbol(fPointFrac)]   // the parts read, signed, negative, F, the exponent text, N, M
                 | fDec(Bool, Int, Int, Int, Int)      [function, total, symbol(fDec)]         // negative, the digits' integer, the exponent of ten, N, M
  // The parse of a Float literal before its value is read (fRead): a token Infinity, the NaN token, a
  // number D * 10^X, each with its format. fLit gives it (or dvLitNone at no literal); floatLit and
  // string2float read it by fRead, and the speller of a literal kore.k does not compute re-reads it.
  syntax FPar ::= fpInf(Bool, Int, Int)            [symbol(fpInf)]   // negative, N, M
                | fpNaN(Int, Int)                  [symbol(fpNaN)]   // N, M
                | fpNum(Bool, Int, Int, Int, Int)  [symbol(fpNum)]   // negative, D, X, N, M
  syntax DvLit ::= dvLitFPar(FPar)                 [symbol(dvLitFPar)]
                 | fRead(DvLit)                    [function, total, symbol(fRead)]
  syntax KorePattern ::= fSomeSpell(KoreSort, DvLit, DvHeld)                     [function, total, symbol(fSomeSpell)]   // the sort, the literal's parse, the \dv as held
                       | fOutSpell(KoreSort, Bool, Int, Int, Int, Int, DvHeld)    [function, total, symbol(fOutSpell)]    // the sort, negative, D, X, N, M, held
                       | fOutBy(FCls, KoreSort, Bool, Int, Int, Int, Int, DvHeld) [function, total, symbol(fOutBy)]       // its class, then as fOutSpell
  syntax String ::= fNearText(Bool, Int, Int, Int, Int) [function, total, symbol(fNearText)]   // at a tie, D > 0, X, N, M: the datum's exact decimal
                  | fNearQ(Bool, Int, Int, Int, Int) [function, total, symbol(fNearQ)]    // at a tie, A, B, N, M
                  | fNearS(Int, Int)               [function, total, symbol(fNearS)]      // the significand S, its exponent U
                  | fSgnText(Bool)                 [function, total, symbol(fSgnText)]    // "-" or ""
  syntax Bool ::= fSpellBox(Int, Int)              [function, total, symbol(fSpellBox)]   // N, M
  syntax Bool ::= fThinTie(Int, Int, Int)         [function, total, symbol(fThinTie)]    // D, X, M: D * 10^X is the threshold of p1xM
  syntax Int ::= fTz(Int)                          [function, total, symbol(fTz)]         // the trailing zero bits of I > 0
               | fNearU(Int, Int, Int, Int)        [function, total, symbol(fNearU)]      // A, B, N, M: the least bit's exponent at q's magnitude
  syntax FmtOf ::= fmt(Int, Int) [symbol(fmt)]
                 | "noFmt"       [symbol(noFmt)]
  syntax FmtOf ::= fmtOf(String) [function, total, symbol(fmtOf)]
  syntax Int ::= fSufAt(String)            [function, total, symbol(fSufAt)]   // where the suffix starts
               | fSufBy(String, Int)       [function, total, symbol(fSufBy)]   // the text, the index of its p or P (-1 none)
               | fFirst(Int, Int)          [function, total, symbol(fFirst)]   // the lesser index found, -1 none
               | fFind(String, String)     [function, total, symbol(fFind)]    // the first index of a character in S, -1 none
  syntax Bool ::= fSufFD(String) [function, total, symbol(fSufFD)]   // one of the letters f F d D
  syntax FmtOf ::= fmtBy(Bool, Bool, String) [function, total, symbol(fmtBy)]   // binary64's, binary32's, the suffix
                 | fmtP(String)              [function, total, symbol(fmtP)]
                 | fmtPAt(String, Int)       [function, total, symbol(fmtPAt)]   // the suffix, the index of its x or X (-1 none)
                 | fmtPN(String, String, String) [function, total, symbol(fmtPN)]   // its first character, N's digits, M's digits
  syntax Bool ::= fDigits(String)         [function, total, symbol(fDigits)]      // one decimal digit or more
  syntax String ::= fHead(String) [function, total, symbol(fHead)]
                  | fTail(String) [function, total, symbol(fTail)]
  syntax String ::= fLast(String) [function, total, symbol(fLast)]   // the last character, "" at the empty string
  syntax String ::= fFmtTk(Int, Int) [function, total, symbol(fFmtTk)]   // "" at a format kore.k calls the host at
                  | fSuf(Int, Int)   [function, total, symbol(fSuf)]     // the suffix kore.k writes
  syntax Bool ::= fHostBox(Int, Int) [function, total, symbol(fHostBox)]   // N, M: both fields >= 2, inside the host's box
  syntax FDat ::= fTkDat(String)                 [function, total, symbol(fTkDat)]
                | fInfAt(String, Bool, Int, Int) [function, total, symbol(fInfAt)]   // the format's ticket, negative, N, M
                | fNaNAt(String, Int, Int)       [function, total, symbol(fNaNAt)]
  syntax Bool ::= fExpOk(String) [function, total, symbol(fExpOk)]
  syntax Int ::= fExp(String) [function, total, symbol(fExp)]
               | fExpBy(Bool, Bool, Bool, String) [function, symbol(fExpBy)]   // digits, + then digits, - then digits, the text
  syntax FDat ::= fDecAt(String, Bool, Int, Int, Int, Int) [function, total, symbol(fDecAt)]   // the format's ticket, negative, D, X, N, M
                | fNum(FCls, Bool, Int, Int, Int, Int)     [function, total, symbol(fNum)]
  syntax Bool ::= thinBox(Int, Int, Int, Int) [function, total, symbol(thinBox)]
  syntax FDat ::= fThinDec(Bool, Int, Int, Int) [function, total, symbol(fThinDec)]
                | fThinQ(Bool, Int, Int, Int) [function, total, symbol(fThinQ)]
                | fThinAt(FCls, Bool, Int, Int, Int) [function, total, symbol(fThinAt)]
                | fThinZero(Bool, Int) [function, total, symbol(fThinZero)]
  syntax FDat ::= fThinU(Bool, Int, Int, Int, Int) [function, total, symbol(fThinU)]
  syntax String ::= fThinText(Bool, Int, Int) [function, total, symbol(fThinText)]   // sign, M, exponent code
  syntax Float ::= fBuild(Bool, Int, Int, Int, Int)  [function, total, symbol(fBuild)]   // negative, D, X, N, M
                 | fBuildQ(Bool, Int, Int, Int, Int) [function, total, symbol(fBuildQ)]  // negative, A, B, N, M
                 | fBuildU(Bool, Int, Int, Int, Int, Int) [function, total, symbol(fBuildU)]   // negative, A, B, U, N, M
                 | fScale(Float, Int, Int, Int)      [function, total, symbol(fScale)]   // F * 2^U, N, M
                 | fDatum(Int, Int, Int, Int)        [function, total, symbol(fDatum)]   // S * 2^U, a datum of (N, M): S, U, N, M
                 | fNarrow(Float, Int, Int, Int)     [function, total, symbol(fNarrow)]  // a datum of (N, M) held in (N, W): F, N, M, W
  syntax Int ::= fWideM(Int, Int) [function, total, symbol(fWideM)]   // N, M: W
  syntax Int ::= fRound(Int, Int, Int) [function, total, symbol(fRound)]   // floor(A / B * 2^-U + 1/2)
  syntax FDat ::= fTie(Bool, Int, Int, Int, Int)            [function, total, symbol(fTie)]     // negative, D, X, N, M
                | fTieQ(Bool, Int, Int, Int, Int)           [function, total, symbol(fTieQ)]    // negative, A, B, N, M
                | fTieU(Bool, Int, Int, Int, Int, Int)      [function, total, symbol(fTieU)]    // negative, A, B, U, N, M
                | fTieBy(Bool, Bool, Int, Int, Int, Int)    [function, total, symbol(fTieBy)]   // S is 0, negative, S, U, N, M
  syntax Int ::= fEven(Int) [function, total, symbol(fEven)]
  syntax FDat ::= fZeroLit(Bool, Int, Int) [function, total, symbol(fZeroLit)]   // negative, N, M
  syntax FCls ::= "fcExact" [symbol(fcExact)] | "fcInexact" [symbol(fcInexact)] | "fcTie" [symbol(fcTie)] | "fcRange" [symbol(fcRange)]
                | "fcZero" [symbol(fcZero)]   // nearer 0 than any other datum
                | "fcScaleLimit" [symbol(fcScaleLimit)]
  syntax FCls ::= fClass(Int, Int, Int, Int)     [function, total, symbol(fClass)]    // D > 0, X, N, M
                | fClassQ(Int, Int, Int, Int)    [function, total, symbol(fClassQ)]   // A > 0, B > 0, N, M
                | fUlpBy(Bool, Bool)             [function, total, symbol(fUlpBy)]    // q * 2^-U an integer, q * 2^(1-U) one
                | fClassAbove(Bool, Int, Int, Int, Int) [function, total, symbol(fClassAbove)]   // q above the largest value, A, B, N, M
                | fClassBelow(Bool, Int, Int, Int, Int) [function, total, symbol(fClassBelow)]   // q below 2^(minE-1), A, B, N, M
                | fClassL(Bool, Bool, Bool, Int, Int, Int, Int) [function, total, symbol(fClassL)]   // 3(L-1) > emax, 3L < minE, scale fits, D, X, N, M
  syntax Int ::= fEmax(Int)                      [function, total, symbol(fEmax)]     // M: the largest exponent of a normal datum, 2^(M-1) - 1
               | fMinE(Int, Int)                 [function, total, symbol(fMinE)]
               | fLog2Q(Int, Int)                [function, total, symbol(fLog2Q)]
               | fLog2By(Int, Int, Int)          [function, total, symbol(fLog2By)]
               | fLog2At(Int, Bool)              [function, total, symbol(fLog2At)]   // E, whether A / B >= 2^E
  syntax Bool ::= fIntQ(Int, Int, Int)           [function, total, symbol(fIntQ)]     // A / B * 2^K an integer
                | fGeQ2(Int, Int, Int)           [function, total, symbol(fGeQ2)]     // A / B >= 2^E, B > 0
                | fOverT(Int, Int, Int, Int)     [function, total, symbol(fOverT)]    // A / B overflows (N, M): A, B, N, M
                | fOverTBy(Bool, Int, Int, Int, Int) [function, total, symbol(fOverTBy)]   // the format has a normal datum (M >= 2), A, B, N, M
                | fGeQC(Int, Int, Int, Int)      [function, total, symbol(fGeQC)]     // A / B >= C * 2^K, B > 0: A, B, C, K
  syntax EvRes ::= floatDv(KoreSort, Float)                    [function, total, symbol(floatDv)]
                 | floatDvBy(KoreSort, Float, Bool, Bool, Bool) [function, total, symbol(floatDvBy)]   // NaN, beyond the largest, zero
  syntax KorePattern ::= fZeroDv(KoreSort, Int, Int) [function, total, symbol(fZeroDv)]
                       | fTextDv(KoreSort, String)   [function, total, symbol(fTextDv)]
  syntax Bool ::= fBeyond(Float) [function, total, symbol(fBeyond)]
  syntax String ::= fDatText(Float, Int, Int)  [function, total, symbol(fDatText)]
                  | fOdd(Int, Int)             [function, total, symbol(fOdd)]
  syntax Int ::= fE2(Float, Int, Int, Int, Int) [function, total, symbol(fE2)]   // F, Lo, Hi, N, M: the greatest K in Lo..Hi with 2^K <= F
  syntax Float ::= fPow2(Int, Int, Int)         [function, total, symbol(fPow2)]
  syntax Int ::= fE2At(Bool, Float, Int, Int, Int, Int) [function, total, symbol(fE2At)]   // 2^K <= F at K the midpoint, F, Lo, Hi, N, M
  syntax Int ::= fSigOf(Float, Int, Int, Int) [function, total, symbol(fSigOf)]   // F, U, N, M
  syntax Float ::= fWiden(Float, Int, Int, Int) [function, total, symbol(fWiden)]   // a datum of (N, M) read in (N, W): F, N, M, W
  syntax String ::= fDecText(Int, Int)        [function, total, symbol(fDecText)]
                  | fFrac(Int, Int)           [function, total, symbol(fFrac)]     // N = I * 5^K, K fractional digits
                  | fPad(String, Int)         [function, total, symbol(fPad)]
  syntax HVal ::= fPrec(Bool, FDat) [function, total, symbol(fPrec)]   // precision, else exponent bits
                | fSign(FDat)       [function, total, symbol(fSign)]
                | fIsNaN(FDat)      [function, total, symbol(fIsNaN)]
  syntax FField ::= "fldHost" [symbol(fldHost)] | "fldNone" [symbol(fldNone)] | fldTk(String) [symbol(fldTk)]
  syntax FField ::= fField(Int, Int) [function, total, symbol(fField)]
  syntax HVal ::= fMaxAt(FField, Int, Int)      [function, total, symbol(fMaxAt)]
                | fI2fAt(FField, Int, Int, Int) [function, total, symbol(fI2fAt)]
                | fI2fBy(FCls, Int, Int, Int)   [function, total, symbol(fI2fBy)]
  syntax HVal ::= fMaxBy(Bool, Float) [function, total, symbol(fMaxBy)]   // the value is 0, the value
                | fMaxTk(Bool, String) [function, total, symbol(fMaxTk)]  // the format is p1x1, the ticket
  syntax HVal ::= fMinAt(FField, Int, Int)            [function, total, symbol(fMinAt)]
                | fMinTk(Bool, String)                [function, total, symbol(fMinTk)]     // the format is p1x1, the ticket
                | fRoundAt(FField, FDat, Int, Int)    [function, total, symbol(fRoundAt)]
                | fRoundZ(Bool, Float, Int, Int)      [function, total, symbol(fRoundZ)]    // the operand a zero
                | fRoundBy(Bool, Float, Int, Int)     [function, total, symbol(fRoundBy)]   // the operand a datum of the format
  syntax HVal ::= fRoundTk(FDat, String, Int, Int) [function, total, symbol(fRoundTk)]   // the operand, the format's ticket, P, E
  syntax HVal ::= fZeroOf(Bool, Int, Int) [function, total, symbol(fZeroOf)]   // negative, N, M
  syntax HVal ::= fNeg(FDat)               [function, total, symbol(fNeg)]
                | fNegBy(Bool, Bool, Float) [function, total, symbol(fNegBy)]   // zero, binary64's positive zero
                | fAbs(FDat)               [function, total, symbol(fAbs)]
                | fAbsBy(Bool, Float)      [function, total, symbol(fAbsBy)]    // zero
  syntax HVal ::= fNegNaN(Int, Int) [function, total, symbol(fNegNaN)]   // --Float at a NaN literal of the format N, M: a NaN of that format (neg-nan)
  syntax HVal ::= fCmp(String, FDat, FDat)                     [function, total, symbol(fCmp)]
                | fCmpBy(String, FDat, FDat, String, Bool)     [function, total, symbol(fCmpBy)]   // the lesser fMaybe ticket, a NaN operand
  syntax String ::= fMayTk(FDat) [function, total, symbol(fMayTk)]
  syntax Bool ::= isFNaN(FDat) [function, total, symbol(isFNaN)]
  syntax Bool ::= isFInf(FDat)    [function, total, symbol(isFInf)]
                | fRankable(FDat) [function, total, symbol(fRankable)]   // a number or a token Infinity
                | fRelRk(String, Int, Int) [function, total, symbol(fRelRk)]
  syntax Int ::= fRk(FDat) [function, total, symbol(fRk)]
  syntax String ::= fCmpTk(FDat) [function, total, symbol(fCmpTk)]   // fTk, but "" at a token Infinity (t144's decided ends)
  syntax Bool ::= fRel(String, Float, Float) [function, total, symbol(fRel)]
  syntax FOp ::= "fAdd" [symbol(fAdd)] | "fSub" [symbol(fSub)] | "fMul" [symbol(fMul)] | "fDiv" [symbol(fDiv)]
  syntax FQ ::= fq(Int, Int, Int) [symbol(fq)]   // Z / D * 2^E: a signed numerator, a positive denominator, an exponent of two
  syntax HVal ::= fArith(FOp, FDat, FDat)              [function, total, symbol(fArith)]
                | fArithFmt(Bool, FOp, Float, Float)   [function, total, symbol(fArithFmt)]   // one format
                | fArithBy(Bool, FOp, Float, Float)    [function, total, symbol(fArithBy)]    // a zero divisor
                | fArithQ(FOp, Float, Float, FQ)       [function, total, symbol(fArithQ)]     // the exact result
                | fArithZero(Bool, Int, Int, FOp, Float, Float) [function, total, symbol(fArithZero)]  // 0.0 -Float 0.0 at binary64, the format, the operation
                | fSumZero(Bool, Int, Int, FOp, Float, Float)   [function, total, symbol(fSumZero)]    // both addends negative zeros, the format, the operation
                | fArithCls(FCls, FOp, Float, Float)   [function, total, symbol(fArithCls)]
  syntax HVal ::= fArithSp(Bool, FOp, FDat, FDat) [function, total, symbol(fArithSp)]   // an infinity pair, the operation, the operands
  syntax InfPt ::= "ipOperand" [symbol(ipOperand)] | "ipIndet" [symbol(ipIndet)] | "ipZeroInf" [symbol(ipZeroInf)]
                 | "ipDivisor" [symbol(ipDivisor)] | "ipZeroDivisor" [symbol(ipZeroDivisor)]
  syntax HVal ::= fArithInf(Bool, InfPt, FOp, FDat, FDat) [function, total, symbol(fArithInf)]   // one format, the point, the operation, the operands
  syntax InfPt ::= fInfPt(FOp, FDat, FDat)  [function, total, symbol(fInfPt)]
  syntax Bool ::= fInfPair(FDat, FDat)      [function, total, symbol(fInfPair)]
                | fInfSign(FOp, FDat, FDat) [function, total, symbol(fInfSign)]   // the limit's sign, negative
                | fDatNeg(FDat)             [function, total, symbol(fDatNeg)]    // a number's or a token's sign, negative
                | fDatZero(FDat)            [function, total, symbol(fDatZero)]   // a number that is a zero
  syntax HVal ::= fArithNan(Bool, FDat, FDat) [function, total, symbol(fArithNan)]   // a NaN operand beside a held datum of its format, the operands
  syntax HVal ::= fDivZero(Bool, Float, Float) [function, total, symbol(fDivZero)]   // the dividend zero, the dividend, the zero divisor
  syntax Bool ::= fNegZero(Float) [function, total, symbol(fNegZero)]
                | fPosZero(Float) [function, total, symbol(fPosZero)]
  syntax Bool ::= fPosZero64(Float) [function, total, symbol(fPosZero64)]   // binary64's positive zero
  syntax Float ::= fHost(FOp, Float, Float) [function, total, symbol(fHost)]   // read past fArithBy's zero divisor alone
  syntax FQ ::= fExactOf(FOp, Float, Float)           [function, total, symbol(fExactOf)]
              | fExactAt(FOp, Float, Int, Float, Int) [function, total, symbol(fExactAt)]   // X, its U, Y, its U
              | fExactBy(FOp, Int, Int, Int, Int)     [function, total, symbol(fExactBy)]   // X's I and U, Y's
  syntax Int ::= fUlpOf(Float)      [function, total, symbol(fUlpOf)]
               | fSigAt(Float, Int) [function, total, symbol(fSigAt)]
  syntax FCls ::= fClassFq(FQ, Int, Int) [function, total, symbol(fClassFq)]   // a nonzero q, N, M
  syntax String ::= ticketFloatPointUnread() [function, total, symbol(ticketFloatPointUnread)]   // a point of a hook read elsewhere
  syntax HVal ::= fExpo(FDat)              [function, total, symbol(fExpo)]
                | fExpoBy(Bool, Float)     [function, total, symbol(fExpoBy)]    // zero
                | fExpoAt(Bool, Int, Int)  [function, total, symbol(fExpoAt)]    // normal, e, M
  syntax HVal ::= fF2i(FDat) [function, total, symbol(fF2i)]
  syntax HVal ::= fFmtStr(FDat, String) [function, total, symbol(fFmtStr)]
  syntax HVal ::= fFmtHexBy(Bool, Float, String)       [function, total, symbol(fFmtHexBy)]   // "%Ra" or "%RA", F, the format
                | fFmtHexAt(Bool, Float, Int, String)  [function, total, symbol(fFmtHexAt)]   // F is nonzero, F, K, the format
  syntax HVal ::= fFmtEBy(Bool, Float, String)       [function, total, symbol(fFmtEBy)]     // "%Re" or "%RE", F, the format
  syntax String ::= fFmtEText(Float, Int, Int, Int, Bool) [function, total, symbol(fFmtEText)] // F, I, U, P, E
                  | fFmtSign(Float, Int)             [function, total, symbol(fFmtSign)]    // F, its signed significand I
                  | fFmtEMag(Bool, Int, Int, Int, Bool) [function, total, symbol(fFmtEMag)] // |I| is 0, |I|, U, P, E
                  | fFmtEOut(Int, Int, Int, Bool)    [function, total, symbol(fFmtEOut)]    // M (P + 1 digits, or 0), X, P, E
                  | fFmtExpDigits(Int)               [function, total, symbol(fFmtExpDigits)]   // |X|
  syntax Int ::= fDig10(Int, Int)                    [function, total, symbol(fDig10)]      // N, D: the least D' >= D with 10^D' >= 2^N
               | fLog10At(Int, Int, Int)             [function, total, symbol(fLog10At)]    // A, B, L: floor(log10(A / B)), L or L - 1
               | fRne(Int, Int)                      [function, total, symbol(fRne)]        // A >= 0, B > 0: the integer nearest A / B, ties to even
               | fRneAt(Int, Int, Int)               [function, total, symbol(fRneAt)]      // A / B, A % B, B
  syntax Bool ::= fGe10(Int, Int, Int)               [function, total, symbol(fGe10)]       // A / B >= 10^L
  syntax String ::= fFmtEMagX(Int, Int, Int, Bool)   [function, total, symbol(fFmtEMagX)]   // A, B, P, E
                  | fFmtEMagAt(Int, Int, Int, Int, Bool) [function, total, symbol(fFmtEMagAt)] // A, B, X, P, E
  syntax String ::= fFmtEOutAt(Int, Int, Int, Bool)  [function, total, symbol(fFmtEOutAt)]  // M, X, P, E
  syntax Bool ::= fFmtInfLow(String) [function, total, symbol(fFmtInfLow)]
                | fFmtInfUp(String)  [function, total, symbol(fFmtInfUp)]
  syntax HVal ::= hZeroAny(Int, Int) [symbol(hZeroAny)]   // a zero of the format N, M, its sign unnamed
                | hF2s(FDat)         [symbol(hF2s)]       // Float2String's one string at D, unnamed
  syntax HVal ::= hNaNAny(Int, Int) [symbol(hNaNAny)]   // a NaN of the format N, M, its datum unnamed
                | unnNaNReadBy(Bool, Bool, Int, Int) [function, total, symbol(unnNaNReadBy)]   // a comparison, isNaN, the format
  syntax Bool ::= fCmpHook(String) [function, total, symbol(fCmpHook)]
                | fB64(Float)      [function, total, symbol(fB64)]   // a datum of binary64
  syntax FxOp ::= "fxExp" [symbol(fxExp)] | "fxCos" [symbol(fxCos)] | "fxSin" [symbol(fxSin)] | "fxAtan" [symbol(fxAtan)]
  syntax HVal ::= fTot(FxOp, FDat)                 [function, total, symbol(fTot)]     // the hook, the operand
                | fTotAt(Bool, Bool, Bool, FxOp, Float) [function, total, symbol(fTotAt)]   // binary64, a zero, exp or cos, the hook, the operand
                | fNear(Float)                     [function, total, symbol(fNear)]    // the host's datum at binary64
                | fNearBy(Bool, Float)             [function, total, symbol(fNearBy)]  // a normal number, the datum
  syntax Float ::= fxHost(FxOp, Float)             [function, total, symbol(fxHost)]
  syntax HVal ::= fPart(Float, FDat) [function, total, symbol(fPart)]   // the operand of value 0's image, the operand
  syntax LxOp ::= "fxLog" [symbol(fxLog)] | "fxTan" [symbol(fxTan)] | "fxAsin" [symbol(fxAsin)] | "fxAcos" [symbol(fxAcos)]
  syntax HVal ::= fPartOf(LxOp, FDat)        [function, total, symbol(fPartOf)]   // the hook, the operand
                | fPartAt(Bool, LxOp, Float) [function, total, symbol(fPartAt)]   // the real value exists, the hook, a binary64 operand whose real value is not 0
  syntax Float ::= lxZero(LxOp)              [function, total, symbol(lxZero)]    // the operand of value 0's image
                 | lxHost(LxOp, Float)       [function, symbol(lxHost)]           // the host's datum, at an operand in the domain only
  syntax Bool ::= lxIn(LxOp, Float)          [function, total, symbol(lxIn)]      // the function has a real value at the operand
  syntax HVal ::= fAtan2(FDat, FDat)       [function, total, symbol(fAtan2)]
                | fAtan2Pt(Float, Float)   [function, total, symbol(fAtan2Pt)]   // the ordinate, the abscissa
  syntax HVal ::= fAtan2Nan(Bool, FDat, FDat) [function, total, symbol(fAtan2Nan)]   // a NaN operand beside a held datum, the operands
  syntax HVal ::= fAtan2By(Bool, Bool, Bool, Float, Float) [function, total, symbol(fAtan2By)]   // the angle zero, an irrational angle, binary64, the ordinate, the abscissa
  syntax HVal ::= fF2s(FDat)        [function, total, symbol(fF2s)]
                | fS2fBack(FDat)    [function, total, symbol(fS2fBack)]
                | fS2fStr(DvLit, String) [function, total, symbol(fS2fStr)]   // the string read as a literal, the string
                | fS2fDat(FDat)     [function, total, symbol(fS2fDat)]   // the literal's datum
  syntax HVal ::= fR2fAt(Bool, Int, Int, Int, Int)  [function, total, symbol(fR2fAt)]     // r past the range, N, D, P, E
                | fR2fRed(Int, Int, Int, Int, Int)  [function, total, symbol(fR2fRed)]    // N, D, P, E, the common power of two's exponent K
                | fAboveRange(Bool, Int, Int)       [function, total, symbol(fAboveRange)]   // negative, the format
  syntax Int ::= lowBit(Int) [function, total, symbol(lowBit)]   // the index of X's least set bit; 0 at X = 0
  syntax Bool ::= fR2fPast(FField, Int, Int, Int, Int)      [function, total, symbol(fR2fPast)]     // the format, N, D, P, E
                | fR2fPastBy(Bool, Int, Int, Int, Int)      [function, total, symbol(fR2fPastBy)]   // N and D nonzero, N, D, P, E
                | fOverQ(Int, Int, Int, Int)                [function, total, symbol(fOverQ)]       // A / B > 0 overflows (P, E): A, B, P, E
                | fOverQBy(Bool, Int, Int, Int, Int)        [function, total, symbol(fOverQBy)]     // A / B >= 2^emax possible, A, B, P, E
  syntax FField ::= fRatField(FField, Int, Int, Int) [function, total, symbol(fRatField)]
  syntax Bool ::= fRatBox(Int, Int, Int) [function, total, symbol(fRatBox)]
  syntax Bool ::= fOneFmt(Float, Float) [function, total, symbol(fOneFmt)]   // two data of one format
  syntax FRnd ::= "fFloor" [symbol(fFloor)] | "fCeil" [symbol(fCeil)] | "fTrunc" [symbol(fTrunc)]
  syntax HVal ::= fRnd(FRnd, FDat)                [function, total, symbol(fRnd)]
                | fRndAt(FRnd, Float)             [function, total, symbol(fRndAt)]   // the operation, the operand
                | fRndBy(Bool, FRnd, Float)       [function, total, symbol(fRndBy)]   // the integer is 0, the operation, the operand
  syntax Bool ::= fRndZero(FRnd, Float) [function, total, symbol(fRndZero)]   // the operation's integer at the operand is 0
  syntax Float ::= fRndHost(FRnd, Float) [function, total, symbol(fRndHost)]
  syntax HVal ::= fRndOvf(Bool, FRnd, Float) [function, total, symbol(fRndOvf)]   // n past the range, the operation, the operand
  syntax Bool ::= fRndPast(FRnd, Float)      [function, total, symbol(fRndPast)]
                | fRndPastQ(FQ, Float)       [function, total, symbol(fRndPastQ)]   // |F|'s odd form, F
  syntax HVal ::= fMaxMin(Bool, FDat, FDat)         [function, total, symbol(fMaxMin)]     // max, the operands
                | fMaxMinBy(Bool, Bool, Float, Float) [function, total, symbol(fMaxMinBy)] // one format and no zero, max
                | fMaxMinZ(Bool, Bool, Bool, Float, Float) [function, total, symbol(fMaxMinZ)]  // one format, both zeros, max
                | fMaxMinZZ(Bool, Bool, Float, Float) [function, total, symbol(fMaxMinZZ)] // one sign, max
                | fMaxMinTwo(Bool, Bool, Float, Float) [function, total, symbol(fMaxMinTwo)] // two formats: one value, the second operand
  syntax HVal ::= fMaxMinSp(Bool, Bool, Bool, FDat, FDat) [function, total, symbol(fMaxMinSp)]   // t846's nan-operand, its infinite-operand, max, the operands
                | fDatHV(FDat)                           [function, total, symbol(fDatHV)]      // a number or an infinity, as the value it is
  syntax Bool ::= fInfOne(FDat, FDat)                    [function, total, symbol(fInfOne)]     // an infinity beside a number or an infinity, one format
  syntax HVal ::= fMaxMinPick(Bool, FDat, FDat)         [function, total, symbol(fMaxMinPick)] // the first operand picked, the operands
  syntax HVal ::= fMaxMinNan(Bool, FDat, FDat) [function, total, symbol(fMaxMinNan)]   // a NaN operand beside a held datum of another format, the operands
  syntax HVal ::= fRoot(FDat, Int)              [function, total, symbol(fRoot)]
                | fRootBy(Bool, Float, Int)     [function, total, symbol(fRootBy)]    // F > 0 and N >= 1
                | fRootFar(FQ, Float, Int)      [function, total, symbol(fRootFar)]   // F's odd form, F, N
                | fRootFarBy(Bool, Bool, Float, Int) [function, total, symbol(fRootFarBy)]   // N beyond P and |V|, F = 1, F, N
                | fRootChk(Float, Float, Int)   [function, total, symbol(fRootChk)]   // the host's R, F, N
                | fRootCmp(Bool, Float, Float, Int) [function, total, symbol(fRootCmp)]   // R a positive finite datum of F's format
                | fRootAt(Bool, Float)          [function, total, symbol(fRootAt)]    // R^N = F, R
  syntax FQ ::= fOddQ(Int, Int) [function, total, symbol(fOddQ)]   // I * 2^U with I odd (at I > 0)
  syntax Bool ::= fPowEq(FQ, FQ, Int, Int)                    [function, total, symbol(fPowEq)]    // R's, F's, N, P
                | fPowSel(Bool, Bool, Int, Int, Int, Int, Int) [function, total, symbol(fPowSel)]   // I = 1, N <= P, I, U, J, V, N
  syntax HVal ::= fRootZero(Bool, Float) [function, total, symbol(fRootZero)]   // a zero and N >= 1, F
  syntax HVal ::= fRootHost(Bool, Float, Int) [function, total, symbol(fRootHost)]   // F of binary32 or binary64, F, N
  syntax Bool ::= fBinFmt(Float) [function, total, symbol(fBinFmt)]
  syntax HVal ::= fRootFarAt(Bool, Float, Int) [function, total, symbol(fRootFarAt)]   // F of binary32 or binary64, F, N
  syntax HVal ::= hNearOr(HVal) [symbol(hNearOr)]   // t843's point: the nearest-even answer, the residual under unnamed-or-none
  syntax FGap ::= "fgPow" [symbol(fgPow)] | "fgRem" [symbol(fgRem)]
  syntax HVal ::= fGap(FGap, FDat, FDat)     [function, total, symbol(fGap)]
                | fGapBy(Bool, FGap, Float, Float) [function, total, symbol(fGapBy)]   // inside the ruled domain, the operands
                | fR2f(FField, Int, Int, Int, Int) [function, total, symbol(fR2f)]   // the format, N, D, P, E
  syntax Bool ::= fGapDom(FGap, Float, Float) [function, total, symbol(fGapDom)]
                | fIntDat(Float) [function, total, symbol(fIntDat)]   // a finite datum of fields >= 1 is an integer
                | fIntOdd(FQ)    [function, total, symbol(fIntOdd)]   // |F|'s odd form I * 2^U: I = 0 or U >= 0
  syntax HVal ::= fGapNan(FGap, Bool, FDat, FDat) [function, total, symbol(fGapNan)]   // the operation, a NaN beside a held datum of its format, the operands
                | fPowNan(Bool, FDat) [function, total, symbol(fPowNan)]   // a unit pair of ^Float, an operand
  syntax Bool ::= fPowUnit(FDat, FDat) [function, total, symbol(fPowUnit)]   // NaN ^ a zero, or 1.0 ^ NaN
                | fZeroDat(FDat)      [function, total, symbol(fZeroDat)]
                | fOneDat(FDat)       [function, total, symbol(fOneDat)]
  syntax HVal ::= fRemZd(Bool, Float)   [function, total, symbol(fRemZd)]     // one format (the divisor a zero), the dividend
                | fRemZero(Bool, Float) [function, total, symbol(fRemZero)]   // the remainder is 0, the dividend
  syntax Bool ::= fRemFmt(FDat, Int, Int)                [function, total, symbol(fRemFmt)]       // a number or a token of the format (P, E)
                | fRemExact(Float, Float)                [function, total, symbol(fRemExact)]     // f/g an integer
                | fRemExactBy(Bool, Bool, Float, Float)  [function, total, symbol(fRemExactBy)]   // g a zero, f a zero, f, g
                | fRemDiv(FQ, FQ)                        [function, total, symbol(fRemDiv)]       // |f|'s odd form, |g|'s
  syntax HVal ::= fRemNz(Bool, Float, Float)   [function, total, symbol(fRemNz)]     // the remainder is 0, X, Y
                | fRemTie(Bool, Float, Float)  [function, total, symbol(fRemTie)]    // q halfway, X, Y
                | fRemEven(Bool, Float)        [function, total, symbol(fRemEven)]   // the even integer is k (not k + 1), Y
  syntax Bool ::= fRemTieQ(Float, Float)              [function, total, symbol(fRemTieQ)]     // q halfway between two integers
                | fRemTieBy(Bool, Float, Float)       [function, total, symbol(fRemTieBy)]    // g or f a zero, X, Y
                | fRemHalfDiv(FQ, FQ)                 [function, total, symbol(fRemHalfDiv)]  // |f|'s odd form, |g|'s
  syntax Int ::= fRemTwice(Float, Float)              [function, total, symbol(fRemTwice)]    // 2q at a tie, X, Y
               | fRemTwiceQ(Bool, FQ, FQ)             [function, total, symbol(fRemTwiceQ)]   // 2q at a tie: negative, |f|'s odd form, |g|'s
  syntax HVal ::= fPowAt(Bool, Float, Float) [function, total, symbol(fPowAt)]   // f^g a datum, X, Y
  syntax Bool ::= fPowDatum(Float, Float)                  [function, total, symbol(fPowDatum)]
                | fPowQ(FQ, FQ, Int, Int)                  [function, total, symbol(fPowQ)]     // |X|'s odd form, Y's, P, M
                | fPowRt(Int, Int, Int, Int, Int, Int)     [function, total, symbol(fPowRt)]    // I, U, K, J, P, M: (I * 2^U)^(J / 2^K)
                | fPowSq(Bool, Int, Int, Int, Int, Int, Int) [function, total, symbol(fPowSq)]  // I a square and U even, I, U, K, J, P, M
                | fPowN(Int, Int, Int, Int, Int)           [function, total, symbol(fPowN)]     // w, c, n, P, M: (w * 2^c)^n, w odd
                | fPowW(Bool, Bool, Int, Int, Int, Int, Int) [function, symbol(fPowW)]   // w = 1, w > 1, w, E, n, P, M
                | fPowBig(Bool, Int, Int, Int, Int, Int)   [function, total, symbol(fPowBig)]  // w^n past P bits, w, E, n, P, M
                | fPowFits(Int, Int, Int, Int)             [function, total, symbol(fPowFits)] // S >= 1 odd, E, P, M: S * 2^E a datum
  syntax Int ::= fIsqrt(Int)        [function, total, symbol(fIsqrt)]       // floor(sqrt(I)), I >= 1
               | fIsqrtN(Int, Int)  [function, total, symbol(fIsqrtN)]      // I, X >= floor(sqrt(I)): Newton's step from X
  syntax Float ::= r2fHost(Int, Int, Int, Int) [function, hook(FLOAT.rat2float), symbol(r2fHost)]   // the host's #Rat2Float

  // ================================================================ 16. injections (PARAM)
  syntax String ::= ticketInj() [function, total, symbol(ticketInj)]   // an injection at sorts this section does not read
  syntax Bool ::= injSym(Map, Map, KoreSymbolId)   [function, total, symbol(injSym)]
                | injDecl(KItem)                 [function, total, symbol(injDecl)]
                | injApp(Map, Map, KorePattern)    [function, total, symbol(injApp)]
  syntax KorePattern ::= injArg(KorePattern) [function, total, symbol(injArg)]
  syntax KoreSorts ::= sortsOf(KorePattern) [function, total, symbol(sortsOf)]
  syntax Bool ::= ctorOther(Map, Map, KorePattern, Bool) [function, total, symbol(ctorOther)]
                | fnOther(Map, Map, KorePattern, Bool)   [function, total, symbol(fnOther)]
  syntax Gate ::= lhsParamGate(Map, Map, KorePattern)       [function, total, symbol(lhsParamGate)]
                | rhsParamGate(Map, Map, KorePattern, Bool) [function, total, symbol(rhsParamGate)]

  // ---------------------------------------------------------------- KEQSLICE: KEQUAL.ite at an instance
  syntax Bool ::= iteApp(Map, Map, KorePattern)          [function, total, symbol(iteApp)]
                | iteSig(Map, KItem, KoreSorts)         [function, total, symbol(iteSig)]
                | iteInst(Map, Inst, KoreSorts, KoreSort) [function, total, symbol(iteInst)]
                | iteSorts(Map, KoreSorts, KoreSort)      [function, total, symbol(iteSorts)]
  syntax KorePatterns ::= iteArgs(KorePattern) [function, total, symbol(iteArgs)]
  syntax Bool ::= iteTrueEq(Map, Map, KorePattern, KorePattern)           [function, total, symbol(iteTrueEq)]   // symbols, attributes, the side applying F, the other side
                | iteHolds(Map, HArgs, KorePattern, KorePattern, KorePattern) [function, total, symbol(iteHolds)]  // attributes, the condition read, X, Y, the other side
                | iteOneElem(Map, KorePattern)                            [function, total, symbol(iteOneElem)]
                | iteLitRead(HArgs)                                       [function, total, symbol(iteLitRead)]
  syntax EvRes ::= iteAt(Ctx, Map, List, Map, KorePattern) [function, total, symbol(iteAt)]
                 | iteKept(Map, Bool, Map, EvRes, EvRes, EvRes) [function, total, symbol(iteKept)]
                 | iteBy(Bool, Map, EvRes, EvRes, EvRes)   [function, total, symbol(iteBy)]     // no sentence applies F, the attributes, C's, X's and Y's values
                 | iteStrict(Bool, Map, EvArgs)            [function, total, symbol(iteStrict)]
                 | iteVal(HArgs, EvRes, EvRes)             [function, total, symbol(iteVal)]    // the condition read, the two branches' values
  syntax EvRes ::= iteChecked(Facts, Map, Bool, EvRes, EvRes, EvRes) [function, total, symbol(iteChecked)]
                 | iteResult(Facts, Map, EvRes, EvRes, EvRes) [function, total, symbol(iteResult)]
  syntax Bool ::= iteCanDrop(Facts, Map, KorePattern, KorePattern) [function, total, symbol(iteCanDrop)]
                | iteCanDropAll(Facts, Map, KorePatterns, KorePattern) [function, total, symbol(iteCanDropAll)]

  // ---------------------------------------------------------------- KDPARAM: a silent hook at an instance
  syntax Bool ::= silentParamApp(Map, Map, KorePattern) [function, total, symbol(silentParamApp)]
                | silentParamHook(String)                [function, total, symbol(silentParamHook)]
                | silentParamDecl(KItem, KoreSorts)    [function, total, symbol(silentParamDecl)]
                | silentInst(Inst)                       [function, total, symbol(silentInst)]
  syntax EvRes ::= silentAt(Ctx, Map, KorePattern, EvArgs) [function, total, symbol(silentAt)]
                 | silentBy(KorePattern, EvRes)           [function, total, symbol(silentBy)]

  // ---------------------------------------------------------------- MINTWIDTH: a MINT hook at an instance
  syntax Bool ::= mintParamApp(Map, Map, KorePattern)                       [function, total, symbol(mintParamApp)]
                | mintParamSig(HookSig)                                     [function, total, symbol(mintParamSig)]
                | mintParamDecl(Map, HookSig, KItem, KoreSorts)           [function, total, symbol(mintParamDecl)]
                | mintParamInst(Map, HookSig, Inst, KoreSorts, KoreSort)    [function, total, symbol(mintParamInst)]
  syntax KoreSort ::= instResult(KItem, KoreSorts) [function, total, symbol(instResult)]   // a symbol map entry read as a KItem (CASTS1)
                    | instResultBy(Inst, KoreSort)   [function, total, symbol(instResultBy)]
  syntax EvRes ::= mintParamAt(Ctx, Map, KorePattern, EvArgs) [function, total, symbol(mintParamAt)]
                 | mintParamBy(KorePattern, EvRes)            [function, total, symbol(mintParamBy)]
  syntax Bool ::= roundOne(Facts, KoreSymbolId, KoreSorts, KorePatterns) [function, total, symbol(roundOne)]
                | roundInput(WidthRd, DvLit) [function, total, symbol(roundInput)]
  syntax Bool ::= declUnruled(Map, KItem, KoreSorts)                 [function, total, symbol(declUnruled)]    // attributes, F's declaration, its sort arguments
                | instUnruled(Map, Inst, KoreSorts, KoreSort)        [function, total, symbol(instUnruled)]
                | placesUnruled(Map, KoreSorts)                      [function, total, symbol(placesUnruled)]
                | paramUnruled(Map, KoreSort)                        [function, total, symbol(paramUnruled)]   // X of a place SortMInt{X}

  // ---------------------------------------------------------------- PARAM2: LIST's MInt variants at an instance
  syntax Bool ::= listMIntParamApp(Map, Map, KorePattern)                       [function, total, symbol(listMIntParamApp)]
                | listMIntParamHook(String)                                     [function, total, symbol(listMIntParamHook)]
                | listMIntParamDecl(Map, Map, String, KItem, KoreSorts)       [function, total, symbol(listMIntParamDecl)]
                | listMIntParamInst(Map, Map, String, Inst, KoreSorts, KoreSort) [function, total, symbol(listMIntParamInst)]
  syntax EvRes ::= listMIntParamAt(String, Ctx, Map, List, Map, KoreSymbolId, KoreSorts, KorePatterns) [function, total, symbol(listMIntParamAt)]

  // ---------------------------------------------------------------- PARAM5, PARAM6: a MINT hook at an instance of no width
  syntax KItem ::= "mintLitsKey" [symbol(mintLitsKey)]
  syntax Map ::= writtenCensus(Map, List)   [function, total, symbol(writtenCensus)]   // the attributes, the scope's sentences
               | mintLitsAt(Map)            [function, total, symbol(mintLitsAt)]      // the census so far
  syntax Set ::= mintLits(Map)                [function, total, symbol(mintLits)]      // each X with an MInt \dv at SortMInt{X}
  syntax WidthRd ::= litWidthAt(Map, KoreSort)         [function, total, symbol(litWidthAt)]     // the width the literals at SortMInt{X} write
                   | widthOr(KItem, WidthRd)           [function, total, symbol(widthOr)]        // the entry, its default
                   | litWidthJoin(WidthRd, WidthRd)    [function, total, symbol(litWidthJoin)]
                   | mintLitWidth(DvLit)               [function, total, symbol(mintLitWidth)]
  syntax Map ::= mintLitXs(Map, List)                [function, total, symbol(mintLitXs)]   // the census: each X to the width its literals write
               | mintLitsIn(Map, List, Map)          [function, total, symbol(mintLitsIn)]  // the attributes, the patterns left to read, the census so far
               | mintLitAdd(Map, KorePattern, Map)   [function, total, symbol(mintLitAdd)]
  syntax Bool ::= noWidthX(Map, KoreSort)   [function, total, symbol(noWidthX)]
  syntax Bool ::= noWidthApp(Map, Map, KorePattern)                   [function, total, symbol(noWidthApp)]
                | noWidthHook(String)                                 [function, total, symbol(noWidthHook)]
                | t823Hook(String)                                    [function, total, symbol(t823Hook)]
                | noWidthDecl(Map, Map, String, KItem, KoreSorts)   [function, total, symbol(noWidthDecl)]
                | noWidthInst(Map, Map, String, Inst, KoreSorts, KoreSort) [function, total, symbol(noWidthInst)]
                | noWidthTest(Map, Map, String, SymDecl)              [function, total, symbol(noWidthTest)]
                | noWidthPlaces(Map, KoreSorts)                       [function, total, symbol(noWidthPlaces)]
  syntax HookSig ::= noWidthSig(String)      [function, total, symbol(noWidthSig)]
                   | noWidthSigOf(HookSig)   [function, total, symbol(noWidthSigOf)]
  syntax Bool ::= noWidthFn(Map, KorePattern) [function, total, symbol(noWidthFn)]
  syntax EvRes ::= noWidthAt(Ctx, Map, KorePattern, EvArgs)     [function, total, symbol(noWidthAt)]
                 | noWidthBy(Bool, String, KoreSort, Bool, Why) [function, total, symbol(noWidthBy)]
  syntax HVal ::= noWidthValue(String, Bool) [function, total, symbol(noWidthValue)]
                | noWidthOne(String)         [function, total, symbol(noWidthOne)]
  syntax Inst  ::= inst(KoreSymbolId, KoreSorts) [symbol(inst)]
  syntax KItem ::= schemaKey(KoreSymbolId) [symbol(schemaKey)]
  syntax Facts ::= factInst(Facts, KorePattern) [function, total, symbol(factInst)]
  syntax DPair ::= groundApart(KorePattern, KorePattern) [symbol(groundApart)]
                 | writtenComm(KoreSymbolId) [symbol(writtenComm)]
                 | singletonSort(KoreSort) [symbol(singletonSort)]
                 | leftImage(KoreSymbolId, KoreSymbolId, KoreSorts) [symbol(leftImage)]
  syntax Set ::= groundExclusion(Facts, List) [function, total, symbol(groundExclusion)]
  syntax Bool ::= reversal(KoreSymbolId, KorePatterns, KorePattern) [function, total, symbol(reversal)]
  syntax Map  ::= schemaAt(Map, KoreSymbolId, KoreSorts) [function, total, symbol(schemaAt)]
  syntax List ::= schemasOf(Map, KoreSymbolId)           [function, total, symbol(schemasOf)]
  syntax Bool ::= sortsHoldVar(KoreSorts)             [function, total, symbol(sortsHoldVar)]
                | instHeld(Set, Map, KoreSymbolId, KoreSorts)  [function, total, symbol(instHeld)]
                | instSchemaIn(List, KoreSorts)                [function, total, symbol(instSchemaIn)]
  syntax Bool ::= injAt(Facts, KoreSymbolId, KoreSorts) [function, total, symbol(injAt)]
                | injIs(Facts, KoreSymbolId)            [function, total, symbol(injIs)]
  syntax SubItem ::= oneInj(KoreSymbolId)          [symbol(oneInj)]
                   | injValued(KoreSort, KoreSort) [symbol(injValued)]
  syntax List ::= injSyms(Map, List)                           [function, total, symbol(injSyms)]
                | valuedPairs(KoreSymbolId, List, Set)         [function, total, symbol(valuedPairs)]   // F, the written pairs, facts
  syntax Set  ::= injItems(Map, Map, List, Set, List)          [function, total, symbol(injItems)]   // symbols, attributes, the injection symbols, facts, the written pairs
                | valClosure(List)                             [function, total, symbol(valClosure)]   // the valued pairs
                | valCones(Map, List)                          [function, total, symbol(valCones)]
                | valCone(Map, KoreSort, List, Set)            [function, total, symbol(valCone)]
  syntax Bool ::= injRelAt(Facts, KoreSymbolId, KoreSorts)   [function, total, symbol(injRelAt)]    // F the one injection, at a pair of the relation
                | injValAt(Facts, KoreSymbolId, KoreSorts)   [function, total, symbol(injValAt)]    // F the one injection, at a pair of one value
                | injLink(Facts, KoreSymbolId, KoreSorts)    [function, total, symbol(injLink)]     // a link of a chain: written, or of the relation
  syntax Bool ::= injLinkAt(Facts, Bool) [function, total, symbol(injLinkAt)]   // facts, injAt
  syntax Bool ::= injPairWritten(Facts, KoreSorts) [function, total, symbol(injPairWritten)]
  syntax Why ::= injUnread(Facts, KoreSymbolId) [function, total, symbol(injUnread)]
  syntax Why ::= oneWayAt(Facts, KoreSymbolId, KoreSorts)                   [function, total, symbol(oneWayAt)]
               | oneValueAt(Facts, KoreSymbolId, KoreSorts)                 [function, total, symbol(oneValueAt)]
               | headValueAt(Facts, KoreSymbolId, KoreSorts, KorePatterns)  [function, total, symbol(headValueAt)]
               | someAt(KoreSorts, Bool, Facts, KoreSymbolId, KorePatterns) [function, total, symbol(someAt)]
  syntax Why ::= unreadAt(Bool) [function, total, symbol(unreadAt)]
  syntax Bool ::= printInst(Facts, KoreSymbolId) [function, total, symbol(printInst)]
  syntax Why ::= printHeadAt(Facts, KoreSymbolId, KoreSorts, KorePatterns) [function, total, symbol(printHeadAt)]
  syntax Match ::= matchOther(Facts, KorePattern, KorePattern) [function, total, symbol(matchOther)]
  syntax Match ::= injInjBy(Bool) [function, total, symbol(injInjBy)]
                 | injInjAt(Facts, Bool)    [function, total, symbol(injInjAt)]    // facts, injInjApart
                 | injInjSym(MaybeSym)      [function, total, symbol(injInjSym)]   // the text's sortInjection{}() symbols
  syntax Bool  ::= injInjApart(Facts, KoreSymbolId, KoreSort, KoreSort, KoreSort) [function, total, symbol(injInjApart)]   // facts, inj, S1, S2, S
  syntax Bool ::= injCtorLower(Facts, KoreSymbolId, KoreSort, KorePattern, KoreSort, KorePattern, KoreSort) [function, total, symbol(injCtorLower)]   // facts, inj, S1, its argument, S2, its argument, S
                | ctorOutside(Facts, KorePattern, KoreSort, KoreSort)                                     [function, total, symbol(ctorOutside)]    // facts, a side's argument, its sort, the other side's
  syntax EvRes ::= evParam(Ctx, Map, List, Map, KorePattern) [function, total, symbol(evParam)]
                 | injVals(Facts, KorePattern, EvRes)        [function, total, symbol(injVals)]
  syntax Facts ::= injCxFacts(Ctx) [function, total, symbol(injCxFacts)]
  syntax List ::= injAll(Facts, KorePattern, List) [function, total, symbol(injAll)]
  syntax KorePattern ::= injOne(Facts, KorePattern, KorePattern) [function, total, symbol(injOne)]
  syntax KorePattern ::= injWrap(KorePattern, KorePattern) [function, total, symbol(injWrap)]

  // ---------------------------------------------------------------- SUBSTSLICE: SUBSTITUTION.substOne and substMany at an instance
  syntax Bool ::= kvarText(String)  [function, total, symbol(kvarText)]
                | kvarChars(String) [function, total, symbol(kvarChars)]
  syntax DvLit ::= kvarLit(DecLit) [function, total, symbol(kvarLit)]
  syntax Bool ::= substApp(Map, Map, KorePattern)                         [function, total, symbol(substApp)]
                | substSigOf(Map, Map, String, KItem, KoreSorts)        [function, total, symbol(substSigOf)]
                | substInst(Map, Map, String, Inst, KoreSorts, KoreSort)  [function, total, symbol(substInst)]
                | substSortsOk(Map, Map, String, KoreSorts, KoreSort)     [function, total, symbol(substSortsOk)]
  syntax SRes ::= sOk(KorePattern)   [symbol(sOk)]
                | sOks(KorePatterns) [symbol(sOks)]
                | "sCapture"         [symbol(sCapture)]   // t476 (3): a capture prevented
                | "sUncov"           [symbol(sUncov)]     // t476 (7): an argument the description does not cover
                | sUnread(String)    [symbol(sUnread)]
                | sStop(EvRes)       [symbol(sStop)]      // the map argument's own answer (dec)
  syntax Int ::= sRank(SRes) [function, total, symbol(sRank)]
  syntax SRes ::= sWorse(SRes, SRes) [function, total, symbol(sWorse)]
                | sCons(SRes, SRes)  [function, total, symbol(sCons)]
                | swWrap(KoreSymbolId, KoreSorts, SRes) [function, total, symbol(swWrap)]
  syntax EvRes ::= substAt(Ctx, Map, KorePattern, EvArgs)    [function, total, symbol(substAt)]
                 | substBy(KorePattern, Bool, String, SRes) [function, total, symbol(substBy)]
  syntax EvRes ::= substMarked(List, EvRes) [function, total, symbol(substMarked)]
  syntax Why ::= substHead(Why, Facts, KoreSymbolId, KorePatterns) [function, total, symbol(substHead)]
  syntax Dec ::= mapPairs(Facts, KorePattern)                [function, total, symbol(mapPairs)]
               | mapPairsBy(Facts, CollRole, KorePatterns)    [function, total, symbol(mapPairsBy)]
               | pairsJoin(Dec, Dec)                          [function, total, symbol(pairsJoin)]
  syntax SRes ::= substVal(Facts, String, KorePatterns)                    [function, total, symbol(substVal)]
                | substOneBy(Facts, KorePattern, KorePattern, KorePattern) [function, total, symbol(substOneBy)]
                | substKV(Facts, KorePattern, KvOf, KorePattern)          [function, total, symbol(substKV)]
                | substMap(Facts, KorePattern, Dec)                       [function, total, symbol(substMap)]
                | substPairs(Facts, KorePattern, List, Map, SRes)         [function, total, symbol(substPairs)]
                | substPair(Facts, KorePattern, KvOf, KorePattern, List, Map, SRes) [function, total, symbol(substPair)]
  syntax KvOf ::= kvIs(KorePattern) [symbol(kvIs)]
                | "kvNone"          [symbol(kvNone)]
                | kvBad(String)     [symbol(kvBad)]
  syntax Bool ::= kvarSort(Facts, KoreSort)   [function, total, symbol(kvarSort)]
                | kvarInj(Facts, KorePattern) [function, total, symbol(kvarInj)]
  syntax KvOf ::= kvarOf(Facts, KorePattern)                       [function, total, symbol(kvarOf)]
                | kvarOfBy(Facts, Bool, KorePattern)               [function, total, symbol(kvarOfBy)]
                | kvKey(Facts, KoreSort, KoreString)               [function, total, symbol(kvKey)]
                | kvKeyBy(KoreSort, DvLit)                         [function, total, symbol(kvKeyBy)]
                | kvBinding(Bool, Facts, KoreSort, KoreString)     [function, total, symbol(kvBinding)]   // whether K is a KVar sort, the facts, a binder's first \dv{K}(L)
                | kvApart(Facts, List, List, KorePattern)          [function, total, symbol(kvApart)]      // the KVar sorts, the injection symbols, the value
                | kvApartAll(Facts, List, KoreSymbolId, KorePattern) [function, total, symbol(kvApartAll)]
                | kvApartBy(Match, Facts, List, KoreSymbolId, KorePattern) [function, total, symbol(kvApartBy)]
  syntax List ::= kvarSorts(Map, List) [function, total, symbol(kvarSorts)]
  syntax SKind ::= "skInjVar" [symbol(skInjVar)]   // inj{K, S}(\dv{K}(L)), K a KVar sort
                 | "skInj"    [symbol(skInj)]      // another injection
                 | "skCtor"   [symbol(skCtor)]
                 | "skBinder" [symbol(skBinder)]   // a constructor declared with binder{}()
                 | "skOther"  [symbol(skOther)]
  syntax SKind ::= skindOf(Facts, KorePattern)                                [function, total, symbol(skindOf)]
                 | skindInj(Bool, Facts, KoreSymbolId, KoreSorts, KorePatterns) [function, total, symbol(skindInj)]
                 | skindCtor(Bool, Facts, KoreSymbolId)                         [function, total, symbol(skindCtor)]
                 | skindRel(Bool, Facts, KoreSymbolId, KoreSorts, KorePatterns) [function, total, symbol(skindRel)]
  syntax Bool ::= injOnRel(Facts, KoreSorts)                                    [function, total, symbol(injOnRel)]
  syntax SRes ::= sw(Facts, Map, Set, KorePattern)                          [function, total, symbol(sw)]
                | swAll(Facts, Map, Set, KorePatterns)                      [function, total, symbol(swAll)]
                | swHead(Facts, Map, Set, SKind, KorePattern)               [function, total, symbol(swHead)]
                | swVar(Facts, Map, Set, KoreSort, KvOf, KorePattern)       [function, total, symbol(swVar)]
                | swPut(Facts, Set, KoreSort, KorePattern)                  [function, total, symbol(swPut)]
                | swCap(FvRes, Set, SRes)                                   [function, total, symbol(swCap)]
                | swBind(Facts, Map, Set, KoreSymbolId, KorePattern, KvOf, KorePatterns) [function, total, symbol(swBind)]
                | swRest(Facts, Map, Set, KorePattern, KorePatterns)       [function, total, symbol(swRest)]
                | place(Facts, KoreSort, KorePattern)                       [function, total, symbol(place)]
                | placeBy(Facts, KoreSymbolId, KoreSort, KoreSort, KorePattern) [function, total, symbol(placeBy)]
                | swDv(Bool, Facts, Map, Set, KoreSort, KoreString)         [function, total, symbol(swDv)]
  syntax FvRes ::= fvs(Set)       [symbol(fvs)]
                 | fvBad(String)  [symbol(fvBad)]
  syntax FvRes ::= fvOf(Facts, KorePattern)          [function, total, symbol(fvOf)]
                 | fvHead(Facts, SKind, KorePattern) [function, total, symbol(fvHead)]
                 | fvAll(Facts, KorePatterns)        [function, total, symbol(fvAll)]
                 | fvUnion(FvRes, FvRes)             [function, total, symbol(fvUnion)]
                 | fvKey(KvOf)                       [function, total, symbol(fvKey)]
                 | fvBind(KvOf, FvRes)               [function, total, symbol(fvBind)]
                 | fvRest(Facts, KvOf, KorePatterns) [function, total, symbol(fvRest)]
                 | fvDv(Bool, Facts, KoreSort, KoreString) [function, total, symbol(fvDv)]

  // ---------------------------------------------------------------- TOKENSLICE: hookless tokens and the token hooks
  syntax Bool ::= tokenSort(Map, KoreSort)          [function, total, symbol(tokenSort)]
                | tokAttrs(List, Bool, Bool)        [function, total, symbol(tokAttrs)]   // the attributes, hasDomainValues seen, a hook seen
                | sigSort(Map, KoreSort, String)    [function, total, symbol(sigSort)]    // a signature's sort at its row's domain
  syntax String ::= tokenDomain() [function, total, symbol(tokenDomain)]
  syntax String ::= tokenOrHooked()           [function, total, symbol(tokenOrHooked)]
                  | tokHookOf(Map, KoreSort)  [function, total, symbol(tokHookOf)]   // the sort's domain where it is one string2token reads, else ""
  syntax String ::= tokenOrInt() [function, total, symbol(tokenOrInt)]
  syntax DvLit ::= dvLitTok(Bool, Bool, String)  [symbol(dvLitTok)]                     // one element stated, apart stated, the decoded text
                 | tokLit(Bool, Bool, DecLit)    [function, total, symbol(tokLit)]
  syntax Bool ::= bareSort(Map, KoreSort)    [function, total, symbol(bareSort)]
                | bareAt(KItem)              [function, total, symbol(bareAt)]      // the sort's attribute entry
                | bareAttrs(List, Bool)      [function, total, symbol(bareAttrs)]   // the attributes, hasDomainValues or a hook seen
  syntax Match ::= tokMatch(Bool, Bool) [function, total, symbol(tokMatch)]   // one decoded string, apart stated by both
  syntax HVal ::= hTok(String) [symbol(hTok)]
  syntax TokCount ::= "tcOne"    [symbol(tcOne)]
                    | "tcAtMost" [symbol(tcAtMost)]
                    | "tcFree"   [symbol(tcFree)]
                    | tokCount(Bool, Bool) [function, total, symbol(tokCount)]   // the one value stated, function{}() carried
  syntax HArgs ::= hargsTok(String, String, TokCount)        [symbol(hargsTok)]   // the domain, the string, the value count stated
                 | tokArgs(String, TokCount, String, HArgs)  [function, total, symbol(tokArgs)]   // the result's domain, the value count stated, the hook, its arguments read
  syntax String ::= tokDomOf(Map, Map, KoreSymbolId)     [function, total, symbol(tokDomOf)]   // tokHookOf at the symbol's result sort
                  | tokDomDecl(Map, KItem)               [function, total, symbol(tokDomDecl)]   // attributes, the symbol's entry
  syntax HVal ::= tokValue(String, String, TokCount) [function, total, symbol(tokValue)]   // the domain, the text, the value count stated
                | tokInt(IntLit, TokCount)           [function, total, symbol(tokInt)]
                | tokOff(TokCount)                   [function, total, symbol(tokOff)]     // T no literal of the sort; the value count stated
                | "hTokOff"                      [symbol(hTokOff)]                     // T no literal of the sort, the one value stated
  syntax EvRes ::= tokEv(KoreSort, HVal)         [function, total, symbol(tokEv)]      // the result sort, tokValue's value
  syntax HArgs ::= "hargsTokUnn"                       [symbol(hargsTokUnn)]    // a token hook's one value, unnamed
                 | hargsTokTrip(SymDecl, KorePattern)  [symbol(hargsTokTrip)]   // s2t at t2s(X): t2s's declaration, X
                 | tokS2t(Facts, KorePattern, Bool)    [function, total, symbol(tokS2t)]   // s2t's argument, whether it is unnamed
                 | tokTrip(SymDecl, KorePattern)       [function, total, symbol(tokTrip)]
                 | tokTripDecl(KItem, KorePattern)     [function, total, symbol(tokTripDecl)]   // tokTrip's, at t2s's entry
  syntax Bool ::= tokArgIs(SymDecl, KoreSort)          [function, total, symbol(tokArgIs)]   // t2s's one argument sort is R

  // ================================================================ 18. the subsort relation closed; an injection apart from a constructor
  syntax SubPair ::= subPair(KoreSort, KoreSort)   [symbol(subPair)]     // a written pair A < B
  syntax SubItem ::= subBelow(KoreSort, KoreSort)  [symbol(subBelow)]    // A < B in the closed relation
                   | overloadNamed(KoreSymbolId)   [symbol(overloadNamed)]
                   | ovlLink(KoreSymbolId, KoreSymbolId) [symbol(ovlLink)]
  syntax Ctx   ::= convCtx(Ctx, List)              [function, total, symbol(convCtx)]     // the axioms of the scope, Held items
  syntax Facts ::= convFacts(Facts, List)          [function, total, symbol(convFacts)]
  syntax Ctx ::= keqCx(Ctx) [function, total, symbol(keqCx)]
  syntax KItem ::= "subPairsKey" [symbol(subPairsKey)]
  syntax KItem ::= "injCountKey" [symbol(injCountKey)]
  syntax Facts ::= convWith(Facts, List, Set, List) [function, total, symbol(convWith)]

  // ---- schematic pairs: where a missing item is no answer (NAMING2, review V01)
  syntax SubItem ::= schemaAbove(KoreSort) [symbol(schemaAbove)]   // S at or above a schematic pair's ground upper sort
                   | "schemaOpen"          [symbol(schemaOpen)]    // a schematic pair's upper sort holds a variable
                   | "schemaAny"           [symbol(schemaAny)]     // some written pair is schematic (NAMING3)
  syntax Set  ::= schemaItems(Map, List)   [function, total, symbol(schemaItems)]   // each sort's written supersorts, the written pairs
                | schemaUpAt(Map, KoreSort) [function, total, symbol(schemaUpAt)]   // .., a schematic pair's upper sort
                | schemaAboves(List)       [function, total, symbol(schemaAboves)]
  syntax Bool ::= subOpen(Set, KoreSort)   [function, total, symbol(subOpen)]

  // ---- one reader of the relation up to instances (NAMING3, review R7A-02, R7A-03)
  syntax SubAns ::= "subYes"   [symbol(subYes)]
                  | "subNo"    [symbol(subNo)]
                  | "subMaybe" [symbol(subMaybe)]
                  | subAsk(Set, KoreSort, KoreSort) [function, total, symbol(subAsk)]   // the closure's items, A, B
  syntax Bool ::= subMay(Set, KoreSort, KoreSort)   [function, total, symbol(subMay)]
  syntax SubAns ::= subAskBy(Bool, Set, KoreSort, KoreSort) [function, total, symbol(subAskBy)]   // the item held, ..
                  | subAskOff(Bool)                       [function, total, symbol(subAskOff)]   // open at B, or A not ground
  syntax Bool ::= subKnown(Set, List, KoreSort, KoreSort) [function, total, symbol(subKnown)]
                | subKnownBy(SubAns, List, KoreSort, KoreSort) [function, total, symbol(subKnownBy)]
                | subInstance(List, KoreSorts) [function, total, symbol(subInstance)]
  syntax Bool ::= subNone(Set, KoreSort) [function, total, symbol(subNone)]

  // ---- a cell below its collection (T260)
  syntax Set ::= t260Items(Map, Map, List)               [function, total, symbol(t260Items)]    // symbols, attributes, the written pairs
  syntax SubItem ::= sortHasBelow(KoreSort) [symbol(sortHasBelow)]
                   | sortHasAbove(KoreSort) [symbol(sortHasAbove)]
  syntax Set ::= belowItems(List) [function, total, symbol(belowItems)]
  syntax SubItem ::= commonBelow(KoreSort, KoreSort) [symbol(commonBelow)]
  syntax Set  ::= meetItems(Map, List)            [function, total, symbol(meetItems)]   // each sort's written supersorts, the written pairs
                | meetsAt(Map, List)              [function, total, symbol(meetsAt)]
                | meetPairs(List, List)           [function, total, symbol(meetPairs)]
                | meetOne(KoreSort, List)         [function, total, symbol(meetOne)]
  syntax List ::= coneList(Map, List, Set)        [function, total, symbol(coneList)]   // .., to visit, seen
  syntax List ::= subPairs(List)    [function, total, symbol(subPairs)]
                | subPairsIn(List)  [function, total, symbol(subPairsIn)]   // an axiom's attributes
                | heldAttrs(Held)   [function, total, symbol(heldAttrs)]
  syntax Map  ::= supersOf(List, Map)      [function, total, symbol(supersOf)]
  syntax List ::= supersAt(Map, KoreSort)  [function, total, symbol(supersAt)]
  syntax Set  ::= subClosure(Map, List)                    [function, total, symbol(subClosure)]   // each sort's written supersorts, the written pairs
                | subCones(Map, List)                      [function, total, symbol(subCones)]   // .., the sorts with a written supersort
                | coneFrom(Map, KoreSort, List, Set)       [function, total, symbol(coneFrom)]   // .., the sort, to visit, seen
  syntax List ::= pairLows(List, Set)                      [function, total, symbol(pairLows)]   // the written pairs, the lower sorts met
  syntax Set ::= overloadsOf(List)           [function, total, symbol(overloadsOf)]
               | overloadsIn(List)            [function, total, symbol(overloadsIn)]
               | overloadArgs(KorePatterns)   [function, total, symbol(overloadArgs)]
               | overloadNext(KoreSymbolId, KorePatterns) [function, total, symbol(overloadNext)]
  syntax Check ::= ovlArgCheck(List)           [function, total, symbol(ovlArgCheck)]   // the scope's sentences, a List of KoreSentence (its axioms read)
                 | ovlArgAttrs(List)           [function, total, symbol(ovlArgAttrs)]   // an axiom's attributes, a List of KoreApp
                 | ovlArgForms(KorePatterns)   [function, total, symbol(ovlArgForms)]   // a symbol-overload{}() attribute's arguments
  syntax String ::= ticketOvlArgUnread() [function, total, symbol(ticketOvlArgUnread)]
  syntax Why  ::= apartAt(Facts, KoreSymbolId, KoreSorts, KoreSymbolId, KoreSorts) [function, total, symbol(apartAt)]
                | apartInjBy(Facts, KoreSymbolId, KoreSymbolId, Bool)     [function, total, symbol(apartInjBy)]   // facts, F, G, injCtorApart either way
                | apartInjSym(Facts, KoreSymbolId, KoreSymbolId, MaybeSym) [function, total, symbol(apartInjSym)]  // .., the text's sortInjection{}() symbols
  syntax Bool ::= injCtorApart(Facts, KoreSymbolId, KoreSorts, KoreSymbolId, KoreSorts) [function, total, symbol(injCtorApart)]
                | t401Selected(Map, Map, Set, KoreSymbolId, KoreSort) [function, total, symbol(t401Selected)]   // symbols, attributes, facts, c, S
                | t401Decl(KItem, KoreSort)                         [function, total, symbol(t401Decl)]
                | t401Excluded(Map, Set, KoreSymbolId)                [function, total, symbol(t401Excluded)]
                | t401SelectedBy(Bool, Map, Set, KoreSymbolId)        [function, total, symbol(t401SelectedBy)]   // t401Decl's value, attributes, facts, c
  syntax Bool ::= injCtorStrict(Bool, Set, KoreSort, KoreSort) [function, total, symbol(injCtorStrict)]   // the written test, the closure's items, S, S'
endmodule
