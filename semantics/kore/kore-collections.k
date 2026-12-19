requires "kore-decls.k"

module KORE-NATIVE-COLLECTIONS
  imports KORE-NATIVE-DECLS
  // No functions (AUDIT9, AUDIT12): the rest readings of the decided BYTES points (t178, t179, t447,
  // t450, t445, t460, t478, t459, t181) are no tickets. Each rest mutant answers rest's meaning, the
  // residual (h2Rest, hRest) or one unnamed value (hUnnamed), and is killed by value
  // (native/MUTATIONS.toml); ticketReplaceAtEnd, ticketMemsetBounds, ticketBytesNegStart,
  // ticketMemsetValue, ticketBytes2IntEmpty, ticketMemsetNegCount, ticketMemsetEmptyValue and
  // ticketPadAtLeast, which no rule and no mutant reached, are removed.

  // ================================================================ 12. collections (C1)
  //
  // native/HOOK-PLAN.md section 5 (a), (b) and (e), slice C1. A right side or the start may apply a
  // symbol that is MAP.unit, MAP.element, MAP.concat or MAP.lookup, or SET.unit, SET.element or
  // SET.concat, by its own hook attribute (hookOf), at the library's signature. A value of Map or Set
  // is the finite map or set kk:t34-collection-values rules: the pairs (items) its unit, element and
  // concatenation terms hold, whatever their order. The values these hooks have:
  //   - the unit and the element are total: the empty collection, the one pair (item);
  //   - M N is the map of the pairs of both where they have no key in common, and has no value where
  //     they have one, whether or not the values there are equal (kk:t36-map-concat); S T is the set
  //     of the items of both where they have no item in common, and has no value where they have one
  //     (nilpotent, kk:t35-set-concat-overlap);
  //   - M[K] is the value M pairs with K where K is a key of M, and has none where K is no key of M
  //     (kk:t37-map-lookup-missing).
  // The LIST hooks are read below (COLLSLICE), choice in section 12b (NDHOOKS), and since lane KKCOLLQ the
  // total MAP and SET operations of kk:t501, t455, t502, t503, t205 and t504 in section 12 (c), and
  // since lane KDCOLLQ2 SET.set2list, MAP.keys_list and MAP.values (kk:t451) in section 12b, through
  // section 12 (c)'s route (queryAt).
  //
  // The signature, kk:t405-hook-attribute [ruling.kore] (2)'s test (cSigOf, c1Sym): no sort parameter;
  // a Map or Set place is a sort with no sort parameter declared with hook{}("MAP.Map") or
  // hook{}("SET.Set") whose element{}() attribute names one symbol, declared at (SortKItem{},
  // SortKItem{}) for a Map and at (SortKItem{}) for a Set; a key, value or item place is SortKItem{}.
  // (2) names that sort itself, so it is told by the whole sort (kitemSort), a whole-value equality
  // that reads nothing inside the name (HOOK-PLAN 4 (c), G2, is whether such sorts are told by their
  // attributes instead). A cell collection's sort, whose element is declared at cell sorts, fails that
  // test; c1Sym admits the unit, element and concatenation at such a sort by kk:t405-hook-attribute
  // [ruling.kore] (5)'s reader's test instead (cellSym, below; slice C3, node COLLSLICE). (5) states
  // those three hooks alone there, so MAP.lookup and every other hook at such a sort stay at the
  // gate's ticketHook (kk:t207-hook-result-sort (7)).
  // Not H1's table: hookSig's test reads the attributes alone (sigPasses has no declarations), and a
  // collection sort's test reads its element symbol's declaration; hookValue's values are host Ints
  // and Bools, and a collection's value is an object pattern. So the table is cSigOf, here; c1Sym joins
  // h1Sym (section 9, in place), so the gate (fnTerm, rhsGate) reads C1's hooks as it reads
  // H1's, and evAppAt (section 9, in place) sends them here (hookAt) before their arguments are
  // evaluated.
  //
  // How a value is computed. A collection argument is read from its object term (dec): its unit,
  // element and concatenation symbols by their hooks, the keys, values and items evaluated as
  // innermost evaluation would evaluate them (evArgs), into a K List of the pairs (items). No host Map
  // or Set is built, and no rule matches a Map or Set pattern. Every pair of keys (items) a
  // concatenation joins is decided before it has a value (HOOK-PLAN 5 (a)), by the facts the matcher
  // reads (keyBy): match and valuesIn, so H1's literal facts (dvMatch, dvValuesWhy: two literals of
  // one value one element, of different values apart) and the written constructor facts. Two keys
  // are one key where they match and each denotes one element; they are two where they are apart;
  // otherwise the pair is undecided, and the answer is the missing fact's. A syntactic difference
  // decides nothing. Of the pairs of a concatenation: one key in common gives no value, whatever the
  // other pairs give (t36's sentence (2) holds at any rest); else an undecided pair gives its answer
  // (worse, the lesser ticket: the same whichever argument comes first); else the union. A lookup
  // finds the one key of its map that is its key (the keys of a map value are pairwise two), else
  // an undecided pair's answer, else no value.
  //
  // Where a value goes. A collection term with a value outside a lookup stands in a configuration,
  // and so in an end, which needs one order of a collection's items (HOOK-PLAN 5 (a), design item
  // D1). D1-SORT wrote that order (section 13), so since INTEG-C (a8's ruling on D1-SORT x C1) such a
  // term stands as its object term, its elements' arguments evaluated (standing, standTerm), which
  // the end writer and a fork's comparison order (section 13); before, it answered the ticket
  // unsupported:coll-value, retired then and deleted with its function once no rule produced it.
  // One with no value has none there too. A value that is no collection term (a constructor at a collection
  // sort, kk:t103-ctor-hooked-sort's question, or an unnamed value) is ticketCollArg's. A sentence of
  // the text that applies one of these symbols is kk:t193-hook-eq-user's and kk:t341-hook-eq-owise's
  // point, as for H1's hooks; since HOOKSENT it does not block the hook's value (plainHook, below). Since INTB2 these hooks are read in an
  // equation's premise and right side too, as H1's are (t405-hook-anywhere).

  rule ticketCollArg()   => "unsupported:coll-arg"

  // C1: the hooks and the sorts K's text states each at (domains.md:240-271, 721-737).
  rule cSigOf("MAP.unit")    => csig(.List, collMap)
  rule cSigOf("MAP.element") => csig(ListItem(collKItem) ListItem(collKItem), collMap)
  rule cSigOf("MAP.concat")  => csig(ListItem(collMap) ListItem(collMap), collMap)
  rule cSigOf("MAP.lookup")  => csig(ListItem(collMap) ListItem(collKItem), collKItem)
  rule cSigOf("SET.unit")    => csig(.List, collSet)
  rule cSigOf("SET.element") => csig(ListItem(collKItem), collSet)
  rule cSigOf("SET.concat")  => csig(ListItem(collSet) ListItem(collSet), collSet)
  // LIST (domains.md:930-946, 968, 978, 1039): an Int place is a sort declared with INT.Int's sort hook.
  rule cSigOf("LIST.unit")    => csig(.List, collList)
  rule cSigOf("LIST.element") => csig(ListItem(collKItem), collList)
  rule cSigOf("LIST.concat")  => csig(ListItem(collList) ListItem(collList), collList)
  rule cSigOf("LIST.get")     => csig(ListItem(collList) ListItem(collInt), collKItem)
  rule cSigOf("LIST.update")  => csig(ListItem(collList) ListItem(collInt) ListItem(collKItem), collList)
  rule cSigOf("LIST.size")    => csig(ListItem(collList), collInt)
  rule cSigOf("LIST.range")   => csig(ListItem(collList) ListItem(collInt) ListItem(collInt), collList)   // domains.md:1017
  rule cSigOf("LIST.push")    => csig(ListItem(collKItem) ListItem(collList), collList)                  // domains.md:954
  // KDLIST (section 12, LIST's remaining hooks): domains.md:969, 979, 988, 998, 1007, 1026; an MInt
  // place is a sort declared with MINT.MInt's sort hook at one parameter (collMInt).
  rule cSigOf("LIST.make")       => csig(ListItem(collInt) ListItem(collKItem), collList)
  rule cSigOf("LIST.updateAll")  => csig(ListItem(collList) ListItem(collInt) ListItem(collList), collList)
  rule cSigOf("LIST.fill")       => csig(ListItem(collList) ListItem(collInt) ListItem(collInt) ListItem(collKItem), collList)
  rule cSigOf("LIST.getMInt")    => csig(ListItem(collList) ListItem(collMInt), collKItem)
  rule cSigOf("LIST.updateMInt") => csig(ListItem(collList) ListItem(collMInt) ListItem(collKItem), collList)
  rule cSigOf("LIST.in")         => csig(ListItem(collKItem) ListItem(collList), collBool)
  // PARAM3: sizeMInt at (List) : MInt{Width} (domains.md:1040), the MInt place its result (collMInt).
  rule cSigOf("LIST.sizeMInt")   => csig(ListItem(collList), collMInt)
  // NDHOOKS (section 12b): choice at (Map) : KItem and at (Set) : KItem (domains.md:393, 804).
  rule cSigOf("MAP.choice")   => csig(ListItem(collMap), collKItem)
  rule cSigOf("SET.choice")   => csig(ListItem(collSet), collKItem)
  // KKCOLLQ (section 12 (c)): the total MAP and SET operations of kk:t501, t455, t502, t503, t205 and
  // t504 (domains.md:311-341, 383, 759-786, 1070); a Bool place is a sort declared with BOOL.Bool's sort hook.
  rule cSigOf("MAP.difference")   => csig(ListItem(collMap) ListItem(collMap), collMap)
  rule cSigOf("MAP.removeAll")    => csig(ListItem(collMap) ListItem(collSet), collMap)
  rule cSigOf("MAP.keys")         => csig(ListItem(collMap), collSet)
  rule cSigOf("MAP.inclusion")    => csig(ListItem(collMap) ListItem(collMap), collBool)
  rule cSigOf("MAP.updateAll")    => csig(ListItem(collMap) ListItem(collMap), collMap)
  rule cSigOf("SET.difference")   => csig(ListItem(collSet) ListItem(collSet), collSet)
  rule cSigOf("SET.intersection") => csig(ListItem(collSet) ListItem(collSet), collSet)
  rule cSigOf("SET.inclusion")    => csig(ListItem(collSet) ListItem(collSet), collBool)
  rule cSigOf("SET.list2set")     => csig(ListItem(collList), collSet)
  // FEED2: |Set at (Set, Set) : Set, the signature K's library declares it at (domains.md:748), its value
  // kk:t503-set-difference-intersection's (3u). Without it a right side's |Set reached the gate's hook
  // ticket (native/controls/c5720-feed1-t503-union-rule-rhs; cases/c28-set-overlap, c29-set-hooks).
  rule cSigOf("SET.union")        => csig(ListItem(collSet) ListItem(collSet), collSet)
  // MAPSET7 (section 12 (c)): the Map and Set hooks kk:c22-map-hooks and kk:c29-set-hooks rule, at the
  // signatures K's text declares them (domains.md:281, 290, 299, 357, 373, 777, 794): the key, value
  // and default places KItem, in_keys and in taking the key first.
  rule cSigOf("MAP.in_keys")         => csig(ListItem(collKItem) ListItem(collMap), collBool)
  rule cSigOf("MAP.lookupOrDefault") => csig(ListItem(collMap) ListItem(collKItem) ListItem(collKItem), collKItem)
  rule cSigOf("MAP.remove")          => csig(ListItem(collMap) ListItem(collKItem), collMap)
  rule cSigOf("MAP.size")            => csig(ListItem(collMap), collInt)
  rule cSigOf("MAP.update")          => csig(ListItem(collMap) ListItem(collKItem) ListItem(collKItem), collMap)
  rule cSigOf("SET.in")              => csig(ListItem(collKItem) ListItem(collSet), collBool)
  rule cSigOf("SET.size")            => csig(ListItem(collSet), collInt)
  // RANGEBUF2 (section 12 (d)): RANGEMAP at the library's signature (domains.md:508-559); a RangeMap
  // place is a sort declared with RANGEMAP.RangeMap's sort hook whose element is declared at
  // (SortRange{}, SortKItem{}), a Range place SortRange{} by its whole name (kk:t798 (2)).
  rule cSigOf("RANGEMAP.unit")            => csig(.List, collRMap)
  rule cSigOf("RANGEMAP.elementRng")      => csig(ListItem(collRange) ListItem(collKItem), collRMap)
  rule cSigOf("RANGEMAP.concat")          => csig(ListItem(collRMap) ListItem(collRMap), collRMap)
  rule cSigOf("RANGEMAP.in_keys")         => csig(ListItem(collKItem) ListItem(collRMap), collBool)
  rule cSigOf("RANGEMAP.lookupOrDefault") => csig(ListItem(collRMap) ListItem(collKItem) ListItem(collKItem), collKItem)
  rule cSigOf("RANGEMAP.lookup")          => csig(ListItem(collRMap) ListItem(collKItem), collKItem)
  rule cSigOf("RANGEMAP.find_range")      => csig(ListItem(collRMap) ListItem(collKItem), collRange)
  rule cSigOf("RANGEMAP.updateRng")       => csig(ListItem(collRMap) ListItem(collRange) ListItem(collKItem), collRMap)
  rule cSigOf("RANGEMAP.removeRng")       => csig(ListItem(collRMap) ListItem(collRange), collRMap)
  rule cSigOf("RANGEMAP.difference")      => csig(ListItem(collRMap) ListItem(collRMap), collRMap)   // RANGE4
  rule cSigOf("RANGEMAP.updateAll")       => csig(ListItem(collRMap) ListItem(collRMap), collRMap)
  rule cSigOf("RANGEMAP.inclusion")       => csig(ListItem(collRMap) ListItem(collRMap), collBool)
  rule cSigOf("RANGEMAP.removeAll")       => csig(ListItem(collRMap) ListItem(collSet), collRMap)
  rule cSigOf("RANGEMAP.size")            => csig(ListItem(collRMap), collInt)
  rule cSigOf("RANGEMAP.keys")            => csig(ListItem(collRMap), collSet)    // RANGE5
  rule cSigOf("RANGEMAP.keys_list")       => csig(ListItem(collRMap), collList)
  rule cSigOf("RANGEMAP.values")          => csig(ListItem(collRMap), collList)
  rule cSigOf("RANGEMAP.choice")          => csig(ListItem(collRMap), collKItem)
  // KDCOLLQ2 (section 12b): the listings of kk:t451, at (Set) : List and (Map) : List (domains.md:349, 365, 1069).
  rule cSigOf("SET.set2list")     => csig(ListItem(collSet), collList)
  rule cSigOf("MAP.keys_list")    => csig(ListItem(collMap), collList)
  rule cSigOf("MAP.values")       => csig(ListItem(collMap), collList)
  // BUFFER (section 12 (e)): the three operations at the signatures STRING-BUFFER-HOOKED declares
  // (domains.md:1973-1975); a StringBuffer place is a sort declared with BUFFER.StringBuffer's sort
  // hook (1972), a String place one declared with STRING.String's.
  rule cSigOf("BUFFER.empty")     => csig(.List, collBuf)
  rule cSigOf("BUFFER.concat")    => csig(ListItem(collBuf) ListItem(collStr), collBuf)
  rule cSigOf("BUFFER.toString")  => csig(ListItem(collBuf), collStr)
  rule cSigOf(_) => noCSig [owise]
  rule c1Hook(H) => cSigOf(H) =/=K noCSig

  // A C1 hook at t405 (2)'s signature, at a cell collection's by (5) (cellSym), or r|-> at a declared
  // signature under t207 (7)'s hook-carries (c1Decl).
  // F's hook name is read once (c1SymBy's H) and passed to every reader below it (c1Or, c1Decl,
  // cellSymBy), which each read hookOf(At, F) themselves before: hookOf is a total function of
  // (At, F), so H is the value each of those reads gave, and the reads cost a lookup of At each
  // (cost only; no value changes).
  rule c1Sym(Sy, At, F:KoreSymbolId) => c1SymBy(Sy, At, F, hookOf(At, F)) requires F in_keys(Sy)
  rule c1Sym(Sy, _, F:KoreSymbolId) => false requires notBool F in_keys(Sy)
  rule c1SymBy(Sy, At, F:KoreSymbolId, H:String) => c1Or(c1Sig(Sy, At, Sy:Map [ F ] orDefault F, cSigOf(H)), Sy, At, F, H)
  // The signature tests are joined by andThenBool (c1Sig, collSortsAre, and cellSig below), so a
  // place that fails stops the walk: each skipped operand is collSortIs, collSortsAre, cellSort or
  // cellElemAt of values. Below them the attribute and symbol maps are read only through in_keys
  // and orDefault (hookIs, attrsAt, elemPasses, instanceBy, cellElemAt, cellsIn), each rule set
  // ends in an owise or covers its constructors (collSortIs, collSortBy, elemDeclPasses,
  // cellSortBy, instanceSort, instanceAt, collCell, keyedInst, firstIs, declArgsAre; domainSort's
  // cone as litOf's comment in kore-string.k states it), and elemOf and hooksAre, which have no
  // rule for an attribute item that is no KoreApp, are never given one: the attribute map's writer
  // invariant beside idxIn. So each skipped operand is defined and not stuck, and andThenBool gives
  // the strict conjunction's value (ANDSC3's condition; cost only).
  rule c1Sig(Sy, At, sym(.KoreSortVars, As:KoreSorts, R:KoreSort, _), csig(Ds, D))
    => collSortIs(Sy, At, R, D) andThenBool collSortsAre(Sy, At, As, Ds)
  rule c1Sig(_, _, _, _) => false [owise]
  rule collSortsAre(_, _, .KoreSorts, .List) => true
  rule collSortsAre(Sy, At, `kore'Sorts`(S:KoreSort, Ss:KoreSorts), ListItem(D:CollSort) Ds)
    => collSortIs(Sy, At, S, D) andThenBool collSortsAre(Sy, At, Ss, Ds)
  rule collSortsAre(_, _, _, _) => false [owise]
  rule collSortIs(_, _, S:KoreSort, collKItem) => S ==K kitemSort()
  rule collSortIs(Sy, At, `kore'Sort'App`(N:KoreId, .KoreSorts), D) => collSortBy(hookIs(At, N, collDomain(D)), Sy, At, N, D)
    requires D =/=K collKItem andBool D =/=K collInt andBool D =/=K collBool andBool D =/=K collMInt andBool D =/=K collBuf andBool D =/=K collStr
             andBool D =/=K collRange
  rule collSortIs(_, _, S:KoreSort, collRange) => S ==K rangeSort()
  rule collSortIs(_, At, S:KoreSort, collInt) => domainSort(At, S, "INT.Int")
  rule collSortIs(_, At, S:KoreSort, collBool) => domainSort(At, S, "BOOL.Bool")
  rule collSortIs(_, At, S:KoreSort, collMInt) => domainSort(At, S, "MINT.MInt")   // MInt{W}, one parameter (domainSort)
  rule collSortIs(_, At, S:KoreSort, collBuf) => domainSort(At, S, "BUFFER.StringBuffer")   // by its sort hook, as a collection's (section 12 (e))
  rule collSortIs(_, At, S:KoreSort, collStr) => domainSort(At, S, "STRING.String")
  rule collSortIs(_, _, _, _) => false [owise]
  rule collSortBy(true, Sy, At, N:KoreId, D) => elemPasses(Sy, elemOf(attrsAt(At, N), noElem), D) requires N in_keys(At)
  rule collSortBy(_, _, _, _, _) => false [owise]
  rule elemPasses(Sy, elemIs(E:KoreSymbolId), D) => elemDeclPasses(Sy:Map [ E ] orDefault E, D) requires E in_keys(Sy)
  rule elemPasses(_, _, _) => false [owise]
  rule elemDeclPasses(sym(_, As:KoreSorts, _, _), collMap) => As ==K `kore'Sorts`(kitemSort(), `kore'Sorts`(kitemSort(), .KoreSorts))
  rule elemDeclPasses(sym(_, As:KoreSorts, _, _), collSet) => As ==K `kore'Sorts`(kitemSort(), .KoreSorts)
  rule elemDeclPasses(sym(_, As:KoreSorts, _, _), collList) => As ==K `kore'Sorts`(kitemSort(), .KoreSorts)
  rule elemDeclPasses(sym(_, As:KoreSorts, _, _), collRMap) => As ==K `kore'Sorts`(rangeSort(), `kore'Sorts`(kitemSort(), .KoreSorts))
  rule elemDeclPasses(_, _) => false [owise]
  rule collDomain(collMap)   => "MAP.Map"
  rule collDomain(collSet)   => "SET.Set"
  rule collDomain(collList)  => "LIST.List"
  rule collDomain(collInt)   => "INT.Int"
  rule collDomain(collBool)  => "BOOL.Bool"
  rule collDomain(collMInt)  => "MINT.MInt"
  rule collDomain(collKItem) => ""
  rule collDomain(collRMap)  => "RANGEMAP.RangeMap"
  rule collDomain(collRange) => ""
  rule collDomain(collBuf)   => "BUFFER.StringBuffer"
  rule collDomain(collStr)   => "STRING.String"
  // The sort t405 [ruling.kore] (2) names at a collection's elements.
  rule kitemSort() => `kore'Sort'App`(#token("SortKItem", "KoreId"), .KoreSorts)
  // The sort K's library declares Range at, read by its whole KORE name (kk:t798-hookless-library-sort-recognition (2)).
  rule rangeSort() => `kore'Sort'App`(#token("SortRange", "KoreId"), .KoreSorts)

  // A cell collection's unit, element and concatenation (slice C3, node COLLSLICE). By
  // kk:t405-hook-attribute [ruling.kore] (5), a sort S declared with hook{}("SET.Set"),
  // hook{}("MAP.Map") or hook{}("LIST.List") is a cell collection's sort when (a) S is the argument
  // sort of a symbol declared with cell{}() and (b) the symbol S's element{}() attribute names is
  // declared at (C) for SET.Set and LIST.List, at (K, C) for MAP.Map, C the result sort of a symbol
  // declared with cell{}() and K that symbol's first argument sort: instanceSort (section 3,
  // "errata"), over the cell declarations in scope (cellsIn). It reads declarations and attributes
  // alone, never a name. (5)'s convention is stated at a SET or MAP collection's sort only; at a List
  // collection's what the LIST hooks state is kk:t207-hook-result-sort (6)'s point, so cellSym admits
  // no collList and cellSort is asked of collSet and collMap alone. At a SET or MAP such S, (5) states
  // the symbols at S hooked with the unit, element and concatenation hooks of S's own domain: the
  // unit at () : S, the concatenation at (S, S) : S, and the element at S's element's own places,
  // (C) or (K, C), where (2)'s test has SortKItem{}. One predicate, cellSort, read once per symbol,
  // stands for both of (2)'s sites (elemDeclPasses's element at SortKItem{}, collSortIs's collKItem
  // places). A symbol of the other domain's hook, MAP.lookup, or one at another signature fails
  // here: kk:t207-hook-result-sort (7)'s point, which stays at the gate's ticketHook. cellSym is read
  // only where (2)'s test fails (c1Or), so no library collection is read through it.
  rule c1Or(true, _, _, _, _) => true
  rule c1Or(false, Sy, At, F:KoreSymbolId, H:String) => c1Decl(cellSymBy(Sy, At, F, H), Sy, At, F, H)   // H = hookOf(At, F) (c1SymBy)
  // RANGEMAP.elementRng at a declared signature K's text does not state (lane C2186, control c2186).
  // kk:t405-hook-attribute [ruling.kore] (2)'s test fails at a symbol F hooked RANGEMAP.elementRng
  // declared at (SortRange{}, V) : R with V not SortKItem{}, R a sort declared with
  // hook{}("RANGEMAP.RangeMap") whose element{}() attribute names F itself: K's text states r|-> at
  // (Range, KItem) : RangeMap only (domains.md:525), so the signature is kk:t207-hook-result-sort
  // (7)'s ((2) of its [ruling.kore], "a symbol of the text's own declared with hook{}("H") at sorts at
  // which K's text does not state H"). Under the registry's decided hook-carries (row
  // hook-at-declared-sort; a8's ruling of 2026-11-30 that it governs at such a signature) the symbol
  // is the library operation at its declared signature, its arguments and result taken at the
  // declared sorts: F(r, v) is r|-> at the range r and the KItem v is, where v, an element of V, is
  // one (V below SortKItem{} in the closed subsort relation, rmValAt below, read where the facts are
  // at hand: rmDecHead, rmShown); its value is a range map, an element of R by R's sort hook (the
  // row's scope note at (7), a library value outside the declared result sort, is not met). So F is
  // read here as RANGEMAP.elementRng is at (2)'s signature: section 12 (d) computes its range map by
  // kk:t469-rangemap-element-choice-writings (1) (rmRange), the one range map it names stands
  // (rmStand), and two such terms are compared by [t469-element-proper-range-one-way], their
  // arguments compared at the declared sorts. That comparison is the injection's: two elements of V
  // are one KItem exactly where they are one element of V only through the injection
  // kk:t399-inj-coherence-convention (3) is about, so the reading is taken only where the text
  // declares exactly one sortInjection{}() symbol (injSymIn); where it declares two or more, which
  // injection takes V into KItem is kk:t841-several-sort-injections (4)'s unstated point, and F
  // keeps the gate's ticket, as section 12 (d)'s key reader holds there (rmKeyIntAt). No other
  // RANGEMAP hook at R is read through this rule (R fails (2)'s test for them, and they stay at the
  // gate's ticket, unsupported:hook-declared-sort-unread's work beyond r|->). Removing this rule sends F back to
  // the gate's ticket (a support removal).
  rule c1Decl(true, _, _, _, _) => true
  rule c1Decl(false, Sy, At, F:KoreSymbolId, H:String) => declElemRng(H ==String "RANGEMAP.elementRng", Sy, At, F)   // H = hookOf(At, F) (c1SymBy)
  rule declElemRng(false, _, _, _) => false
  rule [t207-hook-at-declared-sort-element-range]: declElemRng(true, Sy, At, F:KoreSymbolId)
    => declElemSig(At, F, Sy:Map [ F ] orDefault F) andBool oneInjSym(injSymIn(At, symIds(At)))
    requires F in_keys(Sy)
  rule declElemRng(true, _, _, _) => false [owise]
  rule declElemSig(At, F:KoreSymbolId, sym(.KoreSortVars, `kore'Sorts`(G:KoreSort, `kore'Sorts`(V:KoreSort, .KoreSorts)), `kore'Sort'App`(N:KoreId, .KoreSorts), _))
    => G ==K rangeSort() andBool V =/=K kitemSort() andBool hookIs(At, N, "RANGEMAP.RangeMap")
       andBool elemOf(attrsAt(At, N), noElem) ==K elemIs(F)
    requires N in_keys(At)
  rule declElemSig(_, _, _) => false [owise]
  rule oneInjSym(someSym(_:KoreSymbolId)) => true
  rule oneInjSym(_) => false [owise]
  // F's hook name H and its kind K are each read once and passed on (cellSymBy, cellSymKind); the
  // rule read hookOf(At, F) four times and collKindOf three, total functions of (At, F), so each
  // read gave H and K (cost only; no value changes).
  rule cellSym(Sy, At, F:KoreSymbolId) => cellSymBy(Sy, At, F, hookOf(At, F))
  rule cellSymBy(Sy, At, F:KoreSymbolId, H:String) => cellSymKind(Sy, At, F, H, collKindOf(H))
  rule cellSymKind(Sy, At, F:KoreSymbolId, H:String, K:CollSort)
    => cellSig(Sy, At, Sy:Map [ F ] orDefault F, collRole(K, H), K)
    requires F in_keys(Sy) andBool K =/=K collList   // a List cell collection: t207's point, not (5)'s
  rule cellSymKind(_, _, _, _, _) => false [owise]
  rule cellSig(Sy, At, sym(.KoreSortVars, .KoreSorts, S:KoreSort, _), roleUnit, K) => cellSort(Sy, At, S, K)
  rule cellSig(Sy, At, sym(.KoreSortVars, `kore'Sorts`(A:KoreSort, `kore'Sorts`(B:KoreSort, .KoreSorts)), S:KoreSort, _), roleConcat, K)
    => (A ==K S andBool B ==K S) andThenBool cellSort(Sy, At, S, K)   // andThenBool: c1Sig's comment states why
  rule cellSig(Sy, At, sym(.KoreSortVars, As:KoreSorts, `kore'Sort'App`(N:KoreId, .KoreSorts), _), roleElem, K)
    => cellSort(Sy, At, `kore'Sort'App`(N, .KoreSorts), K) andThenBool cellElemAt(Sy, elemOf(attrsAt(At, N), noElem), As)
    requires N in_keys(At)
  rule cellSig(_, _, _, _, _) => false [owise]
  rule cellSort(Sy, At, S:KoreSort, K) => cellSortBy(domainSort(At, S, collDomain(K)), Sy, At, S)
  rule cellSortBy(true, Sy, At, S:KoreSort) => cellInstOf(Sy, At, S) =/=K noSort   // instanceSort(Sy, At, cellsIn(At), S), read once a definition (cellInstsIn, section 3)
  rule cellInstOf(Sy, At, S:KoreSort) => cellInstBy(At:Map [ cellInstKey ] orDefault cellInstKey, Sy, At, S)
  rule cellInstBy(cellInsts(Sy0:Map, M:Map), Sy, At, S:KoreSort) => cellInstIs(M:Map [ S ] orDefault cellInstKey, Sy, At, S) requires Sy0 ==K Sy
  rule cellInstBy(_, Sy, At, S:KoreSort) => instanceSort(Sy, At, cellsIn(At), S) [owise]
  rule cellInstIs(X:MaybeSort, _, _, _) => X
  rule cellInstIs(_, Sy, At, S:KoreSort) => instanceSort(Sy, At, cellsIn(At), S) [owise]   // a sort with no entry: computed as before
  rule cellSortBy(false, _, _, _) => false
  rule cellElemAt(Sy, elemIs(E:KoreSymbolId), As:KoreSorts) => declArgsAre(Sy:Map [ E ] orDefault E, As) requires E in_keys(Sy)
  rule cellElemAt(_, _, _) => false [owise]
  rule declArgsAre(sym(_, Bs:KoreSorts, _, _), As:KoreSorts) => Bs ==K As
  rule declArgsAre(_, _) => false [owise]
  // The cell declarations in scope (cellDecls, section 3), which judge keeps in the attribute map
  // under cellsKey, a key no KORE name is (every other key is a sort's or a symbol's name, or one
  // of the index keys attrIdx(..) of "attributes by name", no KORE name either): the
  // readers of At by a name never meet it, and no order of the map is read.
  rule cellsIn(At) => listOr(At:Map [ cellsKey ] orDefault .List, .List)   // .List at no entry, and at an entry of no List (CASTSA; no text reaches it: the writer invariant beside idxIn)
  // A concatenation at a Set cell collection's sort, as dec crosses it (concatDec, crossed): the
  // CollSort collCellSet stands there alone, so that kk:t207-hook-result-sort (5)'s point has a rule
  // of its own (t207-hook-at-declared-sort, below), apart from the library's t35 rule. Every other reader of a
  // Set cell collection reads it as collSet, as (5) states the Set sort's values there.
  rule concatKind(collSet, Cx, G:KoreSymbolId) => collCellSet
    requires G in_keys(cxSy(Cx)) andBool notBool c1Sig(cxSy(Cx), cxAt(Cx), cxSy(Cx)::Map [ G ] orDefault G, cSigOf(hookOf(cxAt(Cx), G)))
             andBool cellSym(cxSy(Cx), cxAt(Cx), G)
  rule concatKind(K, _, _) => K [owise]
  rule collDomain(collCellSet) => "SET.Set"

  // The symbol a sort's element{}() attribute names: one, where every element attribute it carries
  // is element{}(E{}()) of one E (as hookIs reads hook attributes); elemBad otherwise. Only that form is
  // an element attribute (elemForm; ATTRFORM-2, a8's ruling of 2026-12-15): element in another form
  // states nothing and is passed over, as the sort without it reads. The first rule matches elemForm's
  // shape (unitFormOf's) and names E; every other attribute takes the [owise]. (The ATTR2 re-review's
  // A2RR-03: elemNamed, which read E from an attribute elemForm had already passed, had an elemBad
  // branch no attribute reached; it is removed.)
  rule elemOf(.List, E) => E
  rule elemOf(ListItem(`kore'App`(N:KoreSymbolId, .KoreSorts, `kore'Patterns`(`kore'App`(E1:KoreSymbolId, .KoreSorts, .KorePatterns), .KorePatterns))) L, E)
    => elemOf(L, elemStep(E, elemIs(E1))) requires N ==K #token("element", "KoreId")
  rule elemOf(ListItem(_) L, E) => elemOf(L, E) [owise]
  rule elemStep(noElem, X) => X
  rule elemStep(elemIs(E1:KoreSymbolId), elemIs(E2:KoreSymbolId)) => #if E1 ==K E2 #then elemIs(E1) #else elemBad #fi
  rule elemStep(elemIs(_), noElem) => elemBad
  rule elemStep(elemIs(_), elemBad) => elemBad
  rule elemStep(elemBad, _) => elemBad

  // A hook in ev, wherever it stands (evAppAt, section 9; t405-hook-anywhere): H1's, its arguments evaluated and applied
  // (hookApp); C1's, read here. A sentence that applies the symbol is checked first, as hookApp does.
  rule hookAt(false, Cx, Sg, Stk, Th, F:KoreSymbolId, Ps:KorePatterns) => hookAtBy(Cx, Sg, F, evArgs(Cx, Sg, Stk, Th, Ps))
  // An application the readings marked a residual (hookRestBy, section 9) is its own value: its
  // value was decided once, at the fork that set the mark (as apply reads the mark, section 7).
  rule hookAtBy(_, Sg, F:KoreSymbolId, argVals(Vs:KorePatterns)) => vals(ListItem(`kore'App`(F, .KoreSorts, Vs)))
    requires pResid(`kore'App`(F, .KoreSorts, Vs)) in_keys(Sg)
  rule hookAtBy(Cx, Sg, F:KoreSymbolId, A) => nearBy((Sg[pRootInexact] orDefault "") ==K hypRootNone(), F, A, hookApp(Cx, F, A)) [owise]
  // An application whose argument is a marked value (ledger (9) residue, the review's p01, p18 and
  // w5). At a step's second evaluation (pDropMark) an argument may be dropMark(V, Ds), which denotes V
  // where each of Ds has a value and nothing elsewhere (section 12, keptIn). Application is extended
  // to sets pointwise (introduction-to-matching-logic.tex:728-730; at a hooked symbol
  // kk:t30-hooks-strict (1)), so where each of Ds has a value the application denotes what it denotes
  // at V, and elsewhere it denotes nothing: its value at the unmarked arguments, marked with the same
  // Ds, as SUBSTITUTION's walk reads a marked argument (rule defdrop2-subst-marked). This holds of a
  // hooked symbol (hookAtBy) and of a function read by its equations (apply, section 7) alike. Read as
  // a term the mark was no value of known one-valuedness (valuesIn: silentAnswer), so BOOL.not,
  // KEQUAL.eq or a function equation over a conditioned in_keys(inj(D), M) ticketed where the step's
  // conditioned value is owed. appMarked keeps only what holds in every model:
  //   - one value is marked (one D listed once, dvUniq, as rule t423-drop-mark lists it); a held
  //     application F(V) is such a value, and marked it denotes F(V) where the Ds have values;
  //   - no value stays none (nothing where the Ds have values, nothing elsewhere);
  //   - a stop passes through keptStop, which turns an unwritable claim into silentAnswer, since the
  //     claimed value is absent where a D is empty;
  //   - a reading's need and a no-model claim pass unchanged: neither claims a value of the
  //     application. At the step's second evaluation markStepAt reads successors alone (succsOf), so
  //     either gives no marked successor there and the step keeps its other routes (rhsSplitOf,
  //     eqCondOf) or its first evaluation's ticket; no value is written from them (review COLL2R,
  //     the reviewer's note on this comment);
  //   - anything else (several values) answers silentAnswer, as before.
  // Marks are made under pDropMark alone (keptIn), so the test is read there alone.
  rule [t30-hook-marked-argument]: hookAtBy(Cx, Sg, F:KoreSymbolId, argVals(Vs:KorePatterns))
    => appMarked(markDsAll(Vs), hookAtBy(Cx, Sg, F, argVals(unmarkAll(Vs))))
    requires pDropMark in_keys(Sg) andThenBool markDsAll(Vs) =/=K .List
     andThenBool notBool pResid(`kore'App`(F, .KoreSorts, Vs)) in_keys(Sg) [priority(45)]
  rule [apply-marked-argument]: apply(Cx, Sg, Stk, F:KoreSymbolId, Vs:KorePatterns)
    => appMarked(markDsAll(Vs), apply(Cx, Sg, Stk, F, unmarkAll(Vs)))
    requires pDropMark in_keys(Sg) andThenBool markDsAll(Vs) =/=K .List
     andThenBool notBool pResid(`kore'App`(F, .KoreSorts, Vs)) in_keys(Sg) [priority(45)]
  rule [t30-marked-value-kept]: appMarked(Ds, vals(ListItem(V:KorePattern))) => vals(ListItem(dropMark(V, dvUniq(.List, Ds))))
  rule appMarked(_, vals(.List)) => vals(.List)
  rule appMarked(Ds, evStop(A)) => keptStop(Ds, evStop(A))
  rule appMarked(_, evNeeds(P, L)) => evNeeds(P, L)
  rule appMarked(_, evNoModel) => evNoModel
  rule appMarked(_, evNoModelAt(S)) => evNoModelAt(S)
  rule appMarked(_, _) => evStop(silentAnswer()) [owise]
  // INT.mul at a zero operand beside a held \dv (lane HELDDV, owed miss (14) of the OWED-MISS LEDGER:
  // KILLERS lane AB5's v2, go => s(mul(D, 0))). INT.mul's sentences state the product at every pair
  // of integers (kk:t405-hook-attribute A; INT.mul is total, kk:t340-hook-eq-values (1)), and x * 0 is
  // 0 at every integer x: a hook-domain sentence stating one value, 0, at every element of the other
  // operand's carrier, Int's integers, whatever that element is (as INT.tdiv's quotient at a nonzero
  // literal divisor is read at every dividend, rule [t31-tdiv-one-value-nonzero-divisor]). Where the
  // other operand is a held \dv D (no literal of its sort, kk:t405-hook-attribute (11): D denotes any
  // set of integers), the application is, pointwise (kk:t30-hooks-strict), {0} where D has an element
  // and nothing where D is empty: its value 0, which does not hold D. So the value replaces the
  // application only as keptIn reads a value that drops an argument's part of unknown definedness
  // (section 12, keptOf, lane DEFDROP: a held \dv with no one-value fact is such a part,
  // keptResidsAll): silentAnswer on the first evaluation, and under pDropMark the value marked
  // dropMark(0, D), which the step writes as the successor under \ceil(D) (rule
  // [t423-cond-end-hook-dropped]). At v2 the end under t03's applied-blocks is finals
  // [s(0) /\ \ceil(D)] (control c10802). Before, the application was held as written (rule
  // t815-hook-held) and the step's held-\dv test (5) found its value one integer at every witness, so
  // the ticket stood: the witnesses show no constancy at every integer, this sentence does. Only the
  // literal 0 beside a held \dv is read here; every other operand pair is hookApp's.
  rule [int-mul-zero-absorbs]: hookAtBy(Cx, Sg, F:KoreSymbolId, argVals(Vs:KorePatterns))
    => keptIn(cxAt(Cx), Sg, keptResidsAll(cxAt(Cx), Sg, Vs), vals(ListItem(intDv(resultAt(cxSy(Cx), F), 0))))
    requires notBool pResid(`kore'App`(F, .KoreSorts, Vs)) in_keys(Sg)
     andThenBool hookOf(cxAt(Cx), F) ==String "INT.mul" andThenBool F in_keys(cxSy(Cx))
     andThenBool sigPasses(cxAt(Cx), cxSy(Cx)::Map [ F ] orDefault F, hookSig("INT.mul"))
     andThenBool mulZeroHeld(cxAt(Cx), Vs)
  rule mulZeroHeld(At, `kore'Patterns`(\dv { S:KoreSort } ( L:KoreString ), `kore'Patterns`(\dv { S2:KoreSort } ( L2:KoreString ), .KorePatterns)))
    => (litOf(At, S, L) ==K dvLitInt(0) andBool heldDv(At, S2, L2)) orBool (litOf(At, S2, L2) ==K dvLitInt(0) andBool heldDv(At, S, L))
  rule mulZeroHeld(_, _) => false [owise]
  // KDT843: an inexact root (section 15, fRoot: rootFloat at a finite positive operand and N >= 1 whose
  // real root is the value of no datum of the operand's format) is kk:t843-float-root-inexact's point.
  // hookValue answers hNearOr(V) there, V what the registry's decided default nearest-even gives: the
  // datum nearest the real root (the host's correctly rounded root), or the host's limit ticket where
  // the host computes no root at that format. hookValue reads no readings, so the answer reaches the
  // readings here, the one frame of an evaluation that holds them (Sg): under no hypothesis and under
  // nearest-even, V (rule t843-root-nearest-even); under unnamed-or-none, which states nothing there,
  // the application itself, a residual of unknown definedness as hookRestBy writes hRest (rule
  // t843-unnamed-or-none-rest), whose fork marks it (pResid) as every residual's does.
  rule [t843-root-nearest-even]: nearBy(false, _, _, evHookNear(V)) => V
  rule [t843-unnamed-or-none-rest]: nearBy(true, F:KoreSymbolId, argVals(Vs:KorePatterns), evHookNear(_)) => residual(F, Vs, resUnknown)
  rule nearBy(_, _, _, E) => E [owise]
  rule hookAt(true, Cx, Sg, Stk, Th, F:KoreSymbolId, Ps:KorePatterns)
    => holdColl(collAt(hookOf(cxAt(Cx), F), Cx, Sg, Stk, Th, F, Ps), Th, F, .KoreSorts, Ps)
  // K228. Keep the whole application at this valuation if a projection would lose an
  // argument's definedness. At a parametric hook the instance includes its sort arguments.
  rule holdColl(evCollHeld, Th, F:KoreSymbolId, Ss:KoreSorts, Ps:KorePatterns) => vals(ListItem(`kore'App`(F, Ss, substAll(Th, Ps))))
  rule holdColl(E, _, _, _, _) => E [owise]
  // LIST.getMInt and LIST.updateMInt declared without sort parameters at a sort whose width is
  // unruled (a8's ruling on DEEPREVIEW Q35, (c); lane COLL, after MINTW's B2M-01 at hookArgsOf, which
  // collection hooks do not reach). Such a declaration is the instance of the library's {Width}
  // declaration at its own sorts (kk:t454-sort-parametric-hook-signature (1)), so it meets exactly the
  // point its parametric twin meets at that instance: where its MInt place is SortMInt{X}, X's name
  // writing no width and MInt literals of two suffixes sitting at SortMInt{X} (declUnruled at no sort
  // arguments, the census's paramUnruled), t454 [ruling.kore] (4) gives X a width at each suffix and
  // rules no signature, and t800 (8), t829 (9) and kk:t427-mint-literal-width (4) leave it open. An
  // index read at its own suffix's width is no sentence's. So the application is read as the
  // parametric twin's is (kore-mint.k, listMIntParamAt's guarded rule, the same test at Ss): a plain
  // partial getMInt with no one-value fact is held as written with its arguments checked
  // (noWidthAt; it denotes at most one item under either reading, Q35 (c), Q23, Q64), and any other
  // answers ticketMIntWidth, before the host is asked. declUnruled holds of no declaration with sort
  // parameters (paramCount), so the parametric path, which reaches collAt through
  // listMIntParamAt's owise rule only where its own guard failed, is unchanged. LIST.sizeMInt reads
  // its width from the result sort's name (sizeMIntAt), which writes none here, and so tickets
  // already; BYTES's MInt hooks are read through hookArgsOf.
  rule [t454-plain-list-width-unruled]: collAt(H, Cx, Sg, Stk, Th, F:KoreSymbolId, Ps:KorePatterns)
    => #if H ==String "LIST.getMInt" andThenBool fnAttr(cxAt(Cx), F) andThenBool plainHook(Cx, F)
           andThenBool oneValueAt(cxFa(Cx), F, .KoreSorts) =/=K noWhy
       #then noWidthAt(Cx, Sg, `kore'App`(F, .KoreSorts, Ps), evArgs(Cx, Sg, Stk, Th, Ps))
       #else evStop(unsupported(ticketMIntWidth())) #fi
    requires (H ==String "LIST.getMInt" orBool H ==String "LIST.updateMInt") andBool declUnruled(cxAt(Cx), cxSy(Cx)::Map [ F ] orDefault F, .KoreSorts) [priority(45)]
  rule collAt("MAP.lookup", Cx, Sg, Stk, Th, F:KoreSymbolId, Ps:KorePatterns) => lookupAt(plainHook(Cx, F), Cx, Sg, Stk, Th, F, Ps)
  rule collAt(H, Cx, Sg, Stk, Th, F:KoreSymbolId, Ps:KorePatterns) => listAt(H, plainHook(Cx, F), Cx, Sg, Stk, Th, F, Ps) requires listOp(H)
  rule collAt(H, Cx, Sg, Stk, Th, F:KoreSymbolId, Ps:KorePatterns) => choiceAt(H, plainHook(Cx, F), Cx, Sg, Stk, Th, F, Ps) requires choiceOp(H)   // section 12b
  rule collAt("LIST.push", Cx, Sg, Stk, Th, F:KoreSymbolId, Ps:KorePatterns) => pushAt(plainHook(Cx, F), Cx, Sg, Stk, Th, F, Ps)   // the list is the second place
  rule collAt("LIST.make", Cx, Sg, Stk, Th, F:KoreSymbolId, Ps:KorePatterns) => makeAt(plainHook(Cx, F), Cx, Sg, Stk, Th, F, Ps)   // no list place (KDLIST)
  rule collAt("LIST.in", Cx, Sg, Stk, Th, F:KoreSymbolId, Ps:KorePatterns) => inAt(plainHook(Cx, F), Cx, Sg, Stk, Th, F, Ps)       // the list is the second place (KDLIST)
  rule collAt("LIST.sizeMInt", Cx, Sg, Stk, Th, F:KoreSymbolId, Ps:KorePatterns) => sizeMIntAt(plainHook(Cx, F), Cx, Sg, Stk, Th, resultAt(cxSy(Cx), F), Ps)   // the result's width (PARAM3)
  rule collAt(H, Cx, Sg, Stk, Th, F:KoreSymbolId, Ps:KorePatterns) => listingAt(H, plainHook(Cx, F), Cx, Sg, Stk, Th, F, Ps)
    requires listingOp(H) andBool notBool listOp(H) andBool notBool choiceOp(H)   // section 12b, the listings (LISTRES); disjoint from the hook sets above, as written
  rule collAt(H, Cx, Sg, Stk, Th, F:KoreSymbolId, Ps:KorePatterns) => queryAt(H, plainHook(Cx, F), Cx, Sg, Stk, Th, F, Ps)
    requires queryOp(H) andBool notBool listOp(H) andBool notBool choiceOp(H) andBool notBool listingOp(H)   // section 12 (c); the hook sets are disjoint, written so the pairs with the rules above are refuted
  rule collAt(H, Cx, Sg, Stk, Th, F:KoreSymbolId, Ps:KorePatterns) => rmAt(H, plainHook(Cx, F), Cx, Sg, Stk, Th, F, Ps)
    requires rangeOp(H) andBool notBool queryOp(H) andBool notBool listOp(H) andBool notBool choiceOp(H) andBool notBool listingOp(H) andBool notBool bufOp(H)   // section 12 (d); disjoint from the hook sets above and below, as written
  rule collAt(H, Cx, Sg, Stk, Th, F:KoreSymbolId, Ps:KorePatterns) => bufAt(H, plainHook(Cx, F), Cx, Sg, Stk, Th, F, Ps)
    requires bufOp(H) andBool notBool queryOp(H) andBool notBool listOp(H) andBool notBool choiceOp(H) andBool notBool listingOp(H) andBool notBool rangeOp(H)   // section 12 (e); disjoint from the hook sets above, as written
  rule collAt(H, Cx, Sg, Stk, Th, F:KoreSymbolId, Ps:KorePatterns)
    => standing(dec(collKindOf(H), Cx, Sg, Stk, Th, `kore'App`(F, .KoreSorts, Ps)), collKindOf(H), Cx, Sg, Stk, Th, `kore'App`(F, .KoreSorts, Ps)) [owise]
  // Lane COLL (ledger (38)): a LIST.concat application with an operand held past hostIntBits (a
  // LIST.make application past the cut, or a variable bound to one, heldPastIn) is held as written,
  // as that operand is (rule list-make-past-host-held; a8's MAKEGUARD ruling: hold, don't ticket): its
  // value is the concatenation of the two sequences (kk:t34-collection-values [ruling.kore] (2)(b)),
  // a list of more items than the held operand, so no term within the allowance writes it either.
  // The operands are read first (evArgs), as makeBy reads make's before it holds (review r17
  // coll-review, COLL-R1): concat is strict (kk:t30-hooks-strict), so where an operand has no value
  // (argNone: make(-1, a), li(get(.List, 0))) the concatenation has none either, vals(.List), and an
  // operand's stop is the answer. At argVals the application of F to the operands' values is held
  // where each operand is one element in every model (stepValuesInAll; a missing fact's answer
  // otherwise, which claims nothing), with the marked residuals kept as at make (keptIn,
  // unknownResidsAll); it denotes the concatenation, one element. Before, dec read the held operand
  // and answered ticketCollArg; the first form of this rule held F(A, B) before reading B.
  rule [list-concat-past-held]: collAt(H, Cx, Sg, Stk, Th, F:KoreSymbolId, `kore'Patterns`(A:KorePattern, `kore'Patterns`(B:KorePattern, .KorePatterns)))
    => catHeldBy(Cx, Sg, F, evArgs(Cx, Sg, Stk, Th, `kore'Patterns`(A, `kore'Patterns`(B, .KorePatterns))))
    requires H ==String "LIST.concat" andBool h1Sym(cxSy(Cx), cxAt(Cx), F) andBool (heldPastIn(Cx, Th, A) orBool heldPastIn(Cx, Th, B))
  rule catHeldBy(_, _, _, argNone) => vals(.List)
  rule catHeldBy(_, _, _, argStop(E)) => E
  rule catHeldBy(Cx, Sg, F:KoreSymbolId, argVals(Vs:KorePatterns)) => catHeldOut(stepValuesInAll(cxFa(Cx), Sg [ pBlocks <- true ], Vs), Cx, Sg, F, Vs)
  rule catHeldBy(_, _, _, _) => evStop(unsupported(ticketUnbuilt())) [owise]   // evArgs gives one of the three: none reaches it
  rule catHeldOut(noWhy, Cx, Sg, F:KoreSymbolId, Vs:KorePatterns) => keptIn(cxAt(Cx), Sg, unknownResidsAll(Sg, Vs), vals(ListItem(`kore'App`(F, .KoreSorts, Vs))))
  rule catHeldOut(W, _, _, _, _) => evStop(whyAnswer(W)) [owise]
  rule lookupAt(true, Cx, Sg, Stk, Th, F:KoreSymbolId, `kore'Patterns`(M:KorePattern, `kore'Patterns`(K:KorePattern, .KorePatterns)))
    => declEv(cxSy(Cx)::Map [ F ] orDefault F, lookupDec(Sg, cxFa(Cx), resultIn(cxSy(Cx)::Map [ F ] orDefault F), dec(collMap, Cx, Sg, Stk, Th, M), collImageArgs(collMap, Cx, Sg, Stk, Th, `kore'Patterns`(K, .KorePatterns))))   // declEv: hookApp's comment (CASTS2)
    requires F in_keys(cxSy(Cx))
  rule lookupAt(_, _, _, _, _, _, _) => evStop(unsupported(ticketUnbuilt())) [owise]   // a symbol not declared: none reaches it
  // A collection term outside a lookup (INTEG-C, a8's ruling on D1-SORT x C1, 2026-11-27, which
  // retired unsupported:coll-value here): with a value, it stands as its object term, the unit,
  // element and concatenation symbols as written and each element's arguments evaluated (standTerm).
  // It is not ordered here: the end writer orders each final (endInOrder, section 13), and the ends
  // of a fork's readings are compared in that order (section 5, the fork), so one value written in
  // two orders is one end. A configuration may hold one value in two spellings, which the seen set
  // keeps apart: that costs steps only, and the finals meet in one term when they are written. With
  // none, none. The term is a value: t34 [ruling.kore] (2) makes each such term one element of its
  // sort, and dec gave its items, so every key (item) pair was decided apart.
  rule standing(decItems(_), K, Cx, Sg, Stk, Th, P:KorePattern) => vals(ListItem(standTerm(K, Cx, Sg, Stk, Th, P)))
  rule standing(decNone, _, _, _, _, _, _) => vals(.List)
  rule standing(decStop(E), _, _, _, _, _, _) => E
  // The object term of a collection term dec read to items: the unit as written, an element applied
  // to its arguments' values (as elemDec read them), a concatenation of its operands' terms.
  rule standTerm(K, Cx, Sg, Stk, Th, `kore'App`(G:KoreSymbolId, .KoreSorts, Ps:KorePatterns))
    => standBy(collRole(K, hookOf(cxAt(Cx), G)), K, Cx, Sg, Stk, Th, G, Ps)
  rule standTerm(K, Cx, Sg, Stk, Th, P:KorePattern) => standVal(K, Cx, Sg, Stk, Th, ev(Cx, Sg, Stk, Th, P), P) [owise]
  // An operand that is no unit, element or concatenation term (a variable, a function's application):
  // dec read its one value as the collection term it is (decVal, collTermAt), so that term stands, read
  // as written; dec gave items, so no other value is reached.
  rule standVal(K, Cx, Sg, Stk, Th, vals(ListItem(V:KorePattern)), _) => standTerm(K, Cx, Sg, Stk, Th, V) requires collTermAt(K, Cx, V)
  rule standVal(_, _, _, _, _, _, P:KorePattern) => P [owise]   // dec gave items: none is reached
  rule standBy(roleOther, K, Cx, Sg, Stk, Th, G:KoreSymbolId, Ps:KorePatterns)
    => standVal(K, Cx, Sg, Stk, Th, ev(Cx, Sg, Stk, Th, `kore'App`(G, .KoreSorts, Ps)), `kore'App`(G, .KoreSorts, Ps))
  rule standBy(roleElem, _, Cx, Sg, Stk, Th, G:KoreSymbolId, Ps:KorePatterns) => standArgs(G, evArgs(Cx, Sg, Stk, Th, Ps), Ps)
  rule standBy(roleConcat, K, Cx, Sg, Stk, Th, G:KoreSymbolId, `kore'Patterns`(A:KorePattern, `kore'Patterns`(B:KorePattern, .KorePatterns)))
    => `kore'App`(G, .KoreSorts, `kore'Patterns`(standTerm(K, Cx, Sg, Stk, Th, A), `kore'Patterns`(standTerm(K, Cx, Sg, Stk, Th, B), .KorePatterns)))
  rule standBy(_, _, _, _, _, _, G:KoreSymbolId, Ps:KorePatterns) => `kore'App`(G, .KoreSorts, Ps) [owise]   // the unit
  rule standArgs(G:KoreSymbolId, argVals(Vs:KorePatterns), _) => `kore'App`(G, .KoreSorts, Vs)
  rule standArgs(G:KoreSymbolId, _, Ps:KorePatterns) => `kore'App`(G, .KoreSorts, Ps) [owise]   // dec gave items, so the arguments have values: none is reached
  rule collKindOf("SET.unit")    => collSet
  rule collKindOf("SET.element") => collSet
  rule collKindOf("SET.concat")  => collSet
  rule collKindOf(H) => collList requires listOp(H) orBool H ==String "LIST.unit" orBool H ==String "LIST.element" orBool H ==String "LIST.concat" orBool H ==String "LIST.push"
                                     orBool H ==String "LIST.make" orBool H ==String "LIST.in"   // lane KDLIST
  rule collKindOf(_) => collMap [owise]
  // Whether a hook site gives the hook's value beside the sentences of the text that apply F: always
  // (HOOKSENT, a8's ruling of 2026-12-14, (a); section 9 at hookBy states the argument). A sentence
  // that applies F and that kore.k keeps (one it does not decide true or false of the hook, cxEqs,
  // cxEqualities) or does not read (cxUnread, the KEQUAL.ite sentences t336-ite-sentence-true leaves
  // among them) only removes models of the text, so every end that claims something of every model
  // and holds without the sentence holds with it; the value may be an unnamed element the sentence
  // names, and the end then holds the unnamed element, which is still that element in every model.
  // No site's false case (its eqTicket rule) is reached, so those rules are removed: lookupAt,
  // listAt, choiceAt, pushAt, makeAt, inAt, sizeMIntAt, listingAt, queryAt, rmAt, bufAt, decHead and
  // rmDecHead here, iteStrict, noWidthBy and substBy in kore-mint.k. The Bool each site still takes is
  // plainHook's, always true (its plumbing is left for a later cleanup). Alternative: mutation
  // hook-sentence-blocks-collection, the test of no such sentence restored, which carries the
  // removed rules.
  rule plainHook(_, _:KoreSymbolId) => true

  // A collection read from its term: decItems of its pairs (pr(K, V), a Map) or items (a Set), each
  // evaluated; decNone where it has no value; decStop(E) where its value is not known, for E. An
  // argument with no value decides, as evArgs's argNone does.
  // A concatenation's no value that K's text states through its hook (lane H2NONE6, a8's CHRREC
  // ruling of 2026-12-01 as H2NONE sorted the INT predicates': h2NoneStated, section 11). It is made
  // only where the concatenation itself has no value by its hook (crossed's t36 and t35 rules), and it never
  // leaves decHead's concatenation rule, which reads it at once against the concatenation symbol's
  // one-value fact (decStated); an operand with no value propagates as decNone (concatDec), its own
  // concatenation having read it already.
  // decNoneDecided: the same where the no value is a registry default's, not stated (a Set cell
  // collection's shared instance under kk:t207-hook-result-sort's hook-carries), read as
  // hNoValueDecided is (DEEPREVIEW K141).
  rule collRole(collMap, "MAP.unit")    => roleUnit
  rule collRole(collMap, "MAP.element") => roleElem
  rule collRole(collMap, "MAP.concat")  => roleConcat
  rule collRole(collSet, "SET.unit")    => roleUnit
  rule collRole(collSet, "SET.element") => roleElem
  rule collRole(collSet, "SET.concat")  => roleConcat
  rule collRole(collList, "LIST.unit")    => roleUnit
  rule collRole(collList, "LIST.element") => roleElem
  rule collRole(collList, "LIST.concat")  => roleConcat
  rule collRole(collRMap, "RANGEMAP.unit")       => roleUnit
  rule collRole(collRMap, "RANGEMAP.elementRng") => roleElem
  rule collRole(collRMap, "RANGEMAP.concat")     => roleConcat
  rule collRole(_, _) => roleOther [owise]
  rule dec(K, Cx, Sg, Stk, Th, `kore'App`(G:KoreSymbolId, .KoreSorts, Ps:KorePatterns))
    => decHead(K, collRole(K, hookOf(cxAt(Cx), G)), plainHook(Cx, G), Cx, Sg, Stk, Th, G, Ps)
  rule dec(K, Cx, Sg, Stk, Th, P:KorePattern) => decVal(K, Cx, Sg, Stk, Th, ev(Cx, Sg, Stk, Th, P)) [owise]
  rule decHead(K, roleOther, _, Cx, Sg, Stk, Th, G:KoreSymbolId, Ps:KorePatterns) => decVal(K, Cx, Sg, Stk, Th, ev(Cx, Sg, Stk, Th, `kore'App`(G, .KoreSorts, Ps)))
  // An equation can introduce a collection below the start gate.
  // Check every building symbol before using its collection meaning.
  // At Bool, SET.unit's library value lies outside the declared
  // result sort (t207 (7)). Its denotation is empty, so there is
  // no set to count.
  rule decHead(K, roleUnit, true, Cx, _, _, _, G:KoreSymbolId, .KorePatterns)
    => #if c1Sym(cxSy(Cx), cxAt(Cx), G) #then decItems(.List)
       #else foreignUnit(K, Cx, G, cxSy(Cx)::Map [ G ] orDefault G) #fi
  rule [t207-set-unit-off-sort]: foreignUnit(collSet, Cx, G:KoreSymbolId, sym(.KoreSortVars, .KoreSorts, S:KoreSort, _))
    => decStated(Cx, G, decNoneDecided)
    requires domainSort(cxAt(Cx), S, "BOOL.Bool")
  rule foreignUnit(_, _, _, _) => decStop(evStop(unsupported(ticketCollArg()))) [owise]
  rule decHead(K, roleElem, true, Cx, Sg, Stk, Th, G:KoreSymbolId, Ps:KorePatterns)
    => #if c1Sym(cxSy(Cx), cxAt(Cx), G) #then elemDec(K, collImageArgs(K, Cx, Sg, Stk, Th, Ps))
       #else decStop(evStop(unsupported(ticketCollArg()))) #fi
  // HOOKS5. A standing injection is a pattern, even when its image is empty. A MAP or SET
  // reader can discard any key, member, payload or separate KItem argument (kk:t30-hooks-strict).
  // Check the injections in their evaluated terms before counting them as elements.
  // An injection nested in a constructor needs the same premise as the outermost one.
  // As at itemsWhy, keptIn separately accounts for marked residuals and held literals.
  // A held literal on its own can still be carried into a conditioned result (c6962).
  rule collImageArgs(collList, Cx, Sg, Stk, Th, Ps:KorePatterns) => evArgs(Cx, Sg, Stk, Th, Ps)
  rule collImageArgs(_, Cx, Sg, Stk, Th, Ps:KorePatterns) => collImageVals(cxFa(Cx), Sg, evArgs(Cx, Sg, Stk, Th, Ps)) [owise]
  rule collImageVals(Fa, Sg, argVals(Vs:KorePatterns)) => argStop(evStop(silentAnswer()))
    requires notBool collImages(Fa, Sg, Vs)
  rule collImageVals(_, _, A) => A [owise]
  rule collImages(_, _, .KorePatterns) => true
  rule collImages(Fa, Sg, `kore'Patterns`(P:KorePattern, Ps:KorePatterns)) => collImage(Fa, Sg, P) andBool collImages(Fa, Sg, Ps)
  rule collImage(Fa, Sg, `kore'App`(F:KoreSymbolId, Ss:KoreSorts, Ps:KorePatterns))
    => #if injIs(Fa, F) #then stepValuesIn(Fa, Sg [ pBlocks <- true ], `kore'App`(F, Ss, Ps)) ==K noWhy #else collImages(Fa, Sg, Ps) #fi
  rule collImage(Fa, Sg, dropMark(V:KorePattern, _)) => collImage(Fa, Sg, V)
  rule collImage(_, _, _) => true [owise]
  rule decHead(K, roleConcat, true, Cx, Sg, Stk, Th, G:KoreSymbolId, `kore'Patterns`(A:KorePattern, `kore'Patterns`(B:KorePattern, .KorePatterns)))
    => checkedConcat(K, Cx, G, dec(K, Cx, Sg, Stk, Th, A), dec(K, Cx, Sg, Stk, Th, B))
  // Strictness holds even at a foreign signature. With no argument
  // tuple there is no application whose totality could be contradicted.
  rule checkedConcat(_, _, _, A, B) => decNone requires A ==K decNone orBool B ==K decNone
  rule checkedConcat(K, Cx, G:KoreSymbolId, A, B)
    => #if c1Sym(cxSy(Cx), cxAt(Cx), G) #then decStated(Cx, G, concatDec(cxFa(Cx), concatKind(K, Cx, G), A, B))
       #else decStop(evStop(unsupported(ticketCollArg()))) #fi [owise]
  // A stated no value at G(A, B) (decNoneStated), read as hookNoValueIn reads a hook's stated no value
  // (section 9), by hookNoValueIn itself, so with the same four Bools (DEEPREVIEW K141, K49-02):
  // whether a sentence of the text states G's one value (oneValueWhy; a written one-value sentence,
  // or an attribute the decided defaults read as one), and whether it is total{}() beside function{}()
  // with or without a written sentence. Where none does,
  // G(A, B) denotes nothing, decNone, as before. Where one does, the text's written facts state two
  // things of G(A, B): no element, by the hook (kk:t36-map-concat, kk:t405-hook-attribute [ruling]
  // (B)), and exactly one, by the one-value sentence (introduction-to-matching-logic.tex:960-964). No
  // subset of the result carrier is both, so the text has no model (tex:704-713):
  // kk:t836-written-facts-no-denotation's clause (c) in its hook form (its reason (6), "Through a
  // hook"), the entry that states the no model; t36 and t405 supply its premise. Where the one value
  // is total{}() beside function{}() with no sentence written, the no model is
  // kk:t465-total-with-function's alone (t836 (6) leaves a no value beside t465's one value to t465),
  // and with a sentence written too, both (totalBeside), as at a hook's stated no value. Any other
  // Dec passes.
  rule decStated(Cx, G:KoreSymbolId, decNoneStated)
    => decStatedBy(hookNoValueIn(oneValueWhy(cxFa(Cx), G) ==K noWhy, totalUnwritten(cxFa(Cx), G, .KoreSorts),
                                 fnAxiomAlone(cxFa(Cx), G, .KoreSorts), totalWritten(cxFa(Cx), G, .KoreSorts), evHookNoValueStated))
  rule decStated(Cx, G:KoreSymbolId, decNoneDecided)
    => decStatedBy(hookNoValueIn(oneValueWhy(cxFa(Cx), G) ==K noWhy, totalUnwritten(cxFa(Cx), G, .KoreSorts),
                                 fnAxiomAlone(cxFa(Cx), G, .KoreSorts), totalWritten(cxFa(Cx), G, .KoreSorts), evHookNoValueDecided))
  rule decStated(_, _, D:Dec) => D [owise]
  rule decStatedBy(vals(.List)) => decNone
  rule [t836-map-concat-no-value-no-model]: decStatedBy(E) => decStop(E) [owise]
  rule decHead(_, _, _, _, _, _, _, _, _) => decStop(evStop(unsupported(ticketUnbuilt()))) [owise]   // the numbers agree: the patterns are valid
  // ev's value at an operand that is no unit, element or concatenation term (a variable, a function's
  // application). One value that is itself a term of K's unit, element or concatenation symbols at
  // c1Sym's signature (standing's, which a match binds or an equation passes on) is read as the
  // written term it is (dec): it denotes one element, the collection of its items, and dec's reading of
  // a term depends on the term alone, so its items are those dec gave where it was built. Any other
  // value (a constructor at a collection sort, kk:t103-ctor-hooked-sort's question; an unnamed value;
  // a term of another collection's symbols) answers ticketCollArg.
  rule collTermAt(K, Cx, `kore'App`(G:KoreSymbolId, .KoreSorts, _:KorePatterns))
    => c1Sym(cxSy(Cx), cxAt(Cx), G) andBool collRole(K, hookOf(cxAt(Cx), G)) =/=K roleOther
  rule collTermAt(_, _, _) => false [owise]
  rule decVal(_, _, _, _, _, vals(.List)) => decNone
  rule decVal(K, Cx, Sg, Stk, Th, vals(ListItem(V:KorePattern))) => dec(K, Cx, Sg, Stk, Th, V) requires collTermAt(K, Cx, V)
  rule decVal(K, Cx, _, _, _, vals(ListItem(V) Vs)) => decStop(evStop(unsupported(ticketCollArg())))
    requires notBool (Vs ==K .List andBool isKorePattern(V) andBool collTermAt(K, Cx, {V}:>KorePattern))
  // K224: dec reads its pattern's value for a collection hook that computes from it, so an unwritable
  // end met there is read (readStop, section 7, at evArgs): the writer's unwritten ticket.
  rule decVal(_, _, _, _, _, E) => decStop(readStop(E)) [owise]
  rule elemDec(collMap, argVals(`kore'Patterns`(K:KorePattern, `kore'Patterns`(V:KorePattern, .KorePatterns)))) => decItems(ListItem(pr(K, V)))
  rule elemDec(collSet, argVals(`kore'Patterns`(E:KorePattern, .KorePatterns))) => decItems(ListItem(E))
  rule elemDec(collList, argVals(`kore'Patterns`(E:KorePattern, .KorePatterns))) => decItems(ListItem(E))
  rule elemDec(_, argNone) => decNone
  rule elemDec(_, argStop(E)) => decStop(E)
  rule elemDec(_, _) => decStop(evStop(unsupported(ticketUnbuilt()))) [owise]
  // A concatenation: an argument with no value decides; else one not known; else the pairs of keys
  // (items) across the two, each pair decided (crossAll).
  rule concatDec(_, _, decNone, _) => decNone
  rule concatDec(_, _, D:Dec, decNone) => decNone requires D =/=K decNone
  rule concatDec(_, _, decStop(E1), decStop(E2)) => decStop(worseEv(E1, E2))
  rule concatDec(_, _, decStop(E), decItems(_)) => decStop(E)
  rule concatDec(_, _, decItems(_), decStop(E)) => decStop(E)
  rule concatDec(Fa, K, decItems(L1), decItems(L2)) => crossed(K, crossAsk(Fa, keysOf(K, L1), keysOf(K, L2)), L1, L2) requires K =/=K collList
  // A List's concatenation is total (domains.md:930): the items of the first, then the second's; no
  // pair is crossed, a repeated item being two places of the sequence (kk:t34-collection-values).
  rule concatDec(_, collList, decItems(L1), decItems(L2)) => decItems(L1 L2)
  rule crossed(collMap, kApart, L1, L2) => decItems(L1 L2)
  // t36: a key in common, no value. K's text states it (kk:t36-map-concat, settled: "The result is
  // #False if the maps have keys in common", domains.md:227-229; its [ruling.kore] (2)), so the no value
  // is the text's statement through the hook (kk:t405-hook-attribute [ruling] (B)): decNoneStated, read
  // against the concatenation's own one-value fact where it stands (decStated, at decHead's
  // concatenation rule). At a Map cell collection's sort (concatKind keeps collMap there) the no value
  // is stated too: kk:t39-cell-collection-map (settled) states that the term putting a second instance
  // of a key beside the first has no value, and kk:t405-hook-attribute [ruling.kore] (5)'s cell test
  // reads the collection's MAP hooks at that sort, so kk:t207-hook-result-sort's open point (a Set
  // cell collection's shared instance, rule t207-hook-at-declared-sort) is not met.
  // The alternative (mutation t36-map-concat-stated-unread): the unsorted decNone.
  rule [t36-map-concat-shared-key-stated]: crossed(collMap, kSame, _, _) => decNoneStated
  rule crossed(collSet, kApart, L1, L2) => decItems(L1 L2)
  // t35: an item in common, no value. K's text states it (kk:t35-set-concat-overlap [ruling], settled:
  // domains.md's #False read as kk:t31-int-division reads it), so it is stated as t36's is above
  // (DEEPREVIEW K141, K49-01).
  rule [t35-set-concat-shared-item-stated]: crossed(collSet, kSame, _, _) => decNoneStated
  // Two Set cell collections: with no instance in common, the union (kk:t405-hook-attribute
  // [ruling.kore] (5), at every reading of kk:t207-hook-result-sort); with one, t207 (5)'s open
  // point, at the registry's decided default hook-carries (parameter hook-at-declared-sort;
  // native/DEFAULTS.toml): the Set sort's nilpotence carried to the cell collection's sort, no value,
  // a reading's (decNoneDecided), read against the symbol's one-value fact as a decided hook no value is.
  rule crossed(collCellSet, kApart, L1, L2) => decItems(L1 L2)
  rule [t207-hook-at-declared-sort]: crossed(collCellSet, kSame, _, _) => decNoneDecided
  rule crossed(_, kUndec(why(A:Answer)), _, _) => decStop(evStop(A))
  // The one undecided pair asked (crossOne, kAsk): the value rests on whether its keys (items) meet,
  // no value where they do (t36, t35), the union where they do not; the evaluation asks that fact
  // (section 5b, "a fact asked from inside an evaluation"; c66).
  rule [t423-meet-concat-ask]: crossed(_, kAsk(P:Param), _, _) => decStop(evNeeds(P, .List))
  rule crossed(_, _, _, _) => decStop(evStop(unsupported(ticketUnbuilt()))) [owise]
  rule keysOf(collSet, L) => L
  rule keysOf(collCellSet, L) => L
  rule keysOf(collMap, .List) => .List
  rule keysOf(collMap, ListItem(pr(K:KorePattern, _)) L) => ListItem(K) keysOf(collMap, L)
  rule keysOf(collMap, ListItem(_) L) => keysOf(collMap, L) [owise]
  rule keysOf(collKItem, _) => .List
  rule keysOf(collList, _) => .List   // never crossed (concatDec)
  rule keysOf(collInt, _) => .List
  rule keysOf(collBool, _) => .List
  rule keysOf(collMInt, _) => .List

  // Two keys (items): kSame, one key; kApart, two; kUndec(W), the facts do not decide, W the
  // answer. Over several pairs (keyJoin): one key in common decides, then an undecided pair (the
  // worse of the Whys), else apart; commutative, so the order of the pairs changes nothing.
  rule crossAll(_, .List, _) => kApart
  rule crossAll(Fa, ListItem(K:KorePattern) Ks, Bs) => keyJoin(crossOne(Fa, K, Bs), crossAll(Fa, Ks, Bs))
  rule crossAll(Fa, ListItem(_) Ks, Bs) => crossAll(Fa, Ks, Bs) [owise]
  rule crossOne(_, _, .List) => kApart
  rule crossOne(Fa, K:KorePattern, ListItem(B:KorePattern) Bs) => keyJoin(keyBy(Fa, K, B), crossOne(Fa, K, Bs))
  rule crossOne(Fa, K:KorePattern, ListItem(_) Bs) => crossOne(Fa, K, Bs) [owise]
  rule keyJoin(kSame, _) => kSame
  rule keyJoin(kApart, V) => V
  rule keyJoin(kUndec(_), kSame) => kSame
  rule keyJoin(kUndec(W), kApart) => kUndec(W)
  rule keyJoin(kUndec(W1), kUndec(W2)) => kUndec(worse(W1, W2))
  // kAsk(P): a pair whose verdict the facts leave to a nameable missing apart fact, asked (section
  // 5b, "a fact asked from inside an evaluation"). One key in common still decides; beside apart
  // pairs the ask stands; beside an undecided pair not asked, the fact's ticket (no condition names
  // that pair's verdict); beside another ask, the lesser of the two (UNSTG6, k-rust-a8's ruling of
  // 2026-12-02: several asks split on the product of their conditions, no ticket). The run splits on
  // that one ask (rule [t423-meet-split]); where its pair meets, that key in common decides (kSame)
  // whatever the other pair; where it does not, the pair is apart under the branch's predicate
  // (rule [t423-meet-cut]), the other ask stands beside it, and the run splits on it in turn. So the
  // branches are the product of the conditions, each combination's value the one the concatenation
  // has in the models where those conditions hold (kk:t36-map-concat, kk:t35-set-concat-overlap;
  // kk:t423-unstated-fact-conditional-end (5)), the combinations under a met pair joined into that
  // pair's branch. Which ask is split on first changes no branch's denotation, only the form of the
  // conditions written on its finals, so the choice is the lesser of the two meets in SCHEMA 2.3's
  // order (patOrder), never the order the keys are listed in, and keyJoin stays commutative. A
  // pair of meets that order does not rank (ordStop) keeps the ticket.
  // crossAsk and crossAskOne are crossAll and crossOne with each pair's ask, read by concatDec alone
  // (crossed reads kAsk; crossAll's other readers, the queries of section 12 (c), keep the ticket).
  rule crossAsk(_, .List, _) => kApart
  rule crossAsk(Fa, ListItem(K:KorePattern) Ks, Bs) => keyJoin(crossAskOne(Fa, K, Bs), crossAsk(Fa, Ks, Bs))
  rule crossAsk(Fa, ListItem(_) Ks, Bs) => crossAsk(Fa, Ks, Bs) [owise]
  rule crossAskOne(_, _, .List) => kApart
  rule crossAskOne(Fa, K:KorePattern, ListItem(B:KorePattern) Bs) => keyJoin(keyAskBy(meetAskOf(Fa, K, B), keyBy(Fa, K, B)), crossAskOne(Fa, K, Bs))
  rule crossAskOne(Fa, K:KorePattern, ListItem(_) Bs) => crossAskOne(Fa, K, Bs) [owise]
  rule keyJoin(kUndec(_), kAsk(_)) => kUndec(why(unsupported(ticketUnstated())))
  rule keyJoin(kAsk(_), kSame) => kSame
  rule keyJoin(kAsk(P:Param), kApart) => kAsk(P)
  rule keyJoin(kAsk(_), kUndec(_)) => kUndec(why(unsupported(ticketUnstated())))
  rule keyJoin(kAsk(P1:Param), kAsk(P2:Param)) => kAsk(P1) requires P1 ==K P2
  rule [t423-meet-key-asks]: keyJoin(kAsk(P1:Param), kAsk(P2:Param)) => askLesser(P1, P2, askOrder(P1, P2)) requires P1 =/=K P2
  rule askOrder(pMeet(K1:KoreSort, X1:KorePattern, Y1:KorePattern), pMeet(K2:KoreSort, X2:KorePattern, Y2:KorePattern)) => patOrder(meetKey(K1, X1, Y1), meetKey(K2, X2, Y2))
  rule askOrder(_, _) => ordStop(ticketUnstated()) [owise]
  rule askLesser(P1:Param, _, ordLt) => kAsk(P1)
  rule askLesser(P1:Param, _, ordEq) => kAsk(P1)   // one meet, its pair written in the other order
  rule askLesser(_, P2:Param, ordGt) => kAsk(P2)
  rule askLesser(_, _, _) => kUndec(why(unsupported(ticketUnstated()))) [owise]
  rule [t423-meet-key-ask]: keyAskBy(ask(P:Param), kUndec(why(unsupported(T:String)))) => kAsk(P) requires T ==String ticketUnstated()
  rule keyAskBy(_, V) => V [owise]
  // The matcher reads the state's predicates (condMatch, section 5b), so a lookup or a concatenation
  // under a split on a pair of keys reads that pair's verdict from the split's predicate.
  rule keyBy(Fa, K1:KorePattern, K2:KorePattern) => keyOf(condMatch(Fa, K1, K2), worse(valuesIn(Fa, K1), valuesIn(Fa, K2)))
  rule keyOf(matched(_), noWhy) => kSame
  rule keyOf(matched(_), why(A:Answer)) => kUndec(why(A))
  rule keyOf(matchedAll(_), noWhy) => kSame   // two values have no alternatives (collPat): none reaches these two
  rule keyOf(matchedAll(_), why(A:Answer)) => kUndec(why(A))
  rule keyOf(apart, _) => kApart
  rule keyOf(undecided(A:Answer), _) => kUndec(why(A))

  // Matching a collection pattern (lane KDCOLL; kk:t38-collection-patterns, kk:t34-collection-values,
  // kk:t36-map-concat, kk:t39-cell-collection-map). A rule's left side may hold, at a Map sort (the
  // library's by t405 [ruling.kore] (2), or a cell collection's by its (5): c1Sym), or at the
  // library's Set sort (KDCOLLSET, below) or a Set cell collection's (KDCELLSETDEF, below), a pattern of the
  // sort's unit, element and concatenation symbols (lhsRole) over element patterns and frame
  // variables that holds a variable (collPat), or, at a cell collection's sort, a ground one whose
  // every part is a unit, element or concatenation term (rule t38-cell-ground-pattern-value, below).
  //   - A ground pattern (lane COLLHIDE). It holds no variable, so it denotes one collection at every
  //     valuation, the one value its terms give (kk:t34-collection-values [ruling.kore] (2)(b), (c),
  //     (3) at a library sort; kk:t405-hook-attribute A and D, every reading of kk:t207-hook-result-sort,
  //     at a cell collection's, its one open point (5) decided as below), and the left side denotes T
  //     exactly where T is that collection (kk:t38-collection-patterns [ruling] reason (2), said of any
  //     left side): T matched as a value, item by item, which is what the matcher computes at a pattern
  //     of element patterns and no frame (t38-no-frame-exact-size), the valuation empty. So collPat
  //     admits it and collHide reads it through its element patterns' arguments, as any collection
  //     pattern, where before its unit or element answered the gate's ticket unsupported:hook-lhs
  //     (cases/c131-set-overlap-library-and-cell's .XCellSet). At a library sort a ground term is a
  //     value of kk:t34-collection-values, and matching it compares values: collPat does not admit it
  //     there (libSig); the gate reads it by collValueSA (collRead, rule t34-ground-library-lhs-value,
  //     lane COLLHIDE2) and the match reaches t34-collection-values-compared (section 4). Leaving
  //     either on the gate's ticket is kore.k's old gap, no reading, so no mutant.
  //   - The valuations. t38 [ruling.kore] (2) and (3) rule one frame and two; k frames follow by the
  //     same derivation from t36 [ruling.kore] (2)-(3) and t34 [ruling.kore] (3), the nested
  //     concatenation having no value where two operands share a key and else being the map of all
  //     their pairs: a concatenation of element patterns E1 .. En
  //     and frames M1 .. Mk denotes the map m exactly at the valuations where each Ei denotes a pair
  //     of m, no two the same pair (a concatenation whose operands have a key in common has no
  //     value, t36 [ruling.kore] (2)), and the frames take m's other pairs, split among them in every
  //     way, each frame the map of its part (t36 (3), t34 [ruling.kore] (3): a map is given by its
  //     pairs). With one frame it takes the rest; with none there is no rest, so a pattern with no
  //     frame matches a map of exactly n pairs; a frame given no pair is the empty map, the unit
  //     (t34 [ruling.kore] (2)(b), CONCAT(UNIT, A) = A). Ei = ELEM(P, Q) denotes the pair k |-> v
  //     exactly where P denotes k and Q denotes v (two pairs are one exactly where their keys and
  //     values are, t34 [ruling.kore] (2)(c) at n = m = 1), whatever facts ELEM's own attributes
  //     state; so Ei's arguments are matched against the pair's (pairAcc), each assignment of the
  //     Ei to distinct pairs and each split of the rest among the frames one alternative, and each
  //     alternative's verdict as an application's arguments' (collDone; an argument apart: no
  //     valuation there). The verdicts are joined (mDone, section 4), and the step gives a
  //     successor for each valuation (t38 [ruling] and reason (2); resOf, section 5). At a cell
  //     collection the pairs are its instances by their key cells (t39 [ruling.kore]).
  //   - T's map. A collection term in a configuration stands as its object term (standing), so its
  //     pairs are its element terms (termPairs), whose keys dec decided pairwise apart before it
  //     stood (t36's no value at a key in common is dec's, crossed, and is kept there). Another term
  //     at the sort answers ticketCollArg, as dec does.
  //   - A frame's value is written as a term of the pattern's concatenation over its pairs, or as
  //     the sort's unit (the sort's unit{}() attribute), a term of the map it denotes.
  rule collPat(Fa, P:KorePattern) => collPatSA(cxSyOf(Fa), cxAtOf(Fa), P)
  // READCOST: the head tests are the rule's condition, one rule per value of them (ANDSC3 restated,
  // kore-decls.k's header): where they hold, the ground, library and frame tests; at any other
  // pattern false by the owise rule. collHide, allFormed and the matcher ask this at every application
  // of a pattern, and freeVars and patParts walk the whole application, so a single conjunction cost
  // n^2 walks for a left side written n deep (r14 review A, OBS-1). A rule not taken discards no
  // operand, so this needs no argument that the walks are defined where the head tests fail. That is
  // not shown: patParts reads c1Sym at every head of a concatenation's operands, and c1Sym's chain
  // (c1Sig, collSortIs, hookIs, elemOf, cellSym, declElemRng and their callees) was not read to its end.
  // kk:t38-collection-patterns's reading is unchanged.
  rule [t38-cell-ground-pattern-value]: collPatSA(Sy, At, `kore'App`(G:KoreSymbolId, .KoreSorts, Ps:KorePatterns))
    => (freeVars(`kore'App`(G, .KoreSorts, Ps), .Set) =/=K .Set
        orBool (notBool libSig(Sy, At, G) andBool collWhole(patParts(Sy, At, `kore'App`(G, .KoreSorts, Ps)))))
       andBool framesRuled(collKindOf(hookOf(At, G)), libSig(Sy, At, G), patParts(Sy, At, `kore'App`(G, .KoreSorts, Ps)))
    requires lhsRole(Sy, At, G) =/=K roleOther andBool c1Sym(Sy, At, G)
  rule collPatSA(_, _, _) => false [owise]
  // Two collection values (HOOKEQC2, rule t34-collection-values-compared, section 4): both ground, at
  // the library's signature (libSig), every part a unit, element or concatenation term (collWhole), and
  // of one sort (ccSameResult, section 9). Each operand is total. A held LIST.make (lane COLL) is no
  // such value; a ground List value against one is read by its count, on either side, below.
  rule collValues(Fa, `kore'App`(G:KoreSymbolId, .KoreSorts, Ps:KorePatterns), `kore'App`(H:KoreSymbolId, .KoreSorts, Ts:KorePatterns))
    => collValueSA(cxSyOf(Fa), cxAtOf(Fa), `kore'App`(G, .KoreSorts, Ps))
       andBool collValueSA(cxSyOf(Fa), cxAtOf(Fa), `kore'App`(H, .KoreSorts, Ts))
       andBool ccSameResult(cxSyOf(Fa), G, H)
  rule collValues(_, _, _) => false [owise]
  // Two List terms with a LIST.make application on one's concatenation spine, read by their numbers of
  // items (rule t34-held-list-count-apart, section 4; lane COLL, ledger (38), and review r17
  // coll-review: COLL-R2 found the first form, a madeHeld disjunct in collValues, read the held make
  // only as the term; COLL-R3). The reading is symmetric: it compares the two counts. listTally reads a term's count where its spine is made of the unit (0 items), an
  // element (1, whatever its item: one or several elements, or none, it is one item of the list where
  // the list has a value), a make at an Int literal n >= 0 (n items, kk:t356-list-off-range
  // [ruling.kore] (1)) and concatenations of those (the sum, kk:t34-collection-values (2)(b)); any
  // other part (a variable, another application) gives -1, unread. Each element such a term denotes is
  // a list of exactly that many items, and lists with different numbers of items are different
  // elements (t34 [ruling.kore] (2)(c)); where either side denotes nothing they share none either. So
  // two such terms of different counts share no element in any model: apart, binding nothing. The
  // pair is read only where a make sits on a spine (madeOn), after the rules of collection values and
  // patterns (priority 36), so the written pairs keep their own reading; it spares the step the split a held list met by an
  // undecided match went to (d13: lu() against lcat(make(2^31, a), lu()), 1.46M polls to a ticket).
  rule listCountApart(Fa, P:KorePattern, T:KorePattern)
    => listTally(Fa, P) >=Int 0 andBool listTally(Fa, T) >=Int 0 andBool listTally(Fa, P) =/=Int listTally(Fa, T)
    requires madeOn(Fa, P) orBool madeOn(Fa, T)
  rule listCountApart(_, _, _) => false [owise]
  rule madeOn(Fa, `kore'App`(G:KoreSymbolId, .KoreSorts, `kore'Patterns`(_:KorePattern, `kore'Patterns`(_:KorePattern, .KorePatterns)))) => true
    requires hookOf(cxAtOf(Fa), G) ==String "LIST.make" andBool h1Sym(cxSyOf(Fa), cxAtOf(Fa), G)
  rule madeOn(Fa, `kore'App`(G:KoreSymbolId, .KoreSorts, `kore'Patterns`(A:KorePattern, `kore'Patterns`(B:KorePattern, .KorePatterns))))
    => madeOn(Fa, A) orBool madeOn(Fa, B)
    requires hookOf(cxAtOf(Fa), G) ==String "LIST.concat" andBool h1Sym(cxSyOf(Fa), cxAtOf(Fa), G)
  rule madeOn(_, _) => false [owise]
  rule listTally(Fa, `kore'App`(G:KoreSymbolId, .KoreSorts, .KorePatterns)) => 0
    requires hookOf(cxAtOf(Fa), G) ==String "LIST.unit" andBool h1Sym(cxSyOf(Fa), cxAtOf(Fa), G)
  rule listTally(Fa, `kore'App`(G:KoreSymbolId, .KoreSorts, `kore'Patterns`(_:KorePattern, .KorePatterns))) => 1
    requires hookOf(cxAtOf(Fa), G) ==String "LIST.element" andBool h1Sym(cxSyOf(Fa), cxAtOf(Fa), G)
  rule listTally(Fa, `kore'App`(G:KoreSymbolId, .KoreSorts, `kore'Patterns`(N:KorePattern, `kore'Patterns`(_:KorePattern, .KorePatterns))))
    => tallyCount(idxOf(cxAtOf(Fa), "LIST.make", N))
    requires hookOf(cxAtOf(Fa), G) ==String "LIST.make" andBool h1Sym(cxSyOf(Fa), cxAtOf(Fa), G)
  rule listTally(Fa, `kore'App`(G:KoreSymbolId, .KoreSorts, `kore'Patterns`(A:KorePattern, `kore'Patterns`(B:KorePattern, .KorePatterns))))
    => tallySum(listTally(Fa, A), listTally(Fa, B))
    requires hookOf(cxAtOf(Fa), G) ==String "LIST.concat" andBool h1Sym(cxSyOf(Fa), cxAtOf(Fa), G)
  rule listTally(_, _) => 0 -Int 1 [owise]
  rule tallyCount(idx(C)) => C requires C >=Int 0
  rule tallyCount(_) => 0 -Int 1 [owise]
  rule tallySum(A, B) => A +Int B requires A >=Int 0 andBool B >=Int 0
  rule tallySum(_, _) => 0 -Int 1 [owise]
  // The head tests are the rule's condition and the walk of the whole application its value, as
  // collPatSA above (READCOST: one rule per value, no definedness argument needed for the walks at
  // a pattern the owise rule takes). kk:t34-collection-values's reading is unchanged.
  rule collValueSA(Sy, At, `kore'App`(G:KoreSymbolId, .KoreSorts, Ps:KorePatterns))
    => freeVars(`kore'App`(G, .KoreSorts, Ps), .Set) ==K .Set
       andBool collWhole(patParts(Sy, At, `kore'App`(G, .KoreSorts, Ps)))
    requires lhsRole(Sy, At, G) =/=K roleOther andBool libSig(Sy, At, G)
  rule collValueSA(_, _, _) => false [owise]
  rule collWhole(pp(_, .List, true)) => true
  rule collWhole(_) => false [owise]
  // Set (lane KDCOLLSET). kk:t38-collection-patterns [ruling] reason (6) reads the statement's first
  // sentence at the library's Set sort: SetItem(P1) .. SetItem(Pn) S denotes a set T exactly where
  // the values of P1 .. Pn are pairwise distinct items of T and S is the set of T's other items
  // (.Set where none are left), and with no S, T is the set of those n values; a concatenation of
  // sets with an item in common has no value (kk:t35-set-concat-overlap) and a set is given by its
  // items (kk:t34-collection-values [ruling.kore] (3)). That is the Map reading above with items for
  // pairs, so the matcher below reads a Set pattern as it reads a Map one (lhsRole), at two bounds:
  //   - the library's Set sort by t405 [ruling.kore] (2)'s signature (libSig; rule
  //     t38-set-library-only), and a Set cell collection's sort by the registry's decided default
  //     below (rule t207-hook-at-declared-sort-cell-set-pattern). Reason (6) speaks of the library's
  //     Set only; at a cell collection's Set sort the concatenation of two collections with an
  //     instance in common is kk:t207-hook-result-sort (5)'s open point (t35 [ruling.kore] (4) and
  //     (6)), on which the valuations of an element pattern beside a frame turn, and the registry
  //     decides it (native/DEFAULTS.toml, parameter hook-at-declared-sort, reading hook-carries);
  //   - any number of frames at the library's Set sort (lane MULTIFRAME): kk:t812-collection-patterns-two-frames
  //     [ruling.kore] (3), a concatenation of element patterns and k frames denotes a set m exactly at
  //     the valuations where the element patterns take pairwise distinct items of m and each other item
  //     is in exactly one frame, every split of the rest into k disjoint parts (k^(n-e) of them; the
  //     written idem{}() is kk:t35-set-concat-overlap's erratum, read nowhere here). The Map matcher's
  //     frameSplit computes those splits (rule t812-frames-disjoint-split). At a Set cell collection's
  //     sort t812 (3) defers to kk:t207-hook-result-sort (5), whose registry default hook-carries gives
  //     the cell collection's concatenation the library Set's theory, so the same splits (lane
  //     MULTIFRAME2, rule t207-hook-at-declared-sort-cell-set-frames).
  // List (lane KDLISTPAT). kk:t38-collection-patterns [ruling]: "for a List the element patterns
  // take the items at their positions and the frame the items between", and reason (4): ListItem(X) L
  // denotes ListItem(1) ListItem(2) exactly at X = 1, L = ListItem(2), a list being a sequence in
  // which the order counts and _List_ the concatenation of sequences (kk:t34-collection-values
  // [ruling], [ruling.kore] (2)(c) and (3)). So at the library's List sort a pattern
  // E1 .. Ei L Ei+1 .. En denotes a list T exactly where T has at least n items, E1 .. Ei denote its
  // first i items in order, Ei+1 .. En its last n - i in order, and L is the list of the items
  // between (.List where none are, t34 [ruling.kore] (2)(b), the unit); with no frame, by t38 reason
  // (2) said of any left side and t34 [ruling.kore] (2)(c), T is exactly the list of E1 .. En's
  // values, same items, same order. One valuation at most, not an assignment of element patterns to
  // any items as at Map and Set: the matcher reads a List pattern positionally (collMatchAt, rule
  // t38-list-positions, below), at two bounds:
  //   - the library's List sort only (libSig, rule t38-list-library-only): a List cell collection's
  //     sort is kk:t207-hook-result-sort (6)'s open point, and cellSym admits no collList;
  //   - any number of frames (lane MULTIFRAME): kk:t812-collection-patterns-two-frames [ruling.kore] (2),
  //     a concatenation of element patterns and k frames denotes a list m exactly at the valuations
  //     that cut m into consecutive pieces in written order, each element pattern one item and each
  //     frame a run of consecutive items, possibly empty; so a frame with another after it takes each
  //     prefix of the items left in turn, one alternative each (rules t812-list-frames-cut and
  //     t812-list-frame-each-cut, below), and the last frame the items between as above. The count is
  //     finite in T's size (at most C(n+k-1, k-1) cuts), as the Map matcher's splits are, so no bound.
  // A Set cell collection's pattern (lane KDCELLSETDEF). By kk:t405-hook-attribute A and D (t207
  // [ruling] (3), every reading's): a collection is a finite set of instances, given by its
  // instances; its element symbol gives the collection of one instance, and its concatenation at two
  // collections with no instance in common gives their union. The one point left is t207 (5), two
  // collections with an instance in common, which hook-carries, the registry's default, answers with
  // no value: the Set sort's nilpotence carried to the collection's sort. So, as at the library's
  // Set, xitem(P1) .. xitem(Pn) M denotes a collection T exactly where the values of P1 .. Pn are
  // pairwise distinct instances of T and M is the collection of T's other instances (the unit where
  // none are left): a valuation where M, or a second element pattern, holds an instance an element
  // pattern takes gives the concatenation no value, and so denotes nothing. That is the reading the
  // matcher computes, so rule t207-hook-at-declared-sort-cell-set-pattern gives a Set cell
  // collection's unit, element and concatenation their roles. libSig false at a SET hook is a Set
  // cell collection's symbol at every reader: each reader of lhsRole conjoins c1Sym (collPatSA, and
  // patParts and termPairs by their requires), and c1Sym less libSig at a SET hook is cellSym (c1Or;
  // c1Decl adds RANGEMAP.elementRng alone), as at concatKind's collCellSet. The other readings at this rule, taken (MUTATIONS.toml): dedup,
  // t207-dedup-taken-cellset (a frame and a second element pattern may also hold a taken instance,
  // the union), and rest, t207-rest-taken-cellset (the concatenation's value unstated there, so the
  // pattern is left on the gate's ticket).
  rule lhsRole(Sy, At, G:KoreSymbolId) => lhsRoleBy(collKindOf(hookOf(At, G)), libSig(Sy, At, G), hookOf(At, G))
  rule lhsRoleBy(collMap, _, H:String) => collRole(collMap, H)
  rule [t38-set-library-only]: lhsRoleBy(collSet, true, H:String) => collRole(collSet, H)
  rule [t207-hook-at-declared-sort-cell-set-pattern]: lhsRoleBy(collSet, false, H:String) => collRole(collSet, H)
  rule [t38-list-library-only]: lhsRoleBy(collList, true, H:String) => collRole(collList, H)
  rule lhsRoleBy(_, _, _) => roleOther [owise]
  rule libSig(Sy, At, G:KoreSymbolId) => c1Sig(Sy, At, Sy:Map [ G ] orDefault G, cSigOf(hookOf(At, G))) requires G in_keys(Sy)
  rule libSig(_, _, _) => false [owise]
  // A pattern's frames, by its collection sort and whether its signature is the library's (libSig):
  // any number at the library's Set and List sorts (kk:t812-collection-patterns-two-frames
  // [ruling.kore] (2), (3)) and at Map (kk:t38-collection-patterns [ruling.kore] (3) at two frames,
  // more by the derivation from t36 (2)-(3) under "Matching a collection pattern"); and any number at
  // a Set cell collection's sort (lane MULTIFRAME2): t812 (3) defers the concatenation at a shared
  // instance there to kk:t207-hook-result-sort (5), whose registry default hook-carries (parameter
  // hook-at-declared-sort, "one Set theory for library and cell Sets, with idempotence left out at
  // both") makes the cell collection's concatenation the library Set's, so (3)'s reading carries over:
  // every split of the instances left into disjoint parts, k^(n-e) valuations (frameSplit, rule
  // t812-frames-disjoint-split). This rests on the decided default, not on a settled ruling: dedup's
  // reading also matches the overlapping splits (mutation t207-dedup-taken-cellset-frames), rest's
  // leaves the pattern on the gate's ticket (t207-rest-taken-cellset, at lhsRole).
  rule [t207-hook-at-declared-sort-cell-set-frames]: framesRuled(collSet, false, _) => true
  rule framesRuled(_, _, _) => true [owise]
  // The parts of a collection pattern: its element patterns, its frames, and whether every part is
  // one of those (a part of another form, a function's application or a constructor at the sort,
  // is not read: collHide leaves it to the gate's ticket).
  rule patParts(Sy, At, `kore'App`(G:KoreSymbolId, .KoreSorts, Ps:KorePatterns)) => ppRole(lhsRole(Sy, At, G), Sy, At, `kore'App`(G, .KoreSorts, Ps))
    requires c1Sym(Sy, At, G)
  rule patParts(_, _, `kore'ElemVar`(X:KoreId, S:KoreSort)) => pp(.List, ListItem(`kore'ElemVar`(X, S)), true)
  rule patParts(_, _, _) => pp(.List, .List, false) [owise]
  rule ppRole(roleUnit, _, _, `kore'App`(_:KoreSymbolId, .KoreSorts, .KorePatterns)) => pp(.List, .List, true)
  rule ppRole(roleElem, _, _, P:KorePattern) => pp(ListItem(P), .List, true)
  rule ppRole(roleConcat, Sy, At, `kore'App`(_:KoreSymbolId, .KoreSorts, `kore'Patterns`(A:KorePattern, `kore'Patterns`(B:KorePattern, .KorePatterns))))
    => ppJoin(patParts(Sy, At, A), patParts(Sy, At, B))
  rule ppRole(_, _, _, _) => pp(.List, .List, false) [owise]
  rule ppJoin(pp(E1, F1, B1), pp(E2, F2, B2)) => pp(E1 E2, F1 F2, B1 andBool B2)
  rule ppJoin(_, _) => pp(.List, .List, false) [owise]
  rule ppEls(pp(Es, _, _)) => Es
  rule ppEls(_) => .List [owise]
  rule ppFrames(pp(_, Fs, _)) => Fs
  rule ppFrames(_) => .List [owise]
  rule oneWayEls(_, .List) => noWhy
  rule oneWayEls(Fa, ListItem(`kore'App`(_:KoreSymbolId, _:KoreSorts, Ps:KorePatterns)) L) => worse(oneWayInAll(Fa, Ps), oneWayEls(Fa, L))
  rule oneWayEls(Fa, ListItem(_) L) => oneWayEls(Fa, L) [owise]

  // The left side as the gate and allFormed read it: a collection pattern whose parts are element
  // patterns and frames is read through its element patterns' arguments (a conjunction of them,
  // ending in \top, which ctorTerm and lhsGate read operand by operand; it is never matched), so a
  // construct among them names its own ticket; any other collection pattern is left as written, and
  // its concatenation or element answers the hooked symbol's ticket (ticketHookLhs).
  rule collHide(Sy, At, `kore'App`(G:KoreSymbolId, Ss:KoreSorts, Ps:KorePatterns)) => collHideBy(collRead(Sy, At, `kore'App`(G, Ss, Ps)), Sy, At, `kore'App`(G, Ss, Ps))
  // What the gate reads as a collection: a collection pattern (collPatSA), or a ground collection
  // value at a library sort (collValueSA, lane COLLHIDE2). A ground library term on a left side denotes
  // one collection at every valuation, the value kk:t34-collection-values gives it ([ruling.kore] (2)(b),
  // (2)(c), (3); kk:t405-hook-attribute D: such a sort "has the values kk:t34-collection-values rules,
  // and no other"), and by kk:t38-collection-patterns [ruling] reason (2) the left side denotes T exactly
  // where T is that value: a comparison of two values, which rule t34-collection-values-compared
  // (section 4) makes. So the gate reads it through its element terms' arguments, as a pattern, and the
  // match reaches t34's rule (collPat does not admit it: libSig). The two disjuncts are disjoint
  // (collValueSA requires libSig, collPatSA's ground branch notBool libSig).
  rule [t34-ground-library-lhs-value]: collRead(Sy, At, P:KorePattern) => collPatSA(Sy, At, P) orBool collValueSA(Sy, At, P)
  rule collHide(Sy, At, \and { S:KoreSort } ( Ps:KorePatterns )) => \and { S } ( collHideAll(Sy, At, Ps) )
  rule collHide(_, _, P:KorePattern) => P [owise]
  rule collHideBy(true, Sy, At, P:KorePattern) => hideParts(Sy, At, patParts(Sy, At, P), P)
  rule collHideBy(false, Sy, At, `kore'App`(G:KoreSymbolId, Ss:KoreSorts, Ps:KorePatterns)) => `kore'App`(G, Ss, collHideAll(Sy, At, Ps))
  rule collHideBy(_, _, _, P:KorePattern) => P [owise]
  rule hideParts(Sy, At, pp(Es, _, true), _) => hideChain(Sy, At, elsArgs(Es))
  rule hideParts(_, _, _, P:KorePattern) => P [owise]
  rule hideChain(_, _, .List) => \top { kitemSort() } ( )
  rule hideChain(Sy, At, ListItem(X:KorePattern) L)
    => \and { kitemSort() } ( `kore'Patterns`(collHide(Sy, At, X), `kore'Patterns`(hideChain(Sy, At, L), .KorePatterns)) )
  rule hideChain(Sy, At, ListItem(_) L) => hideChain(Sy, At, L) [owise]
  rule collHideAll(_, _, .KorePatterns) => .KorePatterns
  rule collHideAll(Sy, At, `kore'Patterns`(P:KorePattern, Ps:KorePatterns)) => `kore'Patterns`(collHide(Sy, At, P), collHideAll(Sy, At, Ps))
  rule elsArgs(.List) => .List
  rule elsArgs(ListItem(`kore'App`(_:KoreSymbolId, _:KoreSorts, Ps:KorePatterns)) L) => patsList(Ps) elsArgs(L)
  rule elsArgs(ListItem(_) L) => elsArgs(L) [owise]
  rule patsList(.KorePatterns) => .List
  rule patsList(`kore'Patterns`(P:KorePattern, Ps:KorePatterns)) => ListItem(P) patsList(Ps)

  // T's pairs: the element terms of its unit, element and concatenation terms.
  rule termPairs(Sy, At, `kore'App`(G:KoreSymbolId, .KoreSorts, Ps:KorePatterns)) => pairsBy(lhsRole(Sy, At, G), Sy, At, `kore'App`(G, .KoreSorts, Ps))
    requires c1Sym(Sy, At, G)
  rule termPairs(_, _, _) => itemsNone [owise]
  rule pairsBy(roleUnit, _, _, `kore'App`(_:KoreSymbolId, .KoreSorts, .KorePatterns)) => itemsOk(.List)
  rule pairsBy(roleElem, _, _, P:KorePattern) => itemsOk(ListItem(P))
  rule pairsBy(roleConcat, Sy, At, `kore'App`(_:KoreSymbolId, .KoreSorts, `kore'Patterns`(A:KorePattern, `kore'Patterns`(B:KorePattern, .KorePatterns))))
    => itemsJoin(termPairs(Sy, At, A), termPairs(Sy, At, B))
  rule pairsBy(_, _, _, _) => itemsNone [owise]

  // The pattern's concatenation and the sort's unit, which write a frame's value. The unit is the
  // symbol at the concatenation's result sort hooked with the unit hook of its domain (roleSym,
  // section 12 (c); kk:t794-collection-sort-keys: unit{}() on the sort is read by no convention).
  rule restB(Sy, At, G:KoreSymbolId) => restBDecl(Sy, At, G, Sy:Map [ G ] orDefault G) requires G in_keys(Sy)
  rule restB(_, _, G:KoreSymbolId) => rb(G, noElem) [owise]
  rule restBDecl(Sy, At, G:KoreSymbolId, Gd:SymDecl) => rb(G, roleSym(Sy, At, collKindOf(hookOf(At, G)), resultOf(Gd), roleUnit, false))
  // An entry that is no SymDecl answers rb(G, noElem), as an absent key does (CASTS2, k-rust-a8's
  // ruling 1 of 2026-12-04; RestB carries no ticket, and resultIn's kitemSort() would otherwise
  // look for a unit at SortKItem). No text reaches it: the symbol map's writer invariant beside
  // readSentence.
  rule restBDecl(_, _, G:KoreSymbolId, _) => rb(G, noElem) [owise]
  rule collMatch(Fa, `kore'App`(G:KoreSymbolId, .KoreSorts, Ps:KorePatterns), T:KorePattern)
    => collMatchAt(collKindOf(hookOf(cxAtOf(Fa), G)), Fa, restB(cxSyOf(Fa), cxAtOf(Fa), G), oneWayIn(Fa, `kore'App`(G, .KoreSorts, Ps)),
                   `kore'App`(G, .KoreSorts, Ps), matchPairs(Fa, `kore'App`(G, .KoreSorts, Ps), T))
  rule collMatch(_, _, _) => undecided(unsupported(ticketHookLhs())) [owise]   // collPat reads an application: none reaches it
  // Lane COLL (ledger (38)): a List pattern against a LIST.make application held past hostIntBits
  // (rule list-make-past-host-held), whose items no term writes (termPairs reads none: the ticket
  // ticketCollArg). Where V is one element in every model (valuesIn: its one-value and literal facts),
  // make(N, V) is the one list of N items each V (kk:t356-list-off-range [ruling.kore] (1)), a sequence
  // (kk:t34-collection-values (3)). With k element patterns and no frame, the pattern denotes lists of
  // exactly k items (t38 reason (2), t34 [ruling.kore] (2)(c)), and N > k, so no valuation; the walk
  // shows that by k items V and the rest, which no pattern takes (t38-no-frame-exact-size). With one
  // frame, k1 element patterns before it and k2 after, the list is k1 items V, then the N - k1 - k2
  // items between, then k2 items V (t38 [ruling] "the frame the items between", reason (4)): the
  // items between are make(N - k1 - k2, V) by t356 (1), written as the application at that count, so
  // the walk is given k1 items V, that application, and k2 items V, and the frame takes the
  // application (frameMatch at one item). That count is asked to be past the cut too (makePast), so the
  // frame's value is held as written as the application it came from is, never built (OBLIGATIONS T2).
  // Two or more frames, a count at or below the cut, or a V that may not be one element: termPairs'
  // reading, as before. The items are written by the pattern's own element symbol, the first element
  // pattern's head (madeEls), so each element pattern meets its item as at a written list (pairAcc).
  rule matchPairs(Fa, `kore'App`(G:KoreSymbolId, .KoreSorts, Ps:KorePatterns), T:KorePattern)
    => madePairs(Fa, listParts(cxSyOf(Fa), cxAtOf(Fa), `kore'App`(G, .KoreSorts, Ps)), T)
    requires collKindOf(hookOf(cxAtOf(Fa), G)) ==K collList andBool madeHeld(Fa, T)
  rule matchPairs(Fa, _, T:KorePattern) => termPairs(cxSyOf(Fa), cxAtOf(Fa), T) [owise]
  rule madeHeld(Fa, `kore'App`(M:KoreSymbolId, .KoreSorts, `kore'Patterns`(N:KorePattern, `kore'Patterns`(V:KorePattern, .KorePatterns))))
    => makePastCount(h1Sym(cxSyOf(Fa), cxAtOf(Fa), M), idxOf(cxAtOf(Fa), "LIST.make", N)) andThenBool valuesIn(Fa, V) ==K noWhy
    requires hookOf(cxAtOf(Fa), M) ==String "LIST.make"
  rule madeHeld(_, _) => false [owise]
  rule madePairs(Fa, itemsOk(Ps), `kore'App`(M:KoreSymbolId, .KoreSorts, `kore'Patterns`(N:KorePattern, `kore'Patterns`(V:KorePattern, .KorePatterns))))
    => madeSplit(idxOf(cxAtOf(Fa), "LIST.make", N), `kore'App`(M, .KoreSorts, `kore'Patterns`(N, `kore'Patterns`(V, .KorePatterns))), Ps, leadEls(Ps), frameCount(Ps))
  rule madePairs(_, _, _) => itemsNone [owise]
  rule madeSplit(idx(C), `kore'App`(M:KoreSymbolId, .KoreSorts, `kore'Patterns`(N:KorePattern, `kore'Patterns`(V:KorePattern, .KorePatterns))), Ps, K, 0)
    => itemsOk(madeEls(Ps, V, K) ListItem(`kore'App`(M, .KoreSorts, `kore'Patterns`(N, `kore'Patterns`(V, .KorePatterns)))))
    requires C >Int size(Ps)
  rule madeSplit(idx(C), `kore'App`(M:KoreSymbolId, .KoreSorts, `kore'Patterns`(\dv { S:KoreSort } ( _:KoreString ), `kore'Patterns`(V:KorePattern, .KorePatterns))), Ps, K, 1)
    => itemsOk(madeEls(Ps, V, K)
               ListItem(`kore'App`(M, .KoreSorts, `kore'Patterns`(intDv(S, C -Int (size(Ps) -Int 1)), `kore'Patterns`(V, .KorePatterns))))
               madeEls(dropL(K +Int 1, Ps), V, size(Ps) -Int 1 -Int K))
    requires makePast(C -Int (size(Ps) -Int 1))
  rule madeSplit(_, _, _, _, _) => itemsNone [owise]
  rule leadEls(ListItem(`kore'App`(_:KoreSymbolId, _:KoreSorts, _:KorePatterns)) L) => 1 +Int leadEls(L)
  rule leadEls(_) => 0 [owise]
  rule frameCount(.List) => 0
  rule frameCount(ListItem(`kore'ElemVar`(_:KoreId, _:KoreSort)) L) => 1 +Int frameCount(L)
  rule frameCount(ListItem(_) L) => frameCount(L) [owise]
  // K items, each the first part's head (an element pattern, as madeSplit passes) applied to V.
  rule madeEls(ListItem(`kore'App`(G:KoreSymbolId, Ss:KoreSorts, _:KorePatterns)) _, V:KorePattern, K) => ListItem(`kore'App`(G, Ss, `kore'Patterns`(V, .KorePatterns))) madeEls(ListItem(`kore'App`(G, Ss, .KorePatterns)), V, K -Int 1)
    requires K >Int 0
  rule madeEls(_, _, _) => .List [owise]
  // A List pattern by its parts in written order (kk:t38-collection-patterns [ruling], reason (4));
  // a Map or Set pattern by its element patterns and frames, whatever their order.
  rule [t38-list-positions]: collMatchAt(collList, Fa, RB, OW, P:KorePattern, Ts:ItemsOf)
    => listMatchBy(Fa, RB, OW, listParts(cxSyOf(Fa), cxAtOf(Fa), P), Ts)
  rule collMatchAt(_, Fa, RB, OW, P:KorePattern, Ts:ItemsOf) => collMatchBy(Fa, RB, OW, patParts(cxSyOf(Fa), cxAtOf(Fa), P), Ts) [owise]
  rule collMatchBy(Fa, RB, OW, pp(Es, Fs, true), itemsOk(Ts)) => mDone(assign(Fa, RB, OW, Es, Ts, Fs, acc(.Map, false, false, noWhy), mAcc(.List, noWhy)))
  rule collMatchBy(_, _, _, pp(_, _, true), itemsNone) => undecided(unsupported(ticketCollArg()))
  rule collMatchBy(_, _, _, _, _) => undecided(unsupported(ticketHookLhs())) [owise]   // a part of another form: the gate does not read it (collHide), none reaches it
  // Each element pattern, in order, at each pair not taken yet; then the pairs left to the frames.
  rule assign(Fa, RB, OW, .List, Ts, Fs, A, M) => frames(Fa, RB, OW, Fs, Ts, A, M)
  rule assign(Fa, RB, OW, ListItem(E:KorePattern) Es, Ts, Fs, A, M) => pick(Fa, RB, OW, E, Es, Ts, .List, Fs, A, M)
  rule assign(_, _, _, _, _, _, _, M) => M [owise]
  rule pick(_, _, _, _, _, .List, _, _, _, M) => M
  rule pick(Fa, RB, OW, E:KorePattern, Es, ListItem(X) After, Before, Fs, A, M)
    => pick(Fa, RB, OW, E, Es, After, Before ListItem(X), Fs, A, assign(Fa, RB, OW, Es, Before After, Fs, pairAcc(Fa, A, E, X), M))
  rule pairAcc(Fa, A, `kore'App`(G:KoreSymbolId, Ss:KoreSorts, Ps:KorePatterns), `kore'App`(G, Ss, Xs:KorePatterns)) => matchArgs(Fa, Ps, Xs, A)
  rule pairAcc(Fa, A, E:KorePattern, _) => addMatch(Fa, A, undecided(unsupported(ticketCollArg())), E) [owise]   // a pair of another element symbol: none at one sort
  rule frames(_, _, OW, .List, .List, A, M) => mAdd(M, collDone(OW, A))
  rule [t38-no-frame-exact-size]: frames(_, _, _, .List, ListItem(_) _, _, M) => M   // a pair no element pattern takes and no frame: no valuation
  rule frames(Fa, RB, OW, ListItem(F:KorePattern), Ts, A, M) => mAdd(M, collDone(OW, addMatch(Fa, A, frameMatch(F, RB, Ts), F)))
  rule frames(Fa, RB, OW, ListItem(F:KorePattern) ListItem(F2) Fs, Ts, A, M) => frameSplit(Fa, RB, OW, F, ListItem(F2) Fs, Ts, .List, .List, A, M)
  rule frames(_, _, _, _, _, _, M) => M [owise]
  // A frame before others: each part of the pairs left, the others taking the rest (t38 (3); at the
  // library's Set, kk:t812-collection-patterns-two-frames [ruling.kore] (3): each item left in exactly
  // one frame, the splits disjoint).
  rule frameSplit(Fa, RB, OW, F:KorePattern, Fs, .List, In, Out, A, M) => frames(Fa, RB, OW, Fs, Out, addMatch(Fa, A, frameMatch(F, RB, In), F), M)
  rule [t812-frames-disjoint-split]: frameSplit(Fa, RB, OW, F:KorePattern, Fs, ListItem(X) R, In, Out, A, M)
    => frameSplit(Fa, RB, OW, F, Fs, R, In ListItem(X), Out, A, frameSplit(Fa, RB, OW, F, Fs, R, In, Out ListItem(X), A, M))
  // A frame's value: the map of its pairs; of none, the unit (t34 [ruling.kore] (2)(b)).
  rule [t38-empty-frame-unit]: frameMatch(F:KorePattern, rb(_, elemIs(U:KoreSymbolId)), .List) => matched(F |-> `kore'App`(U, .KoreSorts, .KorePatterns))
  rule [t38-frame-rest]: frameMatch(F:KorePattern, rb(G:KoreSymbolId, _), ListItem(X:KorePattern) Xs) => matched(F |-> restOf(G, X, Xs))
  rule frameMatch(_, _, _) => undecided(unsupported(ticketUnbuilt())) [owise]   // no pair, at a sort that names no unit
  rule restOf(_, X:KorePattern, .List) => X
  rule restOf(G:KoreSymbolId, X:KorePattern, ListItem(Y:KorePattern) Ys) => `kore'App`(G, .KoreSorts, `kore'Patterns`(X, `kore'Patterns`(restOf(G, Y, Ys), .KorePatterns)))
  rule restOf(_, X:KorePattern, _) => X [owise]
  // A List pattern (lane KDLISTPAT; see lhsRole). Its parts in written order (element patterns and
  // the frame), read through its unit, element and concatenation as termPairs reads T's items.
  rule listParts(Sy, At, `kore'App`(G:KoreSymbolId, .KoreSorts, Ps:KorePatterns)) => listPartsBy(lhsRole(Sy, At, G), Sy, At, `kore'App`(G, .KoreSorts, Ps))
    requires c1Sym(Sy, At, G)
  rule listParts(_, _, `kore'ElemVar`(X:KoreId, S:KoreSort)) => itemsOk(ListItem(`kore'ElemVar`(X, S)))
  rule listParts(_, _, _) => itemsNone [owise]
  rule listPartsBy(roleUnit, _, _, `kore'App`(_:KoreSymbolId, .KoreSorts, .KorePatterns)) => itemsOk(.List)
  rule listPartsBy(roleElem, _, _, P:KorePattern) => itemsOk(ListItem(P))
  rule listPartsBy(roleConcat, Sy, At, `kore'App`(_:KoreSymbolId, .KoreSorts, `kore'Patterns`(A:KorePattern, `kore'Patterns`(B:KorePattern, .KorePatterns))))
    => itemsJoin(listParts(Sy, At, A), listParts(Sy, At, B))
  rule listPartsBy(_, _, _, _) => itemsNone [owise]
  // The walk, from the front: each element pattern before the frame takes the next item (pairAcc);
  // at the frame, the element patterns after it take the last items in order and the frame the items
  // between; the one alternative's verdict is the Map matcher's (frames, frameMatch, collDone).
  rule listMatchBy(Fa, RB, OW, itemsOk(Ps), itemsOk(Ts)) => mDone(listWalk(Fa, RB, OW, Ps, Ts, acc(.Map, false, false, noWhy), mAcc(.List, noWhy)))
  rule listMatchBy(_, _, _, itemsOk(_), itemsNone) => undecided(unsupported(ticketCollArg()))
  rule listMatchBy(_, _, _, _, _) => undecided(unsupported(ticketHookLhs())) [owise]   // a part of another form: the gate does not read it (collHide), none reaches it
  rule listWalk(Fa, RB, OW, ListItem(`kore'App`(G:KoreSymbolId, Ss:KoreSorts, Xs:KorePatterns)) Ps, ListItem(X) Ts, A, M)
    => listWalk(Fa, RB, OW, Ps, Ts, pairAcc(Fa, A, `kore'App`(G, Ss, Xs), X), M)
  rule listWalk(_, _, _, ListItem(`kore'App`(_:KoreSymbolId, _:KoreSorts, _:KorePatterns)) _, .List, _, M) => M   // fewer items than element patterns: no valuation
  // No frame: the element patterns take every item, same items in the same order (t38 reason (2),
  // t34 [ruling.kore] (2)(c)); an item left over: no valuation (frames, t38-no-frame-exact-size).
  rule [t38-list-no-frame-same-order]: listWalk(Fa, RB, OW, .List, Ts, A, M) => frames(Fa, RB, OW, .List, Ts, A, M)
  rule listWalk(Fa, RB, OW, ListItem(`kore'ElemVar`(X:KoreId, S:KoreSort)) Ps, Ts, A, M) => listFrameBy(framesIn(Ps), Fa, RB, OW, `kore'ElemVar`(X, S), Ps, Ts, A, M)
  // A frame with another frame after it (kk:t812-collection-patterns-two-frames [ruling.kore] (2)):
  // the list is cut into consecutive pieces in written order, each frame a run of items, possibly
  // empty, so this frame takes each prefix of the items left, from none to all, and the walk goes on
  // with the rest, one alternative each. The last frame takes the items between (listFrame).
  rule listFrameBy(false, Fa, RB, OW, F:KorePattern, Ps, Ts, A, M) => listFrame(Fa, RB, OW, F, Ps, Ts, A, M)
  rule [t812-list-frames-cut]: listFrameBy(true, Fa, RB, OW, F:KorePattern, Ps, Ts, A, M) => listCut(Fa, RB, OW, F, Ps, .List, Ts, A, M)
  rule listCut(Fa, RB, OW, F:KorePattern, Ps, In, .List, A, M) => listWalk(Fa, RB, OW, Ps, .List, addMatch(Fa, A, frameMatch(F, RB, In), F), M)
  rule [t812-list-frame-each-cut]: listCut(Fa, RB, OW, F:KorePattern, Ps, In, ListItem(X) R, A, M)
    => listCut(Fa, RB, OW, F, Ps, In ListItem(X), R, A, listWalk(Fa, RB, OW, Ps, ListItem(X) R, addMatch(Fa, A, frameMatch(F, RB, In), F), M))
  rule framesIn(.List) => false
  rule framesIn(ListItem(`kore'ElemVar`(_:KoreId, _:KoreSort)) _) => true
  rule framesIn(ListItem(_) L) => framesIn(L) [owise]
  rule listWalk(_, _, _, _, _, _, M) => mAdd(M, undecided(unsupported(ticketUnbuilt()))) [owise]   // listParts holds element patterns and frames only: none reaches it
  // The frame: the n element patterns after it take the last n items, the frame the items between
  // (t38 [ruling] "the frame the items between", reason (4)); fewer items than those: no valuation.
  rule [t38-list-frame-between]: listFrame(Fa, RB, OW, F:KorePattern, Ps, Ts, A, M)
    => listSuffix(Fa, RB, OW, F, takeL(size(Ts) -Int size(Ps), Ts), Ps, dropL(size(Ts) -Int size(Ps), Ts), A, M)
    requires size(Ps) <=Int size(Ts)
  rule listFrame(_, _, _, _, _, _, _, M) => M [owise]
  rule listSuffix(Fa, RB, OW, F:KorePattern, Mid, ListItem(`kore'App`(G:KoreSymbolId, Ss:KoreSorts, Xs:KorePatterns)) Ps, ListItem(X) Ts, A, M)
    => listSuffix(Fa, RB, OW, F, Mid, Ps, Ts, pairAcc(Fa, A, `kore'App`(G, Ss, Xs), X), M)
  rule listSuffix(Fa, RB, OW, F:KorePattern, Mid, .List, .List, A, M) => frames(Fa, RB, OW, ListItem(F), Mid, A, M)
  rule listSuffix(_, _, _, _, _, _, _, _, M) => mAdd(M, undecided(unsupported(ticketHookLhs()))) [owise]   // a part after the last frame that is no element pattern: listFrameBy sends a frame before another frame to listCut, none reaches it
  rule takeL(N:Int, ListItem(X) L) => ListItem(X) takeL(N -Int 1, L) requires N >Int 0
  rule takeL(_, _) => .List [owise]
  rule dropL(N:Int, ListItem(_) L) => dropL(N -Int 1, L) requires N >Int 0
  rule dropL(_, L) => L [owise]
  // An alternative's verdict: an element pattern's argument apart from its pair's, no valuation
  // (the pair is not that one, t34 (2)(c)); two occurrences of a variable at apart subterms, apart
  // where the symbols on their paths are one way (oneWayIn, rule t38-pairs-one-way); else as an
  // application's (argsDone).
  rule collDone(_, acc(_, true, _, _)) => apart
  rule collDone(OW, acc(_, false, true, W)) => apartBelow(OW, W)
  rule collDone(_, acc(_, false, false, why(A:Answer))) => undecided(A)
  rule collDone(_, acc(Th, false, false, noWhy)) => matched(Th)
  rule collDone(OW, accs(As)) => mDone(collEach(OW, As, mAcc(.List, noWhy)))
  rule collEach(_, .List, M) => M
  rule collEach(OW, ListItem(A:Acc) As, M) => collEach(OW, As, mAdd(M, collDone(OW, A)))
  rule collEach(OW, ListItem(_) As, M) => collEach(OW, As, M) [owise]

  // The guarded fact (unsupported:guarded-fact, k-rust-a8's ruling of 2026-11-27). A concatenation term
  // F(A, B), F hooked SET.concat or MAP.concat at t405 [ruling.kore] (2)'s signature (c1Sym), has
  // one value wherever A and B are collections with no item (key) in common: the union
  // (kk:t35-set-concat-overlap [ruling], kk:t36-map-concat [ruling]; the hook gives F that value,
  // one element, kk:t405-hook-attribute [ruling] (A), (B), [ruling.kore] (2) and (4)). It is no
  // written sentence: where A and B share an item the hook gives F no value (t35, t36), so the fact
  // holds only under its guard, and valuesIn asks it only where no written sentence states F's one
  // value (headValueWhy). The guard is proved from the facts kore.k already reads, never from a
  // spelling: the items of A and of B, read through their unit, element and concatenation terms by
  // their hooks (collItems), are crossed pair by pair as a concatenation's are evaluated (crossAll,
  // keyBy: the matcher's apart verdict, so a written apart or one-way fact, or H1's literals of
  // different values, with each item's one value by valuesIn). Every pair apart: the guard holds,
  // noWhy. An undecided pair: its own answer (a missing fact's or a construct's
  // unsupported(..)), which is why the guard is not shown. Any other outcome, an operand no
  // collection term among them: the guard is not shown, and the head's Why stays oneValueWhy's
  // (unsupported:unstated-fact where F has no functional attribute). Overlap is not the guard's to
  // refuse: valuesIn relies on dec as the single place that refuses it. Every term valuesIn reads
  // in a run is a value the evaluation built, and dec crosses the same item (key) pairs before a
  // concatenation term stands, an item in common giving it no value (crossed, t35 and t36), so no
  // term with a shared item reaches this guard. At a cell collection's sort c1Sym admits the
  // concatenation by kk:t405-hook-attribute [ruling.kore] (5) (cellSym), so the guard reads it
  // there too, where (5) states the union at operands with no instance (key) in common; dec refuses
  // a shared instance there as well (crossed, t207-hook-at-declared-sort). A sentence that applies F is not tested here
  // (plainHook needs the context, not the facts; since HOOKSENT such a sentence blocks nothing at
  // dec's decHead either). The operands' own one value
  // is valuesInAll's, beside.
  //
  // The decided row's one value (k-rust-a8's ruling of 2026-11-28). A hook's point that a registry
  // row decides with the value 'some' states exactly one value and names none (../SCHEMA.md 2.2):
  // the operation is a function, so its application there is one element. kore.k writes that
  // decision once, in the hook's value: hookValue answers hUnnamed at the point (section 15's
  // FLOATSLICE: rule t145-mixed-formats-some-value; maxValueFloat's zero, fMaxBy, the text's own
  // statement), and hookApp writes the application itself (hookRestBy, unnamedValue). So the head's
  // one value is read from that same answer, never from a second statement of the row: F an H1 hook
  // at its signature (h1Sym, the dispatch evAppAt takes) whose value at these arguments, read as
  // hookApp reads them (hookArgs), is hUnnamed. A mutation of the row (another value, no value, a
  // residual) changes hookValue's answer, and with it this fact, at once. The fact is F's at this
  // point only: any other arguments (a variable, a value no literal, another point of the hook)
  // read another answer, and the head's Why stays oneValueWhy's. oneValueWhy cannot carry it: it
  // reads a symbol, never its arguments, and the fact holds at the point alone. As for the
  // concatenation's guard, a written sentence wins: where one states F's one value oneValueWhy
  // gives noWhy first (headGuard's first rule). Where a sentence applies F and kore.k keeps it or
  // does not read it, hookApp writes the unnamed application too (HOOKSENT, at hookBy), so such an F
  // reaches this case: the one-value fact is the hook's, which holds in every model of the text
  // without the sentence and so in every model of the text (a sentence only removes models). A
  // concatenation hook (the guard's Bool true) never answers hUnnamed, so the two
  // cases are apart by that Bool.
  rule concatGuarded(facts(_, _, _, At, Sy), F:KoreSymbolId)
    => c1SymIf(setMapConcatHook(hookOf(At, F)), Sy, At, F)
  rule setMapConcatHook(H) => H ==String "SET.concat" orBool H ==String "MAP.concat"
  // c1Sym(Sy, At, F) andBool T, T a test of F's hook name read once, one rule per value of T (ANDSC3
  // restated, kore-decls.k's header): at T false the conjunction is false whatever Bool c1Sym gives,
  // and at T true it is c1Sym's value. c1Sym is declared total, its two rules split on
  // F in_keys(Sy), and each function it reaches ends in an [owise] or splits completely over the
  // attribute lists (KoreApp items) it reads, so at values it is a Bool. Were it ever none, the
  // strict conjunction would have left the run with no answer there, so the form changes no answer
  // a run gives.
  // concatGuarded (above), unitElemHooked, rmGuarded and rmChGuarded (below) read c1Sym and then
  // their hook test, each read of hookOf(At, F) once more, as strict conjunctions; c1Sym costs some
  // hundreds of polls where the test costs one read of At. The order and the one read are cost
  // only, and no value changes (chGuarded's chHookAt is this same form).
  rule c1SymIf(true, Sy, At, F:KoreSymbolId) => c1Sym(Sy, At, F)
  rule c1SymIf(false, _, _, _) => false
  rule headValueWhy(Fa, F:KoreSymbolId, Ps:KorePatterns) => headGuard(oneValueWhy(Fa, F), concatGuarded(Fa, F), Fa, F, Ps)
  rule headGuard(noWhy, _, _, _, _) => noWhy
  rule headGuard(W, true, facts(Fu, Di, In, At, Sy), F:KoreSymbolId, `kore'Patterns`(A:KorePattern, `kore'Patterns`(B:KorePattern, .KorePatterns)))
    => guardBy(W, crossItems(facts(Fu, Di, In, At, Sy), collItems(facts(Fu, Di, In, At, Sy), collKindOf(hookOf(At, F)), A),
                                                      collItems(facts(Fu, Di, In, At, Sy), collKindOf(hookOf(At, F)), B)))
    requires W =/=K noWhy
  // Beside the unnamed value, a hook's point held past the host's allowance (pastHead, below; a8's
  // r16 ruling N3-debt (d)): one value, the entry's. Such a head (INT.pow, shl, bitRange, BYTES' pads)
  // is none of the collection or choice hooks the rules below guard. A rule's variable bound to the
  // held value keeps it (control c9750).
  rule [hook-past-one-value]: headGuard(W, false, facts(Fu, Di, In, At, Sy), F:KoreSymbolId, Ps:KorePatterns)
    => unnamedBy(W, hookUnnamedAt(h1Sym(Sy, At, F), facts(Fu, Di, In, At, Sy), F, Ps) orBool pastHead(facts(Fu, Di, In, At, Sy), F, Ps))
    requires W =/=K noWhy andBool notBool rmGuarded(facts(Fu, Di, In, At, Sy), F) andBool notBool rmChGuarded(facts(Fu, Di, In, At, Sy), F)
     andBool notBool chGuarded(facts(Fu, Di, In, At, Sy), F)   // SET.choice and MAP.choice at a collection with a member, below
     andBool notBool unitElemHooked(facts(Fu, Di, In, At, Sy), F)
     andBool notBool fnBoundAt(facts(Fu, Di, In, At, Sy), F)
  rule [t244-function-bound-step]: headGuard(W, false, facts(Fu, Di, In, At, Sy), F:KoreSymbolId, Ps:KorePatterns)
    => unnamedBy(fnBoundSome(W, someHead(true, facts(Fu, Di, In, At, Sy), F, Ps)), hookUnnamedAt(h1Sym(Sy, At, F), facts(Fu, Di, In, At, Sy), F, Ps))
    requires W =/=K noWhy andBool notBool rmGuarded(facts(Fu, Di, In, At, Sy), F) andBool notBool rmChGuarded(facts(Fu, Di, In, At, Sy), F)
     andBool notBool chGuarded(facts(Fu, Di, In, At, Sy), F)   // SET.choice and MAP.choice at a collection with a member, below
     andBool notBool unitElemHooked(facts(Fu, Di, In, At, Sy), F)   // the hook's one value at a unit or an element first, as for the range map's guarded facts
     andBool fnBoundAt(facts(Fu, Di, In, At, Sy), F)   // the function's bound at an equated term, below; a range map's guarded facts first, as written
  // RANGEMAP.choice at a range map binding a key (lane CHOICEKEYS): one value, the key the
  // interpretation chooses (kk:t469-rangemap-element-choice-writings's decided choice-key, "one of the
  // keys M binds, the same at every occurrence of M"; kk:t716-rangemap-choice-which-key (7) at two or
  // more), read as the range map's guarded fact below is, M through rmShown; at .RangeMap or a term
  // rmShown does not read, oneValueWhy's answer stands.
  rule [t716-choice-one-value]: headGuard(W, false, Fa, F:KoreSymbolId, `kore'Patterns`(M:KorePattern, .KorePatterns))
    => rmChGuardBy(W, rmShown(W, Fa, M))
    requires W =/=K noWhy andBool rmChGuarded(Fa, F) andBool notBool rmGuarded(Fa, F)   // apart by the hooks' names (one symbol has one hook); notBool rmGuarded states it, so the pair with the rule below is refuted as written
     andBool notBool unitElemHooked(Fa, F)
  // SET.choice and MAP.choice at a collection term showing a member (key) (N3S6): one value. choice of
  // a set (map) gives "an arbitrarily chosen element" ("key") of it, "the same element will always be
  // returned for the same set" (domains.md:799-801, 388-390; kk:t451-collection-member-order (1)), and
  // every reading of t451 states that at a collection of two or more it is exactly one member, the
  // same at every occurrence (t451 (2), (5), and (4): under the decided default value-order "a finite
  // collection with a member has a least one, so choice has a member to give wherever (1) speaks"); at
  // a collection of one, (1) states that member. So where the collection C has a value with a member,
  // ch(C) has exactly one value, whether or not the symbol carries functional{}() (kompile writes
  // SET.choice and MAP.choice with function{}() alone). C is read by its unit, element and
  // concatenation hooks at c1Sym's signature (collItems), as the matcher reads ch(C)'s members
  // ([t451-choice-member-match]); C's own one value is the operands' (someInAll, beside), so a term
  // C with no value is not read as having a member here. At the empty collection (t206 (4): no value
  // under the decided empty-no-value) or a term collItems does not read, oneValueWhy's answer stands.
  rule [t451-choice-one-value]: headGuard(W, false, Fa, F:KoreSymbolId, `kore'Patterns`(C:KorePattern, .KorePatterns))
    => chGuardBy(W, collItems(Fa, choiceKind(hookOf(cxAtOf(Fa), F)), C))
    requires W =/=K noWhy andBool chGuarded(Fa, F) andBool notBool rmChGuarded(Fa, F) andBool notBool rmGuarded(Fa, F)   // apart by the hooks' names
     andBool notBool unitElemHooked(Fa, F)
  rule [t469-rangemap-guarded-fact]: headGuard(W, false, Fa, F:KoreSymbolId, Ps:KorePatterns)
    => rmGuardBy(W, rmShown(W, Fa, `kore'App`(F, .KoreSorts, Ps)))
    requires W =/=K noWhy andBool rmGuarded(Fa, F) andBool notBool unitElemHooked(Fa, F)   // the range map's guarded fact, below
  rule [t405-unit-element-one-value]: headGuard(W, false, Fa, F:KoreSymbolId, _:KorePatterns) => noWhy
    requires W =/=K noWhy andBool unitElemHooked(Fa, F)   // the hook's one value at a unit or an element, below
  rule headGuard(W, _, _, _, _) => W [owise]
  rule unnamedBy(_, true) => noWhy
  rule unnamedBy(W, false) => W
  rule hookUnnamedAt(true, facts(Fu, Di, In, At, Sy), F:KoreSymbolId, Ps:KorePatterns)
    => declSilentUnn(oneValueWhy(facts(Fu, Di, In, At, Sy), F) ==K noWhy, hookOf(At, F), tokArgs(tokDomOf(At, Sy, F), tokCount(oneValueWhy(facts(Fu, Di, In, At, Sy), F) ==K noWhy, fnAttr(At, F)), hookOf(At, F),   // STR2TOK, section 17
         unnTotal(oneValueWhy(facts(Fu, Di, In, At, Sy), F) ==K noWhy, hookArgsOf(facts(Fu, Di, In, At, Sy), F, hookOf(At, F), Ps))))
  rule hookUnnamedAt(false, _, _, _) => false
  // The head's one value at a point held past the host's allowance (hPast, kore-hooks.k section 11):
  // the hook's own entry states one value there and names it (t202's power at B >= 0, t200's shift at
  // N >= 0, t201's slice at IDX, LEN >= 0, t181's fewest pad), and the predicate that answered h2Past
  // put the point inside that domain, so F(Ps) is exactly one element whether or not a sentence writes
  // F's one value (kompile writes the partial INT hooks with function{}() alone). Read from hookValue's
  // own answer at these arguments, as hookUnnamedAt reads hUnnamed's, never from a second statement of
  // the bound: a mutation of a predicate's guard moves this fact with it. Read by the head's one value
  // (headGuard, rule hook-past-one-value) and by pastRd, which reads it the same way (kore-hooks.k: a
  // hook taking such an argument answers the host-size ticket, except BYTES.concat, held in turn, and
  // BYTES.length, which reads the held length; rules bytes-concat-past-held, bytes-length-past-read);
  // it is no unnamed value, so unnamedArg, ==K and INT.add's unnamed readings never take it.
  rule hookPastAt(true, facts(Fu, Di, In, At, Sy), F:KoreSymbolId, Ps:KorePatterns)
    => hookPastBy(hookOf(At, F), hookArgsOf(facts(Fu, Di, In, At, Sy), F, hookOf(At, F), Ps))
  rule hookPastAt(false, _, _, _) => false
  // Only the hooks that can answer held past the bound are asked (pastHook), so no other head pays
  // for hookArgsOf here: those whose predicates answer h2Past, BYTES.int2bytes (hookValue's own rule
  // t180-int2bytes-past-held answers hPast) and BYTES.concat (held through its arguments' readings,
  // hargsPastCat). At any other hook neither hookValue nor pastIn answers held, so the answer is the same.
  rule pastHead(facts(Fu, Di, In, At, Sy), F:KoreSymbolId, Ps:KorePatterns) => hookPastAt(h1Sym(Sy, At, F), facts(Fu, Di, In, At, Sy), F, Ps)
    requires pastHook(hookOf(At, F))
  // LIST.make held past the allowance (MAKEGUARD, rule list-make-past-host-held): F(N, V) at an Int
  // literal N >= 0 is the one list of N items each V wherever V is one element, under every reading of
  // kk:t356-list-off-range's open points ((1); (3) and (6) open only N < 0), so the head has one value
  // there (V's own facts are read beside it, headValueAt's arguments). Read at h1Sym, the dispatch
  // ev takes to makeAt, and at makePast, the cut makeOut held the application by, never at a second
  // statement of the bound. kompile declares LIST.make function{}() alone, so no sentence states it.
  rule pastHead(facts(_, _, _, At, Sy), F:KoreSymbolId, `kore'Patterns`(N:KorePattern, `kore'Patterns`(_:KorePattern, .KorePatterns)))
    => makePastCount(h1Sym(Sy, At, F), idxOf(At, "LIST.make", N))
    requires hookOf(At, F) ==String "LIST.make"
  rule makePastCount(true, idx(N)) => 0 <=Int N andBool makePast(N)
  rule makePastCount(_, _) => false [owise]
  rule pastHead(_, _, _) => false [owise]
  rule pastHook(H) => H ==String "INT.pow" orBool H ==String "INT.shl" orBool H ==String "INT.bitRange"
    orBool H ==String "BYTES.padLeft" orBool H ==String "BYTES.padRight" orBool H ==String "BYTES.padLeftMInt" orBool H ==String "BYTES.padRightMInt"
    orBool H ==String "BYTES.int2bytes" orBool H ==String "BYTES.concat"
  rule hookPastBy(H, hargs(L)) => hookValue(H, L) ==K hPast
  rule hookPastBy(_, hargsPastCat(_)) => true   // BYTES.concat at a held operand (kore-hooks.k, bytes-concat-past-held)
  rule hookPastBy(_, _) => false [owise]
  // A hook's point no sentence describes (hDeclSilent, section 9's declSilentEv): its head has one
  // value where the one-value fact is written (one element no sentence names, t296), and none read
  // where it is not (t468's point, decided rest: a residual, not one element). Any other value is
  // read as hookUnnamedBy reads it, at that same answer.
  rule declSilentUnn(B, H, hargs(L)) => declSilentUnnV(B, hookValue(H, L))
  rule declSilentUnn(B, _, hargsJson(C:JCls)) => declSilentUnnV(B, jsonValue(C))   // JSON2String's jExt is hDeclSilent (COLLRESID3)
  rule declSilentUnn(_, H, A) => hookUnnamedBy(H, A) [owise]
  rule [t296-declared-one-unnamed-head]: declSilentUnnV(true, hDeclSilent) => true
  rule [t468-declared-none-rest-head]: declSilentUnnV(false, hDeclSilent) => false
  rule declSilentUnnV(_, V) => isUnnHVal(V) [owise]
  rule hookUnnamedBy(H, hargs(L)) => isUnnHVal(hookValue(H, L))   // hUnnamed, or FLOATZERO's hZeroAny and hF2s (section 15)
  rule hookUnnamedBy(H, hargsUnnamed) => unnValue(H) ==K hUnnamed   // at an unnamed argument (KDUNNAMED, section 11)
  rule hookUnnamedBy(_, _) => false [owise]
  rule guardBy(_, kApart) => noWhy
  rule guardBy(_, kUndec(W:Why)) => W
  rule guardBy(W, _) => W [owise]   // the guard not shown, kNoItems among them; no shared item reaches here (dec refuses it)
  // The function's bound at an equated term (lane T244STEP, k-rust-a8's ruling of 2026-11-30, route
  // (a)). A symbol f that carries function{}() has at most one value at every argument: the theory
  // holds that bound by the attribute's convention (kk:t244-eq-many-valued-no-functional [ruling.kore]
  // (1) and (5)). Where f's one equation axiom states f(X1, .., Xn) = G(X1, .., Xn) at every argument,
  // G(P1, .., Pn) denotes what f(P1, .., Pn) denotes (kk:t11-eq-applies), so it is at most one element;
  // where G carries total{}() and no function{}(), it is at least one (kk:t464-total-attribute-alone's
  // default at-least-one, totalAtLeastOne) at arguments that each have a value (someHead's walk). So
  // G(P1, .., Pn) is exactly one element, and headGuard gives it noWhy (rule t244-function-bound-step).
  // The fact is of the term, never of G: oneValueWhy cannot carry it, since noWhy there is read as
  // exactly one value at every argument (unnTotal, elemIn, valuedAt, NOMODEL (c)), and G's applications
  // that no such equation reaches (a rest default among them) are no one value. It is decided from the
  // facts alone, as the guarded facts above are: the equation axioms are read once, where the context
  // is built (ctxWith), into the items fnBoundSym(G) of the facts' first Set (read by `in` only), one
  // for each G some such f's equation names. Each condition of the ruling is a guard clause of
  // fnBoundEq (below), citing its entry:
  //   (1) the equation is one kore.k reads as stated: an equation axiom eqsOf holds, as ccKeep and
  //       hbKeep keep it (so under the current readings; errata are left out before, keptAxioms), no
  //       simplification axiom (a claim, kk:t217-simp-ens), not non-executable, with no open number
  //       (numOpen), and f's only equation axiom, so no sibling's number restricts its premise
  //       (kk:t12-eq-priority-owise [ruling.kore]); f a function symbol the evaluation reads (fnSym:
  //       declared without sort parameters, no hook, whose convention adds equations of its own and
  //       at which a written equation is refused, eqTicket);
  //   (2) its argument patterns are distinct element variables, so every sort-correct argument
  //       matches them, and its right side is G applied with no sort arguments to exactly those
  //       variables, in that order, read through the \in conjuncts \in(Xi, Vi) that name Vi for Xi
  //       (kompile's form, kk:t11-eq-applies; fnBoundRen), under an ensures \top
  //       (kk:t15-eq-ensures [ruling.kore]);
  //   (3) its condition is absent: every other conjunct of the premise is \top. A premise to be decided
  //       at the arguments needs the run's context and readings, which the facts do not hold, so a
  //       conditioned equation gives no item (the ruling's "decided true at Ps" is not read: no route,
  //       on the sound side);
  //   (4) f carries function{}(), so t244 (5)'s bound holds of it; and f is no symbol
  //       kk:t400-ctor-functional's reader's test selects (ctorSelected; one carrying function{}() is
  //       none), whose value count is t400's;
  //   (5) at headGuard: G(P1, .., Pn)'s existence by t464 (fnBoundAt's totalAtLeastOne, then
  //       someHead(true, ..)'s arguments). Where it is not shown the head's Why stays oneValueWhy's.
  rule fnBoundOf(_, _, _, .List) => .Set
  rule fnBoundOf(E, Sy, At, ListItem(F:KoreSymbolId) L) => fnBoundEq(Sy, At, F, eqsAt(E, F)) |Set fnBoundOf(E, Sy, At, L)
  rule fnBoundOf(E, Sy, At, ListItem(_) L) => fnBoundOf(E, Sy, At, L) [owise]
  rule [t244-function-bound-equation]: fnBoundEq(Sy, At, F:KoreSymbolId, ListItem(eqn(I, F, Ts:KorePatterns, P:KorePattern, Q:KorePattern, As)))
    => fnBoundRhs(Ts, fnBoundRen(conjOf(P), varNames(Ts), .Map), conjOf(Q))
    requires notBool claimAttr(As)       // (1) a claim is no sentence: kk:t217-simp-ens
     andBool notBool isNonExec(eqn(I, F, Ts, P, Q, As))                      // (1) kore.k evaluates it as stated
     andBool notBool numOpen(eqn(I, F, Ts, P, Q, As))                        // (1) its number decided: kk:t12-eq-priority-owise [ruling.kore], 5th bullet
     andBool fnSym(Sy, At, F)                                                // (1) a function the evaluation reads by its equations: no hook, whose convention adds equations of its own (kk:t405-hook-attribute [ruling.kore] (2))
     andBool distinctVars(Ts, .Set)                                          // (2) the inverse match total: kk:t11-eq-applies
     andBool fnAttr(At, F)                                                   // (4) the bound: kk:t244-eq-many-valued-no-functional [ruling.kore] (5)
     andBool notBool ctorSelected(Sy, At, F)                                 // (4) not t400's: kk:t400-ctor-functional [ruling.kore] (3)
  rule fnBoundEq(_, _, _, _) => .Set [owise]   // no equation, two or more (a sibling may restrict it), or a clause fails
  // (3): every conjunct of the premise is \top or an \in(Xi, Vi) naming the variable Vi, not itself an
  // argument variable, for the argument variable Xi of its sort, each Vi once.
  rule fnBoundRen(.List, _, M) => fnRen(M)
  rule fnBoundRen(ListItem(\top { _:KoreSort } ( )) L, Xs, M) => fnBoundRen(L, Xs, M)
  rule fnBoundRen(ListItem(\in { _:KoreSort , _:KoreSort } ( `kore'ElemVar`(X:KoreId, S:KoreSort) , `kore'ElemVar`(V:KoreId, S) )) L, Xs:Set, M:Map)
    => fnBoundRen(L, Xs, M:Map[`kore'ElemVar`(V, S) <- `kore'ElemVar`(X, S)])
    requires X in Xs:Set andBool notBool V in Xs:Set andBool notBool `kore'ElemVar`(V, S) in_keys(M:Map)
  // EQORD round 2 (ledger (37)): the binding \in(Vi, Xi), the argument variable second. \in(P, Q) is
  // \ceil(\and(P, Q)) (kk:t746-definedness-equality-membership [ruling] (1)) and \and is
  // commutative, so \in(Vi, Xi) and \in(Xi, Vi) denote one set at every valuation and the equation
  // axioms hold in the same models; a premise is no equation axiom's conclusion of kk:t12's form,
  // where alone a8's ruling of 2026-12-14 (corrected the same day) makes operand order positional.
  // The rule keys on which operand is an argument variable (in Xs), never on the written order, and
  // overlaps the rule above nowhere (that one asks its first operand in Xs and its second not).
  // Before, the mirror was a binding of another shape (fnRenNone), so t244 (5)'s bound was not read
  // and the answer was unsupported:unstated-fact where its twin is read
  // (native/controls/c8030-ctlland-t244-step-bound-dropped against
  // c11783-bound-binding-variable-second). The alternative, the
  // written order alone (mutation bound-binding-written-order), is kore.k before this rule.
  rule [bound-binding-variable-second]: fnBoundRen(ListItem(\in { _:KoreSort , _:KoreSort } ( `kore'ElemVar`(V:KoreId, S:KoreSort) , `kore'ElemVar`(X:KoreId, S) )) L, Xs:Set, M:Map)
    => fnBoundRen(L, Xs, M:Map[`kore'ElemVar`(V, S) <- `kore'ElemVar`(X, S)])
    requires X in Xs:Set andBool notBool V in Xs:Set andBool notBool `kore'ElemVar`(V, S) in_keys(M:Map)
  rule fnBoundRen(_, _, _) => fnRenNone [owise]   // a condition (3), or a binding of another shape (2)
  // (2): the right side, \and(G(W1, .., Wn), \top) (an ensures \top, kk:t15-eq-ensures) or G(W1, .., Wn),
  // whose arguments, each Vi read as its Xi, are the argument variables in their order.
  rule fnBoundRhs(Ts:KorePatterns, fnRen(M), ListItem(`kore'App`(G:KoreSymbolId, .KoreSorts, Ws:KorePatterns)))
    => #if fnRenAll(Ws, M) ==K Ts #then SetItem(fnBoundSym(G)) #else .Set #fi
  rule fnBoundRhs(Ts:KorePatterns, fnRen(M), ListItem(`kore'App`(G:KoreSymbolId, .KoreSorts, Ws:KorePatterns)) ListItem(\top { _:KoreSort } ( )))
    => #if fnRenAll(Ws, M) ==K Ts #then SetItem(fnBoundSym(G)) #else .Set #fi
  rule fnBoundRhs(_, _, _) => .Set [owise]
  rule fnRenAll(.KorePatterns, _) => .KorePatterns
  rule fnRenAll(`kore'Patterns`(W:KorePattern, Ws:KorePatterns), M:Map) => `kore'Patterns`({M:Map[W] orDefault W}:>KorePattern, fnRenAll(Ws, M))
  // (5) and the item of (1)-(4). Both operands total, so the value does not hang on whether andBool
  // reads its second.
  rule fnBoundAt(facts(Fu, _, _, At, _), G:KoreSymbolId)
    => fnBoundSym(G) in Fu                // (1)-(4), fnBoundEq
       andBool totalAtLeastOne(At, G)     // (5) at least one value: kk:t464-total-attribute-alone, default at-least-one
  rule fnBoundSome(_, noWhy) => noWhy     // every argument has a value: G(Ps) exactly one element
  rule fnBoundSome(W, _) => W [owise]     // an argument's value not shown: oneValueWhy's answer
  // The hook's one value at a unit or an element (lane C36TRACE). A term F() or F(A, B), F hooked
  // MAP.unit or MAP.element, or F() or F(A), F hooked SET.unit or SET.element, at
  // kk:t405-hook-attribute [ruling.kore] (2)'s signature or at a cell collection's sort by its (5)
  // (c1Sym, as the concatenation's guard reads it), has one value at every argument: (2) gives F the
  // operation's graph, one element at every tuple of values at which K's text states its value, and
  // K's text states the unit and the element at every argument (domains.md: .Map, |->, .Set and
  // SetItem are total); (5) states it at a cell collection's sort in so many words, the unit the
  // collection of no instance, the element at a key k and an instance c the binding of k to c (MAP),
  // at an instance c the collection of c alone (SET) (kk:t39-cell-collection-map [ruling.kore];
  // kk:c36-cell-key-twice [ruling.kore], "The collection": .AcctCellMap is the map of no binding, and
  // AcctCellMapItem(k, c) the map binding k alone to c). So it needs no guard, unlike the
  // concatenation, and it reads no argument: the arguments' own one value is valuesInAll's, beside.
  // It is no written sentence: kompile writes a cell collection's unit and element with function{}()
  // and the hook alone (c36-cell-key-twice/kore.txt:32, 56), no functional{}(), so oneValueWhy gives
  // them unsupported:unstated-fact, and without this case every step whose source or successor holds a
  // cell collection's unit or element (c36's start, <accts>(.AcctCellMap), among them) answered
  // that ticket. At the library's signature kompile writes functional{}() as well, and oneValueWhy's
  // noWhy is read first (headGuard's first rule). A concatenation is apart by headGuard's Bool, an
  // H1 hook and a RANGEMAP hook by their hooks' names.
  // At their checked signatures LIST.unit and LIST.element construct
  // exactly one list per argument tuple (t34, t564). As for SET.element,
  // this is the head fact alone. stepValuesIn still checks every argument.
  rule unitElemHooked(facts(_, _, _, At, Sy), F:KoreSymbolId)
    => c1SymIf(unitElemHook(hookOf(At, F)), Sy, At, F)   // c1Sym and the hook test, the test first (c1SymIf)
  rule unitElemHook(H) => H ==String "MAP.unit" orBool H ==String "MAP.element"
                          orBool H ==String "LIST.unit" orBool H ==String "LIST.element"
                          orBool H ==String "SET.unit" orBool H ==String "SET.element"
  // The range map's guarded fact (lane RMGUARD, k-rust-a8's ruling of 2026-11-30). A term F(R, V), F
  // hooked RANGEMAP.elementRng, or F(A, B), F hooked RANGEMAP.concat, at t405 [ruling.kore] (2)'s
  // signature (c1Sym; rmGuarded), has one value exactly where section 12 (d) computes one range map
  // from it (rmBounds and rmCross give decItems). R r|-> V at a proper Int range [I, J), I < J, is the
  // range map binding each key of [I, J) to V (kk:t469-rangemap-element-choice-writings (1); the hook
  // gives r|-> that operation, one element, kk:t405-hook-attribute [ruling.kore] (2)), and A B at range
  // maps no range of which meets one of the other is the one range map of their pairs
  // (kk:t355-rangemap-off-domain (1)). As at the concatenation's guard above, it is no written
  // sentence: at an empty or reversed range r|-> has no value ([t469-empty-range-no-value]) and at
  // meeting ranges the concatenation none ([t355-concat-overlap-no-value]), so the fact holds only
  // under its guard, and headGuard asks it only where oneValueWhy states no one value. The guard is
  // read by the rules the evaluation reads the term by, so every reading taken there (t790's range
  // constructor, rangeMark; t469's empty range; t355's overlap) moves the guard with it: the term is
  // read through its unit, element and concatenation heads at c1Sym (rmShown), an element by rmRange,
  // a concatenation by rmCat. rmRange reads only the attributes and symbols of the facts (rangeMark,
  // rmKey), so the context it is given holds the facts and no sentence (rmFactsCx); a sentence that
  // applies F is not tested here, as at the concatenation's guard (rmDecHead answers its ticket before
  // any such term stands). Any other outcome (an operand no range map term the hooks read, such as a
  // variable or a value of another head; a bound no Int literal; an empty range; meeting ranges) leaves
  // the head's Why oneValueWhy's (unsupported:unstated-fact where F has no functional attribute, as r|->
  // and the concatenation are declared); dec refuses the last two before such a term stands, so none
  // of them reaches here in a run. The operands' own one value is valuesInAll's, beside. Without this
  // case a step whose source or successor holds such a term answered unsupported:unstated-fact (lane
  // FOLLOWD's diagnosis). A RANGEMAP hook answers no hUnnamed (hookValue has no RANGEMAP row; unnValue
  // gives its ticket), so headGuard's rule for an H1 hook gave such an F its W, and the two rules are
  // apart by rmGuarded.
  rule rmGuarded(facts(_, _, _, At, Sy), F:KoreSymbolId)
    => c1SymIf(rmGuardHook(hookOf(At, F)), Sy, At, F)   // c1Sym and the hook test, the test first (c1SymIf)
  rule rmGuardHook(H) => H ==String "RANGEMAP.elementRng" orBool H ==String "RANGEMAP.concat"
  rule rmGuardBy(_, decItems(_)) => noWhy
  rule rmGuardBy(W, _) => W [owise]   // no value, or the guard not shown (a decStop)
  rule rmChGuarded(facts(_, _, _, At, Sy), F:KoreSymbolId) => c1SymIf(hookOf(At, F) ==String "RANGEMAP.choice", Sy, At, F)   // the test first (c1SymIf)
  rule rmChGuardBy(_, decItems(L)) => noWhy requires rmKeyCount(L) >Int 0
  rule rmChGuardBy(W, _) => W [owise]   // .RangeMap (no value), or M not shown
  rule chGuarded(facts(_, _, _, At, Sy), F:KoreSymbolId) => chHookAt(choiceOp(hookOf(At, F)), Sy, At, F)
  rule chGuardBy(_, itemsOk(L)) => noWhy requires size(L) >Int 0
  rule chGuardBy(W, _) => W [owise]   // the empty collection (no value), or C not read
  rule rmShown(W, facts(Fu, Di, In, At, Sy), `kore'App`(G:KoreSymbolId, .KoreSorts, Ps:KorePatterns))
    => rmShownBy(W, facts(Fu, Di, In, At, Sy), collRole(collRMap, hookOf(At, G)), Ps)
    requires c1Sym(Sy, At, G) andBool rmValAt(facts(Fu, Di, In, At, Sy), G)
  rule rmShown(W, _, _) => decStop(evStop(whyAnswer(W))) [owise]   // no range map term the hooks read: the guard not shown, the head's own answer
  rule rmShownBy(_, _, roleUnit, .KorePatterns) => decItems(.List)
  rule [t469-element-proper-range-one-value]: rmShownBy(_, Fa, roleElem, `kore'Patterns`(R:KorePattern, `kore'Patterns`(V:KorePattern, .KorePatterns)))
    => rmRange(rmFactsCx(Fa), R, V)
  rule [t355-concat-disjoint-one-value]: rmShownBy(W, Fa, roleConcat, `kore'Patterns`(A:KorePattern, `kore'Patterns`(B:KorePattern, .KorePatterns)))
    => rmCat(rmShown(W, Fa, A), rmShown(W, Fa, B))
  rule rmShownBy(W, _, _, _) => decStop(evStop(whyAnswer(W))) [owise]
  rule rmFactsCx(Fa) => ectx(Fa, .Map, .Map, .Set, .List, .Set)
  // The items of a collection term (the keys of a map's pairs), read by the hooks of its unit,
  // element and concatenation symbols at c1Sym's signature; itemsNone at any other pattern (a
  // variable, an unnamed value, a symbol of another hook), where no item is known.
  rule collItems(facts(Fu, Di, In, At, Sy), K, `kore'App`(G:KoreSymbolId, .KoreSorts, Ps:KorePatterns))
    => itemsBy(facts(Fu, Di, In, At, Sy), K, collRole(K, hookOf(At, G)), Ps)
    requires c1Sym(Sy, At, G)
  rule collItems(_, _, _) => itemsNone [owise]
  rule itemsBy(_, _, roleUnit, .KorePatterns) => itemsOk(.List)
  rule itemsBy(_, collSet, roleElem, `kore'Patterns`(E:KorePattern, .KorePatterns)) => itemsOk(ListItem(E))
  rule itemsBy(_, collMap, roleElem, `kore'Patterns`(Kk:KorePattern, `kore'Patterns`(_:KorePattern, .KorePatterns))) => itemsOk(ListItem(Kk))
  rule itemsBy(Fa, K, roleConcat, `kore'Patterns`(A:KorePattern, `kore'Patterns`(B:KorePattern, .KorePatterns)))
    => itemsJoin(collItems(Fa, K, A), collItems(Fa, K, B))
  rule itemsBy(_, _, _, _) => itemsNone [owise]
  rule itemsJoin(itemsOk(L1), itemsOk(L2)) => itemsOk(L1 L2)
  rule itemsJoin(_, _) => itemsNone [owise]
  rule crossItems(Fa, itemsOk(L1), itemsOk(L2)) => crossAll(Fa, L1, L2)
  rule crossItems(_, _, _) => kNoItems [owise]

  // A value computed from a collection's items (lane RESID2): LIST.size, LIST.get, LIST.update and
  // LIST.range (listBy), MAP.lookup (lookupDec) and SET.choice and MAP.choice (choiceDec, section
  // 12b). Each reads its collection's items and its other arguments as evaluated values. One of them
  // may be, or hold, a residual of unknown definedness R (t13's rest, a hook's rest; section 8's
  // pResid): one element in some interpretations, none in others. Where R denotes nothing, the
  // element, pair or argument holding it denotes nothing (a symbol applied to the empty set gives the
  // empty set), so the collection, and the hook's application to it, denotes nothing too. A value V
  // that holds R (an application path down to it) denotes nothing exactly there, so V is the
  // application in every model: size's Int, an item get gives that is not R, an update that
  // replaces R, a range that cuts R off, a lookup of another key or a choice of another key does
  // not hold it, and denotes its element also where the application has none. Such a value is
  // conditioned on R's definedness, which kore.k does not write: silentAnswer, as at a step whose
  // successor drops R (residsKeptWhy, section 8, whose allHeldIn this reads). No value (an index off
  // the list, a key no key of the map) is none in every model and passes, as does every stop
  // (the fork that marks R among them) but an unwritable end (keptStop, below). A collection term that stands (standing) and LIST.push hold
  // every item they read, and are not read here. A residual whose definedness is decided
  // (resDefined: one element in every model, section 7's classes) denotes something wherever the
  // application does, and is not read (unknownResids), as at a step.
  // keptOf is the one check (lane RESID3): a value that replaces an application must hold every
  // residual of unknown definedness its arguments' values hold. It is read where a value is chosen
  // from arguments read as values without their one-value facts: the collection hooks above and
  // KEQUAL.ite (iteKept, section 16), and SUBSTITUTION.substOne and substMany (substAt, SUBSTSLICE),
  // whose value is T's walk and holds the replacement A only where B occurs free in T (lane DEFDROP).
  // What a value must hold (keptResids, below; lane DEFDROP): every part of an argument's value whose
  // definedness kore.k has not established, which is more than the marked residuals. A \dv with no
  // one-value fact (litWhy not noWhy: a \dv no literal of its sort, dvLitNone, which only the
  // text's own sentences constrain under kk:t405-hook-attribute (11)-(13) and
  // kk:t815-dv-outside-domain's no-sentence, or one whose literal kore.k does not read) may denote no
  // element in some model, and the application holding it denotes nothing there (kk:t30-hooks-strict:
  // a symbol's interpretation is extended to sets pointwise, so its application to the empty set is
  // empty), so it is such a part too. Where such a \dv denotes several elements the application
  // denotes the union of its values over them, which is the dropped value's element wherever the \dv
  // has one or more, so its \ceil is the whole condition. It is read here only, never by
  // unknownResids, whose readers (a step's residsKeptWhy, dropStated, section 5a's test (2)) read a
  // held \dv a successor holds by its missing one-value fact (valuesIn) instead.
  // Elsewhere it cannot fail, so it is not wired there: a
  // constructor's value is its application to every argument's value, and the unit law drops only
  // the unit constant, which is no residual; an equation's value (apply, section 7), KEQUAL.eq and
  // .ne (keqArgs, section 11) are reached only where valuesIn finds a one-value fact of every
  // application in the arguments, which a residual of unknown definedness has none of (its symbol
  // with one would denote one element in every model); every other H1 hook needs \dv arguments
  // (argTicket), and a residual is none. ev's application rules (t405-hook-anywhere, and evParam
  // for ite at its sorts), where every such value replaces its application, do not hold the
  // arguments' values (a collection hook reads its collection through dec, ite through its own
  // three evaluations), and reading them there again would evaluate each argument twice at every
  // depth. The check is of one application's value, not of the term around it: where the rest of
  // the right side still holds R (r2(ite(true, a, R), R)), the end would carry the condition, and
  // keptOf's silentAnswer there is a weaker claim than the end (accepted as weaker-sound, a8
  // 2026-11-28; the lift is ticket unsupported:residual-kept-whole-successor). A new C1 or H-class hook, or a
  // new route by which a value replaces an application, must be wired to keptOf, or this argument
  // extended to it, in the same change: otherwise the argument lapses silently.
  rule keptOf(At, Ds, vals(ListItem(V:KorePattern))) => #if allHeldIn(At, Ds, V) #then vals(ListItem(V)) #else evStop(silentAnswer()) #fi
  rule keptOf(_, Ds, E) => keptStop(Ds, E) [owise]
  // An unwritable end (unwrAt, the writer's unwritten answer at a sort with no symbol to write a value
  // an entry states) claims that value in every model (../SCHEMA.md 2.3; OBLIGATIONS.md T3's
  // unwritable clause). Where the arguments' values hold a residual of unknown definedness, the
  // application denotes nothing in a model where the residual does (kk:t30-hooks-strict), so no value
  // is the same in every model: silentAnswer, as at a written value that drops the residual
  // (DEEPREVIEW K146). Every other stop claims nothing of every model and passes.
  rule [t30-kept-unwritable-conditioned]: keptStop(Ds, evStop(unwritable(_, _))) => evStop(silentAnswer()) requires Ds =/=K .List
  rule keptStop(_, E) => E [owise]
  // keptIn: keptOf where the run asks it, else, under pDropMark (a right side evaluated again at a
  // step, section 5b, rule [t423-cond-end-hook-dropped]), the value marked with the residuals it
  // does not hold, dropMark(V, Ds): a pattern that denotes V where each of Ds has a value and
  // nothing elsewhere, as the application does. The mark is read where a value's residuals are read
  // (unknownResids: the marked residuals; heldIn: they are held, the marked pattern denoting nothing
  // where one does), and as no value of known one-valuedness elsewhere (valuesIn, match:
  // silentAnswer, the first evaluation's answer); a step's successor is unmarked before it is a
  // state (unmark, markDs: dropSuccs, dropSorted). pDropMark is in the readings of that evaluation
  // alone, never in a run's.
  rule keptIn(At, Sg, Ds, E) => keptOf(At, Ds, E) requires notBool pDropMark in_keys(Sg)
  // DEFDROP2 (DEFDROP-10): two spellings of one \dv are one \dv (sameDv, kk:t405-hook-attribute
  // (11)), so one \ceil states the condition of both; the first met is kept (dvUniq), so a reprint
  // of a second occurrence adds no second operand.
  rule dvUniq(K, .List) => K
  rule dvUniq(K, ListItem(D:KorePattern) L) => #if sameDvIn(D, K) #then dvUniq(K, L) #else dvUniq(K ListItem(D), L) #fi
  rule dvUniq(K, ListItem(D) L) => dvUniq(K ListItem(D), L) [owise]
  rule sameDvIn(_, .List) => false
  rule sameDvIn(D:KorePattern, ListItem(E:KorePattern) L) => sameDv(D, E) orBool sameDvIn(D, L)
  rule sameDvIn(D:KorePattern, ListItem(_) L) => sameDvIn(D, L) [owise]
  rule [t423-drop-mark]: keptIn(At, Sg, Ds, vals(ListItem(V:KorePattern))) => vals(ListItem(dropMark(V, dvUniq(.List, dropsAt(At, Ds, V)))))
    requires pDropMark in_keys(Sg) andThenBool notBool allHeldIn(At, Ds, V)
  rule keptIn(At, Sg, Ds, vals(ListItem(V:KorePattern))) => vals(ListItem(V))
    requires pDropMark in_keys(Sg) andThenBool allHeldIn(At, Ds, V)
  rule keptIn(_, Sg, Ds, E) => keptStop(Ds, E) requires pDropMark in_keys(Sg) andBool notBool isOneVal(E)
  rule isOneVal(vals(ListItem(_:KorePattern))) => true
  rule isOneVal(_) => false [owise]
  rule unknownResids(Sg, dropMark(V:KorePattern, Ds)) => Ds unknownResids(Sg, V)
    requires notBool pResid(dropMark(V, Ds)) in_keys(Sg)
  rule valuesIn(_, dropMark(_:KorePattern, _)) => why(silentAnswer())
  // A mark's existence is no fact either (review COLL2R-01 and COLL2R-02, a T3 on main): dropMark(V,
  // Ds) denotes nothing where some D of Ds is empty, so "it has an element" (someIn's noWhy, read by
  // ceilOf for a \ceil, by sameSets against the empty set, by t746-in-same-term-defined for an \in,
  // and by the apartness and gate readers) holds only where every D has one. someIn's owise read the
  // mark as a pattern of no stated fact (dvValuesWhy's noWhy), so \ceil(in_keys(inj(D), M)) at a
  // step's second evaluation held in every model and the Ds were lost: the end carried no \ceil(D)
  // where D's emptiness empties the right side. The mark answers as valuesIn answers it, the first
  // evaluation's silentAnswer, so each reader keeps its ticket.
  rule [t423-drop-mark-exists-unread]: someIn(_, dropMark(_:KorePattern, _)) => why(silentAnswer())
  rule [t423-drop-mark-match]: match(_, P:KorePattern, T:KorePattern) => undecided(silentAnswer())
    requires isDropMark(P) orBool isDropMark(T) [priority(25)]
  rule isDropMark(dropMark(_:KorePattern, _)) => true
  rule isDropMark(_) => false [owise]
  rule marksIn(.List) => false
  rule marksIn(ListItem(U:KorePattern) Us) => markDs(U) =/=K .List orBool marksIn(Us)
  rule marksIn(_) => false [owise]
  rule unmark(dropMark(V:KorePattern, _)) => unmark(V)
  rule unmark(`kore'App`(F:KoreSymbolId, Ss:KoreSorts, Ps:KorePatterns)) => `kore'App`(F, Ss, unmarkAll(Ps))
  rule unmark(P:KorePattern) => P [owise]
  rule unmarkAll(.KorePatterns) => .KorePatterns
  rule unmarkAll(`kore'Patterns`(P:KorePattern, Ps:KorePatterns)) => `kore'Patterns`(unmark(P), unmarkAll(Ps))
  rule unmarkList(.List) => .List
  rule unmarkList(ListItem(U:KorePattern) Us) => ListItem(unmark(U)) unmarkList(Us)
  rule unmarkList(ListItem(X) Us) => ListItem(X) unmarkList(Us) [owise]
  rule markDs(dropMark(V:KorePattern, Ds)) => Ds markDs(V)
  rule markDs(`kore'App`(_:KoreSymbolId, _:KoreSorts, Ps:KorePatterns)) => markDsAll(Ps)
  rule markDs(_) => .List [owise]
  rule markDsAll(.KorePatterns) => .List
  rule markDsAll(`kore'Patterns`(P:KorePattern, Ps:KorePatterns)) => markDs(P) markDsAll(Ps)
  rule evResids(At, Sg, vals(ListItem(V:KorePattern))) => keptResids(At, Sg, V)
  rule evResids(_, _, _) => .List [owise]
  rule itemResids(_, _, .List) => .List
  rule itemResids(At, Sg, ListItem(pr(K:KorePattern, V:KorePattern)) Es) => keptResids(At, Sg, K) keptResids(At, Sg, V) itemResids(At, Sg, Es)
  rule itemResids(At, Sg, ListItem(P:KorePattern) Es) => keptResids(At, Sg, P) itemResids(At, Sg, Es)
  rule itemResids(At, Sg, ListItem(_) Es) => itemResids(At, Sg, Es) [owise]
  rule decResids(At, Sg, decItems(Es)) => itemResids(At, Sg, Es)
  rule decResids(_, _, _) => .List [owise]
  rule argResids(At, Sg, argVals(Vs:KorePatterns)) => keptResidsAll(At, Sg, Vs)
  rule argResids(_, _, _) => .List [owise]
  // The parts of a value of unknown definedness (lane DEFDROP, the argument above): its marked
  // residuals (unknownResids), and its \dvs with no one-value fact, walked as unknownResids walks:
  // a marked residual is read by its mark and not entered (where it has a value, so has every \dv it
  // holds: its application is strict), a dropMark by its value (its marks are unknownResids'), and
  // any other application by its arguments. A \dv's fact is valuesIn's (dvValuesWhy: litWhy of its
  // literal), one rule per answer (heldDvBy).
  rule keptResids(At, Sg, P:KorePattern) => unknownResids(Sg, P) heldDvsIn(At, Sg, P)
  rule keptResidsAll(_, _, .KorePatterns) => .List
  rule keptResidsAll(At, Sg, `kore'Patterns`(P:KorePattern, Ps:KorePatterns)) => keptResids(At, Sg, P) keptResidsAll(At, Sg, Ps)
  rule [defdrop-held-dv-kept]: heldDvsIn(At, _, \dv { S:KoreSort } ( L:KoreString )) => heldDvBy(litWhy(litOf(At, S, L)), \dv { S } ( L ))
  rule heldDvsIn(_, Sg, P:KorePattern) => .List requires pResid(P) in_keys(Sg) [priority(45)]
  rule heldDvsIn(At, Sg, dropMark(V:KorePattern, _)) => heldDvsIn(At, Sg, V)
  rule heldDvsIn(At, Sg, `kore'App`(F:KoreSymbolId, Ss:KoreSorts, Ps:KorePatterns)) => heldDvsInAll(At, Sg, Ps)
    requires notBool pResid(`kore'App`(F, Ss, Ps)) in_keys(Sg)
  rule heldDvsIn(_, _, _) => .List [owise]
  rule heldDvsInAll(_, _, .KorePatterns) => .List
  rule heldDvsInAll(At, Sg, `kore'Patterns`(P:KorePattern, Ps:KorePatterns)) => heldDvsIn(At, Sg, P) heldDvsInAll(At, Sg, Ps)
  rule heldDvBy(noWhy, _) => .List
  rule heldDvBy(why(_), D:KorePattern) => ListItem(D)
  rule heldDvBy(_, _) => .List [owise]   // Why is noWhy or why(_)
  rule lookupDec(Sg, Fa, R:KoreSort, decItems(Es), argVals(Vs:KorePatterns))
    => collChecked(Fa, Sg, Es patList(Vs), itemResids(cxAtOf(Fa), Sg, Es) keptResidsAll(cxAtOf(Fa), Sg, Vs), lookupBy(Fa, R, decItems(Es), argVals(Vs)))
  rule lookupDec(Sg, Fa, R:KoreSort, D, A) => keptIn(cxAtOf(Fa), Sg, decResids(cxAtOf(Fa), Sg, D) argResids(cxAtOf(Fa), Sg, A), lookupBy(Fa, R, D, A)) [owise]

  // M[K] (kk:t37-map-lookup-missing): the value of the pair whose key is one key with K; none where
  // every key is apart from K; an undecided pair's answer otherwise. R is the lookup's result sort.
  rule lookupBy(_, _, _, argNone) => vals(.List)
  rule lookupBy(_, _, decNone, A:EvArgs) => vals(.List) requires A =/=K argNone
  rule lookupBy(_, _, decStop(E), argVals(_)) => E
  rule lookupBy(_, _, decStop(E1), argStop(E2)) => worseEv(E1, E2)
  rule lookupBy(_, _, decItems(_), argStop(E)) => E
  rule lookupBy(Fa, R:KoreSort, decItems(Ps), argVals(`kore'Patterns`(K:KorePattern, .KorePatterns))) => lookAt(R, lookIn(Fa, Ps, K))
  rule lookupBy(_, _, _, _) => evStop(unsupported(ticketUnbuilt())) [owise]
  rule lookIn(_, .List, _) => lookNone
  rule lookIn(Fa, ListItem(pr(Ki:KorePattern, Vi:KorePattern)) Ps, K:KorePattern) => lookJoin(lookOf(keyBy(Fa, Ki, K), Vi), lookIn(Fa, Ps, K))
  rule lookIn(Fa, ListItem(_) Ps, K:KorePattern) => lookIn(Fa, Ps, K) [owise]
  rule lookOf(kSame, V:KorePattern) => lookFound(V)
  rule lookOf(kApart, _) => lookNone
  rule lookOf(kUndec(W), _) => lookUndec(W)
  rule lookJoin(lookFound(V), _) => lookFound(V)
  rule lookJoin(lookNone, L) => L
  rule lookJoin(lookUndec(_), lookFound(V)) => lookFound(V)
  rule lookJoin(lookUndec(W), lookNone) => lookUndec(W)
  rule lookJoin(lookUndec(W1), lookUndec(W2)) => lookUndec(worse(W1, W2))
  rule lookAt(_, lookFound(V:KorePattern)) => vals(ListItem(V))
  rule lookAt(_, lookNone) => vals(.List)   // t37: no key of the map, no value
  rule lookAt(_, lookUndec(why(A:Answer))) => evStop(A)
  rule lookAt(_, _) => evStop(unsupported(ticketUnbuilt())) [owise]

  // LIST (node COLLSLICE, k-rust-a8's order; HOOK-PLAN 5 (b)). A List value is the finite sequence
  // kk:t34-collection-values rules: the items of its unit, element and concatenation terms in their
  // written order (dec, collList), so a nest of the concatenation or a unit among its operands
  // changes no value. The values these hooks have at t405 [ruling.kore] (2)'s signature (cSigOf):
  //   - the unit, the element and the concatenation are total: the empty sequence, the one item, the
  //     items of the first then of the second (domains.md:930-946);
  //   - size(L) is the number of L's items, an Int (1039);
  //   - L[I] is the item at I, 0-indexed from the front where I >= 0 and -1-indexed from the end where
  //     I < 0 (960-963); L[I <- V] is L with the item at I replaced by V, at 0 <= I < size(L) (974-975).
  // At an index off the list, and at L[I <- V] with a negative I within the list's length, K's text
  // states nothing: kk:t356-list-off-range's points, read at the registry's decided default no-value
  // (parameter list-off-range; native/DEFAULTS.toml), each in a labelled rule of its own: L[I] off
  // the list (t356-list-get-off-range), L[I <- V] off the list (t356-list-update-off-range), and
  // L[I <- V] at -size(L) <= I < 0 (t356-list-update-from-back), where the reading from-back-update
  // gives the item at size(L) + I replaced. The index is read as a literal of Int (litOf, t405
  // [ruling.kore] (3)); at another value, or a \dv with no Int literal, the application is held
  // (evCollHeld, collRestBy below; lane COLLRESID); a \dv whose text kore.k does not decode keeps the
  // hook's literal ticket, as at H1's hooks.
  // L[I <- V]'s value is written as L's own term, its element at I applied to V (replAt), so a
  // result sort other than L's is not read (the gate's ticket). A sentence that applies the symbol is
  // unsupported:hook-eq's, as at MAP.lookup.
  rule listOp(H) => H ==String "LIST.get" orBool H ==String "LIST.update" orBool H ==String "LIST.size" orBool H ==String "LIST.range"
                    orBool H ==String "LIST.updateAll" orBool H ==String "LIST.fill" orBool H ==String "LIST.getMInt" orBool H ==String "LIST.updateMInt"   // lane KDLIST, below
  rule idxOf(At, H, \dv { S:KoreSort } ( L:KoreString )) => idxLit(H, litOf(At, S, L))
  rule idxOf(_, _, _) => idxStop(evCollHeld) [owise]   // no \dv: the application held (collRestBy, lane COLLRESID)
  rule idxLit(_, dvLitInt(I)) => idx(I)
  rule idxLit(_, dvLitNone) => idxStop(evCollHeld)     // a \dv with no Int literal: the application held, as t815-hook-held
  rule idxLit(H, _) => idxStop(evStop(unsupported(litTicket(H)))) [owise]
  // K224: the items of a LIST.make application, read for a hook that computes from a list's items
  // alone and never writes the list's term (LIST.size, LIST.sizeMInt, LIST.in; itemDec's first
  // argument true). makeList(n, v) "creates a list with n elements each holding v"
  // (kk:t356-list-off-range [ruling.kore] (1)); at n >= 0 its open points, (3) to (6), bear on no
  // reading, so the value's items are n copies of v in every model, as makeOut states them, whether or
  // not the sort names the symbols to write the list. Such a hook needs the items and not a writing,
  // so it answers by value where the sort writes no list: size(mk(0, k(0))) is 0 (kk:t34-collection-values
  // (3): a List value is a sequence, LIST.size the number of its items). Read only where the
  // application is LIST.make's as ev reads it (h1Sym, c1Hook and plainHook, as makeAt's dispatch asks),
  // its arguments each denote one element in every model (makeArgsHold, below), and the length is an
  // Int literal >= 0. Every other application is read by dec, as before. A hook that writes the
  // list's term (update, range, fill, push) reads it by dec, standTerm rereading the term as dec did.
  // K224B (DEEPREVIEW V-K224, K224R-A): "n copies of v" is the value in a model only where v is one
  // element there. An application of a symbol to the empty set is the empty set (a symbol's
  // interpretation is extended to sets pointwise), so in a model where an argument denotes nothing,
  // mk(n, v) denotes nothing too (kk:t30-hooks-strict), and so do size(..) and every term holding
  // it. At n >= 1 the items hold v, but a reader of the items alone (LIST.size, LIST.in) does not read
  // v's facts; at n = 0 the items hold no argument at all. So the items stand for the application
  // only where each argument is one element in every model: where the walk a step makes of a state
  // (stepValuesInAll, section 5) finds no missing fact, each application in the argument has its
  // one-value fact (headValueAt) and each \dv its literal facts (valuesIn: a \dv holding no literal,
  // kk:t405-hook-attribute (11), has none), so by induction on the term each argument denotes one
  // element in every model. That walk passes a residual whose definedness is unknown (a marked
  // application, under t03's applied-blocks), so unknownResidsAll is read beside it: where such a
  // residual denotes nothing so does mk(0, R), which the items would hide. Anywhere else dec reads the
  // application (makeBy's own check, makeFacts below).
  rule itemDec(true, Cx, Sg, Stk, Th, `kore'App`(G:KoreSymbolId, .KoreSorts, Ps:KorePatterns))
    => makeArgsDec(evArgs(Cx, Sg, Stk, Th, Ps), Cx, Sg, Stk, Th, `kore'App`(G, .KoreSorts, Ps))
    requires hookOf(cxAt(Cx), G) ==String "LIST.make" andBool h1Sym(cxSy(Cx), cxAt(Cx), G) andBool c1Hook("LIST.make") andBool plainHook(Cx, G)
  rule itemDec(_, Cx, Sg, Stk, Th, P:KorePattern) => dec(collList, Cx, Sg, Stk, Th, P) [owise]
  rule [k224b-make-args-hold]: makeArgsHold(Cx, Sg, Ps:KorePatterns) => unknownResidsAll(Sg, Ps) ==K .List andBool stepValuesInAll(cxFa(Cx), Sg, Ps) ==K noWhy
  rule makeArgsDec(argVals(`kore'Patterns`(N:KorePattern, `kore'Patterns`(V:KorePattern, .KorePatterns))), Cx, Sg, Stk, Th, P:KorePattern)
    => makeItems(idxOf(cxAt(Cx), "LIST.make", N), V, makeArgsHold(Cx, Sg, `kore'Patterns`(N, `kore'Patterns`(V, .KorePatterns))), Cx, Sg, Stk, Th, P)
  rule makeArgsDec(_, Cx, Sg, Stk, Th, P:KorePattern) => dec(collList, Cx, Sg, Stk, Th, P) [owise]
  // MAKEGUARD: a variable whose bound value is a LIST.make application held past hostIntBits (rule
  // list-make-past-host-held; a rule's left side binds it, c(L) => e(size(L))) is read as that
  // application, as dec reads a bound variable's value (ev, then decVal): the value is the held
  // pattern F(N, V) itself, which denotes what the application denotes in every model, so reading
  // its count and arguments where they stand reads the same element. Only that held form is taken,
  // so every other bound value is read by dec, as before.
  rule [list-size-past-host-bound]: itemDec(true, Cx, Sg, Stk, Th, `kore'ElemVar`(X:KoreId, S:KoreSort))
    => itemDec(true, Cx, Sg, Stk, Th, {Th:Map [ `kore'ElemVar`(X, S) ]}:>KorePattern)
    requires `kore'ElemVar`(X, S) in_keys(Th) andThenBool heldMakePast(Cx, Th:Map [ `kore'ElemVar`(X, S) ])
  rule heldMakePast(Cx, `kore'App`(G:KoreSymbolId, .KoreSorts, `kore'Patterns`(N:KorePattern, `kore'Patterns`(_:KorePattern, .KorePatterns))))
    => makePastCount(h1Sym(cxSy(Cx), cxAt(Cx), G), idxOf(cxAt(Cx), "LIST.make", N))
    requires hookOf(cxAt(Cx), G) ==String "LIST.make"
  rule heldMakePast(_, _) => false [owise]
  // Lane COLL (ledger (38)): a bound value that is a LIST.concat application with a LIST.make held past
  // hostIntBits among its operands (r(6, L) => r(1, cat(L, el(a))) from r(6, make(2^31, a)): the
  // successor's list is held as written, cat(make(2^31, a), el(a)), since its operand is) is read as
  // that application, as the held application alone is (rule list-size-past-host-bound): the held
  // pattern is the application itself, so reading its operands where they stand reads the same element.
  // itemDec then reads the concatenation by its operands (rule list-tally-concat).
  rule heldMakePast(Cx, `kore'App`(G:KoreSymbolId, .KoreSorts, `kore'Patterns`(A:KorePattern, `kore'Patterns`(B:KorePattern, .KorePatterns))))
    => heldMakePast(Cx, A) orBool heldMakePast(Cx, B)
    requires hookOf(cxAt(Cx), G) ==String "LIST.concat" andBool h1Sym(cxSy(Cx), cxAt(Cx), G)
  // The items the readers of a list's items alone take (LIST.size, LIST.sizeMInt, LIST.in; itemDec's
  // first argument true) are never built (lane COLL, ledger (44), and MAKEGUARD's (38)): the reader is
  // given the list's number of items and the items it holds, each once, decTally(N, Es). Its argument:
  // under makeArgsHold (N and V each one element in every model), makeList(N, V) is the one list of N
  // items each V (kk:t356-list-off-range [ruling.kore] (1), at every N >= 0), and a List value is a
  // sequence (kk:t34-collection-values (3)), so:
  //   - its LIST.size is N, the number of its items (t34 (3));
  //   - its LIST.sizeMInt is N at the width (kk:t456-list-mint-variants-off-range (4), the count of its
  //     items), read where it is at most 2^W - 1 and none past that, as at any list (sizeMIntOut);
  //   - an element E is in it exactly where E is in the list of its one item V, at N >= 1, and in none
  //     at N = 0: LIST.in tests E against the list's items (kk:t504's [t504-list-in]), and N copies of V
  //     hold the one item V, so the test against each item is the test against V. madeOnce(N, V) is
  //     that item, ListItem(V) at N >= 1 and none at N = 0.
  // V's facts are those makeArgsHold read, so the items' residuals and drops are none here (each
  // reader still passes the items through collChecked, as at decItems). Where V may be empty the
  // premise fails and dec reads the application as before (makeItems' [owise]). Before, below the cut
  // the items were the host's makeList(N, V) (N items built: size(make(10^5, a)) ran out of memory,
  // ledger (44)), and past it LIST.sizeMInt and LIST.in answered the host-size ticket. The cut,
  // makePast, still bounds every writing of the list (makeOut) and the held application's one value
  // (pastHead); a reader of the items alone needs no writing, at any count.
  rule [k224-make-items-read]: makeItems(idx(N), V:KorePattern, true, _, _, _, _, _) => decTally(N, madeOnce(N, V)) requires 0 <=Int N
  rule makeItems(_, _, _, Cx, Sg, Stk, Th, P:KorePattern) => dec(collList, Cx, Sg, Stk, Th, P) [owise]
  rule madeOnce(N, V:KorePattern) => ListItem(V) requires N >Int 0
  rule madeOnce(_, _) => .List [owise]
  // Lane COLL (ledger (38)): a concatenation with a LIST.make application on its spine, read for the
  // items alone, is read by its operands: LIST.concat has a value at every two lists, the concatenation
  // of the two sequences (kk:t34-collection-values [ruling.kore] (2)(b)), so its number of items is the
  // sum of theirs and it holds exactly the items either holds. Each operand is read as itemDec reads a
  // list (a LIST.make application by its count, any other by dec, as before); only where both give
  // their items (decTally or decItems) is the tally summed, and anything else reads the whole
  // application by dec, as before (tallyCat's [owise]). The items each operand holds are passed on, so
  // the readers check each one's facts and residuals (collChecked) as at decItems. Only a concatenation
  // with a LIST.make application on its spine (madeIn) is read so, so no other list changes its route.
  rule [list-tally-concat]: itemDec(true, Cx, Sg, Stk, Th, `kore'App`(G:KoreSymbolId, .KoreSorts, `kore'Patterns`(A:KorePattern, `kore'Patterns`(B:KorePattern, .KorePatterns))))
    => tallyCat(itemDec(true, Cx, Sg, Stk, Th, A), itemDec(true, Cx, Sg, Stk, Th, B), Cx, Sg, Stk, Th, `kore'App`(G, .KoreSorts, `kore'Patterns`(A, `kore'Patterns`(B, .KorePatterns))))
    requires hookOf(cxAt(Cx), G) ==String "LIST.concat" andBool h1Sym(cxSy(Cx), cxAt(Cx), G) andBool c1Hook("LIST.concat") andBool plainHook(Cx, G)
     andBool (madeIn(Cx, Th, A) orBool madeIn(Cx, Th, B))
  rule tallyCat(decTally(N1, E1), decTally(N2, E2), _, _, _, _, _) => decTally(N1 +Int N2, E1 E2)
  rule tallyCat(decTally(N1, E1), decItems(E2), _, _, _, _, _) => decTally(N1 +Int size(E2), E1 E2)
  rule tallyCat(decItems(E1), decTally(N2, E2), _, _, _, _, _) => decTally(size(E1) +Int N2, E1 E2)
  rule tallyCat(_, _, Cx, Sg, Stk, Th, P:KorePattern) => dec(collList, Cx, Sg, Stk, Th, P) [owise]
  rule madeIn(Cx, _, `kore'App`(G:KoreSymbolId, .KoreSorts, `kore'Patterns`(_:KorePattern, `kore'Patterns`(_:KorePattern, .KorePatterns))))
    => true
    requires hookOf(cxAt(Cx), G) ==String "LIST.make" andBool h1Sym(cxSy(Cx), cxAt(Cx), G)
  rule madeIn(Cx, Th, `kore'App`(G:KoreSymbolId, .KoreSorts, `kore'Patterns`(A:KorePattern, `kore'Patterns`(B:KorePattern, .KorePatterns))))
    => madeIn(Cx, Th, A) orBool madeIn(Cx, Th, B)
    requires hookOf(cxAt(Cx), G) ==String "LIST.concat" andBool h1Sym(cxSy(Cx), cxAt(Cx), G)
  rule madeIn(Cx, Th, `kore'ElemVar`(X:KoreId, S:KoreSort)) => heldMakePast(Cx, Th:Map [ `kore'ElemVar`(X, S) ])
    requires `kore'ElemVar`(X, S) in_keys(Th)
  rule madeIn(_, _, _) => false [owise]
  // Lane COLL (ledger (38)): LIST.get at a list held past hostIntBits (a LIST.make application, or a
  // variable bound to one, heldPastIn) reads the list as the readers of its items alone do (itemDec,
  // above), since every item of make(N, V) is V: L[i] is the element at offset i, from the front at
  // i >= 0 and from the end at i < 0 (kk:t356-list-off-range reason (1), domains.md:960-963), and at
  // 0 <= i < N or -N <= i < 0 that element is V (t356 [ruling.kore] (1): n elements each holding v),
  // one element by makeArgsHold. Off the list the answer is getAt's (t356's decided no-value), read at
  // the count N (getTallyAt). Any other list is read by dec, as before.
  rule listAt(H, true, Cx, Sg, Stk, Th, F:KoreSymbolId, `kore'Patterns`(L:KorePattern, Ps:KorePatterns))
    => listBy(H, Cx, Sg, Stk, Th, F, L, itemDec(H ==String "LIST.size" orBool (H ==String "LIST.get" andBool heldPastIn(Cx, Th, L)), Cx, Sg, Stk, Th, L), evArgs(Cx, Sg, Stk, Th, Ps))
  rule heldPastIn(Cx, Th, `kore'ElemVar`(X:KoreId, S:KoreSort)) => heldMakePast(Cx, Th:Map [ `kore'ElemVar`(X, S) ])
    requires `kore'ElemVar`(X, S) in_keys(Th)
  rule heldPastIn(Cx, _, P:KorePattern) => heldMakePast(Cx, P) [owise]
  rule listAt(_, _, _, _, _, _, _, _) => evStop(unsupported(ticketUnbuilt())) [owise]   // one list argument, by the signature: none reaches it
  rule listBy(_, _, _, _, _, _, _, _, argNone) => vals(.List)
  rule listBy(_, _, _, _, _, _, _, decNone, A:EvArgs) => vals(.List) requires A =/=K argNone
  rule listBy(_, _, _, _, _, _, _, decStop(E), argVals(_)) => E
  rule listBy(_, _, _, _, _, _, _, decStop(E1), argStop(E2)) => worseEv(E1, E2)
  rule listBy(_, _, _, _, _, _, _, decItems(_), argStop(E)) => E
  // A list known by its number of items and the items it holds (decTally: makeItems, tallyCat): LIST.size
  // is that number (kk:t34-collection-values (3)), written as listVal writes LIST.size's value, with
  // the items' facts and residuals read as at decItems (collChecked). LIST.get reads one only where
  // the list is held past hostIntBits (listAt, heldPastIn): where every item is the one item V, the
  // element at an offset within the list is V, off it getAt's answer (getTallyAt); where the items
  // differ, the offset's item is not known from the tally, and the answer is the ticket dec gives at a
  // held application (ticketCollArg). No other hook reads an itemDec at listAt.
  rule [list-size-count-read]: listBy(H, Cx, Sg, _, _, F:KoreSymbolId, _, decTally(N, Es), argVals(.KorePatterns))
    => collChecked(cxFa(Cx), Sg, Es, itemResids(cxAt(Cx), Sg, Es), declEv(cxSy(Cx)::Map [ F ] orDefault F, vals(ListItem(intDv(resultIn(cxSy(Cx)::Map [ F ] orDefault F), N)))))
    requires H ==String "LIST.size"
  rule [list-get-past-host-item]: listBy(H, Cx, Sg, _, _, _, _, decTally(N, ListItem(V:KorePattern)), argVals(`kore'Patterns`(I:KorePattern, .KorePatterns)))
    => collChecked(cxFa(Cx), Sg, ListItem(V), itemResids(cxAt(Cx), Sg, ListItem(V)), getTallyAt(idxOf(cxAt(Cx), "LIST.get", I), N, V))
    requires H ==String "LIST.get"
  rule listBy(H, _, _, _, _, _, _, decTally(_, Es), argVals(_)) => evStop(unsupported(ticketCollArg()))
    requires H ==String "LIST.get" andBool size(Es) =/=Int 1
  rule listBy(_, _, _, _, _, _, _, decTally(_, _), argStop(E)) => E
  rule getTallyAt(idxStop(E), _, _) => E
  rule getTallyAt(idx(I), N, V:KorePattern) => vals(ListItem(V)) requires (0 <=Int I andBool I <Int N) orBool (I <Int 0 andBool 0 <=Int N +Int I)
  rule getTallyAt(idx(I), N, _) => getAt(idx(I), .List) requires (0 <=Int I andBool N <=Int I) orBool (I <Int 0 andBool N +Int I <Int 0)   // off the list: t356-list-get-off-range's answer
  rule getTallyAt(_, _, _) => evStop(unsupported(ticketUnbuilt())) [owise]   // the two above cover every idx: none reaches it
  rule listBy(H, Cx, Sg, Stk, Th, F:KoreSymbolId, L:KorePattern, decItems(Es), argVals(Vs:KorePatterns))
    => droppedHeldBy(listKept(H, Cx, Es, Vs), Cx, Sg, Stk, Th, F, L, Vs, Es listDropArgs(H, Vs),
                     itemResids(cxAt(Cx), Sg, Es) listArgResids(H, cxAt(Cx), Sg, Vs),
                     collRestBy(listVal(H, Cx, Sg, Stk, Th, F, L, Es, Vs), Cx, Sg, Stk, Th, F, L, Vs))
  rule listBy(_, _, _, _, _, _, _, _, _) => evStop(unsupported(ticketUnbuilt())) [owise]
  // An unwritable value that holds no item a missing fact speaks of (lane HELDDV; a8's ruling for the
  // owed miss at c10156, KILLERS AB5). K224C (collChecked, below) answers the missing fact's ticket
  // wherever an item of an unwritable value lacks a fact, since unwritable(S, E) claims a value in
  // every model and an item that denotes nothing makes the application denote nothing
  // (kk:t30-hooks-strict). Where the value is known item by item and holds none of those items, the
  // application is more than that ticket says. LIST.range at Int literal indices within the list keeps
  // exactly the items A to N - B - 1 (kk:t356-list-off-range [ruling.kore] (1); listKept, below), a
  // list fixed by its count and the kept items alone, whatever element a dropped item denotes. A
  // symbol's interpretation is extended to sets pointwise, so at a tuple of elements of the arguments
  // the application is that one list where each kept item and each index is one element (keptHold:
  // the walk a step makes finds no missing fact and no residual of unknown definedness, as at
  // makeArgsHold), and the union over every element of a dropped item is that same list. So the
  // application is one element where every dropped item has an element and none where one is empty:
  // none or one element in every model, whatever a dropped item's elements are (a held \dv no sentence
  // constrains, kk:t405-hook-attribute (11), may denote two). That is a residual of unknown
  // definedness, the application itself carried as collRestBy carries a rest point (the same
  // application, F at the list's term as it stands and the other arguments' values, so that the mark's
  // key is one term on both runs; collResidBy). Its definedness is then read where every residual's is:
  // under t03's decided applied-blocks a successor holding it denotes the successors in every model
  // (residStepBy), and one apart from every left side is final, so go => r(range(el(k(D)), 1, 0)) ends
  // at finals [r(range(el(k(D)), 1, 0))], the right side as written, which no constructor term writes
  // where L has no unit symbol (control c10800); under undefined-rhs-does-not-block the step splits on
  // its \ceil ([t03-rhs-undefined-split]). A kept item that lacks a fact, an index that is no literal,
  // a marked residual among the items (keptIn's), or any other hook keeps K224C's ticket (where the
  // kept item holds the held \dv the value is one list for each of its elements, not one; no control
  // holds that case, since range(make(3, k(D)), 0, 1) after a step stops earlier, at another ticket).
  rule [unwritable-dropped-items-residual]: droppedHeldBy(itemsKept(Ks), Cx, Sg, Stk, Th, F:KoreSymbolId, L:KorePattern, Vs:KorePatterns, Es, _, evStop(unwritable(S, A)))
    => collResidBy(pResid(`kore'App`(F, .KoreSorts, `kore'Patterns`(standTerm(collList, Cx, Sg, Stk, Th, L), Vs))) in_keys(Sg),
                   F, `kore'Patterns`(standTerm(collList, Cx, Sg, Stk, Th, L), Vs))
    requires itemsWhy(cxFa(Cx), Sg [ pBlocks <- true ], Es, evStop(unwritable(S, A))) =/=K noWhy
     andBool keptHold(cxFa(Cx), Sg, Ks patList(Vs))
  rule droppedHeldBy(_, Cx, Sg, _, _, _, _, _, Es, Ds, E) => collChecked(cxFa(Cx), Sg, Es, Ds, E) [owise]
  rule listKept("LIST.range", Cx, Es, `kore'Patterns`(A:KorePattern, `kore'Patterns`(B:KorePattern, .KorePatterns)))
    => rangeKept(idxOf(cxAt(Cx), "LIST.range", A), idxOf(cxAt(Cx), "LIST.range", B), Es)
  rule listKept(_, _, _, _) => itemsKeptAll [owise]
  rule rangeKept(idx(A), idx(B), Es) => itemsKept(range(Es, A, B)) requires 0 <=Int A andBool 0 <=Int B andBool A +Int B <=Int size(Es)
  rule rangeKept(_, _, _) => itemsKeptAll [owise]
  rule keptHold(_, _, .List) => true
  rule keptHold(Fa, Sg, ListItem(P:KorePattern) L)
    => stepValuesIn(Fa, Sg [ pBlocks <- true ], P) ==K noWhy andBool unknownResids(Sg, P) ==K .List andBool keptHold(Fa, Sg, L)
  rule keptHold(_, _, _) => false [owise]
  // updateAll writes every source item once. The source list wrapper itself need not
  // occur in the result. Only the destination can lose items, and the index is literal.
  rule listDropArgs("LIST.updateAll", _) => .List
  rule listDropArgs(_, Vs:KorePatterns) => patList(Vs) [owise]
  // As at makeBy, a fill count of zero drops the entire value argument. Its
  // literal facts belong to the copy and drop tests. Only marked residuals
  // need a separate condition there. A written fill has literal indices.
  rule listArgResids("LIST.fill", _, Sg, Vs:KorePatterns) => unknownResidsAll(Sg, Vs)
  rule listArgResids(_, At, Sg, Vs:KorePatterns) => keptResidsAll(At, Sg, Vs) [owise]
  // K224C (DEEPREVIEW V-K224B, K224B-F): the base of the unwritable claim at a collection writer
  // (LIST.range and the list hooks listVal answers, LIST.push, the total MAP and SET queries). An
  // unwritable end claims that the writer's application is, in every model, one element of its sort
  // that the text cannot write (../SCHEMA.md 2.3). The writer's value is computed from the items dec
  // read and the other arguments, and an application to the empty set is empty (a symbol's
  // interpretation is extended to sets pointwise; kk:t30-hooks-strict), so the application is one
  // element in every model only where each item and argument is: where the walk a step makes of a
  // state (stepValuesIn, section 5; itemsWhy, over each item, a Map's key and value, and each
  // collection of a query) finds no missing fact. Where it finds one (an item k(D) at a held \dv D,
  // kk:t405-hook-attribute (11): r(range(el(k(D)), 1, 0)) is empty where D is), the unwritable end is
  // the missing fact's answer (whyAnswer), which claims nothing, as makeFacts answers at LIST.make. A
  // marked residual is keptIn's (pBlocks read as applied-blocks, so the walk passes it).
  //
  // COLLWRITE5 (K228, R7B-02). A written result needs the same existence premise for
  // each item it drops. An occurrence in the result carries that item's emptiness by
  // strictness (heldIn). Otherwise an empty item makes the application empty even if
  // the writer returns a nonempty pattern, e.g. get([z,k],1), or fill(L,0,0,z).
  // In that case hold the application. No result (vals(.List)) needs no premise.
  // First let keptIn condition the result on any dropped residuals or literals.
  // heldIn reads those conditions too (dropMark). A condition on an argument
  // of a partial application need not establish the application itself.
  rule collChecked(Fa, Sg, Es, Ds, evStop(unwritable(S, A)))
    => keptIn(cxAtOf(Fa), Sg, Ds, unwrHeld(itemsWhy(Fa, Sg [ pBlocks <- true ], Es, evStop(unwritable(S, A))), evStop(unwritable(S, A))))
  rule collChecked(Fa, Sg, Es, Ds, E) => writtenHeld(Fa, Sg, Es, keptIn(cxAtOf(Fa), Sg, Ds, E)) [owise]
  rule writtenHeld(Fa, Sg, Es, vals(ListItem(T:KorePattern))) => evCollHeld
    requires itemsWhy(Fa, Sg [ pBlocks <- true ], Es, vals(ListItem(T))) =/=K noWhy
  rule writtenHeld(_, _, _, E) => E [owise]
  rule itemsWhy(_, _, .List, _) => noWhy
  rule itemsWhy(Fa, Sg, ListItem(P:KorePattern) L, E) => worse(dropWhy(cxAtOf(Fa), stepValuesIn(Fa, Sg, P), P, E), itemsWhy(Fa, Sg, L, E))
  rule itemsWhy(Fa, Sg, ListItem(pr(K:KorePattern, V:KorePattern)) L, E) => itemsWhy(Fa, Sg, ListItem(K) ListItem(V) L, E)
  rule itemsWhy(Fa, Sg, ListItem(M:List) L, E) => itemsWhy(Fa, Sg, M L, E)
  rule itemsWhy(_, _, ListItem(_) _, _) => why(unsupported(ticketUnbuilt())) [owise]
  rule dropWhy(_, noWhy, _, _) => noWhy
  rule [collwrite5-dropped-item]: dropWhy(At, why(A), P:KorePattern, E) => #if dropsArg(At, P, E) #then why(A) #else noWhy #fi
  rule [k224c-unwritable-items-hold]: unwrHeld(W, evStop(unwritable(_, _))) => evStop(whyAnswer(W)) requires W =/=K noWhy
  rule unwrHeld(_, R) => R [owise]
  // A collection hook's application kept as a pattern (lane COLLRESID), the C1 hooks' counterpart of
  // hookRestBy's evHookRest and evHookHeld at H1's (section 9). Two markers, which a point rule of
  // the hooks below may answer. collRestBy and collRestOf read these at listBy
  // and makeBy. A missing fact at writtenHeld reaches holdColl at the hook call.
  //   - evCollRest: a point whose reading is rest (kk:t13-fn-no-equation's rest at a hook: the text
  //     fixes no value and no absence there, so F(Vs) is none or one element, as each interpretation
  //     gives). The run carries the application itself, a residual of unknown definedness, through
  //     residual, as hookRestBy does at h2Rest. No decided reading of a LIST point answers it today;
  //     it is the value of every "-rest-taken" reading of kk:t356-list-off-range,
  //     kk:t799-list-fill-negative-length and kk:t456-list-mint-variants-off-range (MUTATIONS.toml),
  //     so those readings give an end by value where they gave a ticket before. The fork that
  //     residual asks for marks the application (pResid in Sg); on the rerun the same point gives
  //     evCollRest again, at the same values, and collResidBy gives the marked application as its
  //     own value, as hookAtBy does at H1's before asking the hook again.
  //   - evCollHeld: an index the text states no integer of (idxOf at a value that is no \dv, idxLit
  //     at a \dv with no Int literal, dvLitNone): the text states which item or which list F(Vs) is
  //     only as a function of that integer, so the run holds the application itself, F(Vs), with no
  //     mark, as rule t815-hook-held holds an H1 hook at a held \dv (kk:t405-hook-attribute (11); its
  //     definedness is its own, and the step reads its facts where it reads any value's). Where the
  //     text writes no rewrite axiom, the finals are exactly what the start denotes in every model,
  //     and this pattern is that start's value as written (kk:t423-unstated-fact-conditional-end (5);
  //     controls c245, c246).
  // The application is the symbol at the list's own term as it stands (standTerm, as L[I <- V]'s
  // value is written) and the other arguments' values, built by collRestOf alone, so that the
  // mark's key is one term on both runs. Every other answer passes unchanged.
  rule collKept(E) => E ==K evCollRest orBool E ==K evCollHeld
  rule collRestBy(E, Cx, Sg, Stk, Th, F:KoreSymbolId, L:KorePattern, Vs:KorePatterns)
    => collRestOf(E, Sg, F, `kore'Patterns`(standTerm(collList, Cx, Sg, Stk, Th, L), Vs))
    requires collKept(E)
  rule collRestBy(E, _, _, _, _, _, _, _) => E requires notBool collKept(E)
  // The two constant rules require collKept of their own constant, true by collKept's rule
  // (CRITPAIR5): it changes no result, and it makes each guard the complement literal of the third
  // rule's notBool collKept(E) at the same E.
  rule collRestOf(evCollRest, Sg, F:KoreSymbolId, Ps:KorePatterns) => collResidBy(pResid(`kore'App`(F, .KoreSorts, Ps)) in_keys(Sg), F, Ps)
    requires collKept(evCollRest)
  rule collRestOf(evCollHeld, _, F:KoreSymbolId, Ps:KorePatterns) => vals(ListItem(`kore'App`(F, .KoreSorts, Ps)))
    requires collKept(evCollHeld)
  rule collRestOf(E, _, _, _) => E requires notBool collKept(E)
  rule collResidBy(true, F:KoreSymbolId, Ps:KorePatterns) => vals(ListItem(`kore'App`(F, .KoreSorts, Ps)))
  rule collResidBy(false, F:KoreSymbolId, Ps:KorePatterns) => residual(F, Ps, resUnknown)
  rule listVal("LIST.size", Cx, _, _, _, F:KoreSymbolId, _, Es, .KorePatterns) => declEv(cxSy(Cx)::Map [ F ] orDefault F, vals(ListItem(intDv(resultIn(cxSy(Cx)::Map [ F ] orDefault F), size(Es)::Int))))
    requires F in_keys(cxSy(Cx))   // declEv: hookApp's comment (CASTS2)
  rule listVal("LIST.get", Cx, _, _, _, _, _, Es, `kore'Patterns`(I:KorePattern, .KorePatterns)) => getAt(idxOf(cxAt(Cx), "LIST.get", I), Es)
  rule listVal("LIST.update", Cx, Sg, Stk, Th, F:KoreSymbolId, L:KorePattern, Es, `kore'Patterns`(I:KorePattern, `kore'Patterns`(V:KorePattern, .KorePatterns)))
    => updAt(idxOf(cxAt(Cx), "LIST.update", I), Es, cxAt(Cx), standTerm(collList, Cx, Sg, Stk, Th, L), V)
    requires F in_keys(cxSy(Cx)) andBool sameAsFirst(cxSy(Cx)::Map [ F ] orDefault F)
  rule listVal("LIST.update", Cx, _, _, _, F:KoreSymbolId, _, _, `kore'Patterns`(_:KorePattern, `kore'Patterns`(_:KorePattern, .KorePatterns)))
    => evStop(unsupported(ticketHook()))   // a result sort other than the list's
    requires notBool (F in_keys(cxSy(Cx)) andBool sameAsFirst(cxSy(Cx)::Map [ F ] orDefault F))
  rule listVal("LIST.range", Cx, Sg, Stk, Th, F:KoreSymbolId, L:KorePattern, Es, `kore'Patterns`(A:KorePattern, `kore'Patterns`(B:KorePattern, .KorePatterns)))
    => rangeSorted(Cx, resultAt(cxSy(Cx), F), Es, idxOf(cxAt(Cx), "LIST.range", A), idxOf(cxAt(Cx), "LIST.range", B),   // the kept part's sort (rangeSorted, below; COLLWRITE4)
         rangeAt(idxOf(cxAt(Cx), "LIST.range", A), idxOf(cxAt(Cx), "LIST.range", B), size(Es)::Int, Cx, resultAt(cxSy(Cx), F), standTerm(collList, Cx, Sg, Stk, Th, L)))
    requires sameFirstAt(cxSy(Cx), F)
  // COLLWRITE4 (R7B-03): rangeAt keeps the part of L's term that writes the items A to N - B - 1, and
  // that part is a pattern of its own head's sort. A concatenation whose operands are of another
  // list sort (cat : B x B -> A, hooked LIST.concat) has parts of that other sort, so the kept part
  // eb(k) of B is no pattern of the result sort A, and the final denotes a set of another carrier
  // (COLLWRITE2's root check answers unsupported:end-ill-formed-final there). The value itself is stated by
  // kk:t356-list-off-range (1): the list of exactly those items, which dec read as Es. So where the
  // kept part's head has another result sort than S, the value is written from those items at S
  // (collOut, by the role symbols of S's own hooks), and where S has no writer of the roles it needs,
  // the unwritable end that entry states (unwrAt, as at rangeOut's empty range). Every other answer
  // passes unchanged.
  rule [collwrite4-range-resorted]: rangeSorted(Cx, S:KoreSort, Es, idx(A), idx(B), vals(ListItem(P:KorePattern)))
    => unwrAt(Cx, makeNeeds(size(Es) -Int A -Int B), "kk:t356-list-off-range (1)", S, collOut(Cx, collList, S, range(Es, A, B)))   // a8's merge with ENDKIND4: the roles a list of the kept items' count needs
    requires notBool termAtSort(cxSy(Cx), P, S) andBool 0 <=Int A andBool 0 <=Int B andBool A +Int B <=Int size(Es)
  rule rangeSorted(_, _, _, _, _, E) => E [owise]
  rule termAtSort(Sy, `kore'App`(G:KoreSymbolId, _:KoreSorts, _:KorePatterns), S:KoreSort) => resultAt(Sy, G) ==K S requires G in_keys(Sy)
  rule termAtSort(_, _, _) => false [owise]
  rule listVal("LIST.range", Cx, _, _, _, F:KoreSymbolId, _, _, `kore'Patterns`(_:KorePattern, `kore'Patterns`(_:KorePattern, .KorePatterns)))
    => evStop(unsupported(ticketHook()))   // a result sort other than the list's, as at LIST.update
    requires notBool sameFirstAt(cxSy(Cx), F)
  rule listVal(_, _, _, _, _, _, _, _, _) => evStop(unsupported(ticketUnbuilt())) [owise]
  rule getAt(idxStop(E), _) => E
  rule getAt(idx(I), Es) => vals(ListItem(Es:List [ I:Int ])) requires 0 <=Int I andBool I <Int size(Es)
  rule getAt(idx(I), Es) => vals(ListItem(Es:List [ size(Es) +Int I ])) requires I <Int 0 andBool 0 <=Int size(Es) +Int I
  // Off the list: from the front past its end, or from the back past its start. Each case names
  // I's sign, as the two equations before do, so the three are told apart by their literals; as a
  // size is never negative, it is the same as size(Es) <=Int I orBool size(Es) +Int I <Int 0.
  rule [t356-list-get-off-range]: getAt(idx(I), Es) => vals(.List) requires (0 <=Int I andBool size(Es) <=Int I) orBool (I <Int 0 andBool size(Es) +Int I <Int 0)
  rule updAt(idxStop(E), _, _, _, _) => E
  rule updAt(idx(I), Es, At, T:KorePattern, V:KorePattern) => vals(ListItem(replOut(replAt(At, T, I, V)))) requires 0 <=Int I andBool I <Int size(Es)
  rule [t356-list-update-from-back]: updAt(idx(I), Es, _, _, _) => vals(.List) requires I <Int 0 andBool 0 <=Int size(Es) +Int I
  rule [t356-list-update-off-range]: updAt(idx(I), Es, _, _, _) => vals(.List) requires (0 <=Int I andBool size(Es) <=Int I) orBool (I <Int 0 andBool size(Es) +Int I <Int 0)   // as getAt's
  rule sameAsFirst(sym(_, `kore'Sorts`(A:KoreSort, _:KoreSorts), R:KoreSort, _)) => A ==K R
  rule sameAsFirst(_) => false [owise]
  // A list term with the element at index N (counted over its items in order) applied to V: repl(T, M),
  // M what is left of N after T's items (negative once the element is met).
  rule replAt(At, `kore'App`(G:KoreSymbolId, .KoreSorts, Ps:KorePatterns), N, V:KorePattern) => replBy(collRole(collList, hookOf(At, G)), At, G, Ps, N, V)
  rule replAt(_, P:KorePattern, N, _) => repl(P, N) [owise]
  rule replBy(roleElem, _, G:KoreSymbolId, _, 0, V:KorePattern) => repl(`kore'App`(G, .KoreSorts, `kore'Patterns`(V, .KorePatterns)), -1)
  rule replBy(roleElem, _, G:KoreSymbolId, Ps:KorePatterns, N, _) => repl(`kore'App`(G, .KoreSorts, Ps), N -Int 1) requires N =/=Int 0
  rule replBy(roleConcat, At, G:KoreSymbolId, `kore'Patterns`(A:KorePattern, `kore'Patterns`(B:KorePattern, .KorePatterns)), N, V:KorePattern)
    => replCat(G, replAt(At, A, N, V), At, B, V)
  rule replBy(_, _, G:KoreSymbolId, Ps:KorePatterns, N, _) => repl(`kore'App`(G, .KoreSorts, Ps), N) [owise]   // the unit
  rule replCat(G:KoreSymbolId, repl(A:KorePattern, N), At, B:KorePattern, V:KorePattern) => replJoin(G, A, replAt(At, B, N, V))
  rule replCat(_, R, _, _, _) => R [owise]
  rule replJoin(G:KoreSymbolId, A:KorePattern, repl(B:KorePattern, N)) => repl(`kore'App`(G, .KoreSorts, `kore'Patterns`(A, `kore'Patterns`(B, .KorePatterns))), N)
  rule replJoin(_, A:KorePattern, _) => repl(A, -1) [owise]
  rule replOut(repl(P:KorePattern, _)) => P

  // LIST.range and LIST.push (domains.md:949-956, 1010-1018), at t405 [ruling.kore] (2)'s signature
  // (cSigOf), the result at the list's own sort (sameFirstAt, sameSecondAt; another result sort is
  // the gate's ticket, as at LIST.update).
  //   - range(L, A, B) removes A items from the front of L and B from the back (1012-1014): at
  //     0 <= A, 0 <= B and A + B <= size(L), the items of L at the indices A to size(L) - B - 1. Else
  //     there are not A and B items to remove, or a negative number of them, and the sentence
  //     describes no list: kk:t356-list-off-range's range points ((1) past the list, (3) at a negative
  //     count), read at the registry's decided
  //     default no-value (parameter list-off-range; native/DEFAULTS.toml), rule
  //     [t356-list-range-off-range]. from-back-update states nothing of range (t356's reading: each
  //     of the other points is what the interpretation gives), as rest.
  //   - pushList(K, L) adds K to the front of L (951), total (954): the sequence K then L's items.
  // Each value is written in the list sort's own symbols, as L[I <- V]'s is: range's as L's term with
  // the items outside the kept indices cut away (cutAt), a concatenation that keeps one operand's items
  // alone written as that operand; push's as the concatenation of the element at K and L's term. Where
  // no item is kept, the empty sequence is written as the sort's unit; the concatenation and element
  // are the sort's. Each is read by its declaration and hook, never a name nor the sort's concat{}(),
  // element{}() or unit{}() key (kk:t794-collection-sort-keys, which no convention reads for these;
  // kk:t34-collection-values [ruling.kore] (2)): a symbol hooked with the role's LIST hook, at
  // c1Sym's signature, with the sort as result (listSym, roleSym). Where the text declares none, the
  // value has no writing in the text's symbols, unsupported:list-unwritten.
  rule ticketListUnwritten() => "unsupported:list-unwritten"
  rule sameFirstAt(Sy, F:KoreSymbolId) => sameAsFirst(Sy:Map [ F ] orDefault F) requires F in_keys(Sy)
  rule sameFirstAt(_, _) => false [owise]
  rule sameSecondAt(Sy, F:KoreSymbolId) => sameSecond(Sy:Map [ F ] orDefault F) requires F in_keys(Sy)
  rule sameSecondAt(_, _) => false [owise]
  rule sameSecond(sym(_, `kore'Sorts`(_:KoreSort, `kore'Sorts`(B:KoreSort, _:KoreSorts)), R:KoreSort, _)) => B ==K R
  rule sameSecond(_) => false [owise]
  rule resultAt(Sy, F:KoreSymbolId) => resultIn(Sy:Map [ F ] orDefault F) requires F in_keys(Sy)
  rule resultAt(_, _) => kitemSort() [owise]   // F is declared wherever it is applied: none reaches it
  // At an entry that is no SymDecl, resultIn's [owise] gives kitemSort(), resultAt's own answer at an
  // absent key (CASTS2). No text reaches it: the symbol map's writer invariant beside readSentence.

  // A collection sort's unit, element or concatenation (kk:t794-collection-sort-keys, settled; a8 via
  // e5, 2026-11-30): the symbol at the sort declared with the role's hook of the sort's domain, as
  // kk:t34-collection-values [ruling.kore] (2) and kk:t405-hook-attribute [ruling.kore] (2) and (5)
  // take it, never the symbol the sort's concat{}(), element{}() or unit{}() key names: t794 states
  // that those keys state no sentence and that concat{}() and unit{}() are read by no convention (a
  // text with them removed means what it meant), and element{}() is read only by t405's tests of the
  // element's argument sorts. A symbol builds the role's value through its hook alone, so a key
  // naming a symbol of no such hook makes it no unit, element or concatenation. roleSym(Sy, At, K, S,
  // R, C) is a symbol G of the text whose hook has the role R in K (collRole) and whose result is S,
  // and where C, one at C1's signature (c1Sym) as well; noElem where the text declares none. Two
  // such symbols denote one value, the hook's, so either writes it; the one taken is the least by
  // kind, then by name (roleBefore, NAMING), so that the written term does not hang on the order of
  // the text, and whether it is read back does not hang on the names.
  // The symbols are visited in the text's order (symIds, section 2: every key of Sy once), and the
  // answer is the same for every visit order (KEYSORDER4): whether G is a candidate reads G alone,
  // roleLeast keeps the lesser of the one kept and G, and symString is one-to-one on symbol names
  // (a KoreId has no backslash, a KoreSlashId begins with one), so <String is a strict total order
  // on the candidates and the fold ends at their least whatever the order.
  // COLLWRITE (REV5-03, REV5-04): the writer applies the symbol it finds, so the symbol must be one
  // whose application the writer builds is a pattern (kore-syntax.md's conditions 1a and 1b,
  // kk:t412-ill-sorted-application): an application has its declaration's number of sort parameters
  // and arguments, each argument of its declared sort. The writers build the unit as U() at S, the
  // concatenation as C(A, B) with A and B two terms of S, and the element as E(..) with as many
  // arguments as the hook's library signature has places, never with sort parameters. A hook and a
  // result sort do not fix that: a symbol hooked LIST.unit may be declared unary, and a symbol
  // hooked LIST.concat at result S may take operands of another LIST.List sort (c1Sig's test reads
  // each place's domain, not its sort). So a candidate is kept only where its declaration has the
  // writer's shape (roleShape): unit () -> S, concatenation (S, S) -> S, element of the library
  // arity at result S, with no sort parameters. That the element's arguments, the items the
  // writer passes, have the declared argument sorts is not a property of the symbol; the end's own
  // check (wellFormedEnd, section 5) reads it on every final.
  // A candidate of the role's hook at S whose declaration has another shape writes nothing, but
  // it is still a symbol of that hook at S: where it is the only one, roleSym answers
  // elemMistyped, never noElem, and the writers answer the ticket unsupported:coll-writer-shape
  // (unwrittenBy), not their unwritten ticket. ../SCHEMA.md 2.3's unwritable stands only where
  // the text declares no symbol of that hook at S, and a term of such a symbol, applied at its own
  // argument sorts, may still denote the value (REV5-04's A(otherEl(k), otherEl(k)) at SortL).
  // The fold stays order-free: whether G is kept, and whether it fits, reads G alone; elemMistyped
  // gives way to the first fitting G (roleLeast's [owise]) and is kept over noElem only.
  rule [t794-role-by-hook]: roleSym(Sy, At, K, `kore'Sort'App`(N:KoreId, Ss:KoreSorts), R, C) => roleSymIn(Sy, At, K, `kore'Sort'App`(N, Ss), R, C, symIds(At), noElem)
  rule roleSym(_, _, _, _, _, _) => noElem [owise]   // a sort variable is no collection sort of the text's: none reaches it
  rule roleSymIn(_, _, _, _, _, _, .List, E) => E
  // COLLWRITE2's merge of KEEPS2 (a8, 2026-12-12): a symbol G is a role's writer when it carries the
  // role's hook (its one hook, or any of its hooks where they name different operations: roleHookIn,
  // KEEPS2) and its declaration has the role's shape (roleShape, COLLWRITE), both on every path. The
  // shape is read at the hook that gives G the role (roleSigOf: hookOf's where G has one operation,
  // the first of its hooks with the role otherwise); a symbol that has the role and not the shape is
  // elemMistyped (roleKept), never a writer. Check the signature only for the requested role,
  // and read the individual hooks only when hookOf gives no unique operation.
  rule [collwrite-keeps2-role-writer]: roleSymIn(Sy, At, K, S:KoreSort, R, C, ListItem(G:KoreSymbolId) L, E)
    => roleSymIn(Sy, At, K, S, R, C, L, roleKept(At, E, G, roleShape(R, S, roleSigOf(At, K, R, G), Sy:Map [ G ] orDefault G)))
    requires resultAt(Sy, G) ==K S
             andBool ((collRole(K, hookOf(At, G)) ==K R andThenBool (notBool C orElseBool c1Sym(Sy, At, G)))
                      orElseBool (hookOf(At, G) ==String "" andThenBool roleHookIn(Sy, At, K, R, C, G, hookNamesIn(attrsAt(At, G)))))
  rule roleSymIn(Sy, At, K, S:KoreSort, R, C, ListItem(_) L, E) => roleSymIn(Sy, At, K, S, R, C, L, E) [owise]
  // a8's merge of COLLWRITE and NAMING (2026-12-12): a candidate of the role and the shape is ordered
  // by NAMING's roleBefore (kind, then name); one of the role and not the shape is elemMistyped.
  rule [collwrite-role-shape]: roleKept(At, E, G:KoreSymbolId, true) => roleLeast(At, E, G)
  rule roleKept(_, noElem, _, false) => elemMistyped
  rule roleKept(_, E, _, false) => E [owise]
  rule roleShape(roleUnit, S:KoreSort, _, sym(.KoreSortVars, .KoreSorts, R:KoreSort, _)) => R ==K S
  rule roleShape(roleConcat, S:KoreSort, _, sym(.KoreSortVars, `kore'Sorts`(A:KoreSort, `kore'Sorts`(B:KoreSort, .KoreSorts)), R:KoreSort, _))
    => A ==K S andBool B ==K S andBool R ==K S
  rule roleShape(roleElem, S:KoreSort, csig(Ds:List, _), sym(.KoreSortVars, As:KoreSorts, R:KoreSort, _))
    => R ==K S andBool sortCount(As) ==Int size(Ds)
  rule roleShape(_, _, _, _) => false [owise]
  rule roleSigOf(At, _, _, G:KoreSymbolId) => cSigOf(hookOf(At, G)) requires hookOf(At, G) =/=String ""
  rule roleSigOf(At, K, R, G:KoreSymbolId) => roleSigIn(K, R, hookNamesIn(attrsAt(At, G))) [owise]
  rule roleSigIn(K, R, ListItem(H:String) _) => cSigOf(H) requires collRole(K, H) ==K R
  rule roleSigIn(K, R, ListItem(_) Hs) => roleSigIn(K, R, Hs) [owise]
  rule roleSigIn(_, _, .List) => cSigOf("")
  // KEEPS2 (ASTRAVERIFY3 REV2-04): a symbol whose hook attributes name different operations (hookOf
  // answers "" there). A symbol's operation is the set of its hook attributes: it is interpreted by each
  // known hook it carries at that hook's signature, and an unknown hook adds nothing (DECISIONS K224F's
  // K224E-B; kk:t405-hook-attribute [ruling.kore] (2)). So where one of its hooks, H, has the role R in K
  // and G's declaration is at H's signature (c1Sig at cSigOf(H)), G's application is H's value in every
  // model, which is what the role's writer must write. The other hooks only constrain G further (two
  // known hooks with different values at one tuple leave the text no model, where every value answer
  // is vacuously sound). The role and the signature are tested at the same H (roleHookIn, the second
  // disjunct of the rule above; a symbol of one hook keeps the first). A symbol of one library hook
  // beside strings that name no hook of the library is that hook's symbol by hookOf itself
  // (hookBeside, section 11), so it takes the first disjunct and is read back as its hook's term:
  // nil carrying LIST.unit and NOSUCH.hook writes the empty list and reads as it (controls
  // native/controls/c7121-keeps2-twohook-unit-writes-empty, c10941). The second disjunct is left
  // for hooks of the library naming different operations.
  rule roleHookIn(_, _, _, _, _, _, .List) => false
  rule roleHookIn(Sy, At, K, R, C, G:KoreSymbolId, ListItem(H:String) Hs)
    => (collRole(K, H) ==K R andBool (notBool C orBool c1Sig(Sy, At, Sy:Map [ G ] orDefault G, cSigOf(H)))) orElseBool roleHookIn(Sy, At, K, R, C, G, Hs)
  rule roleHookIn(Sy, At, K, R, C, G:KoreSymbolId, ListItem(_) Hs) => roleHookIn(Sy, At, K, R, C, G, Hs) [owise]
  // The names every hook attribute hook{}("H") of an attribute list writes, in the written order.
  rule hookNamesIn(.List) => .List
  rule hookNamesIn(ListItem(`kore'App`(N:KoreSymbolId, .KoreSorts, `kore'Patterns`(S:KoreString, .KorePatterns))) L) => ListItem(attrText(S)) hookNamesIn(L)   // the decoded name, as hookCand reads it (COLLWRITE attrText)
    requires N ==K #token("hook", "KoreId")
  rule hookNamesIn(ListItem(_) L) => hookNamesIn(L) [owise]
  // The ticket of a writer whose role symbols are not all found: unsupported:coll-writer-shape
  // where one of them is elemMistyped (above), its own unwritten ticket T otherwise.
  rule ticketWriterShape() => "unsupported:coll-writer-shape"
  rule unwrittenBy(T, L) => #if elemMistyped in L #then ticketWriterShape() #else T #fi
  // NAMING (R4-NAME-04; DECISIONS F2, consistent renaming): the order among the candidates is by kind
  // first, then by name. A symbol of one hook (hookOf names it) comes before one of several (KEEPS2's
  // second disjunct, hookOf ""), since every reader of a written collection term takes its symbol's
  // role from hookOf alone (collTermAt, dec, itemsBy and the rest), so a term written by a symbol of
  // several library hooks is read back as no collection term (one library hook beside foreign strings
  // is of one hook: hookBeside, section 11). Under the name order alone a renaming that put
  // a several-hook writer first (z renamed a) left the value unread, the same theory answering a
  // ticket in one spelling and k in the other. A renaming keeps each symbol's kind, so where a
  // one-hook writer exists the one taken is one, whatever the names; among one kind the least name is
  // kept, a strict total order still, so the fold ends at one candidate for every visit order.
  // The kind is roleOne: hookOf names the symbol's hook and its declaration writes exactly one hook
  // attribute. A symbol of one library hook beside a foreign string (nil carrying LIST.unit and
  // NOSUCH.hook, hookBeside) has a hook by hookOf but two hook attributes, so it is of the second kind
  // and a writer of one hook attribute is taken before it (owed-miss ledger (47), a8's ruling: the
  // comment's stated order, a writer with one hook first; c7130's zunit over nil). Before, the order
  // read hookOf alone, and its second disjunct was written without brackets around the ==Bool, which
  // parses as A ==Bool (B andBool C): true at every pair of hooked writers, so the visit order chose.
  rule roleBefore(At, G2:KoreSymbolId, G1:KoreSymbolId)
    => (roleOne(At, G2) andBool notBool roleOne(At, G1))
       orBool ((roleOne(At, G2) ==Bool roleOne(At, G1)) andBool symString(G2) <String symString(G1))
  rule roleOne(At, G:KoreSymbolId) => hookOf(At, G) =/=String "" andBool size(hookNamesIn(attrsAt(At, G))) ==Int 1
  rule roleLeast(At, elemIs(G1:KoreSymbolId), G2:KoreSymbolId) => #if roleBefore(At, G2, G1) #then elemIs(G2) #else elemIs(G1) #fi
  rule roleLeast(_, _, G:KoreSymbolId) => elemIs(G) [owise]   // the first found: roleSymIn starts at noElem, or elemMistyped
  rule listSym(Cx, S:KoreSort, R) => roleSym(cxSy(Cx), cxAt(Cx), collList, S, R, true)

  // range: the indices' literals, then the point.
  rule rangeAt(idxStop(E), _, _, _, _, _) => E
  rule rangeAt(idx(_), idxStop(E), _, _, _, _) => E
  rule rangeAt(idx(A), idx(B), N, Cx, S:KoreSort, T:KorePattern) => rangeOut(Cx, S, cutAt(cxAt(Cx), T, A, N -Int B))
    requires 0 <=Int A andBool 0 <=Int B andBool A +Int B <=Int N
  rule [t356-list-range-off-range]: rangeAt(idx(A), idx(B), N, _, _, _) => vals(.List) requires A <Int 0 orBool B <Int 0 orBool N <Int A +Int B
  rule rangeOut(_, _, cutR(slTerm(P:KorePattern), _)) => vals(ListItem(P))
  rule rangeOut(Cx, S:KoreSort, cutR(slNone, _)) => unwrAt(Cx, needs(collList, true, false, false), "kk:t356-list-off-range (1)", S, listUnitOut(listSym(Cx, S, roleUnit)))
  rule rangeOut(_, _, _) => evStop(unsupported(ticketUnbuilt())) [owise]   // standTerm gave a list term: none reaches it
  rule listUnitOut(elemIs(U:KoreSymbolId)) => vals(ListItem(`kore'App`(U, .KoreSorts, .KorePatterns)))
  rule listUnitOut(U) => evStop(unsupported(unwrittenBy(ticketListUnwritten(), ListItem(U)))) [owise]
  // A list term with only its items at the indices Lo to Hi - 1 (counted over its items in order)
  // kept: cutR(S, M), S the kept part (slNone where no item of the term is kept) and M the term's
  // number of items.
  rule cutAt(At, `kore'App`(G:KoreSymbolId, .KoreSorts, Ps:KorePatterns), Lo, Hi) => cutBy(collRole(collList, hookOf(At, G)), At, G, Ps, Lo, Hi)
  rule cutAt(_, _, _, _) => cutR(slBad, 0) [owise]
  rule cutBy(roleUnit, _, _, _, _, _) => cutR(slNone, 0)
  rule cutBy(roleElem, _, G:KoreSymbolId, Ps:KorePatterns, Lo, Hi) => cutR(slTerm(`kore'App`(G, .KoreSorts, Ps)), 1) requires Lo <=Int 0 andBool 0 <Int Hi
  rule cutBy(roleElem, _, _, _, Lo, Hi) => cutR(slNone, 1) requires 0 <Int Lo orBool Hi <=Int 0
  rule cutBy(roleConcat, At, G:KoreSymbolId, `kore'Patterns`(A:KorePattern, `kore'Patterns`(B:KorePattern, .KorePatterns)), Lo, Hi)
    => cutCat(G, cutAt(At, A, Lo, Hi), At, B, Lo, Hi)
  rule cutBy(_, _, _, _, _, _) => cutR(slBad, 0) [owise]
  rule cutCat(G:KoreSymbolId, cutR(S1, N1), At, B:KorePattern, Lo, Hi) => cutJoin(G, S1, N1, cutAt(At, B, Lo -Int N1, Hi -Int N1)) requires S1 =/=K slBad
  rule cutCat(_, _, _, _, _, _) => cutR(slBad, 0) [owise]
  rule cutJoin(G:KoreSymbolId, slTerm(P:KorePattern), N1, cutR(slTerm(Q:KorePattern), N2))
    => cutR(slTerm(`kore'App`(G, .KoreSorts, `kore'Patterns`(P, `kore'Patterns`(Q, .KorePatterns)))), N1 +Int N2)
  rule cutJoin(_, slTerm(P:KorePattern), N1, cutR(slNone, N2)) => cutR(slTerm(P), N1 +Int N2)
  rule cutJoin(_, slNone, N1, cutR(slTerm(Q:KorePattern), N2)) => cutR(slTerm(Q), N1 +Int N2)
  rule cutJoin(_, slNone, N1, cutR(slNone, N2)) => cutR(slNone, N1 +Int N2)
  rule cutJoin(_, _, _, _) => cutR(slBad, 0) [owise]

  // push: K's value and L's items, as listAt reads a list's (dec), then the term.
  rule pushAt(true, Cx, Sg, Stk, Th, F:KoreSymbolId, `kore'Patterns`(V:KorePattern, `kore'Patterns`(L:KorePattern, .KorePatterns)))
    => pushBy(Cx, Sg, Stk, Th, F, L, dec(collList, Cx, Sg, Stk, Th, L), evArgs(Cx, Sg, Stk, Th, `kore'Patterns`(V, .KorePatterns)))
    requires sameSecondAt(cxSy(Cx), F)
  rule pushAt(true, Cx, _, _, _, F:KoreSymbolId, `kore'Patterns`(_:KorePattern, `kore'Patterns`(_:KorePattern, .KorePatterns)))
    => evStop(unsupported(ticketHook()))   // a result sort other than the list's, as at LIST.update
    requires notBool sameSecondAt(cxSy(Cx), F)
  rule pushAt(_, _, _, _, _, _, _) => evStop(unsupported(ticketUnbuilt())) [owise]   // two places, by the signature: none reaches it
  rule pushBy(_, _, _, _, _, _, _, argNone) => vals(.List)
  rule pushBy(_, _, _, _, _, _, decNone, A:EvArgs) => vals(.List) requires A =/=K argNone
  rule pushBy(_, _, _, _, _, _, decStop(E), argVals(_)) => E
  rule pushBy(_, _, _, _, _, _, decStop(E1), argStop(E2)) => worseEv(E1, E2)
  rule pushBy(_, _, _, _, _, _, decItems(_), argStop(E)) => E
  rule pushBy(Cx, Sg, Stk, Th, F:KoreSymbolId, L:KorePattern, decItems(Es), argVals(`kore'Patterns`(V:KorePattern, .KorePatterns)))
    => collChecked(cxFa(Cx), Sg, Es ListItem(V), itemResids(cxAt(Cx), Sg, Es) keptResids(cxAt(Cx), Sg, V),   // a8's merge of COLLWRITE5 with ENDKIND4's unwrAt
       unwrAt(Cx, needs(collList, false, true, true), "kk:t564-list-push", resultAt(cxSy(Cx), F),
         pushOutAt(Es, listSym(Cx, resultAt(cxSy(Cx), F), roleConcat), listSym(Cx, resultAt(cxSy(Cx), F), roleElem),
                 V, standTerm(collList, Cx, Sg, Stk, Th, L))))
  rule pushBy(_, _, _, _, _, _, _, _) => evStop(unsupported(ticketUnbuilt())) [owise]
  // KEEPS2 (ASTRAVERIFY3 REV2-04's sibling REV2-05, and REV5-05): the result's shape is decided on the
  // decoded items, not on the written tail. push(V, L) is V followed by L's items (kk:t564-list-push
  // [ruling]: pushList(1, .List) = ListItem(1)), so where L decodes to no item the result is the
  // one-item list ListItem(V), which the element writer writes alone, as collOut writes one item: no
  // concatenation symbol is needed, and where the text declares none the value is written all the same
  // (controls native/controls/c7122-keeps2-push-empty-tail-writes-element and c7123). Where a
  // concatenation symbol is declared the written term stays concat(el(V), T), one spelling of the same
  // value, as before; at a decoded tail of one item or more the concatenation is needed.
  rule [keeps2-push-empty-tail]: pushOutAt(.List, noElem, elemIs(E:KoreSymbolId), V:KorePattern, _)
    => vals(ListItem(`kore'App`(E, .KoreSorts, `kore'Patterns`(V, .KorePatterns))))
  // COLLWRITE3/COLLWRITE4 (KEEPS3 P02): the same holds where the concatenation found is mistyped
  // (elemMistyped: a LIST.concat symbol whose signature is not the result sort's). At a tail of no
  // item the value is ListItem(V), which the element writer writes alone; a concatenation that is no
  // writer of the sort is never applied, so it needs no writing and blocks none (control c7128).
  rule [collwrite3-push-empty-tail-mistyped]: pushOutAt(.List, elemMistyped, elemIs(E:KoreSymbolId), V:KorePattern, _)
    => vals(ListItem(`kore'App`(E, .KoreSorts, `kore'Patterns`(V, .KorePatterns))))
  rule pushOutAt(_, C, E, V:KorePattern, T:KorePattern) => pushOut(C, E, V, T) [owise]
  rule pushOut(elemIs(C:KoreSymbolId), elemIs(E:KoreSymbolId), V:KorePattern, T:KorePattern)
    => vals(ListItem(`kore'App`(C, .KoreSorts, `kore'Patterns`(`kore'App`(E, .KoreSorts, `kore'Patterns`(V, .KorePatterns)), `kore'Patterns`(T, .KorePatterns)))))
  rule pushOut(C, E, _, _) => evStop(unsupported(unwrittenBy(ticketListUnwritten(), ListItem(C) ListItem(E)))) [owise]

  // LIST's remaining hooks (lane KDLIST): LIST.make, LIST.updateAll, LIST.fill, LIST.getMInt,
  // LIST.updateMInt and LIST.in, at t405 [ruling.kore] (2)'s signature (cSigOf; an MInt place a sort
  // hooked MINT.MInt, collMInt), read as section 12's other LIST hooks are: the list by dec, the
  // other arguments evaluated (listAt, listBy, or makeAt and inAt where no list stands first), each
  // value checked by keptOf, a sentence applying the symbol unsupported:hook-eq's. An Int index or
  // count is an Int literal (idxOf); an MInt index an MInt literal, read as dvLitMInt(N, U) (MINTSLICE,
  // section 11), U its unsigned reading.
  //   - makeList(N, V) is the list of N items each V (domains.md:984-985), at N >= 0: the host's
  //     makeList over V, written in the result sort's own symbols (collOut at collList). No list has a
  //     negative number of items: kk:t356-list-off-range (1), the registry's decided default no-value
  //     (parameter list-off-range; native/DEFAULTS.toml), rule [t356-list-make-off-range].
  //     from-back-update states nothing of makeList, as rest.
  //   - updateList(D, I, S) is D with the size(S) items from index I replaced by S's (993-995), at
  //     0 <= I and I + size(S) <= size(D): written as D's own term, each element at I + j applied to
  //     S's j-th item (replAll over replAt, as L[I <- V] is written). I + size(S) > size(D) is the
  //     "exception" of t356 (2), and a negative I is t356 (3)'s or (4)'s point: no value under the
  //     default, at (4)'s window (-size(D) <= I, I + size(S) <= 0), where from-back-update counts I
  //     from the end, rule [t356-list-update-all-from-back], elsewhere [t356-list-update-all-off-range].
  //   - fillList(L, I, N, V) is L with the N items from index I replaced by V (1003-1004), at 0 <= I,
  //     0 <= N and I + N <= size(L): the host's makeList(N, V) written over L's term as updateList's
  //     items are. Off the list, t356's points at the same default, (4)'s window apart, rules
  //     [t356-list-fill-from-back] and [t356-list-fill-off-range]; the window is read at 0 <= N
  //     (-size(L) <= I, I + N <= 0), since from-back-update replaces N items counted from I and so
  //     describes no list at a negative N (below), though (4) as written bounds only the index. At a
  //     negative N the sentence counts
  //     the elements it replaces by N, and no run of a list holds a negative number of elements, so it
  //     describes no list whatever the index (kk:t799-list-fill-negative-length (1); an empty run giving
  //     L back is no reading of it, its (4)), as makeList at a negative length (t356 (1)) and range at a
  //     negative count (t356 (3)), and as padLeftBytes and padRightBytes, #False at a negative length
  //     (domains.md:2172-2177). At 0 <= I and I + N <= size(L), t799's points, which t356 does not name
  //     (t799 (2)), no value under the registry's decided default no-value (parameter
  //     list-fill-negative-length; native/DEFAULTS.toml), rule [t799-list-fill-negative-length]. At
  //     I < 0 or I + N > size(L), t356's points, no value under its default, rule
  //     [t356-list-fill-negative-off-range]; there from-back-update's count from the end leaves N
  //     negative, t799's point again, so no reading of either entry gives a value. The host's
  //     makeList is called only at 0 <= N.
  //   - L[M] (getMInt) is the item at offset U, M's unsigned value (kk:t456-list-mint-variants-off-range
  //     (2); 963-965), at U < size(L). L[M <- V] (updateMInt) is L with V at index U where M's top bit is
  //     0 (2U < 2^N, the signed and unsigned readings one integer) and U < size(L) (t456 (3)). The
  //     registry's decided policy unsigned-index-else-none (parameter list-mint-variants-off-range;
  //     native/DEFAULTS.toml) picks unsigned-index at an update whose top bit is 1 and whose U lies in
  //     the list, rule [t456-update-unsigned-index], and no-value at every other point t456 names:
  //     [t456-get-off-range], [t456-update-off-range]. The width is the index literal's suffix, which
  //     marks the width the sort's parameter writes (t454 (6), [ruling.kore] (4); t427 (4)); a
  //     literal whose suffix the sort's own marks contradict is t829's and t800's (MINTSLICE, litOf).
  //   - E in L (LIST.in, total) is true where E is an item of L and false otherwise, at the empty list
  //     too (kk:t504-list-membership-list2set (2)): the matcher's verdict over L's items (crossOne), one
  //     item one element with E deciding true whatever the others give, every item apart false, else
  //     the undecided pair's answer (inclOut), rule [t504-list-in]. Membership reads no order, so
  //     kk:t451-collection-member-order's point is not met here, nor at the positional hooks above.
  rule makeAt(true, Cx, Sg, Stk, Th, F:KoreSymbolId, Ps:KorePatterns) => makeBy(Cx, Sg, F, evArgs(Cx, Sg, Stk, Th, Ps))
  rule makeBy(_, _, _, argNone) => vals(.List)
  rule makeBy(_, _, _, argStop(E)) => E
  rule makeBy(Cx, Sg, F:KoreSymbolId, argVals(`kore'Patterns`(N:KorePattern, `kore'Patterns`(V:KorePattern, .KorePatterns))))
    => makeFacts(cxAt(Cx), stepValuesInAll(cxFa(Cx), Sg [ pBlocks <- true ], `kore'Patterns`(N, `kore'Patterns`(V, .KorePatterns))), V,
         collRestOf(keptIn(cxAt(Cx), Sg, unknownResidsAll(Sg, `kore'Patterns`(N, `kore'Patterns`(V, .KorePatterns))),
                           copyHeld(copyValuesIn(cxFa(Cx), Sg, V), idxOf(cxAt(Cx), "LIST.make", N),
                                    makeOut(Cx, resultAt(cxSy(Cx), F), idxOf(cxAt(Cx), "LIST.make", N), V))),
                    Sg, F, `kore'Patterns`(N, `kore'Patterns`(V, .KorePatterns))))   // F(N, V) kept as a pattern (lane COLLRESID, above)
  rule makeBy(_, _, _, _) => evStop(unsupported(ticketUnbuilt())) [owise]   // two places, by the signature: none reaches it
  // K224B (DEEPREVIEW V-K224, K224R-A's inherited form): the value of mk(N, V) where an argument's
  // facts are missing (stepValuesInAll, as makeArgsHold above reads them). In a model where V denotes
  // nothing, mk(N, V) denotes nothing (a symbol's application to the empty set is empty;
  // kk:t30-hooks-strict). So a value that holds V (heldIn: at n >= 1 each item is V, and a held
  // application F(N, V) holds it) denotes nothing exactly where the application does, and stands for
  // it in every model; so does no value (vals(.List), n < 0, empty in every model). A value that does
  // not hold V (the empty list at n = 0) denotes one element where the application denotes none,
  // and an unwritable end (unwrAt) claims a value of the sort in every model (../SCHEMA.md 2.3), which
  // a model where V is empty does not have: at either, the missing fact's answer (whyAnswer), which
  // claims nothing. A marked residual is keptIn's, which reads it by its mark (a value that drops it
  // is marked or answered there), so the walk passes every marked residual whatever t03's reading
  // (pBlocks read as applied-blocks, where residStepBy passes it); every other stop passes unchanged.
  // So at LIST.make keptIn reads the marked residuals alone (unknownResidsAll, not keptResids; lane
  // DEFDROP): a \dv with no one-value fact in N or V is this guard's (stepValuesInAll reads its
  // missing fact), which answers that fact's ticket where the value drops it.
  rule [k224b-make-value-facts]: makeFacts(At, W, V:KorePattern, E) => evStop(whyAnswer(W)) requires dropWhy(At, W, V, E) =/=K noWhy
  rule makeFacts(_, _, _, E) => E [owise]
  // COLLWRITE (REV5-08; the copies): makeList(n, v) and fillList(l, i, n, v) are the hook's
  // operation applied to one element v of V's set, and a symbol's interpretation is extended to sets
  // pointwise (kk:t30-hooks-strict), so mk(n, V) is the set of the lists [v, .., v], one v for all n
  // places. A written value with V at n places is the concatenation of n applications at V, which
  // a model extends to sets pointwise at each place on its own: where V may denote two elements
  // (a \dv no sentence constrains, kk:t405-hook-attribute (11)-(13), kk:t815-dv-outside-domain), it
  // holds [v1, v2], which no choice of the one v gives, so it is no writing of the value. Where V
  // may denote nothing, every place is empty with it and so is the application, so the copies keep
  // the meaning (as makeFacts reads). So at two copies or more the value is written only where V
  // has its one-value fact (copyValuesIn, below: a residual's mark is no such fact); otherwise
  // copyHeld answers evCollHeld, and the run holds the application itself (collRestOf), which
  // denotes the value in every model. One copy or none (n <= 1, or an index that is no literal)
  // passes unchanged.
  // COLLWRITE2 (COLLWRITE-08): the copies are the written value's, not the requested count's. A
  // write that gives no list (vals(.List), off range) holds no copy of V and is no value in every
  // model whatever V denotes, so it passes; only a written list (or the unwritable claim of one)
  // at n >= 2 places holds V twice.
  // COLLWRITE2 (COLLWRITE-01): the fact copyHeld reads is copyValuesIn's, at most one element of
  // V in every model, not stepValuesIn's. A residual's mark speaks of its definedness (residStepBy:
  // under applied-blocks a residual of unknown definedness passes, since where it is empty so is
  // the successor), and says nothing about how many elements it denotes: a residual application
  // of a hook at an argument with no literal fact (kk:t405-hook-attribute (11)-(13)) may denote one
  // element for each element of that argument, so two copies of it write [v1, v2]. So a marked
  // residual is read by its head's one-value fact and its arguments' (headValueAt, as at an
  // unmarked application), except a residual marked resUnnamed, which is one element in every
  // model (section 7, residual). The same reading settles REV5-02's question: a marked residual
  // never passes as one copy by its mark.
  rule [collwrite-copies-held]: copyHeld(W, idx(N), E) => evCollHeld requires W =/=K noWhy andBool N >=Int 2 andBool writesCopies(E)
  rule copyHeld(_, _, E) => E [owise]
  rule writesCopies(vals(ListItem(_))) => true
  rule writesCopies(evStop(unwritable(_, _))) => true
  rule writesCopies(_) => false [owise]
  rule copyValuesIn(_, Sg, P:KorePattern) => noWhy
    requires pResid(P) in_keys(Sg) andBool Sg[pResid(P)] orDefault resUnknown ==K resUnnamed
  rule [collwrite2-copy-resid-one]: copyValuesIn(Fa, Sg, `kore'App`(F:KoreSymbolId, Ss:KoreSorts, Ps:KorePatterns))
    => worse(headValueAt(Fa, F, Ss, Ps), copyValuesInAll(Fa, Sg, Ps))
    requires notBool (pResid(`kore'App`(F, Ss, Ps)) in_keys(Sg) andBool Sg[pResid(`kore'App`(F, Ss, Ps))] orDefault resUnknown ==K resUnnamed)
  rule copyValuesIn(Fa, _, P:KorePattern) => valuesIn(Fa, P) [owise]
  rule copyValuesInAll(_, _, .KorePatterns) => noWhy
  rule copyValuesInAll(Fa, Sg, `kore'Patterns`(P:KorePattern, Ps:KorePatterns)) => worse(copyValuesIn(Fa, Sg, P), copyValuesInAll(Fa, Sg, Ps))
  rule dropsArg(At, V:KorePattern, vals(ListItem(T:KorePattern))) => notBool heldIn(At, V, T)
  rule dropsArg(_, _, evStop(unwritable(_, _))) => true
  rule dropsArg(_, _, _) => false [owise]
  rule makeOut(_, _, idxStop(E), _) => E
  // At N >= 0 the value is stated by kk:t356-list-off-range's part (1) under every reading of its open
  // points (its makeList bullet: n elements each holding v; (3) and (6) open only n < 0), as
  // range's within the list is, so where no symbol writes it the end is unwritable citing that part
  // (unwrAt; DEEPREVIEW K142).
  // MAKEGUARD (blind review r17, R17H-01 and R17H-02): the host's makeList(N, V) builds N items, so it
  // is asked only at counts inside the host's work allowance, hostIntBits (OBLIGATIONS T2), the one
  // allowance INT.pow and INT.shl read their results' size against (kore-hooks.k, powDom, shlBox): a
  // list of N items is a datum of at least N nodes. Past it the value is still t356 (1)'s, N copies of
  // v, but building it is past the bound, so kore.k holds the application as written (evCollHeld,
  // which collRestOf turns into F(N, V) itself; rule list-make-past-host-held), as INT.pow and INT.shl
  // hold theirs past the same allowance (h2Past; a8's r16 ruling N3-debt (d): a bound limits computing
  // a datum, not stating an end; a8's MAKEGUARD ruling, 2026-12-15). The held pattern is the
  // application itself, so it denotes exactly what the application denotes in every model: the one
  // list of N copies of v where V is one element (t356 (1)), nothing where V is empty
  // (kk:t30-hooks-strict); kore.k only declines to compute it. A reader that needs the items reads it
  // by dec, which answers a ticket at a held application (decVal, ticketCollArg); LIST.size reads the
  // count instead (rule k224-make-items-read, at itemDec). Unguarded, the host call was asked
  // and never carried out: at 2^31 to 10^19 a rule's successor ended stuck and a start was refused
  // as a non-ASCII literal on an all-ASCII text; at 10^5 the host aborted on allocation, and the cost
  // grows with N (the written list reaches the poll bound by N = 300, LIST.size of it by N = 10^4),
  // so no count past the allowance (2^24) gave an answer. Inside it nothing changes: below 2^24 those
  // counts still reach the poll bound or abort the host (a cost debt, not this guard's).
  // makePast is the one statement of the cut, read by makeOut, makeItems and the held application's
  // one value (pastHead's LIST.make rule), so a mutation of it moves all three at once.
  rule makePast(N) => N >Int hostIntBits()
  rule [t356-list-make-in-range-unwritable]: makeOut(Cx, R:KoreSort, idx(N), V:KorePattern) => unwrAt(Cx, makeNeeds(N), "kk:t356-list-off-range (1)", R, collOut(Cx, collList, R, makeList(N, V))) requires 0 <=Int N andBool notBool makePast(N)
  rule [list-make-past-host-held]: makeOut(_, _, idx(N), _) => evCollHeld requires 0 <=Int N andBool makePast(N)
  rule [t356-list-make-off-range]: makeOut(_, _, idx(N), _) => vals(.List) requires N <Int 0

  // updateList and fillList: the index's and count's literals, then the point.
  rule listVal("LIST.updateAll", Cx, Sg, Stk, Th, F:KoreSymbolId, L:KorePattern, Es, `kore'Patterns`(I:KorePattern, `kore'Patterns`(S:KorePattern, .KorePatterns)))
    => updAllAt(idxOf(cxAt(Cx), "LIST.updateAll", I), Es, dec(collList, Cx, Sg, Stk, Th, S), cxAt(Cx), standTerm(collList, Cx, Sg, Stk, Th, L))
    requires sameFirstAt(cxSy(Cx), F)
  rule listVal("LIST.fill", Cx, Sg, Stk, Th, F:KoreSymbolId, L:KorePattern, Es, `kore'Patterns`(I:KorePattern, `kore'Patterns`(N:KorePattern, `kore'Patterns`(V:KorePattern, .KorePatterns))))
    => copyHeld(copyValuesIn(cxFa(Cx), Sg, V), idxOf(cxAt(Cx), "LIST.fill", N),   // zero copies and overwritten items are checked by listBy
                fillAt(idxOf(cxAt(Cx), "LIST.fill", I), idxOf(cxAt(Cx), "LIST.fill", N), Es, cxAt(Cx), standTerm(collList, Cx, Sg, Stk, Th, L), V))
    requires sameFirstAt(cxSy(Cx), F)
  // A result sort other than the list's, as at LIST.update: the gate's ticket.
  rule listVal("LIST.updateAll", Cx, _, _, _, F:KoreSymbolId, _, _, _) => evStop(unsupported(ticketHook())) requires notBool sameFirstAt(cxSy(Cx), F)
  rule listVal("LIST.fill", Cx, _, _, _, F:KoreSymbolId, _, _, _) => evStop(unsupported(ticketHook())) requires notBool sameFirstAt(cxSy(Cx), F)
  rule listVal("LIST.updateMInt", Cx, _, _, _, F:KoreSymbolId, _, _, _) => evStop(unsupported(ticketHook())) requires notBool sameFirstAt(cxSy(Cx), F)
  rule updAllAt(idxStop(E), _, _, _, _) => E
  rule updAllAt(idx(_), _, decNone, _, _) => vals(.List)   // evArgs gave S a value: none reaches it
  rule updAllAt(idx(_), _, decStop(E), _, _) => E
  rule updAllAt(idx(I), Es, decItems(Ss), At, T:KorePattern) => vals(ListItem(replAll(At, T, I, Ss)))
    requires 0 <=Int I andBool I +Int size(Ss) <=Int size(Es)
  rule [t356-list-update-all-from-back]: updAllAt(idx(I), Es, decItems(Ss), _, _) => vals(.List)
    requires I <Int 0 andBool 0 <=Int size(Es) +Int I andBool I +Int size(Ss) <=Int 0
  rule [t356-list-update-all-off-range]: updAllAt(idx(I), Es, decItems(Ss), _, _) => vals(.List)
    requires (0 <=Int I andBool size(Es) <Int I +Int size(Ss)) orBool (I <Int 0 andBool notBool (0 <=Int size(Es) +Int I andBool I +Int size(Ss) <=Int 0))
  rule fillAt(idxStop(E), _, _, _, _, _) => E
  rule fillAt(idx(_), idxStop(E), _, _, _, _) => E
  rule fillAt(idx(I), idx(N), Es, At, T:KorePattern, V:KorePattern) => vals(ListItem(replAll(At, T, I, makeList(N, V))))
    requires 0 <=Int I andBool 0 <=Int N andBool I +Int N <=Int size(Es)
  rule [t356-list-fill-from-back]: fillAt(idx(I), idx(N), Es, _, _, _) => vals(.List)
    requires 0 <=Int N andBool I <Int 0 andBool 0 <=Int size(Es) +Int I andBool I +Int N <=Int 0
  rule [t356-list-fill-off-range]: fillAt(idx(I), idx(N), Es, _, _, _) => vals(.List)
    requires 0 <=Int N andBool ((0 <=Int I andBool size(Es) <Int I +Int N) orBool (I <Int 0 andBool notBool (0 <=Int size(Es) +Int I andBool I +Int N <=Int 0)))
  rule [t799-list-fill-negative-length]: fillAt(idx(I), idx(N), Es, _, _, _) => vals(.List)
    requires N <Int 0 andBool 0 <=Int I andBool I +Int N <=Int size(Es)
  rule [t356-list-fill-negative-off-range]: fillAt(idx(I), idx(N), Es, _, _, _) => vals(.List)
    requires N <Int 0 andBool (I <Int 0 orBool size(Es) <Int I +Int N)
  // L's term with the elements at I, I + 1, ... applied to the items of Vs in order.
  rule replAll(_, T:KorePattern, _, .List) => T
  rule replAll(At, T:KorePattern, I, ListItem(V:KorePattern) Vs) => replAll(At, replOut(replAt(At, T, I, V)), I +Int 1, Vs)
  rule replAll(_, T:KorePattern, _, _) => T [owise]   // dec's items are patterns: none reaches it

  // getMInt and updateMInt: the MInt literal's width and unsigned reading, then the point.
  rule mIdxOf(At, H, \dv { S:KoreSort } ( L:KoreString )) => mIdxLit(H, litOf(At, S, L))
  rule mIdxOf(_, H, _) => idxStop(evStop(unsupported(argTicket(H)))) [owise]
  rule mIdxLit(_, dvLitMInt(N, U)) => midx(N, U) requires hostMIntWidth(N)
  // An index literal at a width past the host's allowance (kore-mint.k, mint-wide-literal-common):
  // updateMInt's signedness test reads 2^N, so the host-size ticket it answered before it was held.
  rule mIdxLit(_, dvLitMInt(N, _)) => idxStop(evStop(unsupported(ticketHostSize()))) requires notBool hostMIntWidth(N)
  rule mIdxLit(_, dvLitTicket(T)) => idxStop(evStop(unsupported(T)))   // t800-mint-marks-part (MINTSLICE)
  rule mIdxLit(H, _) => idxStop(evStop(unsupported(litTicket(H)))) [owise]
  rule listVal("LIST.getMInt", Cx, _, _, _, _, _, Es, `kore'Patterns`(M:KorePattern, .KorePatterns)) => mGetAt(mIdxOf(cxAt(Cx), "LIST.getMInt", M), Es)
  rule listVal("LIST.updateMInt", Cx, Sg, Stk, Th, F:KoreSymbolId, L:KorePattern, Es, `kore'Patterns`(M:KorePattern, `kore'Patterns`(V:KorePattern, .KorePatterns)))
    => mUpdAt(mIdxOf(cxAt(Cx), "LIST.updateMInt", M), Es, cxAt(Cx), standTerm(collList, Cx, Sg, Stk, Th, L), V)
    requires sameFirstAt(cxSy(Cx), F)
  rule mGetAt(idxStop(E), _) => E
  rule mGetAt(midx(_, U), Es) => vals(ListItem(Es:List [ U:Int ])) requires U <Int size(Es)
  rule [t456-get-off-range]: mGetAt(midx(_, U), Es) => vals(.List) requires size(Es) <=Int U
  rule mGetAt(_, _) => evStop(unsupported(ticketUnbuilt())) [owise]   // mIdxOf gives midx or a stop: none reaches it
  rule mUpdAt(idxStop(E), _, _, _, _) => E
  rule mUpdAt(midx(N, U), Es, At, T:KorePattern, V:KorePattern) => vals(ListItem(replOut(replAt(At, T, U, V))))
    requires U <Int size(Es) andBool 2 *Int U <Int 2 ^Int N
  rule [t456-update-unsigned-index]: mUpdAt(midx(N, U), Es, At, T:KorePattern, V:KorePattern) => vals(ListItem(replOut(replAt(At, T, U, V))))
    requires U <Int size(Es) andBool 2 ^Int N <=Int 2 *Int U
  rule [t456-update-off-range]: mUpdAt(midx(_, U), Es, _, _, _) => vals(.List) requires size(Es) <=Int U
  rule mUpdAt(_, _, _, _, _) => evStop(unsupported(ticketUnbuilt())) [owise]   // mIdxOf gives midx or a stop: none reaches it

  // PARAM3: size(L) at MInt{Width} (LIST.sizeMInt, domains.md:1031-1036, 1040), function and not total.
  // Its MInt is its result alone, so its width W is the one the result sort SortMInt{X}'s parameter
  // writes, by mint-kore-width's pick (kk:t800-mint-kore-width#by-name, rule t800-result-width-by-name),
  // as at lengthMInt (WIDTHNAME); the result sort is the declaration's, or at an instance of its {Width}
  // declaration the instance's (instResult, PARAM3 in section 16). Where n = size(L) <= 2^W - 1 the value
  // is the machine integer of W bits whose unsigned value is n (kk:t456-list-mint-variants-off-range (4),
  // stated under every reading), written as the literal of width W and integer n (mintDv): the size is
  // the count of L's items, and no MInt arithmetic is computed, so no host MInt hook is called, as at
  // getMInt's unsigned index. At n > 2^W - 1, t456 (8)'s point, the registry's decided policy
  // unsigned-index-else-none (parameter list-mint-variants-off-range; native/DEFAULTS.toml) picks
  // no-value, rule [t456-size-beyond-bound]; no sentence states a residue modulo 2^W (t456 (8)).
  // A width no name writes, or an unruled spelling of one (t800 (8)), answers ticketMIntWidth, as at
  // lengthMInt. The list is read by dec, as LIST.size's; a sentence that applies the symbol does not
  // block the value (plainHook, true since HOOKSENT, section 12).
  rule sizeMIntAt(true, Cx, Sg, Stk, Th, R:KoreSort, `kore'Patterns`(L:KorePattern, .KorePatterns)) => sizeMIntBy(cxFa(Cx), Sg, R, sortWidth(cxAt(Cx), R), itemDec(true, Cx, Sg, Stk, Th, L))
  rule sizeMIntAt(_, _, _, _, _, _, _) => evStop(unsupported(ticketUnbuilt())) [owise]   // one list argument, by the signature: none reaches it
  rule sizeMIntBy(_, _, _, _, decNone) => vals(.List)
  rule sizeMIntBy(_, _, _, _, decStop(E)) => E
  // A list known by its number of items N and the items it holds (decTally, makeItems): its size is N,
  // read at the width as any list's count is (lane COLL, ledger (38)).
  rule [list-size-mint-tally-read]: sizeMIntBy(Fa, Sg, R:KoreSort, W:WidthRd, decTally(N, Es:List)) => collChecked(Fa, Sg, Es, itemResids(cxAtOf(Fa), Sg, Es), sizeMIntOut(R, W, N))
  rule sizeMIntBy(Fa, Sg, R:KoreSort, W:WidthRd, decItems(Es:List)) => collChecked(Fa, Sg, Es, itemResids(cxAtOf(Fa), Sg, Es), sizeMIntOut(R, W, size(Es:List)::Int))
  // The count is nonnegative. Compare its bit length to W without building the modulus: n <= 2^W - 1
  // is magBits(n) <= W, so neither rule reads 2^W, and the literal is written at any width W >= 0
  // (c7785; a8's r16 ruling N3-debt: a host bound excuses a ticket only where the run needs the
  // datum). Read back past the host's allowance it is a literal in range under both readings
  // where 2n < 2^W (kore-mint.k, mint-wide-literal-common); 2^(W-1) <= n < 2^W would read back as
  // the ticket (mintDv's comment), but no list has 2^(2^24 - 1) items, so no run writes it.
  rule [t456-size-any-width]: sizeMIntOut(R:KoreSort, rwN(W), N) => vals(ListItem(mintDv(R, W, N))) requires W >=Int 0 andBool magBits(N) <=Int W
  rule [t456-size-beyond-bound]: sizeMIntOut(_, rwN(W), N) => vals(.List) requires W >=Int 0 andBool magBits(N) >Int W
  rule sizeMIntOut(_, _, _) => evStop(unsupported(ticketMIntWidth())) [owise]   // rwNone, rwUnruled (t800 (8))

  // in: E's value and L's items, as pushAt reads them.
  rule inAt(true, Cx, Sg, Stk, Th, F:KoreSymbolId, `kore'Patterns`(E:KorePattern, `kore'Patterns`(L:KorePattern, .KorePatterns)))
    => inBy(Cx, Sg, F, itemDec(true, Cx, Sg, Stk, Th, L), evArgs(Cx, Sg, Stk, Th, `kore'Patterns`(E, .KorePatterns)))
  rule inAt(_, _, _, _, _, _, _) => evStop(unsupported(ticketUnbuilt())) [owise]   // two places, by the signature: none reaches it
  rule inBy(_, _, _, _, argNone) => vals(.List)
  rule inBy(_, _, _, decNone, A:EvArgs) => vals(.List) requires A =/=K argNone
  rule inBy(_, _, _, decStop(E), argVals(_)) => E
  rule inBy(_, _, _, decStop(E1), argStop(E2)) => worseEv(E1, E2)
  rule inBy(_, _, _, decItems(_), argStop(E)) => E
  // A list known by its number of items and the items it holds, each at least once (decTally): E is in
  // it exactly where it is in the list of those items, the test against an item repeated being the
  // same test (lane COLL, ledger (38); makeItems' argument).
  rule [list-in-tally-items]: inBy(Cx, Sg, F:KoreSymbolId, decTally(_, Es), A:EvArgs) => inBy(Cx, Sg, F, decItems(Es), A) requires A =/=K argNone
  rule [t504-list-in]: inBy(Cx, Sg, F:KoreSymbolId, decItems(Es), argVals(`kore'Patterns`(E:KorePattern, .KorePatterns)))
    => collChecked(cxFa(Cx), Sg, Es ListItem(E), itemResids(cxAt(Cx), Sg, Es) keptResids(cxAt(Cx), Sg, E), inclOut(resultAt(cxSy(Cx), F), crossOne(cxFa(Cx), E, Es)))
  rule inBy(_, _, _, _, _) => evStop(unsupported(ticketUnbuilt())) [owise]

  // ---------------------------------------------------------------- 12 (c). the total MAP and SET operations (lane KKCOLLQ)
  //
  // Nine hooks, each declared function and total in K's text, so each has exactly one value at every
  // argument (user_manual.md:546-551), and each entry states which (kk:t405-hook-attribute (A): the hook
  // gives the production the operation as K's text states it). At t405 [ruling.kore] (2)'s signature
  // (cSigOf), in a right side or the start as section 12's hooks are read (hookAt, collAt):
  //   - keys(M), the set of the keys M binds (kk:t501-map-difference-removeall (2));
  //   - removeAll(M, S), the pairs of M whose key is no member of S: a member M does not bind removes
  //     nothing (t501 (3));
  //   - M1 -Map M2, the pairs of M1 that are not pairs of M2: a key M2 binds to another value keeps its
  //     pair of M1 (t501 (4));
  //   - M1 <=Map M2, true where every pair of M1 is a pair of M2, a key M2 binds to another value counting
  //     as absent, so true at two equal maps (kk:t455-map-inclusion);
  //   - updateMap(M1, M2), every pair of M2 and every pair of M1 whose key M2 does not bind
  //     (kk:t502-map-update-all);
  //   - S1 -Set S2, the items of S1 not in S2, and intersectSet(S1, S2), the items of both
  //     (kk:t503-set-difference-intersection);
  //   - S1 <=Set S2, true where every item of S1 is an item of S2, so true at equal sets
  //     (kk:t205-set-inclusion-equal);
  //   - List2Set(L), the set of L's items, each once (kk:t504-list-membership-list2set (3)).
  // Since lane MAPSET7 seven more, each declared function and total too: MAP.in_keys,
  // lookupOrDefault, remove, size and update (kk:c22-map-hooks) and SET.in and size
  // (kk:c29-set-hooks), their values listed at their rules below. A key, value or default place is
  // read as MAP.lookup reads its key (evArgs, decsOf).
  // Each collection argument is read from its term (dec, at the place's kind): an argument with no
  // value leaves none (kk:t30-hooks-strict), else one not known its answer (the worse of two), as at
  // MAP.lookup. Every test of membership, of a pair, or of a repeated item is the matcher's verdict on
  // two elements (keyBy, lookIn, crossOne): one element, two, or the undecided pair's answer, which the
  // value then answers; a syntactic difference decides nothing (HOOK-PLAN 5 (a)). Where one item's test
  // already decides an inclusion false, an undecided pair elsewhere changes nothing. A Map or Set value is
  // written in the result sort's own symbols, those its unit{}(), element{}() and concat{}() attributes
  // name (collSym, as listSym reads a List sort's), the items right-nested in the order kept; the end
  // writer orders them (section 13). Where the sort names none, unsupported:coll-unwritten. A Bool value
  // is the literal of the result sort (boolDv). Each value holds every residual of unknown definedness
  // its arguments hold, else silentAnswer (keptOf, section 12). A sentence that applies the symbol is
  // unsupported:hook-eq's, as at section 12's hooks. Each value is one rule, named by its entry.
  rule ticketCollUnwritten() => "unsupported:coll-unwritten"
  rule queryOp(H) => H ==String "MAP.difference" orBool H ==String "MAP.removeAll" orBool H ==String "MAP.keys"
                     orBool H ==String "MAP.inclusion" orBool H ==String "MAP.updateAll" orBool H ==String "SET.difference"
                     orBool H ==String "SET.intersection" orBool H ==String "SET.inclusion" orBool H ==String "SET.list2set"   // the listings (KDCOLLQ2) read by listingAt since LISTRES, section 12b
                     orBool H ==String "SET.union"   // FEED2
                     orBool H ==String "MAP.in_keys" orBool H ==String "MAP.lookupOrDefault" orBool H ==String "MAP.remove"   // MAPSET7
                     orBool H ==String "MAP.size" orBool H ==String "MAP.update" orBool H ==String "SET.in" orBool H ==String "SET.size"
  rule csigArgs(csig(Ds, _)) => Ds
  rule csigArgs(noCSig) => .List
  rule decsOf(ListItem(K:CollSort) Ks, Cx, Sg, Stk, Th, `kore'Patterns`(P:KorePattern, Ps:KorePatterns))
    => ListItem(dec(K, Cx, Sg, Stk, Th, P)) decsOf(Ks, Cx, Sg, Stk, Th, Ps)
    requires K =/=K collKItem
  // A key, value or default place (MAPSET7): the argument evaluated as innermost evaluation would
  // (evArgs, as MAP.lookup reads its key), its one value the place's one item; no value leaves none
  // (kk:t30-hooks-strict), a value not known its answer, as elemDec reads an element's arguments.
  rule decsOf(ListItem(collKItem) Ks, Cx, Sg, Stk, Th, `kore'Patterns`(P:KorePattern, Ps:KorePatterns))
    => ListItem(argDec(collImageArgs(collKItem, Cx, Sg, Stk, Th, `kore'Patterns`(P, .KorePatterns)))) decsOf(Ks, Cx, Sg, Stk, Th, Ps)
  rule decsOf(_, _, _, _, _, _) => .List [owise]   // the places and the arguments agree, by the signature
  rule argDec(argVals(`kore'Patterns`(V:KorePattern, .KorePatterns))) => decItems(ListItem(V))
  rule argDec(argNone) => decNone
  rule argDec(argStop(E)) => decStop(E)
  rule argDec(_) => decStop(evStop(unsupported(ticketUnbuilt()))) [owise]   // one pattern gives one value: none reaches it
  rule decsResids(_, _, .List) => .List
  rule decsResids(At, Sg, ListItem(D:Dec) Ds) => decResids(At, Sg, D) decsResids(At, Sg, Ds)
  rule decsResids(At, Sg, ListItem(_) Ds) => decsResids(At, Sg, Ds) [owise]
  // The arguments read: dsItems of each one's items, in order; dsNone where one has no value; else
  // dsStop of the worse answer of those not known.
  rule decsJoin(.List) => dsItems(.List)
  rule decsJoin(ListItem(D:Dec) Ds) => decsStep(D, decsJoin(Ds))
  rule decsJoin(ListItem(_) Ds) => decsJoin(Ds) [owise]
  rule decsStep(decNone, _) => dsNone
  rule decsStep(decItems(_), dsNone) => dsNone
  rule decsStep(decStop(_), dsNone) => dsNone
  rule decsStep(decStop(E1), dsStop(E2)) => dsStop(worseEv(E1, E2))
  rule decsStep(decStop(E), dsItems(_)) => dsStop(E)
  rule decsStep(decItems(_), dsStop(E)) => dsStop(E)
  rule decsStep(decItems(L), dsItems(Ls)) => dsItems(ListItem(L) Ls)
  // t503 (2) and t34 (3). Size consumes the selected items directly.
  // Both hooks must be plain at their library signatures. decsJoin
  // requires two sets, including the disjointness checks on concat.
  // Require one value for EVERY item in both lists before discarding
  // either list. With an empty argument the size need not exist, and
  // a multi-valued item could give a different size at each choice.
  // Use no residual assumptions. On any missing proof keep the
  // ordinary evaluation, including its conditions and writer tickets.
  rule queryAt("SET.size", true, Cx, Sg, Stk, Th, F:KoreSymbolId,
               `kore'Patterns`(`kore'App`(G:KoreSymbolId, .KoreSorts, Ps:KorePatterns), .KorePatterns))
    => diffSize(Cx, Sg, Stk, Th, F, G, Ps, decsJoin(decsOf(csigArgs(cSigOf("SET.difference")), Cx, Sg, Stk, Th, Ps)))
    requires hookOf(cxAt(Cx), G) ==String "SET.difference" andBool plainHook(Cx, G)
     andBool c1Sig(cxSy(Cx), cxAt(Cx), cxSy(Cx)[G] orDefault G, cSigOf("SET.difference"))
     andBool c1Sig(cxSy(Cx), cxAt(Cx), cxSy(Cx)[F] orDefault F, cSigOf("SET.size")) [priority(40)]
  rule diffSize(_, _, _, _, _, _, _, dsNone) => vals(.List)
  rule diffSize(Cx, _, _, _, F:KoreSymbolId, _, _, dsItems(ListItem(A:List) ListItem(B:List)))
    => selectedSize(Cx, F, setDiff(cxFa(Cx), A, B))
    requires singleSetItems(cxFa(Cx), A B)
  // Ground singleton terms only. A symbol's count bounds its
  // application to elements, so prove the premise recursively.
  rule singleSetItems(_, .List) => true
  rule singleSetItems(Fa, ListItem(P:KorePattern) L) => singleSetTerm(Fa, P) andBool singleSetItems(Fa, L)
  rule singleSetItems(_, _) => false [owise]
  rule singleSetTerm(facts(_, _, _, At, _), \dv { S:KoreSort } ( L:KoreString )) => litWhy(litOf(At, S, L)) ==K noWhy
  rule singleSetTerm(Fa, `kore'App`(F:KoreSymbolId, .KoreSorts, Ps:KorePatterns))
    => oneValueWhy(Fa, F) ==K noWhy andBool singleSetArgs(Fa, Ps)
  rule singleSetTerm(_, _) => false [owise]
  rule singleSetArgs(_, .KorePatterns) => true
  rule singleSetArgs(Fa, `kore'Patterns`(P:KorePattern, Ps:KorePatterns)) => singleSetTerm(Fa, P) andBool singleSetArgs(Fa, Ps)
  rule diffSize(Cx, Sg, Stk, Th, F:KoreSymbolId, G:KoreSymbolId, Ps:KorePatterns, _)
    => queryDecs("SET.size", Cx, Sg, F, ListItem(dec(collSet, Cx, Sg, Stk, Th, `kore'App`(G, .KoreSorts, Ps)))) [owise]
  rule selectedSize(Cx, F:KoreSymbolId, selOk(L))
    => queryVal("SET.size", Cx, cxFa(Cx), resultAt(cxSy(Cx), F), ListItem(L))
  rule selectedSize(_, _, selStop(why(A:Answer))) => evStop(A)
  rule selectedSize(_, _, _) => evStop(unsupported(ticketUnbuilt())) [owise]
  rule queryAt(H, true, Cx, Sg, Stk, Th, F:KoreSymbolId, Ps:KorePatterns) => queryDecs(H, Cx, Sg, F, decsOf(csigArgs(cSigOf(H)), Cx, Sg, Stk, Th, Ps))
  rule queryDecs(H, Cx, Sg, F:KoreSymbolId, Ds)
    => collChecked(cxFa(Cx), Sg, queryItems(decsJoin(Ds)), decsResids(cxAt(Cx), Sg, Ds), queryBy(H, Cx, F, decsJoin(Ds)))
  rule queryItems(dsItems(Ls)) => Ls
  rule queryItems(_) => .List [owise]
  rule queryBy(_, _, _, dsNone) => vals(.List)
  rule queryBy(_, _, _, dsStop(E)) => E
  rule queryBy(H, Cx, F:KoreSymbolId, dsItems(Ls)) => unwrAt(Cx, needsAny, queryEntry(H), resultAt(cxSy(Cx), F), queryVal(H, Cx, cxFa(Cx), resultAt(cxSy(Cx), F), Ls))
  rule [t501-map-keys]: queryVal("MAP.keys", Cx, _, R:KoreSort, ListItem(M:List)) => collOut(Cx, collSet, R, keysOf(collMap, M))
  rule [t501-map-remove-all]: queryVal("MAP.removeAll", Cx, Fa, R:KoreSort, ListItem(M:List) ListItem(S:List))
    => selOut(Cx, collMap, R, qSelect(Fa, qKeyIn, false, M, S), .List)
  rule [t501-map-difference]: queryVal("MAP.difference", Cx, Fa, R:KoreSort, ListItem(M1:List) ListItem(M2:List))
    => selOut(Cx, collMap, R, qSelect(Fa, qPairIn, false, M1, M2), .List)
  rule [t455-map-inclusion]: queryVal("MAP.inclusion", _, Fa, R:KoreSort, ListItem(M1:List) ListItem(M2:List)) => inclOut(R, qAll(Fa, qPairIn, M1, M2))
  rule [t502-map-update-all]: queryVal("MAP.updateAll", Cx, Fa, R:KoreSort, ListItem(M1:List) ListItem(M2:List))
    => selOut(Cx, collMap, R, qSelect(Fa, qKeyIn, false, M1, keysOf(collMap, M2)), M2)
  rule [t503-set-difference]: queryVal("SET.difference", Cx, Fa, R:KoreSort, ListItem(S1:List) ListItem(S2:List))
    => selOut(Cx, collSet, R, setDiff(Fa, S1, S2), .List)
  rule setDiff(Fa, S1, S2) => qSelect(Fa, qItemIn, false, S1, S2)
  rule [t503-set-intersection]: queryVal("SET.intersection", Cx, Fa, R:KoreSort, ListItem(S1:List) ListItem(S2:List))
    => selOut(Cx, collSet, R, qSelect(Fa, qItemIn, true, S1, S2), .List)
  // FEED2: S1 |Set S2, the set of the items of either, each once, a value at every two sets, sets with an
  // item in common included (kk:t503-set-difference-intersection (3u); unlike the concatenation,
  // kk:t35-set-concat-overlap): the items of S2 apart from every item of S1, then S1's items. dec decided
  // each argument's items pairwise two, so each item of S1 and each kept item of S2 is written once, and
  // an item of S2 one element with an item of S1 is that item, written once. An item of S2 whose test
  // against S1 is undecided stops with that test's answer, never a pick, as at SET.difference.
  rule [t503-set-union]: queryVal("SET.union", Cx, Fa, R:KoreSort, ListItem(S1:List) ListItem(S2:List))
    => selOut(Cx, collSet, R, qSelect(Fa, qItemIn, false, S2, S1), S1)
  rule [t205-set-inclusion]: queryVal("SET.inclusion", _, Fa, R:KoreSort, ListItem(S1:List) ListItem(S2:List)) => inclOut(R, qAll(Fa, qItemIn, S1, S2))
  rule [t504-list2set]: queryVal("SET.list2set", Cx, Fa, R:KoreSort, ListItem(L:List)) => selOut(Cx, collSet, R, qDedup(Fa, L, .List), .List)
  // MAPSET7: the seven hooks kk:c22-map-hooks and kk:c29-set-hooks rule (their rulings' sentences,
  // domains.md:276-278, 286-287, 295-296, 354, 370, 774, 791, at kk:t34-collection-values's values;
  // kk:t405-hook-attribute (A)). A key, value or default place is a list of its one value (decsOf).
  //   - K in_keys(M), true where K is one of M's keys, false where it is apart from each (c22 (5));
  //   - M[K] orDefault D, the value M pairs with K where K is one of M's keys, D where K is apart from
  //     each (c22 (2)), an undecided pair's answer otherwise, as at M[K] (lookIn; orDefaultAt);
  //   - M[K <- undef], the pairs of M whose key is apart from K: a K M does not bind removes nothing
  //     (c22 (4));
  //   - size(M), the number of M's pairs (c22 (5)), an Int literal of the result sort (intDv, as
  //     LIST.size's): dec decided M's keys pairwise two, so each pair counts once;
  //   - M[K <- V], the pairs of M whose key is apart from K, and K |-> V: one key has at most one
  //     value, so a pair of key K is replaced (c22 (3); t34 (1));
  //   - E in S, true where E is one of S's items, false where it is apart from each (c29 (2));
  //   - size(S), the number of S's items (c29 (2)), which dec decided pairwise two.
  // Where a key or item test is undecided the value is that test's answer, never a pick: crossOne and
  // qSelect stop with it, as at removeAll and keys (above).
  rule [c22-map-in-keys]: queryVal("MAP.in_keys", _, Fa, R:KoreSort, ListItem(ListItem(K:KorePattern)) ListItem(M:List))
    => inclOut(R, crossOne(Fa, K, keysOf(collMap, M)))
  rule [c22-map-lookup-or-default]: queryVal("MAP.lookupOrDefault", _, Fa, _, ListItem(M:List) ListItem(ListItem(K:KorePattern)) ListItem(ListItem(D:KorePattern)))
    => orDefaultAt(lookIn(Fa, M, K), D)
  rule [c22-map-remove]: queryVal("MAP.remove", Cx, Fa, R:KoreSort, ListItem(M:List) ListItem(ListItem(K:KorePattern)))
    => selOut(Cx, collMap, R, qSelect(Fa, qKeyIn, false, M, ListItem(K)), .List)
  rule [c22-map-size]: queryVal("MAP.size", _, _, R:KoreSort, ListItem(M:List)) => vals(ListItem(intDv(R, size(M)::Int)))
  rule [c22-map-update]: queryVal("MAP.update", Cx, Fa, R:KoreSort, ListItem(M:List) ListItem(ListItem(K:KorePattern)) ListItem(ListItem(V:KorePattern)))
    => selOut(Cx, collMap, R, qSelect(Fa, qKeyIn, false, M, ListItem(K)), ListItem(pr(K, V)))
  rule [c29-set-in]: queryVal("SET.in", _, Fa, R:KoreSort, ListItem(ListItem(E:KorePattern)) ListItem(S:List))
    => inclOut(R, crossOne(Fa, E, S))
  rule [c29-set-size]: queryVal("SET.size", _, _, R:KoreSort, ListItem(S:List)) => vals(ListItem(intDv(R, size(S)::Int)))
  rule queryVal(_, _, _, _, _) => evStop(unsupported(ticketUnbuilt())) [owise]   // queryOp's hooks, one list per place: none reaches it
  rule orDefaultAt(lookFound(V:KorePattern), _) => vals(ListItem(V))
  rule orDefaultAt(lookNone, D:KorePattern) => vals(ListItem(D))   // c22 (2): no key of the map, the default
  rule orDefaultAt(lookUndec(why(A:Answer)), _) => evStop(A)
  rule orDefaultAt(_, _) => evStop(unsupported(ticketUnbuilt())) [owise]   // lookIn's three forms: none reaches it

  // One item's test against the other collection's items: qItemIn, the item is one of them (crossOne);
  // qKeyIn, the pair's key is one of them; qPairIn, the other map holds the same pair, its key one of the
  // other's keys (lookIn) and the value there one element with the pair's value (keyBy). kSame, kApart, or
  // kUndec of the undecided pair's answer.
  rule qTest(Fa, qItemIn, P:KorePattern, L) => crossOne(Fa, P, L)
  rule qTest(Fa, qKeyIn, pr(K:KorePattern, _), L) => crossOne(Fa, K, L)
  rule qTest(Fa, qPairIn, pr(K:KorePattern, V:KorePattern), M) => pairBy(Fa, V, lookIn(Fa, M, K))
  rule qTest(_, _, _, _) => kNoItems [owise]   // dec's items are patterns and pairs: none reaches it
  rule pairBy(_, _, lookNone) => kApart
  rule pairBy(Fa, V:KorePattern, lookFound(V2:KorePattern)) => keyBy(Fa, V, V2)
  rule pairBy(_, _, lookUndec(W)) => kUndec(W)
  rule pairBy(_, _, _) => kNoItems [owise]
  // The items whose test answers kSame (B true) or kApart (B false), in order; an undecided test stops
  // (the worse answer over every undecided item).
  rule qSelect(_, _, _, .List, _) => selOk(.List)
  rule qSelect(Fa, T, B, ListItem(I) Is, L) => qSelBy(B, I, qTest(Fa, T, I, L), qSelect(Fa, T, B, Is, L))
  rule qSelBy(B, I, kSame, selOk(L)) => #if B #then selOk(ListItem(I) L) #else selOk(L) #fi
  rule qSelBy(B, I, kApart, selOk(L)) => #if B #then selOk(L) #else selOk(ListItem(I) L) #fi
  rule qSelBy(_, _, kUndec(W), selOk(_)) => selStop(W)
  rule qSelBy(_, _, kUndec(W1), selStop(W2)) => selStop(worse(W1, W2))
  rule qSelBy(_, _, kSame, selStop(W)) => selStop(W)
  rule qSelBy(_, _, kApart, selStop(W)) => selStop(W)
  rule qSelBy(_, _, kNoItems, _) => selStop(why(unsupported(ticketUnbuilt())))   // qTest's owise: none reaches it
  // L's items, each once: an item one element with one kept is dropped, one apart from every kept item
  // is kept, an undecided one stops.
  rule qDedup(_, .List, Acc) => selOk(Acc)
  rule qDedup(Fa, ListItem(P:KorePattern) Ps, Acc) => qDedupBy(Fa, P, crossOne(Fa, P, Acc), Ps, Acc)
  rule qDedup(_, ListItem(_) _, _) => selStop(why(unsupported(ticketUnbuilt()))) [owise]   // a list's items are patterns: none reaches it
  rule qDedupBy(Fa, _, kSame, Ps, Acc) => qDedup(Fa, Ps, Acc)
  rule qDedupBy(Fa, P, kApart, Ps, Acc) => qDedup(Fa, Ps, Acc ListItem(P))
  rule qDedupBy(_, _, kUndec(W), _, _) => selStop(W)
  rule qDedupBy(_, _, kNoItems, _, _) => selStop(why(unsupported(ticketUnbuilt())))
  // Every item passes (kSame), one fails (kApart, whatever the others give), else the worse undecided answer.
  rule qAll(_, _, .List, _) => kSame
  rule qAll(Fa, T, ListItem(I) Is, L) => allJoin(qTest(Fa, T, I, L), qAll(Fa, T, Is, L))
  rule allJoin(kApart, _) => kApart
  rule allJoin(kSame, V) => V
  rule allJoin(kUndec(_), kApart) => kApart
  rule allJoin(kUndec(W), kSame) => kUndec(W)
  rule allJoin(kUndec(W1), kUndec(W2)) => kUndec(worse(W1, W2))
  rule allJoin(kUndec(_), kNoItems) => kNoItems
  rule allJoin(kNoItems, _) => kNoItems
  rule inclOut(R:KoreSort, kSame) => vals(ListItem(boolDv(R, true)))
  rule inclOut(R:KoreSort, kApart) => vals(ListItem(boolDv(R, false)))
  rule inclOut(_, kUndec(why(A:Answer))) => evStop(A)
  rule inclOut(_, _) => evStop(unsupported(ticketUnbuilt())) [owise]
  rule selOut(Cx, K, R:KoreSort, selOk(L), Tail) => collOut(Cx, K, R, L Tail)
  rule selOut(_, _, _, selStop(why(A:Answer)), _) => evStop(A)
  rule selOut(_, _, _, _, _) => evStop(unsupported(ticketUnbuilt())) [owise]

  // A collection value of kind K at sort S written from its items: the unit at none, the element at one,
  // the concatenation of the first item's element and the rest's term at two or more, each symbol one
  // with its hook's role in K, result S and c1Sym's signature (collSym, roleSym: by hook, never by the
  // sort's concat{}(), element{}() or unit{}() key, kk:t794-collection-sort-keys).
  rule collSym(Cx, K, S:KoreSort, R) => roleSym(cxSy(Cx), cxAt(Cx), K, S, R, true)
  // collOutBy and its unwrittenBy read exactly the same roles at each length.
  // Pass noElem in the unused places so no declaration scan runs for them.
  rule collOut(Cx, K, S:KoreSort, .List)
    => collOutBy(collSym(Cx, K, S, roleUnit), noElem, noElem, K, .List)
  rule collOut(Cx, K, S:KoreSort, ListItem(I))
    => collOutBy(noElem, collSym(Cx, K, S, roleElem), noElem, K, ListItem(I))
  rule collOut(Cx, K, S:KoreSort, ListItem(I) ListItem(J) Is)
    => collOutBy(noElem, collSym(Cx, K, S, roleElem), collSym(Cx, K, S, roleConcat), K, ListItem(I) ListItem(J) Is)
  rule collOutBy(elemIs(U:KoreSymbolId), _, _, _, .List) => vals(ListItem(`kore'App`(U, .KoreSorts, .KorePatterns)))
  rule collOutBy(_, elemIs(E:KoreSymbolId), _, K, ListItem(I)) => vals(ListItem(`kore'App`(E, .KoreSorts, elemArgs(K, I))))
  rule collOutBy(_, elemIs(E:KoreSymbolId), elemIs(C:KoreSymbolId), K, ListItem(I) ListItem(J) Is) => vals(ListItem(collWrite(E, C, K, ListItem(I) ListItem(J) Is)))
  // The roles the write needs (none: the unit; one item: the element; more: the element and the
  // concatenation), read for unwrittenBy's elemMistyped.
  rule collOutBy(U, E, C, K, Is) => evStop(unsupported(unwrittenBy(unwrittenTicket(K),
      #if size(Is) ==Int 0 #then ListItem(U) #else #if size(Is) ==Int 1 #then ListItem(E) #else ListItem(E) ListItem(C) #fi #fi))) [owise]
  rule collWrite(E:KoreSymbolId, _, K, ListItem(I)) => `kore'App`(E, .KoreSorts, elemArgs(K, I))
  rule collWrite(E:KoreSymbolId, C:KoreSymbolId, K, ListItem(I) ListItem(J) Is)
    => `kore'App`(C, .KoreSorts, `kore'Patterns`(`kore'App`(E, .KoreSorts, elemArgs(K, I)), `kore'Patterns`(collWrite(E, C, K, ListItem(J) Is), .KorePatterns)))
  rule collWrite(_, C:KoreSymbolId, _, _) => `kore'App`(C, .KoreSorts, .KorePatterns) [owise]   // collOutBy writes one item or more: none reaches it
  rule elemArgs(collMap, pr(K:KorePattern, V:KorePattern)) => `kore'Patterns`(K, `kore'Patterns`(V, .KorePatterns))
  rule elemArgs(collSet, P:KorePattern) => `kore'Patterns`(P, .KorePatterns)
  rule elemArgs(collList, P:KorePattern) => `kore'Patterns`(P, .KorePatterns)
  rule elemArgs(collRMap, ri(_, A:KorePattern, _, B:KorePattern, V:KorePattern, G:KoreSymbolId))   // section 12 (d): the range G(A', B') and the value
    => `kore'Patterns`(`kore'App`(G, .KoreSorts, `kore'Patterns`(A, `kore'Patterns`(B, .KorePatterns))), `kore'Patterns`(V, .KorePatterns))
  rule elemArgs(_, _) => .KorePatterns [owise]   // dec's items are of the kind's shape: none reaches it
  rule unwrittenTicket(collList) => ticketListUnwritten()
  rule unwrittenTicket(_) => ticketCollUnwritten() [owise]
  // A value the text states but cannot write (k-rust-a8's ruling of 2026-11-30): where an entry
  // states the value of a hook's application (kk:t501-map-difference-removeall, kk:t502-map-update-all,
  // kk:t503-set-difference-intersection, kk:t504-list-membership-list2set for the total MAP and SET
  // operations; kk:t564-list-push for LIST.push; kk:t356-list-off-range (1) for LIST.range within
  // the list, its stated part) and the text declares no symbol of the role the write needs at the
  // result sort (the unit at no item, the element at one, the element and the concatenation at two or
  // more, each found by its hook, collSym and listSym; kk:t794-collection-sort-keys: a symbol builds
  // the role's value through its hook alone, whatever the sort's keys name), the value exists and is the one the entry states
  // in every model, so no reading parts it and the run ends there: the end unwritable(S, E), S the
  // result sort, E that entry, never a ticket. unwrAt(E, S, R) turns the writer's unwritten answer
  // in R into that end. R is the hook's own result, so an unwritten answer there is its writer's at
  // S: the arguments' answers are taken before (queryBy's dsStop, pushBy's decStop and argStop),
  // and the matcher's verdicts in R (crossOne, keyBy) write no value. E = "" (a hook no entry
  // states the value of, queryEntry) keeps R as it is: the RANGEMAP writers and section 12b's lists
  // keep the ticket until an entry is named for them. At LIST.range and LIST.make (n >= 0) the value
  // is stated by t356's part (1) under every reading of its open points, so E cites that part, written
  // "kk:t356-list-off-range (1)": the entry's full id, a space and the part in parentheses (../SCHEMA.md
  // 2.3, unwritable). The end stands after a step (native/controls/c6287-k224c-projection-free-over-make);
  // at a start no rule applies to, the run takes zero steps and its end is the start as written
  // (begun's zeroStepHeld; c2507, SET.difference with no unit hooked at the sort, lane K238); c2508 (a unit hooked at the sort, no unit{}() key) writes the value by the hook (t794).
  // ENDKIND4 (VENDKIND-05, -10): the end claims that no symbol of the text writes the value, and
  // kk:t454-sort-parametric-hook-signature [ruling.kore] (2) reads each instance of a symbol with sort
  // parameters as a symbol without them, so an instance at S whose hook has a role the value needs may
  // write it. unwrAt(Cx, N, E, S, R) asks that at the value's creation, with N the roles the value
  // needs (needs(K, U, El, C): K the collection kind, U, El and C whether it needs the unit, the
  // element and the concatenation; needsAny where the value's size is not known there). A symbol
  // with sort parameters, a hook, and S or a sort variable as its result (paramWriter) is passed
  // over only where its hook is one of K's three role hooks (collRole) and that role is not
  // needed: an element instance writes lists of one item only, never the empty list
  // (kk:t405-hook-attribute [ruling.kore] (2), kk:t34-collection-values (3)). Any other such symbol may
  // write the value, so the claim is not shown: the stop is unwritable("", E), whose empty sort no
  // text's sort writes (sortText is never ""), kept as unwritable is kept (rank 1, below every other
  // stop), and answered as the unwritten ticket (shownEnd, section 13).
  rule makeNeeds(N) => needs(collList, N ==Int 0, N >Int 0, N >Int 1)
  rule [a8-unwritable-terminal]: unwrAt(Cx, N, E, S:KoreSort, evStop(unsupported(T)))
    => evStop(unwritable(#if otherWriterAt(cxSy(Cx), cxAt(Cx), N, S, symIds(cxAt(Cx))) #then "" #else sortText(S) #fi, E))
    requires E =/=String "" andBool (T ==String ticketCollUnwritten() orBool T ==String ticketListUnwritten())
  rule unwrAt(_, _, _, _, R) => R [owise]
  rule otherWriterAt(_, _, _, _, .List) => false
  rule otherWriterAt(Sy, At, N, S:KoreSort, ListItem(G:KoreSymbolId) L)
    => (paramWriter(Sy, At, G, sortText(S)) andBool notBool paramRoleOff(At, G, N))
       orElseBool mixedConcatAt(At, G, S, Sy:Map [ G ] orDefault G) orElseBool offSigWriter(Sy, At, N, S, G)
       orElseBool otherWriterAt(Sy, At, N, S, L)
  rule otherWriterAt(Sy, At, N, S:KoreSort, ListItem(_) L) => otherWriterAt(Sy, At, N, S, L) [owise]
  // A symbol with no sort parameters, result S and a hook of a role the value needs, declared at
  // argument sorts other than the ones K's text states the hook at (c1Sym fails, so roleSym passes it
  // over), is still a candidate writer: what its application denotes at those sorts is
  // kk:t207-hook-result-sort's point (7), and under its decided default hook-carries the library
  // operation's graph is carried to the declared sorts, so the symbol may write the value (a SET.element
  // at an argument sort hooked INT.Int, as the item sort is, writes the set whose item is that integer:
  // a8's ruling Q69, 2026-12-14); under rest it writes it in some models. Only where no reading lets
  // such a symbol write the value is the claim that no symbol writes it shown, so the stop is
  // unwritable("", E), the unwritten ticket, as at paramWriter. ../SCHEMA.md 2.3's unwritable row
  // reads a role's symbol by its hook, whatever its argument sorts. The test withholds wherever c1Sym
  // fails, on an argument sort or on the result sort's own collection test (t405 (2)), wider than the
  // argument-sort case the ruling names and on the same sound side. The test reads G alone, so the fold
  // stays order-free. With needsAny (queryBy: the value's size is not known there) every role hook of
  // a collection kind counts.
  rule [unwritable-off-signature-writer]: offSigWriter(Sy, At, N, S:KoreSort, G:KoreSymbolId)
    => offSigDecl(Sy:Map [ G ] orDefault G, S) andThenBool notBool c1Sym(Sy, At, G) andThenBool roleHookNeeded(N, hookNamesIn(attrsAt(At, G)))
  rule offSigDecl(sym(.KoreSortVars, _:KoreSorts, R:KoreSort, _), S:KoreSort) => R ==K S
  rule offSigDecl(_, _) => false [owise]
  rule roleHookNeeded(_, .List) => false
  rule roleHookNeeded(needs(K, U, El, C), ListItem(H:String) Hs)
    => (collRole(K, H) =/=K roleOther andBool notBool roleNotNeeded(collRole(K, H), needs(K, U, El, C)))
       orBool roleHookNeeded(needs(K, U, El, C), Hs)
  rule roleHookNeeded(needsAny, ListItem(H:String) Hs) => roleHookAny(H) orBool roleHookNeeded(needsAny, Hs)
  rule roleHookNeeded(N, ListItem(_) Hs) => roleHookNeeded(N, Hs) [owise]
  rule roleHookAny(H) => collRole(collMap, H) =/=K roleOther orBool collRole(collSet, H) =/=K roleOther
                         orBool collRole(collList, H) =/=K roleOther orBool collRole(collRMap, H) =/=K roleOther
  // R8A-01: the size test assumes concatenation at (S,S) -> S. With another operand sort
  // even an empty collection may have a writing through that sort's unit (c7939).
  // t405 (2), (4) tests the domains at each position. Keep the ticket if a concatenation
  // could supply that writing, with or without sort parameters (t454 (2)).
  rule mixedConcatAt(At, G:KoreSymbolId, S:KoreSort,
         sym(_:KoreSortVars, `kore'Sorts`(A:KoreSort, `kore'Sorts`(B:KoreSort, .KoreSorts)), R:KoreSort, _))
    => (A =/=K R orBool B =/=K R) andThenBool sortInstOf(S, R)
       andThenBool (listHas(hookNamesIn(attrsAt(At, G)), "LIST.concat")
                    orBool listHas(hookNamesIn(attrsAt(At, G)), "SET.concat")
                    orBool listHas(hookNamesIn(attrsAt(At, G)), "MAP.concat"))
  rule mixedConcatAt(_, _, _, _) => false [owise]
  rule paramRoleOff(At, G:KoreSymbolId, needs(K, U, El, C)) => roleNotNeeded(collRole(K, hookOf(At, G)), needs(K, U, El, C))
  rule paramRoleOff(_, _, _) => false [owise]
  rule roleNotNeeded(roleUnit, needs(_, U, _, _)) => notBool U
  rule roleNotNeeded(roleElem, needs(_, _, El, _)) => notBool El
  rule roleNotNeeded(roleConcat, needs(_, _, _, C)) => notBool C
  rule roleNotNeeded(_, _) => false [owise]
  // The entry that states the value of each of section 12 (c)'s hooks whose value is a collection.
  // MAP.remove and MAP.update (MAPSET7) name none: their values rest on the case ruling
  // kk:c22-map-hooks, and a case id is no settled t-entry, so E = "" keeps their unwritten answer a
  // ticket until one is named (k-rust-a8's Q3 of 2026-12-04, under Q66).
  rule queryEntry(H) => "kk:t501-map-difference-removeall" requires H ==String "MAP.keys" orBool H ==String "MAP.removeAll" orBool H ==String "MAP.difference"
  rule queryEntry(H) => "kk:t502-map-update-all" requires H ==String "MAP.updateAll"
  rule queryEntry(H) => "kk:t503-set-difference-intersection" requires H ==String "SET.difference" orBool H ==String "SET.intersection" orBool H ==String "SET.union"
  rule queryEntry(H) => "kk:t504-list-membership-list2set" requires H ==String "SET.list2set"
  rule queryEntry(_) => "" [owise]
  // A sort's KORE text: a sort variable its name, an application its name and its arguments in braces.
  rule sortText(`kore'Sort'App`(N:KoreId, Ss:KoreSorts)) => idString(N) +String "{" +String sortsText(Ss) +String "}"
  rule sortText(N:KoreId) => idString(N)
  rule sortsText(.KoreSorts) => ""
  rule sortsText(`kore'Sorts`(S:KoreSort, .KoreSorts)) => sortText(S)
  rule sortsText(`kore'Sorts`(S:KoreSort, `kore'Sorts`(S2:KoreSort, Ss:KoreSorts))) => sortText(S) +String ", " +String sortsText(`kore'Sorts`(S2, Ss))

  // ================================================================ 12 (d). RANGEMAP (lane RANGEBUF2)
  //
  // k-rust-a8's ruling (2026-11-29), by the standing rule (a host hook for a library's arithmetic, in K
  // where the entry shows a dispute) and section 12's precedent: RANGEMAP values are the text's own
  // terms, as MAP's and SET's are. kore.k's host has no RANGEMAP hook, and kore.k never calls krust, the
  // implementation under test. So a range map is read from its written term (rmDec): its unit,
  // elementRng and concat symbols by their own hooks, at the library's signature (cSigOf rows, collRMap;
  // a Range place is SortRange{} by its whole name, kk:t798-hookless-library-sort-recognition (2)),
  // into a K List of entries ri(A, A', B, B', V, G): the range [A, B) written G(A', B'), A' and B' the
  // bound terms, A and B their Int values, V the value. A range map binds each key of each entry's range
  // to its value (kk:t565-rangemap-lookup-update (1), kk:t469-rangemap-element-choice-writings (1)).
  //   - The range constructor is the symbol whose id is the one kompile writes for K's RangeMap:Range
  //     (LblRangeMap'Coln'Range), whatever its symbol'Kywd' holds. Which symbol is the library's
  //     constructor is kk:t790-hook-constant-recognition's point (t790 (9), kk:t798 (3)): where the marks
  //     agree every reading gives that constructor; where they part the decided default is by-id
  //     (rangeMark, [t790-range-by-id]). A constructor of the text's own, kk:t761's foreign element (an
  //     element no production builds), leaves the hook reading it t468's rest, or one unnamed element
  //     where every hook read has an existence basis ([t761-range-foreign-element], lane COLLRESID3);
  //     any other symbol answers unsupported:range-arg, as idxOf answers at a List index.
  //   - A bound or key that is no Int (kk:t806-rangemap-non-int-arguments, settled; rmKeyOther, rule
  //     [t806-non-int-argument]): the pair is no range, so elementRng, updateRng and removeRng have no
  //     value there ([t806-element-non-int-lower], [t806-element-non-int-upper],
  //     [t806-update-non-int-no-value], [t806-remove-non-int-no-value]); the key is in no range map,
  //     so in_keys is false, lookupOrDefault its default and lookup no value ([t806-in-keys-non-int-false],
  //     [t806-or-default-non-int-default], [t806-lookup-non-int-no-value]). find_range and removeAll,
  //     none of t806's hooks, and a bound or key not known to be an Int or not, keep
  //     unsupported:range-arg.
  //   - Each key test is H1's literal fact on two Int literals (one element at one value, apart at two),
  //     read as the literals' values: a key k is in [A, B) where A <= k < B.
  //   - [A, B) r|-> V at B <= A (an empty or reversed range): kk:t469 empty-range-element, the registry's
  //     decided default empty-range-no-value (parameter rangemap-empty-range-element), no value, rule
  //     [t469-empty-range-no-value].
  //   - M N: the entries of both where no range of M meets one of N; where two meet,
  //     kk:t355-rangemap-off-domain's point, the decided default no-value (parameter rangemap-off-domain),
  //     rule [t355-concat-overlap-no-value].
  //   - k in_keys(M) and M [ k ] orDefault D (kk:t735-rangemap-unit-in-keys-or-default): whether some
  //     entry holds k; that entry's value, else D.
  //   - M [ k ] and find_range(M, k) (kk:t565-rangemap-lookup-update): the value, the range, of the entry
  //     holding k; at a key no entry holds, t355's point, no value ([t355-lookup-off-domain],
  //     [t355-find-range-off-domain]).
  //   - find_range observes how the keys are stored: an entry beside the one holding k (one's upper bound
  //     the other's lower) whose value is one element with its value (keyBy, the matcher's verdict; an
  //     undecided pair answers its own answer) is one range with it, kk:t469 contiguous-split-writing's
  //     decided default merged (parameter rangemap-contiguous-split-writing), rules
  //     [t469-contiguous-split-merged-right] and [t469-contiguous-split-merged-left]; the range is written
  //     G(A', B') from the outermost entries' bound terms, the text's own term.
  // An argument with no value leaves none (kk:t30-hooks-strict), else one not known its answer (the worse
  // of two), as at MAP.lookup; each value holds every residual its arguments hold, else silentAnswer
  // (keptOf). A unit, element or concatenation term with a value stands as its object term (standTerm,
  // collRole's collRMap rows), as a Map term does. A sentence that applies the symbol is
  // unsupported:hook-eq's. Since lane RANGE3, updateRng and removeRng too (rmUpd, rmRem below); since
  // RANGE4 difference, updateAll, inclusion, removeAll and size (rmOn below). The other RANGEMAP hooks
  // keep the gate's ticket (HOOK-PLAN 5 (e)).
  rule rangeOp(H) => H ==String "RANGEMAP.unit" orBool H ==String "RANGEMAP.elementRng" orBool H ==String "RANGEMAP.concat"
                     orBool H ==String "RANGEMAP.in_keys" orBool H ==String "RANGEMAP.lookupOrDefault"
                     orBool H ==String "RANGEMAP.lookup" orBool H ==String "RANGEMAP.find_range"
                     orBool H ==String "RANGEMAP.updateRng" orBool H ==String "RANGEMAP.removeRng"
                     orBool rmOnOp(H)
  rule ticketRangeArg()   => "unsupported:range-arg"
  rule ticketRangeMarks() => "unsupported:range-marks"
  rule ticketRangeRest()  => "unsupported:range-rest"
  rule rVal(ri(_, _, _, _, V, _)) => V
  // A key or bound: the value of an Int literal under an injection; rkNonInt where the value is no Int
  // (below); else the answer.
  // The injection must be at a pair of the subsort relation (injLink, as rmInjOk reads a range's
  // injection): off the relation inj{A, B} is an ordinary symbol (kk:t413 [ruling] (4)), whose value
  // at the literal no sentence ties to the literal's own value or orders against another key, and a
  // self pair inj{A, A} that no subsort{A, A}() writes is such a pair (t413 (2)-(3): its instance is
  // any function, not the identity). So the key is not known to be the Int n, nor no Int: the
  // hook that reads it is held as under several injections (evRangeRest, below: the application itself,
  // a residual of unknown definedness), the point it rests on being t413 (4) (HOOKS4, Astra's R4SB-2,
  // control c7712: a bijection swapping 1 and 2 at inj{SortKItem, SortKItem} turns a hit at key 1 into
  // the default). Where the text declares two or more injections, injLink holds of none, and the key
  // keeps rmKeyIntAt's t841 route (INJAPART4; controls c4139, c4390, c4391).
  // HOOKS5 (c7820, c7821). t399 (4)-(5) supplies injectivity on a link, which is true
  // even of an empty relation. Reading or writing a key or Range through it also needs
  // the instance's one-value fact (including the triangle of valued links). Require it
  // even with several injections. In a text with no Int sort, rmKeyOther can establish
  // that a value is no Int without asking which injection carries the convention.
  rule rmImage(Fa, I:KoreSymbolId, Ss:KoreSorts) => injLink(Fa, I, Ss) andBool oneValueAt(Fa, I, Ss) ==K noWhy
  rule rmKey(Cx, `kore'App`(I:KoreSymbolId, Ss:KoreSorts, Ps:KorePatterns)) => rmKeyIn(Cx, `kore'App`(I, Ss, Ps), injArg(`kore'App`(I, Ss, Ps)))
    requires injApp(cxSy(Cx), cxAt(Cx), `kore'App`(I, Ss, Ps)) andBool (injLink(cxFa(Cx), I, Ss) orBool rmInjSym(Cx) ==K severalSyms)
     andBool oneValueAt(cxFa(Cx), I, Ss) ==K noWhy
  rule [hooks4-range-key-off-relation]: rmKey(Cx, `kore'App`(I:KoreSymbolId, Ss:KoreSorts, Ps:KorePatterns)) => rkStop(evRangeRest)
    requires injApp(cxSy(Cx), cxAt(Cx), `kore'App`(I, Ss, Ps)) andBool notBool injLink(cxFa(Cx), I, Ss) andBool rmInjSym(Cx) =/=K severalSyms
  rule rmKey(_, _) => rkStop(evStop(unsupported(ticketRangeArg()))) [owise]
  rule rmKeyIn(Cx, P:KorePattern, \dv { S:KoreSort } ( L:KoreString ))
    => #if domainSort(cxAt(Cx), S, "INT.Int") #then rmKeyIntAt(rmInjSym(Cx), litOf(cxAt(Cx), S, L))
       #else rmKeyOther(Cx, P, S) #fi
  rule rmKeyIn(_, _, _) => rkStop(evStop(unsupported(ticketRangeArg()))) [owise]
  // A key or bound inj{S,T}(\dv{S}(L)) that rmKeyOther reads as no Int (rkNonInt) is so read whether
  // or not the \dv has its literal fact (k-rust-a8's OWEDDIAG ruling on owed miss (9)). Every
  // element the \dv has is no Int (rmKeyOther's test, kk:t401-inj-ctor-distinct (2)), so t806's
  // answers are the hook's value at each of them (kk:t806-rangemap-non-int-arguments), one value
  // whatever the \dv's elements are: the \dv adds no kk:t423-unstated-fact-conditional-end (7) pair.
  // A \dv with no literal fact (litWhy not noWhy: kk:t405-hook-attribute (11)-(13),
  // kk:t815-dv-outside-domain's no-sentence) may also have no element (control c7505), and there
  // inj(\dv) and every application holding it denote nothing (kk:t30-hooks-strict (1)): the
  // images' disjointness is about elements, not about there being one. So a value read at such a
  // key holds under \ceil(\dv) only, and each reader of rmKey carries that condition or states
  // nothing that needs it:
  //   - in_keys and lookupOrDefault, the two that give a value at rkNonInt (false, the default), are
  //     rmBy's: keptIn reads the arguments' keptResids, whose heldDvsIn lists the \dv (rule
  //     defdrop-held-dv-kept, the same litWhy test), so the value is silentAnswer where the run does
  //     not mark drops, and dropMark(V, \dv) under pDropMark, the residual of unknown definedness that
  //     a step's split (rule t03-rhs-undefined-split, section 5b, through markDs) and a premise's
  //     split condition on (controls c10830-c10832);
  //   - lookup, elementRng (rmBounds), updateRng and removeRng (rmRng) give no value, which is the
  //     application's in every model, the \dv's empty one included (t30 (1); control c10834), and
  //     find_range and removeAll keep unsupported:range-arg;
  //   - the matcher's choice reader (rmChSideBy) answers apart, a statement about elements that holds
  //     where the \dv has none (control c10833);
  //   - the range map's facts (rmShown: rmGuardBy, rmChGuardBy, rmElemProper's rmOneItem, rmChoiceBy)
  //     read an element's no value as they read a held one: no one value is stated.
  // Holding the hook at such a key (evRangeRest, kore.k before this reading) is the mutation
  // t806-range-key-held-dv-hook-held; reading rmBy's value without the \dv's condition is
  // t806-range-key-held-dv-existence-unread.
  // An Int literal under an injection, inj{I,T}(\dv{I}("n")) with I a sort of INT.Int's, is the hook's
  // Int key n only through the injection the hook's keys are injected by: K's account of subsorts
  // speaks of one injection, the one kk:t399-inj-coherence-convention's coherence is about, and a
  // RANGEMAP key or bound is that injection's value at an Int. Where the text declares exactly one
  // sortInjection{}() symbol, the application is of it, and the key is n (rmKeyLit). Where it
  // declares two or more, which of them that account is about is unstated (kk:t841-several-sort-
  // injections [ruling] (4)): no sentence of the text says that inj{I,T}(\dv{I}("n")) shares its
  // element with the hook's key n, nor that it does not (t841 [ruling] (8), [ruling.kore] (2); a8
  // 2026-12-02, INJAPART3). The hook that reads the key or bound is then held: its application is
  // the marker evRangeRest, which the reader turns into the application itself, a residual of unknown
  // definedness (rmStand, rmRestBy, rmOn's rmRestOf; residual, section 7), the point it rests on
  // being t841 (4) under several injections (a8's ruling of 2026-12-02 on c4139, INJAPART4). The
  // application denotes, in each model, exactly its value there: where the literal is the hook's n,
  // the hook's value at n; where it is no Int, none (kk:t806-rangemap-non-int-arguments) or t806's
  // value; it claims no existence, so it is no unnamed value (SCHEMA 2.3), and t423 (7)'s
  // undetermined form does not apply (the finals are what the held pattern denotes in each model). A
  // hook above it that reads its value holds too, so the smallest application whose value turns on
  // the point is the one held, and the rest of the term evaluates around it. t806's non-Int test
  // does the same there (rule t841-range-key-non-int-unstated, below). The count is rmInjSym's
  // (injSymIn, section 3b), order-free. Every reader of a key or bound goes through rmKey (rmBounds,
  // rmRng, the key hooks, rmChSideBy, which keeps its own answer at any stop), so this one site gates
  // them all. Reading n at every sortInjection{}() symbol is the mutation
  // t841-range-key-int-any-injection-taken.
  rule rmKeyIntAt(someSym(_:KoreSymbolId), D:DvLit) => rmKeyLit(D)
  rule [t841-range-key-int-unstated]: rmKeyIntAt(severalSyms, _:DvLit) => rkStop(evRangeRest)
  rule rmKeyIntAt(noSym, _:DvLit) => rkStop(evStop(unsupported(ticketRangeArg())))   // not reached: rmKey reads an application of a symbol injSym holds of
  rule rmKeyLit(dvLitInt(I)) => rk(I)
  rule rmKeyLit(_) => rkStop(evStop(unsupported(ticketRangeArg()))) [owise]
  // A value that is no Int (kk:t806-rangemap-non-int-arguments, settled): inj{S,T}(\dv{S}(L)), S no sort
  // of INT.Int's, where for every sort I the text declares with hook{}("INT.Int") the injections from S
  // and from I into T share no element: both pairs S < T and I < T are of the closed written relation
  // and no sort lies at or below both S and I, kk:t401-inj-ctor-distinct (2) as section 16 reads it
  // (injInjApart, the matcher's own test, rule t401-inj-inj-apart). Such a value equals no
  // inj{I,T}(n), so it is no Int key. Every other argument keeps unsupported:range-arg: a value
  // holding a residual or a variable, an Int sort's term that is no literal, an Int injected along a
  // chain (inj{A,T}(inj{I,A}(n)), an Int key), a sort that meets an Int sort, a pair off the relation,
  // and a term with no injection.
  // The test reads t401 (2) only where the text declares exactly one sortInjection{}() symbol, as
  // section 16's matcher does (rule t841-inj-inj-apart-unstated): where it declares two or more,
  // which of them t401's convention is about is unstated (kk:t841-several-sort-injections [ruling]
  // (4)), so whether the value shares its element with some inj{I,T}(n) is the unstated fact's
  // (t841 [ruling] (8), [ruling.kore] (2); a8 2026-12-02, INJAPART), and the hook reading it is held
  // as a residual, as at an Int literal (rule t841-range-key-int-unstated, above; a8 2026-12-02 on
  // c4139, INJAPART4): its application denotes its value in each model, t806's where the value is
  // no Int and the hook's where it is one, and claims no existence. Where the text declares no Int
  // sort, the value is no Int whatever the injections (rmApartInt over no sort), and t401 is not
  // read. The count is rmInjSym's (injSymIn, section 3b), order-free, read only where rmApartInt
  // holds at one Int sort or more. Taking the test at every sortInjection{}() symbol is the
  // mutation t841-range-key-non-int-any-injection-taken. Under several injections an Int literal
  // bound is held too (rule t841-range-key-int-unstated, above), so a map whose entries this test
  // meets beside such a bound is held whichever is read first.
  rule [t806-non-int-argument]: rmKeyOther(Cx, `kore'App`(F:KoreSymbolId, `kore'Sorts`(_:KoreSort, `kore'Sorts`(T:KoreSort, .KoreSorts)), _:KorePatterns), S:KoreSort)
    => rmKeyAt(Cx, F, S, T, intSortsIn(cxAt(Cx), attrIds(cxAt(Cx))))
  rule rmKeyOther(_, _, _) => rkStop(evStop(unsupported(ticketRangeArg()))) [owise]   // rmKey passes an injection application: none reaches it
  rule rmKeyAt(Cx, F:KoreSymbolId, S:KoreSort, T:KoreSort, Is:List) => rmKeyApart(Cx, Is, rmApartInt(cxFa(Cx), F, S, T, Is))
  rule rmKeyApart(_, _, false) => rkStop(evStop(unsupported(ticketRangeArg())))
  rule rmKeyApart(_, Is:List, true) => rkNonInt requires Is ==K .List
  rule rmKeyApart(Cx, Is:List, true) => rmKeyInjSym(rmInjSym(Cx)) requires Is =/=K .List
  rule rmKeyInjSym(someSym(_:KoreSymbolId)) => rkNonInt
  rule [t841-range-key-non-int-unstated]: rmKeyInjSym(severalSyms) => rkStop(evRangeRest)
  rule rmKeyInjSym(noSym) => rkStop(evStop(unsupported(ticketRangeArg())))   // not reached: rmApartInt at an Int sort reads injSym(F)
  // The Int sorts are listed in the text's order (attrIds, section 2): rmApartInt is an andBool over
  // them, the same for every order.
  rule intSortsIn(_, .List) => .List
  rule intSortsIn(At, ListItem(N:KoreId) L)
    => #if hookIs(At, N, "INT.Int") #then ListItem(`kore'Sort'App`(N, .KoreSorts)) intSortsIn(At, L) #else intSortsIn(At, L) #fi
  rule intSortsIn(At, ListItem(_) L) => intSortsIn(At, L) [owise]
  rule rmApartInt(_, _, _, _, .List) => true
  rule rmApartInt(Fa, F:KoreSymbolId, S:KoreSort, T:KoreSort, ListItem(I:KoreSort) L) => injInjApart(Fa, F, I, S, T) andBool rmApartInt(Fa, F, S, T, L)
  rule rmApartInt(_, _, _, _, _) => false [owise]
  // The range constructor by its two marks: rmMarks(K, N), K whether symbol'Kywd' names RangeMap:Range,
  // N whether the id does. kk:t790-hook-constant-recognition (9) names
  // RANGEMAP's hooks that read Range's [ _ , _ ) (elementRng, updateRng, removeRng, removeAll: rmRange
  // and rmRng, rmSetRng through rmRng), and its three readings speak of that production. Under the
  // decided default by-id (registry row hook-constant-recognition) the symbol is the constructor exactly
  // where its id names it, whatever symbol'Kywd' holds, and t565's values apply; any other symbol is
  // none of Range's constructors (kk:t761's foreign element where the text declares it a constructor,
  // [t761-range-foreign-element]; else unsupported:range-arg). The default never gives rmParted.
  // Alternatives: by-kywd, t790-by-kywd-taken-range (the constructor where symbol'Kywd' names it);
  // rest, t790-rest-taken-range (the constructor only where both marks name it; where they part,
  // rmParted, which only that mutant reaches: rest's statement gives the hooks' applications at such a
  // symbol no stated value, so a range read there is the marker evRangeRest, and the application that
  // reads it stays, a residual of unknown definedness (rmStand, rmRestBy, rmOn; lanes COLLRESID2,
  // COLLRESID3; before them, unsupported:range-marks)).
  rule rangeMark(Cx, G:KoreSymbolId) => rmMarks(kwOf(cxAt(Cx), G) ==String "RangeMap:Range", symString(G) ==String "LblRangeMap'Coln'Range")
  rule [t790-range-by-id]: rmMarks(_, N) => #if N #then rmIsRange #else rmNotRange #fi
  // A range map read from its term: decItems of its entries, decNone, or decStop.
  rule rmDec(Cx, Sg, Stk, Th, `kore'App`(G:KoreSymbolId, .KoreSorts, Ps:KorePatterns))
    => rmDecHead(collRole(collRMap, hookOf(cxAt(Cx), G)), plainHook(Cx, G), Cx, Sg, Stk, Th, G, Ps)
  rule rmDec(Cx, Sg, Stk, Th, P:KorePattern) => rmDecVal(Cx, Sg, Stk, Th, ev(Cx, Sg, Stk, Th, P)) [owise]
  rule rmDecHead(roleOther, _, Cx, Sg, Stk, Th, G:KoreSymbolId, Ps:KorePatterns) => rmDecVal(Cx, Sg, Stk, Th, ev(Cx, Sg, Stk, Th, `kore'App`(G, .KoreSorts, Ps)))
  rule rmDecHead(roleUnit, true, _, _, _, _, _, .KorePatterns) => decItems(.List)
  rule rmDecHead(roleElem, true, Cx, Sg, Stk, Th, G:KoreSymbolId, Ps:KorePatterns) => rmExist(rmExists(cxFa(Cx), G), rmElem(Cx, evArgs(Cx, Sg, Stk, Th, Ps)))
    requires rmValAt(cxFa(Cx), G)
  rule rmDecHead(roleElem, true, Cx, Sg, Stk, Th, G:KoreSymbolId, Ps:KorePatterns) => rmValForeign(rmExists(cxFa(Cx), G), Cx, evArgs(Cx, Sg, Stk, Th, Ps))
    requires notBool rmValAt(cxFa(Cx), G)   // c1Decl's value place no KItem
  // r|-> at a value place whose elements are no KItems (owed-miss ledger (12); k-rust-a8's ruling at
  // lane KILLERS AB5, DECISIONS.md "KILLERS AB5", which settles this place: a hook's library graph at
  // a declared argument sort that is not the library's, at the library's arity, states nothing at a
  // foreign element, and that is not "no value"; grounds DEEPREVIEW Q21, Q26). elementRng's graph
  // takes a Range and a KItem (domains.md:525); a value of a sort neither KItem nor below it is no
  // KItem, so no sentence of K's text states the map r|-> gives there, nor that it gives none. Where
  // the symbol's existence has a basis that reaches the text (rmExists: a written one-value fact, or
  // function{}() and total{}() together, as at [t761-range-foreign-element]), the application is one
  // range map of the sort's carrier that no sentence names: the marker evRangeForeign, which every
  // reader of the map takes as at a foreign range (rmExistCat, rmForeignAt, rmStand: the unnamed
  // element where the reading hook has a basis, the residual where not). It holds in every model:
  // the map is one element by the written basis, and no answer names it. HOOKSENT (b): an
  // undetermined answer downstream (two such maps the facts leave undecided) rests on two models that
  // give the applications two maps; each keeps every sentence of the text (the sort's concat, element
  // and unit marks state RANGEMAP's laws, which hold of any range maps) and elementRng's graph, which
  // states nothing at the foreign value (control c10157). The arguments must each be one element
  // first (valuesInAll, as rmElem reads the value), else their answer. Where no basis is written,
  // whether the application has a value is the point Q26 names, not decided here: the gate's ticket,
  // as before. The alternative, taken (MUTATIONS.toml): t207-element-range-foreign-value-ticket.
  rule [t207-element-range-foreign-value-unnamed]: rmValForeign(true, Cx, argVals(Vs:KorePatterns)) => decStop(evRangeForeign)
    requires valuesInAll(cxFa(Cx), Vs) ==K noWhy
  rule rmValForeign(_, _, argNone) => decNone
  rule rmValForeign(_, _, argStop(E)) => decStop(E)
  rule rmValForeign(_, _, _) => decStop(evStop(unsupported(ticketHook()))) [owise]   // no basis, or an argument not one element
  // r|->'s value place at the symbol's declared sort (c1Decl, [t207-hook-at-declared-sort-element-range]):
  // SortKItem{}, as at (2)'s signature, or a sort below it in the closed subsort relation, whose
  // elements are KItems. At any other sort an element is no argument of the library operation, and
  // the reading is not taken (the gate's ticket). True at every symbol of another hook.
  rule rmValAt(facts(Fu, _, _, At, Sy), G:KoreSymbolId) => rmValSort(Fu, Sy:Map [ G ] orDefault G)
    requires G in_keys(Sy) andBool hookOf(At, G) ==String "RANGEMAP.elementRng"
  rule rmValAt(_, _) => true [owise]
  rule rmValSort(Fu, sym(_, `kore'Sorts`(_:KoreSort, `kore'Sorts`(V:KoreSort, .KoreSorts)), _, _)) => V ==K kitemSort() orBool subBelow(V, kitemSort()) in Fu
  rule rmValSort(_, _) => true [owise]   // c1Sym admits r|-> at two places only: none reaches it
  rule rmDecHead(roleConcat, true, Cx, Sg, Stk, Th, G:KoreSymbolId, `kore'Patterns`(A:KorePattern, `kore'Patterns`(B:KorePattern, .KorePatterns)))
    => rmExistCat(rmExists(cxFa(Cx), G), rmCat(rmDec(Cx, Sg, Stk, Th, A), rmDec(Cx, Sg, Stk, Th, B)))
  rule rmDecHead(_, _, _, _, _, _, _, _) => decStop(evStop(unsupported(ticketUnbuilt()))) [owise]   // the numbers agree: the patterns are valid
  // A value that is itself a range map term is read as written (as decVal reads one); any other value
  // is ticketCollArg's. Which of the two is stated by one rule each (rmDecTerm by the test), so the
  // read of the term, which holds the context, is never an operand a conditional discards.
  rule rmDecVal(_, _, _, _, vals(.List)) => decNone
  rule rmDecVal(Cx, Sg, Stk, Th, vals(ListItem(V:KorePattern))) => rmDecTerm(collTermAt(collRMap, Cx, V), Cx, Sg, Stk, Th, V)
  rule rmDecVal(_, _, _, _, E) => rmDecStop(readStop(E)) [owise]   // K224: as decVal
  rule rmDecTerm(true, Cx, Sg, Stk, Th, V:KorePattern) => rmDec(Cx, Sg, Stk, Th, V)
  rule rmDecTerm(false, _, _, _, _, _) => decStop(evStop(unsupported(ticketCollArg())))
  rule rmDecStop(vals(_)) => decStop(evStop(unsupported(ticketCollArg())))
  rule rmDecStop(E) => decStop(E) [owise]
  // The payload must itself denote one element before a range can be stored, even for
  // size or a query that never compares payloads. valuesIn reads oneValueAt throughout
  // V, including off-relation instances where no embedding is needed (c7822, t413 (4)).
  rule rmElem(Cx, argVals(`kore'Patterns`(R:KorePattern, `kore'Patterns`(V:KorePattern, .KorePatterns)))) => rmRange(Cx, R, V)
    requires valuesIn(cxFa(Cx), V) ==K noWhy
  rule rmElem(_, argNone) => decNone
  rule rmElem(_, argStop(E)) => decStop(E)
  rule rmElem(_, _) => decStop(evStop(unsupported(ticketRangeArg()))) [owise]
  // The head's mark first (rangeMark), then the rule of that mark, so that no two rules overlap.
  rule rmRange(Cx, `kore'App`(G:KoreSymbolId, .KoreSorts, Ps:KorePatterns), V:KorePattern) => rmRangeAt(rangeMark(Cx, G), Cx, G, Ps, V)
  rule rmRange(_, _, _) => decStop(evStop(unsupported(ticketRangeArg()))) [owise]
  rule rmRangeAt(rmIsRange, Cx, G:KoreSymbolId, `kore'Patterns`(A:KorePattern, `kore'Patterns`(B:KorePattern, .KorePatterns)), V:KorePattern)
    => rmBounds(rmKey(Cx, A), A, rmKey(Cx, B), B, V, G)
    requires oneValueWhy(cxFa(Cx), G) ==K noWhy
  rule rmRangeAt(rmParted, _, _, _, _) => decStop(evRangeRest)   // t790's rest (9): the applications at it have no stated value (lanes COLLRESID2, COLLRESID3)
  rule [t761-range-foreign-element]: rmRangeAt(rmNotRange, Cx, G:KoreSymbolId, _, _) => decStop(evRangeForeign)
    requires ctorSelected(cxSy(Cx), cxAt(Cx), G)
  rule rmRangeAt(_, _, _, _, _) => decStop(evStop(unsupported(ticketRangeArg()))) [owise]
  // A range written with a constructor of the text's own (COLLRESID3, k-rust-a8's ruling (2) of
  // 2026-12-02 on COLLRESID2): the symbol is none of Range's constructors (rangeMark rmNotRange, t790's
  // decided by-id) and the text declares it a constructor of its own (ctorSelected: a plain symbol, no
  // function, injection, hook or alias), so the range is an element no production of K's text builds,
  // and such an element is unstated (kk:t761-library-constructor-sorts (5), settled). The hooks give
  // their operations "at every argument at which K's text states its value, and nothing else"
  // (kk:t405-hook-attribute A), and K's text states RANGEMAP's values only at ranges [ a , b )
  // (kk:t565-rangemap-lookup-update), so no sentence states a value of the hook that reads it, and
  // whether it has one is kk:t468-rand-uuid-results's point, which kk:t850-rangemap-foreign-range-results
  // takes at r|->, updateRng and removeRng (k-rust-a8's ruling of 2026-12-11 on DEEPREVIEW Q26, option
  // (b): their sentences speak of a range's keys, and K's text states none of such an element), decided
  // rest by its row rangemap-foreign-range-results: no value or one, each interpretation's. At the
  // concatenation above such an element and at any other RANGEMAP hook that reads such a map the point
  // is t468's own (kk:t405-hook-attribute (14)), decided rest as well; the rules below carry each label. Existence holds only on a basis that reaches the text
  // (rmExists): a written one-value fact of the symbol (oneValueWhy, bases (a) and (d)) or the
  // declaration's function{}() and total{}() together (basis (e), kk:t465-total-with-function, read on
  // the attribute strings whether or not a hook is present). The marker evRangeForeign carries "every
  // hook read so far has such a basis": the hook that takes the range (r|-> here, rmExist below;
  // updateRng, removeRng and removeAll at rmRngAt, read where their application is answered) and each
  // concatenation above it keep it where the symbol has a basis and turn it into evRangeRest where it
  // has none; the application that reads the map last is then one unnamed element (evRangeUnnamed,
  // unnamedValue) where it has a basis, else the residual of unknown definedness (rmResidOf), as the
  // hooks are strict (kk:t30-hooks-strict). Any other symbol at a Range place (a function's
  // application standing as a residual or an unnamed value, a hooked symbol) keeps
  // unsupported:range-arg: its element may be a range the text states.
  rule rmExists(facts(Fu, Di, In, At, Sy), F:KoreSymbolId)
    => oneValueWhy(facts(Fu, Di, In, At, Sy), F) ==K noWhy orBool (fnAttr(At, F) andBool symHas(At, F, #token("total", "KoreId")))
  // Which entry's point a firing is (k-rust-a8, 2026-12-11, on T469R5's report): at r|->, updateRng
  // and removeRng it is kk:t850-rangemap-foreign-range-results's (its (6)); at any other RANGEMAP hook
  // that reads such a map (the concatenation above the element, a lookup, removeAll, size and so on),
  // no sentence describes the hook there, so it is kk:t468-rand-uuid-results's point through
  // kk:t405-hook-attribute (14), decided rest by row random-and-uuid-results. The answer is the same
  // (rest); the rules are split so that each carries its point's label.
  rule [t850-range-foreign-rest]: rmExist(false, decStop(evRangeForeign)) => decStop(evRangeRest)
  rule rmExist(_, D) => D [owise]
  rule [t468-range-foreign-rest-concat]: rmExistCat(false, decStop(evRangeForeign)) => decStop(evRangeRest)
  rule rmExistCat(_, D) => D [owise]
  rule t850Hook(H) => H ==String "RANGEMAP.elementRng" orBool H ==String "RANGEMAP.updateRng" orBool H ==String "RANGEMAP.removeRng"
  rule [t465-range-foreign-unnamed]: rmForeignAt(true, _, evRangeForeign) => evRangeUnnamed
  rule [t850-range-foreign-rest-at]: rmForeignAt(false, H, evRangeForeign) => evRangeRest requires t850Hook(H)
  rule [t468-range-foreign-rest-at]: rmForeignAt(false, H, evRangeForeign) => evRangeRest requires notBool t850Hook(H)
  rule rmForeignAt(_, _, E) => E [owise]
  // Two stops met: a rest marker beside one whose hooks all have a basis is rest (the whole has no
  // stated existence); any other pair as worseEv ranks it.
  rule rmWorse(evRangeForeign, evRangeRest) => evRangeRest
  rule rmWorse(evRangeRest, evRangeForeign) => evRangeRest
  rule rmWorse(E1, E2) => worseEv(E1, E2) [owise]
  rule [t469-empty-range-no-value]: rmBounds(rk(I), _, rk(J), _, _, _) => decNone requires J <=Int I
  rule rmBounds(rk(I), A:KorePattern, rk(J), B:KorePattern, V:KorePattern, G:KoreSymbolId) => decItems(ListItem(ri(I, A, J, B, V, G))) requires I <Int J
  rule rmBounds(rkStop(E), _, rk(_), _, _, _) => decStop(E)
  rule rmBounds(rkStop(E), _, rkStop(_), _, _, _) => decStop(E)
  rule rmBounds(rk(_), _, rkStop(E), _, _, _) => decStop(E)
  // A pair with a bound that is no Int is no range of a range map: elementRng has no value at it,
  // whatever the other bound (kk:t806-rangemap-non-int-arguments, settled; an answering bound beside
  // it leaves no value either way). The two rules meet at two such bounds, alike.
  rule [t806-element-non-int-lower]: rmBounds(rkNonInt, _, _, _, _, _) => decNone
  rule [t806-element-non-int-upper]: rmBounds(_, _, rkNonInt, _, _, _) => decNone
  rule rmCat(decNone, _) => decNone
  rule rmCat(D:Dec, decNone) => decNone requires D =/=K decNone
  rule rmCat(decStop(E1), decStop(E2)) => decStop(rmWorse(E1, E2))
  rule rmCat(decStop(E), decItems(_)) => decStop(E)
  rule rmCat(decItems(_), decStop(E)) => decStop(E)
  rule rmCat(decItems(L1), decItems(L2)) => rmCross(rmMeetAny(L1, L2), L1, L2)
  rule rmCross(false, L1, L2) => decItems(L1 L2)
  rule [t355-concat-overlap-no-value]: rmCross(true, _, _) => decNone
  rule rmMeetAny(.List, _) => false
  rule rmMeetAny(ListItem(X:RItem) Xs, L) => rmMeetOne(X, L) orBool rmMeetAny(Xs, L)
  rule rmMeetAny(ListItem(_) Xs, L) => rmMeetAny(Xs, L) [owise]
  rule rmMeetOne(_, .List) => false
  rule rmMeetOne(X, ListItem(Y:RItem) L) => rmMeet(X, Y) orBool rmMeetOne(X, L)
  rule rmMeetOne(X, ListItem(_) L) => rmMeetOne(X, L) [owise]
  rule rmMeet(ri(A1, _, B1, _, _, _), ri(A2, _, B2, _, _, _)) => A1 <Int B2 andBool A2 <Int B1
  // The hooks: a unit, element or concatenation term stands; the queries read the map, then the rest.
  rule rmAt(H, true, Cx, Sg, Stk, Th, F:KoreSymbolId, Ps:KorePatterns)
    => rmStand(rmDec(Cx, Sg, Stk, Th, `kore'App`(F, .KoreSorts, Ps)), Cx, Sg, Stk, Th, `kore'App`(F, .KoreSorts, Ps))
    requires collRole(collRMap, H) =/=K roleOther
  rule rmAt("RANGEMAP.in_keys", true, Cx, Sg, Stk, Th, F:KoreSymbolId, `kore'Patterns`(K:KorePattern, `kore'Patterns`(M:KorePattern, .KorePatterns)))
    => rmByAt("RANGEMAP.in_keys", Cx, Sg, Stk, Th, F, M, evArgs(Cx, Sg, Stk, Th, `kore'Patterns`(K, .KorePatterns)))
  rule rmAt(H, true, Cx, Sg, Stk, Th, F:KoreSymbolId, `kore'Patterns`(M:KorePattern, Ps:KorePatterns))
    => rmByAt(H, Cx, Sg, Stk, Th, F, M, evArgs(Cx, Sg, Stk, Th, Ps))
    requires collRole(collRMap, H) ==K roleOther andBool H =/=String "RANGEMAP.in_keys" andBool notBool rmOnOp(H)
  rule rmAt(H, true, Cx, Sg, Stk, Th, F:KoreSymbolId, Ps:KorePatterns) => rmOn(H, Cx, Sg, Stk, Th, F, evArgs(Cx, Sg, Stk, Th, Ps))
    requires collRole(collRMap, H) ==K roleOther andBool H =/=String "RANGEMAP.in_keys" andBool rmOnOp(H)
  rule rmAt(_, _, _, _, _, _, _, _) => evStop(unsupported(ticketUnbuilt())) [owise]   // the places agree with the signature: none reaches it
  rule rmStand(decItems(_), Cx, Sg, Stk, Th, P:KorePattern) => vals(ListItem(standTerm(collRMap, Cx, Sg, Stk, Th, P)))
  rule rmStand(decNone, _, _, _, _, _) => vals(.List)
  rule rmStand(decStop(E), _, _, _, _, _) => E requires E =/=K evRangeRest andBool E =/=K evRangeForeign
  rule rmStand(decStop(evRangeRest), Cx, Sg, Stk, Th, P:KorePattern) => rmResidOf(Sg, standTerm(collRMap, Cx, Sg, Stk, Th, P))
  // The term's own head was read by rmExist (rmDecHead), so the marker left says it has a basis.
  rule rmStand(decStop(evRangeForeign), Cx, Sg, Stk, Th, P:KorePattern) => rmUnnOf(standTerm(collRMap, Cx, Sg, Stk, Th, P))
  rule rmUnnOf(`kore'App`(F:KoreSymbolId, .KoreSorts, Ps:KorePatterns)) => unnamedValue(F, Ps)
  rule rmUnnOf(_) => evStop(unsupported(ticketUnbuilt())) [owise]   // standTerm of an application is an application: none reaches it
  // A point read rest (lane COLLRESID2) gives the marker evRangeRest, as at rmOn's hooks (below): at a
  // unit, element or concatenation term (rmStand), at a query or an update over the map M (rmRestBy).
  // The text fixes no value and no absence there, so F(Vs) is none or one element, as each
  // interpretation gives (kk:t13-fn-no-equation's rest at a hook): the run carries the application
  // itself, a residual of unknown definedness (residual, section 7), as rmOn, hookRestBy at H1's and
  // collRestBy at LIST's do. The application is F at M's term as it stands (standTerm, as rmStand
  // writes a value) and the other arguments' values, in F's own order (rmRestPs: in_keys takes the
  // key first), built by rmResidOf alone, so that the mark's key is one term on both runs. The fork
  // that residual asks for marks the application (pResid in Sg); on the rerun the same point gives
  // evRangeRest again, at the same values, and rmResidBy gives the marked application as its own
  // value. The decided readings give the marker at an element no production builds whose hooks have
  // no existence basis (rmExist, rmForeignAt; lane COLLRESID3); it is also the value of the
  // "-rest-taken" readings of kk:t355-rangemap-off-domain, kk:t469-rangemap-element-choice-writings,
  // kk:t717-rangemap-update-improper-range and kk:t736-rangemap-keys-size (MUTATIONS.toml), so those
  // readings give an end by value where they gave a ticket before. An argument with no known answer
  // beside the marker answers its own answer (the worse of two at rmBy, kk:t30-hooks-strict).
  rule rmByAt(H, Cx, Sg, Stk, Th, F:KoreSymbolId, M:KorePattern, A:EvArgs)
    => rmRestBy(rmForeignAt(rmExists(cxFa(Cx), F), H, rmBy(H, Cx, Sg, F, rmDec(Cx, Sg, Stk, Th, M), A)), Cx, Sg, Stk, Th, H, F, M, A)
  rule rmRestBy(E, _, _, _, _, _, _, _, _) => E requires E =/=K evRangeRest andBool E =/=K evRangeUnnamed
  rule rmRestBy(evRangeRest, Cx, Sg, Stk, Th, H, F:KoreSymbolId, M:KorePattern, argVals(Vs:KorePatterns))
    => rmResidOf(Sg, `kore'App`(F, .KoreSorts, rmRestPs(H, standTerm(collRMap, Cx, Sg, Stk, Th, M), Vs)))
  rule rmRestBy(evRangeRest, _, _, _, _, _, _, _, argStop(E)) => E
  rule rmRestBy(evRangeRest, _, _, _, _, _, _, _, argNone) => vals(.List)   // rmBy gives no value at argNone: none reaches it
  // At an element no production builds, every hook read with an existence basis (rmForeignAt, above):
  // the application is one element no sentence names (COLLRESID3).
  rule rmRestBy(evRangeUnnamed, Cx, Sg, Stk, Th, H, F:KoreSymbolId, M:KorePattern, argVals(Vs:KorePatterns))
    => unnamedValue(F, rmRestPs(H, standTerm(collRMap, Cx, Sg, Stk, Th, M), Vs))
  rule rmRestBy(evRangeUnnamed, _, _, _, _, _, _, _, argStop(E)) => E
  rule rmRestBy(evRangeUnnamed, _, _, _, _, _, _, _, argNone) => vals(.List)   // rmBy gives no value at argNone: none reaches it
  rule rmRestBy(_, _, _, _, _, _, _, _, _) => evStop(unsupported(ticketUnbuilt())) [owise]   // evArgs's three forms: none reaches it
  rule rmRestPs("RANGEMAP.in_keys", M:KorePattern, `kore'Patterns`(K:KorePattern, .KorePatterns)) => `kore'Patterns`(K, `kore'Patterns`(M, .KorePatterns))
  rule rmRestPs(H, M:KorePattern, Vs:KorePatterns) => `kore'Patterns`(M, Vs) requires H =/=String "RANGEMAP.in_keys"
  rule rmRestPs(_, M:KorePattern, Vs:KorePatterns) => `kore'Patterns`(M, Vs) [owise]   // in_keys has one key: none reaches it
  rule rmResidOf(Sg, `kore'App`(F:KoreSymbolId, .KoreSorts, Ps:KorePatterns)) => rmResidBy(pResid(`kore'App`(F, .KoreSorts, Ps)) in_keys(Sg), F, Ps)
  rule rmResidOf(_, _) => evStop(unsupported(ticketUnbuilt())) [owise]   // standTerm of an application is an application: none reaches it
  rule rmResidBy(true, F:KoreSymbolId, Ps:KorePatterns) => vals(ListItem(`kore'App`(F, .KoreSorts, Ps)))
  rule rmResidBy(false, F:KoreSymbolId, Ps:KorePatterns) => residual(F, Ps, resUnknown)
  rule rmBy(_, _, _, _, _, argNone) => vals(.List)
  rule rmBy(_, _, _, _, decNone, A:EvArgs) => vals(.List) requires A =/=K argNone
  rule rmBy(_, _, _, _, decStop(E), argVals(_)) => E
  rule rmBy(_, _, _, _, decStop(E1), argStop(E2)) => worseEv(E1, E2)
  rule rmBy(_, _, _, _, decItems(_), argStop(E)) => E
  rule rmBy(H, Cx, Sg, F:KoreSymbolId, decItems(Is), argVals(Vs:KorePatterns))
    => keptIn(cxAt(Cx), Sg, rmResids(cxAt(Cx), Sg, Is) keptResidsAll(cxAt(Cx), Sg, Vs), rmVal(H, Cx, resultAt(cxSy(Cx), F), Is, Vs))
  rule rmBy(_, _, _, _, _, _) => evStop(unsupported(ticketUnbuilt())) [owise]
  rule rmResids(_, _, .List) => .List
  rule rmResids(At, Sg, ListItem(ri(_, A:KorePattern, _, B:KorePattern, V:KorePattern, _)) Is) => keptResids(At, Sg, A) keptResids(At, Sg, B) keptResids(At, Sg, V) rmResids(At, Sg, Is)
  rule rmResids(At, Sg, ListItem(_) Is) => rmResids(At, Sg, Is) [owise]
  rule rmVal("RANGEMAP.in_keys", Cx, R:KoreSort, Is, `kore'Patterns`(K:KorePattern, .KorePatterns)) => rmInKeys(R, rmFind(rmKey(Cx, K), Is))
  rule rmVal("RANGEMAP.lookupOrDefault", Cx, _, Is, `kore'Patterns`(K:KorePattern, `kore'Patterns`(D:KorePattern, .KorePatterns)))
    => rmOrDefault(rmFind(rmKey(Cx, K), Is), D)
    requires valuesIn(cxFa(Cx), D) ==K noWhy
  rule rmVal("RANGEMAP.lookup", Cx, _, Is, `kore'Patterns`(K:KorePattern, .KorePatterns)) => rmLookup(rmFind(rmKey(Cx, K), Is))
  rule rmVal("RANGEMAP.find_range", Cx, _, Is, `kore'Patterns`(K:KorePattern, .KorePatterns)) => rmFindRange(rmGrow(cxFa(Cx), rmFind(rmKey(Cx, K), Is), Is))
  rule rmVal("RANGEMAP.updateRng", Cx, R:KoreSort, Is, `kore'Patterns`(Q:KorePattern, `kore'Patterns`(V:KorePattern, .KorePatterns)))
    => rmUpd(Cx, R, rmRng(Cx, Q), Is, V)
    requires valuesIn(cxFa(Cx), V) ==K noWhy
  rule rmVal(_, _, _, _, _) => evStop(unsupported(ticketRangeArg())) [owise]
  // A Range argument read as written, its bounds and their terms: rr(A, A', B, B', G) of G(A', B'), at
  // every A and B, so that a range that holds no key reaches the operation's own rule (kk:t717), not
  // the element's ([t469-empty-range-no-value]).
  rule rmRng(Cx, `kore'App`(G:KoreSymbolId, .KoreSorts, Ps:KorePatterns)) => rmRngAt(rangeMark(Cx, G), Cx, G, Ps)
  rule rmRng(_, _) => rrStop(evStop(unsupported(ticketRangeArg()))) [owise]
  rule rmRngAt(rmIsRange, Cx, G:KoreSymbolId, `kore'Patterns`(A:KorePattern, `kore'Patterns`(B:KorePattern, .KorePatterns)))
    => rmRngBy(rmKey(Cx, A), A, rmKey(Cx, B), B, G)
    requires oneValueWhy(cxFa(Cx), G) ==K noWhy
  rule rmRngAt(rmParted, _, _, _) => rrStop(evRangeRest)   // as rmRangeAt's (lanes COLLRESID2, COLLRESID3)
  rule [t761-range-foreign-element-rng]: rmRngAt(rmNotRange, Cx, G:KoreSymbolId, _) => rrStop(evRangeForeign)   // as rmRangeAt's: the reading hook's basis decides where it is answered (rmRestBy, rmOn)
    requires ctorSelected(cxSy(Cx), cxAt(Cx), G)
  rule rmRngAt(_, _, _, _) => rrStop(evStop(unsupported(ticketRangeArg()))) [owise]
  rule rmRngBy(rk(I), A:KorePattern, rk(J), B:KorePattern, G:KoreSymbolId) => rr(I, A, J, B, G)
  rule rmRngBy(rkStop(E), _, rk(_), _, _) => rrStop(E)
  rule rmRngBy(rkStop(E), _, rkStop(_), _, _) => rrStop(E)
  rule rmRngBy(rk(_), _, rkStop(E), _, _) => rrStop(E)
  // A bound that is no Int: the pair is no range (kk:t806-rangemap-non-int-arguments), rrNonInt, read
  // by each operation's own rule. The two rules meet at two such bounds, alike.
  rule [t806-range-non-int-lower]: rmRngBy(rkNonInt, _, _, _, _) => rrNonInt
  rule [t806-range-non-int-upper]: rmRngBy(_, _, rkNonInt, _, _) => rrNonInt
  // M [ R <- V ] and M [ R <- undef ] at a proper range [I, J): M's entries less the keys of R
  // (kk:t565-rangemap-lookup-update (4), kk:t359-rangemap-remove-absent (3)), and for the update the
  // entry R r|-> V; the parts of an entry R cuts are written from the entry's and R's bound terms.
  // Nothing is merged here: contiguous entries of one value are one range where an observer reads
  // the ranges (find_range, keys, size), so the result keeps the parts as written. At a range that
  // holds no key, kk:t717-rangemap-update-improper-range's two points: the update at the registry's
  // decided default update-no-value (parameter rangemap-update-improper-range), no value; the removal
  // at the text's value, M (t717 (2), which settles it: the part of R present in M is no key, so
  // removing it removes no binding; the registry row rangemap-remove-improper-range is dropped by
  // a8's ruling on KCore's rel51, 2026-11-29): M's entries as they are, written by rmOut
  // ([t717-remove-improper-unchanged]). The alternatives, taken (MUTATIONS.toml):
  // t717-remove-rest-taken (the marker evRangeRest, which rmOn turns into the application's residual
  // of unknown definedness, the decision this replaces) and t717-remove-no-value-evidence (an
  // implementation's measured abort, no reading).
  rule [t565-update]: rmUpd(Cx, R:KoreSort, rr(I, A:KorePattern, J, B:KorePattern, G:KoreSymbolId), Is, V:KorePattern)
    => rmOut(Cx, R, rmCut(Is, I, A, J, B) ListItem(ri(I, A, J, B, V, G)))
    requires I <Int J
  rule [t717-update-improper-no-value]: rmUpd(_, _, rr(I, _, J, _, _), _, _) => vals(.List) requires J <=Int I
  rule rmUpd(_, _, rrStop(E), _, _) => E
  rule [t806-update-non-int-no-value]: rmUpd(_, _, rrNonInt, _, _) => vals(.List)
  rule [t359-remove]: rmRem(Cx, R:KoreSort, rr(I, A:KorePattern, J, B:KorePattern, _), Is) => rmOut(Cx, R, rmCut(Is, I, A, J, B)) requires I <Int J
  rule [t717-remove-improper-unchanged]: rmRem(Cx, R:KoreSort, rr(I, _, J, _, _), Is) => rmOut(Cx, R, Is) requires J <=Int I
  rule rmRem(_, _, rrStop(E), _) => E
  rule [t806-remove-non-int-no-value]: rmRem(_, _, rrNonInt, _) => vals(.List)
  // A RangeMap value written in the result sort's own unit, element and concatenation symbols (collOut,
  // section 12 (c)), its entries in the order kept.
  rule rmOut(Cx, R:KoreSort, Is) => collOut(Cx, collRMap, R, Is)
  rule rmCut(.List, _, _, _, _) => .List
  rule rmCut(ListItem(X:RItem) Is, I, A:KorePattern, J, B:KorePattern) => rmCutOne(X, I, A, J, B) rmCut(Is, I, A, J, B)
  rule rmCut(ListItem(_) Is, I, A:KorePattern, J, B:KorePattern) => rmCut(Is, I, A, J, B) [owise]
  // An entry less the keys of [I, J): itself where the two do not meet, else its part below I and its
  // part from J, each where it holds a key.
  rule rmCutOne(ri(C, CP:KorePattern, D, DP:KorePattern, W:KorePattern, H:KoreSymbolId), I, A:KorePattern, J, B:KorePattern)
    => #if D <=Int I orBool J <=Int C #then ListItem(ri(C, CP, D, DP, W, H)) #else rmPiece(C, CP, I, A, W, H) rmPiece(J, B, D, DP, W, H) #fi
  rule rmPiece(C, CP:KorePattern, D, DP:KorePattern, W:KorePattern, H:KoreSymbolId) => #if C <Int D #then ListItem(ri(C, CP, D, DP, W, H)) #else .List #fi
  // The entry holding a key (the ranges of a map's entries do not meet, so at most one), rMiss, or the
  // key's answer.
  rule rmFind(rkStop(E), _) => rStop(E)
  rule rmFind(rkNonInt, _) => rNonInt
  rule rmFind(rk(_), .List) => rMiss
  rule rmFind(rk(K), ListItem(ri(A, AP:KorePattern, B, BP:KorePattern, V:KorePattern, G:KoreSymbolId)) Is)
    => #if A <=Int K andBool K <Int B #then rHit(ri(A, AP, B, BP, V, G)) #else rmFind(rk(K), Is) #fi
  rule rmFind(rk(K), ListItem(_) Is) => rmFind(rk(K), Is) [owise]
  rule [t735-in-keys]: rmInKeys(R:KoreSort, rHit(_)) => vals(ListItem(boolDv(R, true)))
  rule [t735-not-in-keys]: rmInKeys(R:KoreSort, rMiss) => vals(ListItem(boolDv(R, false)))
  rule rmInKeys(_, rStop(E)) => E
  rule [t735-or-default-bound]: rmOrDefault(rHit(X:RItem), _) => vals(ListItem(rVal(X)))
  rule [t735-or-default-unbound]: rmOrDefault(rMiss, D:KorePattern) => vals(ListItem(D))
  rule rmOrDefault(rStop(E), _) => E
  rule [t565-lookup]: rmLookup(rHit(X:RItem)) => vals(ListItem(rVal(X)))
  rule [t355-lookup-off-domain]: rmLookup(rMiss) => vals(.List)
  rule rmLookup(rStop(E)) => E
  rule [t565-find-range]: rmFindRange(rHit(ri(_, A:KorePattern, _, B:KorePattern, _, G:KoreSymbolId)))
    => vals(ListItem(`kore'App`(G, .KoreSorts, `kore'Patterns`(A, `kore'Patterns`(B, .KorePatterns)))))
  rule [t355-find-range-off-domain]: rmFindRange(rMiss) => vals(.List)
  rule rmFindRange(rStop(E)) => E
  // A key that is no Int is in no range map (kk:t806-rangemap-non-int-arguments, settled): in_keys is
  // false, lookupOrDefault gives its default, lookup has no value. find_range is none of t806's hooks,
  // so it keeps the argument's ticket there.
  rule [t806-in-keys-non-int-false]: rmInKeys(R:KoreSort, rNonInt) => vals(ListItem(boolDv(R, false)))
  rule [t806-or-default-non-int-default]: rmOrDefault(rNonInt, D:KorePattern) => vals(ListItem(D))
  rule [t806-lookup-non-int-no-value]: rmLookup(rNonInt) => vals(.List)
  rule rmFindRange(rNonInt) => evStop(unsupported(ticketRangeArg()))
  // The entry holding the key grown by its neighbours of one value (merged): rightwards first, then
  // leftwards; a neighbour apart stops that side, an undecided one answers its answer.
  rule rmGrow(Fa, rHit(X:RItem), Is) => rmGrowR(Fa, X, rmAfter(X, Is), Is)
  rule rmGrow(_, H, _) => H [owise]
  rule rmGrowR(Fa, X:RItem, rHit(Y:RItem), Is) => rmJoinR(Fa, X, Y, keyBy(Fa, rVal(X), rVal(Y)), Is)
  rule rmGrowR(Fa, X:RItem, _, Is) => rmGrowL(Fa, X, rmBefore(X, Is), Is) [owise]
  rule [t469-contiguous-split-merged-right]: rmJoinR(Fa, ri(A, AP:KorePattern, _, _, V:KorePattern, G:KoreSymbolId), ri(_, _, B, BP:KorePattern, _, _), kSame, Is)
    => rmGrow(Fa, rHit(ri(A, AP, B, BP, V, G)), Is)
  rule rmJoinR(Fa, X:RItem, _, kApart, Is) => rmGrowL(Fa, X, rmBefore(X, Is), Is)
  rule rmJoinR(_, _, _, kUndec(why(A:Answer)), _) => rStop(evStop(A))
  rule rmJoinR(_, _, _, _, _) => rStop(evStop(unsupported(ticketUnbuilt()))) [owise]   // keyBy's verdicts: none reaches it
  rule rmGrowL(Fa, X:RItem, rHit(Y:RItem), Is) => rmJoinL(Fa, X, Y, keyBy(Fa, rVal(X), rVal(Y)), Is)
  rule rmGrowL(_, X:RItem, _, _) => rHit(X) [owise]
  rule [t469-contiguous-split-merged-left]: rmJoinL(Fa, ri(_, _, B, BP:KorePattern, V:KorePattern, G:KoreSymbolId), ri(A, AP:KorePattern, _, _, _, _), kSame, Is)
    => rmGrowL(Fa, ri(A, AP, B, BP, V, G), rmBefore(ri(A, AP, B, BP, V, G), Is), Is)
  rule rmJoinL(_, X:RItem, _, kApart, _) => rHit(X)
  rule rmJoinL(_, _, _, kUndec(why(A:Answer)), _) => rStop(evStop(A))
  rule rmJoinL(_, _, _, _, _) => rStop(evStop(unsupported(ticketUnbuilt()))) [owise]   // keyBy's verdicts: none reaches it
  rule rmAfter(_, .List) => rMiss
  rule rmAfter(ri(A, AP:KorePattern, B, BP:KorePattern, V:KorePattern, G:KoreSymbolId), ListItem(ri(C, CP:KorePattern, D, DP:KorePattern, W:KorePattern, H:KoreSymbolId)) Is)
    => #if C ==Int B #then rHit(ri(C, CP, D, DP, W, H)) #else rmAfter(ri(A, AP, B, BP, V, G), Is) #fi
  rule rmAfter(X, ListItem(_) Is) => rmAfter(X, Is) [owise]
  rule rmBefore(_, .List) => rMiss
  rule rmBefore(ri(A, AP:KorePattern, B, BP:KorePattern, V:KorePattern, G:KoreSymbolId), ListItem(ri(C, CP:KorePattern, D, DP:KorePattern, W:KorePattern, H:KoreSymbolId)) Is)
    => #if D ==Int A #then rHit(ri(C, CP, D, DP, W, H)) #else rmBefore(ri(A, AP, B, BP, V, G), Is) #fi
  rule rmBefore(X, ListItem(_) Is) => rmBefore(X, Is) [owise]
  // Lane RANGE4: removeRng, difference, updateAll, inclusion, removeAll and size, each computed from its
  // arguments' values (rmOn), so that a second collection is read with the run's facts and readings.
  // The application F(Vs) the readings marked a residual is its own value, its mark read back first
  // (as substAt and H1's hookAtBy read one); a point read rest (a mutant's) gives the marker
  // evRangeRest, which rmOn turns into that residual, of unknown definedness (residual, section 7).
  //   - M1 -RangeMap M2 (kk:t737-rangemap-difference-update-all (2)): M1's entries less, for each entry
  //     of M2 meeting one of M1 whose value is one element with its value (keyBy, the matcher's verdict;
  //     an undecided pair answers its own answer), the keys of M2's range ([t737-difference]).
  //   - updateRangeMap(M1, M2) (t737 (3)): M1's entries less the keys of every range of M2, then M2's
  //     entries ([t737-update-all]).
  //   - M1 <=RangeMap M2 (kk:t467-rangemap-inclusion): whether M1 -RangeMap M2 binds no key, which is
  //     every key of M1 bound in M2 to the same value ([t467-inclusion]).
  //   - removeAll(M, S) (kk:t359-rangemap-remove-absent (2)): M less the keys of each range of S, each
  //     Set member a Range under its injection into KItem; a range of S that holds no key removes
  //     nothing, t717 (2)'s M ([t717-remove-all-improper-unchanged]).
  //   - size(M) (kk:t736-rangemap-keys-size): the number of M's entries with contiguous entries of one
  //     value merged, the registry's decided default merged (parameter rangemap-adjacent-keys-and-size),
  //     by its own rule [t736-merged], whichever way the map was built.
  // Nothing is merged in a written value; the parts are written from the entries' and ranges' bound terms.
  rule rmOnOp(H) => H ==String "RANGEMAP.removeRng" orBool H ==String "RANGEMAP.difference" orBool H ==String "RANGEMAP.updateAll"
                    orBool H ==String "RANGEMAP.inclusion" orBool H ==String "RANGEMAP.removeAll" orBool H ==String "RANGEMAP.size"
                    orBool H ==String "RANGEMAP.keys" orBool H ==String "RANGEMAP.keys_list" orBool H ==String "RANGEMAP.values"
                    orBool H ==String "RANGEMAP.choice"
  rule rmOn(_, _, Sg, _, _, F:KoreSymbolId, argVals(Vs:KorePatterns)) => vals(ListItem(`kore'App`(F, .KoreSorts, Vs)))
    requires pResid(`kore'App`(F, .KoreSorts, Vs)) in_keys(Sg)
  rule rmOn(H, Cx, Sg, Stk, Th, F:KoreSymbolId, argVals(Vs:KorePatterns))
    => rmRestOf(F, Vs, rmForeignAt(rmExists(cxFa(Cx), F), H, keptIn(cxAt(Cx), Sg, keptResidsAll(cxAt(Cx), Sg, Vs), rmOnBy(H, Cx, Sg, Stk, Th, resultAt(cxSy(Cx), F), Vs))))
    requires notBool pResid(`kore'App`(F, .KoreSorts, Vs)) in_keys(Sg)
  rule rmOn(_, _, _, _, _, _, argNone) => vals(.List)
  rule rmOn(_, _, _, _, _, _, argStop(E)) => E
  rule rmOn(_, _, _, _, _, _, _) => evStop(unsupported(ticketUnbuilt())) [owise]   // evArgs's three forms: none reaches it
  rule rmRestOf(F:KoreSymbolId, Vs:KorePatterns, evRangeRest) => residual(F, Vs, resUnknown)
  rule rmRestOf(F:KoreSymbolId, Vs:KorePatterns, evRangeUnnamed) => unnamedValue(F, Vs)
  rule rmRestOf(_, _, E) => E [owise]
  rule rmOnBy("RANGEMAP.removeRng", Cx, Sg, Stk, Th, R:KoreSort, `kore'Patterns`(M:KorePattern, `kore'Patterns`(Q:KorePattern, .KorePatterns)))
    => rmRemD(Cx, R, rmRng(Cx, Q), rmDec(Cx, Sg, Stk, Th, M))
  rule rmOnBy("RANGEMAP.size", Cx, Sg, Stk, Th, R:KoreSort, `kore'Patterns`(M:KorePattern, .KorePatterns))
    => rmSizeBy(R, rmMerge(cxFa(Cx), rmDec(Cx, Sg, Stk, Th, M)))
  rule rmOnBy("RANGEMAP.removeAll", Cx, Sg, Stk, Th, R:KoreSort, `kore'Patterns`(M:KorePattern, `kore'Patterns`(S:KorePattern, .KorePatterns)))
    => rmRemAll(Cx, R, rmDec(Cx, Sg, Stk, Th, M), dec(collSet, Cx, Sg, Stk, Th, S))
  rule rmOnBy(H, Cx, Sg, Stk, Th, R:KoreSort, `kore'Patterns`(M:KorePattern, .KorePatterns))
    => rmListBy(H, Cx, R, rmMerge(cxFa(Cx), rmDec(Cx, Sg, Stk, Th, M)))
    requires H ==String "RANGEMAP.keys" orBool H ==String "RANGEMAP.keys_list" orBool H ==String "RANGEMAP.values"
  rule rmOnBy("RANGEMAP.choice", Cx, Sg, Stk, Th, _, `kore'Patterns`(M:KorePattern, .KorePatterns))
    => rmChoiceBy(Cx, rmDec(Cx, Sg, Stk, Th, M))
  rule rmOnBy(H, Cx, Sg, Stk, Th, R:KoreSort, `kore'Patterns`(M1:KorePattern, `kore'Patterns`(M2:KorePattern, .KorePatterns)))
    => rmTwo(H, Cx, R, rmDec(Cx, Sg, Stk, Th, M1), rmDec(Cx, Sg, Stk, Th, M2))
    requires H ==String "RANGEMAP.difference" orBool H ==String "RANGEMAP.updateAll" orBool H ==String "RANGEMAP.inclusion"
  rule rmOnBy(_, _, _, _, _, _, _) => evStop(unsupported(ticketUnbuilt())) [owise]   // one list per signature: none reaches it
  // A read that has no value or answers: both arguments are values, so a read has items or answers.
  rule rmRemD(Cx, R:KoreSort, Q:RRng, decItems(Is)) => rmRem(Cx, R, Q, Is)
  rule rmRemD(_, _, _, decStop(E)) => E
  rule rmRemD(_, _, _, _) => vals(.List) [owise]
  rule rmTwo(H, Cx, R:KoreSort, decItems(L1), decItems(L2)) => rmTwoVal(H, Cx, R, L1, L2)
  rule rmTwo(_, _, _, decStop(E), _) => E
  rule rmTwo(_, _, _, decItems(_), decStop(E)) => E
  rule rmTwo(_, _, _, _, _) => vals(.List) [owise]
  rule rmTwoVal("RANGEMAP.difference", Cx, R:KoreSort, L1, L2) => rmDiffOut(Cx, R, rmDiff(cxFa(Cx), L1, L2))
  rule [t737-update-all]: rmTwoVal("RANGEMAP.updateAll", Cx, R:KoreSort, L1, L2) => rmOut(Cx, R, rmCutAll(L1, L2) L2)
  rule rmTwoVal("RANGEMAP.inclusion", Cx, R:KoreSort, L1, L2) => rmInclBy(R, rmDiff(cxFa(Cx), L1, L2))
  rule rmTwoVal(_, _, _, _, _) => evStop(unsupported(ticketUnbuilt())) [owise]   // rmOnBy's three: none reaches it
  rule rmDiffOut(Cx, R:KoreSort, decItems(L)) => rmOut(Cx, R, L)
  rule rmDiffOut(_, _, D) => rmDecEnd(D) [owise]
  rule [t467-inclusion]: rmInclBy(R:KoreSort, decItems(L)) => vals(ListItem(boolDv(R, L ==K .List)))
  rule rmInclBy(_, D) => rmDecEnd(D) [owise]
  rule rmRemAll(Cx, R:KoreSort, decItems(Is), decItems(Ss)) => rmRemSet(Cx, R, Is, Ss)
  rule rmRemAll(_, _, decStop(E), _) => E
  rule rmRemAll(_, _, decItems(_), decStop(E)) => E
  rule rmRemAll(_, _, _, _) => vals(.List) [owise]
  rule [t359-remove-all]: rmRemSet(Cx, R:KoreSort, Is, .List) => rmOut(Cx, R, Is)
  rule rmRemSet(Cx, R:KoreSort, Is, ListItem(P:KorePattern) Ss) => rmRemOne(Cx, R, rmSetRng(Cx, P), Is, Ss)
  rule rmRemSet(_, _, _, _) => evStop(unsupported(ticketUnbuilt())) [owise]   // dec's Set items are patterns: none reaches it
  rule rmRemOne(Cx, R:KoreSort, rr(I, A:KorePattern, J, B:KorePattern, _), Is, Ss) => rmRemSet(Cx, R, rmCut(Is, I, A, J, B), Ss) requires I <Int J
  rule [t717-remove-all-improper-unchanged]: rmRemOne(Cx, R:KoreSort, rr(I, _, J, _, _), Is, Ss) => rmRemSet(Cx, R, Is, Ss) requires J <=Int I
  rule rmRemOne(_, _, rrStop(E), _, _) => E
  // A Set member with a bound that is no Int: removeAll is none of kk:t806-rangemap-non-int-arguments's
  // hooks, so it keeps the argument's ticket.
  rule rmRemOne(_, _, rrNonInt, _, _) => evStop(unsupported(ticketRangeArg()))
  rule [t736-size]: rmSizeBy(R:KoreSort, decItems(L)) => vals(ListItem(intDv(R, size(L)::Int)))
  rule rmSizeBy(_, D) => rmDecEnd(D) [owise]
  rule rmDecEnd(decStop(E)) => E
  rule rmDecEnd(_) => vals(.List) [owise]
  // A Set member read as a Range: its argument under an injection, read as written (rmRng), where the
  // injection is at a pair of the subsort relation (injLink, as rmInjOk and rmKey read it). Off the
  // relation inj is an ordinary symbol (kk:t413 [ruling] (4)): no sentence says that the member is
  // the range it is applied to, so which range the member is, if any, is not known, and the
  // argument's ticket stands (HOOKS4, Astra's R4SB-3, DECISIONS F5; control c7713).
  rule rmSetRng(Cx, `kore'App`(I:KoreSymbolId, Ss:KoreSorts, Ps:KorePatterns)) => rmRng(Cx, injArg(`kore'App`(I, Ss, Ps)))
    requires injApp(cxSy(Cx), cxAt(Cx), `kore'App`(I, Ss, Ps)) andBool rmImage(cxFa(Cx), I, Ss)
  rule rmSetRng(_, _) => rrStop(evStop(unsupported(ticketRangeArg()))) [owise]
  rule rmCutAll(L1, .List) => L1
  rule rmCutAll(L1, ListItem(ri(I, A:KorePattern, J, B:KorePattern, _, _)) L2) => rmCutAll(rmCut(L1, I, A, J, B), L2)
  rule rmCutAll(L1, ListItem(_) L2) => rmCutAll(L1, L2) [owise]
  // M1's entries less the keys of each entry of M2 that meets one and binds it to the same value.
  rule rmDiff(_, L1, .List) => decItems(L1)
  rule rmDiff(Fa, L1, ListItem(Y:RItem) L2) => rmDiffNext(Fa, rmDiffBy(Fa, L1, Y), L2)
  rule rmDiff(Fa, L1, ListItem(_) L2) => rmDiff(Fa, L1, L2) [owise]
  rule rmDiffNext(Fa, decItems(L), L2) => rmDiff(Fa, L, L2)
  rule rmDiffNext(_, D, _) => D [owise]
  rule rmDiffBy(_, .List, _) => decItems(.List)
  rule rmDiffBy(Fa, ListItem(X:RItem) L, Y) => rmDiffCons(rmDiffOne(Fa, X, Y), rmDiffBy(Fa, L, Y))
  rule rmDiffBy(Fa, ListItem(_) L, Y) => rmDiffBy(Fa, L, Y) [owise]
  rule rmDiffOne(Fa, X, Y) => rmDiffKey(X, Y, keyBy(Fa, rVal(X), rVal(Y))) requires rmMeet(X, Y)
  rule rmDiffOne(_, X, Y) => decItems(ListItem(X)) requires notBool rmMeet(X, Y)
  rule [t737-difference]: rmDiffKey(X:RItem, ri(C, CP:KorePattern, D, DP:KorePattern, _, _), kSame) => decItems(rmCutOne(X, C, CP, D, DP))
  rule rmDiffKey(X:RItem, _, kApart) => decItems(ListItem(X))
  rule rmDiffKey(_, _, kUndec(why(A:Answer))) => decStop(evStop(A))
  rule rmDiffKey(_, _, _) => decStop(evStop(unsupported(ticketUnbuilt()))) [owise]   // keyBy's verdicts: none reaches it
  rule rmDiffCons(decItems(A), decItems(B)) => decItems(A B)
  rule rmDiffCons(decStop(E), _) => decStop(E)
  rule rmDiffCons(decItems(_), decStop(E)) => decStop(E)
  rule rmDiffCons(_, _) => decStop(evStop(unsupported(ticketUnbuilt()))) [owise]   // rmDiffOne gives items or answers: none reaches it
  // A read range map's entries with each two contiguous entries of one value merged into one, the
  // range written from the outer bound terms, until no two are (t736's merged, rule [t736-merged]).
  rule rmMerge(Fa, decItems(L)) => rmMergeAt(Fa, .List, L)
  rule rmMerge(_, D) => D [owise]
  rule rmMergeAt(_, Done, .List) => decItems(Done)
  rule rmMergeAt(Fa, Done, ListItem(X:RItem) Rest) => rmMergeTry(Fa, Done, X, Rest, rmAfter(X, Done Rest))
  rule rmMergeAt(Fa, Done, ListItem(_) Rest) => rmMergeAt(Fa, Done, Rest) [owise]
  rule rmMergeTry(Fa, Done, X:RItem, Rest, rHit(Y:RItem)) => rmMergeJoin(Fa, Done, X, Y, Rest, keyBy(Fa, rVal(X), rVal(Y)))
  rule rmMergeTry(Fa, Done, X:RItem, Rest, _) => rmMergeAt(Fa, Done ListItem(X), Rest) [owise]
  rule [t736-merged]: rmMergeJoin(Fa, Done, X:RItem, Y:RItem, Rest, kSame) => rmMergeAt(Fa, .List, rmDrop(Y, Done Rest) ListItem(rmJoin(X, Y)))
  rule rmMergeJoin(Fa, Done, X:RItem, _, Rest, kApart) => rmMergeAt(Fa, Done ListItem(X), Rest)
  rule rmMergeJoin(_, _, _, _, _, kUndec(why(A:Answer))) => decStop(evStop(A))
  rule rmMergeJoin(_, _, _, _, _, _) => decStop(evStop(unsupported(ticketUnbuilt()))) [owise]   // keyBy's verdicts: none reaches it
  rule rmJoin(ri(A, AP:KorePattern, _, _, V:KorePattern, G:KoreSymbolId), ri(_, _, B, BP:KorePattern, _, _)) => ri(A, AP, B, BP, V, G)
  rule rmDrop(_, .List) => .List
  rule rmDrop(Y, ListItem(Z) L) => #if Z ==K Y #then L #else ListItem(Z) rmDrop(Y, L) #fi
  // Lane RANGE5: keys, keys_list, values and choice, through rmOn.
  //   - keys(M) (kk:t736-rangemap-keys-size, at its decided default merged, rmMerge): the Set of M's
  //     ranges, each written as a KItem by the text's own injection symbol (the one declared with
  //     sortInjection{}(), injSymIn) from the range constructor's result sort to SortKItem{}
  //     (rmInjRange; rule [t736-keys]); where the text declares no such injection at those sorts
  //     (injLink), unsupported:coll-unwritten; where it declares two or more sortInjection{}()
  //     symbols, the unstated point's answer (kk:t841-several-sort-injections (4); rule
  //     [t841-range-injection-unstated]).
  //   - keys_list(M) and values(M) (kk:t566-rangemap-keys-list-values, settled, over the same merged
  //     pairs): at none or one pair the list of them, .List or the one item; values where every value
  //     is one element with the first (sameAll, the matcher's verdict) is that value once per pair, the
  //     same list under every order. Elsewhere, at two or more pairs whose orders part, t566 (3) states
  //     exactly one List and names none of the orders: kk:t14-total-no-equation's shape, the unnamed
  //     value F(Vs) (marker evRangeUnnamed, which rmOn turns into unnamedValue), as FLOATSLICE's
  //     hUnnamed gives one. kk:t451-collection-member-order is not named: its value-order is an order
  //     on Map's and Set's members, which the registry's t716 row finds no sentence extends to RangeMap.
  //   - choice(M) (kk:t469-rangemap-element-choice-writings): at .RangeMap the decided default
  //     empty-no-value (parameter rangemap-choice-empty), no value ([t469-choice-empty-no-value]); at a
  //     map binding one key, under the decided default choice-key (parameter rangemap-choice-key-or-range),
  //     that key, written as the range's lower bound term ([t469-choice-key]); at a map binding two or
  //     more keys, kk:t716-rangemap-choice-which-key's decided default rest (parameter
  //     rangemap-choice-which-key): in each interpretation choice(M) is one of the keys M binds, the same
  //     at every occurrence and writing of M (t716 (2), (3), (7)), so the text states that exactly one
  //     value exists and names none: the unnamed application ch(M) itself, which denotes that key in
  //     every model (../SCHEMA.md 2.3, "A value the text names none of"; marker evRangeUnnamed, as at
  //     t566's keys_list above, and as SET.choice and MAP.choice give at two or more members, section
  //     12b's t451-choice-unnamed-member) ([t716-choice-rest]). Where a rule inspects the value, the
  //     matcher reads that it is one of M's keys (lane CHOICEKEYS, rmChMatch below).
  // The count is the same at every key and bound. Read convWith's result,
  // falling back to the same fold for facts without the conventions.
  rule rmInjSym(ectx(facts(_, _, _, At, _), _, _, _, _, _)) => rmInjAt(At, At:Map [ injCountKey ] orDefault injCountKey)
  rule rmInjAt(_, M:MaybeSym) => M
  rule rmInjAt(At, _) => injSymIn(At, symIds(At)) [owise]
  rule [t736-keys]: rmListBy("RANGEMAP.keys", Cx, R:KoreSort, decItems(L)) => rmRangesOut(Cx, collSet, R, rmInjSym(Cx), L)
  rule [t566-keys-list]: rmListBy("RANGEMAP.keys_list", Cx, R:KoreSort, decItems(L)) => rmRangesOut(Cx, collList, R, rmInjSym(Cx), L)
    requires size(L) <=Int 1
  rule [t566-keys-list-unnamed]: rmListBy("RANGEMAP.keys_list", _, _, decItems(L)) => evRangeUnnamed requires size(L) >Int 1
  rule rmListBy("RANGEMAP.values", Cx, R:KoreSort, decItems(L)) => rmValuesOut(Cx, R, sameAll(cxFa(Cx), rmVals(L)), rmVals(L))
  rule rmListBy(_, _, _, D) => rmDecEnd(D) [owise]   // decNone or decStop; rmOnBy's three hooks
  rule rmRangesOut(Cx, K, R:KoreSort, someSym(I:KoreSymbolId), L) => collOut(Cx, K, R, rmInjAll(Cx, I, L)) requires rmInjOk(Cx, I, L)
  // Two or more injection symbols declared: the range as a KItem is the hook's value, written by
  // the injection K's account of subsorts speaks of, and which of several sortInjection{}() symbols
  // that account is about is unstated (kk:t841-several-sort-injections [ruling] (4)): no sentence of
  // the text writes the hook's value, so t841 (2)'s reading (a sentence is about the symbol it
  // writes) names none, and keying it by the symbol a written subsort or one-value sentence names is
  // the choice of scope t841 (4) declines. Under two the two writings are two terms no sentence
  // equates (t841 point (3)), so the value turns on an unstated point, whose end is an unstated
  // fact's (t841 [ruling.kore] (2)): the missing fact's answer, as kore.k gives every unstated fact.
  rule [t841-range-injection-unstated]: rmRangesOut(_, _, _, severalSyms, _) => evStop(unsupported(ticketUnstated()))
  rule rmRangesOut(_, _, _, _, _) => evStop(unsupported(ticketCollUnwritten())) [owise]
  rule rmRangeOne(Cx, someSym(I:KoreSymbolId), X:RItem) => vals(ListItem(rmInjRange(Cx, I, X))) requires rmInjOk(Cx, I, ListItem(X))
  rule [t841-range-one-injection-unstated]: rmRangeOne(_, severalSyms, _) => evStop(unsupported(ticketUnstated()))   // as rmRangesOut's, above
  rule rmRangeOne(_, _, _) => evStop(unsupported(ticketCollUnwritten())) [owise]
  rule [t566-values]: rmValuesOut(Cx, R:KoreSort, kSame, Vs) => collOut(Cx, collList, R, Vs)
  rule [t566-values-unnamed]: rmValuesOut(_, _, kApart, _) => evRangeUnnamed
  rule rmValuesOut(_, _, kUndec(why(A:Answer)), _) => evStop(A)
  rule rmValuesOut(_, _, _, _) => evStop(unsupported(ticketUnbuilt())) [owise]   // sameAll's verdicts: none reaches it
  rule [t469-choice-empty-no-value]: rmChoiceBy(_, decItems(.List)) => vals(.List)
  rule [t469-choice-key]: rmChoiceBy(_, decItems(ListItem(X:RItem))) => vals(ListItem(rLow(X))) requires rmKeyCount(ListItem(X)) ==Int 1
  rule [t716-choice-rest]: rmChoiceBy(_, decItems(L)) => evRangeUnnamed requires rmKeyCount(L) >Int 1
  rule rmChoiceBy(_, D) => rmDecEnd(D) [owise]   // decNone or decStop: a read entry holds a key, so the three above take every decItems
  // A range as a KItem: inj{S, SortKItem{}}(G(A', B')), S the constructor's result sort.
  rule rmInjSorts(Cx, ri(_, _, _, _, _, G:KoreSymbolId)) => `kore'Sorts`(resultAt(cxSy(Cx), G), `kore'Sorts`(kitemSort(), .KoreSorts))
  rule rmInjRange(Cx, I:KoreSymbolId, ri(A, AP:KorePattern, B, BP:KorePattern, V:KorePattern, G:KoreSymbolId))
    => `kore'App`(I, rmInjSorts(Cx, ri(A, AP, B, BP, V, G)), `kore'Patterns`(`kore'App`(G, .KoreSorts, `kore'Patterns`(AP, `kore'Patterns`(BP, .KorePatterns))), .KorePatterns))
  rule rLow(ri(_, AP:KorePattern, _, _, _, _)) => AP
  rule rmInjAll(_, _, .List) => .List
  rule rmInjAll(Cx, I:KoreSymbolId, ListItem(X:RItem) L) => ListItem(rmInjRange(Cx, I, X)) rmInjAll(Cx, I, L)
  rule rmInjAll(Cx, I:KoreSymbolId, ListItem(_) L) => rmInjAll(Cx, I, L) [owise]
  rule rmInjOk(_, _, .List) => true
  rule rmInjOk(Cx, I:KoreSymbolId, ListItem(X:RItem) L) => rmImage(cxFa(Cx), I, rmInjSorts(Cx, X)) andBool rmInjOk(Cx, I, L)
  rule rmInjOk(Cx, I:KoreSymbolId, ListItem(_) L) => rmInjOk(Cx, I, L) [owise]
  rule rmVals(.List) => .List
  rule rmVals(ListItem(X:RItem) L) => ListItem(rVal(X)) rmVals(L)
  rule rmVals(ListItem(_) L) => rmVals(L) [owise]
  rule rmKeyCount(.List) => 0
  rule rmKeyCount(ListItem(ri(A, _, B, _, _, _)) L) => (B -Int A) +Int rmKeyCount(L)
  rule rmKeyCount(ListItem(_) L) => rmKeyCount(L) [owise]
  rule rmLeast(X:RItem, .List) => X
  rule rmLeast(ri(A, AP:KorePattern, B, BP:KorePattern, V:KorePattern, G:KoreSymbolId), ListItem(ri(C, CP:KorePattern, D, DP:KorePattern, W:KorePattern, H:KoreSymbolId)) L)
    => #if C <Int A #then rmLeast(ri(C, CP, D, DP, W, H), L) #else rmLeast(ri(A, AP, B, BP, V, G), L) #fi
  rule rmLeast(X:RItem, ListItem(_) L) => rmLeast(X, L) [owise]
  // Lane CHOICEKEYS: what the matcher (section 4, rule [t716-choice-keys-match]) reads of ch(M), the
  // unnamed application [t716-choice-rest] leaves at a range map M binding two or more keys. By
  // kk:t716-rangemap-choice-which-key (2) and (7), under its decided default rest (parameter
  // rangemap-choice-which-key) and t469's decided choice-key: in each interpretation ch(M) is one key
  // M binds, the same at every occurrence and writing of M, and the text holds of it only what holds
  // under every choice. Each of its other readings (value-order, least-first) gives a key M binds too.
  //   - Against a key k, an Int under an injection (rmKey, as in_keys reads one): where no range of M
  //     holds k, ch(M) is k in no interpretation, so apart ([t716-choice-unbound-key-apart]); where one
  //     does, k is ch(M) in some interpretations and not in others (M binds a second key), so the
  //     verdict rests on which key is chosen ([t716-choice-bound-key-open]: undecided, silentAnswer, as
  //     at an unnamed value; section 5b writes the end conditioned on it).
  //   - Against a value that is no Int (rmKey's rkNonInt, kk:t806's test), inj{S,T}(\dv{S}(L)) with
  //     one sortInjection{}() symbol: under choice-key ch(M) is an Int key, so apart (lane CHOICENONINT,
  //     2026-12-04). Under t469's choice-range (and its rest, "a range or a key") ch(M) is one of M's
  //     ranges, inj{R,T}(G(A, B)), R the result sort of M's range constructor G. Where no sort lies at
  //     or below both R and S, the injections share no element (kk:t401-inj-ctor-distinct (2), the
  //     matcher's injInjApart), so apart under every reading ([t716-choice-non-int-apart]). Elsewhere,
  //     as at Range < S with S hooked STRING.String, coherence (kk:t399) makes the range
  //     inj{S,T}(inj{R,S}(G(A, B))), and no sentence parts inj{R,S}'s value at a range from \dv{S}(L):
  //     under choice-range the two meet in some models. There the apart reads choice-key
  //     ([t716-choice-non-int-key-apart], a label of DEFAULTS.toml's row rangemap-choice-key-or-range;
  //     mutant t469-choice-key-or-range-choice-range-taken-non-int, killer
  //     native/controls/c5010-choicenonint-t716-range-below-string). t716's readings do not bear on it:
  //     each gives a key M binds, an Int, under choice-key.
  //   - Against ch(M2), M2 a second such map (t716's readings part here, at how the choices at two
  //     maps relate): where no key is bound by both, apart under every reading
  //     ([t716-choice-maps-apart]); where M1 and M2 are one range map (each binds every key the other
  //     binds, to the same value: rmDiff, t737's difference, empty both ways), one element, t716 (3)
  //     ([t716-choice-same-map]). Otherwise rest leaves the two choices unrelated: "no guarantee is
  //     given that two different range maps will return the same element" (domains.md:678-679, t716
  //     (2)), so in some interpretations they are one key and in others two, also where M1 and M2 bind
  //     the same keys to different values ([t716-choice-same-keys-rest]) and where they share some keys
  //     only ([t716-choice-maps-open]). value-order (t716 (5)) differs exactly at the first: one total
  //     order ranks every key, so two maps binding the same keys give the same least key, one element
  //     (its mutant t716-value-order-taken); where they share some keys only, an order may put a shared
  //     key first or a key of one alone, so it too leaves it open. Where a value comparison of rmDiff
  //     is undecided, its answer.
  // ch is a symbol hooked RANGEMAP.choice at the library's signature (rmChGuarded, c1Sym), and M is
  // read from its argument as the range map's guarded fact reads one (rmShown: unit, element and
  // concatenation by their hooks at c1Sym, the range by rmRange, each bound by rmKey), with the facts
  // alone, the matcher having no evaluation context; the argument is a value the evaluation wrote
  // (rmStand, whether or not a sentence of the text applies the hook: HOOKSENT (a), section 9's
  // hookBy), so it is not evaluated again. The key side is read by rmKey with the same facts (rmFactsCx).
  rule rmChHead(Fa, `kore'App`(F:KoreSymbolId, .KoreSorts, `kore'Patterns`(_:KorePattern, .KorePatterns))) => rmChGuarded(Fa, F)
  rule rmChHead(_, _) => false [owise]
  rule rmChPair(Fa, P:KorePattern, T:KorePattern) => rmChBoth(rmChHead(Fa, P) orBool rmChHead(Fa, T), Fa, P, T)
  rule rmChBoth(false, _, _, _) => false
  rule rmChBoth(true, Fa, P:KorePattern, T:KorePattern) => rmChPairOf(rmChSide(Fa, P), rmChSide(Fa, T))
  rule rmChPairOf(rmChApp(_), rmChKey(_)) => true
  rule rmChPairOf(rmChKey(_), rmChApp(_)) => true
  rule rmChPairOf(rmChApp(_), rmChNonInt(_)) => true
  rule rmChPairOf(rmChNonInt(_), rmChApp(_)) => true
  rule rmChPairOf(rmChApp(_), rmChApp(_)) => true
  rule rmChPairOf(_, _) => false [owise]
  rule rmChSide(Fa, P:KorePattern) => rmChSideBy(rmChHead(Fa, P), Fa, P)
  rule rmChSideBy(true, Fa, `kore'App`(_:KoreSymbolId, _:KoreSorts, `kore'Patterns`(M:KorePattern, .KorePatterns))) => rmChAppOf(rmShown(noWhy, Fa, M))
  rule rmChSideBy(false, Fa, P:KorePattern) => rmChKeyOf(rmKey(rmFactsCx(Fa), P), P)
  rule rmChSideBy(_, _, _) => rmChOther [owise]   // rmChHead holds of a one-argument application only: none reaches it
  rule rmChAppOf(decItems(L)) => rmChApp(L) requires rmKeyCount(L) >Int 1
  rule rmChAppOf(_) => rmChOther [owise]
  rule rmChKeyOf(rk(I), _) => rmChKey(rk(I))
  rule rmChKeyOf(rkNonInt, P:KorePattern) => rmChNonInt(P)
  rule rmChKeyOf(_, _) => rmChOther [owise]
  rule rmChMatch(Fa, rmChKey(K:RKey), rmChApp(L)) => rmChMatch(Fa, rmChApp(L), rmChKey(K))
  rule rmChMatch(Fa, rmChNonInt(P:KorePattern), rmChApp(L)) => rmChMatch(Fa, rmChApp(L), rmChNonInt(P))
  rule [t716-choice-unbound-key-apart]: rmChMatch(_, rmChApp(L), rmChKey(rk(I))) => apart requires notBool rmChHolds(L, I)
  rule [t716-choice-bound-key-open]: rmChMatch(_, rmChApp(L), rmChKey(rk(I))) => undecided(silentAnswer()) requires rmChHolds(L, I)
  rule [t716-choice-non-int-apart]: rmChMatch(Fa, rmChApp(L), rmChNonInt(P:KorePattern)) => apart requires rmChRangeApart(Fa, L, P)
  rule [t716-choice-non-int-key-apart]: rmChMatch(Fa, rmChApp(L), rmChNonInt(P:KorePattern)) => apart requires notBool rmChRangeApart(Fa, L, P)
  rule rmChMatch(Fa, rmChApp(L1), rmChApp(L2)) => rmChMaps(rmMeetAny(L1, L2), rmChSameKeys(L1, L2), rmChSameMap(Fa, L1, L2))
  rule rmChMatch(_, _, _) => undecided(unsupported(ticketUnbuilt())) [owise]   // rmChPair admits the three pairs above: none reaches it
  rule [t716-choice-maps-apart]: rmChMaps(false, _, _) => apart
  rule [t716-choice-same-map]: rmChMaps(true, _, rmChSame) => matched(.Map)
  rule [t716-choice-same-keys-rest]: rmChMaps(true, true, rmChDiffer) => undecided(silentAnswer())
  rule [t716-choice-maps-open]: rmChMaps(true, false, rmChDiffer) => undecided(silentAnswer())
  rule rmChMaps(true, _, rmChUnknown(A:Answer)) => undecided(A)
  rule rmChMaps(_, _, _) => undecided(unsupported(ticketUnbuilt())) [owise]   // rmChSameMap's three forms: none reaches it
  rule rmChSameMap(Fa, L1, L2) => rmChSameAnd(rmChDiffSide(rmDiff(Fa, L1, L2)), rmChDiffSide(rmDiff(Fa, L2, L1)))
  rule rmChDiffSide(decItems(L)) => #if L ==K .List #then rmChSame #else rmChDiffer #fi
  rule rmChDiffSide(decStop(evStop(A:Answer))) => rmChUnknown(A)
  rule rmChDiffSide(_) => rmChUnknown(unsupported(ticketUnbuilt())) [owise]   // rmDiff gives items or an answer: none reaches it
  rule rmChSameAnd(rmChDiffer, _) => rmChDiffer
  rule rmChSameAnd(rmChSame, S:RmChSame) => S
  rule rmChSameAnd(rmChUnknown(_), rmChDiffer) => rmChDiffer
  rule rmChSameAnd(rmChUnknown(A:Answer), rmChSame) => rmChUnknown(A)
  rule rmChSameAnd(rmChUnknown(A:Answer), rmChUnknown(_)) => rmChUnknown(A)
  rule rmChSameAnd(_, _) => rmChUnknown(unsupported(ticketUnbuilt())) [owise]   // rmChDiffSide's three forms: none reaches it
  // The keys: k is bound where some entry's range holds it; two maps bind the same keys where each
  // range of either is covered by the other's ranges, read from its lower bound up.
  rule rmChHolder(_, .List) => rmChNoHit
  rule rmChHolder(I, ListItem(ri(A, _, B, _, _, _)) L) => #if A <=Int I andBool I <Int B #then rmChUpTo(B) #else rmChHolder(I, L) #fi
  rule rmChHolder(I, ListItem(_) L) => rmChHolder(I, L) [owise]
  rule rmChHolds(L, I) => rmChHolder(I, L) =/=K rmChNoHit
  rule rmChSameKeys(L1, L2) => rmChCoversAll(L1, L2) andBool rmChCoversAll(L2, L1)
  rule rmChCoversAll(.List, _) => true
  rule rmChCoversAll(ListItem(ri(A, _, B, _, _, _)) L, L2) => rmChCovers(A, B, L2) andBool rmChCoversAll(L, L2)
  rule rmChCoversAll(ListItem(_) L, L2) => rmChCoversAll(L, L2) [owise]
  rule rmChCovers(A, B, _) => true requires B <=Int A
  rule rmChCovers(A, B, L) => rmChCoversFrom(rmChHolder(A, L), B, L) requires A <Int B
  rule rmChCoversFrom(rmChUpTo(D), B, L) => rmChCovers(D, B, L)
  rule rmChCoversFrom(rmChNoHit, _, _) => false
  // A value no Int, inj{S,T}(..), is apart from every range of M under the injection from its
  // constructor's result sort R where injInjApart holds at R and S into T (kk:t401-inj-ctor-distinct
  // (2): both pairs of the closed written relation, R not S, no sort at or below both), read at each
  // entry's constructor. Anything else is false, and the apart is then choice-key's.
  rule rmChRangeApart(_, .List, _) => true
  rule rmChRangeApart(facts(Fu, Di, In, At, Sy), ListItem(ri(_, _, _, _, _, G:KoreSymbolId)) L,
                      `kore'App`(F:KoreSymbolId, `kore'Sorts`(S:KoreSort, `kore'Sorts`(T:KoreSort, .KoreSorts)), Ps:KorePatterns))
    => injInjApart(facts(Fu, Di, In, At, Sy), F, resultAt(Sy, G), S, T)
       andBool rmChRangeApart(facts(Fu, Di, In, At, Sy), L, `kore'App`(F, `kore'Sorts`(S, `kore'Sorts`(T, .KoreSorts)), Ps))
  rule rmChRangeApart(_, _, _) => false [owise]

  // ================================================================ 12 (e). BUFFER (lane BUFFER)
  //
  // kk:t474-stringbuffer-modules (settled), and k-rust-a8's ruling of 2026-11-29 (DECISIONS, "RANGEMAP
  // and BUFFER values are the text's own terms"): a StringBuffer value is the text's own buffer term.
  // No sentence says which \dv at a StringBuffer sort denotes which buffer, so kore.k writes none (a
  // \dv there stays the gate's), and kore.k never calls krust, the implementation under test.
  //   - Admission. A symbol hooked BUFFER.empty at () : B, BUFFER.concat at (B, S) : B or
  //     BUFFER.toString at (B) : S, B a sort declared with BUFFER.StringBuffer's sort hook and S one
  //     declared with STRING.String's (cSigOf rows, collBuf and collStr, collSortIs: by the hook
  //     attributes, as a collection's sort is told; domains.md:1972-1975). A sentence of the text that
  //     applies the symbol does not block the value (plainHook, true since HOOKSENT), as at every hook.
  //   - The content. t474 (2) describes the three operations by the buffer's content: .StringBuffer
  //     "creates a new StringBuffer with current content equal to the empty string" (domains.md:1945-1946),
  //     +String "appends the String to the end of the StringBuffer" (1947-1948), and StringBuffer2String
  //     gives that content (1949-1951). So a buffer term's content (bufContent) is read through its own
  //     symbols by their hooks: the unit's is the empty string (rule t474-empty-content), and that of
  //     B +String S is B's content followed by S's text (t474-concat-appends), S a String literal
  //     decoded as every String literal is (litOf). A term no such reading reaches (a constructor at
  //     the buffer sort, kk:t103-ctor-hooked-sort's question; an unnamed value; a String place whose
  //     value is no literal; a left side's buffer pattern holding a variable) has no content read here:
  //     unsupported:buffer-arg.
  //   - The written form. An application of BUFFER.empty or BUFFER.concat whose content is read is a
  //     value written as itself, its arguments' values in place (bufStand): that term is the buffer
  //     between applications, in a configuration and in an end, and a rule's match binds it as it
  //     stands. StringBuffer2String's value at a buffer of content C is C, written as every String
  //     value is (strDv; rule t474-to-string-content). An argument with no value leaves none
  //     (kk:t30-hooks-strict).
  //   - Equality. Each production is function and total, so each application is one element (t474
  //     (4)); and two buffer terms of one content are one element (t474 (3): the paragraph gives the
  //     sort axiomatically by the module over String, and the hooked operations as an implementation of
  //     its string concatenation). Two of different contents are two elements, since StringBuffer2String,
  //     a function, gives them different values. So where kore.k compares two buffer terms, in the
  //     matcher (match, section 4, and through it keyBy, KEQUAL.eq and a variable met twice), the
  //     verdict is read through their contents (bufSame, rule t474-one-content-one-element), never from
  //     their spelling.
  rule bufOp(H) => H ==String "BUFFER.empty" orBool H ==String "BUFFER.concat" orBool H ==String "BUFFER.toString"
  rule ticketBufArg() => "unsupported:buffer-arg"
  // A buffer term's content: bufC(C), or bufNo where no reading of its symbols reaches it.
  rule bufContent(facts(Fu, Di, In, At, Sy), `kore'App`(G:KoreSymbolId, .KoreSorts, Ps:KorePatterns))
    => bufContentBy(hookOf(At, G), facts(Fu, Di, In, At, Sy), Ps)
    requires c1Sym(Sy, At, G)
  rule bufContent(_, _) => bufNo [owise]
  rule [t474-empty-content]: bufContentBy("BUFFER.empty", _, .KorePatterns) => bufC("")
  rule bufContentBy("BUFFER.concat", facts(Fu, Di, In, At, Sy), `kore'Patterns`(B:KorePattern, `kore'Patterns`(S:KorePattern, .KorePatterns)))
    => bufApp(bufContent(facts(Fu, Di, In, At, Sy), B), bufStrLit(At, S))
  rule bufContentBy(_, _, _) => bufNo [owise]   // toString, or a collection hook: no buffer term
  rule [t474-concat-appends]: bufApp(bufC(C), dvLitStr(T)) => bufC(C +String T)
  rule bufApp(_, _) => bufNo [owise]
  rule bufStrLit(At, \dv { S:KoreSort } ( L:KoreString )) => litOf(At, S, L) requires domainSort(At, S, "STRING.String")
  rule bufStrLit(_, _) => dvLitNone [owise]
  // The hooks: an empty or concat application stands as written, its arguments' values in place; toString
  // gives the content.
  rule bufAt(H, true, Cx, Sg, Stk, Th, F:KoreSymbolId, Ps:KorePatterns) => bufBy(H, Cx, F, evArgs(Cx, Sg, Stk, Th, Ps))
  rule bufBy(_, _, _, argNone) => vals(.List)
  rule bufBy(_, _, _, argStop(E)) => E
  rule bufBy("BUFFER.toString", Cx, F:KoreSymbolId, argVals(`kore'Patterns`(B:KorePattern, .KorePatterns)))
    => bufStr(bufContent(cxFa(Cx), B), resultAt(cxSy(Cx), F))
  rule bufBy(H, Cx, F:KoreSymbolId, argVals(Vs:KorePatterns))
    => bufStand(bufContent(cxFa(Cx), `kore'App`(F, .KoreSorts, Vs)), `kore'App`(F, .KoreSorts, Vs))
    requires H =/=String "BUFFER.toString"
  rule bufBy(_, _, _, _) => evStop(unsupported(ticketUnbuilt())) [owise]   // one place at toString, by the signature: none reaches it
  rule bufStand(bufC(_), P:KorePattern) => vals(ListItem(P))
  rule bufStand(bufNo, _) => evStop(unsupported(ticketBufArg()))
  rule [t474-to-string-content]: bufStr(bufC(C), R:KoreSort) => vals(ListItem(strDv(R, C)))
  rule bufStr(bufNo, _) => evStop(unsupported(ticketBufArg()))
  // Two buffer terms compared (match, section 4): one element where their contents are one string,
  // two where they differ; a term whose content is not read leaves the verdict to the ticket.
  rule bufHead(facts(_, _, _, At, Sy), `kore'App`(G:KoreSymbolId, .KoreSorts, _:KorePatterns))
    => (hookOf(At, G) ==String "BUFFER.empty" orBool hookOf(At, G) ==String "BUFFER.concat") andBool c1Sym(Sy, At, G)
  rule bufHead(_, _) => false [owise]
  rule [t474-one-content-one-element]: bufSame(bufC(A), bufC(B)) => #if A ==String B #then matched(.Map) #else apart #fi
  rule bufSame(_, _) => undecided(unsupported(ticketBufArg())) [owise]

  // ================================================================ 13. canonical order of comm collections in ends (D1)
  //
  // An end is matched by meaning through the canonical form (../SCHEMA.md 2.3, "The patterns"), and
  // SCHEMA 2.3 states that form for a library collection as a convention, not a ruling ("The normal
  // form of a library collection"). A Set's or a Map's elements have no order of their own: two terms
  // of the same items denote one set or one map, whatever the order (kk:t34-collection-values [ruling]
  // and [ruling.kore] (2)(b)). So the form lists them in one fixed total order, the one SCHEMA 2.3
  // states; any fixed total order is sound, as it changes no end's meaning, only which spelling
  // stands for it. Each final of a finals end is written in that form here, once, where the end is
  // written (ended, section 5: endInOrder). Nothing else reads this section: matching, evaluation and
  // the comparison of two readings' ends (endsOf, section 8) read the finals as the run built them.
  //
  // Which collections, by attribute and never by a name (SCHEMA 2.3; kk:t405-hook-attribute
  // [ruling.kore] (2)): an application of a symbol F with no sort parameter whose hook attribute is
  // SET.concat, MAP.concat or LIST.concat (hookOf, section 11), declared at (S, S) : S, where S is a
  // sort with no parameter declared with the sort hook SET.Set, MAP.Map or LIST.List (domainSort,
  // section 11) whose element{}() attribute names a symbol declared at (SortKItem{}) : S, or
  // (SortKItem{}, SortKItem{}) : S for MAP.Map (t405 [ruling.kore] (2) names SortKItem{} itself; nfKindOf).
  // Or S is a cell collection's sort hooked SET.Set or MAP.Map, by kk:t405-hook-attribute
  // [ruling.kore] (5)'s reader's test, its one statement (SCHEMA 2.3 cites it): the predicate c1Sym
  // reads there (cellSort, section 12), so an end writes a cell collection in the form c1Sym's
  // values have; (5) states the values of S as the finite collections of its instances, a Set's or
  // a Map's (kk:t34-collection-values at S), whose elements have no order of their own either. A
  // List cell collection's sort, which (5)'s test tells, has no values (5) states: what the LIST
  // hooks state there is kk:t207-hook-result-sort (6)'s point, and it is not read here.
  // A symbol whose K production says assoc or comm is no collection here (kompile writes no
  // comm{}(): SCHEMA 2.3).
  //
  // The normal form, inside out, every child first (canonP):
  //   - at all three, a nest of F is flattened, the operands that are S's unit (an application of a
  //     symbol hooked SET.unit, MAP.unit or LIST.unit declared () : S) are dropped, and the rest is
  //     rebuilt right-nested, F(o1, F(o2, ...)); one operand left is that operand; none left is the
  //     unit, the least of the units dropped under the order below (every unit denotes the empty
  //     collection, so the choice changes no meaning, and the least does not depend on the written
  //     order);
  //   - at Set and Map only, the operands are listed in the order below, by a stable insertion sort
  //     that never merges or drops a repeated element or Map key (kk:t35-set-concat-overlap: whether
  //     a repeat matters is what the end denotes, not its spelling); a rest variable comes after
  //     every element, and two by the order too (a rest is a free variable of the start, a name, so
  //     its name orders it; lane ORDERVAR, before which two kept their written order). A List keeps
  //     its written order.
  // The order (SCHEMA 2.3): two patterns compare by the first of these that differs: the variant's
  // rank; the variant's own fields; the children, left to right; their number. SCHEMA's ranks are,
  // from the least: string literal, variable, application, \top, \bottom, \and, \or, \not, \next,
  // \implies, \iff, \rewrites, \exists, \forall, \mu, \nu, \ceil, \floor, \equals, \in, \dv, the
  // associative application. A final of a ground start is a ground tree of applications with no
  // sort parameter whose leaves may be \dv (README.md, "The interface", (c)); a final of a start
  // with free variables holds them (../SCHEMA.md 2.3, the finals row), and a conditioned final's
  // conditions hold binders (section 5b). Every variant is ranked (patRank). An application's
  // fields are its symbol's name, byte by byte, then its sort parameters; a \dv's its sort, then
  // its string's code points; a variable's its kind, its name, then its sort; an \exists's its
  // sort, then its bound variable's fields, before its body. Sorts compare one by one, a sort
  // variable before a sort application, then by name, then by the arguments left to right; then by
  // their count. A name is ASCII (kore-syntax.k:33-35), so its bytes are its code points, and
  // <String is the natural lexicographic order of strings (domains.md:1860-1862), a string being
  // its sequence of code points (kk:t405-hook-attribute [ruling] (D)). Two patterns of one other
  // variant are in no final kore.k writes, and comparing them answers ticketUnbuilt. A variable
  // bound in an operand is compared through the operand's key (ordKey, below), never by the name
  // its binder's writer gave it. A \dv whose text holds a backslash holds an
  // escape no decoder here reads, so its code points are not known: where the order reads the
  // strings of two \dv that are not one token and one holds a backslash, the answer is ticketDv.
  // Two stops met as commuting operands give the lesser ticket (lesserTicket), as everywhere.

  // The names of symbols and sorts as Strings: STRING.token2string at any token sort
  // (kk:t405-hook-attribute [ruling] (A); user_manual.md:620-625).
  rule symString(F:KoreId) => idString(F)
  rule symString(F:KoreSlashId) => slashString(F)
  rule lesserTicket(T1, T2) => T1 requires notBool T2 <String T1
  rule lesserTicket(T1, T2) => T2 requires T2 <String T1

  // The collection a symbol concatenates, by its attributes: a Set or a Map (comm), a List (seq), or
  // none; with the hook of its unit and its sort S.
  rule nfKindOf(Sy, At, F:KoreSymbolId) => nfKindBy(Sy, At, hookOf(At, F), Sy:Map [ F ] orDefault F) requires F in_keys(Sy)
  rule nfKindOf(Sy, _, F:KoreSymbolId) => nfNone requires notBool F in_keys(Sy)
  rule nfKindBy(Sy, At, H, sym(.KoreSortVars, `kore'Sorts`(A:KoreSort, `kore'Sorts`(B:KoreSort, .KoreSorts)), R:KoreSort, _))
    => nfKindAt(A ==K R andBool B ==K R, H, Sy, At, R)
  rule nfKindBy(_, _, _, _) => nfNone [owise]
  rule nfKindAt(true, H, Sy, At, R:KoreSort)
    => nfKindIf(nfSort(Sy, At, R, "SET.Set", 1) orBool cellSort(Sy, At, R, collSet), nfComm("SET.unit", R)) requires H ==String "SET.concat"
  rule nfKindAt(true, H, Sy, At, R:KoreSort)
    => nfKindIf(nfSort(Sy, At, R, "MAP.Map", 2) orBool cellSort(Sy, At, R, collMap), nfComm("MAP.unit", R)) requires H ==String "MAP.concat"
  rule nfKindAt(true, H, Sy, At, R:KoreSort) => nfKindIf(nfSort(Sy, At, R, "LIST.List", 1), nfSeq("LIST.unit", R)) requires H ==String "LIST.concat"
  rule nfKindAt(_, _, _, _, _) => nfNone [owise]
  rule nfKindIf(true, K:NfKind) => K
  rule nfKindIf(false, _) => nfNone

  // S is a collection sort of the library's signature: no parameter, the sort hook D, and its
  // element{}() attribute naming a symbol declared at N arguments of SortKItem{}, of result S. A cell
  // collection's sort fails it and is read by cellSort instead (nfKindAt, above).
  rule nfSort(Sy, At, `kore'Sort'App`(N:KoreId, .KoreSorts), D, K)
    => domainSort(At, `kore'Sort'App`(N, .KoreSorts), D) andBool nfElem(Sy, `kore'Sort'App`(N, .KoreSorts), nfElemOf(At, N), K)
  rule nfSort(_, _, _, _, _) => false [owise]
  rule nfElemOf(At, N:KoreId) => nfElemAttr(attrsAt(At, N)) requires N in_keys(At)
  rule nfElemOf(At, N:KoreId) => nfNoElem requires notBool N in_keys(At)
  rule nfElemAttr(.List) => nfNoElem
  rule nfElemAttr(ListItem(`kore'App`(A:KoreSymbolId, .KoreSorts, `kore'Patterns`(`kore'App`(E:KoreSymbolId, .KoreSorts, .KorePatterns), .KorePatterns))) _)
    => nfElemSym(E)
    requires A ==K #token("element", "KoreId")
  rule nfElemAttr(ListItem(_) L) => nfElemAttr(L) [owise]
  rule nfElem(Sy, S:KoreSort, nfElemSym(E:KoreSymbolId), K) => nfElemDecl(Sy:Map [ E ] orDefault E, S, K) requires E in_keys(Sy)
  rule nfElem(_, _, _, _) => false [owise]
  rule nfElemDecl(sym(.KoreSortVars, As:KoreSorts, R:KoreSort, _), S:KoreSort, K) => R ==K S andBool As ==K kitemSorts(K)
  rule nfElemDecl(_, _, _) => false [owise]
  rule kitemSorts(K) => .KoreSorts requires K <=Int 0
  rule kitemSorts(K) => `kore'Sorts`(`kore'Sort'App`(#token("SortKItem", "KoreId"), .KoreSorts), kitemSorts(K -Int 1)) requires K >Int 0

  // P is S's unit: an application, with no argument, of a symbol hooked UH (SET.unit, MAP.unit or
  // LIST.unit) declared () : S. The declaration is read first, as ctorSym reads its lookup first.
  rule nfIsUnit(Sy, At, UH, S:KoreSort, `kore'App`(U:KoreSymbolId, .KoreSorts, .KorePatterns))
    => nfUnitDecl(Sy:Map [ U ] orDefault U, S) andBool hookOf(At, U) ==String UH
    requires U in_keys(Sy)
  rule nfIsUnit(_, _, _, _, _) => false [owise]
  rule nfUnitDecl(sym(.KoreSortVars, .KoreSorts, R:KoreSort, _), S:KoreSort) => R ==K S
  rule nfUnitDecl(_, _) => false [owise]

  // The canonical form of a pattern, or the ticket that stops it.
  rule canonP(Sy, At, `kore'App`(F:KoreSymbolId, .KoreSorts, Ps:KorePatterns))
    => canonApp(Sy, At, nfKindOf(Sy, At, F), F, .KoreSorts, canonPs(Sy, At, Ps))
  rule canonP(Sy, At, `kore'App`(F:KoreSymbolId, `kore'Sorts`(S:KoreSort, Ss:KoreSorts), Ps:KorePatterns))
    => canonApp(Sy, At, nfNone, F, `kore'Sorts`(S, Ss), canonPs(Sy, At, Ps))
  rule canonP(_, _, P:KorePattern) => canonOk(P) [owise]
  rule canonPs(_, _, .KorePatterns) => canonsOk(.KorePatterns)
  rule canonPs(Sy, At, `kore'Patterns`(P:KorePattern, Ps:KorePatterns)) => canonCons(canonP(Sy, At, P), canonPs(Sy, At, Ps))
  rule canonCons(canonOk(P:KorePattern), canonsOk(Ps:KorePatterns)) => canonsOk(`kore'Patterns`(P, Ps))
  rule canonCons(canonStop(T), canonsOk(_)) => canonsStop(T)
  rule canonCons(canonOk(_), canonsStop(T)) => canonsStop(T)
  rule canonCons(canonStop(T1), canonsStop(T2)) => canonsStop(lesserTicket(T1, T2))
  rule canonApp(_, _, _, _, _, canonsStop(T)) => canonStop(T)
  rule canonApp(_, _, nfNone, F:KoreSymbolId, Ss:KoreSorts, canonsOk(Ps:KorePatterns)) => canonOk(`kore'App`(F, Ss, Ps))
  rule canonApp(Sy, At, nfComm(UH, S:KoreSort), F:KoreSymbolId, _, canonsOk(Ps:KorePatterns))
    => nfForm(F, nfSorted(nfKept(Sy, At, UH, S, nfFlat(F, Ps))), nfSorted(nfUnits(Sy, At, UH, S, nfFlat(F, Ps))))
  rule canonApp(Sy, At, nfSeq(UH, S:KoreSort), F:KoreSymbolId, _, canonsOk(Ps:KorePatterns))
    => nfForm(F, opsOk(nfKept(Sy, At, UH, S, nfFlat(F, Ps))), nfSorted(nfUnits(Sy, At, UH, S, nfFlat(F, Ps))))
  rule nfForm(_, opsStop(T), _) => canonStop(T)
  rule nfForm(F:KoreSymbolId, opsOk(ListItem(P:KorePattern) Os), _) => canonOk(nfNest(F, P, Os))
  rule nfForm(_, opsOk(.List), opsOk(ListItem(U:KorePattern) _)) => canonOk(U)
  rule nfForm(_, opsOk(.List), opsStop(T)) => canonStop(T)
  rule nfForm(_, _, _) => canonStop(ticketUnbuilt()) [owise]   // no operand: a concatenation has two
  rule nfNest(_, P:KorePattern, .List) => P
  rule nfNest(F:KoreSymbolId, P:KorePattern, ListItem(Q:KorePattern) Os)
    => `kore'App`(F, .KoreSorts, `kore'Patterns`(P, `kore'Patterns`(nfNest(F, Q, Os), .KorePatterns)))
  rule nfNest(F:KoreSymbolId, P:KorePattern, ListItem(_) Os) => nfNest(F, P, Os) [owise]

  // The operands of a nest of F (its children already canonical), the units among them, the rest.
  rule nfFlat(_, .KorePatterns) => .List
  rule nfFlat(F:KoreSymbolId, `kore'Patterns`(`kore'App`(G:KoreSymbolId, .KoreSorts, Qs:KorePatterns), Ps:KorePatterns))
    => nfFlat(F, Qs) nfFlat(F, Ps)
    requires G ==K F
  rule nfFlat(F:KoreSymbolId, `kore'Patterns`(P:KorePattern, Ps:KorePatterns)) => ListItem(P) nfFlat(F, Ps) [owise]
  rule nfKept(_, _, _, _, .List) => .List
  rule nfKept(Sy, At, UH, S:KoreSort, ListItem(P:KorePattern) L) => ListItem(P) nfKept(Sy, At, UH, S, L)
    requires notBool nfIsUnit(Sy, At, UH, S, P)
  rule nfKept(Sy, At, UH, S:KoreSort, ListItem(P:KorePattern) L) => nfKept(Sy, At, UH, S, L)
    requires nfIsUnit(Sy, At, UH, S, P)
  rule nfKept(Sy, At, UH, S:KoreSort, ListItem(_) L) => nfKept(Sy, At, UH, S, L) [owise]
  rule nfUnits(_, _, _, _, .List) => .List
  rule nfUnits(Sy, At, UH, S:KoreSort, ListItem(P:KorePattern) L) => ListItem(P) nfUnits(Sy, At, UH, S, L)
    requires nfIsUnit(Sy, At, UH, S, P)
  rule nfUnits(Sy, At, UH, S:KoreSort, ListItem(_) L) => nfUnits(Sy, At, UH, S, L) [owise]
  rule isRestVar(`kore'ElemVar`(_:KoreId, _:KoreSort)) => true
  rule isRestVar(`kore'SetVar`(_:KoreSetVarId, _:KoreSort)) => true
  rule isRestVar(_) => false [owise]
  rule nfRest(.List, _) => .List
  rule nfRest(ListItem(P:KorePattern) L, B) => ListItem(P) nfRest(L, B) requires isRestVar(P) ==Bool B
  rule nfRest(ListItem(_) L, B) => nfRest(L, B) [owise]

  // The operands of a Set or a Map in the order: the elements by a stable insertion sort (an operand
  // goes before the first that is not less than it), then the rest variables, sorted so too.
  // The sort compares operands by their keys (ordKey, below): an operand with each variable bound
  // in it renamed, so that the order reads no name a binder's writer chose. Where no compared operand
  // holds a binder the key is the operand itself (noKey): a Set's or a Map's operand is a term
  // (applications, \dv, variables), and so are the two sides of a requires (reqInst, section 5b).
  rule nfSorted(L) => opsJoin(opsSort(noKey, nfRest(L, false)), opsSort(noKey, nfRest(L, true)))
  rule opsJoin(opsOk(L1), opsOk(L2)) => opsOk(L1 L2)
  rule opsJoin(opsStop(T), opsOk(_)) => opsStop(T)
  rule opsJoin(opsOk(_), opsStop(T)) => opsStop(T)
  rule opsJoin(opsStop(T1), opsStop(T2)) => opsStop(lesserTicket(T1, T2))
  rule opsSort(_, .List) => opsOk(.List)
  rule opsSort(K, ListItem(P:KorePattern) L) => opsInsertInto(K, P, opsSort(K, L))
  rule opsSort(K, ListItem(_) L) => opsSort(K, L) [owise]
  rule opsInsertInto(_, _, opsStop(T)) => opsStop(T)
  rule opsInsertInto(K, P:KorePattern, opsOk(L)) => opsInsert(K, P, L)
  rule opsInsert(_, P:KorePattern, .List) => opsOk(ListItem(P))
  rule opsInsert(K, P:KorePattern, ListItem(Q:KorePattern) L) => opsInsertBy(K, P, Q, L, patOrder(ordKey(K, P), ordKey(K, Q)))
  rule opsInsert(K, P:KorePattern, ListItem(_) L) => opsInsert(K, P, L) [owise]
  rule opsInsertBy(K, P:KorePattern, Q:KorePattern, L, ordGt) => opsCons(Q, opsInsert(K, P, L))
  rule opsInsertBy(_, P:KorePattern, Q:KorePattern, L, ordLt) => opsOk(ListItem(P) ListItem(Q) L)
  rule opsInsertBy(_, P:KorePattern, Q:KorePattern, L, ordEq) => opsOk(ListItem(P) ListItem(Q) L)
  rule opsInsertBy(_, _, _, _, ordStop(T)) => opsStop(T)
  rule opsCons(Q:KorePattern, opsOk(L)) => opsOk(ListItem(Q) L)
  rule opsCons(_, opsStop(T)) => opsStop(T)

  // An operand's order key (../SCHEMA.md 2.3, A4 and E1, and the collection order). An end is read
  // at each valuation of its start's free variables, so a free variable of the start is a name: two
  // operands that hold different ones, or hold one at different places, say different things, and
  // their keys keep those names. A variable bound in an operand is a place: the operand denotes the
  // same set under any injective renaming of it, so the order may not read its written name. The
  // key keyFixing(Xs), Xs the names of the start's free variables, is the operand with its bound
  // variables renamed as condAlpha renames a final's (section 5b), on the operand alone: in order
  // of first binder, a binder before its body, VarAlpha0, VarAlpha1, .., a number whose name is in
  // Xs passed over, the new name applied under its binder only. So two operands that differ only in
  // the names of the variables they bind have one key, and keep their written order (the sort is
  // stable), while the key keeps every free variable, the start's, by its name. A key is a key to
  // order by, never a form to keep. noKey is the operand itself: where no operand compared holds a
  // binder (above), where a binder-holding operand meets only terms, which its rank decides
  // (condMeet's, section 5b), and in a state's list of predicates (condAdd), which no end reads as
  // ordered: the final's operands are sorted again by their keys (condBody).
  rule ordKey(noKey, P:KorePattern) => P
  rule ordKey(keyFixing(Xs), P:KorePattern) => condAlpha(Xs, P)

  // SCHEMA 2.3's order of two patterns (above).
  rule patRank(`kore'App`(_:KoreSymbolId, _:KoreSorts, _:KorePatterns)) => ranked(3)
  rule patRank(\dv { _:KoreSort } ( _:KoreString )) => ranked(21)
  // The connectives a conditioned final writes (section 5b, CONDNF's A4), ranked as SCHEMA 2.3
  // lists them; their fields: the sort or sorts, then the children (patFields).
  rule patRank(\and { _:KoreSort } ( _:KorePatterns )) => ranked(6)
  rule patRank(\not { _:KoreSort } ( _:KorePattern )) => ranked(8)
  rule patRank(\ceil { _:KoreSort , _:KoreSort } ( _:KorePattern )) => ranked(17)
  rule patRank(\equals { _:KoreSort , _:KoreSort } ( _:KorePattern , _:KorePattern )) => ranked(19)
  // \exists, the binder a condition writes over a left side with variables (section 5b,
  // condBound): ranked so that a state's term sorts before it inside W2's \and. Two \exists compare
  // by their fields, the sort and the bound variable, then by the body (patFields, below); since
  // lane ORDERVAR they are read through each operand's key (ordKey), and before it the order of
  // several such operands was not told and the written one was kept.
  rule patRank(\exists { _:KoreSort } ( _:KoreElemVar , _:KorePattern )) => ranked(13)
  // A variable (lane ORDERVAR): a final of a start with free variables holds them by name, and a
  // condition's binder binds one (above). Ranked as SCHEMA 2.3 lists it, after a string literal and
  // before an application; its fields: its kind (an element variable before a set variable), its
  // name, then its sort. By the time the order reads it a variable is either a free variable of the
  // start, compared by its own name, or one bound in the operand, which the operand's key has
  // renamed VarAlpha<n> by its first binder (ordKey, above), so the name compared is the key's.
  rule patRank(`kore'ElemVar`(_:KoreId, _:KoreSort)) => ranked(2)
  rule patRank(`kore'SetVar`(_:KoreSetVarId, _:KoreSort)) => ranked(2)
  // The read order also needs fields for patterns outside the finals grammar.
  // Distinguish the two chain directions, then compare their enclosed applications.
  rule patRank(_:KoreString) => ranked(1)
  rule patRank(\top { _:KoreSort } ( )) => ranked(4)
  rule patRank(\bottom { _:KoreSort } ( )) => ranked(5)
  rule patRank(\or { _:KoreSort } ( _:KorePatterns )) => ranked(7)
  rule patRank(\next { _:KoreSort } ( _:KorePattern )) => ranked(9)
  rule patRank(\implies { _:KoreSort } ( _:KorePattern , _:KorePattern )) => ranked(10)
  rule patRank(\iff { _:KoreSort } ( _:KorePattern , _:KorePattern )) => ranked(11)
  rule patRank(\rewrites { _:KoreSort } ( _:KorePattern , _:KorePattern )) => ranked(12)
  rule patRank(\forall { _:KoreSort } ( _:KoreElemVar , _:KorePattern )) => ranked(14)
  rule patRank(\mu { } ( _:KoreSetVar , _:KorePattern )) => ranked(15)
  rule patRank(\nu { } ( _:KoreSetVar , _:KorePattern )) => ranked(16)
  rule patRank(\floor { _:KoreSort , _:KoreSort } ( _:KorePattern )) => ranked(18)
  rule patRank(\in { _:KoreSort , _:KoreSort } ( _:KorePattern , _:KorePattern )) => ranked(20)
  rule patRank(\left-assoc { } ( _:KoreApp )) => ranked(22)
  rule patRank(\right-assoc { } ( _:KoreApp )) => ranked(23)
  rule patRank(_) => unranked [owise]
  rule patOrder(P:KorePattern, Q:KorePattern) => ordThen(ordRank(patRank(P), patRank(Q)), patFields(P, Q))
  rule ordRank(ranked(I), ranked(J)) => ordInt(I, J)
  rule ordRank(_, _) => ordStop(ticketUnbuilt()) [owise]
  rule patFields(`kore'App`(F:KoreSymbolId, Ss:KoreSorts, Ps:KorePatterns), `kore'App`(G:KoreSymbolId, Ts:KoreSorts, Qs:KorePatterns))
    => ordThen(ordStr(symString(F), symString(G)), ordThen(ordSorts(Ss, Ts), ordKids(Ps, Qs)))
  rule patFields(\dv { S:KoreSort } ( L:KoreString ), \dv { T:KoreSort } ( M:KoreString ))
    => ordThen(ordSort(S, T), ordText(L, M))
  rule patFields(\and { S:KoreSort } ( Ps:KorePatterns ), \and { T:KoreSort } ( Qs:KorePatterns ))
    => ordThen(ordSort(S, T), ordKids(Ps, Qs))
  rule patFields(\not { S:KoreSort } ( P:KorePattern ), \not { T:KoreSort } ( Q:KorePattern ))
    => ordThen(ordSort(S, T), patOrder(P, Q))
  rule patFields(\ceil { S1:KoreSort , S2:KoreSort } ( P:KorePattern ), \ceil { T1:KoreSort , T2:KoreSort } ( Q:KorePattern ))
    => ordThen(ordSort(S1, T1), ordThen(ordSort(S2, T2), patOrder(P, Q)))
  rule patFields(\equals { S1:KoreSort , S2:KoreSort } ( P1:KorePattern , P2:KorePattern ), \equals { T1:KoreSort , T2:KoreSort } ( Q1:KorePattern , Q2:KorePattern ))
    => ordThen(ordSort(S1, T1), ordThen(ordSort(S2, T2), ordKids(`kore'Patterns`(P1, `kore'Patterns`(P2, .KorePatterns)), `kore'Patterns`(Q1, `kore'Patterns`(Q2, .KorePatterns)))))
  rule patFields(`kore'ElemVar`(X:KoreId, S:KoreSort), `kore'ElemVar`(Y:KoreId, T:KoreSort))
    => ordThen(ordStr(idString(X), idString(Y)), ordSort(S, T))
  rule patFields(`kore'ElemVar`(_:KoreId, _:KoreSort), `kore'SetVar`(_:KoreSetVarId, _:KoreSort)) => ordLt
  rule patFields(`kore'SetVar`(_:KoreSetVarId, _:KoreSort), `kore'ElemVar`(_:KoreId, _:KoreSort)) => ordGt
  rule patFields(`kore'SetVar`(X:KoreSetVarId, S:KoreSort), `kore'SetVar`(Y:KoreSetVarId, T:KoreSort))
    => ordThen(ordStr(setVarString(X), setVarString(Y)), ordSort(S, T))
  // Two \exists: the sort, then the bound variable as a variable's fields, then the body (one child).
  // Compared through their keys (ordKey), the bound variables bear the key's names, so the order
  // reads where each binder binds, never the name its writer gave it.
  rule patFields(\exists { S:KoreSort } ( `kore'ElemVar`(X:KoreId, V:KoreSort) , P:KorePattern ), \exists { T:KoreSort } ( `kore'ElemVar`(Y:KoreId, W:KoreSort) , Q:KorePattern ))
    => ordThen(ordSort(S, T), ordThen(ordStr(idString(X), idString(Y)), ordThen(ordSort(V, W), patOrder(P, Q))))
  rule patFields(L:KoreString, M:KoreString) => ordStr(kstring(L), kstring(M))
  rule patFields(\top { S:KoreSort } ( ), \top { T:KoreSort } ( )) => ordSort(S, T)
  rule patFields(\bottom { S:KoreSort } ( ), \bottom { T:KoreSort } ( )) => ordSort(S, T)
  rule patFields(\or { S:KoreSort } ( Ps:KorePatterns ), \or { T:KoreSort } ( Qs:KorePatterns ))
    => ordThen(ordSort(S, T), ordKids(Ps, Qs))
  rule patFields(\next { S:KoreSort } ( P:KorePattern ), \next { T:KoreSort } ( Q:KorePattern ))
    => ordThen(ordSort(S, T), patOrder(P, Q))
  rule patFields(\implies { S:KoreSort } ( A:KorePattern , B:KorePattern ), \implies { T:KoreSort } ( C:KorePattern , D:KorePattern ))
    => ordThen(ordSort(S, T), ordThen(patOrder(A, C), patOrder(B, D)))
  rule patFields(\iff { S:KoreSort } ( A:KorePattern , B:KorePattern ), \iff { T:KoreSort } ( C:KorePattern , D:KorePattern ))
    => ordThen(ordSort(S, T), ordThen(patOrder(A, C), patOrder(B, D)))
  rule patFields(\rewrites { S:KoreSort } ( A:KorePattern , B:KorePattern ), \rewrites { T:KoreSort } ( C:KorePattern , D:KorePattern ))
    => ordThen(ordSort(S, T), ordThen(patOrder(A, C), patOrder(B, D)))
  rule patFields(\forall { S:KoreSort } ( X:KoreElemVar , P:KorePattern ), \forall { T:KoreSort } ( Y:KoreElemVar , Q:KorePattern ))
    => ordThen(ordSort(S, T), ordThen(patOrder(X, Y), patOrder(P, Q)))
  rule patFields(\mu { } ( X:KoreSetVar , P:KorePattern ), \mu { } ( Y:KoreSetVar , Q:KorePattern ))
    => ordThen(patOrder(X, Y), patOrder(P, Q))
  rule patFields(\nu { } ( X:KoreSetVar , P:KorePattern ), \nu { } ( Y:KoreSetVar , Q:KorePattern ))
    => ordThen(patOrder(X, Y), patOrder(P, Q))
  rule patFields(\floor { S:KoreSort , R:KoreSort } ( P:KorePattern ), \floor { T:KoreSort , U:KoreSort } ( Q:KorePattern ))
    => ordThen(ordSort(S, T), ordThen(ordSort(R, U), patOrder(P, Q)))
  rule patFields(\in { S:KoreSort , R:KoreSort } ( A:KorePattern , B:KorePattern ), \in { T:KoreSort , U:KoreSort } ( C:KorePattern , D:KorePattern ))
    => ordThen(ordSort(S, T), ordThen(ordSort(R, U), ordThen(patOrder(A, C), patOrder(B, D))))
  rule patFields(\left-assoc { } ( A:KoreApp ), \left-assoc { } ( B:KoreApp )) => patOrder(A, B)
  rule patFields(\right-assoc { } ( A:KoreApp ), \right-assoc { } ( B:KoreApp )) => patOrder(A, B)
  rule patFields(_, _) => ordStop(ticketUnbuilt()) [owise]
  rule ordThen(ordEq, O:Ord) => O
  rule ordThen(O:Ord, _) => O [owise]
  // Dispatched by rule on the two tests, so that no two rules of ordStr overlap.
  rule ordStr(A, B) => ordStrBy(A <String B, B <String A)
  rule ordStrBy(true, _) => ordLt
  rule ordStrBy(false, true) => ordGt
  rule ordStrBy(false, false) => ordEq
  rule ordInt(I, J) => ordLt requires I <Int J
  rule ordInt(I, J) => ordGt requires J <Int I
  rule ordInt(_, _) => ordEq [owise]
  rule ordKids(.KorePatterns, .KorePatterns) => ordEq
  rule ordKids(.KorePatterns, `kore'Patterns`(_:KorePattern, _:KorePatterns)) => ordLt
  rule ordKids(`kore'Patterns`(_:KorePattern, _:KorePatterns), .KorePatterns) => ordGt
  rule ordKids(`kore'Patterns`(P:KorePattern, Ps:KorePatterns), `kore'Patterns`(Q:KorePattern, Qs:KorePatterns))
    => ordThen(patOrder(P, Q), ordKids(Ps, Qs))
  rule ordSorts(.KoreSorts, .KoreSorts) => ordEq
  rule ordSorts(.KoreSorts, `kore'Sorts`(_:KoreSort, _:KoreSorts)) => ordLt
  rule ordSorts(`kore'Sorts`(_:KoreSort, _:KoreSorts), .KoreSorts) => ordGt
  rule ordSorts(`kore'Sorts`(S:KoreSort, Ss:KoreSorts), `kore'Sorts`(T:KoreSort, Ts:KoreSorts))
    => ordThen(ordSort(S, T), ordSorts(Ss, Ts))
  rule ordSort(`kore'Sort'App`(A:KoreId, As:KoreSorts), `kore'Sort'App`(B:KoreId, Bs:KoreSorts))
    => ordThen(ordStr(idString(A), idString(B)), ordSorts(As, Bs))
  rule ordSort(A:KoreId, B:KoreId) => ordStr(idString(A), idString(B))
  rule ordSort(_:KoreId, `kore'Sort'App`(_:KoreId, _:KoreSorts)) => ordLt
  rule ordSort(`kore'Sort'App`(_:KoreId, _:KoreSorts), _:KoreId) => ordGt
  rule ordText(L:KoreString, M:KoreString)
    => ordTextBy(L ==K M, decodeLit(unquote(kstring(L))), decodeLit(unquote(kstring(M))))
  rule ordTextBy(true, _, _) => ordEq
  rule ordTextBy(false, _, _) => ordStop(ticketDv()) [owise]
  rule ordTextBy(false, decOk(A), decOk(B)) => ordStr(A, B)

  // The end written: each final of a finals end in the canonical form, the Set and the List of the
  // finals rebuilt from the List (no rule matches the Set, section 5); a stop answers its ticket.
  // Every other end is written as it is.
  rule endInOrder(Sy, At, finalsEnd(_, FL)) => orderedFinals(canonFinals(Sy, At, FL))
  rule endInOrder(_, _, E:RunEnd) => E [owise]
  // The end of a fork's one reading, written so before endsOf (section 5, the fork), and again at
  // ended: equal to writing it once where endInOrder is idempotent, an instance of which
  // c69-d1-set-and-map with c183-endinorder-fixed-point checks (KDRESID4).
  rule endsInOrder(_, _, .List) => .List
  rule endsInOrder(Sy, At, ListItem(E:RunEnd) L) => ListItem(endInOrder(Sy, At, E)) endsInOrder(Sy, At, L)
  rule endsInOrder(Sy, At, ListItem(X) L) => ListItem(X) endsInOrder(Sy, At, L) [owise]
  rule orderedFinals(opsOk(L)) => finalsEnd(listSet(L), L)
  rule orderedFinals(opsStop(T)) => stopEnd(unsupported(T))
  rule canonFinals(_, _, .List) => opsOk(.List)
  rule canonFinals(Sy, At, ListItem(P:KorePattern) L) => canonFinalsCons(canonP(Sy, At, P), canonFinals(Sy, At, L))
  rule canonFinals(Sy, At, ListItem(_) L) => canonFinals(Sy, At, L) [owise]
  rule canonFinalsCons(canonOk(P:KorePattern), opsOk(L)) => opsOk(ListItem(P) L)
  rule canonFinalsCons(canonStop(T), opsOk(_)) => opsStop(T)
  rule canonFinalsCons(canonOk(_), opsStop(T)) => opsStop(T)
  rule canonFinalsCons(canonStop(T1), opsStop(T2)) => opsStop(lesserTicket(T1, T2))
endmodule
