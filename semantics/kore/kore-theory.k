requires "kore-decls.k"

module KORE-NATIVE-THEORY
  imports KORE-NATIVE-DECLS

  // ================================================================ the step (lane L3)
  //
  // From the start $PGM, under the theory of $MODULE: the rewrite axioms as rules, completed by the
  // conventions of kk:t02-step-successors's [ruling.kore], (1) the priority restriction, (2) the
  // closure and (3) the result restriction. The answer is done(Fs): the final configurations
  // reachable from the elements of the start are exactly the elements of the patterns of Fs, in
  // every model of the theory. A pattern of Fs is a configuration to which no rule applies
  // (kk:t06-final-configuration); a configuration whose run never ends (a => a) contributes none.
  //
  // Slice 1 reads ground terms built by symbols without sort parameters that are neither hooked nor
  // function symbols, rules whose two sides are such terms with element variables (a side may be
  // written \and{S}(P, \top{S}())), a right side or a start that also applies function symbols
  // (evaluated, sections 6 to 8), and the attributes priority and owise. Anything else the step
  // meets answers its construct's ticket (section 10), or one of the equation slice's (section 6).
  //
  // What a verdict of the step rests on. That a left side holds every element of a term it matches
  // syntactically needs nothing, except at a repeated variable, where the two matched subterms must
  // each denote one element. Every other verdict rests on facts about the symbols, which the
  // theory states only through its sentences (kk:t396-ctor-attribute-alone reason (3),
  // kk:t397-functional-attribute-alone reason (2)):
  //   one value: that a term denotes exactly one element, for the start that steps and each
  //     result (closure (2) and the result restriction (3): each element of the start has a
  //     successor, and every element of the result is one; and a repeated variable);
  //   apart: that two symbols of a sort build no common element (a left side that does not match
  //     at a head);
  //   one way: that a symbol is injective (a left side that does not match below a head).
  // A fact holds where the text writes its sentence, in the forms below, or where a decided default
  // states it (section 3, "the decided defaults"): where the symbols carry constructor{}() and are
  // no unit cell or law cell, rule 5's patterns (a) and (c) (apart, one way),
  // kk:t396-ctor-attribute-alone's default constructors-unless-equated states the fact (ctorApart,
  // ctorOneWay); where kk:t400-ctor-functional's reader's test selects the symbol (one
  // value), t400's default one-value states it (oneValueStated's rule
  // t400-constructor-term-value-count); where the symbol carries injective{}() and is none of
  // rule 5's patterns (a)-(c) (one way), kk:t493-injective-attribute-alone's
  // default injectivity-unless-equated states it (injectiveOneWay), and at a function symbol with
  // no anywhere{}() and no hook kk:t801-injective-function-symbol's, the same reading
  // (injFunctionOneWay); where
  // the symbol carries functional{}() (one value), kk:t397-functional-attribute-alone's default
  // functional-axiom states it (oneValueWhy's rule t397-functional-attribute-meaning). Where the step needs a fact the text does not write and no
  // default states:
  //   - one value at a symbol t400's test does not select (a hooked-symbol or alias sentence, the
  //     result sort SortK{}, or one of function{}(), sortInjection{}(), anywhere{}(), macro{}(),
  //     macro-rec{}(), alias{}(), alias-rec{}()) and that carries no functional{}() (injective{}()
  //     states no value count under t493's and t801's defaults); apart where one of the two symbols
  //     carries no constructor{}() or is a unit cell or a law cell; one way where the symbol carries
  //     neither, or carries one and is one of rule 5's named patterns (t396's, t493's and t801's
  //     defaults then state nothing beyond the equations):
  //     under every reading of t396 and t397 nothing states the fact (kk:t396 reason (6),
  //     kk:t397 reason (4); the symbol is a relation, kk:t413-inj-no-subsort-pair (2)), and t400
  //     speaks of no symbol its test leaves out ((3)); the answer is
  //     unsupported("unsupported:unstated-fact"), a ticket name, not a catalogue id. What the
  //     ticket now covers differs by fact (apartWhy, oneWayWhy, oneValueWhy below):
  //       apart: kk:t423-unstated-fact-conditional-end rules the end, a finals list whose patterns
  //         carry the missing fact as a condition (the start inside the left side, or outside it);
  //         section 5b computes it in CONDNF's normal form (../SCHEMA.md 2.3) where its argument
  //         holds, and the ticket is the interim answer elsewhere, among it where a symbol of the
  //         two is hooked and the hook's equations, not read, may state it ([t423-condnf-read]),
  //         or where a sentence no reader takes may bear on it ([t423-condnf-unread]);
  //       one way: the same end: whether L and T meet is then a fact the theory does not decide,
  //         \ceil(\and(L, T)), whatever symbol's injectivity it turns on, and section 5b splits on
  //         it (since KDC26 at a shared head), except where the symbol is hooked, whose hook's
  //         equations, not read, may state the fact ([t423-condnf-read]), or where a sentence no
  //         reader takes may bear on it ([t423-condnf-unread]);
  //       one value: t423 (7) rules that a text leaving a result's one value unstated has no end of
  //         that kind, and no entry rules what it has: the ticket stands for that point.
  // A term of a sort that no rule has is final whatever its symbols state, so a text with no
  // rewrite axiom needs no fact (kk:t413-inj-no-subsort-pair's text: done of its start).
  //
  // The written axioms that are not rewrite axioms are no rules and no competitors (t02 (2), last
  // bullets); the step reads the facts, the equation axioms and the equalities of sections 6 and
  // 7, and no other one: every verdict above is a consequence of the theory, so it holds in each
  // model of it. Whether the theory has a model is not decided here (WAVE0-PLAN Q13), except at an
  // application the run evaluates, whose values no model makes one (section 7, no model).

  rule ticketUnstated()     => "unsupported:unstated-fact"
  rule priorityNotNumeral() => "kk:t409-priority-not-numeral"
  rule twoPriorities()      => "kk:t410-two-priority-attributes"
  rule owiseBeside()        => "kk:t424-rewrite-owise-beside-another-priority"
  // unsupported:setvar-rhs and unsupported:setvar-lhs: a rewrite axiom at the start's sort with a free set variable
  // that the set-variable reading (section 2a) does not read: in its right side, or in its left
  // side under a construct other than symbol applications and \and, and not the operand of a \not
  // reached through \and alone (prepareAt, setVarTicket).
  rule ticketSetVarRhs()    => "unsupported:setvar-rhs"
  rule ticketSetVarLhs()    => "unsupported:setvar-lhs"
  // unsupported:non-numeric-rule-priority: two or more rewrite axioms of t409's form at the start's sort (ruleOrders).
  rule ticketT409Rules()    => "unsupported:non-numeric-rule-priority"
  // unsupported:priority-off-form: a priority attribute (any form) or owise{}() on a sentence that states a
  // rewrite off kk:t02-step-successors' written form (a8's ruling PRIO-OFF-FORM; rankOffForm,
  // kore-validate.k, at theoryHeld): the whole text.
  rule ticketPriorityOffForm() => "unsupported:priority-off-form"
  rule ctorAlone()          => "kk:t396-ctor-attribute-alone"

  // ---------------------------------------------------------------- attributes by name
  //
  // An attribute is an application; it is named by its symbol. The names are KoreId tokens.

  rule attrNamed(`kore'App`(F:KoreSymbolId, _:KoreSorts, _:KorePatterns), N:KoreId) => F ==K N
  rule hasNamed(.List, _) => false
  rule hasNamed(ListItem(A:KoreApp) L, N:KoreId) => attrNamed(A, N) orBool hasNamed(L, N)
  // READORD: whether a stated sentence, by its attributes, is in the theory. A sentence carrying
  // simplification{}() is a claim, a consequence asserted of the theory and no sentence of it
  // (kk:t217-simp-ens; kk:t396 reason (7)): it narrows no model, so a reader that takes a fact of
  // the theory from a stated sentence asks this first. One test, so every such reader decides
  // membership alike.
  rule senInTheory(As) => notBool claimAttr(As)
  // The claim mark in its declared form alone (a8's ruling of 2026-12-15, as for the convention
  // attributes below, "attributes by name"): simplification{}(), or simplification{}("N") with its one
  // string, the form kompile writes (kk:t217-simp-ens). Another form (simplification{SortS{}}(), a
  // non-string argument) is an attribute no entry gives a meaning: it states nothing, so the sentence
  // is the theory's, as the same sentence with no attribute is. Read by name, such a sentence was
  // dropped as a claim and a rewrite axiom carrying it stepped nothing (a false final). Every reader
  // that asks whether a sentence is a claim reads claimAttr. Alternative (MUTATIONS.toml
  // attr-form-claim-by-name): the head's name in any form, as before.
  rule claimAttr(.List) => false
  rule claimAttr(ListItem(A:KoreApp) L) => claimForm(A) orBool claimAttr(L)
  rule claimAttr(ListItem(_) L) => claimAttr(L) [owise]
  rule [t217-claim-attr-form]: claimForm(A:KoreApp)
    => A ==K `kore'App`(#token("simplification", "KoreId"), .KoreSorts, .KorePatterns)
       orBool claimFormString(A)
  rule claimFormString(`kore'App`(#token("simplification", "KoreId"), .KoreSorts, `kore'Patterns`(S:KoreString, .KorePatterns))) => simpNumeral(unquote(kstring(S)))
  rule claimFormString(_) => false [owise]
  // The string of simplification{}("N") (a8's ruling SIMPFORM of 2026-12-15, ledger (40)): N a decimal
  // numeral, the priority K's simplification(N) attribute writes, or the empty string, which writes no
  // numeral and reads as no priority given, as simplification{}() (SIMPFORM as amended by a8 the same
  // day; alternative attr-form-claim-empty-string-unread); kompile writes it for a simplification with
  // no priority (texts/t217-simp-ens/kore.txt:90, quoted by
  // kk:t399-inj-coherence-convention reason (1) as "an author's simplification is written with the same
  // key, simplification{}("")"; 113 kompiled sentences of texts/ carry it). Any other string
  // (simplification{}("not a number")) is not the form and states nothing: the sentence is the theory's,
  // as without the attribute (before, any one string was the mark: the review's probe s8x). The literal
  // is decoded as priority's is (decodeLit: "\x34\x30" is "40"). Alternative (MUTATIONS.toml
  // attr-form-claim-any-string): any string, as before.
  rule simpNumeral(T) => true requires T ==String ""
  rule [t217-claim-numeral-form]: simpNumeral(T)
    => #if findString(T, "\\", 0) >=Int 0 #then simpDec(decodeLit(T)) #else digitsOnly(T) #fi
    requires T =/=String ""
  rule simpDec(decOk(D:String)) => digitsOnly(D)
  rule simpDec(_) => false [owise]
  // READORD3 (READORD-10, READORD-07, READORD-09 B, lead L1; KEEPS2-05, -06, -08, -09): the one place
  // an axiom enters the theory. A claim is no sentence of the theory whatever its shape, a
  // rewrite-shaped one included (ruling Q65), and supplies no convention either (ruling Q72): a
  // subsort{A, B}() or overload attribute is an assumption of the theory, and a claim is a lemma to
  // be proven, not an assumption. So theoryHeld (section 2) is given the axioms senInTheory admits,
  // and nothing it builds (the held rules, the stated sentences, and every key and convention read
  // from them) sees a claim. The census of MInt literals reads the text as written, claims included,
  // before this (t454's notation, not an assumption; verdict, section 2).
  rule theoryIn(.List) => .List
  rule theoryIn(ListItem(axiom { Vs:KoreSortVars } P:KorePattern `kore'Attrs`(As:KoreAppList)) L)
    => #if senInTheory(attrList(As)) #then ListItem(axiom { Vs } P `kore'Attrs`(As)) #else .List #fi theoryIn(L)
  rule theoryIn(ListItem(S) L) => ListItem(S) theoryIn(L) [owise]
  rule hasBare(.List, _) => false
  // t818 and t493 require the mark anywhere{}(). A sort parameter
  // or a payload is allowed by t418 but states no such convention.
  rule anywhereMark(As) => hasBare(As, #token("anywhere", "KoreId"))
  rule hasBare(ListItem(A:KoreApp) L, N:KoreId) => A ==K `kore'App`(N, .KoreSorts, .KorePatterns) orBool hasBare(L, N)
  // A name's attribute facts in the attribute map At (symHas, symHasNamed, hookIs, hookOf) are
  // functions of the List At binds to the name alone, and that List is written once, where At is
  // built (putAttrs; "the theory of $MODULE" and sortAttrs, section 9). So each fact is computed
  // there, once per List written, and kept in At beside it under a key no KORE name is (attrIdx):
  //   bareIdx:  the name |-> the Set of the names N with N{}() among its attributes (hasBare);
  //   namedIdx: the name |-> the Set of the names of all its attributes (hasNamed);
  //   hookIdx:  the name |-> the string H where hookIs holds of exactly H (hooksAre at H), which
  //     is then the first hook attribute's of the form hook{}("H") (hookCand); a name of no such
  //     string, hook attribute or none, has no entry.
  // Each write of a name's List rewrites its three entries, so they follow the map's own
  // overwrites (symAttrs: the first sentence; sortAttrs: a sort over a symbol of its name). A
  // reader of At by a name reads its entry; an attribute map with no index (the empty map before
  // the theory is read, noFacts) is read by the List as before, which gives each fact the same
  // value by the definitions above.
  rule putAttrs(At, N:KoreSymbolId, L)
    => At:Map [ N <- L ]
             [ attrIdx(bareIdx) <- idxIn(At, bareIdx) [ N:KoreSymbolId <- bareNames(L) ] ]
             [ attrIdx(namedIdx) <- idxIn(At, namedIdx) [ N:KoreSymbolId <- attrNames(L) ] ]
             [ attrIdx(hookIdx) <- hookPut(idxIn(At, hookIdx), N, L, hookCand(L)) ]
  rule idxIn(At, X) => mapOr(At:Map [ attrIdx(X) ] orDefault .Map, .Map)
  // The attribute map's entries are read as KItems by typed matches, not cast (CASTSA, families
  // A1-A3; k-rust-a8's ruling 1 of 2026-12-04). Its writers, all of them, and the sort of what each
  // writes at its key:
  //   a name (a KoreSymbolId, or a sort's KoreId) |-> a List of KoreApp: putAttrs alone, from
  //     symAttrs and sortAttrs (attrList);
  //   attrIdx(bareIdx), attrIdx(namedIdx) |-> a Map of names to Sets: putAttrs (bareNames, attrNames);
  //   attrIdx(hookIdx) |-> a Map of names to Strings: putAttrs, through hookPut (hookCand's string);
  //   attrIdx(ovlInvIdx) |-> a Map of names to InvHits: ovlInvPut, through ovlInvPutIn (section 3b);
  //   symOrderKey, attrOrderKey |-> a List: withSymOrder (symIdsOf, attrIdsOf);
  //   cellsKey |-> a List and cellInstKey |-> a CellInsts: judge (cellDecls, cellInstsIn); gr2Key |-> a List and dvNamedKey |-> a Set:
  //     theoryHeld (gr2Cands, dvNamedOf); unitSubKey |-> a Set: theoryHeld (unitSubOf);
  //     mintLitsKey |-> a Set: verdict (mintLitXs);
  //   subPairsKey |-> a List and injCountKey |-> a MaybeSym: convWith; schemaKey(F) |-> a List: schemaAt;
  //   ovlNjKey |-> a List of ovlNj items: ovlEqRecord, through ovlNjPut (section 3b, OVLFIX8);
  //   hbMemoKey |-> an HbMemo: hbMemoIn (section 9), only in the At a hook sentence's reader passes
  //     below hbEqnBy, never in the map the context holds;
  //   jsonTextKey |-> a jsonMemo: jsonCx (section 11, JSONK), and ovlMemoKey |-> an ovlMemo: ovlCx
  //     (section 3b), in the context's map once it is complete; resMemoKey |-> a resMemo: resCx
  //     (section 4 of kore-match.k, beside cycResIs), after convCtx; cplKey and cplSortsKey |-> a List:
  //     cplCx; stepTermsKey: stepTermsCx; keptMemoKey: keptCx; evalShareKey: cxShared; eqAxKey and
  //     eqOffKey: exFa; differencesKey: kore-mint.k.
  // The map starts as .Map (<attrs>, noFacts) and no other rule writes it; no key of one line is a
  // key of another (no KORE name is a KItem constant, an attrIdx(..) or a schemaKey(..)). So no text
  // reaches an entry of another sort than its key's. A reader takes the entry as a KItem,
  // At:Map [ K ] orDefault D, and dispatches on it by a typed match. An entry of another sort would
  // mean this invariant broke; its head then answers what it answers at an absent key, since no
  // head here has a result that can carry a ticket (a Bool, a List, a Set, a Map, a hook or keyword
  // string, a sort, an element, a unit law or mark). listOr, setOr, mapOr and stringOr give their
  // default D there: no attributes (.List) at a name, the value each head gave at an absent key at
  // the others (.List, .Set, .Map, ""). Where a head's answer at no attributes is not its answer at
  // an absent name (finPlainSort, bareSort, njCollOver), or where the index's absent answer is the
  // List read (symHas, symHasNamed, hookIs, hookOf, below), the head hands the entry (with its key
  // as default, which is of no entry's sort) to a dispatcher of its own whose [owise] is that
  // answer. No text reaches an entry of another sort, so no [owise] there carries a mutant; at
  // symHas, symHasNamed, hookIs and hookOf the [owise] also reads an absent index, as the List.
  rule listOr(L:List, _) => L
  rule listOr(_, D) => D [owise]
  rule setOr(S:Set, _) => S
  rule setOr(_, D) => D [owise]
  rule mapOr(M:Map, _) => M
  rule mapOr(_, D) => D [owise]
  rule stringOr(S:String, _) => S
  rule stringOr(_, D) => D [owise]
  rule attrsAt(At, N:KoreSymbolId) => listOr(At:Map [ N ] orDefault .List, .List)
  // A name whose hook attributes are not all H: its entry is the one library hook its attributes
  // name beside foreign ones (hookBeside, section 11), and none where there is no such hook. A name
  // with no hook string (H "") is not asked, so a symbol with no hook pays nothing.
  rule hookPut(Hs, N:KoreSymbolId, L, H) => #if hooksAre(L, H, false) #then Hs:Map [ N <- H ] #else hookPutBy(Hs, N, #if H ==String "" #then "" #else hookBeside(L) #fi) #fi
  rule hookPutBy(Hs, N:KoreSymbolId, "") => removeAll(Hs, SetItem(N))
  rule hookPutBy(Hs, N:KoreSymbolId, H) => Hs:Map [ N <- H ] [owise]
  rule bareNames(.List) => .Set
  // A name may be written twice among one sentence's attributes (function{}() beside function{}("x"),
  // or one attribute twice): the Set holds it once (|Set; a Set concatenation of two sets sharing an
  // element denotes no set, and before FNARGS such a text ended with no successor here).
  rule bareNames(ListItem(`kore'App`(F:KoreSymbolId, .KoreSorts, .KorePatterns)) L) => SetItem(F) |Set bareNames(L)
  rule bareNames(ListItem(_) L) => bareNames(L) [owise]
  rule attrNames(.List) => .Set
  rule attrNames(ListItem(`kore'App`(F:KoreSymbolId, _:KoreSorts, _:KorePatterns)) L) => SetItem(F) |Set attrNames(L)
  rule attrNames(ListItem(_) L) => attrNames(L) [owise]
  // symHas and symHasNamed read the index entry once, with no in_keys test before it (each test
  // reads the whole of At, about 10^5 polls a run on the cycsib controls under the work-charged
  // unit): where At has the index the entry is a Map and the Idx rule reads it; where it has none
  // the default, F, is no Map, and the [owise] reads F's List, which is what the two rules of an
  // absent index gave: F's attributes where F is a key, and where it is not, attrsAt's .List, at
  // which hasBare and hasNamed are false, the absent name's answer. So each gives one Bool at every
  // At, as before. An index entry that is no Map is read as an absent index is, by the List
  // (CASTSA); no text reaches one (the attribute map's writer invariant beside idxIn).
  rule symHas(At, F:KoreSymbolId, N:KoreId) => symHasIdx(At, F, N, At:Map [ attrIdx(bareIdx) ] orDefault F)
  rule symHasIdx(_, F:KoreSymbolId, N:KoreId, I:Map) => N in setOr(I:Map [ F ] orDefault .Set, .Set)
  rule symHasIdx(At, F:KoreSymbolId, N:KoreId, _) => hasBare(attrsAt(At, F), N) [owise]
  rule symHasNamed(At, F:KoreSymbolId, N:KoreId) => symHasNamedIdx(At, F, N, At:Map [ attrIdx(namedIdx) ] orDefault F)
  rule symHasNamedIdx(_, F:KoreSymbolId, N:KoreId, I:Map) => N in setOr(I:Map [ F ] orDefault .Set, .Set)
  rule symHasNamedIdx(At, F:KoreSymbolId, N:KoreId, _) => hasNamed(attrsAt(At, F), N) [owise]
  // attrsFor(At, F): the part of At that symHas and symHasNamed read at F, for a reader that asks
  // them many times of one F (keptFreeAttrs). Each At lookup is charged by At's size, which grows
  // with the declared names, so a table built over every declared symbol that asks a fixed number of
  // facts of each costs the square of their count (review r18 blind2-decls, D2-04); over the part the
  // facts cost one lookup in a map of at most three keys. The part holds F's entry where At has one
  // (a List; the default attrIdx(bareIdx) is no List, since no name's entry is an attrIdx), and for
  // bareIdx and namedIdx, where At's entry is a Map I, a Map of F to I's entry at F, or the empty
  // Map where I has none. So symHas(attrsFor(At, F), F, N) = symHas(At, F, N), and likewise
  // symHasNamed: where At has the index, the Idx rule reads I's entry at F, the same in both; where
  // it has none (or one that is no Map), neither map has it, and the [owise] reads F's List, the same
  // in both (attrsAt's .List where At has no List at F). hookIdx is not copied: hookIs and hookOf at
  // F over the part read the List, which the writer invariant above makes the index's value, so no
  // reader of attrsFor asks them.
  rule attrsFor(At, F:KoreSymbolId)
    => attrsForIdx(attrsForIdx(attrsForName(F, At:Map [ F ] orDefault attrIdx(bareIdx)), At, F, bareIdx), At, F, namedIdx)
  rule attrsForName(F:KoreSymbolId, L:List) => F |-> L
  rule attrsForName(_, _) => .Map [owise]
  rule attrsForIdx(M, At, F:KoreSymbolId, X) => attrsForIdxBy(M, F, X, At:Map [ attrIdx(X) ] orDefault F)
  rule attrsForIdxBy(M, F:KoreSymbolId, X, I:Map) => M [ attrIdx(X) <- attrsForRow(F, I:Map [ F ] orDefault attrIdx(X)) ]
  rule attrsForIdxBy(M, _, _, _) => M [owise]
  rule attrsForRow(_, attrIdx(_)) => .Map
  rule attrsForRow(F:KoreSymbolId, V) => F |-> V [owise]
  //
  // The function attribute (kk:t811-function-attribute-arguments, registry row
  // function-attribute-with-arguments, decided default by-name, KCore): "An attribute is read by its
  // head's name: function{}("x") and function{SortA{}}() are the function attribute, as function{}()
  // is." KORE leaves an attribute's meaning to the implementation (kore-syntax.md:223-228) and K gives
  // function one meaning with no parameter, at most one value (manual:540-544), so an argument or sort
  // parameter written to it parameterizes nothing and the symbol carries the attribute the head names.
  // Every reader of the function attribute reads this one predicate (fnSym, ctorSym, fnApp,
  // eqDefines, the equation readers, declGate, ctorExcluded, totalAtLeastOne, injFunctionOneWay,
  // t493's scope and the hook readers), so a symbol is a function symbol, out of
  // kk:t400-ctor-functional's test and kk:t465-total-with-function's case beside total{}() alike.
  // The alternative exact-pattern (only function{}() is the attribute; mutation
  // t811-exact-pattern-taken) reads the form N{}() alone (symHas).
  rule [t811-by-name]: fnAttr(At, F:KoreSymbolId) => symHasNamed(At, F, #token("function", "KoreId"))
  //
  // The other semantic attributes are read in their declared form alone (a8's ruling of 2026-12-15,
  // blind round 17's B1M-01..03, after R12A-02's for anywhere{}(), anywhereMark above). An attribute is a
  // convention's key only as its entry writes it: the law attributes assoc{}(), comm{}() and idem{}()
  // (kk:t406-ctor-algebraic-attribute [ruling.kore] (5)), the injection's sortInjection{}()
  // (kk:t399-inj-coherence-convention [ruling.kore]: "the symbol declared with sortInjection{}()"),
  // and constructor{}(), functional{}(), total{}() and injective{}() (kk:t396-ctor-attribute-alone,
  // kk:t397-functional-attribute-alone, kk:t464-total-attribute-alone,
  // kk:t493-injective-attribute-alone). A head of one of these names written with a sort parameter
  // or an argument (comm{}("x"), comm{SortS{}}(), sortInjection{}("note")) is an attribute no entry
  // gives a meaning (kk:t811-function-attribute-arguments (5) leaves them unruled, and only function
  // has a by-name row): it states nothing, so the text means what it means without it. Each
  // predicate reads the form N{}() (symHas), in a convention's key and in a scope test's exclusion
  // alike, so one declaration is never read both as carrying the attribute and as not carrying it
  // (sameByLaw, section 4 of kore-match.k, and ctorExcluded, below, read symHas already). Where a
  // reader took a payload form for the key the law, the injection or the constructor's facts were
  // read of a text that states none of them; where a scope test took it for the exclusion, the
  // symbol is read as the text without the attribute reads it. Alternatives (MUTATIONS.toml
  // attr-form-law-by-name, attr-form-injection-by-name, attr-form-ctor-by-name): the head's name in
  // any form (symHasNamed), as before.
  rule [t406-law-attr-form]: lawAttr(At, F:KoreSymbolId, N:KoreId) => symHas(At, F, N)
  rule [t399-inj-attr-form]: injAttr(At, F:KoreSymbolId) => symHas(At, F, #token("sortInjection", "KoreId"))
  rule [t396-ctor-attr-form]: ctorAttr(At, F:KoreSymbolId, N:KoreId) => symHas(At, F, N)
  // K's macro and alias attributes in their declared form (a8's ruling of 2026-12-15, ATTRFORM-2
  // extended, blind round 3, theory+match): macro{}(), macro-rec{}(), alias-rec{}() and alias'Kywd'{}(),
  // the nullary forms kompile writes (texts/t166-macro/kore.txt:2-10) and kk:t400-ctor-functional
  // [ruling.kore] (3) names (its alias{}() is written alias'Kywd'{}() in a KORE text, alias being a
  // keyword of KORE that no identifier spells, kore-syntax.k's KoreId). Another form (macro{}("x"),
  // alias-rec{SortS{}}()) is an attribute no entry gives a meaning: it states nothing, so the
  // declaration means what it means without it. Its one reader is t400's test (ctorExcluded), the
  // one entry that names the four in a KORE text (kk:t400-ctor-functional [ruling.kore] (3)). No
  // other reader reads them in any form: kk:t166-macro is a frontend entry (K applies macro rules
  // during compilation), so by ATTR-UNREAD they state nothing at t818's root classes (anyRootsFree)
  // or the kept-free table (keptFreeAttrsIn, kore-eval.k) (a8's ruling MACRO-UNREAD of 2026-12-15).
  // Alternatives (MUTATIONS.toml): macro-alias-attr-by-name (the four heads in any form) and
  // macro-alias-attr-alias-unread (the name alias, which no KORE text spells, in place of alias'Kywd').
  rule [t166-macro-alias-attr-form]: macroAliasAttr(At, F:KoreSymbolId)
    => symHas(At, F, #token("macro", "KoreId")) orBool symHas(At, F, #token("macro-rec", "KoreId"))
       orBool symHas(At, F, #token("alias'Kywd'", "KoreId")) orBool symHas(At, F, #token("alias-rec", "KoreId"))
  // An attribute whose head is one of the three families' names, or one of K's macro and alias heads
  // (macroAliasAttr, above), written in another form than N{}(): it states nothing, so a test over a
  // declaration's whole attribute list (widthAttrs, nameAttrsOnly) passes it as the list without it
  // would pass. Alternative (MUTATIONS.toml macro-alias-attr-inert-unread): the four macro and alias
  // heads left out of this set.
  rule attrInert(`kore'App`(F:KoreSymbolId, Ss:KoreSorts, Ps:KorePatterns))
    => F in (SetItem(#token("assoc", "KoreId")) SetItem(#token("comm", "KoreId")) SetItem(#token("idem", "KoreId"))
             SetItem(#token("sortInjection", "KoreId")) SetItem(#token("constructor", "KoreId"))
             SetItem(#token("functional", "KoreId")) SetItem(#token("total", "KoreId")) SetItem(#token("injective", "KoreId"))
             SetItem(#token("macro", "KoreId")) SetItem(#token("macro-rec", "KoreId"))
             SetItem(#token("alias'Kywd'", "KoreId")) SetItem(#token("alias-rec", "KoreId")))
       andBool notBool (Ss ==K .KoreSorts andBool Ps ==K .KorePatterns)
    requires notBool attrInertDeclared(`kore'App`(F, Ss, Ps))
  // ATTR2's five heads, each in another form than its declared one (a8's rulings of 2026-12-15, B1M
  // extended and SIMPFORM; the ATTR2 review's A2R-02): symbol-overload not ovlForm, hasDomainValues not
  // dvAttr, simplification not claimForm, owise and anywhere not N{}(). Each states nothing, so a test
  // over a whole attribute list for "nothing but metadata" (widthAttrs, nameAttrsOnly) passes it as
  // the list without it would pass. Alternative (MUTATIONS.toml
  // attr-form-inert-five-heads-unread): these heads read as attributes that state something.
  rule [t811-inert-declared-heads]: attrInert(A:KoreApp) => attrInertForm(A) requires attrInertDeclared(A)
  rule attrInertDeclared(`kore'App`(F:KoreSymbolId, _:KoreSorts, _:KorePatterns))
    => F in (SetItem(#token("symbol-overload", "KoreId")) SetItem(#token("hasDomainValues", "KoreId"))
             SetItem(#token("simplification", "KoreId")) SetItem(#token("owise", "KoreId")) SetItem(#token("anywhere", "KoreId"))
             SetItem(#token("binder", "KoreId")) SetItem(#token("unit", "KoreId")) SetItem(#token("element", "KoreId"))
             SetItem(#token("hook", "KoreId")))
  // hook, too (lane HOOKFORM; a8's ruling ATTRFORM-2 of 2026-12-15): in another form than
  // hook{}("NAME") (hookAttrForm) it names no hook and states nothing, so nameAttrsOnly (svSym,
  // paramEnd) and widthAttrs pass it as the list without it would pass. Alternative (MUTATIONS.toml
  // hook-form-inert-unread): hook in another form not inert.
  rule attrInertForm(A:KoreApp)
    => notBool (ovlForm(A) orBool dvAttr(A) orBool claimForm(A) orBool hookAttrForm(A)
                orBool A ==K `kore'App`(#token("owise", "KoreId"), .KoreSorts, .KorePatterns)
                orBool A ==K `kore'App`(#token("anywhere", "KoreId"), .KoreSorts, .KorePatterns)
                orBool A ==K `kore'App`(#token("binder", "KoreId"), .KoreSorts, .KorePatterns)
                orBool unitForm(A) orBool elemForm(A))
  // ATTRFORM-2 (a8's ruling of 2026-12-15): binder, unit and element in the form their entries and
  // kompile write, alone. binder{}() (kk:t476-substitution-capture-aware reads K's binder attribute,
  // substitution.md:65-70, which kompile writes binder{}()); unit{}(E{}()) (kk:t100-ctor-unit, its text's
  // unit{}(Lbl'Stop'E{}())); element{}(E{}()) (kk:t34-collection-values and the collection entries'
  // element{}(LblListItem{}())). Another form (binder{}(inert{}()), unit{SortS{}}(e{}()), unit{}(e{}(), x),
  // element{}("x")) states nothing: the declaration means what it means without it (B1M). Alternatives
  // (MUTATIONS.toml attr-form-binder-by-name, attr-form-unit-by-name, attr-form-element-by-name): by name.
  rule [t476-binder-attr-form]: binderAttr(At, F:KoreSymbolId) => symHas(At, F, #token("binder", "KoreId"))
  rule [t100-unit-attr-form]: unitForm(A:KoreApp) => unitFormOf(A, #token("unit", "KoreId"))
  rule [t34-element-attr-form]: elemForm(A:KoreApp) => unitFormOf(A, #token("element", "KoreId"))
  rule unitFormOf(`kore'App`(N:KoreSymbolId, .KoreSorts, `kore'Patterns`(`kore'App`(_:KoreSymbolId, .KoreSorts, .KorePatterns), .KorePatterns)), H:KoreId)
    => N ==K H
  rule unitFormOf(_, _) => false [owise]
  rule unitAttr(At, F:KoreSymbolId) => unitIn(attrsAt(At, F))
  rule unitIn(.List) => false
  rule unitIn(ListItem(A:KoreApp) L) => unitForm(A) orBool unitIn(L)
  rule unitIn(ListItem(_) L) => unitIn(L) [owise]
  // sortValueless(At, N): the declaration of the sort N carries no attribute an entry reads at a sort
  // as giving it values: no hook attribute in hook's form hook{}("NAME") (kk:t405-hook-attribute (3)
  // keys a sort's carrier on it; ATTRFORM-2's form) and no hasDomainValues{}() (dvSortAttr,
  // kk:t440-hookless-token-dv). Every other attribute states nothing at a sort (a8's ruling
  // ATTR-UNREAD of 2026-12-15: a head no entry gives a reading, a metadata head such as label, a
  // known head with no reading at a sort such as constructor{}() or unit{}(E{}()), and a known head in
  // another form than its declared one), so the sort reads as the sort declared without it. The two
  // readers that ask whether a sort is free of values (appSortFree, worldResOff) ask this, not
  // whether the list is empty or every attribute inert (the ATTR2 re-review's A2RR-01: label{}("R")
  // at worldResOff's result sort gave {c(g(5))} where {} holds). Alternatives (MUTATIONS.toml
  // attr-form-world-result-sort-absence, attr-form-sort-free-absence): the attribute list empty.
  rule sortValueless(At, N:KoreSymbolId) => notBool (hookForm(At, N) orBool dvSortAttr(At, N))
  // hookForm(At, N): the declaration of the name N (a symbol or a sort) carries a hook attribute in
  // hook's form, hook{}("NAME"): the head hook with no sort parameter and one string argument
  // (kk:t405-hook-attribute keys its conventions on that string; a8's ruling ATTRFORM-2 of
  // 2026-12-15). It is the one test of "N is hooked" every reader asks (lane HOOKFORM): the symbol
  // readers that read a function or a constructor only where no hook is carried (fnSym, ctorSym,
  // lhsFnHead, eqDefines, eqMirrorOk, lawSym, the kept and free tables, the held-application readers,
  // rawFunctional, anyRootsFree, ovlParIn), the readers that ask for one (hookHead, symGate's ticket,
  // paramWriter), and the sort readers (sortValueless, cycUnhooked, jsonSortDecl; per attribute,
  // hookAttrForm at tokAttrs, bareAttrs, finPlainAttrs and widthAttrs). The head hook in any other
  // form (hook{}(), hook{}(inert{}()), hook{SortS{}}("X"), hook{}("A", "B")) names no hook and is no
  // key of any entry, so it states nothing (ATTRFORM-2; ATTR-UNREAD): the declaration reads as its
  // twin without it, and a reader that asked whether the head was present by name (symHasNamed,
  // attrNamed) read a hook the text does not state. Kept hooked, as before: hook{}("") and a string
  // that names no hook of K's library (foreignHook) are hook's form, so the symbol is hooked though
  // hookOf names no hook of it (K224E-B: an unknown hook adds no sentence, and kore.k reads none of
  // it, so it reads the symbol as no function and no constructor it knows); and two hook attributes
  // in the form that name different hooks. Which hook a name is stays hookOf's and hookIs's question
  // (section 11 of kore-hooks.k), which read the same form. Alternatives (MUTATIONS.toml, one per
  // reader class: hook-form-*-by-name): the head's name in any form, as before.
  rule hookForm(At, N:KoreSymbolId) => hookFormIn(attrsAt(At, N))
  rule hookFormIn(.List) => false
  rule hookFormIn(ListItem(A:KoreApp) L) => hookAttrForm(A) orBool hookFormIn(L)
  rule hookFormIn(ListItem(_) L) => hookFormIn(L) [owise]
  rule hookAttrForm(`kore'App`(H:KoreSymbolId, .KoreSorts, `kore'Patterns`(_:KoreString, .KorePatterns)))
    => H ==K #token("hook", "KoreId")
  rule hookAttrForm(_) => false [owise]
  // plainSen(As): a sentence's attributes give it no reading beyond its pattern: no claim mark
  // (claimForm), no owise{}() and no anywhere{}() in their declared forms, and no priority (marksOf
  // reads each so, and the marks of the empty list are the marks of such a list). Every other
  // attribute states nothing (ATTR-UNREAD), so the sentence is read as its twin without it. The
  // readers of a function equation as a fact (listEquation, namesDvEq, boolEquations: eqn items, t12's
  // \implies(P, \equals(f(..), Q)) form, where owise and priority rank) ask this rather than for a
  // literal .List (the ATTR2 re-review's A2RR-02). A bare equality (listEqualities' \equals rule,
  // kore-step.k), which A2RR-02 read through this test too (c8666's bare equality with owise{}("x")
  // answered a ticket where the text without it answers {}), is no equation axiom: its marks rank
  // nothing (kk:t12-eq-priority-owise), and that rule asks nothing of its attributes.
  // Alternative (MUTATIONS.toml attr-form-plain-sentence-empty-list): the list empty.
  rule plainSen(As) => marksOf(As, marks(nums(.Set, 0, noSpan), false)) ==K marks(nums(.Set, 0, noSpan), false)
  // The overload attribute in its declared form (a8's ruling of 2026-12-15, B1M extended to
  // symbol-overload, blind round 2's D2-01 and D2-03): symbol-overload{}(app, app), no sort parameter
  // and two arguments, each an application, as kk:t407-overload-uncovered [ruling.kore] (2) and
  // kk:t401-inj-ctor-distinct [ruling.kore] (4) write it (symbol-overload{}(Q{}(), P{}())). Another
  // form (symbol-overload{SortT{}}(c{}(), e{}()), one argument or three, a string argument) is an
  // attribute no entry gives a meaning: it states nothing, so the sentence means what it means without
  // it. Every reader of the attribute reads this one predicate: the member set (overloadsIn), the
  // attribute-only family (ovlTopAttrs), the argument check (ovlArgAttrs), the orientation
  // (ovlOrient), and the sentence tests that set an overload axiom aside (equatedOf; ctorEqAx,
  // hookEqAx, gr2Claim and the one-value readers of kore-eval.k), so one sentence is never read as an
  // overload axiom by one reader and as none by another (D2-03's halves). An application argument of
  // another form than C{}() is the form's, and the argument check answers unsupported:overload-arg-form-unread for it
  // (ovlArgForms), as before. Alternative (MUTATIONS.toml attr-form-overload-by-name): the head's name
  // in any form, as before.
  rule [t407-ovl-attr-form]: ovlForm(`kore'App`(N:KoreSymbolId, Ss:KoreSorts, Ps:KorePatterns))
    => N ==K #token("symbol-overload", "KoreId") andBool Ss ==K .KoreSorts andBool ovlTwoApps(Ps)
  rule ovlTwoApps(`kore'Patterns`(`kore'App`(_:KoreSymbolId, _:KoreSorts, _:KorePatterns),
                    `kore'Patterns`(`kore'App`(_:KoreSymbolId, _:KoreSorts, _:KorePatterns), .KorePatterns))) => true
  rule ovlTwoApps(_) => false [owise]
  rule ovlAttrIn(.List) => false
  rule ovlAttrIn(ListItem(A:KoreApp) L) => ovlForm(A) orBool ovlAttrIn(L)
  rule ovlAttrIn(ListItem(_) L) => ovlAttrIn(L) [owise]
  // hasDomainValues in its declared form (a8's ruling of 2026-12-15, B1M extended; blind round 2's
  // D2-02): hasDomainValues{}(), as kk:t440-hookless-token-dv [ruling.kore] (3) keys its sentences ("a
  // sort declaration that carries hasDomainValues{}() and no hook{}()") and kompile writes it. Another
  // form (hasDomainValues{}("x"), hasDomainValues{SortTop{}}()) is an attribute no entry gives a meaning:
  // it states nothing, so the sort is read as the same sort without it. Every reader of the attribute
  // reads these two predicates, one over an attribute and one over a sort's entry in the attribute map:
  // the token-sort test (tokAttrs, kore-mint.k), the bare-sort test (bareAttrs), the plain-sort test
  // (finPlainAttrs), the cycle readers' unhooked test (cycUnhooked) and kore-match.k's no-junk sort
  // test. So a sort is never a token sort by one reader and a bare one by another. The hook test beside
  // each is the hook family's, read as before. Alternative (MUTATIONS.toml
  // attr-form-domain-values-by-name): the head's name in any form, as before.
  rule [t440-dv-attr-form]: dvAttr(A:KoreApp) => A ==K `kore'App`(#token("hasDomainValues", "KoreId"), .KoreSorts, .KorePatterns)
  rule [t440-dv-sort-attr-form]: dvSortAttr(At, N:KoreSymbolId) => symHas(At, N, #token("hasDomainValues", "KoreId"))

  // ---------------------------------------------------------------- 1. a rule's number (t02 (1))
  //
  // priority{}("N"), one argument, a string literal whose string N is one or more of the digits 0
  // to 9 and nothing else, is the number N in decimal: "060" is 60. A sign followed by digits whose
  // integer is non-negative ("+5", "-0") is that integer, by the policy of kk:t409-priority-not-
  // numeral's row ([t409-nonnegative-numeral-as-integer], below). owise{}() is 200; a rule with
  // neither attribute is 50. Marks that state one number give that number: two priority attributes
  // of one number ("40" and "040"), owise{}() with priority{}("200") (kk:t246-owise-prio200-agree).
  // Marks that state two or more numbers leave the axiom's number open among them (t02 (1)); each
  // stated number is a candidate, and the registry's decided defaults choose one (section 2,
  // ruleNum: KDEFAULTS, k-rust-a8's ruling, 2026-11-27).
  //   badNum: a priority attribute of any other form (not digits only nor a sign and digits naming
  //     a non-negative integer, no argument or several, an
  //     argument that is no string literal, sort parameters): kk:t409-priority-not-numeral's point,
  //     which bears where another rewrite axiom stands at the axiom's sort (badBears, section 2).
  //   unreadNum (ticketAttr): the axiom's standing as a rule, which the attributes simplification (a
  //     claim, kk:t217-simp-ens) and anywhere change, each in its declared form (claimForm, anywhere{}();
  //     rule [t02-marks-unread-form]). owise, simplification or anywhere in another form states nothing
  //     and is passed over (a8's ruling of 2026-12-15, B1M; before ATTR2, owise in another form than
  //     owise{}() was unreadNum). (A priority string literal with an escape is decoded since SINGLESA,
  //     rule priority-escape-decoded, and read as its string.)
  //   nums(Ns, K, Sp): Ns the numbers stated, K the number of priority attributes, Sp their span.
  //     Where Ns holds two or more, the axiom is of kk:t410-two-priority-attributes's form, and
  //     owise{}() beside them adds the 200 it states to the candidates (t02 (1): owise{}() states
  //     200 wherever it stands; t424 reason (6)).
  //   withOwise(Ns, Sp): owise{}() beside priority attributes that state the one number n of Ns, n
  //     not 200: kk:t424-rewrite-owise-beside-another-priority's form, whose candidates are n and
  //     200 (t424 reason (2): priority-attribute and priority-owise). Sp is the span of Ns, so n
  //     alone; spanOf (below) joins 200 to it.
  // The span: span(Lo, Hi), the least and the largest of the numbers stated, under numLess, or
  // noSpan where none is stated. It is gathered with the numbers, as the attribute List is read
  // (priorityText, addNum, numOfMarks), so that no rule takes a number out of the Set: the Set
  // serves size, |Set and ==K only. Each Num built has the span of its Set (priorityText: one
  // number, its own span; addNum: the union of two sets, whose least is the lesser of their
  // least, and largest the greater of their largest, joinSpan; numOfMarks: each Set it builds
  // with the span it builds beside it).

  rule unquote(S) => substrString(S, 1, lengthString(S) -Int 1) requires lengthString(S) >=Int 3
  rule unquote(S) => #if lengthString(S) ==Int 2 #then "" #else S #fi requires lengthString(S) <Int 3   // H0b: "\"\"" gives "" with no substrString over an empty range
  rule digitsOnly(S) => S =/=String "" andBool allDigits(S)
  // Every character a decimal digit (true at ""). The scan reads the first character and copies the
  // rest at each character: work quadratic in the length, about 10^7 polls under the work-charged
  // unit for a 20000-digit Int literal, read at each of its reads. Above 64 characters the host
  // counts instead, as fDigits does (decimalChars, kore-hooks.k: each character is one of the ten
  // digits or none, a one-character pattern's occurrences never overlap, so the ten counts sum to
  // the length exactly where every character is a digit). Both give one Bool at every S, so the cut
  // at 64 (below it the scan's few hooks cost less than the ten counts) changes no answer.
  rule allDigits(S) => digitsScan(S) requires lengthString(S) <=Int 64
  rule allDigits(S) => decimalChars(S) requires lengthString(S) >Int 64
  rule digitsScan("") => true
  rule digitsScan(S) => findString("0123456789", substrString(S, 0, 1), 0) >=Int 0
                        andBool digitsScan(substrString(S, 1, lengthString(S)))
    requires S =/=String ""

  // One priority attribute's argument: the number it states, or why it states none.
  rule priorityArg(.KoreSorts, `kore'Patterns`(S:KoreString, .KorePatterns)) => priorityText(unquote(kstring(S)))
  rule priorityArg(_, _) => badNum [owise]
  // An escape (lane SINGLESA; before, unreadNum, unsupported:attr). A KORE string literal denotes
  // the string its escapes write (kore-syntax.md's string literal: "\x35" is the one character 5), so
  // the attribute states what that string states: the text decoded once (decodeLit, section 11, the
  // decoder a \dv's literal is read by) is read as an escape-free text is, by priorityEsc(false, _),
  // never decoded again (a decoded backslash is a character of the string, not an escape). decBad
  // is reachable by no lexed text (the KoreString token admits KORE's escapes only, see strLit); it
  // keeps unreadNum, so that priorityDec stays total.
  rule [priority-escape-decoded]: priorityEsc(true, S) => priorityDec(decodeLit(S))
  rule priorityDec(decOk(T:String)) => priorityEsc(false, T)
  rule priorityDec(decBad) => unreadNum
  rule priorityText(S) => badNum requires S ==String ""   // H0b: tested before findString, not applied at index 0 of an empty text; "" is no digits, as before
  rule priorityEsc(false, S) => nums(SetItem(String2Int(S)), 1, span(String2Int(S), String2Int(S))) requires digitsOnly(S)
  rule priorityText(S) => priorityEsc(findString(S, "\\", 0) >=Int 0, S) requires S =/=String ""
  // kk:t409-priority-not-numeral, row priority-not-a-numeral, policy nonnegative-numeral-else-unstated
  // (native/DEFAULTS.toml): where the argument is a sign followed by digits whose integer is
  // non-negative, the policy picks as-integer, and the attribute states that integer, as the digits
  // alone state it: "+5" and "+05" are 5, "+0", "-0" and "-00" are 0 (t409's [default] reason; the
  // reading as-integer, "an optional sign followed by digits", whose consequence is that "+5" is 5).
  // A priority numbers a place in the order of trying, which starts at 0 (t02 (1)), and such a sign
  // and digits name a place there. The sign is dropped and the digits read by the rule above, so the
  // mark is nums, as "5" or "0" is, wherever it stands: beside owise{}() (withOwise, t424's and
  // t425's form) and beside a second priority attribute (t410's) alike. At every other form that is
  // not digits only ("-1", "", a lone "+", "x1", "+-5") the policy picks unstated: badNum, below, and
  // [t409-unstated] and [t409-unstated-rule] where it bears. The alternatives, taken (MUTATIONS.toml):
  // t409-unstated-taken-signed (every signed form badNum, unstated, the default before
  // rel64) and t409-unstated-taken-minuszero (a "+" form alone read, "-0" unstated).
  rule [t409-nonnegative-numeral-as-integer]: priorityEsc(false, S) => priorityEsc(false, substrString(S, 1, lengthString(S)))
    requires notBool digitsOnly(S) andBool signedNonneg(S)
  rule priorityEsc(false, S) => badNum requires notBool digitsOnly(S) andBool notBool signedNonneg(S)
  // signedNonneg(S): S is "+" followed by one or more digits, or "-" followed by one or more zeros
  // (the only signed digits whose integer is non-negative under a minus). Every operand is total: the
  // length is tested by rule before substrString reads S's first character.
  rule signedNonneg(S) => signedRest(substrString(S, 0, 1), substrString(S, 1, lengthString(S))) requires lengthString(S) >=Int 2
  rule signedNonneg(S) => false requires lengthString(S) <Int 2
  rule signedRest(G, D) => (G ==String "+" andBool digitsOnly(D)) orBool (G ==String "-" andBool zerosOnly(D))
  rule zerosOnly(S) => S =/=String "" andBool allZeros(S)
  // Every character "0" (true at ""). The scan copies the rest at each character, quadratic in the
  // length as allDigits' scan is, so above 64 characters the host counts instead, as at allDigits: a
  // one-character pattern's occurrences never overlap, so S's count of "0" is its length exactly
  // where every character is "0". Both give one Bool at every S, so the cut changes no answer.
  rule allZeros(S) => zerosScan(S) requires lengthString(S) <=Int 64
  rule allZeros(S) => countAllOccurrences(S, "0") ==Int lengthString(S) requires lengthString(S) >Int 64
  rule zerosScan("") => true
  rule zerosScan(S) => substrString(S, 0, 1) ==String "0" andBool zerosScan(substrString(S, 1, lengthString(S)))
    requires S =/=String ""

  // The marks of an attribute list, gathered: the priority numbers, a bad or unread one, owise.
  rule addNum(unreadNum, _) => unreadNum
  rule addNum(badNum, unreadNum) => unreadNum
  rule addNum(badNum, _) => badNum [owise]
  rule addNum(nums(_, _, _), unreadNum) => unreadNum
  rule addNum(nums(_, _, _), badNum) => badNum
  rule addNum(nums(N1, K1, Sp1), nums(N2, K2, Sp2)) => nums(N1 |Set N2, K1 +Int K2, joinSpan(Sp1, Sp2))

  rule marksOf(.List, M) => M
  rule marksOf(ListItem(`kore'App`(F:KoreSymbolId, Ss:KoreSorts, Ps:KorePatterns)) L, marks(N, O))
    => marksOf(L, marks(addNum(N, priorityArg(Ss, Ps)), O))
    requires F ==K #token("priority", "KoreId")
  rule marksOf(ListItem(A:KoreApp) L, marks(N, _)) => marksOf(L, marks(N, true))
    requires A ==K `kore'App`(#token("owise", "KoreId"), .KoreSorts, .KorePatterns)
  // The marks kore.k does not read on a rule, each in its declared form alone (a8's rulings of
  // 2026-12-15, B1M and SIMPFORM; ledger (40)): the claim mark simplification{}() or
  // simplification{}("N") (claimForm), and anywhere{}(). An owise, simplification or anywhere head in
  // another form (owise{}("x"), simplification{SortS{}}(), anywhere{}("note")) states nothing and is
  // passed over, so the axiom's number is its twin's without it (before, each was read by name and
  // answered unreadNum, a ticket where the twin has a value: c11468). Alternative (MUTATIONS.toml
  // attr-form-marks-by-name): the three heads read by name, as before.
  rule [t02-marks-unread-form]: marksOf(ListItem(A:KoreApp) L, marks(_, O)) => marksOf(L, marks(unreadNum, O))
    requires claimForm(A)
             orBool A ==K `kore'App`(#token("anywhere", "KoreId"), .KoreSorts, .KorePatterns)
  rule marksOf(ListItem(_) L, M) => marksOf(L, M) [owise]
  // A number is stated exactly where the span is span(_, _): noSpan is the span of .Set alone, so
  // the rules below tell the two apart by the span, and match no Set.
  rule numOf(As) => numOfMarks(marksOf(As, marks(nums(.Set, 0, noSpan), false)))
  rule numOfMarks(marks(nums(_, _, noSpan), false)) => nums(SetItem(50), 0, span(50, 50))
  rule numOfMarks(marks(nums(_, _, noSpan), true)) => nums(SetItem(200), 0, span(200, 200))
  rule numOfMarks(marks(nums(N, K, span(Lo, Hi)), false)) => nums(N, K, span(Lo, Hi))
  rule numOfMarks(marks(nums(N, K, span(Lo, Hi)), true)) => nums(N, K, span(Lo, Hi)) requires N ==K SetItem(200)
  // owise{}() beside one other number: t424's form, the two candidates kept (resolved in section 2).
  rule numOfMarks(marks(nums(N, _, span(Lo, Hi)), true)) => withOwise(N, span(Lo, Hi))
    requires N =/=K SetItem(200) andBool size(N) <Int 2
  // owise{}() beside two or more numbers: t410's form, owise's 200 a candidate beside them
  // (t424 reason (6) and [ruling.kore], "where they state two or more"). Which of owise's number
  // and the stated numbers holds is kk:t424-rewrite-owise-beside-another-priority's point, so this
  // rule is t424's decided default at this form (row rule-owise-beside-priority, policy
  // least-candidate: "owise beside two or more numbers is the least of them all"), beside t410's,
  // which ruleNum's [t410-priority-default] and eqDecidedNum's [t410-priority-default-equation] take
  // over the joined candidates. The least is a stated number (the pick priority-attribute) where one
  // is below 200, and 200 (priority-owise) where every one is above (k-rust-a8's ruling on KCore's
  // ENDCHECK rerun, 2026-12-05: c6-t424-6-inside and c121-kdprio-owise-above-two record those picks
  // in their [default_end]; the answer carries no reading, so the record is the end's,
  // native/DEFAULTS.toml's t424 row citing this label). The alternatives at this site, taken
  // (MUTATIONS.toml): priority-attribute, 200 no candidate (owise-200-not-a-candidate-beside-two,
  // killed by c121), and priority-owise, 200 the only number (t424-priority-owise-taken-beside,
  // killed by c6). Equation axioms read the same marks (eqNum), so the rule serves them too.
  rule [t424-least-candidate-beside-two]: numOfMarks(marks(nums(N, K, span(Lo, Hi)), true)) => nums(N |Set SetItem(200), K, joinSpan(span(Lo, Hi), span(200, 200)))
    requires N =/=K SetItem(200) andBool size(N) >=Int 2
  rule numOfMarks(marks(badNum, _)) => badNum
  rule numOfMarks(marks(unreadNum, _)) => unreadNum

  // The order of the numbers: rules are tried in increasing numerical order (t02 (1)).
  rule numLess(I, J) => I <Int J

  // The span of a union of two sets of numbers: the lesser of the two least, the greater of the
  // two largest; noSpan, the span of .Set, adds nothing. numLess is a total order, so the lesser
  // and the greater of two numbers are each one of them, whatever the order of the arguments.
  rule joinSpan(noSpan, Sp) => Sp
  rule joinSpan(span(Lo, Hi), noSpan) => span(Lo, Hi)
  rule joinSpan(span(Lo1, Hi1), span(Lo2, Hi2)) => span(lesser(Lo1, Lo2), greater(Hi1, Hi2))
  rule lesser(I, J) => I requires notBool numLess(J, I)
  rule lesser(I, J) => J requires numLess(J, I)
  rule greater(I, J) => I requires notBool numLess(I, J)
  rule greater(I, J) => J requires numLess(I, J)

  // Marks that state two numbers (kk:t410-two-priority-attributes, two priority attributes;
  // kk:t424-rewrite-owise-beside-another-priority, owise{}() beside a priority of another
  // number). The readings of each entry give the axiom one of its candidates, and nothing else
  // (t410 reason (4) and t424 reason (3) rule not-a-rule out). By t02 (1) a sentence whose form is
  // the same under every candidate keeps it; a guard of (1) reads only which axioms of its sort
  // have a smaller number, so the forms differ exactly where the order of two rewrite axioms of
  // the sort differs between the candidates (t410 and t424 [ruling.kore], "Where it bears"): for an
  // axiom of the form whose candidates range from N1 to N2, where another rewrite axiom of its sort
  // has a number q with N1 <= q <= N2 (q = N1 or q = N2 moves a tie to a strict order). Elsewhere,
  // the form alone at its sort or beside numbers outside [N1, N2] only, every sentence keeps the
  // one form all candidates give.
  //
  // Where it bears, the registry decides each entry's point (KDEFAULTS, k-rust-a8's ruling,
  // 2026-11-27): a run with no hypotheses computes the decided default, and an alternative reading
  // is an in-place edit of one rule (MUTATIONS.toml, the "-taken" mutations). The axiom then has
  // one number, the one ruleNum gives it (section 2): t410's priority-smaller, its least stated
  // number, and t424's least-candidate policy, its priority attribute's number below 200 and owise's
  // 200 above. So where an axiom of a form has another axiom's number in its interval the step runs
  // as it does where the forms keep their form (prepareAt), and neither entry's point is an end
  // kore.k reaches.
  //
  // Both entries rule one axiom of a form at a sort, and each decided default is stated of every
  // axiom of its form. Where the interval of one axiom of a form holds a candidate of another such
  // axiom and no single number, each of the two has its default's number, so the order of the two
  // is fixed and no choice is left of whether they vary together (KD-T400). Before KD-T400 that
  // case answered the ticket unsupported:prio-pair (ticketPrioPair, section 10, now retired), as
  // before KDEFAULTS, and the predicates that told it from the rest (ofForm, overlaps, meets,
  // formMeets, orderVaries, numbersFixed, numbered) are removed with it.
  //   candsOf(M): the numbers an axiom may have; one for an axiom whose number is fixed. Only its
  //     size is read.
  //   spanOf(M): the least and the largest of candsOf(M), as Ints (the span above).
  //   leastOf(Sp) and mostOf(Sp): the least and the largest of a span. mostOf is read by no rule
  //     of kore.k as written; the mutations that take a form's largest number (MUTATIONS.toml,
  //     t410-priority-larger-taken and t410-priority-larger-taken-equation-taken) write it.
  // Attributes that state one number twice ("40" and "040") are that number, of no form.
  rule candsOf(nums(N, _, _)) => N
  rule candsOf(withOwise(N, _)) => N |Set SetItem(200)
  // A priority attribute of another form (kk:t409-priority-not-numeral), reached only where the
  // axiom stands alone at the start's sort (badBears): there its guard is \bottom under every
  // candidate and the closure holds its one disjunct (t409 [ruling.kore], "Where it bears"), so the
  // step reads its number against no other and any candidate gives the one run. 50 is one,
  // unread-is-50's: the axiom's one candidate here, and its span below (spanOf), from which
  // ruleList reads the number the step uses.
  rule candsOf(badNum) => SetItem(50)
  rule candsOf(_) => .Set [owise]
  // The span of candsOf(M), case by case: withOwise's adds 200 to its Set's.
  rule spanOf(nums(_, _, Sp)) => Sp
  rule spanOf(withOwise(_, Sp)) => joinSpan(Sp, span(200, 200))
  rule spanOf(badNum) => span(50, 50)
  rule spanOf(_) => noSpan [owise]
  // The least and the largest candidate; 50 where there is none (an unread number, which stops
  // the step before it is read, prepareAt).
  // These replace leastOf, leastFrom and mostOf over the Set of candidates (kore.k before
  // KK-POSTL6): leastOf(SetItem(I) N) and leastFrom chose an element of the Set and kept the
  // least under numLess, and mostOf removed the least until one was left. numLess is a total
  // order on Int, so each gave the minimum (the maximum) of the Set whatever element was chosen
  // first, and 50 for .Set: they were confluent on every Set. The span carries the same minimum
  // and maximum (the span above), and noSpan gives 50 as .Set did, so leastOf and mostOf here
  // give the old answers on every axiom.
  rule leastOf(span(Lo, _)) => Lo
  rule leastOf(noSpan) => 50
  rule mostOf(span(_, Hi)) => Hi
  rule mostOf(noSpan) => 50

  // ---------------------------------------------------------------- 2. the rules at a sort
  //
  // The rules of the step at the start's sort S: the rewrite axioms of sort S (t02 (2): a rule of
  // another sort is no competitor and steps no element of S; every term the step reaches is of
  // sort S).
  //
  // A rewrite axiom whose sort holds a sort variable stands for its instances, and enters the
  // closure instance by instance, at the sort of each (kk:t02-step-successors [ruling], the closure
  // at two sorts: "A rewrite axiom with sort parameters stands for its instances, and enters (1),
  // (2) and (3) instance by instance, at the sort of each"). Its instances at the start's sort T
  // are those at which its sort S is T: the replacements Th of S's sort variables with
  // substSort(Th, S) = T (matchSort, below; at most one, since each variable of S stands at a
  // place of S that T fixes). Where there is none, no instance of the axiom is of sort T, so it is
  // no competitor at T and steps no element of T, as a rule of another sort (t02 (2)). Where there
  // is one, the instance is the axiom's pattern with every sort it writes replaced at once,
  // its variables' and binders' sorts included (expand, section 15, with no alias and no
  // argument: kk:t480-alias-sort-instance's replacement), and that instance is the rule at T.
  // A sort variable of the axiom that S does not hold is not replaced, as at an axiom whose sort
  // holds none (rule t02-sort-same, below); where a rule at T still writes one, prepare answers
  // unsupported("unsupported:sortvar") (rule t02-sort-residual, residSortVarIn, NAMING3). Rule labels:
  // t02-sort-same, t02-sort-instance, t02-sort-no-instance. Before KDCOREA any such axiom in scope,
  // of whatever sort, answered that ticket; from KDCOREA until NAMING3 no rule produced it.


  // matchSort(S, T, Th): the replacement Th of S's sort variables, extended, at which S is T, or
  // noSortMatch. A sort that is a KoreId is a sort variable (kore-syntax.md:145-153). Each rule's
  // conditions are complementary to its siblings', and none reads a Map entry it has not tested.
  rule matchSort(V:KoreId, T:KoreSort, Th) => sortMatch(Th:Map [ V <- T ]) requires notBool V in_keys(Th)
  rule matchSort(V:KoreId, T:KoreSort, Th) => sortBoundAs(Th:Map [ V ] orDefault V, T, Th) requires V in_keys(Th)
  rule sortBoundAs(B:KItem, T:KoreSort, Th) => sortMatch(Th) requires B ==K T
  rule sortBoundAs(B:KItem, T:KoreSort, _)  => noSortMatch    requires B =/=K T
  rule matchSort(`kore'Sort'App`(N:KoreId, Ss:KoreSorts), `kore'Sort'App`(M:KoreId, Ts:KoreSorts), Th)
    => matchSorts(Ss, Ts, Th) requires N ==K M
  rule matchSort(`kore'Sort'App`(N:KoreId, _:KoreSorts), `kore'Sort'App`(M:KoreId, _:KoreSorts), _)
    => noSortMatch requires N =/=K M
  rule matchSort(`kore'Sort'App`(_:KoreId, _:KoreSorts), _:KoreId, _) => noSortMatch
  rule matchSorts(.KoreSorts, .KoreSorts, Th) => sortMatch(Th)
  rule matchSorts(`kore'Sorts`(S:KoreSort, Ss:KoreSorts), `kore'Sorts`(T:KoreSort, Ts:KoreSorts), Th)
    => matchSortsAt(matchSort(S, T, Th), Ss, Ts)
  rule matchSorts(.KoreSorts, `kore'Sorts`(_:KoreSort, _:KoreSorts), _) => noSortMatch
  rule matchSorts(`kore'Sorts`(_:KoreSort, _:KoreSorts), .KoreSorts, _) => noSortMatch
  rule matchSortsAt(sortMatch(Th), Ss:KoreSorts, Ts:KoreSorts) => matchSorts(Ss, Ts, Th)
  rule matchSortsAt(noSortMatch, _, _) => noSortMatch
  rule rulesAt(.List, _) => .List
  rule [t02-sort-same]: rulesAt(ListItem(heldRule(_, S:KoreSort, L:KorePattern, R:KorePattern, As)) Hs, T:KoreSort)
    => ListItem(nrule(numOf(As), L, R)) rulesAt(Hs, T)
    requires S ==K T
  rule [t02-sort-instance]: rulesAt(ListItem(heldRule(_, S:KoreSort, L:KorePattern, R:KorePattern, As)) Hs, T:KoreSort)
    => instRule(matchSort(S, T, .Map), As, L, R) rulesAt(Hs, T)
    requires S =/=K T andBool sortVarsOf(S) =/=K .Set
  rule rulesAt(ListItem(_) Hs, T:KoreSort) => rulesAt(Hs, T) [owise]
  rule instRule(sortMatch(Th), As, L:KorePattern, R:KorePattern)
    => instOut(numOf(As), expand(.Map, .Set, Th, .Map, .Set, L), expand(.Map, .Set, Th, .Map, .Set, R))
  rule [t02-sort-no-instance]: instRule(noSortMatch, _, _, _) => .List
  rule instOut(N:Num, expd(L:KorePattern), expd(R:KorePattern)) => ListItem(nrule(N, L, R))
  rule instOut(_, _, _) => .List [owise]   // no instance built: instStopIn stops the run first

  // Whether the instance of some axiom at T is not built (expand stops: with no alias and no
  // argument, only at a form no rule of section 15 rebuilds). prepare answers unsupported:unbuilt
  // there, the answer of the cases no rule builds, so that no instance is silently left out.
  rule instStopIn(.List, _) => false
  rule instStopIn(ListItem(heldRule(_, S:KoreSort, L:KorePattern, R:KorePattern, _)) Hs, T:KoreSort)
    => instStops(matchSort(S, T, .Map), L, R) orBool instStopIn(Hs, T)
    requires S =/=K T andBool sortVarsOf(S) =/=K .Set
  rule instStopIn(ListItem(_) Hs, T:KoreSort) => instStopIn(Hs, T) [owise]
  rule instStops(noSortMatch, _, _) => false
  rule instStops(sortMatch(Th), L:KorePattern, R:KorePattern)
    => notBool (expBuilt(expand(.Map, .Set, Th, .Map, .Set, L)) andBool expBuilt(expand(.Map, .Set, Th, .Map, .Set, R)))
  rule expBuilt(expd(_)) => true
  rule expBuilt(_) => false [owise]

  // Whether a rule at T still writes a sort variable once its sort is T (NAMING3, review R7A-01).
  // Such a variable is one the axiom's sort does not hold (rule t02-sort-same keeps the axiom as
  // written, t02-sort-instance replaces only its sort's variables), so it stands at an operand. The
  // axiom is a schema: each instance at T replaces that variable by some ground sort, each instance
  // on its own and each axiom's variables on their own (kk:t02-step-successors [ruling], instance by
  // instance; DECISIONS F4). The rule read with the variable kept is not any one of them: its
  // successor holds the variable as one sort, which is a family of terms, and a later step or
  // requires that writes a variable of the same name (NAMING's place names make one axiom's first
  // variable and another's both SortVarBound0) reads two independent instances as one term, and
  // judges them equal by their spelling (sameTerms). Measured: c7840's finals {finish}, where every
  // box state has a priority-50 successor and the end is []. Where finiteRules below cannot
  // enumerate the instances, prepare still answers unsupported:sortvar before taking a step.
  // The test reads the held rules, not rulesAt's instances: a rule at T (its sort T, or T an instance
  // of it) keeps exactly the variables its sides write beyond its sort's, and only a rule whose list
  // holds a variable beyond its sort's can write one, so the sides are walked only there (cost: no
  // kompiled text lists one, and c2422 ran past its bound of polls with every side walked).
  rule residSortVarIn(.List, _) => false
  rule residSortVarIn(ListItem(heldRule(Vs:KoreSortVars, S:KoreSort, L:KorePattern, R:KorePattern, As)) Hs, T:KoreSort)
    => residSortVarAt(varSet(Vs) -Set sortVarsOf(S), heldRule(Vs, S, L, R, As), T) orBool residSortVarIn(Hs, T)
  rule residSortVarIn(ListItem(_) Hs, T:KoreSort) => residSortVarIn(Hs, T) [owise]
  rule residSortVarAt(.Set, _, _) => false
  rule residSortVarAt(_, heldRule(Vs:KoreSortVars, S:KoreSort, L:KorePattern, R:KorePattern, As), T:KoreSort)
    => residSortVarBy(matchSort(S, T, .Map), heldRule(Vs, S, L, R, As)) [owise]
  rule residSortVarBy(sortMatch(_), heldRule(_, S:KoreSort, L:KorePattern, R:KorePattern, _))
    => ((patSortVars(L) |Set patSortVars(R)) -Set sortVarsOf(S)) =/=K .Set
  rule residSortVarBy(_, _) => false [owise]

  // t02 (2), Q71. With only nullary sort declarations, every ground sort is exactly
  // one of those declarations. Enumerate a single operand parameter over that whole
  // signature independently for each rewrite. Substitute once through BOTH sides,
  // including repeated occurrences, and normalize again at the new sorts (NORMREAD).
  // A vacuous binder adds no instances. Select the one USED variable from
  // the validated list, independently of its position (t418, Q71).
  // Keep the rule's priority on every instance. theoryAttrs still sees the original
  // conventions once. If a sort constructor or a failed rebuild prevents a complete
  // enumeration, keep the schema for the residual ticket above.
  rule finiteRules(.List, _, _) => .List
  rule finiteRules(ListItem(heldRule(Vs:KoreSortVars, S:KoreSort, L:KorePattern, R:KorePattern, As)) Hs, So, At)
    => finiteRule(heldRule(Vs, S, L, R, As), Vs, patSortVars(L) |Set patSortVars(R), So, At) finiteRules(Hs, So, At)
    requires Vs =/=K .KoreSortVars andThenBool sortVarsOf(S) ==K .Set
  rule finiteRules(ListItem(H) Hs, So, At) => ListItem(H) finiteRules(Hs, So, At) [owise]
  rule finiteRule(H, `kore'SortVars`(V:KoreId, Vs:KoreSortVars), U, So, At)
    => finiteRule(H, Vs, U, So, At) requires notBool V in U
  rule finiteRule(heldRule(_, S:KoreSort, L:KorePattern, R:KorePattern, As), `kore'SortVars`(V:KoreId, _:KoreSortVars), U, So, At)
    => finiteApart(heldRule(`kore'SortVars`(V, .KoreSortVars), S, L, R, As), So, keysAmong(attrIds(At), So), At)
    requires U ==K SetItem(V)
  rule finiteRule(H, _, _, _, _) => ListItem(H) [owise]
  // The universal closure binds a free variable by its written name AND
  // sort (t418 (3), t839). Grounding must preserve these binders even
  // when two sorts become equal. Name them apart in a single environment
  // across both terms. For other forms keep the residual ticket if the
  // substitution would identify two keys (finiteBuilt).
  rule finiteApart(heldRule(Vs:KoreSortVars, S:KoreSort, L:KorePattern, R:KorePattern, As), So, Ns, At)
    => finiteAt(#if size(freeVars(L, .Set) |Set freeVars(R, .Set)) >Int size(freeNames(L, .Set) |Set freeNames(R, .Set))
                    andThenBool appTerm(L, true) andThenBool appTerm(R, true)
                #then nameApart(heldRule(Vs, S, L, R, As), alphaNames(freeVarList(L, .Set) freeVarList(R, .Set), 0, .Map, .Set))
                #else heldRule(Vs, S, L, R, As) #fi, Ns, At)
    requires size(Ns) ==Int size(So) andBool Ns =/=K .List andBool allNullary(Ns, So)
  rule finiteApart(H, _, _, _) => ListItem(H) [owise]
  rule nameApart(heldRule(Vs:KoreSortVars, S:KoreSort, L:KorePattern, R:KorePattern, As), M)
    => heldRule(Vs, S, alphaApply(.Map, M, L), alphaApply(.Map, M, R), As)
  rule allNullary(.List, _) => true
  rule allNullary(ListItem(N:KoreId) Ns, So) => nullarySort(So:Map [ N ] orDefault N) andBool allNullary(Ns, So)
  rule allNullary(_, _) => false [owise]
  rule nullarySort(srt(.KoreSortVars, _)) => true
  rule nullarySort(_) => false [owise]
  rule finiteAt(_, .List, _) => .List
  rule finiteAt(heldRule(`kore'SortVars`(V:KoreId, .KoreSortVars), S:KoreSort, L:KorePattern, R:KorePattern, As), ListItem(N:KoreId) Ns, At)
    => finiteBuilt(heldRule(`kore'SortVars`(V, .KoreSortVars), S, L, R, As),
                   canonPat(At, V |-> `kore'Sort'App`(N, .KoreSorts), L),
                   canonResult(At, V |-> `kore'Sort'App`(N, .KoreSorts), S, ensSplit(At, topless(R))))
       finiteAt(heldRule(`kore'SortVars`(V, .KoreSortVars), S, L, R, As), Ns, At)
  rule finiteAt(H, ListItem(_) _, _) => ListItem(H) [owise]
  rule finiteBuilt(heldRule(_, S:KoreSort, A:KorePattern, B:KorePattern, As), expd(L:KorePattern), expd(R:KorePattern))
    => ListItem(heldRule(.KoreSortVars, S, L, R, As))
    requires size(freeVars(A, .Set) |Set freeVars(B, .Set)) ==Int size(freeVars(L, .Set) |Set freeVars(R, .Set))
  rule finiteBuilt(H, _, _) => ListItem(H) [owise]
  rule anyNum(.List, _) => false
  rule anyNum(ListItem(nrule(N, _, _)) L, M) => N ==K M orBool anyNum(L, M)
  rule anyNum(ListItem(_) L, M) => anyNum(L, M) [owise]
  // A free set variable of a rewrite axiom that section 2a's reading leaves in place
  // (kk:t411-rewrite-free-set-variable; unsupported:setvar-rhs and unsupported:setvar-lhs, prepareAt).
  rule anySetVar(.List) => false
  rule anySetVar(ListItem(nrule(_, L:KorePattern, R:KorePattern)) Rs)
    => freeSetVar(L, .Set) orBool freeSetVar(R, .Set) orBool anySetVar(Rs)
  rule anySetVar(ListItem(_) Rs) => anySetVar(Rs) [owise]

  // Whether P has a free set variable: an occurrence of a set variable whose name no binder above
  // it binds; B, the names bound around P (as freeVars carries them). This replaces setVarIn over
  // freeVars(L, .Set) |Set freeVars(R, .Set) (kore.k before KK-POSTL6), which chose an element of
  // that Set and asked whether it was a set variable, dropping it where it was not ([owise]):
  // a disjunction over the Set, so every choice of elements gave the same answer, and that answer
  // was whether some free variable of L or of R is a set variable. The walk below is freeVars's
  // walk (the same varAt, the same names bound at each binder, the same subPatterns) asking that
  // question at each variable it would collect, so it gives that answer on every rule.
  rule freeSetVar(P:KorePattern, B) => freeSetVarAt(varAt(P), P, B)
  rule freeSetVarAt(isVar(X:KItem, _), P:KorePattern, B) => isSetVar(P) andBool notBool X in B
  rule freeSetVarAt(bindsVar(X:KItem, _), P:KorePattern, B) => freeSetVarAll(subPatterns(P), B |Set SetItem(X))
  rule freeSetVarAt(notVar, P:KorePattern, B) => freeSetVarAll(subPatterns(P), B)
  rule freeSetVarAll(.List, _) => false
  rule freeSetVarAll(ListItem(P:KorePattern) L, B) => freeSetVar(P, B) orBool freeSetVarAll(L, B)
  rule isSetVar(`kore'SetVar`(_:KoreSetVarId, _:KoreSort)) => true
  rule isSetVar(_) => false [owise]

  // ---------------------------------------------------------------- 2a. set variables in a rule's sides (SETVARSLICE)
  //
  // What a rewrite axiom with a free set variable states (kk:t411-rewrite-free-set-variable).
  // A set variable @X of sort s ranges over the subsets of s's carrier, and a pattern holding it
  // denotes, at each valuation, the set its parts denote there (kore-syntax.md:195-200: \mu and
  // \nu bind set variables, \exists element variables only). An axiom holds at every valuation of
  // its free variables, so \rewrites{S}(L, R) states, at each valuation of @X as of its element
  // variables, that every element of L's set has a successor in R's set. KCore's registry decides
  // the point (parameter rewrite-free-set-variable, default model-condition, labelled rule
  // [t411-model-condition], native/DEFAULTS.toml): the axiom is a rule of the step, and a step is an
  // instance of a rule at some valuation, set variables included. So the step such an axiom gives
  // from an element e is to the elements of R's set at a valuation whose L holds e, and the
  // axiom's guard against a rule of a larger number (t02 (2)) is the union of L's sets over the
  // valuations.
  //
  // The form read: the set variable only passes beside the left side. L is \and{S}(P, @X), with no
  // free set variable in P or in R. R's set is then one set at every valuation of @X. L's set at
  // @X = V is P's set met with V, and the union over every V is P's set itself: each element e of
  // P's set is in the meet at V = {e} (or at V the whole carrier), and the meet is never more than
  // P's. So the axiom requires exactly what \rewrites{S}(P, R) requires (every element of P's set
  // has a successor in R's), the steps model-condition admits are exactly that axiom's instances
  // (from e in P's set, at some valuation, to an element of R's set), and its guard is P's set. The
  // axiom is read as the rule \and{S}(P, \top{S}()) => R, which side reads as P => R; the element
  // variables are untouched, so the equivalence holds at each of their valuations too.
  //
  // The form read in the right side (lane RESID, rule [t411-model-condition-rhs]): R is
  // \and{S}(Q, @X), and neither Q nor L holds a free set variable. Every rewrite axiom enters the
  // theory restricted by \ceil of its right side (kk:t02-step-successors [ruling.kore] (3)), so at
  // @X = V the axiom is \and(L, \not(A_p), \ceil(\and(Q, V))) => \and(Q, V), where Q's set is one
  // set at every V and \and is intersection. At a V that holds no element of Q's set the left
  // side is empty and the instance asks nothing. At V = {q}, q in Q's set, it requires every
  // element of L's restricted set to have a successor in {q}: so each such element steps to every
  // element of Q's set. Every instance's right side lies within Q's set, and its left side within
  // \and(L, \not(A_p), \ceil(Q)) (the union over V, reached at V = Q's set), so model-condition
  // admits no other step, and the guard against a rule of a larger number is that union. The
  // steps the axiom requires and admits are therefore exactly: from each element of
  // \and(L, \not(A_p), \ceil(Q)) to every element of Q's set. The rule L => Q, restricted alike,
  // requires from each such element a successor in Q's set and admits any element of it, and its
  // guard is the same union. Where Q's set has at most one element the two state the same steps.
  // A single successor pattern may still denote several elements (c9200).
  // Check the count at each valuation before erasing @X. Otherwise keep
  // the original rule for setImage, never the choice of one edge in t423 (7).
  //
  // Every other place of a free set variable is not read, and the rule answers a narrower ticket
  // (setVarTicket, before t409's classes and the forms gate):
  //   - in the right side otherwise, unsupported:setvar-rhs (t411's own text, a(@X) => b(@X)). R's set then
  //     varies with the valuation: every valuation's instance is required (at @X = {n}, a(n) steps
  //     into b(n)), and the closure also admits an instance at a larger valuation (a(n) to b(m), at
  //     {n, m}), so the step is not fixed by the text. At a valuation where R's set is empty the
  //     axiom's left side is empty too, since every rewrite axiom enters restricted by \ceil(R)
  //     (kk:t02-step-successors [ruling.kore] (3)), so that instance asks nothing. The successors
  //     are not computed.
  //   - in the left side, where every free occurrence is reached from L's root through symbol
  //     applications and \and alone (a(@X) => b, c(@X, @X) => b, \and(c(@X), @Y) => b; KDALSET,
  //     rule [t411-model-condition-positive]): R is free of set variables, so its set is one set at
  //     every valuation of them, and the axiom requires, and model-condition admits, a step from e
  //     to R's set exactly where e is in L's set at some valuation. An application to sets denotes
  //     the union of its applications to one element of each (pointwise extension), and \and is
  //     intersection, which distributes over unions; so L's set at @X = V is the union, over every
  //     choice of one element of V at each occurrence, of L with those elements in place, each
  //     occurrence choosing apart from the others (c(@X, @X) holds c(a, b) at {a, b}; kk:t129's
  //     reason (2) reads a set variable named twice so). At V = {} it is empty. The union over
  //     every V is then L with each occurrence an element variable of its own, free and fresh, over
  //     every valuation of them: the rule L' => R, which the matcher reads as any rule. The renaming
  //     is a rule's only (setVarRules, in prepare): match is shared with the equations, where a
  //     set variable is read otherwise. The fresh names are none of the element variable names L
  //     or R writes, free or bound (occName, freeIndex).
  //   - in the left side, where every free occurrence is the operand of a \not reached from L's
  //     root through \and alone, and R holds none (\and(a, \not(@X)) => b; lane SINGLESA4, rule
  //     [t411-model-condition-negative]): \not is complement in the carrier and \and intersection,
  //     so L's set at @X = V shrinks as V grows (each \not(@X) denotes the carrier less V, and
  //     intersection is monotone in each operand). Its union over every V is therefore its set at
  //     V = {}, where every such \not(@X) denotes the whole carrier, \top. R's set is one set at every
  //     valuation. So the axiom requires (at V = {}) and model-condition admits (at any V, from L's
  //     set there, within L's set at {}) exactly the steps of L' => R, L' being L with each \not(@X)
  //     as \top{S}() (negTop); \and(P, \top) is P's set, as side reads it. Two set variables, or one
  //     named twice, change nothing: every occurrence is under its own \not, and the union is at the
  //     valuation giving each the empty set. The element variables are untouched.
  //   - in the left side otherwise, unsupported:setvar-lhs: a \not under an application, \not(\not(@X)), an
  //     occurrence both bare and under \not, \implies, \or, a binder or any other construct. There L
  //     is not monotone in one direction by applications and intersections alone, and the union over
  //     the valuations is not read here.
  rule setVarRules(_, .List) => .List
  rule setVarRules(Cx, ListItem(Q:NRule) Rs) => countedRule(Cx, Q) setVarRules(Cx, Rs)
  rule setVarRules(Cx, ListItem(X) Rs) => ListItem(X) setVarRules(Cx, Rs) [owise]
  rule countedRule(Cx, nrule(N:Num, L:KorePattern, \and { S:KoreSort } ( `kore'Patterns`(Q:KorePattern, `kore'Patterns`(V:KorePattern, .KorePatterns)) )))
    => ListItem(nrule(N, L, \and { S } ( `kore'Patterns`(Q, `kore'Patterns`(V, .KorePatterns)) )))
    requires isSetVar(V) andThenBool notBool rawSingle(Cx, Q)
  rule countedRule(_, R:NRule) => setVarRule(R) [owise]
  // The default model-condition at the form read: the axiom is a rule of the step, its left side
  // P's set, the union over its set variable's valuations.
  // The last conjunct below restates the first: where isSetVar(V) holds, freeSetVar of the left
  // side \and{S}(P, V) is true on every term (varAt of an \and is notVar, so it is freeSetVar of P
  // or of V, and of V it is isSetVar(V) with V's name outside the empty Set), so no result moves.
  // It is the negation of [t411-model-condition-rhs]'s notBool freeSetVar(L, .Set) at this left
  // side, so the pair of the two rules (a left side \and(P, @X) beside a right side \and(Q, @Y),
  // each side holding the set variable the other rule's guard excludes) meets complementary
  // literals and is refuted as written (lane CRITFIX).
  rule [t411-model-condition]: setVarRule(nrule(N:Num, \and { S:KoreSort } ( `kore'Patterns`(P:KorePattern, `kore'Patterns`(V:KorePattern, .KorePatterns)) ), R:KorePattern))
    => ListItem(nrule(N, \and { S } ( `kore'Patterns`(P, `kore'Patterns`(\top { S } ( ), .KorePatterns)) ), R))
    requires isSetVar(V) andBool notBool freeSetVar(P, .Set) andBool notBool freeSetVar(R, .Set)
             andBool freeSetVar(\and { S } ( `kore'Patterns`(P, `kore'Patterns`(V, .KorePatterns)) ), .Set)
  // The default model-condition where every free occurrence in L is under symbols and \and alone
  // and R holds none: each occurrence an element variable of its own (the comment above). The form
  // the rule above reads is left to it (besideOnly), which reads it as \and(P, \top), the same set.
  rule [t411-model-condition-positive]: setVarRule(nrule(N:Num, L:KorePattern, R:KorePattern))
    => ListItem(nrule(N, renOf(occRen(elemNames(L) |Set elemNames(R), L, 0)), R))
    requires freeSetVar(L, .Set) andBool notBool freeSetVar(R, .Set) andBool posOnly(L)
             andBool notBool besideOnly(L, R)
  // The default model-condition where every free occurrence in L is the operand of a \not reached
  // from L's root through \and alone, and R holds none (lane SINGLESA4): L at the empty valuation,
  // each \not(@X) as \top (the comment above, "under \not"; negOnly, negTop).
  rule [t411-model-condition-negative]: setVarRule(nrule(N:Num, L:KorePattern, R:KorePattern))
    => ListItem(nrule(N, negTop(L), R))
    requires freeSetVar(L, .Set) andBool notBool freeSetVar(R, .Set) andBool negOnly(L)
             andBool notBool posOnly(L) andBool notBool besideOnly(L, R)
  // The default model-condition where the set variable only passes beside the right side, and L
  // holds none (lane RESID; the comment above, "the form read in the right side"): the rule L => Q.
  rule [t411-model-condition-rhs]: setVarRule(nrule(N:Num, L:KorePattern, \and { _:KoreSort } ( `kore'Patterns`(Q:KorePattern, `kore'Patterns`(V:KorePattern, .KorePatterns)) )))
    => ListItem(nrule(N, L, Q))
    requires isSetVar(V) andBool notBool freeSetVar(Q, .Set) andBool notBool freeSetVar(L, .Set)
  rule setVarRule(Q:NRule) => ListItem(Q) [owise]

  // ---------------------------------------------------------------- 2b. a right side's variable its left side lacks (N3S2)
  //
  // What a rewrite axiom states where its right side holds a free element variable Y that its left
  // side does not (kk:t839-rewrite-right-only-variable, settled). An axiom holds at every valuation
  // of its free variables (introduction-to-matching-logic.tex:767-768; kk:t750-element-variable
  // (3)), and at a valuation with Y = e the right side denotes its set there. So \rewrites{S}(L, R)
  // states, of every element of L's set, a successor in R's set at Y = e, for every element e of
  // Y's sort T. Where the text writes a no-junk sentence at T whose disjuncts are nullary symbols
  // of T, c1 .. cn, and \bottom{T}() (axiom{} \or{T}(c1, .., cn[, \bottom{T}()])), every element
  // of T's carrier is in some ci's set. Where each ci denotes one element, ei, the carrier is
  // exactly {e1, .., en} (each ei is in it; nothing else is), and the axiom states, of every
  // element of L's set, a successor in R's set at Y = ei, for each i: the n axioms L => R[ci/Y],
  // each of which states a successor in R[ci/Y]'s set, R's set at Y = ei. So the axiom is read as
  // those n rules (rhsOnlyRules, in prepare), with the axiom's number each, and the step takes
  // them as it takes any rule. Each ci's one value is no premise of this reading: the step asks
  // for the one value of every result it reaches (section "the step", above), so a ci of no stated
  // one value stops the run there as at any rule's result. The reading stands where it is
  // admitted:
  //   - Y's sort has no sort variable, and a sentence of the theory of the form above is at that
  //     sort (rhsGens: the ci of every such sentence, a claim being none; any one of them reaches
  //     the whole carrier, and each other ci, one element of it, is still in it);
  //   - every instance has no free variable its left side lacks: Y stands where subst reaches it,
  //     under applications only;
  //   - the axiom's number is one decided number (plainNum): the n rules then share it, so where
  //     t409's, t410's and t424's checks read another axiom's number, each instance's is the
  //     axiom's, and their truth is that of the one axiom. The checks count axioms only through
  //     badBears' size(Rs) >= 2, which holds of the instances where it held of the axiom beside
  //     another (n >= 1, rhsGens never giving the empty list), and which reads only a badNum
  //     rule's presence, which plainNum excludes from the instances.
  // Elsewhere the axiom is kept as written, and the gate answers unsupported:unbound-var (varsGate).
  //
  // A right side \exists{S}(X, B) whose variable X is not free in B denotes B's set at every
  // valuation: \exists is the union over the elements of X's sort of B's set at each, B's set does
  // not vary with X, and every carrier has an element (introduction-to-matching-logic.tex:722-730;
  // kk:t312-eq-exists-unconfined (3) at an equation's right side). So the rule is read with B for
  // its right side (rule t839-rhs-exists-unconfined; exUnconf), before its right-only variables are
  // read; an \exists whose variable B holds is kept, the gate's CONNECTIVE ticket (kk:t120-rule-rhs-exists).
  rule rhsOnlyRules(_, _, .List) => .List
  rule rhsOnlyRules(St, Sy, ListItem(Q:NRule) Rs) => rhsOnlyRule(St, Sy, Q) rhsOnlyRules(St, Sy, Rs)
  rule rhsOnlyRules(St, Sy, ListItem(X) Rs) => ListItem(X) rhsOnlyRules(St, Sy, Rs) [owise]
  rule rhsOnlyRule(St, Sy, nrule(M:Num, L:KorePattern, R:KorePattern))
    => rhsInsts(St, Sy, M, L, exUnconf(side(R)), rhsVarsIn(freeVars(side(L), .Set), exUnconf(side(R)), .List), nrule(M, L, R))
  // The right side's element variables its left side lacks, in the order the right side writes
  // them, each once, where they stand under applications alone (the places subst reaches); one
  // under another construct is left to the instances' test, rhsInstsBy, or, where it is the only
  // one, to the gate.
  rule rhsVarsIn(B:Set, `kore'ElemVar`(X:KoreId, T:KoreSort), Acc) => Acc
    requires `kore'ElemVar`(X, T) in B orBool `kore'ElemVar`(X, T) in Acc
  rule rhsVarsIn(B:Set, `kore'ElemVar`(X:KoreId, T:KoreSort), Acc) => Acc ListItem(`kore'ElemVar`(X, T))
    requires notBool (`kore'ElemVar`(X, T) in B orBool `kore'ElemVar`(X, T) in Acc)
  rule rhsVarsIn(B:Set, `kore'App`(_:KoreSymbolId, _:KoreSorts, Ps:KorePatterns), Acc) => rhsVarsAll(B, Ps, Acc)
  rule rhsVarsIn(_, _, Acc) => Acc [owise]
  rule rhsVarsAll(_, .KorePatterns, Acc) => Acc
  rule rhsVarsAll(B:Set, `kore'Patterns`(P:KorePattern, Ps:KorePatterns), Acc) => rhsVarsAll(B, Ps, rhsVarsIn(B, P, Acc))
  rule [t839-rhs-exists-unconfined]: exUnconf(\exists { _:KoreSort } ( `kore'ElemVar`(X:KoreId, S:KoreSort) , B:KorePattern )) => exUnconf(B)
    requires notBool `kore'ElemVar`(X, S) in freeVars(B, .Set)
  rule exUnconf(P:KorePattern) => P [owise]
  // No right-only variable: the axiom as written, or with the unconfined \exists read.
  rule rhsInsts(_, _, _, _, R1:KorePattern, .List, nrule(M:Num, L:KorePattern, R:KorePattern))
    => #if R1 ==K side(R) #then ListItem(nrule(M, L, R)) #else ListItem(nrule(M, L, R1)) #fi
  rule [t839-right-only-universal]: rhsInsts(St, Sy, M:Num, L:KorePattern, R1:KorePattern, Vs:List, Q:NRule)
    => rhsInstsBy(rhsVals(St, Sy, Vs, ListItem(.Map)), M, L, R1, Q, .List)
    requires Vs =/=K .List andBool plainNum(M)
  rule rhsInsts(_, _, _, _, _, _, Q:NRule) => ListItem(Q) [owise]
  rule plainNum(nums(N:Set, _, span(Lo:Int, Hi:Int))) => size(N) ==Int 1 andBool Lo ==Int Hi
  rule plainNum(_) => false [owise]
  // One valuation per choice of a generator for each right-only variable; none where a variable
  // has no generators (rhsGens gives .List), and the axiom is then kept as written.
  rule rhsVals(_, _, .List, Ths) => Ths
  rule rhsVals(St, Sy, ListItem(Y:KorePattern) Vs, Ths) => rhsVals(St, Sy, Vs, rhsValsExt(Ths, Y, rhsGens(St, Sy, Y)))
  rule rhsVals(_, _, _, _) => .List [owise]
  rule rhsValsExt(.List, _, _) => .List
  rule rhsValsExt(ListItem(Th:Map) Ths, Y:KorePattern, Gs) => rhsValsOne(Th, Y, Gs) rhsValsExt(Ths, Y, Gs)
  rule rhsValsExt(ListItem(_) Ths, Y:KorePattern, Gs) => rhsValsExt(Ths, Y, Gs) [owise]
  rule rhsValsOne(_, _, .List) => .List
  rule rhsValsOne(Th, Y:KorePattern, ListItem(G) Gs) => ListItem(Th [ Y <- G ]) rhsValsOne(Th, Y, Gs)
  // The instances, each with no free variable its left side lacks; else the axiom as written.
  rule rhsInstsBy(.List, _, _, _, Q:NRule, .List) => ListItem(Q)
  rule rhsInstsBy(.List, _, _, _, _, Is) => Is requires Is =/=K .List
  rule rhsInstsBy(ListItem(Th:Map) Ths, M:Num, L:KorePattern, R1:KorePattern, Q:NRule, Is)
    => rhsInstsBy(Ths, M, L, R1, Q, Is ListItem(nrule(M, L, subst(Th, R1))))
    requires freeVars(subst(Th, R1), .Set) <=Set freeVars(side(L), .Set)
  rule rhsInstsBy(_, _, _, _, Q:NRule, _) => ListItem(Q) [owise]
  // Y's generators: the nullary symbols of every no-junk sentence of the theory at Y's sort whose
  // every disjunct, the \or flattened, is one of them or \bottom, each symbol once; .List where
  // none is (READORD). The theory is a set of sentences, so the reading is the same in every
  // order of the text: each such sentence states that T's carrier lies within its ci's sets, and
  // where each ci is one element (which the step asks of every result) one sentence's ci already
  // reach every element, while every other sentence's ci is an element too, so the instances at
  // all of them state only successors the axiom states, and none is missed. A sentence carrying
  // simplification{}() is a claim and no sentence of the theory (senInTheory): it says nothing of
  // T's carrier, and taking its disjuncts would drop elements the theory keeps.
  // Since any one such sentence reaches the whole carrier, the sentences whose every ci has a
  // written one-value sentence of the theory (rhsOneVals; \exists V. V = ci in either orientation,
  // svConstOf) are read first, their ci together: the step then reaches no ci without a value. Only
  // where no sentence is so are all of them read. Which sentences are so is a property of each, not
  // of their order (L3-06: \or(a, b) beside \or(a, b, c), c of no stated value, reads a and b in
  // either order).
  rule rhsGens(St, Sy, `kore'ElemVar`(_:KoreId, T:KoreSort))
    => #if rhsGensIn(St, St, Sy, T, true) =/=K .List #then rhsGensIn(St, St, Sy, T, true) #else rhsGensIn(St, St, Sy, T, false) #fi
    requires sortVarsOf(T) ==K .Set
  rule rhsGens(_, _, _) => .List [owise]
  rule rhsGensIn(.List, _, _, _, _) => .List
  rule rhsGensIn(ListItem(stated(.KoreSortVars, \or { T2:KoreSort } ( Ps:KorePatterns ), As)) St, All, Sy, T:KoreSort, One:Bool)
    => rhsGensOr(#if rhsAllConsts(Sy, T, cbDisjs(Ps)) andBool (notBool One orBool rhsOneVals(All, rhsConstList(cbDisjs(Ps))))
                 #then rhsConstList(cbDisjs(Ps)) #else .List #fi, rhsGensIn(St, All, Sy, T, One))
    requires T2 ==K T andBool senInTheory(As)
  rule rhsGensIn(ListItem(_) St, All, Sy, T:KoreSort, One:Bool) => rhsGensIn(St, All, Sy, T, One) [owise]
  rule rhsOneVals(_, .List) => true
  rule rhsOneVals(St, ListItem(`kore'App`(F:KoreSymbolId, _:KoreSorts, _:KorePatterns)) Cs) => rhsOneValIn(St, F) andBool rhsOneVals(St, Cs)
  rule rhsOneVals(_, _) => false [owise]
  rule rhsOneValIn(.List, _) => false
  rule rhsOneValIn(ListItem(stated(_, P:KorePattern, As)) St, F:KoreSymbolId) => (senInTheory(As) andBool F in svConstOf(P)) orBool rhsOneValIn(St, F)
  rule rhsOneValIn(ListItem(_) St, F:KoreSymbolId) => rhsOneValIn(St, F) [owise]
  // the union of two generator lists, each symbol once, the first's order kept
  rule rhsGensOr(.List, Hs) => Hs
  rule rhsGensOr(ListItem(G) Gs, Hs) => ListItem(G) rhsGensOr(Gs, Hs) requires notBool G in Hs
  rule rhsGensOr(ListItem(_) Gs, Hs) => rhsGensOr(Gs, Hs) [owise]
  rule rhsAllConsts(_, _, .List) => true
  rule rhsAllConsts(Sy, T:KoreSort, ListItem(\bottom { T2:KoreSort } ( )) Ds) => T2 ==K T andBool rhsAllConsts(Sy, T, Ds)
  rule rhsAllConsts(Sy, T:KoreSort, ListItem(`kore'App`(F:KoreSymbolId, .KoreSorts, .KorePatterns)) Ds)
    => rhsConstAt(Sy:Map [ F ] orDefault F, T) andBool rhsAllConsts(Sy, T, Ds)
  rule rhsAllConsts(_, _, _) => false [owise]
  rule rhsConstList(.List) => .List
  rule rhsConstList(ListItem(`kore'App`(F:KoreSymbolId, .KoreSorts, .KorePatterns)) Ds) => ListItem(`kore'App`(F, .KoreSorts, .KorePatterns)) rhsConstList(Ds)
  rule rhsConstList(ListItem(_) Ds) => rhsConstList(Ds) [owise]
  rule rhsConstAt(sym(.KoreSortVars, .KoreSorts, R:KoreSort, _), T:KoreSort) => R ==K T
  rule rhsConstAt(_, _) => false [owise]

  // Every free set variable of P is the operand of a \not reached from P's root through \and alone
  // (a bare occurrence, one under an application or under any other construct is not).
  rule negOnly(\not { _:KoreSort } ( `kore'SetVar`(_:KoreSetVarId, _:KoreSort) )) => true
  rule negOnly(\and { _:KoreSort } ( Ps:KorePatterns )) => negOnlyAll(Ps)
  rule negOnly(P:KorePattern) => notBool freeSetVar(P, .Set) [owise]
  rule negOnlyAll(.KorePatterns) => true
  rule negOnlyAll(`kore'Patterns`(P:KorePattern, Ps:KorePatterns)) => negOnly(P) andBool negOnlyAll(Ps)
  // P with each \not{S}(@X) that negOnly reaches as \top{S}().
  rule negTop(\not { S:KoreSort } ( `kore'SetVar`(_:KoreSetVarId, _:KoreSort) )) => \top { S } ( )
  rule negTop(\and { S:KoreSort } ( Ps:KorePatterns )) => \and { S } ( negTopAll(Ps) )
  rule negTop(P:KorePattern) => P [owise]
  rule negTopAll(.KorePatterns) => .KorePatterns
  rule negTopAll(`kore'Patterns`(P:KorePattern, Ps:KorePatterns)) => `kore'Patterns`(negTop(P), negTopAll(Ps))
  rule besideOnly(\and { _:KoreSort } ( `kore'Patterns`(P:KorePattern, `kore'Patterns`(V:KorePattern, .KorePatterns)) ), R:KorePattern)
    => isSetVar(V) andBool notBool freeSetVar(P, .Set) andBool notBool freeSetVar(R, .Set)
  rule besideOnly(_, _) => false [owise]
  // Every free set variable of P is reached from P's root through applications and \and alone.
  rule posOnly(`kore'SetVar`(_:KoreSetVarId, _:KoreSort)) => true
  rule posOnly(`kore'App`(_:KoreSymbolId, _:KoreSorts, Ps:KorePatterns)) => posOnlyAll(Ps)
  rule posOnly(\and { _:KoreSort } ( Ps:KorePatterns )) => posOnlyAll(Ps)
  rule posOnly(P:KorePattern) => notBool freeSetVar(P, .Set) [owise]
  rule posOnlyAll(.KorePatterns) => true
  rule posOnlyAll(`kore'Patterns`(P:KorePattern, Ps:KorePatterns)) => posOnly(P) andBool posOnlyAll(Ps)

  // The element variable names a pattern writes, free or bound, as Strings.
  rule elemNames(`kore'ElemVar`(X:KoreId, _:KoreSort)) => SetItem(idString(X))
  rule elemNames(\exists { _:KoreSort } ( `kore'ElemVar`(X:KoreId, _:KoreSort) , P:KorePattern )) => SetItem(idString(X)) |Set elemNames(P)
  rule elemNames(\forall { _:KoreSort } ( `kore'ElemVar`(X:KoreId, _:KoreSort) , P:KorePattern )) => SetItem(idString(X)) |Set elemNames(P)
  rule elemNames(P:KorePattern) => elemNamesAll(subPatterns(P)) [owise]
  rule elemNamesAll(.List) => .Set
  rule elemNamesAll(ListItem(P:KorePattern) L) => elemNames(P) |Set elemNamesAll(L)
  rule elemNamesAll(ListItem(_) L) => elemNamesAll(L) [owise]

  // Each occurrence its own fresh element variable, of the set variable's sort: occName(I) for
  // the least I from the counter whose name the rule does not write (U), then the counter past it.
  // A walk under applications and \and only, where posOnly holds, so every set variable it meets
  // is free.
  rule occName(I) => "VarSetOcc" +String Int2String(I)
  rule freeIndex(U, I) => freeIndex(U, I +Int 1) requires occName(I) in U
  rule freeIndex(U, I) => I requires notBool occName(I) in U
  rule occRen(U, `kore'SetVar`(_:KoreSetVarId, S:KoreSort), I)
    => renP(`kore'ElemVar`(koreIdOf(occName(freeIndex(U, I))), S), freeIndex(U, I) +Int 1)
  rule occRen(U, `kore'App`(F:KoreSymbolId, Ss:KoreSorts, Ps:KorePatterns), I) => appRen(F, Ss, occRenAll(U, Ps, I))
  rule occRen(U, \and { S:KoreSort } ( Ps:KorePatterns ), I) => andRen(S, occRenAll(U, Ps, I))
  rule occRen(_, P:KorePattern, I) => renP(P, I) [owise]
  rule appRen(F:KoreSymbolId, Ss:KoreSorts, renPs(Qs:KorePatterns, J:Int)) => renP(`kore'App`(F, Ss, Qs), J)
  rule andRen(S:KoreSort, renPs(Qs:KorePatterns, J:Int)) => renP(\and { S } ( Qs ), J)
  rule occRenAll(_, .KorePatterns, I) => renPs(.KorePatterns, I)
  rule occRenAll(U, `kore'Patterns`(P:KorePattern, Ps:KorePatterns), I) => consRen(occRen(U, P, I), U, Ps)
  rule consRen(renP(Q:KorePattern, J:Int), U, Ps:KorePatterns) => consRenTail(Q, occRenAll(U, Ps, J))
  rule consRenTail(Q:KorePattern, renPs(Qs:KorePatterns, J:Int)) => renPs(`kore'Patterns`(Q, Qs), J)
  rule renOf(renP(Q:KorePattern, _)) => Q

  // The ticket of a free set variable left in place: a right side's first, as t411's form.
  rule anySetVarRhs(.List) => false
  rule anySetVarRhs(ListItem(nrule(_, _, R:KorePattern)) Rs) => freeSetVar(R, .Set) orBool anySetVarRhs(Rs)
  rule anySetVarRhs(ListItem(_) Rs) => anySetVarRhs(Rs) [owise]
  rule setVarTicket(Rs) => ticketSetVarRhs() requires anySetVarRhs(Rs)
  rule setVarTicket(Rs) => ticketSetVarLhs() requires notBool anySetVarRhs(Rs)

  // t411's own form, where kk:t423-unstated-fact-conditional-end (7)'s pair is shown (lane
  // SINGLESA4; native/controls/c402-setvar-rhs-both-sides). Under the decided model-condition
  // (parameter rewrite-free-set-variable) the axiom r = f(@X) => g(@X) holds at every valuation V
  // (every element of f(V) has a successor in g(V)), and every step is an instance of it at some V.
  // svPair reads that form where nothing else in the text can bear: r is the text's one rewrite
  // axiom; f and g are distinct unary symbols of one sort S, the argument's sort too, with no
  // attribute and no hook; S is a declared sort with no parameter and no hook, and no symbol carries
  // constructor{}() at S (svNoCtorAt, below; DEEPREVIEW K126); every stated sentence
  // is the one-value axiom \exists(V, \equals(V, c)) of a constant; and the start is f(c) for a
  // constant c of S with such an axiom, no attribute and no hook. Then two models alike in every
  // symbol differ in the finals: a carrier of S holding c's element z, an element y apart from it,
  // and p1, p2, q1, q2 apart from each other and from those; f(z) = p1, f(x) = p2 elsewhere,
  // g(z) = q1, g(x) = q2 elsewhere, the other symbols each one element (every one-value axiom holds,
  // under either reading of kk:t400-ctor-functional, since every symbol denotes one element). r
  // requires p1 -> q1 (V holding z) and p2 -> q2 (V holding another element) and admits p1 -> q2 (at
  // {z, y}); one model takes the two required steps alone, the other adds p1 -> q2; no other step is
  // an instance of r, so q1 and q2 are final in both. The start denotes {p1}, and the finals are
  // {q1} in the one and {q1, q2} in the other, while every pattern without \next, \rewrites or \mu
  // denotes one set in both: no held term and no conditioned list denotes both (the end-form order,
  // k-rust-a8 on c51/c30/c32), and the end is undetermined (../SCHEMA.md 2.3). Every other free set
  // variable left in place keeps its ticket.
  rule [t411-rhs-undetermined]: setVarEnd(So, Sy, At, St, Hs, Rs, P) => undetermined(heldEntry())
    requires svPair(So, Sy, At, St, Hs, Rs, P)
  rule setVarEnd(So, Sy, At, St, Hs, Rs, P) => svImage(Sy, At, Rs, P)
    requires notBool svPair(So, Sy, At, St, Hs, Rs, P)
  // t411 model-condition on a two-element result sort (t405, Q70).
  // At this sort the sole rule is F(@X) => G(@X), with the same variable on both sides.
  // t400 gives one value to C and to each application of F and G, so F(C) starts in the image of F.
  // If F is onto, every element steps by a singleton instance. Otherwise F is constant,
  // so those same instances reach every G(x) from F(C). Closure allows only G's values,
  // and precisely those outside F's image are final. The input sort need not be Boolean.
  rule svImage(Sy, At,
         ListItem(nrule(_, `kore'App`(F:KoreSymbolId, .KoreSorts, `kore'Patterns`(`kore'SetVar`(X:KoreSetVarId, D:KoreSort), .KorePatterns)),
                           `kore'App`(G:KoreSymbolId, .KoreSorts, `kore'Patterns`(`kore'SetVar`(Y:KoreSetVarId, T:KoreSort), .KorePatterns)))),
         `kore'App`(H:KoreSymbolId, .KoreSorts, `kore'Patterns`(`kore'App`(C:KoreSymbolId, .KoreSorts, .KorePatterns), .KorePatterns)))
    => svRange(At, Sy:Map [ F ] orDefault F, F, G, D, unsupported(ticketSetVarRhs()))
    requires F ==K H andBool X ==K Y andBool D ==K T
      andBool oneValueStated(false, Sy, At, F) andBool oneValueStated(false, Sy, At, G)
      andBool oneValueStated(false, Sy, At, C)
  rule svImage(_, _, Rs, _) => unsupported(setVarTicket(Rs)) [owise]
  rule svRange(At, sym(.KoreSortVars, `kore'Sorts`(T:KoreSort, .KoreSorts), S:KoreSort, _:Bool), F:KoreSymbolId, G:KoreSymbolId, D:KoreSort, _)
    => done(SetItem(\exists { S } ( `kore'ElemVar`(#token("VarAlpha0", "KoreId"), D) ,
         \and { S } ( `kore'Patterns`(svAt(G, #token("VarAlpha0", "KoreId"), D),
           `kore'Patterns`(\not { S } ( \exists { S } ( `kore'ElemVar`(#token("VarAlpha1", "KoreId"), D) ,
             svAt(F, #token("VarAlpha1", "KoreId"), D) ) ), .KorePatterns)) ) )))
    requires T ==K D andBool domainSort(At, S, "BOOL.Bool")
  rule svRange(_, _, _, _, _, A) => A [owise]
  rule svAt(F:KoreSymbolId, X:KoreId, D:KoreSort) => `kore'App`(F, .KoreSorts, `kore'Patterns`(`kore'ElemVar`(X, D), .KorePatterns))
  rule svPair(So, Sy, At, St, ListItem(heldRule(_, _, _, _, _)),
              ListItem(nrule(_, `kore'App`(F:KoreSymbolId, .KoreSorts, `kore'Patterns`(`kore'SetVar`(X:KoreSetVarId, S:KoreSort), .KorePatterns)),
                                `kore'App`(G:KoreSymbolId, .KoreSorts, `kore'Patterns`(`kore'SetVar`(Y:KoreSetVarId, S2:KoreSort), .KorePatterns)))),
              `kore'App`(F2:KoreSymbolId, .KoreSorts, `kore'Patterns`(`kore'App`(C:KoreSymbolId, .KoreSorts, .KorePatterns), .KorePatterns)))
    => X ==K Y andBool S ==K S2 andBool F ==K F2 andBool F =/=K G
       andBool svSym(So, Sy, At, F, `kore'Sorts`(S, .KoreSorts), S) andBool svSym(So, Sy, At, G, `kore'Sorts`(S, .KoreSorts), S)
       andBool svSym(So, Sy, At, C, .KoreSorts, S)
       andBool svOneValues(St) andBool svOneValueOf(St, C)
       andBool svNoCtorAt(At, Sy, S, symIds(At))
       andBool svOthersOff(Sy, S, SetItem(F) SetItem(G) SetItem(C), symIds(At))
  rule svPair(_, _, _, _, _, _, _) => false [owise]
  // ENDKIND (Astra UND-02): the two-model witness above sets S's carrier freely, so it needs that no
  // symbol but f, g and c reads S. A symbol with an argument at S, or with sort parameters (an
  // instance may take S), is applied at the witness's new elements, and the conventions keyed on its
  // declaration bound S through it: pack(S, S) : B with injective{}(), one-valued by
  // kk:t400-ctor-functional's default and injective by kk:t493-injective-attribute-alone's, makes
  // |S x S| at most |B|, so S is one element at B = BOOL.Bool, every step is s -> s and the finals
  // are [], one list in every model. Where such a symbol exists the witness is not shown, and the
  // free set variable keeps its ticket (undetermined needs the pair exhibited, ../SCHEMA.md 2.3).
  rule svOthersOff(_, _, _, .List) => true
  rule svOthersOff(Sy, S:KoreSort, Own, ListItem(H:KoreSymbolId) L)
    => (H in Own orBool svOffS(Sy:Map [ H ] orDefault H, S)) andThenBool svOthersOff(Sy, S, Own, L)
  rule svOthersOff(Sy, S:KoreSort, Own, ListItem(_) L) => svOthersOff(Sy, S, Own, L) [owise]
  rule svOffS(sym(.KoreSortVars, Ss:KoreSorts, _, _), S:KoreSort) => notBool S in sortList(Ss)
  rule svOffS(_, _) => false [owise]
  // No symbol of the text carries constructor{}() at S (DEEPREVIEW K126): a symbol of result sort S
  // with it, or one whose declared result is a sort variable (a symbol of S at its instance, as
  // varCtor reads it, an injection included), makes kk:t396-ctor-attribute-alone's decided default
  // constructors-unless-equated state S's no junk ([default], (14)). S has no hook and no
  // hasDomainValues{}() (svSortFree), so no \dv is among the generators (t396 (14)'s denotation
  // clause; kk:t815-dv-outside-domain (1)(b), (5)), and S's carrier is the constructors' values.
  // The two-model witness above then fails: the elements y, p1, p2, q1, q2 apart from c's are no
  // constructor's value. At such a text the end may be decided (one constructor d of S with no
  // sentence: S = {d}, every step d -> d, the finals []), and the free set variable keeps its ticket.
  rule svNoCtorAt(_, _, _, .List) => true
  rule svNoCtorAt(At, Sy, S:KoreSort, ListItem(H:KoreSymbolId) L)
    => notBool (symHas(At, H, #token("constructor", "KoreId")) andBool (cycResIs(Sy, H, S) orBool finVarResult(Sy:Map [ H ] orDefault H)))
       andThenBool svNoCtorAt(At, Sy, S, L)
  rule svNoCtorAt(At, Sy, S:KoreSort, ListItem(_) L) => svNoCtorAt(At, Sy, S, L) [owise]
  // A symbol of the witness carries only metadata (READORD, D0): the six
  // printing, naming and strategy attributes, label{}(..), UNIQUE_ID,
  // Source and Location hold a name or a place and state no sentence (kk:t756-symbol-label-names,
  // kk:t107-generated-names (3)), so a text that adds or drops one has the models of the text
  // without it, and the two-model witness above holds of both alike. (symbol'Kywd' is left out: at
  // a production a hook reads it may carry the hook convention, t756's exception.)
  rule svSym(So, Sy, At, F:KoreSymbolId, Ss:KoreSorts, S:KoreSort)
    => appSortFree(At, So, S) andBool svDeclIs(Sy, F, sym(.KoreSortVars, Ss, S, false))
       andBool nameAttrsOnly(attrsAt(At, F))
  // svSym reads S's freedom as 5a' reads it (appSortFree): the declaration with no parameter, no
  // hooked-sort keyword and no attribute that gives the sort values. The keyword alone is not enough
  // (ENDKIND, Astra UND-01): kk:t405-hook-attribute (3) keys a sort's carrier on its hook attribute
  // whichever keyword declares it, so `sort S{} [hook{}("BOOL.Bool")]` has the two Booleans as
  // carrier, and the witness's new elements are no elements of it. At the sort that is sortValueless
  // (no hook{}("H"), no hasDomainValues{}(); any other attribute states nothing, ATTR-UNREAD); at the
  // symbol it is nameAttrsOnly, where an inert attribute (attrInert, a convention's or ATTR2's head in a
  // non-declared form) is passed (the ATTR2 review's A2R-02, a K-DET at paramEnd and svSym).
  // Alternative (MUTATIONS.toml attr-form-name-attrs-inert-unread): nameAttrsOnly not passing it.
  rule nameAttrsOnly(.List) => true
  rule nameAttrsOnly(ListItem(A:KoreApp) L)
    => (attrNamed(A, #token("label", "KoreId")) orBool attrNamed(A, #token("UNIQUE'Unds'ID", "KoreId"))
        orBool attrNamed(A, #token("klabel", "KoreId")) orBool attrNamed(A, #token("colors", "KoreId"))
        orBool attrNamed(A, #token("format", "KoreId")) orBool attrNamed(A, #token("deprecated", "KoreId"))
        orBool attrNamed(A, #token("memo", "KoreId")) orBool attrNamed(A, #token("smt-lemma", "KoreId"))
        orBool attrNamed(A, #token("org'Stop'kframework'Stop'attributes'Stop'Source", "KoreId"))
        orBool attrNamed(A, #token("org'Stop'kframework'Stop'attributes'Stop'Location", "KoreId"))
        orBool attrInert(A))
       andBool nameAttrsOnly(L)
  rule nameAttrsOnly(_) => false [owise]
  rule svSortFree(So, `kore'Sort'App`(N:KoreId, .KoreSorts)) => {So:Map [ N ]}:>SortDecl ==K srt(.KoreSortVars, false)
    requires N in_keys(So)
  rule svSortFree(_, _) => false [owise]
  // The declaration is compared with either keyword's (KEYWORD-UNREAD, kore-validate.k "signature
  // by name"); every caller passes a sym(..).
  rule svDeclIs(Sy, F:KoreSymbolId, sym(Vs:KoreSortVars, As:KoreSorts, R:KoreSort, _:Bool))
    => {Sy:Map [ F ]}:>SymDecl ==K sym(Vs, As, R, false) orBool {Sy:Map [ F ]}:>SymDecl ==K sym(Vs, As, R, true)
    requires F in_keys(Sy)
  rule svDeclIs(_, _, _) => false [owise]
  // A constant's one-value sentence \exists V. V = c, in either orientation of the equality
  // (READORD): \equals is symmetric (kk:t746-definedness-equality-membership (1)), so
  // \equals(V, c) and \equals(c, V) denote one set and the sentence states one fact.
  // svConstOf gives c's name, or .Set where the sentence is not of the form.
  rule svConstOf(\exists { _:KoreSort } ( `kore'ElemVar`(V:KoreId, _:KoreSort) , \equals { _:KoreSort , _:KoreSort } ( `kore'ElemVar`(V2:KoreId, _:KoreSort) , `kore'App`(D:KoreSymbolId, .KoreSorts, .KorePatterns) ) ))
    => SetItem(D) requires V ==K V2
  rule svConstOf(\exists { _:KoreSort } ( `kore'ElemVar`(V:KoreId, _:KoreSort) , \equals { _:KoreSort , _:KoreSort } ( `kore'App`(D:KoreSymbolId, .KoreSorts, .KorePatterns) , `kore'ElemVar`(V2:KoreId, _:KoreSort) ) ))
    => SetItem(D) requires V ==K V2
  rule svConstOf(_) => .Set [owise]
  rule svOneValues(.List) => true
  rule svOneValues(ListItem(stated(_, P:KorePattern, _)) L) => svConstOf(P) =/=K .Set andBool svOneValues(L)
  rule svOneValues(_) => false [owise]
  rule svOneValueOf(.List, _) => false
  rule svOneValueOf(ListItem(stated(_, P:KorePattern, _)) L, C:KoreSymbolId) => C in svConstOf(P) orBool svOneValueOf(L, C)
  rule svOneValueOf(ListItem(_) L, C:KoreSymbolId) => svOneValueOf(L, C) [owise]

  // A side as slice 1 reads it: a term built by symbols the step reads, with element variables on
  // a rule's sides; P and \and{S}(P, \top{S}()) are the same pattern. A left side (and an equation's
  // argument pattern) may also hold \and{S}(P1, P2) of two such terms, the intersection of what
  // they denote (kk:t234-lhs-and-pred (2), (3); section 4, "a conjunction"). A right side's variables are
  // its left side's. A right side may also apply function symbols (fnTerm, section 6), whose
  // values the text's equation axioms state (section 7). A rewrite axiom's left side applies one
  // only where it is a ground application of a hookless function symbol, read
  // as the term its value is (rule [t02-lhs-function-read], below prepareAt; kk:t02-step-successors
  // [ruling.kore] (1)-(3) read the left side as a pattern and no shape of it); an equation's argument
  // pattern only by its facts (kore-eval.k, eqArgsRead). Elsewhere such a rule stays unsupported
  // (ticketFnLhs). kk:t222-rule-lhs-fun-
  // rejected and kk:t361-rule-lhs-ceil-fn-rejected are K-level entries with no KORE text, and bear on
  // no KORE text's meaning.

  // \and{S}(P, \top{S}()) in either order or nesting is P (ACREAD, topless above).
  rule [acread-side]: side(P:KorePattern) => topless(P)

  // A rule's requires (KDREQ). kompile writes a rule P => R requires e as the rewrite axiom whose
  // left side is \and{S}(P, \equals{SortBool{}, S}(e, \dv{SortBool{}}("true"))) (kk:t01-rule-applies
  // [ruling.kore]; kk:t123-req-and, kk:t235-req-not-term [ruling.kore]). A conjunction denotes the
  // intersection of what its operands denote, and a predicate the whole carrier where it holds and
  // nothing where it does not (kk:t234-lhs-and-pred [ruling] (1), introduction-to-matching-logic.tex:
  // 732-736, 880-885). So at a valuation the left side holds exactly what P holds there where the
  // predicate holds, and nothing where it does not: the rule applies where P matches and its requires,
  // under the match, holds (t01 [ruling]: evaluates to true), and nowhere else. lhsTerm is the term
  // part P, the matcher's; lhsReq the predicate, judged at the match's valuation (section 5,
  // reqRes). \and commutes, so the predicate is read as either operand; a left side with no
  // predicate operand has noReq. The gate reads one predicate form, \equals of two terms a right
  // side may hold (reqRead), whose variables P binds (an equality holds at a valuation where its two
  // sides denote the same set, tex:880-885; a variable P does not bind would range over its whole
  // sort, and the requires would be another sentence, kk:t122-rule-lhs-exists's kind). Since KDDEFGAPS
  // it also reads \equals(E, true) with E a predicate at Bool (reqAtBool), t307's point, judged by
  // the registry's decided default (section 5, rule t307-req-predicate-default). Since SIDE1 it also
  // reads \ceil of such a term (rule t234-lhs-ceil-read), and since SIDE2 every predicate predRead
  // reads (rule t234-lhs-pred-read), and a predicate conjunct inside the term part, taken out of it
  // and added to the requires (rule t234-lhs-inner-pred-hoisted).
  rule lhsTerm(\and { _:KoreSort } ( `kore'Patterns`(P:KorePattern, `kore'Patterns`(Q:KorePattern, .KorePatterns)) )) => cutTerm(P)
    requires isPred(Q) andBool notBool isPred(P)
  rule lhsTerm(\and { _:KoreSort } ( `kore'Patterns`(Q:KorePattern, `kore'Patterns`(P:KorePattern, .KorePatterns)) )) => cutTerm(P)
    requires isPred(Q) andBool notBool isPred(P)
  rule lhsTerm(P:KorePattern) => cutTerm(P) [owise]
  rule lhsReq(\and { _:KoreSort } ( `kore'Patterns`(P:KorePattern, `kore'Patterns`(Q:KorePattern, .KorePatterns)) )) => reqsIn(P, req(reqLitLast(Q)))
    requires isPred(Q) andBool notBool isPred(P)
  rule lhsReq(\and { _:KoreSort } ( `kore'Patterns`(Q:KorePattern, `kore'Patterns`(P:KorePattern, .KorePatterns)) )) => reqsIn(P, req(reqLitLast(Q)))
    requires isPred(Q) andBool notBool isPred(P)
  rule lhsReq(P:KorePattern) => reqsIn(P, noReq) [owise]
  // EQORD round 2 (ledger (37)): t307's requires \equals(E, \dv(L)), E a predicate at Bool, in either
  // operand order. \equals denotes the carrier where its operands denote the same set and nothing
  // elsewhere (kk:t746-definedness-equality-membership [ruling] (1)), so \equals(\dv(L), E) and
  // \equals(E, \dv(L)) denote one set at every valuation; a requires is a predicate conjunct of a
  // rewrite axiom's left side, no equation axiom's conclusion of kk:t12's form, where alone a8's
  // ruling of 2026-12-14 (corrected the same day) makes operand order positional. reqLitLast writes
  // such a requires with the predicate first, the form reqAtBool and t307's judge read; it keys on
  // which operand is a predicate (isPred), never on the written order, and leaves every other
  // requires as written. A rule's ensures (ensForm) is not routed through it: its form is a8's to
  // rule. Before, the mirror was refused (unsupported:connective) where its twin is read
  // (native/controls/c1721-kddefgaps-t307-top-at-bool against
  // c11785-requires-predicate-literal-first). The alternative, the written order alone (mutation
  // requires-literal-written-order), is kore.k before this rule.
  rule [requires-literal-first]: reqLitLast(\equals { S1:KoreSort , S2:KoreSort } ( \dv { S:KoreSort } ( L:KoreString ) , E:KorePattern ))
    => \equals { S1 , S2 } ( E , \dv { S } ( L ) )
    requires isPred(E)
  rule reqLitLast(P:KorePattern) => P [owise]

  // A predicate conjunct inside the term part (SIDE2 slice 2b): \and{S}(t, Q) at an argument position
  // under applications, or under another such conjunction, Q a predicate other than \top and t no
  // predicate, as kompile writes #Ceil(go(X)) and {X #Equals 1} beside a term inside the cells
  // (kk:t234-lhs-and-pred [ruling.kore]). The left side C[\and{S}(t, Q)], C a context of applications,
  // is the cut C[Z] with Z in \and{S}(t, Q), and Z is in \and{S}(t, Q) exactly where Z is in t and Q
  // holds (t234 [ruling] (5); kk:t233-rule-conn-cut [ruling] (1)): a symbol's application to the empty
  // set is empty. So the left side denotes what C[t] denotes where Q holds and nothing where it does
  // not: Q is a conjunct of the requires, beside the top one (t234 (1)). cutTerm is the term part with
  // each such Q taken out; reqsIn the requires with each added (addPred), left to right after the top
  // one. A predicate holds at a valuation or not whatever its sort (t746 (1), t745 (2)), so predAt
  // writes the requires so far at the sort of the conjunction it is joined at. Only applications and
  // two-operand conjunctions are walked: under \not, \or or a binder the cut does not reduce so
  // (kk:t126-rule-lhs-not, kk:t122-rule-lhs-exists). A \top operand is left where it is, read as the
  // whole carrier (rule t124-lhs-top-read). A left side with none has the term part and requires it
  // had.
  rule cutPred(\top { _:KoreSort } ( )) => false
  rule cutPred(P:KorePattern) => isPred(P) [owise]
  rule cutTerm(\and { S:KoreSort } ( `kore'Patterns`(A:KorePattern, `kore'Patterns`(B:KorePattern, .KorePatterns)) ))
    => cutAnd(cutPred(B) andBool notBool isPred(A), cutPred(A) andBool notBool isPred(B), S, A, B)
  rule cutTerm(`kore'App`(F:KoreSymbolId, Ss:KoreSorts, Ps:KorePatterns)) => `kore'App`(F, Ss, cutAll(Ps))
  rule cutTerm(P:KorePattern) => P [owise]
  rule cutAnd(true, _, _, A:KorePattern, _) => cutTerm(A)
  rule cutAnd(false, true, _, _, B:KorePattern) => cutTerm(B)
  rule cutAnd(false, false, S:KoreSort, A:KorePattern, B:KorePattern) => \and { S } ( `kore'Patterns`(cutTerm(A), `kore'Patterns`(cutTerm(B), .KorePatterns)) )
  rule cutAll(.KorePatterns) => .KorePatterns
  rule cutAll(`kore'Patterns`(P:KorePattern, Ps:KorePatterns)) => `kore'Patterns`(cutTerm(P), cutAll(Ps))
  rule reqsIn(\and { S:KoreSort } ( `kore'Patterns`(A:KorePattern, `kore'Patterns`(B:KorePattern, .KorePatterns)) ), R)
    => reqsAnd(cutPred(B) andBool notBool isPred(A), cutPred(A) andBool notBool isPred(B), S, A, B, R)
  rule reqsIn(`kore'App`(_:KoreSymbolId, _:KoreSorts, Ps:KorePatterns), R) => reqsAll(Ps, R)
  rule reqsIn(_, R) => R [owise]
  rule reqsAnd(true, _, S:KoreSort, A:KorePattern, B:KorePattern, R) => reqsIn(A, addPred(R, S, B))
  rule reqsAnd(false, true, S:KoreSort, A:KorePattern, B:KorePattern, R) => reqsIn(B, addPred(R, S, A))
  rule reqsAnd(false, false, _, A:KorePattern, B:KorePattern, R) => reqsIn(B, reqsIn(A, R))
  rule reqsAll(.KorePatterns, R) => R
  rule reqsAll(`kore'Patterns`(P:KorePattern, Ps:KorePatterns), R) => reqsAll(Ps, reqsIn(P, R))
  rule [t234-lhs-inner-pred-hoisted]: addPred(R, S:KoreSort, Q:KorePattern) => joinReq(R, S, Q)
  rule joinReq(noReq, _, Q:KorePattern) => req(Q)
  rule joinReq(req(A:KorePattern), S:KoreSort, Q:KorePattern) => req(\and { S } ( `kore'Patterns`(predAt(S, A), `kore'Patterns`(Q, .KorePatterns)) ))
  rule predAt(S:KoreSort, \top { _:KoreSort } ( )) => \top { S } ( )
  rule predAt(S:KoreSort, \bottom { _:KoreSort } ( )) => \bottom { S } ( )
  rule predAt(S:KoreSort, \and { _:KoreSort } ( Ps:KorePatterns )) => \and { S } ( predAtAll(S, Ps) )
  rule predAt(S:KoreSort, \or { _:KoreSort } ( Ps:KorePatterns )) => \or { S } ( predAtAll(S, Ps) )
  rule predAt(S:KoreSort, \not { _:KoreSort } ( P:KorePattern )) => \not { S } ( predAt(S, P) )
  rule predAt(S:KoreSort, \implies { _:KoreSort } ( P:KorePattern , Q:KorePattern )) => \implies { S } ( predAt(S, P) , predAt(S, Q) )
  rule predAt(S:KoreSort, \iff { _:KoreSort } ( P:KorePattern , Q:KorePattern )) => \iff { S } ( predAt(S, P) , predAt(S, Q) )
  rule predAt(S:KoreSort, \equals { S1:KoreSort , _:KoreSort } ( A:KorePattern , B:KorePattern )) => \equals { S1 , S } ( A , B )
  rule predAt(S:KoreSort, \in { S1:KoreSort , _:KoreSort } ( A:KorePattern , B:KorePattern )) => \in { S1 , S } ( A , B )
  rule predAt(S:KoreSort, \ceil { S1:KoreSort , _:KoreSort } ( A:KorePattern )) => \ceil { S1 , S } ( A )
  rule predAt(S:KoreSort, \floor { S1:KoreSort , _:KoreSort } ( P:KorePattern )) => \floor { S1 , S } ( P )
  rule predAt(S:KoreSort, \exists { _:KoreSort } ( V:KoreElemVar , B:KorePattern )) => \exists { S } ( V , predAt(S, B) )
  rule predAt(S:KoreSort, \forall { _:KoreSort } ( V:KoreElemVar , B:KorePattern )) => \forall { S } ( V , predAt(S, B) )
  rule predAt(_, P:KorePattern) => P [owise]   // no predicate: none reaches it (reqsAnd adds predicates only)
  rule predAtAll(_, .KorePatterns) => .KorePatterns
  rule predAtAll(S:KoreSort, `kore'Patterns`(P:KorePattern, Ps:KorePatterns)) => `kore'Patterns`(predAt(S, P), predAtAll(S, Ps))
  rule reqRead(_, _, noReq, _) => true
  rule reqRead(_, _, req(\top { _:KoreSort } ( )), _) => true   // \top holds at every valuation (a left side \and(\top, P), read as before KDREQ)
  rule reqRead(Sy, At, req(\equals { S1:KoreSort , S2:KoreSort } ( A:KorePattern , B:KorePattern )), P:KorePattern)
    => eqReqRead(reqAtBool(At, \equals { S1 , S2 } ( A , B )), Sy, At, \equals { S1 , S2 } ( A , B ), P)
  // A \ceil conjunct (SIDE1): \ceil{S1, S2}(A), A a term a right side may hold whose variables the term
  // part binds, the form kk:t234-lhs-and-pred [ruling.kore] writes for #Ceil(go(X)). It denotes the
  // whole carrier where A denotes something and nothing where A denotes nothing
  // (kk:t746-definedness-equality-membership [ruling] (1)), so the left side denotes what the term part
  // denotes where A is defined and nothing elsewhere (t234 [ruling] (1)): a requires, judged at the
  // match's valuation (section 5, rule t234-lhs-ceil-judged). A variable the term part lacks would
  // range over its whole sort, as at \equals above.
  rule [t234-lhs-ceil-read]: reqRead(Sy, At, req(\ceil { S1:KoreSort , S2:KoreSort } ( A:KorePattern )), P:KorePattern)
    => fnTerm(Sy, At, A, true) andBool freeVars(\ceil { S1 , S2 } ( A ), .Set) <=Set freeVars(P, .Set)
  // Every other predicate conjunct (SIDE2): one predRead reads, whose free variables the term part
  // binds. A predicate denotes the whole carrier where it holds and nothing where it does not
  // (kk:t746-definedness-equality-membership [ruling] (1) for \ceil, \floor, \equals and \in;
  // kk:t745-propositional-connectives-quantifiers [ruling] (2) for the connectives and \exists over
  // operands that are predicates), so the left side denotes what the term part denotes where it
  // holds and nothing elsewhere (kk:t234-lhs-and-pred [ruling] (1)): a requires, judged as written
  // at the match's valuation (section 5, reqJdg's owise rule, jdg).
  rule [t234-lhs-pred-read]: reqRead(Sy, At, req(Q:KorePattern), P:KorePattern)
    => predRead(Sy, At, Q) andBool freeVars(Q, .Set) <=Set freeVars(P, .Set) [owise]
  // The predicates read in a requires: those jdg (section 7) judges without its owise ticket, over
  // terms a right side may hold (fnTerm). \and and \or of two operands, the arity t745 (2) rules
  // (its (3)(a): other arities are a silence); \floor of a predicate, which holds where its operand
  // does, a predicate being the whole carrier or nothing (t746 (1)); \exists of a predicate in which
  // its variable is not free, which holds where the predicate does, every carrier being nonempty
  // (introduction-to-matching-logic.tex's models; kk:t782-unification-world: a sort with no
  // production still has an element). Since slice 3 (KDSIDE3, c1040) also \iff of two predicates
  // (t745 (2)), \forall of a predicate where its variable is not free once each \ceil of the
  // variable is \top (ceilVarTop), and \floor of a term or of \iff of two terms (floorRead).
  // \exists binding its variable (kk:t122-rule-lhs-exists), \forall binding its variable, and \equals or \in of an
  // operand that is no such term, \equals(E, true) with E a predicate among them (t307's form, read
  // at the top alone, rule eqReqRead), are not read. \or here is a union of two predicates, each
  // the whole carrier or nothing (t745 (2), t746 (1)): no value set of several Booleans, which is
  // kk:t125-req-or's question and stays a term \or inside \equals(e, true), which fnTerm refuses.
  rule predRead(_, _, \top { _:KoreSort } ( )) => true
  rule predRead(_, _, \bottom { _:KoreSort } ( )) => true
  rule predRead(Sy, At, \and { _:KoreSort } ( `kore'Patterns`(P:KorePattern, `kore'Patterns`(Q:KorePattern, .KorePatterns)) ))
    => predRead(Sy, At, P) andBool predRead(Sy, At, Q)
  rule predRead(Sy, At, \or { _:KoreSort } ( `kore'Patterns`(P:KorePattern, `kore'Patterns`(Q:KorePattern, .KorePatterns)) ))
    => predRead(Sy, At, P) andBool predRead(Sy, At, Q)
  rule predRead(Sy, At, \not { _:KoreSort } ( P:KorePattern )) => predRead(Sy, At, P)
  rule predRead(Sy, At, \implies { _:KoreSort } ( P:KorePattern , Q:KorePattern )) => predRead(Sy, At, P) andBool predRead(Sy, At, Q)
  rule predRead(Sy, At, \equals { _:KoreSort , _:KoreSort } ( A:KorePattern , B:KorePattern )) => fnTerm(Sy, At, A, true) andBool fnTerm(Sy, At, B, true)
  rule predRead(Sy, At, \in { _:KoreSort , _:KoreSort } ( A:KorePattern , B:KorePattern )) => fnTerm(Sy, At, A, true) andBool fnTerm(Sy, At, B, true)
  rule predRead(Sy, At, \ceil { _:KoreSort , _:KoreSort } ( A:KorePattern )) => fnTerm(Sy, At, A, true)
  rule predRead(Sy, At, \floor { _:KoreSort , _:KoreSort } ( P:KorePattern )) => floorRead(isPred(P), Sy, At, P)
  rule predRead(Sy, At, \exists { _:KoreSort } ( `kore'ElemVar`(X:KoreId, S:KoreSort) , B:KorePattern ))
    => predRead(Sy, At, B) andBool notBool `kore'ElemVar`(X, S) in freeVars(B, .Set)
  rule predRead(Sy, At, \iff { _:KoreSort } ( P:KorePattern , Q:KorePattern )) => predRead(Sy, At, P) andBool predRead(Sy, At, Q)
  rule predRead(Sy, At, \forall { _:KoreSort } ( `kore'ElemVar`(X:KoreId, S:KoreSort) , B:KorePattern ))
    => predRead(Sy, At, ceilVarTop(`kore'ElemVar`(X, S), B)) andBool notBool `kore'ElemVar`(X, S) in freeVars(ceilVarTop(`kore'ElemVar`(X, S), B), .Set)
  rule predRead(_, _, _) => false [owise]
  // \floor (slice 3, c1040): of a predicate, where the predicate holds (above); of \iff{T}(A, B), A and
  // B terms with a double \not taken off, where A = B (jdg, rule t745-floor-iff-read); of another
  // term, where its value is the whole carrier (jdg, rule t746-floor-term-read).
  rule floorRead(true, Sy, At, P:KorePattern) => predRead(Sy, At, P)
  rule floorRead(false, Sy, At, \iff { _:KoreSort } ( A:KorePattern , B:KorePattern ))
    => fnTerm(Sy, At, dropNotNot(A), true) andBool fnTerm(Sy, At, dropNotNot(B), true)
  rule floorRead(false, Sy, At, P:KorePattern) => fnTerm(Sy, At, P, true) [owise]
  // \not{T}(\not{T}(P)) denotes [P]: the complement of the complement (t745 (2)). Taken off only
  // under \floor's \iff (floorRead, jdgFloor), where the two operands are compared as sets.
  rule dropNotNot(\not { _:KoreSort } ( \not { _:KoreSort } ( P:KorePattern ) )) => dropNotNot(P)
  rule dropNotNot(P:KorePattern) => P [owise]
  // \forall X:T. B (slice 3, c1040): \ceil{T, S}(X:T) is the whole carrier at every valuation, X:T
  // denoting one element (kk:t746-definedness-equality-membership [ruling] (1)), so ceilVarTop writes
  // it \top{S} through the connectives; where X is then not free in the body, \forall X:T. B denotes
  // what B denotes, the intersection over a carrier that is not empty
  // (kk:t745-propositional-connectives-quantifiers [ruling] (2); kk:t782-unification-world: every
  // carrier of a model has an element). Where X stays free the \forall is not read.
  rule ceilVarTop(X:KoreElemVar, \ceil { S1:KoreSort , S2:KoreSort } ( P:KorePattern ))
    => ceilVarIf(X ==K P, \ceil { S1 , S2 } ( P ))
  rule [t746-ceil-var-top]: ceilVarIf(true, \ceil { _:KoreSort , S2:KoreSort } ( _:KorePattern )) => \top { S2 } ( )
  rule ceilVarIf(_, P:KorePattern) => P [owise]
  rule ceilVarTop(X:KoreElemVar, \and { S:KoreSort } ( Ps:KorePatterns )) => \and { S } ( ceilVarTopAll(X, Ps) )
  rule ceilVarTop(X:KoreElemVar, \or { S:KoreSort } ( Ps:KorePatterns )) => \or { S } ( ceilVarTopAll(X, Ps) )
  rule ceilVarTop(X:KoreElemVar, \not { S:KoreSort } ( P:KorePattern )) => \not { S } ( ceilVarTop(X, P) )
  rule ceilVarTop(X:KoreElemVar, \implies { S:KoreSort } ( P:KorePattern , Q:KorePattern )) => \implies { S } ( ceilVarTop(X, P) , ceilVarTop(X, Q) )
  rule ceilVarTop(X:KoreElemVar, \iff { S:KoreSort } ( P:KorePattern , Q:KorePattern )) => \iff { S } ( ceilVarTop(X, P) , ceilVarTop(X, Q) )
  rule ceilVarTop(_, P:KorePattern) => P [owise]   // a binder of its own, a term or another form: as written
  rule ceilVarTopAll(_, .KorePatterns) => .KorePatterns
  rule ceilVarTopAll(X:KoreElemVar, `kore'Patterns`(P:KorePattern, Ps:KorePatterns)) => `kore'Patterns`(ceilVarTop(X, P), ceilVarTopAll(X, Ps))
  rule eqReqRead(false, Sy, At, \equals { S1:KoreSort , S2:KoreSort } ( A:KorePattern , B:KorePattern ), P:KorePattern)
    => fnTerm(Sy, At, A, true) andBool fnTerm(Sy, At, B, true)
       andBool freeVars(\equals { S1 , S2 } ( A , B ), .Set) <=Set freeVars(P, .Set)
  // A predicate requires at Bool (t307's point; section 5, rule t307-req-predicate-default): read
  // where its variables are the term part's. What the predicate holds of is judged at the match's
  // valuation (jdg), and a connective or term jdg does not read answers its ticket there.
  rule eqReqRead(true, _, _, Q:KorePattern, P:KorePattern) => freeVars(Q, .Set) <=Set freeVars(P, .Set)
  rule eqReqRead(_, _, _, _, _) => false [owise]

  // A requires that is a predicate at Bool (kk:t307-req-predicate-at-bool): \equals(E, true), E a
  // predicate (isPred, section 6) and true the Bool literal (litOf, section 11), the form kompile
  // writes for a K requires that is #Ceil, #Floor, #Equals, #Top, a quantifier or #Implies (t307
  // [ruling.kore]). E at Bool denotes nothing where it fails and the whole of Bool, true and false,
  // where it holds (t307 (1); domains.md:1084), never true alone.
  rule reqAtBool(At, \equals { _:KoreSort , _:KoreSort } ( E:KorePattern , \dv { S:KoreSort } ( L:KoreString ) ))
    => isPred(E) andBool litOf(At, S, L) ==K dvLitBool(true)
  rule reqAtBool(_, _) => false [owise]

  // A rule's ensures (KDSIDE6). kompile writes a rule P => R ensures e as the rewrite axiom whose
  // right side is \and{S}(R, \equals{SortBool{}, S}(e, \dv{SortBool{}}("true"))) (kk:t05-rule-ensures-
  // result [ruling.kore]; kk:t03-applied-rule-blocks [ruling.kore]: "B is \and{S}(Q, E), two
  // arguments, and E has the ensures form", Q the RHS and E the ENS). By t05 [ruling] (1) the
  // transition ends in R #And e: where e is true under the match the result is R's, and where it is
  // not the result has no value. By t05 [ruling] (2) the rule has applied all the same: it gives no
  // successor there, and no rule of a larger number is tried. Under both readings of t03 whether the
  // rule applies rests on R alone, never on e: applied-blocks reads no right side, and
  // undefined-rhs-does-not-block's App' is \and(L, \ceil(R0)), R0 the right side without its
  // ensures (t03 [ruling.kore]; its reading undefined-rhs-does-not-block: "A result emptied by the
  // ensures still applies the rule"). So ensSplit takes the ensures out of a right side, and the
  // step judges the two parts apart (section 5, stepRule). The split is taken at a right side of two
  // conjuncts, one of them E of the ensures form, \equals(e, true) with e no predicate and true the
  // Bool literal (litOf, section 11), as reqAtBool reads a requires' literal, and the other Q no
  // predicate, in either conjunct order and with E's operands in either order (a8's ruling ENSFORM
  // of 2026-12-15, which amends kk:t03-applied-rule-blocks [ruling.kore]'s first bullet and replaces
  // V-K231). \and is commutative and \equals symmetric (kk:t745 (2); kk:t746-definedness-equality-
  // membership [ruling] (1)), so \and(E, Q) and \equals(true, e) denote what \and(Q, E) and
  // \equals(e, true) do at every valuation; and the split is decided by form, not position: of the
  // two conjuncts exactly one can be the ensures, the one of the ensures form, since the other is
  // no predicate and an ensures is one (t03 [ruling.kore]: the ENS is a Bool clause's
  // \equals). Where both are predicates no conjunct is the RHS and the text does not show the
  // ENS: ensNone. A nested \and(\and(Q, E1), E2) is two conjuncts, \and(Q, E1) and E2, and splits
  // there alone, never into the inner \and (t03:101, positional as ruled). The ensures is held
  // with e first (ensLitLast), so every reader of ensPart (jdg, predRead, predGate, canonAll) reads
  // one spelling. Any other right side is ensNone, read as before (fnTerm refuses the \and, and it
  // keeps its form's ticket, -CONNECTIVE). An ensures \equals(E, true), E a predicate
  // (kk:t307-req-predicate-at-bool's form, which that entry rules for a requires only), is not
  // read. \top as the ensures is side's (above). Before, only \and(Q, \equals(e, true)) split, and
  // its commuted twins answered unsupported:connective where it answers a value
  // (native/controls/c4042-kdside6-t05-ensures-dead against c11817 and c11818). The alternatives,
  // the ensures second only (mutation ensures-split-term-second-dropped, an edit of rule
  // [ensures-split-term-second]) and the literal second only (mutation ensures-literal-written-order,
  // an edit of rule [ensures-literal-either-order]), are kore.k before ENSFORM.
  rule [t05-ensures-split]: ensSplit(At, \and { _:KoreSort } ( `kore'Patterns`(Q:KorePattern, `kore'Patterns`(E:KorePattern, .KorePatterns)) ))
    => ensPart(Q, ensLitLast(At, E))
    requires ensForm(At, E) andBool notBool isPred(Q)
  // E first and Q second. The guard asks what the rule above asks of the other order, so the two
  // never both apply: there ensForm(At, Q) would make Q a predicate (an \equals).
  rule [ensures-split-term-second]: ensSplit(At, \and { _:KoreSort } ( `kore'Patterns`(E:KorePattern, `kore'Patterns`(Q:KorePattern, .KorePatterns)) ))
    => ensPart(Q, ensLitLast(At, E))
    requires ensForm(At, E) andBool notBool isPred(Q)
             andBool notBool (ensForm(At, Q) andBool notBool isPred(E))
  // A plain meet of a term and a predicate of the ensures form that was not written as t05's form
  // (a8's ruling FORM-BEFORE-IDEM, amended: t05's ensures reading is taken from its written form
  // only; where it is not written so, the right side is read by its plain meaning). canonResult
  // writes it as \and(Q, \and(E)), a one-operand \and around E (ordinaryResult, kore-validate.k),
  // which denotes \and(Q, E) (kk:t745) and which no rule above takes for an ensures. It is read as
  // the plain meet (ensPlain; stepRule, section 5): where E holds Q's values, where E fails no value,
  // the right side's empty set, t03's point as at any right side (stepEmpty). Under applied-blocks
  // that is the ensures reading's step; under undefined-rhs-does-not-block the rule does not apply
  // where E fails and the next number is tried (review r18 theory3-review, probes e1, e2). The
  // alternative, the meet read as an ensures, is the mutation ensures-plain-meet-as-ensures
  // (MUTATIONS.toml).
  rule ensSplit(At, \and { _:KoreSort } ( `kore'Patterns`(Q:KorePattern, `kore'Patterns`(\and { _:KoreSort } ( `kore'Patterns`(E:KorePattern, .KorePatterns) ), .KorePatterns)) ))
    => ensPlain(Q, ensLitLast(At, E))
    requires ensForm(At, E) andBool notBool isPred(Q)
  rule ensSplit(_, P:KorePattern) => ensNone(P) [owise]
  rule [ensures-literal-either-order]: ensForm(At, P:KorePattern) => ensFormW(At, P) orBool ensFormW(At, ensSwap(P))
  rule ensFormW(At, \equals { _:KoreSort , _:KoreSort } ( E:KorePattern , \dv { S:KoreSort } ( L:KoreString ) ))
    => notBool isPred(E) andBool litOf(At, S, L) ==K dvLitBool(true)
  rule ensFormW(_, _) => false [owise]
  rule ensSwap(\equals { S1:KoreSort , S2:KoreSort } ( A:KorePattern , B:KorePattern )) => \equals { S1 , S2 } ( B , A )
  rule ensSwap(P:KorePattern) => P [owise]
  rule ensLitLast(At, P:KorePattern) => #if ensFormW(At, P) #then P #else ensSwap(P) #fi
  // The right side as allFormed reads it: the term part as fnTerm reads a right side, and the
  // ensures as predRead reads a requires' \equals, its two operands terms a right side may hold. The
  // variables are the left side's (allFormed's own test, on the whole right side).
  rule ensRead(Sy, At, ensNone(P:KorePattern)) => fnTerm(Sy, At, P, true)
  rule [t05-ensures-read]: ensRead(Sy, At, ensPart(Q:KorePattern, E:KorePattern)) => fnTerm(Sy, At, Q, true) andBool predRead(Sy, At, E)
  rule ensRead(Sy, At, ensPlain(Q:KorePattern, E:KorePattern)) => fnTerm(Sy, At, Q, true) andBool predRead(Sy, At, E)

  // ctorSym(Sy, At, F): F is a non-function head, matched structurally. It is declared by a symbol
  // sentence without sort parameters and carries neither function{}() nor a hook, so no equation of
  // a function evaluates its application: the application is the term of its arguments' values (evApp's
  // ctorKind; only an overload equation of section 3b gives it another value), and a match reads it
  // head by head. The test reads no constructor{}(): a symbol with no attribute at all passes it.
  // Admission states no fact of F. Each fact the step asks of a head comes from a written sentence or
  // a recorded reading, never from this test: one value (oneValueWhy: a written sentence,
  // kk:t400-ctor-functional's default one-value at the symbols its reader's test selects, which reads
  // no constructor{}() either, or functional{}() under kk:t397-functional-attribute-alone's default);
  // apart (apartWhy: a written sentence, or t396-apart, which needs constructor{}() and no
  // function{}() at both symbols;
  // apartAt: kk:t401-inj-ctor-distinct (1) against an injection); one way (oneWayWhy: a written
  // sentence, no argument, or the injective{}() or constructor{}() rules); acyclicity (cycFam:
  // t396-one-way's constructor{}() without function{}()). The name is kept from before; it says
  // nothing of constructor{}().
  rule ctorSym(Sy, At, F:KoreSymbolId)
    => isPlainSym(Sy:Map [ F ] orDefault F)
       andThenBool notBool fnAttr(At, F)
       andThenBool notBool hookForm(At, F)   // hook's form; another form states nothing (ATTRFORM-2)
    requires F in_keys(Sy)
  // ctorSym, ctorTerm's application and ctorTerms join by andThenBool, so a test that fails stops
  // the walk (cost only): each skipped operand is fnAttr (a total index read), hookForm (a walk of the
  // declaration's attribute list, total: hookFormIn has a rule at the empty list and an [owise], and
  // hookAttrForm an [owise]), or ctorTerms of fewer patterns, which has a rule at every KorePatterns and ends; ctorTerm has an
  // [owise] at every pattern and ctorOther ends (an injection's argument is smaller). So each is
  // defined and not stuck, and andThenBool gives the strict conjunction's value (ANDSC3's condition).
  rule ctorSym(Sy, _, F:KoreSymbolId) => false requires notBool F in_keys(Sy)
  rule isPlainSym(sym(.KoreSortVars, _, _, _:Bool)) => true   // either keyword (KEYWORD-UNREAD, kore-validate.k "signature by name")
  rule isPlainSym(_) => false [owise]
  rule ctorTerm(_, _, `kore'ElemVar`(_:KoreId, _:KoreSort), B) => B
  rule ctorTerm(Sy, At, `kore'App`(F:KoreSymbolId, .KoreSorts, Ps:KorePatterns), B)
    => ctorSym(Sy, At, F) andThenBool ctorTerms(Sy, At, Ps, B)
  // A conjunction of two patterns, read where both operands are (section 4, "a conjunction"):
  // kk:t234-lhs-and-pred (2) and (3), kompile's form of a left side's term reuse and of #as.
  rule [t234-lhs-and-read]: ctorTerm(Sy, At, \and { _:KoreSort } ( `kore'Patterns`(P1:KorePattern, `kore'Patterns`(P2:KorePattern, .KorePatterns)) ), B)
    => ctorTerm(Sy, At, P1, B) andBool ctorTerm(Sy, At, P2, B)
  // \top in a left side, under a symbol or as a conjunction's operand (section 4, rule
  // t124-lhs-top-match): the whole carrier of its sort (kk:t124-rule-lhs-top (2)).
  rule [t124-lhs-top-read]: ctorTerm(_, _, \top { _:KoreSort } ( ), _) => true
  rule ctorTerm(Sy, At, P:KorePattern, B) => ctorOther(Sy, At, P, B) [owise]   // an injection (section 16), a \dv of a domain the hooks read (H3, section 11), else false
  rule ctorTerms(_, _, .KorePatterns, _) => true
  rule ctorTerms(Sy, At, `kore'Patterns`(P:KorePattern, Ps:KorePatterns), B)
    => ctorTerm(Sy, At, P, B) andThenBool ctorTerms(Sy, At, Ps, B)

  rule allFormed(_, _, .List) => true
  rule allFormed(Sy, At, ListItem(nrule(_, L:KorePattern, R:KorePattern)) Rs)
    => ctorTerm(Sy, At, collHide(Sy, At, lhsTerm(side(L))), true) andBool reqRead(Sy, At, lhsReq(side(L)), lhsTerm(side(L)))
       andBool ensRead(Sy, At, ensSplit(At, side(R)))
       andBool freeVars(side(R), .Set) <=Set freeVars(side(L), .Set)
       andBool allFormed(Sy, At, Rs)
  rule allFormed(Sy, At, ListItem(_) Rs) => allFormed(Sy, At, Rs) [owise]

  // The rules, each with one number: ruleNum's. Where an axiom of t410's or t424's form keeps its
  // form (no other axiom's candidate lies in its interval [N1, N2], so every other number of the
  // sort is below N1 or above N2, and each number of [N1, N2] is smaller than, equal to and larger
  // than the same numbers), any candidate gives the same successors, the same finals and the same
  // answer, the step reading a number only through that order (numLess, and equality in
  // successors). Where its point bears, the number is the decided default's, and the end is the
  // end under that default; where two axioms of the forms bear on each other, each has its
  // default's number. Both forms resolve here, withOwise included: no axiom of the sort is dropped.
  rule ruleList(.List) => .List
  rule ruleList(ListItem(nrule(M:Num, L:KorePattern, R:KorePattern)) Rs)
    => ListItem(rl(ruleNum(M), side(L), side(R))) ruleList(Rs)
  rule ruleList(ListItem(_) Rs) => ruleList(Rs) [owise]

  // ---- the decided defaults of a rule's number (KDEFAULTS, k-rust-a8's ruling, 2026-11-27)
  //
  // Two open points of a rule's number the registry decides: kore.k computes the decided default,
  // in the strict run too, and each choice is one rule below, so that an alternative reading is an
  // edit of that rule in place (MUTATIONS.toml, the "-taken" mutations). Each choice rule carries a
  // label naming its entry and default (t410-priority-default, t424-priority-default-attribute,
  // t424-priority-default-owise), by which a check of the citations finds it. No hypothesis of either
  // entry is read (unsupported:readings-unread).
  //
  // kk:t410-two-priority-attributes, parameter rule-with-two-priorities, default priority-smaller:
  // "The smaller of the stated numbers holds, whatever the order of the attributes". The span's
  // least is the least stated number (section 1, joinSpan), whatever the order of the attributes.
  // owise{}() beside two or more numbers is of this form, 200 among the candidates (t424 reason
  // (6); the row rule-owise-beside-priority: "Owise beside two or more numbers takes
  // rule-with-two-priorities' default"). The alternative: priority-larger (mutation
  // t410-priority-larger-taken: the span's largest).
  //
  // kk:t424-rewrite-owise-beside-another-priority, parameter rule-owise-beside-priority, policy
  // least-candidate, picks priority-attribute and priority-owise: of the candidates n and 200 the
  // least, which is the reading of one mark at each n. Below 200 it is priority-attribute ("The
  // priority attribute's number holds, whatever owise states"); above 200, priority-owise ("owise's
  // number holds, whatever the priority attribute states"). n = 200 is no withOwise (section 1,
  // numOfMarks). Each pick is one rule; its alternative at its n is the other mark's number
  // (mutations t424-priority-owise-taken below 200, t424-priority-attribute-taken above).

  // rule-with-two-priorities: kk:t410-two-priority-attributes#priority-smaller.
  rule [t410-priority-default]: ruleNum(nums(N, _, Sp)) => leastOf(Sp) requires size(N) >=Int 2
  // rule-owise-beside-priority, n < 200: kk:t424-rewrite-owise-beside-another-priority#priority-attribute.
  rule [t424-priority-default-attribute]: ruleNum(withOwise(_, Sp)) => leastOf(Sp) requires numLess(leastOf(Sp), 200)
  // rule-owise-beside-priority, n > 200: kk:t424-rewrite-owise-beside-another-priority#priority-owise.
  rule [t424-priority-default-owise]: ruleNum(withOwise(_, Sp)) => 200 requires numLess(200, leastOf(Sp))
  // One number, no choice: an axiom's one stated number, 50 or 200 by default, and badNum's 50
  // (section 1, candsOf), each the least of its span.
  rule ruleNum(M) => leastOf(spanOf(M)) [owise]

  // The order of the checks at the start's sort S. First which axioms are rules of the step at S
  // (unsupported: a rule with sort variables, an attribute that changes an axiom's standing, a
  // number this definition does not read). Then the open points of t02's conventions at S, each
  // where it bears at S (a sentence of S whose form varies with the point), which leaves the
  // closure at S open, and so the successors of every term of S:
  //   kk:t409-priority-not-numeral, a rule of no number, where another rewrite axiom stands at S
  //     (badBears): its number lies on either side of every other axiom's, so its guard, the
  //     other's and the closure differ (t409 [ruling.kore], "Where it bears"; t02 (1)). The registry
  //     decides the point (default unstated): the rule has a natural number no sentence names, and
  //     each interpretation fixes one. The step reads a rule's number only through its order against
  //     the other numbers at S, so the classes of that order are the theories the text may be, and
  //     the run is made once per class (ruleOrders, rule [t409-unstated-rule]; orders, below the
  //     step's start). Their ends combine as one reading's interpretations, as rule
  //     [t409-unstated-ends] (section 8) has it for an equation: where every class ends alike, that
  //     end; where two differ, the request has no end the same in every model, and is refused
  //     naming kk:t409-priority-not-numeral (orderEnds; k-rust-a8's ruling, KDRULESITE). Before it
  //     prepareAt answered open(kk:t409-priority-not-numeral) here. A union of the classes'
  //     successors is no end: with r unstated beside q at 50, one class ends {r's} and another
  //     {q's}, and no step has both. Alone at S its guard is \bottom under every candidate and the
  //     step runs, with the number spanOf gives it, 50;
  //   kk:t410-two-priority-attributes, a rule stating two numbers, where the order at S differs
  //     between them (another axiom's number in its interval), and
  //     kk:t424-rewrite-owise-beside-another-priority, owise{}()
  //     beside one other number, likewise: no end of their own. The registry decides both
  //     (rule-with-two-priorities, kk:t410-two-priority-attributes#priority-smaller;
  //     rule-owise-beside-priority, kk:t424-rewrite-owise-beside-another-priority#priority-attribute
  //     below 200 and #priority-owise above), so the rule has the default's number (ruleNum) and
  //     the checks below go on. Each default is stated of every axiom of its form, so two such
  //     axioms at S, whose candidates order each other, each have the default's number too, and the
  //     order of the two is the order of those numbers (KD-T400; before it such a pair answered
  //     the ticket unsupported:prio-pair, ticketPrioPair, now retired). Their forms presuppose
  //     that every priority argument is digits only (t410 and t424 [ruling.kore]), so t409 comes
  //     first;
  // A rule with a free set variable (kk:t411-rewrite-free-set-variable) is read first, by section
  // 2a (setVarRules, in prepare): the registry decides t411 (parameter rewrite-free-set-variable,
  // default model-condition), and where the set variable only passes beside the left side the
  // axiom is the rule of its left side's other conjunct (rule [t411-model-condition]); where every
  // occurrence in the left side is under symbols and \and alone, and the right side holds none,
  // the rule with each occurrence a fresh element variable (rule [t411-model-condition-positive],
  // KDALSET); where every occurrence in the left side is the operand of a \not reached through \and
  // alone, and the right side holds none, the rule with each such \not(@X) as \top (rule
  // [t411-model-condition-negative], SINGLESA4); where the set variable only passes beside the right
  // side and the left side holds none, the rule of the right side's other conjunct (rule
  // [t411-model-condition-rhs], RESID). A free set variable left in place is checked before these points and answers its construct ticket,
  // unsupported:setvar-rhs or unsupported:setvar-lhs (setVarTicket), whatever the numbers at S. Before KDROWS3's
  // rule-site ruling it answered open(kk:t411-rewrite-free-set-variable) here, and before
  // SETVARSLICE the construct ticket KK-SETVAR wherever a free set variable stood.
  // The forms slice 1 reads (unsupported otherwise) are checked next, and only then t409's
  // classes: the construct gates hold whatever the rule's number.
  rule badBears(Rs) => anyNum(Rs, badNum) andBool size(Rs) >=Int 2
  rule prepare(_, _, _, Hs, _, S:KoreSort) => stopWith(unsupported(ticketUnbuilt())) requires instStopIn(Hs, S)
  rule [t02-sort-residual]: prepare(_, _, _, Hs, _, S:KoreSort) => stopWith(unsupported(ticketSortVar()))
    requires notBool instStopIn(Hs, S) andBool residSortVarIn(Hs, S)
  rule prepare(Cx, Sy, At, Hs, St, S:KoreSort) => prepareWith(Cx, Sy, At, rhsOnlyRules(St, Sy, setVarRules(Cx, rulesAt(Hs, S))))
    requires notBool instStopIn(Hs, S) andBool notBool residSortVarIn(Hs, S)
  rule prepareWith(Cx, Sy, At, Rs) => lhsFnRetry(Cx, Sy, At, Rs, prepareAt(Sy, At, Rs))
  rule prepareAt(_, _, Rs) => stopWith(unsupported(ticketAttr()))
    requires anyNum(Rs, unreadNum)
  rule prepareAt(_, _, Rs) => setVarStop(Rs)
    requires notBool anyNum(Rs, unreadNum) andBool anySetVar(Rs)
  rule prepareAt(Sy, At, Rs) => unformedRule(Rs, unsupported(gateTicket(rulesGate(Sy, At, Rs))))
    requires notBool anyNum(Rs, unreadNum) andBool notBool anySetVar(Rs)
             andBool notBool allFormed(Sy, At, Rs)
  rule prepareAt(Sy, At, Rs) => ready(ruleList(Rs))
    requires notBool anyNum(Rs, unreadNum) andBool notBool anySetVar(Rs)
             andBool allFormed(Sy, At, Rs) andBool notBool badBears(Rs)
  rule prepareAt(Sy, At, Rs) => ruleOrders(Rs)
    requires notBool anyNum(Rs, unreadNum) andBool notBool anySetVar(Rs)
             andBool allFormed(Sy, At, Rs) andBool badBears(Rs)

  // ---- a function application in a rewrite axiom's left side (kk:t02-step-successors)
  //
  // t02 [ruling.kore] (1) reads a rewrite axiom by its left side as written (App') and (2) by the
  // disjunct G = L of the step, and (3) reads no shape of L: L is a pattern, and at each valuation of
  // each model it denotes the set the semantics gives it. A ground application f(Ts) of a function
  // symbol in L denotes, in each model, f's value at the elements of Ts. So L is read as the
  // term its value is (k-rust-a8's ruling FNLHS on OWEDDIAG-4), at a symbol declared without sort
  // parameters, carrying function{}() and no hook attribute (lhsFnHead), whose arguments are ground
  // terms of the same kind (lhsFnGround):
  //   - by its facts (lhsFnByFacts): where no equation, equality or unread sentence applies f and its
  //     one-value fact is given (oneValueWhy noWhy), f(Ts) is exactly one element that no sentence
  //     names: the shape of section 7's unnamedValue (kk:t13-fn-no-equation's point at one value,
  //     kk:t14-total-no-equation's shape), and the left side keeps it as written. The matcher reads
  //     such an application as it reads an unnamed value in a start (section 4: unnamedSym,
  //     headsAt, sameHead, dvAppMatch's [t14-unnamed-literal-which]): the same term, or a pair the
  //     forced equalities' closure holds, is one element in every model (matched); against another
  //     head it is apart only where apartAt gives noWhy, which at a head carrying function{}() is a
  //     written sentence (apartStated) only, never t396's facts (rule [t396-apart] excludes a symbol
  //     that carries function{}(), constructor{}() beside it or not) or t401's injection fact
  //     (t401Selected excludes function{}(), ctorExcluded); every other verdict is
  //     silentAnswer's undecided, which section 5b splits on or answers as a ticket. So a match is
  //     an inclusion in every model, and a no match a separation in every model: no false value.
  //   - by its value (lhsFnByValue): where an equation, an equality or an unread sentence applies f,
  //     f(Ts) is evaluated at the run's start under the run's readings (the step's lhsReady, section
  //     5) and the left side is read with that value in its place: ev's vals(V) states that f(Ts)
  //     denotes what V denotes, in every model under those readings (section 7), so L and the
  //     substituted L denote one set and every verdict on one is a verdict on the other. Only a
  //     single value V that is itself such a term, its function applications read by their facts
  //     (lhsValueRead), is put in; any other evaluation (no value, several, a stop, a fork, a no
  //     model) keeps the ticket.
  //   - with a variable under f read by its facts, as below (lhsHideGround's note: a witness valuation).
  //   - otherwise (no one-value fact and no equation), with a variable under f read by its value, and
  //     under a collection pattern or another head the gate does not walk, the ticket stays (ticketFnLhs).
  // The gate and allFormed read the left side with each such application hidden (lhsHide: \top,
  // which both read and nothing matches, since the hidden rules are only tested), and only where the
  // gate first answered ticketFnLhs: elsewhere nothing here runs. An equation's argument pattern is
  // read by facts only, at jdgEq (kore-eval.k, eqArgsRead; a8's FORCEDEQ ruling R1); elsewhere
  // lhsGates there keeps the ticket. The alternative, the reading dropped (the
  // ticket everywhere, as before), is mutation t02-lhs-function-unread.
  rule lhsFnRetry(Cx, Sy, At, Rs, stopWith(unsupported(T:String))) => lhsFnRetryBy(Cx, Sy, At, Rs, lhsHideRules(Cx, Sy, At, Rs))
    requires T ==String ticketFnLhs()
  rule lhsFnRetry(Cx, Sy, At, Rs, rightImage(_, _, unsupported(T:String))) => lhsFnRetryBy(Cx, Sy, At, Rs, lhsHideRules(Cx, Sy, At, Rs))
    requires T ==String ticketFnLhs()
  rule lhsFnRetry(_, _, _, _, Pr:Prep) => Pr [owise]
  // The gate's first answer was ticketFnLhs, so no number was unread and no set variable stood
  // (prepareAt's first two rules); hiding an application changes neither, nor badBears.
  rule [t02-lhs-function-read]: lhsFnRetryBy(_, Sy, At, Rs, Hs) => lhsReadyOf(ready(ruleList(Rs)))
    requires allFormed(Sy, At, Hs) andBool notBool badBears(Rs)
  rule lhsFnRetryBy(_, Sy, At, Rs, Hs) => lhsReadyOf(ruleOrders(Rs))
    requires allFormed(Sy, At, Hs) andBool badBears(Rs)
  rule lhsFnRetryBy(_, Sy, At, Rs, Hs) => unformedRule(Rs, unsupported(gateTicket(rulesGate(Sy, At, Hs))))
    requires notBool allFormed(Sy, At, Hs)
  rule lhsReadyOf(ready(L)) => lhsReady(L)
  rule lhsReadyOf(orders(Os)) => orders(lhsReadyAll(Os))
  rule lhsReadyOf(Pr:Prep) => Pr [owise]
  rule lhsReadyAll(.List) => .List
  rule lhsReadyAll(ListItem(ready(L)) Os) => ListItem(lhsReady(L)) lhsReadyAll(Os)
  rule lhsReadyAll(ListItem(O) Os) => ListItem(O) lhsReadyAll(Os) [owise]

  // The heads read: no sort parameters, function{}() and no hook in hook's form (hookForm; another
  // form states nothing, ATTRFORM-2), declared by either keyword (KEYWORD-UNREAD; before, a
  // hooked-symbol answered unsupported:hook-lhs where its twin stepped, c12826 ~ c12827).
  rule lhsFnHead(Sy, At, F:KoreSymbolId)
    => isPlainSym(Sy:Map [ F ] orDefault F) andBool fnAttr(At, F) andBool notBool hookForm(At, F)
    requires F in_keys(Sy)
  rule lhsFnHead(Sy, _, F:KoreSymbolId) => false requires notBool F in_keys(Sy)
  rule lhsFnRead(Cx, Sy, At, F:KoreSymbolId) => lhsFnHead(Sy, At, F) andBool (lhsFnByValue(Cx, F) orBool lhsFnByFacts(Cx, F))
  rule lhsFnByValue(Cx, F:KoreSymbolId)
    => cxEqs(Cx, F) =/=K .List orBool cxEqualities(Cx, F) =/=K .List orBool cxUnread(Cx, F)
  // The one-value fact (oneValueWhy noWhy) is what makes the application one element as an
  // attribute-free constant is (kk:t400-ctor-functional's default one value is read at those). With
  // none the ruling keeps the ticket. That is the interim's caution, not a soundness guard: f(Ts)
  // then holds at most one element (kk:t244-eq-many-valued-no-functional's bound on function{}()),
  // the matcher's verdicts at it are inclusions and written separations as above, and the run
  // carries its definedness as a residual's ([t13-rest]); with the conjunct dropped no false value
  // was measured (FNLHS probes), so no mutation row drops it.
  rule lhsFnByFacts(Cx, F:KoreSymbolId)
    => cxEqs(Cx, F) ==K .List andBool cxEqualities(Cx, F) ==K .List andBool notBool cxUnread(Cx, F)
       andBool oneValueWhy(cxFa(Cx), F) ==K noWhy
  // A ground term of applications the step reads (constructor-like heads, or heads lhsFnRead reads),
  // an injection of a constructor term, or a \dv the hooks read (ctorOther, at no variable).
  rule lhsFnGround(Cx, Sy, At, `kore'App`(F:KoreSymbolId, .KoreSorts, Ps:KorePatterns))
    => lhsFnGroundBy(ctorSym(Sy, At, F) orBool lhsFnRead(Cx, Sy, At, F), Cx, Sy, At, Ps)
  rule lhsFnGround(_, Sy, At, P:KorePattern) => ctorOther(Sy, At, P, false) [owise]
  rule lhsFnGroundBy(true, Cx, Sy, At, Ps) => lhsFnGroundAll(Cx, Sy, At, Ps)
  rule lhsFnGroundBy(false, _, _, _, _) => false
  rule lhsFnGroundAll(_, _, _, .KorePatterns) => true
  rule lhsFnGroundAll(Cx, Sy, At, `kore'Patterns`(P:KorePattern, Ps:KorePatterns))
    => lhsFnGround(Cx, Sy, At, P) andBool lhsFnGroundAll(Cx, Sy, At, Ps)

  // The rules with each read application hidden, for the gate and allFormed only. The walk follows
  // what ctorTerm reads: a conjunction's operands, a constructor-like head's arguments and an
  // injection's; a predicate (the requires, an inner one cutTerm hoists) is left as written, and so is
  // any other head (a collection pattern among them: its parts keep the gate's ticket). The left
  // side's top is read as any other place: what reads a left side's head reads it through match or
  // apartWhy (lhsApart, splitTest, appStepRule), which read a head carrying function{}() as above.
  rule lhsHideRules(_, _, _, .List) => .List
  rule lhsHideRules(Cx, Sy, At, ListItem(nrule(M:Num, L:KorePattern, R:KorePattern)) Rs)
    => ListItem(nrule(M, lhsHide(Cx, Sy, At, L), R)) lhsHideRules(Cx, Sy, At, Rs)
  rule lhsHideRules(Cx, Sy, At, ListItem(I) Rs) => ListItem(I) lhsHideRules(Cx, Sy, At, Rs) [owise]
  rule lhsHide(Cx, Sy, At, P:KorePattern) => lhsHideAt(isPred(P), Cx, Sy, At, P)
  rule lhsHideAt(true, _, _, _, P:KorePattern) => P
  rule lhsHideAt(false, Cx, Sy, At, \and { S:KoreSort } ( Ps:KorePatterns )) => \and { S } ( lhsHideAll(Cx, Sy, At, Ps) )
  rule lhsHideAt(false, Cx, Sy, At, `kore'App`(F:KoreSymbolId, .KoreSorts, Ps:KorePatterns))
    => lhsHideBy(lhsFnRead(Cx, Sy, At, F), Cx, Sy, At, `kore'App`(F, .KoreSorts, Ps))
  rule lhsHideAt(false, Cx, Sy, At, `kore'App`(F:KoreSymbolId, `kore'Sorts`(S1:KoreSort, Ss:KoreSorts), Ps:KorePatterns))
    => lhsHideUnder(injApp(Sy, At, `kore'App`(F, `kore'Sorts`(S1, Ss), Ps)), Cx, Sy, At, `kore'App`(F, `kore'Sorts`(S1, Ss), Ps))
  rule lhsHideAt(_, _, _, _, P:KorePattern) => P [owise]
  rule lhsHideBy(true, Cx, Sy, At, `kore'App`(F:KoreSymbolId, .KoreSorts, Ps:KorePatterns))
    => lhsHideGround(lhsFnGroundAll(Cx, Sy, At, Ps) orBool (lhsFnByFacts(Cx, F) andBool lhsFnOpenAll(Cx, Sy, At, Ps)),
                     `kore'App`(F, .KoreSorts, Ps))
  rule lhsHideBy(_, Cx, Sy, At, `kore'App`(F:KoreSymbolId, .KoreSorts, Ps:KorePatterns))
    => lhsHideUnder(ctorSym(Sy, At, F), Cx, Sy, At, `kore'App`(F, .KoreSorts, Ps)) [owise]
  rule lhsHideUnder(true, Cx, Sy, At, `kore'App`(F:KoreSymbolId, Ss:KoreSorts, Ps:KorePatterns)) => `kore'App`(F, Ss, lhsHideAll(Cx, Sy, At, Ps))
  rule lhsHideUnder(_, _, _, _, P:KorePattern) => P [owise]
  // A variable under the application (owed-miss ledger (20), a8's ruling of 2026-12-15 on THEORY's
  // g6): read where f is read by its facts and each argument is an element variable or a ground
  // term as above, f(X1, .., Xk, Ts). At a valuation ρ, f(..) denotes f's value at ρ's elements
  // (introduction-to-matching-logic.tex:704-715), so L denotes, over all valuations, the union of its
  // instances. The verdicts the matcher gives it are then claims of every model:
  //   - matched(Th): Th binds each Xi to a subterm Ti of the start, one element as the run reads it,
  //     so at the valuation Xi := [Ti] (its sort is f's argument sort, Ti's) L's instance holds the
  //     start's element: the start meets L in every model, by that witness (kk:t02-step-successors
  //     [ruling.kore] (1), (2));
  //   - a non-match is given at f by its arguments only where a fact makes f one way (argsDone's
  //     apartBelow, oneWayBelow: e.g. injective{}() under t801's decided default, which the ground
  //     twin f(b, a) reads alike); without one an apart argument below it is undecided, and sameHead
  //     at an unnamed head answers that silent; against another head apartAt at a head carrying
  //     function{}() gives a written sentence only, which holds at every valuation.
  // Other valuations may meet the start too (f need not be one way: f(b) = f(a) is not excluded), so
  // Th is a witness, not the only valuation. Hiding f(..) here takes each Xi out of the left side the
  // gate reads, so allFormed's freeVars(R) <=Set freeVars(L) and reqRead keep the ticket where the
  // right side or the requires holds an Xi not bound elsewhere in L; and oneBind (section 4) keeps the
  // missing fact's answer where one is read below a symbol no fact makes one way. So the successors
  // are R's set, one whatever the valuation, in every model: st(f(X)) => done steps st(f(a)) to
  // done (control c12305). By value (an equation, an equality or an unread sentence of f) the
  // application with a variable keeps the ticket (lhsValPatBy evaluates ground applications only).
  // The alternative, every variable under f kept as the gate's ticket, is mutation
  // lhs-function-variable-unread (MUTATIONS.toml).
  rule lhsHideGround(true, _) => \top { kitemSort() } ( )
  rule lhsHideGround(false, P:KorePattern) => P
  rule lhsFnOpenAll(_, _, _, .KorePatterns) => true
  rule lhsFnOpenAll(Cx, Sy, At, `kore'Patterns`(`kore'ElemVar`(_:KoreId, _:KoreSort), Ps:KorePatterns)) => lhsFnOpenAll(Cx, Sy, At, Ps)
  rule lhsFnOpenAll(Cx, Sy, At, `kore'Patterns`(P:KorePattern, Ps:KorePatterns))
    => lhsFnGround(Cx, Sy, At, P) andBool lhsFnOpenAll(Cx, Sy, At, Ps) [owise]
  rule lhsHideAll(_, _, _, .KorePatterns) => .KorePatterns
  rule lhsHideAll(Cx, Sy, At, `kore'Patterns`(P:KorePattern, Ps:KorePatterns)) => `kore'Patterns`(lhsHide(Cx, Sy, At, P), lhsHideAll(Cx, Sy, At, Ps))

  // The value put in place of an application read by its value: a ground term as lhsFnGround reads
  // it, every function application in it read by its facts (no further evaluation is owed).
  rule lhsValueRead(Cx, `kore'App`(F:KoreSymbolId, .KoreSorts, Ps:KorePatterns))
    => lhsValueReadBy(ctorSym(cxSy(Cx), cxAt(Cx), F) orBool (lhsFnHead(cxSy(Cx), cxAt(Cx), F) andBool lhsFnByFacts(Cx, F)), Cx, Ps)
  rule lhsValueRead(Cx, P:KorePattern) => ctorOther(cxSy(Cx), cxAt(Cx), P, false) [owise]
  rule lhsValueReadBy(true, Cx, Ps) => lhsValueReadAll(Cx, Ps)
  rule lhsValueReadBy(false, _, _) => false
  rule lhsValueReadAll(_, .KorePatterns) => true
  rule lhsValueReadAll(Cx, `kore'Patterns`(P:KorePattern, Ps:KorePatterns)) => lhsValueRead(Cx, P) andBool lhsValueReadAll(Cx, Ps)

  // t409 at a rule site (KDRULESITE; the comment above prepareAt). One class of the order of the
  // t409 rule's number against the other rules' numbers at S per run, each a ready rule list with
  // that rule at the class's number: one number of each class, as for an equation (numReadings's
  // rule [t409-unstated], whose classes and between this reads): below the least other number
  // where it is above 0, each other number, one between two that leave a gap, one above the
  // largest, and 0. Every rule's number is read only through numLess and equality (ruleList's
  // comment), so the class's number stands for the class. Two or more t409 rules at S have
  // numbers no sentence names whose order against each other varies too, a joint order this does
  // not enumerate: unsupported:non-numeric-rule-priority. The alternatives are edits of rule [t409-unstated-rule]:
  // unread-is-50 (the rule has 50; t409-unread-is-50-taken-rule).
  rule ruleOrders(Rs) => orders(readyAt(Rs, orderNums(Rs))) requires badCount(Rs) <=Int 1
  rule ruleOrders(Rs) => stopWith(unsupported(ticketT409Rules())) requires badCount(Rs) >Int 1
  rule [t409-unstated-rule]: orderNums(Rs) => allInts(classes(sortInts(fixedNums(Rs), .List)) ListItem(0), .List)
  rule fixedNums(.List) => .List
  rule fixedNums(ListItem(nrule(M:Num, _, _)) Rs) => #if M ==K badNum #then fixedNums(Rs) #else ListItem(ruleNum(M)) fixedNums(Rs) #fi
  rule fixedNums(ListItem(_) Rs) => fixedNums(Rs) [owise]
  rule badCount(.List) => 0
  rule badCount(ListItem(nrule(M:Num, _, _)) Rs) => #if M ==K badNum #then 1 #else 0 #fi +Int badCount(Rs)
  rule badCount(ListItem(_) Rs) => badCount(Rs) [owise]
  rule readyAt(_, .List) => .List
  rule readyAt(Rs, ListItem(N:Int) Ns) => ListItem(ready(ruleListAt(Rs, N))) readyAt(Rs, Ns)
  rule readyAt(Rs, ListItem(_) Ns) => readyAt(Rs, Ns) [owise]
  rule ruleListAt(.List, _) => .List
  rule ruleListAt(ListItem(nrule(M:Num, L:KorePattern, R:KorePattern)) Rs, N)
    => ListItem(rl(#if M ==K badNum #then N #else ruleNum(M) #fi, side(L), side(R))) ruleListAt(Rs, N)
  rule ruleListAt(ListItem(_) Rs, N) => ruleListAt(Rs, N) [owise]

  // ---------------------------------------------------------------- 3. the facts the text writes
  //
  // A sentence states what it states whatever the attributes of its symbols carry (kk:t396 reason
  // (3)). These forms, the kompiled ones the entries quote, state the three facts; each is read of
  // a symbol with no sort parameters, its variables distinct element variables:
  //   one value  \exists{R}(V:S, \equals{S, R}(V:S, f{}(X1, ..., Xn))), either side of the equality
  //              (kk:t397 [ruling.kore] basis, kore.txt:47): f has exactly one value at every
  //              argument (introduction-to-matching-logic.tex:960-964);
  //   apart      \not{S}(\and{S}(f{}(X1, ..), g{}(Y1, ..))), f and g two symbols (kk:t396 basis,
  //              kore.txt:16-17 and 23): no element is both an f-term and a g-term;
  //   one way    \implies{S}(\and{S}(f{}(X1, .., Xn), f{}(Y1, .., Yn)), f{}(\and(X1, Y1), ..,
  //              \and(Xn, Yn))) (kk:t396 basis, kore.txt:16): f(x) and f(y) meet only in
  //              f(x and y). A symbol with no argument has it trivially.
  // Any other sentence states no fact the step reads. A sentence carrying simplification is a claim,
  // no sentence of the theory (kk:t217-simp-ens; kk:t396 reason (7)), so it states no fact either.

  // The apart pairs' Set also holds an overload family's pairs and members (ovlPair, ovlMember;
  // section 3b, OVLSLICE), which no apart test reads as apart.
  rule factsOf(.List, Fa) => Fa
  rule factsOf(ListItem(stated(_, P:KorePattern, As)) L, Fa) => factsOf(L, ovlRecord(Fa, P))
    requires notBool claimAttr(As) andBool ovlAxiom(Fa, P, As)   // ovlAxiom reads no simplification either: a claim, no fact
  rule factsOf(ListItem(stated(_, P:KorePattern, As)) L, Fa) => factsOf(L, ovlTopRecord(ovlEqRecord(ovlFnRecord(factOf(Fa, P), P, As), P), P, As))
    requires notBool claimAttr(As) andBool notBool ovlAxiom(Fa, P, As)
  // A claim records nothing toward section 3b's clean test either: it is no sentence of the theory
  // (kk:t217-simp-ens), so it narrows no model of the written text (OVLFIX5b, rule
  // [t407-overload-equal-clean-claims]; section 3b's comment on clean).
  rule [t407-overload-equal-clean-claims]: factsOf(ListItem(stated(_, _:KorePattern, As)) L, Fa) => factsOf(L, Fa)
    requires claimAttr(As)
  rule factsOf(ListItem(_) L, Fa) => factsOf(L, Fa) [owise]

  rule factOf(facts(Fu, Di, In, At, Sy),
              \exists { _:KoreSort } ( `kore'ElemVar`(V:KoreId, S:KoreSort) ,
                \equals { _:KoreSort , _:KoreSort } ( `kore'ElemVar`(V, S) , `kore'App`(F:KoreSymbolId, .KoreSorts, Xs:KorePatterns) ) ))
    => facts(Fu SetItem(F), Di, In, At, Sy)
    requires distinctVars(Xs, SetItem(V)) andBool notBool F in Fu
  rule factOf(facts(Fu, Di, In, At, Sy),
              \exists { _:KoreSort } ( `kore'ElemVar`(V:KoreId, S:KoreSort) ,
                \equals { _:KoreSort , _:KoreSort } ( `kore'App`(F:KoreSymbolId, .KoreSorts, Xs:KorePatterns) , `kore'ElemVar`(V, S) ) ))
    => facts(Fu SetItem(F), Di, In, At, Sy)
    requires distinctVars(Xs, SetItem(V)) andBool notBool F in Fu
  rule factOf(facts(Fu, Di, In, At, Sy),
              \not { _:KoreSort } ( \and { _:KoreSort } ( `kore'Patterns`(`kore'App`(F:KoreSymbolId, .KoreSorts, Xs:KorePatterns),
                `kore'Patterns`(`kore'App`(G:KoreSymbolId, .KoreSorts, Ys:KorePatterns), .KorePatterns)) ) ))
    => facts(Fu, Di |Set SetItem(dpair(F, G)) |Set SetItem(dpair(G, F)), In, At, Sy)
    requires F =/=K G andBool distinctVars(Xs, .Set) andBool distinctVars(Ys, varNames(Xs))
  rule factOf(facts(Fu, Di, In, At, Sy),
              \implies { _:KoreSort } ( \and { _:KoreSort } ( `kore'Patterns`(`kore'App`(F:KoreSymbolId, .KoreSorts, Xs:KorePatterns),
                `kore'Patterns`(`kore'App`(F, .KoreSorts, Ys:KorePatterns), .KorePatterns)) ) ,
                `kore'App`(F, .KoreSorts, Zs:KorePatterns) ))
    => facts(Fu, Di, In |Set SetItem(F), At, Sy)
    requires distinctVars(Xs, .Set) andBool distinctVars(Ys, varNames(Xs)) andBool pairedAnds(Xs, Ys, Zs)
  rule factOf(Fa, P:KorePattern) => factInst(Fa, P) [owise]   // one value at sort arguments (section 16)
  rule distinctVars(.KorePatterns, _) => true
  rule distinctVars(`kore'Patterns`(`kore'ElemVar`(X:KoreId, _:KoreSort), Ps:KorePatterns), Seen)
    => notBool X in Seen andBool distinctVars(Ps, Seen |Set SetItem(X))
  rule distinctVars(_, _) => false [owise]
  // varNames(Ps): the names of the element variables among Ps; any other pattern names none. A
  // KorePatterns is empty or a cons, so one rule holds each shape: the cons whose head is an
  // element variable, else ([owise]) any other cons.
  rule varNames(.KorePatterns) => .Set
  rule varNames(`kore'Patterns`(`kore'ElemVar`(X:KoreId, _:KoreSort), Ps:KorePatterns)) => SetItem(X) |Set varNames(Ps)
  rule varNames(`kore'Patterns`(_:KorePattern, Ps:KorePatterns)) => varNames(Ps) [owise]
  rule pairedAnds(.KorePatterns, .KorePatterns, .KorePatterns) => true
  rule pairedAnds(`kore'Patterns`(X:KorePattern, Xs:KorePatterns), `kore'Patterns`(Y:KorePattern, Ys:KorePatterns),
                  `kore'Patterns`(\and { _:KoreSort } ( `kore'Patterns`(A:KorePattern, `kore'Patterns`(B:KorePattern, .KorePatterns)) ), Zs:KorePatterns))
    => ((A ==K X andBool B ==K Y) orBool (A ==K Y andBool B ==K X)) andBool pairedAnds(Xs, Ys, Zs)
  rule pairedAnds(_, _, _) => false [owise]

  // Why a fact is not known: the answer it leaves (see the head of this section).
  rule whyRank(noWhy) => 0
  rule whyRank(why(unsupported(_))) => 3
  rule whyRank(why(_)) => 0 [owise]
  // The worse of two, one Why whatever the order of the two (worseEv, section 7, combines two
  // answers by the same cases; two tickets by ticketBefore, as here, since a requires' answer is
  // split on as a missing fact's, rule [t14-condreq-verdict]):
  //   - noWhy, a fact known, is the unit;
  //   - two unsupported answers give one of the two tickets. Each is true of the verdict: it rests
  //     on a fact or a construct this definition does not read. An answer names one ticket, the
  //     String of unsupported(T) that is the refusal's reason (answerReason, kink's declared ends),
  //     so both could be carried only in an answer form no declared end reads. A construct's ticket
  //     comes before a missing fact's (factTicket: unsupported:unstated-fact, a fact no sentence states,
  //     and unsupported:eq-silent, which element an unnamed value is; CTORPREM2, k-rust-a8's ruling (3)(a) of
  //     2026-12-02). A missing fact's ticket says that the verdict rests on a fact of the text's
  //     models that no sentence states, which a split (section 5b) or a stand (rule
  //     [t12-ctor-match-fact-stands], section 7) reads as such; a construct's ticket says that the
  //     verdict rests on a sentence or a construct whose meaning kore.k does not know, and that
  //     meaning may leave the text no model. Where both meet, the verdict rests on the construct
  //     too, and reading it as a missing fact alone would split or stand where the construct may
  //     decide otherwise. Within one class, the lesser by String order. The order is total, so the
  //     result is one of the two, the same whatever the order of the operands. Until CTORPREM2 the
  //     lesser by String order across the classes too, so unsupported:unstated-fact hid every
  //     construct ticket after it (mutation worse-fact-hides-construct-taken). Until unsupported:eq-silent the
  //     first operand was kept on a tie, which made the verdict depend on the order of a left
  //     side's arguments or of the rules (worse's folds, below) wherever two tickets met; since an
  //     inspected unnamed value answers unsupported:eq-silent in a match (section 4), it meets
  //     unsupported:unstated-fact there;
  //   - two other Whys: none is built. Every why(A) holds the answer of a fact not known
  //     (oneValueWhy, apartWhy, oneWayWhy) or of a match left undecided by one (undecided(A), whose
  //     A is one of those or unsupported(..)), so A is unsupported(..). Two such
  //     others give one Why only where they are the same; otherwise the construct this definition
  //     does not read, unsupported (ticketUnbuilt), in either order.
  rule worse(noWhy, W) => W
  rule worse(why(A:Answer), noWhy) => why(A)
  rule worse(why(unsupported(T1)), why(unsupported(T2))) => why(unsupported(T1)) requires ticketBefore(T1, T2)
  rule worse(why(unsupported(T1)), why(unsupported(T2))) => why(unsupported(T2)) requires notBool ticketBefore(T1, T2)
  // Whether T1 is kept over T2: a construct's ticket before a missing fact's, else the lesser String
  // (T1 itself where the two are one). One test and its negation guard the two rules above.
  rule [worse-construct-before-fact]: ticketBefore(T1:String, T2:String)
    => (factTicket(T2) andBool notBool factTicket(T1)) orBool ((factTicket(T1) ==Bool factTicket(T2)) andBool notBool T2 <String T1)
  rule factTicket(T:String) => T ==String ticketUnstated() orBool T ==String ticketSilent()
  rule worse(why(A1:Answer), why(A2:Answer)) => why(A1) requires whyRank(why(A1)) >Int whyRank(why(A2))
  rule worse(why(A1:Answer), why(A2:Answer)) => why(A2) requires whyRank(why(A1)) <Int whyRank(why(A2))
  // The rule below is the equal-rank case of two Whys not unsupported (rank 3), which the rules
  // above take: both of rank 0, why(A) with A of another form. It is not
  // reached from the matcher's merges (KEYSORDER5, k-rust-a8's ruling of 2026-12-01: mergeSub and
  // merged at equal rank must be commutative). mergeSub's Whys come from what addMatch, conflict and
  // valuesIn feed it: a match's undecided(A) and the facts' Whys. Every Why and undecided the
  // matcher and the facts build is written why(unsupported(..)),
  // undecided(unsupported(..)) or with silentAnswer(), itself unsupported(..); every other why(A) or
  // undecided(A) they build carries an A taken from one of those (worse, mAdd, headsApart, argsDone,
  // andDone, collDone, litMatch, fnBoundSome, substHead, rmGuardBy keep or pass one on). So at equal
  // rank mergeSub meets two unsupported answers (the lesser ticket), which is commutative, never
  // this rule. (Outside the matcher, reqStopBy turns any evStop(A) of a
  // requires clause into undecided(A), and relevantWhy folds those by worse: two such A of rank 0,
  // two unwritable(..), would meet this rule there, the same in either order.)
  rule worse(why(A1:Answer), why(A2:Answer)) => #if A1 ==K A2 #then why(A1) #else why(unsupported(ticketUnbuilt())) #fi [owise]
  // One value: a written sentence, or a symbol kk:t400-ctor-functional's reader's test selects,
  // under its default one-value (oneValueStated, below); injectiveOneValue (below) is false under
  // kk:t493-injective-attribute-alone's default injectivity-unless-equated, which states no value
  // count, and is kept as G's part so that the reading unique-output is one edit. Only then
  // functional{}() alone, which states the one value under kk:t397-functional-attribute-alone's
  // default functional-axiom (section 3, "the decided defaults"; registry row t397, reading
  // functional-axiom). The four rules read one guard G, oneValueStated(..) orBool
  // injectiveOneValue(..): the first holds where G holds; the other three where it does not, the
  // second where the symbol carries functional{}(), the third where it does not and is no total
  // function symbol (totalFunction), and the fourth, [t465-total-function-one-value], where it does
  // not and is one. So exactly one rule applies to each symbol whatever G computes, and so under each
  // -taken mutation of t400, t493, t397 and t465 too, which edits G's parts or a rule's right side
  // and no guard.
  // G's third part, fcOneHeld: a one-value fact the forced equalities derive (rule
  // [forcedeq-one-value-read]; kore-step.k, "derived one-value facts", a8's FORCEDEQ ruling (1a),
  // (1b)). Each such fact holds in every model of the text, so it is read as a written one is: a
  // premise that the nullary symbol's term is one element, never a spelling of that term.
  rule [forcedeq-one-value-read]: fcOneHeld(Fu:Set, F:KoreSymbolId) => fcOne(F) in Fu
  rule oneValueWhy(facts(Fu, _, _, At, Sy), F:KoreSymbolId) => noWhy
    requires oneValueStated(F in Fu, Sy, At, F) orBool injectiveOneValue(At, F) orBool fcOneHeld(Fu, F)
  rule [t397-functional-attribute-meaning]: oneValueWhy(facts(Fu, _, _, At, Sy), F:KoreSymbolId) => noWhy
    requires notBool (oneValueStated(F in Fu, Sy, At, F) orBool injectiveOneValue(At, F) orBool fcOneHeld(Fu, F)) andBool symHas(At, F, #token("functional", "KoreId"))
  // One value unstated: outside kk:t423-unstated-fact-conditional-end's ruling (its reason (7)).
  // At a symbol of kk:t801-injective-function-symbol's point too: its default
  // injectivity-unless-equated "states no value at any argument" (KCore rel53), so injective{}()
  // gives no one value there (unique-output, which states it, is an alternative).
  rule oneValueWhy(facts(Fu, _, _, At, Sy), F:KoreSymbolId) => why(unsupported(ticketUnstated()))
    requires notBool (oneValueStated(F in Fu, Sy, At, F) orBool injectiveOneValue(At, F) orBool fcOneHeld(Fu, F)) andBool notBool symHas(At, F, #token("functional", "KoreId"))
             andBool notBool totalFunction(Sy, At, F)
  // kk:t465-total-with-function (settled, form means): a symbol declared with the function attribute
  // and total{}() has exactly one value at every argument (function{}() the upper bound, total{}()
  // the lower; the pattern equation of a total function, introduction-to-matching-logic.tex:960-964),
  // so its one-value fact is stated where no written sentence, t400's default, injectiveOneValue or
  // functional{}() gives it already. The alternative (mutation t465-no-value-taken) states nothing here.
  rule [t465-total-function-one-value]: oneValueWhy(facts(Fu, _, _, At, Sy), F:KoreSymbolId) => noWhy
    requires notBool (oneValueStated(F in Fu, Sy, At, F) orBool injectiveOneValue(At, F) orBool fcOneHeld(Fu, F)) andBool notBool symHas(At, F, #token("functional", "KoreId"))
             andBool totalFunction(Sy, At, F)
  // Which symbols t465 reaches (k-rust-a8's ruling of 2026-12-02 05:00, existence basis (e)): the
  // attributes function{}() and total{}() are read through kk:t405-hook-attribute [ruling.kore] (1)'s
  // bridge, as conventions of the text's theory keyed on the attribute strings and the declaration's
  // signature, never on whether a hook is present or which tool wrote the text. So a symbol declared
  // with no sort parameters, the function attribute (fnAttr, by name) and total{}() has the one-value
  // fact whether or not it carries hook{}(), keyword hooked-symbol or symbol alike. At a hooked one the
  // hook gives the library operation wherever K's text states its value (kk:t405-hook-attribute, A),
  // and at an argument no sentence describes, total's at-least-one with function's at-most-one make
  // the application one unnamed value: kk:t296-total-silent-hook's point at a total hooked symbol (as
  // kk:t725-float-exp-sin-cos-atan (4) reads it), not kk:t468-rand-uuid-results's, which takes a hooked
  // symbol that is not total (kk:t405-hook-attribute (14)). The hook readers' unnTotal and
  // declSilentEv read this Why, so every hDeclSilent site (section 9) answers the unnamed value there.
  // A symbol declared with sort parameters is left to oneValueAt's instance rules, as before. The alternative (mutation t465-hooked-left-out-taken): totalFunction at fnSym's symbols
  // alone, the hooked ones left to a written one-value sentence, else t468's rest (the reading before
  // this ruling, a8's existence ruling of 2026-11-30 as worded at 23:50, withdrawn).
  rule totalFnAttrs(At, F:KoreSymbolId) => fnAttr(At, F) andBool symHas(At, F, #token("total", "KoreId"))
  rule [t465-bridge-attributes-signature]: totalFunction(Sy, At, F:KoreSymbolId)
    => unparamSym(Sy:Map [ F ] orDefault F) andBool totalFnAttrs(At, F)
    requires F in_keys(Sy)
  rule totalFunction(Sy, _, F:KoreSymbolId) => false requires notBool F in_keys(Sy)
  rule unparamSym(sym(.KoreSortVars, _, _, _)) => true
  rule unparamSym(_) => false [owise]
  // Apart: a written sentence, or ctorApart (below: both symbols carry constructor{}() and neither
  // is a unit cell or a law cell, rule 5's patterns (a) and (c), under kk:t396-ctor-attribute-alone's
  // default constructors-unless-equated). Two rules, one the negation of
  // the other's guard, at two symbols not both of overload families; the third rule takes those
  // (section 3b, rule [t407-family-apart-uncovered]). A match asks it through apartAt (section
  // 18), which first reads kk:t401-inj-ctor-distinct (1) where one head is an injection at its sorts.
  // A constructor Q overloading a function whose overload equality is read (ovlFnHead(Q), section
  // 3b, ovlFnRecord) is apart from another symbol only by a written sentence, never by t396's
  // default (ctorApartAt): the overload equality makes Q's covered terms the right side's elements,
  // which the default does not see. A written sentence \not(\and(Q(..), G(..))) holds at every
  // valuation (every written axiom does, and no reading of t330 narrows one; k-rust-a8, 2026-12-03,
  // T330FIX), so it states Q's terms apart from G's at every argument, the covered ones included,
  // and the pair is apart in every model of the text. Where the overload equality makes a covered
  // Q-term G's element too, the text has no model (c1810's capGas(inj(z)) = capN(z) = inf beside
  // capGas apart from inf) and every end holds there (OBLIGATIONS.md T3, "Consequence"): whether the
  // text has a model is P3, which kore.k does not decide (P3CUT5, 2026-12-10). An unwritten pair at
  // such a Q is the unstated fact.
  // A member of an overload family is apart by no t396 fact (ctorApartAt, rule
  // [t396-members-left-out], T396MEM): against a constructor outside every family it is apart only
  // by t407's overload-equal in a meet-closed family (ovlOutsideApart, section 3b, rule
  // [t407-overload-equal-outside]); in a family whose meet closure is not decided the verdict is
  // unsupported:overload-uncovered (apartTicket), and in one decided not meet-closed the unstated fact.
  rule apartWhy(facts(Fu, Di, In, At, Sy), F:KoreSymbolId, G:KoreSymbolId) => noWhy
    requires notBool ovlBoth(Di, F, G)
             andBool (apartStated(Fu, Di, At, F, G) orBool ovlOutsideApart(facts(Fu, Di, In, At, Sy), F, G))
  // The interim answer to kk:t423-unstated-fact-conditional-end's ruled end (a conditioned finals
  // list, which no executor emits before its normal form is ruled, ../SCHEMA.md 2.3).
  rule apartWhy(facts(Fu, Di, In, At, Sy), F:KoreSymbolId, G:KoreSymbolId) => why(unsupported(apartTicket(facts(Fu, Di, In, At, Sy), F, G)))
    requires notBool ovlBoth(Di, F, G)
             andBool notBool (apartStated(Fu, Di, At, F, G) orBool ovlOutsideApart(facts(Fu, Di, In, At, Sy), F, G))
  rule apartStated(Fu, Di, At, F:KoreSymbolId, G:KoreSymbolId)
    => carrierApart(Fu, Di, At, F, G) orBool t818Pair(F, G) in Fu
  rule carrierApart(Fu, Di, At, F:KoreSymbolId, G:KoreSymbolId)
    => dpair(F, G) in Di orBool (ctorApartAt(Fu, At, F, G) andBool notBool ovlFnHead(F) in Di andBool notBool ovlFnHead(G) in Di)

  // ---- an anywhere symbol apart by root class (ANYWHERE2; kk:t818-kore-anywhere-apart, decided
  // congruence-apart). At a symbol F with neither function{}() nor constructor{}() that heads the
  // left side of an equation carrying the axiom attribute anywhere{}(), the default states two
  // ground terms built from F and the sort's constructors one element where the congruence the
  // anywhere equations generate relates them, and apart where it does not. That congruence changes
  // a term's root head only by an equation applied at the root (a step below the root keeps it),
  // and an equation's two sides have fixed roots where both are applications. So every term
  // related to an F-term has its root in R(F), the closure of {F} under "the other side's root, of
  // an equation one side of which has this root" (t818 (7)); a constructor C outside R(F) heads no
  // term related to any F-term, and C's terms are apart from F's in every model of the default,
  // whatever functions below the roots compute. The closure is t818 (7)'s: R(F) is built through the
  // side roots of the equations carrying the axiom attribute anywhere{}() (anySidesOf), the
  // equations whose congruence the default speaks of; an anywhere equation with a requires joins it
  // as if it had none, which can only enlarge R(F). The default states each pair the congruence does
  // not relate apart, one sentence per pair (t818 (5)), so a pair recorded where another written
  // sentence (a function's or a projection's equation, an equation applying F below a root or in a
  // premise beside a one way or a law at the symbol above) would equate the two leaves the text
  // with no model under the default, where every end holds (OBLIGATIONS.md, "Consequence"); such a
  // sentence bounds nothing here, and no pair is withheld for it (DEEPREVIEW K131, K07-01).
  // R(F) bounds nothing, and no pair is recorded for F, where t818 (7) makes R unbounded
  // (anySidesBound, anyRootsFree, anyLawFree): an anywhere equation that may hold F's terms (at F's
  // result sort or a sort variable) with a side of no head (a variable, a \dv, a connective), which
  // may be any term of the sort (g(X) = X beside g(f(X)) = g(a) relates f(b) to a); an anywhere
  // equation at another sort with a side of no head and the other rooted in R(F), or with neither
  // side a head; a member of R(F) that is a function, hooked symbol, an injection, an overloaded
  // symbol, or one carrying unit or idem; and a symbol of F's result sort carrying unit or idem,
  // whose law D(t, e) = t is such a side of no head. t818 (7) names no macro or alias symbol, and
  // K's macro and alias attributes state nothing here (a8's MACRO-UNREAD: anyRootsFree, below).
  // The partners: a symbol of F's
  // result sort carrying constructor{}(), whatever its declaration's anywhere{}() (which states
  // nothing, t818 (4), kk:t490-anywhere-symbol-attribute; K07-02), with no unit
  // or idem law, no law cell (equatedSym) and no overload. Two evaluated anywhere symbols are no
  // partners (the convention speaks of one such symbol and the constructors); an injection's image,
  // F's one way and a constructor inside R(F) are not read here and keep the unstated fact's ticket.
  // The pairs are recorded in Fu, once the facts are complete (ctxWith), as t818Pair(F, C) and
  // t818Pair(C, F); apartStated reads them. Alternative: written-only, t818-written-only-taken
  // (no pair recorded: the apartness is unstated).
  rule t818Record(St, facts(Fu, Di, In, At, Sy)) => recordSides(St, anySidesOf(St, At), facts(Fu, Di, In, At, Sy))
  rule t818Record(_, Fa) => Fa [owise]
  // t818 (5),(7). Only a single anywhere equation, and only a
  // tautology on a constructor constant. Membership fixes the argument,
  // so the two sides coincide at every applicable instance. Check every
  // anywhere axiom, even one whose sides anySidesOf did not recognize.
  rule recordSides(St, Ss, Fa) => identityOnly(anywhereAxioms(St), t818With(Ss, Fa)) requires size(Ss) ==Int 2
  rule recordSides(_, Ss, Fa) => t818With(Ss, Fa) [owise]
  rule anywhereAxioms(ListItem(stated(_, P:KorePattern, As)) St) => ListItem(P) anywhereAxioms(St)
    requires anywhereMark(As) andBool senInTheory(As)
  rule anywhereAxioms(ListItem(_) St) => anywhereAxioms(St) [owise]
  rule anywhereAxioms(.List) => .List
  rule identityOnly(ListItem(\implies { _:KoreSort } ( P:KorePattern , Q:KorePattern )), Fa)
    => identitySide(conjNoTop(P), conjNoTop(Q), Fa)
  rule identityOnly(_, Fa) => Fa [owise]
  rule identitySide(ListItem(\in { _:KoreSort , _:KoreSort } ( V:KoreElemVar , `kore'App`(C:KoreSymbolId, .KoreSorts, .KorePatterns) )),
                    ListItem(\equals { _:KoreSort , _:KoreSort } ( `kore'App`(F:KoreSymbolId, .KoreSorts, `kore'Patterns`(V, .KorePatterns)) , R:KorePattern )),
                    facts(Fu, Di, In, At, Sy))
    => facts(Fu |Set SetItem(identityAt(F)), Di, In, At, Sy)
    requires R ==K `kore'App`(F, .KoreSorts, `kore'Patterns`(`kore'App`(C, .KoreSorts, .KorePatterns), .KorePatterns))
     andBool t818Pair(F, C) in Fu andBool oneValueWhy(facts(Fu, Di, In, At, Sy), C) ==K noWhy
     andBool anyRootsFree(ListItem(F) ListItem(C), Fu, At)
     andBool notBool lawAttr(At, F, #token("assoc", "KoreId")) andBool notBool lawAttr(At, F, #token("comm", "KoreId"))
  // EQORD round 2 (ledger (37)): the premise \in(C, X), the variable second. \in(P, Q) is
  // \ceil(\and(P, Q)) (kk:t746-definedness-equality-membership [ruling] (1)) and \and is
  // commutative, so it holds exactly where \in(X, C) does; a premise is no equation axiom's
  // conclusion of kk:t12's form, where alone a8's ruling of 2026-12-14 (corrected the same day)
  // makes operand order positional. The rule writes the variable first and reads it by the rule
  // above, keyed on which operand is the variable. Before, the mirror was read as no identity
  // (native/controls/c11789-anywhere-identity-plain-variable-first against
  // c11792-anywhere-identity-plain-variable-second). The
  // alternative, the written order alone (mutation identity-premise-written-order), is kore.k
  // before this rule.
  rule [identity-premise-variable-second]: identitySide(ListItem(\in { S1:KoreSort , S2:KoreSort } ( `kore'App`(C:KoreSymbolId, .KoreSorts, .KorePatterns) , V:KoreElemVar )), Q:List, Fa)
    => identitySide(ListItem(\in { S1 , S2 } ( V , `kore'App`(C, .KoreSorts, .KorePatterns) )), Q, Fa)
  // The conclusion \equals(F(C), F(V)), the bound side second (a8's ruling ANYKEY of 2026-12-15).
  // The premise binds V, so the matched side is F(V), whichever operand it is written; \equals is
  // symmetric (kk:t746-definedness-equality-membership [ruling] (1)) and the anywhere head has no
  // ordering sibling (no kk:t12 form), so \equals(F(C), F(V)) states the tautology the rule above
  // reads. The rule writes the bound side first and reads it by the rule above. Before, the mirror
  // was read as no identity and the key's pair kept its ticket where its twin is read
  // (native/controls/c11789-anywhere-identity-plain-variable-first against
  // c11816-anywhere-identity-bound-side-second). The alternative,
  // the written order alone (mutation identity-bound-side-written-order), is kore.k before ANYKEY.
  rule [identity-bound-side-second]: identitySide(ListItem(\in { S1:KoreSort , S2:KoreSort } ( V:KoreElemVar , `kore'App`(C:KoreSymbolId, .KoreSorts, .KorePatterns) )),
                    ListItem(\equals { S3:KoreSort , S4:KoreSort } ( `kore'App`(F:KoreSymbolId, .KoreSorts, `kore'Patterns`(`kore'App`(C, .KoreSorts, .KorePatterns), .KorePatterns)) ,
                                                                    `kore'App`(F, .KoreSorts, `kore'Patterns`(V, .KorePatterns)) )), Fa)
    => identitySide(ListItem(\in { S1 , S2 } ( V , `kore'App`(C, .KoreSorts, .KorePatterns) )),
                    ListItem(\equals { S3 , S4 } ( `kore'App`(F, .KoreSorts, `kore'Patterns`(V, .KorePatterns)) , `kore'App`(F, .KoreSorts, `kore'Patterns`(`kore'App`(C, .KoreSorts, .KorePatterns), .KorePatterns)) )), Fa)
  rule identitySide(_, _, Fa) => Fa [owise]
  rule t818With(Ss, facts(Fu, Di, In, At, Sy)) => facts(Fu |Set t818Pairs(Ss, anyKeys(Ss), Fu, At, Sy), Di, In, At, Sy)
  rule t818With(_, Fa) => Fa [owise]
  rule anySidesOf(.List, _) => .List
  // The sentences are read through the closures every reader of an axiom reads (closedSen: a
  // \forall, a body \and(φ, \top)), then a premise \implies(P, C), then C's equality conjuncts.
  // Only \equals supplies sides and a possible key (t493, injectivity-unless-equated).
  // Membership states overlap (t746 (1)). Even a singleton on the left may meet
  // a larger set on the right, as in c8666, and no t818 apartness follows.
  // Only an equation carrying the axiom attribute anywhere{}() is read (t818 (7), K07-01, above).
  rule [t818-anywhere-sides-only]: anySidesOf(ListItem(stated(_, P:KorePattern, As)) L, At)
    => anySentence(closedSen(P), true, At) anySidesOf(L, At)
    requires anywhereMark(As) andBool senInTheory(As)   // READORD: a claim (simplification{}(), on any axiom; ruling Q65) is no sentence of the theory and supplies no key
  rule anySidesOf(ListItem(_) L, At) => anySidesOf(L, At) [owise]
  rule anySentence(\implies { _:KoreSort } ( Pr:KorePattern , C:KorePattern ), K:Bool, At) => anyConcl(closedSen(C), K, ListItem(Pr), symsIn(Pr), At)
  rule anySentence(P:KorePattern, K:Bool, At) => anyConcl(P, K, .List, .Set, At) [owise]
  rule anyConcl(\equals { S:KoreSort , _:KoreSort } ( A:KorePattern , B:KorePattern ), K:Bool, Pr, Hs, At)
    => anyConclBy(anyBinds(Pr, andTop(A)), anyBinds(Pr, andTop(B)), andTop(A), andTop(B), S, K, Hs, At)
  rule anyConcl(\and { _:KoreSort } ( Ps:KorePatterns ), K:Bool, Pr, Hs, At) => anyConcls(Ps, K, Pr, Hs, At)
  rule anyConcl(_, _, _, _, _) => .List [owise]
  rule anyConcls(.KorePatterns, _, _, _, _) => .List
  rule anyConcls(`kore'Patterns`(P:KorePattern, Ps:KorePatterns), K:Bool, Pr, Hs, At) => anyConcl(closedSen(P), K, Pr, Hs, At) anyConcls(Ps, K, Pr, Hs, At)
  // The side t818's key reads (a8's ruling ANYKEY of 2026-12-15). t818's convention speaks of the
  // symbol the anywhere equations rewrite, its terms apart except where the congruence those
  // equations generate relates them (t818 (5)); the congruence is symmetric, generated by each
  // instance of the two sides alike (t818 (3), (7): "read in either direction"), and the anywhere
  // head is no function symbol, so the sentence is no equation axiom of kk:t12's form and has no
  // ordering sibling (DECISIONS 1149, 2199). \equals(A, B) and \equals(B, A) state one theory
  // (kk:t746-definedness-equality-membership [ruling] (1)), so the key may not be read off operand
  // position. It is the head of the side the equation's premise binds, its matched side: the side
  // whose arguments hold the variable operand of each of the premise's \in conjuncts (anyBinds;
  // kompile writes X0 in T for the left side's argument X0, t491's kore.txt:462-479, and \in(T, X)
  // states the same, rule [anywhere-premise-either-order]). Exactly one side bound: its head is the
  // key, whichever operand it is written (rule [anywhere-key-bound-side-second] reads the mirror).
  // No single side bound (no premise binds anything, or both sides are bound): where the two sides
  // have one head, that head is the key, written either way; otherwise no side is the matched one,
  // no key is given, and what the key would decide keeps its ticket (rule
  // [anywhere-key-unbound-one-head]: a ground f(a) = c under \top keyed f before, and answered
  // st(f(b)) final where the model f(b) = a steps it; no control holds this yet, since kayo's
  // boundary reads the key off the left operand and judges such a text Inside, so its ticket is owed). The aside the equation gives is the same in both orders
  // (anySideBound, anyNamedBound and rootNext read the two roots alike). Before, the key was the
  // head of the left operand, so \in(X0, a) -> \equals(c, f(X0)) gave no key where its mirror keys
  // f (native/controls/c5787-anywhere2-t818-root-class-apart against
  // c11815-anywhere-key-bound-side-second). The alternative, the
  // key read off the left operand (mutation anywhere-key-left-operand, an edit of rule
  // [anywhere-key-bound-side-second]), is kore.k before ANYKEY.
  rule anyConclBy(true, false, A:KorePattern, B:KorePattern, S:KoreSort, K:Bool, Hs, At) => anyConclAt(A, B, S, K, Hs, At)
  rule [anywhere-key-bound-side-second]: anyConclBy(false, true, A:KorePattern, B:KorePattern, S:KoreSort, K:Bool, Hs, At) => anyConclAt(B, A, S, K, Hs, At)
  rule [anywhere-key-unbound-one-head]: anyConclBy(_, _, A:KorePattern, B:KorePattern, S:KoreSort, K:Bool, Hs, At)
    => anyConclAt(A, B, S, K andBool anyOneHead(A, B), Hs, At) [owise]
  rule anyOneHead(`kore'App`(F:KoreSymbolId, _:KoreSorts, _:KorePatterns), `kore'App`(G:KoreSymbolId, _:KoreSorts, _:KorePatterns)) => F ==K G
  rule anyOneHead(_, _) => false [owise]
  // A side binds the premise where it is an application and every \in conjunct of the premise has
  // a bare element variable operand among the side's argument variables (varNames, the names
  // anyPremise asks), in either operand order. A conjunct of another form (\top, a requires'
  // \equals) binds nothing and asks nothing. No premise (a bare equation) binds every application.
  rule anyBinds(.List, `kore'App`(_:KoreSymbolId, _:KoreSorts, _:KorePatterns)) => true
  rule anyBinds(ListItem(P:KorePattern), `kore'App`(_:KoreSymbolId, _:KoreSorts, Ts:KorePatterns)) => anyBindsIn(P, varNames(Ts))
  rule anyBinds(_, _) => false [owise]
  rule anyBindsIn(\and { _:KoreSort } ( .KorePatterns ), _) => true
  rule anyBindsIn(\and { S:KoreSort } ( `kore'Patterns`(P:KorePattern, Ps:KorePatterns) ), Xs) => anyBindsIn(P, Xs) andBool anyBindsIn(\and { S } ( Ps ), Xs)
  rule anyBindsIn(\in { _:KoreSort , _:KoreSort } ( P:KorePattern , Q:KorePattern ), Xs) => anyVarIn(P, Xs) orBool anyVarIn(Q, Xs)
  rule anyBindsIn(_, _) => true [owise]
  rule anyVarIn(`kore'ElemVar`(X:KoreId, _:KoreSort), Xs) => X in Xs
  rule anyVarIn(_, _) => false [owise]
  // Every anywhere equation's roots, sort and symbols below its roots or in its premise (aside), and
  // akey(F) beside one whose matched side F heads (anyConclBy, above), F carrying neither function{}()
  // nor constructor{}():
  // the keys of t818's convention ([default] reason, the congruence-apart statement), the axiom
  // attribute and the head's attributes; the declaration's anywhere{}() states nothing (t818 (4),
  // kk:t490-anywhere-symbol-attribute) and is not read (K07-02).
  rule [t818-anywhere-key]: anyConclAt(`kore'App`(F:KoreSymbolId, .KoreSorts, Ts:KorePatterns), B:KorePattern, S:KoreSort, true, Hs, At)
    => ListItem(aside(anyRoot(F), anyRootOf(B), S, Hs |Set symsInAll(patList(Ts)) |Set anyBelow(B))) ListItem(akey(F))
    requires notBool fnAttr(At, F) andBool notBool symHas(At, F, #token("constructor", "KoreId"))
  rule anyConclAt(A:KorePattern, B:KorePattern, S:KoreSort, _, Hs, _)
    => ListItem(aside(anyRootOf(A), anyRootOf(B), S, Hs |Set anyBelow(A) |Set anyBelow(B))) [owise]
  rule anyBelow(`kore'App`(_:KoreSymbolId, _:KoreSorts, Ps:KorePatterns)) => symsInAll(patList(Ps))
  rule anyBelow(P:KorePattern) => symsIn(P) [owise]
  rule anyRootOf(`kore'App`(H:KoreSymbolId, _:KoreSorts, _:KorePatterns)) => anyRoot(H)
  rule anyRootOf(_) => anyNoRoot [owise]
  rule anyKeys(L) => anyKeysOf(L, .Set)
  rule anyKeysOf(.List, _) => .List
  rule anyKeysOf(ListItem(akey(F:KoreSymbolId)) L, S) => ListItem(F) anyKeysOf(L, S |Set SetItem(F)) requires notBool F in S
  rule anyKeysOf(ListItem(_) L, S) => anyKeysOf(L, S) [owise]
  // R(F) bounds the terms related to F's where no anywhere equation that may hold F's terms (its
  // sort F's result sort, or a sort variable) has a side with no head (a variable or \dv side may
  // be any term of the sort, F's included, so g(X) = X with g(f(X)) = g(a) relates f(b) to a); an
  // anywhere equation at another sort with a side with no head bounds nothing where its other root
  // is in R(F). The symbols below the roots and in the premise (aside's Set) bound nothing: a
  // step below the root keeps the head, and t818 (7) builds R from the side roots alone, "whatever
  // the functions below the sides' roots compute" (K07-01, above).
  // t818 (7). A function or overloaded root can stand for any head of its
  // sort, even outside the syntactic class. Check both roots of every
  // compatible pair before using the class. A headless side already
  // fails anySideBound at that sort. Sort schemas can meet at an instance.
  rule anySidesBound(.List, _, _, _, _) => true
  rule anySidesBound(ListItem(aside(A:AnyRoot, B:AnyRoot, S:KoreSort, Hs:Set)) L, R, SF:KoreSort, Fu, At)
    => anySideBound(A, B, S, Hs, R, SF)
       andThenBool (notBool anySortAt(S, SF) orElseBool anyNamedBound(A, B, Fu, At))
       andThenBool anySidesBound(L, R, SF, Fu, At)
  rule anySidesBound(ListItem(_) L, R, SF:KoreSort, Fu, At) => anySidesBound(L, R, SF, Fu, At) [owise]
  rule anyNamedBound(anyRoot(F:KoreSymbolId), anyRoot(G:KoreSymbolId), Fu, At) => anyRootsFree(ListItem(F) ListItem(G), Fu, At)
  rule anyNamedBound(_, _, _, _) => false [owise]
  rule anySideBound(anyNoRoot, anyNoRoot, _, _, _, _) => false
  rule anySideBound(anyNoRoot, anyRoot(H:KoreSymbolId), S:KoreSort, _, R, SF:KoreSort) => notBool H in R andBool notBool anySortAt(S, SF)
  rule anySideBound(anyRoot(H:KoreSymbolId), anyNoRoot, S:KoreSort, _, R, SF:KoreSort) => notBool H in R andBool notBool anySortAt(S, SF)
  rule [t818-two-roots-bound]: anySideBound(anyRoot(_), anyRoot(_), _, _, _, _) => true
  rule anySortAt(S:KoreSort, SF:KoreSort) => S ==K SF orElseBool njSortMayBe(S, SF) orElseBool njSortMayBe(SF, S)
  // A unit or idem law at a symbol D of F's result sort relates D(t, ..) to t itself (as g(X) = X
  // does): no pair is recorded for F where such a symbol is declared.
  rule anyLawFree(.List, _, _, _) => true
  rule anyLawFree(ListItem(H:KoreSymbolId) L, At, Sy, SF:KoreSort)
    => notBool ((unitAttr(At, H) orBool lawAttr(At, H, #token("idem", "KoreId")))
                andBool H in_keys(Sy) andBool resultAt(Sy, H) ==K SF)
       andBool anyLawFree(L, At, Sy, SF)
  rule anyLawFree(ListItem(_) L, At, Sy, SF:KoreSort) => anyLawFree(L, At, Sy, SF) [owise]
  // A member of R(F) bounds nothing where t818 (7) leaves R unbounded at it (a function, an
  // overloaded symbol, one carrying unit or idem; a hook in hook's form, hookForm, ATTRFORM-2). K's macro and alias
  // attributes (macro, macro-rec, alias'Kywd', alias-rec) are no clause of t818 (7) and are not read
  // here in any form: kk:t166-macro is a frontend entry (K applies macro rules during compilation,
  // user_manual.md:1265-1271), no entry gives the four a reading at t818's classes, so by a8's
  // ATTR-UNREAD each states nothing there and a root carrying one is read as its twin without it
  // (a8's ruling MACRO-UNREAD of 2026-12-15, superseding the withholding ruling under blind round 3's
  // B3TM-02). native/controls/c12912 and c12913 (c5787's text with macro{}(), and with
  // alias'Kywd'{}(), on the class member c) owe c5787's value. Alternative (MUTATIONS.toml
  // macro-alias-root-excluded): the four in their declared forms leave R(F) unbounded.
  rule anyRootsFree(.List, _, _) => true
  rule anyRootsFree(ListItem(H:KoreSymbolId) L, Fu, At)
    => notBool (fnAttr(At, H) orBool overloadNamed(H) in Fu
                orBool hookForm(At, H) orBool injAttr(At, H)
                orBool unitAttr(At, H) orBool lawAttr(At, H, #token("idem", "KoreId")))
       andBool anyRootsFree(L, Fu, At)
  rule anyRootsFree(ListItem(_) L, Fu, At) => anyRootsFree(L, Fu, At) [owise]
  rule rootNext(.List, _) => .List
  rule rootNext(ListItem(aside(anyRoot(F:KoreSymbolId), anyRoot(H:KoreSymbolId), _, _)) L, X:KoreSymbolId)
    => #if F ==K X #then ListItem(H) #else .List #fi #if H ==K X #then ListItem(F) #else .List #fi rootNext(L, X)
  rule rootNext(ListItem(_) L, X:KoreSymbolId) => rootNext(L, X) [owise]
  // R(F) by a worklist: the class as a Set (membership) and as a List (its members, each once).
  rule rootClass(_, .List, C, CL) => rclass(C, CL)
  rule rootClass(Ss, ListItem(X:KoreSymbolId) W, C, CL) => rootClass(Ss, W, C, CL) requires X in C
  rule rootClass(Ss, ListItem(X:KoreSymbolId) W, C, CL) => rootClass(Ss, W rootNext(Ss, X), C |Set SetItem(X), CL ListItem(X)) [owise]
  rule t818Pairs(Ss, ListItem(F:KoreSymbolId) Fs, Fu, At, Sy)
    => t818PairsIn(F, rootClass(Ss, ListItem(F), .Set, .List), Ss, Fu, At, Sy) |Set t818Pairs(Ss, Fs, Fu, At, Sy)
    requires notBool symHas(At, F, #token("constructor", "KoreId"))
  rule t818Pairs(Ss, ListItem(_) Fs, Fu, At, Sy) => t818Pairs(Ss, Fs, Fu, At, Sy) [owise]
  rule t818Pairs(_, .List, _, _, _) => .Set
  rule [t818-root-class-apart]: t818PairsIn(F:KoreSymbolId, rclass(R, RL), Ss, Fu, At, Sy)
    => t818PairsAt(F, R, symIds(At), Fu, At, Sy)
    requires anySidesBound(Ss, R, resultAt(Sy, F), Fu, At) andBool anyRootsFree(RL, Fu, At) andBool anyLawFree(symIds(At), At, Sy, resultAt(Sy, F))
  rule t818PairsIn(_, _, _, _, _, _) => .Set [owise]
  rule t818PairsAt(_, _, .List, _, _, _) => .Set
  rule t818PairsAt(F:KoreSymbolId, R, ListItem(C:KoreSymbolId) Cs, Fu, At, Sy)
    => SetItem(t818Pair(F, C)) SetItem(t818Pair(C, F)) t818PairsAt(F, R, Cs, Fu, At, Sy)
    requires notBool C in R andBool t818Partner(Fu, At, Sy, F, C)
  rule t818PairsAt(F:KoreSymbolId, R, ListItem(_) Cs, Fu, At, Sy) => t818PairsAt(F, R, Cs, Fu, At, Sy) [owise]
  rule t818Partner(Fu, At, Sy, F:KoreSymbolId, C:KoreSymbolId)
    => C =/=K F andBool symHas(At, C, #token("constructor", "KoreId")) andBool notBool fnAttr(At, C)
       andBool notBool equatedSym(C) in Fu andBool notBool overloadNamed(C) in Fu
       andBool notBool unitAttr(At, C) andBool notBool lawAttr(At, C, #token("idem", "KoreId"))
       andBool C in_keys(Sy) andBool resultAt(Sy, C) ==K resultAt(Sy, F)
  // One way: a written sentence, a symbol of no argument, injectiveOneWay (below: the symbol carries
  // injective{}() within kk:t493-injective-attribute-alone's row's scope and is none of rule 5's
  // named patterns, a unit cell, a law cell or an anywhere symbol of pattern (b), under that
  // entry's default injectivity-unless-equated; false outside the scope, where kore.k reads no
  // one-way fact from the attribute), injFunctionOneWay (below: the symbol carries injective{}()
  // and function{}(), no anywhere{}() and no hook but r|-> (T469R5), and is no unit cell or law cell, under
  // kk:t801-injective-function-symbol's default injectivity-unless-equated), or ctorOneWay (below:
  // the symbol carries constructor{}() and is no unit cell or law cell, under
  // kk:t396-ctor-attribute-alone's default constructors-unless-equated, and is no overload family
  // member: ctorOneWayAt, rule [t396-members-left-out]).
  // The two attribute reads are taken through attrInjOneWay, which withholds them at an overload
  // family member whose family holds a law cell (ovlFamLaw, section 3b). Both defaults state
  // injectivity unless the text's laws equate the symbol's terms, and a law at a more general
  // member does, through the overload axiom: with g comm, g(inj(X), inj(Y)) = p(X, Y) gives
  // p(a, b) = g(inj(a), inj(b)) = g(inj(b), inj(a)) = p(b, a), so an injective{}() on p states nothing
  // (k-rust-a8, PRE-OVLLAW review, 2026-12-14, on kk:t493-injective-attribute-alone's "injective
  // unless equated"; controls c10609 and c10610). The facts are withheld at every member of such a family, the
  // sound side of withholding at the law cells and the members more specific than one. A written
  // injectivity sentence (F in In) is a claim and stays.
  rule oneWayWhy(facts(Fu, Di, In, At, Sy), F:KoreSymbolId) => noWhy
    requires F in In orBool symArity(Sy, F) ==Int 0 orBool attrInjOneWay(facts(Fu, Di, In, At, Sy), F) orBool ctorOneWayAt(Fu, At, F)
  // Injectivity unstated: section 5b splits a verdict resting on it into a conditioned finals list
  // as on an unstated apart fact (kk:t423-unstated-fact-conditional-end (6)(ii)), except at a
  // hooked symbol, whose hook convention's equations may state it and are not read here
  // ([t423-condnf-read]: the ticket stands).
  rule oneWayWhy(facts(Fu, Di, In, At, Sy), F:KoreSymbolId)
    => #if ovlLeaf(facts(Fu, Di, In, At, Sy), F) #then noWhy #else why(unsupported(ticketUnstated())) #fi
    requires notBool (F in In orBool symArity(Sy, F) ==Int 0 orBool attrInjOneWay(facts(Fu, Di, In, At, Sy), F) orBool ctorOneWayAt(Fu, At, F))
  rule attrInjOneWay(facts(Fu, Di, In, At, Sy), F:KoreSymbolId)
    => (injectiveOneWay(Fu, At, F) orBool injFunctionOneWay(Fu, At, F))
       andBool notBool ovlFamLaw(facts(Fu, Di, In, At, Sy), F)

  // ---------------------------------------------------------------- 3b. overload families (OVLSLICE, increment 1)
  //
  // K's overload attribute (user_manual.md:379-389, K 7.1.337): P is a more specific overload of Q
  // where both carry one overload attribute and (S_P, S_p1, .., S_pn) lies below (S_Q, S_q1, ..,
  // S_qn); then a term from P is a restriction of one from Q. kompile writes that restriction as
  // the overload axiom (kk:t197-overload-ctor, kore.txt:90; kk:t407-overload-uncovered [ruling.kore]
  // (1)):
  //   axiom{R} \equals{S, R}(Q{}(A1, .., An), P{}(K1, .., Kn)) [symbol-overload{}(Q{}(), P{}())]
  // each Ki an element variable, pairwise different, and Ai = Ki where P's i-th argument sort is
  // Q's, else Ai = inj{S_pi, S_qi}(Ki), inj the symbol declared with sortInjection{}(). The
  // members of a family are the symbols one symbol-overload{}() attribute names, and an argument
  // position's coverage is what the axiom's left side writes there (t407 [ruling.kore] (2)), so
  // every test below reads the written text and the declarations alone. The left side is Q's, the
  // general member the attribute names first: the axiom is held with the operands its attribute's
  // roles give, in either written order (ovlOriented, below ovlRecord; a8's ruling of 2026-12-14).
  //
  // What is read: an axiom of exactly that form, the attribute naming exactly Q and P, Q and P two
  // non-function heads the step matches structurally (ctorSym: declared without sort parameters,
  // carrying neither function{}() nor a hook) of one result sort, the signatures different, and no
  // simplification attribute (a claim). It records ovlPair(Q, P) and ovlMember of each in the apart
  // pairs' Set (ovlRecord). A family with a function production among them (kk:t330-ovl-fun-ctor,
  // kk:t332-ovl-fun-lhs-int: t407 rules constructor families only) records no pair or member here:
  // the axiom of a constructor overloading a function is read below as an equality of the
  // constructor (ovlFnAxiom, t330's decided overload-equal), and, in t332's narrow case, by the
  // matcher at a pattern of the constructor against an injected integer (ovlInvRecord, below;
  // T332READ). Any other form stays as it was read
  // before: a function production's axiom is an equality of that function where it is an operand
  // (equalitiesOf, section 6), the rest no fact.
  //
  // What the decided default states (registry row overload-uncovered-arguments, kk:t407's policy
  // meet-closed-family, picks overload-equal and overload-equal-covered-only; DEFAULTS.toml). Both
  // picks state the restriction at covered arguments: Q(.., inj(t), ..) at a covered position is
  // P(.., t, ..), one element (t407 reading overload-equal's and overload-equal-covered-only's first
  // clause; its reason: distinct and as-written have no model wherever an overload equation
  // applies). Those readings say what the K source's overload adds where no sentence writes the
  // members apart at covered arguments; they never make a WRITTEN sentence false (T197WRITTEN,
  // k-rust-a8's ruling 3 of 2026-12-03). Where the no-confusion of the two members (t197's
  // kore.txt:78) is written beside their overload axiom, both hold in every model: the restriction at
  // covered arguments is the written overload axiom itself, and the apartness at uncovered ones is the
  // written no-confusion's, so the rules here state nothing a model of such a text lacks. That the two
  // leave no model where P's one-value sentence is written (T197WRITTEN, below) is P3's, which kore.k
  // does not decide (P3CUT2). Where the no-confusion is not written, t396's apart fact, which constructors-for-sort would state of two
  // members that carry constructor{}(), gives way to the restriction at covered arguments (under the default
  // constructors-unless-equated the general member, on the overload axiom's left side, has no apart
  // fact at all; ovlBoth keeps both rules off a pair of members anyway). The picks differ
  // only at uncovered arguments: overload-equal (a meet-closed family) states the members apart
  // there, overload-equal-covered-only states nothing. Increment 2 reads overload-equal where the
  // case is a P-pattern against a Q-term an overload axiom links (rule
  // [t407-overload-equal-uncovered], below, with the meet test); two members no axiom links
  // directly have no head-only verdict here. Section 4 reads a pair through
  // a common general member where the two written restrictions give one.
  //
  // kk:t197-overload-ctor's own point is decided too (registry row overload-covered-arguments,
  // default overload-equal: the restriction holds at covered arguments), and t407's picks rest on
  // it. A constructor overloading a function (kk:t330-ovl-fun-ctor, row
  // constructor-overloading-function, default overload-equal) is read at evaluation (ovlFnAxiom,
  // below; KDOVERLOAD), not by these matcher rules; kk:t332-ovl-fun-lhs-int's row
  // overloading-constructor-in-left-side (a pattern of the constructor against the function's
  // value), decided terms-only (rel51: under constructor-terms-finite's generated every element of
  // Exp is an injected integer), is the matcher's, and is read in its narrow case only (P's one
  // equation P(X) = c *Int X; ovlInvRecord below, rules [t332-overload-preimage] and
  // [t332-terms-only] in section 4; T332READ).
  // The matcher reads the restriction (section 4, rules [t197-overload-equal] and
  // [t197-overload-equal-down]): a Q-pattern against a P-term matches as against the Q-term
  // the restriction makes it, each covered argument t written inj{S_pi, S_qi}(t) (ovlUp); a
  // P-pattern against a Q-term whose covered positions each hold inj{S_pi, S_qi}(t) (that injection
  // exactly, sort arguments compared) matches as against P's term of the t's (ovlDown).
  rule ovlAxiom(facts(_, _, _, At, Sy), \equals { _:KoreSort , _:KoreSort } ( `kore'App`(Q:KoreSymbolId, .KoreSorts, As:KorePatterns) ,
                  `kore'App`(P:KoreSymbolId, .KoreSorts, Ks:KorePatterns) ), L)
    => Q =/=K P andBool notBool claimAttr(L) andBool ovlAttr(L, Q, P)
       andBool ctorSym(Sy, At, Q) andBool ctorSym(Sy, At, P) andBool sameResult(Sy, Q, P)
       andBool ovlSorts(Sy, P) =/=K ovlSorts(Sy, Q) andBool distinctVars(Ks, .Set)
       andBool ovlArgs(At, As, Ks, ovlSorts(Sy, P), ovlSorts(Sy, Q))
  rule ovlAxiom(_, _, _) => false [owise]
  // The attribute naming exactly Q and P, in that order: Q the general member, whose side the
  // held sentence writes first (ovlOriented).
  rule ovlAttr(.List, _, _) => false
  rule ovlAttr(ListItem(A:KoreApp) L, Q:KoreSymbolId, P:KoreSymbolId)
    => A ==K `kore'App`(#token("symbol-overload", "KoreId"), .KoreSorts, `kore'Patterns`(`kore'App`(Q, .KoreSorts, .KorePatterns),
                          `kore'Patterns`(`kore'App`(P, .KoreSorts, .KorePatterns), .KorePatterns)))
       orBool ovlAttr(L, Q, P)
  rule ovlArgs(_, .KorePatterns, .KorePatterns, .KoreSorts, .KoreSorts) => true
  rule ovlArgs(At, `kore'Patterns`(A:KorePattern, As:KorePatterns), `kore'Patterns`(K:KorePattern, Ks:KorePatterns),
               `kore'Sorts`(PS:KoreSort, PSs:KoreSorts), `kore'Sorts`(QS:KoreSort, QSs:KoreSorts))
    => ovlArg(At, A, K, PS, QS) andBool ovlArgs(At, As, Ks, PSs, QSs)
  rule ovlArgs(_, _, _, _, _) => false [owise]
  rule ovlArg(_, A:KorePattern, K:KorePattern, PS:KoreSort, QS:KoreSort) => A ==K K requires PS ==K QS
  rule ovlArg(At, `kore'App`(I:KoreSymbolId, `kore'Sorts`(A1:KoreSort, `kore'Sorts`(A2:KoreSort, .KoreSorts)), `kore'Patterns`(X:KorePattern, .KorePatterns)),
              K:KorePattern, PS:KoreSort, QS:KoreSort)
    => injAttr(At, I) andBool X ==K K andBool A1 ==K PS andBool A2 ==K QS
    requires PS =/=K QS
  rule ovlArg(_, _, _, _, _) => false [owise]
  // sameResult, which ovlAxiom reads, is the one the unit law reads (its rules beside
  // unitSameResult): two declared symbols of one result sort.
  rule ovlSorts(Sy, F:KoreSymbolId) => declArgSorts(Sy:Map [ F ] orDefault F) requires F in_keys(Sy)
  rule ovlSorts(_, _) => .KoreSorts [owise]
  rule declArgSorts(sym(_, Ss:KoreSorts, _, _)) => Ss
  rule declArgSorts(ali(_, Ss:KoreSorts, _)) => Ss
  // An entry that is no SymDecl answers .KoreSorts, ovlSorts' answer at an absent key (CASTS3,
  // k-rust-a8's ruling 1 of 2026-12-04; a KoreSorts carries no ticket). No text reaches it: the
  // symbol map's writer invariant beside readSentence.
  rule declArgSorts(_) => .KoreSorts [owise]
  rule ovlRecord(facts(Fu, Di, In, At, Sy), \equals { _:KoreSort , _:KoreSort } ( `kore'App`(Q:KoreSymbolId, .KoreSorts, As:KorePatterns) ,
                  `kore'App`(P:KoreSymbolId, .KoreSorts, _:KorePatterns) ))
    => facts(Fu, Di |Set SetItem(ovlPair(Q, P)) |Set SetItem(ovlMember(Q)) |Set SetItem(ovlMember(P)) |Set ovlInjsWritten(Q, P, As), In, At, Sy)
  rule ovlRecord(Fa, _) => Fa [owise]
  // The overload axiom's orientation (OVLORIENT; a8's ruling of 2026-12-14, "The overload axiom's
  // orientation is not semantic"; round 16 invariance finding INV-B). \equals{S, R}(A, B) holds at a
  // valuation exactly where A and B denote one set (kk:t746-definedness-equality-membership), so
  // \equals(B, A) holds in exactly the models \equals(A, B) does, and the two texts state one theory.
  // What makes the sentence an overload axiom is its symbol-overload{}(Q{}(), P{}()) attribute, and the
  // attribute, not the operand order, names Q the general member and P the more specific one
  // (kk:t407-overload-uncovered [ruling.kore] (2): the members are the attribute's arguments; its "the
  // left side of that axiom" is the general member's side, the side kompile writes first, t197's
  // kore.txt:90). The readers of the axiom (ovlAxiom and ovlRecord here, ovlFnAxiom below with
  // equalitiesOf's rule [t330-overload-equal-read], ovlInvRecord, ovlEqAxiom in the step) each take
  // Q's side as the first operand. So the theory's axioms are held with each overload axiom oriented
  // by its attribute (ovlOriented, at theoryHeld, the one place the axioms of the theory are read
  // before normalTheory writes <stated> and the rules from them): where the written \equals is of no
  // reader's form (ovlRoles: ovlAxiom's or ovlFnAxiom's) and the commuted one is, the sentence is held
  // commuted (rule [overload-axiom-attribute-roles]). Nothing else is moved: a sentence of a reader's
  // form as written, or of none in either order (the attribute's roles matching neither side), is held
  // as written and read as before, and no sentence without the attribute is touched.
  // Where the \equals is reached. A reader reaches the overload axiom's \equals as the sentence's
  // pattern, through a body \and{S}(φ, \top{S}()), and behind a top-level \forall prefix (closedSen,
  // kore-eval.k, which closedEquality reads through ovlFnAxiom): \forall X. φ and \and(φ, \top) state
  // what φ states (k-rust-a8's rulings (i), (iii) of 2026-12-02, UNREADEQ2). canonAxioms, which runs
  // first, has dropped every \top operand of every \and and unwrapped a meet left with one operand
  // (canonPat, NORMREAD; writtenKind keeps a one-operand \and only around a rewrite or an \implies), so
  // here the \equals is the axiom's pattern or the body of its \forall prefixes (canonAxiom rebuilds
  // every axiom, kore-validate.k at canonAxiomBy). The orientation looks
  // through the prefixes and rebuilds each as written, commuting only the \equals closedSen reaches
  // (rule [overload-axiom-closed-forall]; round 16 review pre-ovlorient, PRE-OVL-02: before, \forall
  // K0. \equals(capN(K0), capGas(inj(K0))) was read as an equality of capN alone and answered
  // capGas(inj(z)) where its baseline answers inf). It never looks under \implies: there the \equals is
  // a conclusion, and kk:t12-eq-priority-owise [ruling.kore] keys an equation axiom on that written
  // form.
  // Why before the repeated-sentence merge (round 16 review pre-ovlorient, PRE-OVL-01; a8's ruling: a
  // theory is a set of sentences, so two sentences identical once oriented are one). Oriented after
  // axiomsOnce, a text that writes the overload axiom in both orders held two identical sentences, and
  // ovlInvPutIn read the second copy as a second inverse (invTwo): t332's text so written answered
  // unsupported:unstated-fact where written once it answers done(0). axiomsOnce's key then sees the oriented
  // sentence, and the merge stays within a8's ruling of what it may merge (DECISIONS.md, 2026-12-14,
  // review r15 pre-bound3 and pre-bound4): the key is unchanged and keeps every attribute, the
  // symbol-overload{}() one included, and the orientation changes no read kind (writtenKind): it moves
  // only the operands of a bare or \forall-closed \equals, which is no t12 equation axiom in either
  // order, and keeps every other connective and its arity. So a commuted text's held axioms are its
  // baseline's, and a text written in both orders holds its baseline's once.
  // The alternatives: the axiom read in its written orientation only (mutation
  // overload-axiom-one-orientation, an edit of rule [overload-axiom-attribute-roles]) answers the exact
  // case split against one final at native/controls/c9660-overload-axiom-commuted-least-members
  // against c4940, and another representative of one element at c9661 against c4510; the closed form
  // as written (overload-axiom-closed-forall-as-written) answers capGas(inj(z)) at c9665 against
  // c9664's inf (c9666, the axiom commuted and conjoined with \top, is the wrapped form's control:
  // canonAxioms holds it bare); and the orientation after the merge
  // (overload-axiom-oriented-after-merge, an edit of theoryHeld) answers unsupported:unstated-fact at c9662
  // and c9663 against c1881's done(0) and c1940's done(1).
  rule ovlOriented(.List, _, _) => .List
  rule ovlOriented(ListItem(axiom { Vs:KoreSortVars } P:KorePattern `kore'Attrs`(Al:KoreAppList)) L, At, Sy)
    => ListItem(axiom { Vs } ovlOrient(At, Sy, P, attrList(Al)) `kore'Attrs`(Al)) ovlOriented(L, At, Sy)
  rule ovlOriented(ListItem(H) L, At, Sy) => ListItem(H) ovlOriented(L, At, Sy) [owise]
  rule [overload-axiom-attribute-roles]: ovlOrient(At, Sy, \equals { S:KoreSort , R:KoreSort } ( A:KorePattern , B:KorePattern ), L)
    => \equals { S , R } ( B , A )
    requires ovlAttrIn(L)
             andThenBool notBool ovlRoles(At, Sy, \equals { S , R } ( A , B ), L)
             andThenBool ovlRoles(At, Sy, \equals { S , R } ( B , A ), L)
  rule [overload-axiom-closed-forall]: ovlOrient(At, Sy, \forall { T:KoreSort } ( X:KoreElemVar , P:KorePattern ), L)
    => \forall { T } ( X , ovlOrient(At, Sy, P, L) )
    requires ovlAttrIn(L)
  rule ovlOrient(_, _, P:KorePattern, _) => P [owise]
  rule ovlRoles(At, Sy, P:KorePattern, L) => ovlAxiom(facts(.Set, .Set, .Set, At, Sy), P, L) orBool ovlFnAxiom(Sy, At, P, L)
  // A family named by attributes alone (OVLATTR; a8's option (A) of 2026-12-04). An axiom
  // \top{R}() [symbol-overload{}(Q{}(), P{}())] states nothing: \top denotes every element at every
  // valuation. Its attribute still names a family, Q and P its members (t407 [ruling.kore] (2): the
  // members are the arguments of a symbol-overload{}() attribute, whatever its axiom's form), and
  // read in that form alone (ovlForm; D2-01: symbol-overload{SortT{}}(c{}(), e{}()) names no family), and
  // coverage is what an axiom's left side writes there, so the \top axiom covers no argument of Q.
  // Read under ovlAxiom's guards but one (two non-function heads, ctorSym, of one result sort; a
  // claim is not read, factsOf), it records ovlMember of each. No restriction is written, so
  // no rule that reads ovlPair (section 4, through ovlLinked) takes the pair. As for any other
  // sentence, overloadArgs records the link. Thus ovlAllRead, ovlFamClosed and ovlFamOpen
  // decide such a family by the members' sorts alone, as for written overload axioms. A
  // member so read is one of ovlBoth's: two members that no overload axiom links are apart by no
  // fact (rule [t407-family-apart-uncovered]), as at a written family.
  // The guard it does not share is ovlAxiom's "the signatures different" (K175, DEEPREVIEW
  // R035a-05): no entry states it of a family. t407 [ruling] (1)'s "below" is strict (the definition
  // it cites says strictly less; read reflexively, every production would cover all its own
  // arguments and none would be uncovered), so of two members of one signature neither is more
  // specific than the other, every argument of each is uncovered, and the family is closed under
  // meets at their one tuple: overload-equal, the pick there, is read of it as of any closed family
  // (native/controls/c446-inj-ctor-overload: c apart from inj{S,T}(a), the finals c). ovlAxiom's
  // guard concerns a written equation, Q(..) = P(..) at one signature, and is not judged here.
  rule ovlTopRecord(Fa, \top { _:KoreSort } ( ), L) => ovlTopAttrs(Fa, L)
  rule ovlTopRecord(Fa, _, _) => Fa [owise]
  rule ovlTopAttrs(Fa, .List) => Fa
  rule ovlTopAttrs(facts(Fu, Di, In, At, Sy), ListItem(`kore'App`(N:KoreSymbolId, Ss:KoreSorts, `kore'Patterns`(`kore'App`(Q:KoreSymbolId, .KoreSorts, .KorePatterns),
                     `kore'Patterns`(`kore'App`(P:KoreSymbolId, .KoreSorts, .KorePatterns), .KorePatterns)))) L)
    => ovlTopAttrs(facts(Fu, Di |Set SetItem(ovlMember(Q)) |Set SetItem(ovlMember(P)), In, At, Sy), L)
    requires ovlForm(`kore'App`(N, Ss, `kore'Patterns`(`kore'App`(Q, .KoreSorts, .KorePatterns), `kore'Patterns`(`kore'App`(P, .KoreSorts, .KorePatterns), .KorePatterns))))
             andBool Q =/=K P
             andBool ctorSym(Sy, At, Q) andBool ctorSym(Sy, At, P) andBool sameResult(Sy, Q, P)
  rule ovlTopAttrs(Fa, ListItem(_) L) => ovlTopAttrs(Fa, L) [owise]
  // The injection symbols the axiom's left side writes, one item each (kk:t841-several-sort-
  // injections [ruling] (2): an application written inj{..}(..) is an application of the symbol
  // declared inj, so the axiom states its fact of that symbol's terms and of no other's). ovlAxiom
  // has read every covered position as an application of a symbol carrying sortInjection{}() and
  // every other position as the variable itself, so the applications here are exactly the covered
  // positions' injections. A Set: the items are read by membership alone (ovlInjOf, below), never
  // by an order.
  rule ovlInjsWritten(_, _, .KorePatterns) => .Set
  rule ovlInjsWritten(Q:KoreSymbolId, P:KoreSymbolId, `kore'Patterns`(`kore'App`(I:KoreSymbolId, _:KoreSorts, _:KorePatterns), As:KorePatterns))
    => SetItem(ovlInj(Q, P, I)) |Set ovlInjsWritten(Q, P, As)
  rule ovlInjsWritten(Q:KoreSymbolId, P:KoreSymbolId, `kore'Patterns`(_:KorePattern, As:KorePatterns)) => ovlInjsWritten(Q, P, As) [owise]
  rule ovlBoth(Di, F:KoreSymbolId, G:KoreSymbolId) => ovlMember(F) in Di andBool ovlMember(G) in Di
  // Two members of overload families, of one family or not, that no overload axiom links (the
  // match's first rule; a linked pair takes section 4's three rules): no fact states them apart
  // here. At covered arguments the decided default denies it (both picks); at uncovered ones
  // overload-equal states it of a meet-closed family's members at their most specific productions,
  // and only the matcher sees the arguments (ovlSibling below). Two
  // members of different families are read so too, which can only leave a verdict undecided.
  rule [t407-family-apart-uncovered]: apartWhy(facts(_, Di, _, _, _), F:KoreSymbolId, G:KoreSymbolId) => why(unsupported(ticketOvlUncovered()))
    requires ovlBoth(Di, F, G)
  rule ticketOvlUncovered() => "unsupported:overload-uncovered"
  // A member against a constructor outside every family (T396MEM). No t396 fact separates them (rule
  // [t396-members-left-out]): only t407's pick does. Its reading overload-equal states it: "P(x)
  // shares none with a constructor d of S outside every family that kk:t228-ctor-distinct's scope
  // holds", x covered by no overload more specific than P (kk:t407-overload-uncovered#overload-equal).
  // The policy meet-closed-family picks it where the family is closed under meets (registry row
  // overload-uncovered-arguments). There every member's term at every argument is d-apart: at the
  // arguments no more specific overload of it covers by the statement, and at covered ones it is, by
  // the restriction, a more specific member's term, so by induction down the finite family the term
  // of a member at arguments no overload more specific than it covers, which the statement keeps
  // apart from d. Under overload-equal-covered-only, the pick at a family decided not meet-closed,
  // nothing is stated of the members against d (t407's statement of that reading: "the tutorial's
  // distinctness ... does not reach overloaded productions at all"): an unstated fact, of
  // kk:t423-unstated-fact-conditional-end's kind (6) (ii), on which section 5b splits, as at
  // [t407-overload-equal-covered-only-uncovered]. A family whose closure kore.k does not decide, or
  // whose members section 3b does not all read (ovlAllRead), keeps unsupported:overload-uncovered: which pick
  // applies is not known.
  // The guards (ovlOutside): M is named by a symbol-overload{}() attribute, is a non-function head
  // (ctorSym) and no constructor overloading a function (ovlFnHead: kk:t330-ovl-fun-ctor, not t407,
  // whose family has a function production), and heads no no-claim equation (equatedSym): a member
  // heading such an equation, the general one on its overload axiom's left side, may be equated by
  // a written sentence with d's term, which the reading would contradict, and is left as before T396MEM
  // (the unstated fact). The apart verdict also asks M's whole family clean (ovlOutsideFam, OVLFIX3,
  // below); a closed family that is not answers unsupported:overload-uncovered. D carries constructor{}(), heads no such equation and is no member, so it
  // is in t228's scope as kore.k reads it (the t396 side of ctorApart), and is of M's result sort.
  // Only a member section 3b reads (ovlMember) has a family to test. A written apart sentence still
  // decides the pair first (apartStated).
  // Since rule 5 (Q23) equatedSym marks only a unit cell or a law cell (rule 5's patterns (a) and (c)) (section 3,
  // equatedOf), so both guards read those patterns: a member or constructor heading a written
  // equation is no longer left out by them (its family's clean test, ovlOutsideFam, still reads
  // every equation, through ovlOccTag: an equation applies its head).

  // ATTRLOOK (cost only): each family test (ovlFamClosed, ovlFamOpen, ovlOutsideFam;
  // each walks every symbol id, and the clean test builds the reach edges over every symbol's
  // attributes) is reached by one rule per value of the guard before it (ANDSC3's second form, the
  // file's header): ovlApartAt and ovlUndecidedAt by ovlOutside's value, ovlUndecidedBy by
  // ovlFamClosed's, ovlOutsideBy by its cheap conjuncts' and by equatedSym(M) in Fu. Every apartWhy
  // pair asked both verdicts, so the tests were computed for every pair, member or not. Each rule pair
  // gives the conjunction or disjunction it replaces at both values of its Bool (false andBool X is
  // false, true andBool X is X, true orBool X is true, false orBool X is X), whatever X's value.
  rule [t407-overload-equal-outside]: ovlOutsideApart(Fa, F:KoreSymbolId, G:KoreSymbolId)
    => ovlApartAt(ovlOutside(Fa, F, G), Fa, F) orBool ovlApartAt(ovlOutside(Fa, G, F), Fa, G)
  rule ovlApartAt(false, _, _) => false
  rule ovlApartAt(true, Fa, M:KoreSymbolId) => ovlFamClosed(Fa, M) andBool ovlOutsideFam(Fa, M)
  // Was the disjunction, at (M, D) = (F, G) and (G, F), of ovlOutside(Fa, M, D) andBool notBool
  // ovlFamClosed(Fa, M) andBool notBool ovlFamOpen(Fa, M) and of ovlOutside(Fa, M, D) andBool
  // ovlFamClosed(Fa, M) andBool notBool ovlOutsideFam(Fa, M); at a true ovlOutside the two are
  // notBool ovlOutsideFam where the family is closed and notBool ovlFamOpen where it is not.
  rule ovlOutsideUndecided(Fa, F:KoreSymbolId, G:KoreSymbolId)
    => ovlUndecidedAt(ovlOutside(Fa, F, G), Fa, F) orBool ovlUndecidedAt(ovlOutside(Fa, G, F), Fa, G)
  rule ovlUndecidedAt(false, _, _) => false
  rule ovlUndecidedAt(true, Fa, M:KoreSymbolId) => ovlUndecidedBy(ovlFamClosed(Fa, M), Fa, M)
  rule ovlUndecidedBy(true, Fa, M:KoreSymbolId) => notBool ovlOutsideFam(Fa, M)
  rule ovlUndecidedBy(false, Fa, M:KoreSymbolId) => notBool ovlFamOpen(Fa, M)
  rule ovlOutside(facts(Fu, Di, In, At, Sy), M:KoreSymbolId, D:KoreSymbolId)
    => ovlOutsideBy(overloadNamed(M) in Fu andBool ctorSym(Sy, At, M) andBool notBool ovlFnHead(M) in Di
                    andBool symHas(At, D, #token("constructor", "KoreId")) andBool notBool equatedSym(D) in Fu andBool notBool overloadNamed(D) in Fu
                    andBool sameResult(Sy, M, D),
                    equatedSym(M) in Fu, facts(Fu, Di, In, At, Sy), M)
  // The guards' conjunction G with notBool E, E = equatedSym(M) in Fu.
  rule ovlOutsideBy(false, _, _, _) => false
  rule ovlOutsideBy(true, false, _, _) => true
  rule ovlOutsideBy(true, true, _, _) => false
  // With E true the answer is false (rule above). OVLFIX2's clean case (Finding B; k-rust-a8's
  // ruling of 2026-12-04: a member M read where its family is clean, ovlFamClean: every member heads
  // no equation but the family's overload axioms, no unit law, no assoc, comm or idem attribute)
  // never holds there: since Q23's rule 5 equatedSym(M) marks only a unit cell (unitEquates) or a law
  // cell (assoc, comm or idem, convLawAt), and ovlAllClean fails at both for M, a member of its own
  // family (ovlFamOf), so the clean test is false wherever E holds. A member that heads an
  // equation of its own is read by ovlOutsideFam's clean test, through ovlOccTag (OVLFIX3, below).
  // OVLFIX3 (the mirror of the above): a member M that heads no equation is read only where its
  // family is clean as well (ovlOutsideFam, the same ovlFamClean). Another member's written equation
  // reaches M's terms through the overload axioms: with g(inj(i)) = p(i) and a written g(Y) = c,
  // every p(i) is c's element in every model of the written text, while overload-equal states p(i)
  // apart from c, so under the default pick the text has no model and no reading gives the finals the
  // apart verdict leads to (native/controls/c4955-ovlfix3-mirror-other-member-equated-nomodel; main
  // at 67edc486f8 answered top(c()) there). Such a pair is not the unstated fact: the family is closed
  // under meets, so the pick is overload-equal (kk:t407-overload-uncovered#overload-equal, registry
  // row overload-uncovered-arguments), which states it apart, and a conditioned finals list would
  // claim a model where the pick may leave none. Whether the written sentences leave the pick a model
  // kore.k does not decide, so the verdict is unsupported:overload-uncovered (ovlOutsideUndecided at a closed family,
  // ovlUndecidedBy's true rule, apartTicket). A family decided not meet-closed keeps the unstated fact: there the pick,
  // overload-equal-covered-only, states nothing of the pair. The twin case, M itself heading a further
  // equation, is still read as before T396MEM (ovlOutside false: the unstated fact; OVLFIX2's ruling).
  // At a closed family it answers a ticket, no value: p(Y) = c written beside g(inj(X)) = p(X), the
  // pattern p(X) against c answers unsupported:unstated-fact and section 5b does not split there
  // (native/controls/c4957-ovlfix5-member-heads-equation-closed-nomodel, OVLFIX5; four other shapes
  // measured alike on main 1727f5ae43).
  // OVLFIX5: "heads" above reads "occurs in" since rule [t407-overload-equal-clean-occurs].
  // Why clean is stricter here than t396's unless-equated (left heads only, KCore's condition 3):
  // t396's default is about the symbol's own law, which only an equation giving the symbol's values
  // overrides; t407's statement is about member TERMS, and a sentence reaches those terms wherever a
  // member occurs in it, on either side, and so do the laws unit, idem, assoc and comm add by
  // convention (idem makes P(c, c) c's element). k-rust-a8's ruling of 2026-12-04 on OVLFIX3: no
  // member may occur in a no-claim sentence other than the family's overload axioms, and none may
  // carry those attributes. OVLFIX5 reads every occurrence (rule [t407-overload-equal-clean-occurs],
  // below): a member written anywhere in a sentence, on either side and at any depth, is not clean.
  // A member below the head or on a right side reaches its terms as a left head does: with d() =
  // p(one()) and d() = c() written, p(one()) is c's element in every model, while overload-equal states
  // p's terms apart from c, so under the default pick the text has no model
  // (native/controls/c4956-ovlfix5-member-right-side-equated-nomodel; main at 1727f5ae43 answered
  // top(c()) there, the left heads alone read).
  // OVLFIX5b (k-rust-a8's ruling of 2026-12-04 on the collector): clean exists to keep out a sentence
  // that can make overload-equal's apartness false, that is, one that can force a member's term to
  // equal, belong to or be included in a term the family's overload axioms do not give. A sentence
  // that cannot do that is not read as an occurrence (ovlStatesNoEq), three section 3 forms, each read
  // as factOf reads it (two symbols with no sort parameters, distinct element variables):
  //   - the one value \exists V. V = f(X1, .., Xn). Its \equals stands under \exists and fixes no
  //     pattern f's value equals; it states only that every f-term is one element, and every model of
  //     overload-equal over the family is one where each member is a total function (the members'
  //     terms one element each, Q(inj(k)) the element P(k) is), so it narrows no model the pick has
  //     and contradicts nothing it states (section 3c says the same of it for t493);
  //   - the apart \not(\and(f(X..), g(Y..))), f and g two symbols (rule
  //     [t407-overload-equal-clean-apart]). It is negative: it states that no element is both an
  //     f-term and a g-term and equates nothing. Apartness beside overload-equal's apartness forces no
  //     equality, so it cannot make that apartness false. Where it contradicts the overload axioms
  //     at covered arguments (an apart sentence of Q and P with Q(inj(k)) = P(k)), the written sentences
  //     have no model under every reading: that is the whole text's check, not t407's;
  //   - the one way \implies(\and(f(X..), f(Y..)), f(\and(X1, Y1), ..)) (rule
  //     [t407-overload-equal-clean-one-way]). From an equality of two f-terms it concludes only an
  //     equality of their arguments. With no other sentence forcing a positive equality at member terms
  //     (the rest of clean), the only member terms that are equal are those the overload axioms make
  //     equal, and the one-way sentence forces nothing new from them.
  // A nested form (an argument that is no variable, a \not over anything but two applications) still
  // counts: \not(\and(P(X), \not(c()))) states that every P-term is c's element.
  // A no-junk sentence \or{S}(..) counts only where its generators are not complete (OVLFIX8 item
  // 1b, ovlNjCounts below ovlAllClean; KCore's ruling of 2026-12-04 via a8). Its argument (the
  // family's term model satisfies it beside overload-equal) holds only where every symbol whose terms
  // that model keeps apart (every constructor and member of the sort, and each injection into it) is
  // a generator; an unlisted member's uncovered terms are forced onto the generators' terms. Before
  // OVLFIX8 every such sentence counted through its symbols (k-rust-a8's accepted precision limit of
  // OVLFIX6), so a kompiled text, which writes it for every sort, answered the ticket where the
  // family was otherwise clean (native/controls/c5121-ovlfix8-nojunk-complete-members-listed-apart).
  // Rewrite axioms are not read: factsOf sees only the stated sentences (classify, section "axiom
  // kinds"), and a rule equates nothing. Claims are not read (rule [t407-overload-equal-clean-claims],
  // section 3): a claim is no sentence of the theory (kk:t217-simp-ens).
  // The two guards are kept apart, each one rule, so each has its own alternative.
  // Alternative (MUTATIONS.toml ovlfix3-mirror-member-only): rule [t407-overload-equal-outside-family]
  // true, M's own equations alone read, as before OVLFIX3.
  rule [t407-overload-equal-outside-family]: ovlOutsideFam(Fa, M:KoreSymbolId) => ovlFamClean(Fa, M)
  // Every symbol the sentence applies (ovlOccurs, OVLFIX5), whatever its attributes: factsOf records
  // it for every sentence that is no overload axiom of section 3b's form (claims are not read, rule
  // [t407-overload-equal-clean-claims]), once, so every reader of ovlFamClean reads the one record.
  // The head of the sentence's equation is among them. Until the DEAD removal it was also recorded
  // apart, through equatedBy (section 3c's stated-equation reader) and ovlEqTag; that record added
  // nothing: equatedBy marked F only where F heads an application that is a subpattern of P, and it
  // marked nothing at a no-junk shape (an \or under a \forall prefix, ovlNjShape) or at an
  // ovlStatesNoEq form (an \exists, a \not, an \implies whose conclusion is an application), the
  // only sentences where ovlNjOccurs(P) is .List; elsewhere ovlNjOccurs(P) is symsList(P), which
  // lists F (KILLERS B's EQUIVALENT argument for the t493-criterion rows).
  rule ovlEqRecord(facts(Fu, Di, In, At, Sy), P:KorePattern)
    => facts(Fu |Set ovlOccTag(ovlNjOccurs(P)) |Set ovlVarTag(ovlPosSorts(Sy, ovlVarsOf(P))), Di, In, ovlNjPut(At, P), Sy)
  // The symbols a sentence applies, at every depth of either side (symsList, the split's collector,
  // section 5b), unless it is of a form that forces no equality at member terms (ovlStatesNoEq, the
  // comment above).
  // Alternative (MUTATIONS.toml ovlfix5-clean-heads-only): rule [t407-overload-equal-clean-occurs]
  // .List, the left heads alone read, as before OVLFIX5.
  // Alternative (MUTATIONS.toml ovlfix5b-clean-apart-counted): rule [t407-overload-equal-clean-apart]
  // false, a written apart sentence naming a member counted, as before OVLFIX5b.
  rule [t407-overload-equal-clean-occurs]: ovlOccurs(P:KorePattern) => #if ovlStatesNoEq(P) #then .List #else symsList(P) #fi
  rule ovlStatesNoEq(P:KorePattern) => ovlOneValue(P) orBool ovlApartSen(P) orBool ovlOneWaySen(P)
  rule [t407-overload-equal-clean-apart]: ovlApartSen(\not { _:KoreSort } ( \and { _:KoreSort } ( `kore'Patterns`(`kore'App`(F:KoreSymbolId, .KoreSorts, Xs:KorePatterns),
                `kore'Patterns`(`kore'App`(G:KoreSymbolId, .KoreSorts, Ys:KorePatterns), .KorePatterns)) ) ))
    => F =/=K G andBool distinctVars(Xs, .Set) andBool distinctVars(Ys, varNames(Xs))
  rule ovlApartSen(_) => false [owise]
  rule [t407-overload-equal-clean-one-way]: ovlOneWaySen(\implies { _:KoreSort } ( \and { _:KoreSort } ( `kore'Patterns`(`kore'App`(F:KoreSymbolId, .KoreSorts, Xs:KorePatterns),
                `kore'Patterns`(`kore'App`(F, .KoreSorts, Ys:KorePatterns), .KorePatterns)) ) ,
                `kore'App`(F, .KoreSorts, Zs:KorePatterns) ))
    => distinctVars(Xs, .Set) andBool distinctVars(Ys, varNames(Xs)) andBool pairedAnds(Xs, Ys, Zs)
  rule ovlOneWaySen(_) => false [owise]
  rule ovlOccTag(.List) => .Set
  rule ovlOccTag(ListItem(F:KoreSymbolId) L) => SetItem(ovlOtherEq(F)) |Set ovlOccTag(L)
  rule ovlOccTag(ListItem(_) L) => ovlOccTag(L) [owise]
  rule ovlOneValue(\exists { _:KoreSort } ( `kore'ElemVar`(V:KoreId, S:KoreSort) ,
                     \equals { _:KoreSort , _:KoreSort } ( `kore'ElemVar`(V, S) , `kore'App`(_:KoreSymbolId, .KoreSorts, Xs:KorePatterns) ) ))
    => distinctVars(Xs, SetItem(V))
  rule ovlOneValue(\exists { _:KoreSort } ( `kore'ElemVar`(V:KoreId, S:KoreSort) ,
                     \equals { _:KoreSort , _:KoreSort } ( `kore'App`(_:KoreSymbolId, .KoreSorts, Xs:KorePatterns) , `kore'ElemVar`(V, S) ) ))
    => distinctVars(Xs, SetItem(V))
  rule ovlOneValue(_) => false [owise]
  // OVLFIX6: a sentence reaches member terms through a variable as well as through a member symbol.
  // The collector above records the symbols a sentence applies, so a sentence with a bare-variable
  // side and no member written in it slipped through: X:Exp = Y:Exp (or X:Exp = c()) holds at every
  // valuation, so it speaks of every element of Exp, the members' terms among them, and makes each
  // member's term one with another term no overload axiom gives (t396 (4) reads a variable side the
  // same way: one equated with a variable speaks of every constructor of the sort). With
  // g(inj(X)) = p(X), Int below Exp, and X:Exp = Y:Exp written, p(i) is inj{Int,Exp}(one())'s element
  // in every model, while overload-equal states p's terms apart from every injection into Exp, so
  // under the default pick the text has no model
  // (native/controls/c4997-ovlfix6-variable-side-equated-nomodel; main at 1d04e55f83 answered the
  // start's finals there, rule [t407-overload-equal-injection] reading the family clean).
  // So every variable operand (element or set variable) of an \equals or \in, at any depth and either
  // polarity, is recorded by its sort (ovlVarAt), and ovlAllClean counts it as an occurrence of every
  // member whose result sort is that sort or below it in the closed relation (ovlVarAbove): a member's
  // terms inhabit its result sort and every supersort. Reading a negative position (an \implies
  // premise, under \not) too is the strict side: counting more only leaves a ticket where the family
  // would have been read clean, never a value. Not counted: the forms of ovlStatesNoEq (the same
  // exclusions as for symbols), and a side that is the variable bound by the \exists directly around
  // its \equals, \exists V. V = t (or t = V): that states only that t is one element (the one-value
  // argument above), and kompile writes it for each subsort pair, \exists V:S. V = inj{A,S}(F).
  // Kompile's no-junk sentence has no variable side (its variables are bound under applications); it
  // counts through its symbols where its generators are not complete (OVLFIX8, ovlNjCounts), and
  // not at all where they are.
  // Alternative (MUTATIONS.toml ovlfix6-clean-variable-side-unread): rule
  // [t407-overload-equal-clean-variable-side] .List, the variable sides not read, as before OVLFIX6.
  rule [t407-overload-equal-clean-variable-side]: ovlVarsOf(P:KorePattern) => #if ovlStatesNoEq(P) #then .List #else ovlLinvSides(P) #fi
  rule ovlVarSides(\exists { _:KoreSort } ( `kore'ElemVar`(V:KoreId, S:KoreSort) , \equals { S1:KoreSort , _:KoreSort } ( A:KorePattern , B:KorePattern ) ))
    => ovlVarSortBut(A, V, S) ovlVarSortBut(B, V, S) ovlWholeSideBut(A, B, V, S, S1) ovlWholeSideBut(B, A, V, S, S1) ovlVarSidesAll(ListItem(A) ListItem(B))
  rule ovlVarSides(\equals { S1:KoreSort , _:KoreSort } ( A:KorePattern , B:KorePattern ))
    => ovlVarSort(A) ovlVarSort(B) ovlSideAt(A, S1) ovlSideAt(B, S1) ovlVarSidesAll(ListItem(A) ListItem(B))
  rule ovlVarSides(\in { S1:KoreSort , _:KoreSort } ( A:KorePattern , B:KorePattern ))
    => ovlVarSort(A) ovlVarSort(B) ovlSideAt(A, S1) ovlSideAt(B, S1) ovlVarSidesAll(ListItem(A) ListItem(B))
  rule ovlVarSides(P:KorePattern) => ovlVarSidesAll(subPatterns(P)) [owise]
  rule ovlVarSidesAll(.List) => .List
  rule ovlVarSidesAll(ListItem(P:KorePattern) L) => ovlVarSides(P) ovlVarSidesAll(L)
  rule ovlVarSidesAll(ListItem(_) L) => ovlVarSidesAll(L) [owise]
  rule ovlVarSort(`kore'ElemVar`(_:KoreId, S:KoreSort)) => ListItem(S)
  rule ovlVarSort(`kore'SetVar`(_:KoreSetVarId, S:KoreSort)) => ListItem(S)
  // OVLFIX7: a side \and{S}(V, \top{S}()) denotes what V does (andTop, READAND), so it is a variable
  // side as V is. Before OVLFIX7 it was not read: \and{Exp}(X, \top) = \and{Exp}(Y, \top) beside
  // g(inj{Int,Exp}(X)) = p(X) left the family clean, and main at 4951553644 answered the start's
  // finals at native/controls/c5021-ovlfix7-and-top-variable-side-nomodel (c4997's text with both
  // sides so written; its default end is nomodel, as c4997's). kompile writes its equations' right
  // sides so, and a projection equation project:S(X0) = \and(K:S, \top) is now a variable side at S
  // (OVLFIX7 item 1a's exemption is not read yet): a kompiled family whose sort or a supersort has
  // one is not clean, a ticket where it was a value. Since OVLFIX8 such a side is a left inverse's
  // where its sentence is one (ovlLinvSides, below ovlAllClean), and counts only where it is not.
  // Alternative (MUTATIONS.toml ovlfix7-and-top-side-unread): rule
  // [t407-overload-equal-clean-variable-side-and-top] requires false, as before OVLFIX7.
  rule [t407-overload-equal-clean-variable-side-and-top]: ovlVarSort(\and { S:KoreSort } ( Ps:KorePatterns )) => ovlVarSort(andTop(\and { S } ( Ps )))
    requires andTop(\and { S } ( Ps )) =/=K \and { S } ( Ps )
  rule ovlVarSort(_) => .List [owise]
  // TOPSIDEFIX: a side need not be a variable to speak of a member's terms. \top{Exp}() denotes all of
  // Exp, as do \not{Exp}(\bottom{Exp}()) and \exists{Exp}(X, X); \not{Exp}(c()) denotes every element but
  // c's, \or{Exp}(d(), \top{Exp}()) all of Exp, \exists X. \and(X, \ceil(..)) all of Exp where the
  // \ceil holds. Each holds the members' terms at every valuation, and an \equals (or \in) makes them
  // one with (or inside) the other side's: with h() = \top{Exp}() written beside g(inj{Int,Exp}(X)) =
  // p(X), h's one element is all of Exp, so p(i) is inj{Int,Exp}(one())'s element in every model, and
  // under overload-equal the text has no model (native/controls/c5144-topside-function-equals-top-whole-
  // sort-nomodel and c5145, h() = \exists X. X; main at 9daf0b4e40 answered the start's finals there,
  // the family read clean). A list of whole-sort forms misses the rest of these, so the test is the other
  // way round: every side of an \equals or \in, at any depth (ovlVarSidesAll), counts as a variable side
  // at its operand sort S1 (the \equals's or \in's first sort), a domain value and \bottom included,
  // unless an exemption reads it. Whether a side holds a member's term is not read from the side's own
  // head: that a constructor or a domain value outside the family is apart from the members is
  // t407's overload-equal itself, the reading the clean test is asked to license. The exemptions (a8's
  // ruling via KCore, 2026-12-04): (1) a side at a sort no member's result sort reaches: ovlVarAbove
  // reads ovlVarAt(S1) only at a member's result cone (per position since TOPSIDEFIX-3: no position of
  // the side at a sort a member reaches); (3) \exists Val. Val = t, by its form
  // (ovlOneValue, and ovlVarSortBut's bound variable). \and{S}(P, \top{S}()) reads as P (andTop), so
  // kompile's right sides \and(t, \top) are read as t. Counting a side that holds no member's term only
  // leaves a ticket where a value was, never a value.
  // Alternative (MUTATIONS.toml topsidefix-whole-side-unread): rule
  // [t407-overload-equal-clean-whole-side] .List, a side no variable and no application read as no
  // variable side, as before TOPSIDEFIX.
  // TOPSIDEFIX-2 (k-rust-a8's ruling of 2026-12-04 with KCore's Q-O answers): an application side
  // counts as well, at its operand sort (rule [t407-overload-equal-clean-application-side]). Before it
  // an application side carried its symbols alone (the collector above), so a side headed by a symbol
  // that is no member was read member-free by its head. A head says nothing of which elements the side
  // holds: c2(Y:Exp) holds c2's image of p(i) at the valuation Y = p(i), inj{Int,Exp}(\top{Int}()) every
  // injected integer, a function's application whatever element its equations give, and the \equals
  // makes that side one set with the other, which reaches the member's terms wherever a sentence
  // relates the two (a written one way of c2 does: h() = c2(Y:Exp) beside it makes c2 constant, so Exp
  // one element, and p(i) inj{Int,Exp}(one())'s; native/controls/c5147-topsidefix2-function-equals-
  // constructor-application-nomodel, whose default end is nomodel{t407}, where kduseaudit at f077ab0d87
  // answered the start's finals). That a constructor outside the family is apart from the members is
  // t407's overload-equal itself, the reading the clean test is asked to license, so exempting a side by
  // its head consumes that reading without a record (KCore: a constructor head consumes t407). So every
  // application side counts, whatever its head, nested pairs at every depth (ovlVarSidesAll), under
  // \not as elsewhere. The ruling's three exemptions, as kore.k reads them:
  //   (1) a side whose sort no member's result sort reaches: ovlVarAbove reads ovlVarAt(S1) only at a
  //       member's result cone. Since TOPSIDEFIX-3 it is read per position (below, ovlSideAt): every
  //       position of the side counts at its sort, so kompile's requires \equals{Bool, R}(cond, \dv true)
  //       count where a member's result cone holds Bool or the sort of a position in cond;
  //   (2) a function equation's head application, under the refined use test (an opaque function head,
  //       every other equation of the head clashing, a constructor-pattern left side binding every right
  //       side variable, an overlap test closed over the heads reaching a member). kore.k reads no such
  //       test (the backend's OVLCLEAN-7 is Rust's, crates/k-rust-backend), so here (2) exempts nothing:
  //       a function equation at a sort a member reaches leaves the family not clean, a ticket where a
  //       value was. That is the strict side, a precision limit, never a value;
  //   (3) \exists V. V = t, by its form: the bound V (ovlVarSortBut), and t where it is an application
  //       whose arguments are distinct element variables other than V (ovlWholeSideBut): t is then one
  //       element at each valuation, which every model of overload-equal over the family keeps (the
  //       one-value argument above, ovlOneValue's form with sort arguments allowed, so kompile's subsort
  //       sentence \exists V:S. V = inj{A,S}(F) is read). Any other t counts: \exists V. V =
  //       inj{Int,Exp}(\top{Int}()) states Int one element.
  // Alternative (MUTATIONS.toml topsidefix2-application-side-unread): rule
  // [t407-overload-equal-clean-application-side] .List, an application side read by its symbols alone,
  // as before TOPSIDEFIX-2.
  rule ovlWholeSide(`kore'ElemVar`(_:KoreId, _:KoreSort), _:KoreSort) => .List
  rule ovlWholeSide(`kore'SetVar`(_:KoreSetVarId, _:KoreSort), _:KoreSort) => .List
  rule [t407-overload-equal-clean-application-side]: ovlWholeSide(`kore'App`(_:KoreSymbolId, _:KoreSorts, _:KorePatterns), S:KoreSort) => ListItem(S)
  rule ovlWholeSide(P:KorePattern, S:KoreSort) => ovlWholeSide(andTop(P), S)
    requires andTop(P) =/=K P
  rule [t407-overload-equal-clean-whole-side]: ovlWholeSide(_:KorePattern, S:KoreSort) => ListItem(S) [owise]
  rule ovlWholeSideBut(A:KorePattern, B:KorePattern, V:KoreId, S:KoreSort, S1:KoreSort)
    => #if B ==K `kore'ElemVar`(V, S) andBool ovlOneTerm(A, V) #then .List #else ovlSideAt(A, S1) #fi
  rule ovlOneTerm(`kore'App`(_:KoreSymbolId, _:KoreSorts, Xs:KorePatterns), V:KoreId) => distinctVars(Xs, SetItem(V))
  rule ovlOneTerm(_, _) => false [owise]
  // TOPSIDEFIX-3 (k-rust-a8's ruling of 2026-12-04, KCore's second read concurring): exemption (1) is
  // read per position. A side constrains what each of its positions denotes, not only its operand:
  // h() = c2(Y:Exp), c2 a constructor from Exp into a sort T that no member's result sort reaches,
  // quantifies over every element of Exp through Y, the members' terms among them, whatever sort c2
  // lands in; with c2's one way written it makes c2 constant on Exp, so Exp one element and p(i)
  // inj{Int,Exp}(one())'s, which overload-equal contradicts
  // (native/controls/c5148-topsidefix3-function-equals-unreached-sort-application-nomodel, whose
  // default end is nomodel{t407}; kdtopside2 at fcdd23b45b answered the start's finals there, the side
  // exempt by its operand sort T). So a side is exempt by (1) only if no position in it, the operand
  // itself, a variable or a subterm at any depth, has a sort a member's result sort reaches
  // (ovlVarAbove's cone, ovlResultCone: since REACH the closure upward of the written subsort pairs and
  // of the symbols that carry a reached sort one way into another). ovlSideAt reads the operand at its
  // \equals's or \in's operand sort (ovlWholeSide) and every position below it (ovlInner): a variable
  // at its written sort, an application at its declaration's result sort at its sort arguments (resolved
  // with the symbols where the record is made, ovlPosSorts), \top, \bottom, \dv and every connective at
  // its sort parameter, a nested \ceil, \floor, \equals or \in at its own sort (its operands are
  // positions in turn). A position whose sort kore.k does not read (an undeclared head, another number
  // of sort arguments, a string literal) is counted as reaching every member (ovlAnyPos): the strict
  // side. The test is syntactic: no exemption reads what a sentence states, since a semantic exemption
  // is the reading the clean test is asked to license. Whether a symbol carries T back to Exp (a written
  // one way, constructor{}(), injective{}()) is asked since REACH, but only to count more: it widens the
  // cone (ovlResultCone, below), never exempts. Exemption (3), \exists V. V = t with t's head applied
  // to distinct element variables none of
  // them V (ovlOneTerm, distinctVars from SetItem(V): \exists V. V = p(V) states a fixed point and
  // counts), exempts its side's positions with it.
  // A sort variable is reached (rule [t407-overload-equal-clean-sort-variable]): an operand or a
  // position at a sort with a sort variable in it (axiom{R} .. X:R ..) ranges over every instance, the
  // members' result sorts and their cones among them, so (1) never exempts it; ovlVarTag records
  // ovlVarAny, which ovlVarAbove reads at every member's cone. The \equals's or \in's own result sort
  // (its second sort, R in \equals{S, R}) is no position of a side and is not read.
  // Counting more only turns a value into a ticket, never a ticket into a value.
  // Alternative (MUTATIONS.toml topsidefix3-operand-sort-only): rule
  // [t407-overload-equal-clean-side-positions] ovlWholeSide(A, S1) alone, the operand's sort read and
  // no position below it, as before TOPSIDEFIX-3.
  rule [t407-overload-equal-clean-side-positions]: ovlSideAt(A:KorePattern, S1:KoreSort) => ovlWholeSide(A, S1) ovlInner(A)
  rule ovlInner(P:KorePattern) => ovlInnerAll(subPatterns(P))
  rule ovlInnerAll(.List) => .List
  rule ovlInnerAll(ListItem(P:KorePattern) L) => ovlPosOf(P) ovlInner(P) ovlInnerAll(L)
  rule ovlInnerAll(ListItem(_) L) => ListItem(ovlAnyPos) ovlInnerAll(L) [owise]
  rule ovlPosOf(`kore'ElemVar`(_:KoreId, S:KoreSort)) => ListItem(S)
  rule ovlPosOf(`kore'SetVar`(_:KoreSetVarId, S:KoreSort)) => ListItem(S)
  rule ovlPosOf(`kore'App`(F:KoreSymbolId, Ss:KoreSorts, _:KorePatterns)) => ListItem(ovlAppPos(F, Ss))
  rule ovlPosOf(\left-assoc { } ( `kore'App`(F:KoreSymbolId, Ss:KoreSorts, _:KorePatterns) )) => ListItem(ovlAppPos(F, Ss))
  rule ovlPosOf(\right-assoc { } ( `kore'App`(F:KoreSymbolId, Ss:KoreSorts, _:KorePatterns) )) => ListItem(ovlAppPos(F, Ss))
  rule ovlPosOf(\top { S:KoreSort } ( )) => ListItem(S)
  rule ovlPosOf(\bottom { S:KoreSort } ( )) => ListItem(S)
  rule ovlPosOf(\not { S:KoreSort } ( _:KorePattern )) => ListItem(S)
  rule ovlPosOf(\and { S:KoreSort } ( _:KorePatterns )) => ListItem(S)
  rule ovlPosOf(\or { S:KoreSort } ( _:KorePatterns )) => ListItem(S)
  rule ovlPosOf(\implies { S:KoreSort } ( _:KorePattern , _:KorePattern )) => ListItem(S)
  rule ovlPosOf(\iff { S:KoreSort } ( _:KorePattern , _:KorePattern )) => ListItem(S)
  rule ovlPosOf(\exists { S:KoreSort } ( _:KoreElemVar , _:KorePattern )) => ListItem(S)
  rule ovlPosOf(\forall { S:KoreSort } ( _:KoreElemVar , _:KorePattern )) => ListItem(S)
  rule ovlPosOf(\ceil { _:KoreSort , S:KoreSort } ( _:KorePattern )) => ListItem(S)
  rule ovlPosOf(\floor { _:KoreSort , S:KoreSort } ( _:KorePattern )) => ListItem(S)
  rule ovlPosOf(\equals { _:KoreSort , S:KoreSort } ( _:KorePattern , _:KorePattern )) => ListItem(S)
  rule ovlPosOf(\in { _:KoreSort , S:KoreSort } ( _:KorePattern , _:KorePattern )) => ListItem(S)
  rule ovlPosOf(\next { S:KoreSort } ( _:KorePattern )) => ListItem(S)
  rule ovlPosOf(\rewrites { S:KoreSort } ( _:KorePattern , _:KorePattern )) => ListItem(S)
  rule ovlPosOf(\dv { S:KoreSort } ( _:KoreString )) => ListItem(S)
  rule ovlPosOf(_) => ListItem(ovlAnyPos) [owise]
  rule ovlPosSorts(_, .List) => .List
  rule ovlPosSorts(Sy, ListItem(ovlAppPos(F:KoreSymbolId, Ss:KoreSorts)) L) => ovlAppSort(Sy:Map [ F ] orDefault F, Ss) ovlPosSorts(Sy, L)
  rule ovlPosSorts(Sy, ListItem(linvPrem(Ps:List)) L) => linvPremOf(ovlPosSorts(Sy, Ps)) ovlPosSorts(Sy, L)   // LINVPREM, at ovlLinvSides
  rule ovlPosSorts(Sy, ListItem(X) L) => ListItem(X) ovlPosSorts(Sy, L) [owise]
  rule ovlAppSort(sym(Vs:KoreSortVars, _:KoreSorts, R:KoreSort, _), Ss:KoreSorts) => ovlInstSort(instOf(Vs, Ss, .Map), R)
  rule ovlAppSort(ali(Vs:KoreSortVars, _:KoreSorts, R:KoreSort), Ss:KoreSorts) => ovlInstSort(instOf(Vs, Ss, .Map), R)
  rule ovlAppSort(_, _) => ListItem(ovlAnyPos) [owise]
  rule ovlInstSort(theta(Th:Map), R:KoreSort) => ListItem(substSort(Th, R))
  rule ovlInstSort(_, _) => ListItem(ovlAnyPos) [owise]
  rule ovlVarSortBut(P:KorePattern, V:KoreId, S:KoreSort) => #if P ==K `kore'ElemVar`(V, S) #then .List #else ovlVarSort(P) #fi
  rule ovlVarTag(.List) => .Set
  rule ovlVarTag(ListItem(S:KoreSort) L) => SetItem(ovlVarAt(S)) |Set ovlVarTag(L)
    requires sortVarsOf(S) ==K .Set
  rule [t407-overload-equal-clean-sort-variable]: ovlVarTag(ListItem(S:KoreSort) L) => SetItem(ovlVarAny) |Set ovlVarTag(L)
    requires sortVarsOf(S) =/=K .Set
  rule ovlVarTag(ListItem(ovlAnyPos) L) => SetItem(ovlVarAny) |Set ovlVarTag(L)
  rule ovlVarTag(ListItem(linvAt(S:KoreSort)) L) => SetItem(ovlVarLinv(S)) |Set ovlVarTag(L)
  rule ovlVarTag(ListItem(_) L) => ovlVarTag(L) [owise]
  // The sorts a member's terms inhabit: its result sort and the cone above it in the written pairs'
  // closure (supersOf, section 18, the relation kore.k reads for commonBelow), read where ovlFamClean
  // is asked, after the pairs are recorded (writtenPairs).
  // REACH: the cone is every sort where an equality can force one between a member's terms and other
  // elements, and a member's terms reach further than the sorts above their result sort. Let f carry
  // elements of a reached sort A into a sort T one way (f(a) and f(b) meet only in f(a and b)), with a
  // value at every argument. A sentence at T that makes f(a) and f(b) one element (X:T = Y:T, all of T
  // one element, does so at every a and b) makes them meet, so f(a and b) is not empty, so a and b
  // meet: being elements, a = b. So an equality at T forces one at A, and through A at the member's
  // terms: with g(inj{Int,Exp}(X)) = p(X), c2 a constructor from Exp into T with its one way written,
  // and X:T \in Y:T (every two elements of T one), T is one element, c2's values meet, so Exp is one
  // element and p(i) is inj{Int,Exp}(one())'s element in every model, which overload-equal denies
  // (native/controls/c5298-reach-membership-collapse-nomodel, whose default end is nomodel{t407};
  // c5232 is the same with X:T = Y:T). The direction matters: the map runs from the reached sort A
  // into T. A map h from A into T that is not one way carries nothing back: T one element makes h
  // constant, which every A allows (native/controls/c5297-reach-non-injective-map-value, whose end is
  // the start's finals); and a
  // map from T into A is a function of T's elements, so equal elements of T give equal values whatever
  // the map, which says nothing of A's other elements. The arguments of f are read alike: f(a, c) and
  // f(b, c) one element forces a = b too, so T is reached where any argument of f is at a reached
  // sort. The closure is transitive (T reached, a one-way symbol from T into U reaches U, and so do
  // T's written supersorts: an injection at a written pair is one way with a value at every argument),
  // and it terminates: the walk (ovlReachList) visits each sort once, and the text declares finitely
  // many. The symbols read as one way: one whose one way is written (the facts' third Set, the form
  // factOf records, exactly the form ovlOneWaySen leaves out of the count, so a sentence the count
  // exempts as stating no equality is the one followed here), one carrying constructor{}() (kk:t396's
  // constructors-unless-equated reads its one way), one carrying injective{}() (kk:t493's
  // injectivity-unless-equated, kk:t801's at a function symbol). Each is read by the attribute's name
  // alone, equated or not, its value stated or not (a one way with no value at a forces nothing at
  // a): counting a sort no equality reaches through f only leaves a ticket where a value was, never a
  // value, and the test stays syntactic as TOPSIDEFIX-3's is. A symbol with sort parameters is read at
  // every instance: an argument sort with a sort variable is instantiated at a reached sort, so its
  // result is reached from every cone (ovlAnySrc), and a result sort with a sort variable is every sort
  // (ovlConeAll, which ovlVarAbove counts at once: the strict side). sortInjection{}() symbols are left
  // to the written pairs, the subsort edges above; an injection at a pair no subsort sentence writes
  // is no function there (kk:t413-inj-no-subsort-pair (2)), and one whose value a written sentence
  // states at such a pair is not followed (a limit of REACH). The fold visits symIds(At) (KEYSORDER2);
  // the cone is read by membership alone (ovlVarAbove's orBool), so the visit order changes nothing.
  // Alternative (MUTATIONS.toml reach-closure-dropped): rule [t407-overload-equal-clean-reach-closure]
  // M, the written pairs alone, as before REACH.
  // The edges are a function of Sy, At and In alone, not of X, so ovlReachOf reads them once a
  // context (ovlCx, section 3b's end; cost only).
  rule ovlResultCone(Sy, At, In, X:KoreSymbolId)
    => ovlConeOf(ovlReachOf(Sy, At, In), ovlResultOf(Sy:Map [ X ] orDefault X))
  rule ovlResultOf(sym(_, _, R:KoreSort, _)) => `kore'Sorts`(R, .KoreSorts)
  rule ovlResultOf(_) => .KoreSorts [owise]
  rule ovlConeOf(M, `kore'Sorts`(R:KoreSort, .KoreSorts)) => ovlReachList(M, ListItem(R) listOr(M:Map [ ovlAnySrc ] orDefault .List, .List), .Set)
  rule ovlConeOf(_, _) => .List [owise]
  rule [t407-overload-equal-clean-reach-closure]: ovlReachEdges(Sy, At, In, Ids, M) => ovlReachFold(Sy, At, In, Ids, M)
  rule ovlReachFold(_, _, _, .List, M) => M
  rule ovlReachFold(Sy, At, In, ListItem(F:KoreSymbolId) L, M)
    => ovlReachFold(Sy, At, In, L, ovlReachPut(M, ovlReachSrcs(Sy:Map [ F ] orDefault F), ovlReachDst(Sy:Map [ F ] orDefault F)))
    requires ovlReachSym(At, In, F)
  rule ovlReachFold(Sy, At, In, ListItem(_) L, M) => ovlReachFold(Sy, At, In, L, M) [owise]
  rule ovlReachSym(At, In, F:KoreSymbolId)
    => notBool injAttr(At, F)
       andBool (F in In orBool ctorAttr(At, F, #token("constructor", "KoreId")) orBool ctorAttr(At, F, #token("injective", "KoreId")))
  rule ovlReachSrcs(sym(_, As:KoreSorts, _, _)) => ovlReachSrcsOf(As)
  rule ovlReachSrcs(_) => .List [owise]
  rule ovlReachSrcsOf(.KoreSorts) => .List
  rule ovlReachSrcsOf(`kore'Sorts`(A:KoreSort, As:KoreSorts)) => ListItem(A) ovlReachSrcsOf(As)
    requires sortVarsOf(A) ==K .Set
  rule ovlReachSrcsOf(`kore'Sorts`(_:KoreSort, As:KoreSorts)) => ListItem(ovlAnySrc) ovlReachSrcsOf(As) [owise]
  rule ovlReachDst(sym(_, _, R:KoreSort, _)) => R requires sortVarsOf(R) ==K .Set
  rule ovlReachDst(_) => ovlConeAll [owise]
  rule ovlReachPut(M, .List, _) => M
  rule ovlReachPut(M, ListItem(A) L, D) => ovlReachPut(M:Map [ A <- ListItem(D) listOr(M:Map [ A ] orDefault .List, .List) ], L, D)
  rule ovlReachList(_, .List, _) => .List
  rule ovlReachList(M, ListItem(B:KoreSort) Ws, Sn) => ovlReachList(M, Ws, Sn) requires B in Sn
  rule ovlReachList(M, ListItem(B:KoreSort) Ws, Sn) => ListItem(B) ovlReachList(M, Ws listOr(M:Map [ B ] orDefault .List, .List), Sn SetItem(B))
    requires notBool B in Sn
  rule ovlReachList(_, ListItem(ovlConeAll) _, _) => ListItem(ovlConeAll)
  rule ovlReachList(M, ListItem(_) Ws, Sn) => ovlReachList(M, Ws, Sn) [owise]
  rule ovlVarAbove(_, ListItem(ovlConeAll) _) => true   // every sort reached (REACH): the strict side
  rule ovlVarAbove(Fu, .List) => ovlVarAny in Fu   // a position at a sort variable reaches every member's cone
  rule ovlVarAbove(Fu, ListItem(S:KoreSort) L) => ovlVarAt(S) in Fu orBool ovlLinvCounts(Fu, S) orBool ovlVarAbove(Fu, L)
  rule ovlVarAbove(Fu, ListItem(_) L) => ovlVarAbove(Fu, L) [owise]
  rule ovlFamClean(Fa, M:KoreSymbolId) => ovlAllClean(Fa, ovlFamOf(Fa, M))
  rule ovlAllClean(_, .List) => true
  rule ovlAllClean(facts(Fu, Di, In, At, Sy), ListItem(X:KoreSymbolId) L)
    => notBool ovlOtherEq(X) in Fu andBool notBool unitEquates(unitOf(Sy, At, X))
       andBool notBool ovlVarAbove(Fu, ovlResultCone(Sy, At, In, X))
       andBool notBool ovlNjCounts(facts(Fu, Di, In, At, Sy), X, listOr(At:Map [ ovlNjKey ] orDefault .List, .List))
       andBool notBool (lawAttr(At, X, #token("idem", "KoreId")) orBool lawAttr(At, X, #token("assoc", "KoreId"))
                        orBool lawAttr(At, X, #token("comm", "KoreId")))
       andBool ovlAllClean(facts(Fu, Di, In, At, Sy), L)
  rule ovlAllClean(_, _) => false [owise]
  // OVLFIX8 (item 1b; KCore's ruling of 2026-12-04 via a8): a no-junk sentence states no equality
  // where its generators are complete. A no-junk sentence is an \or{S}(D1, .., Dn) (under a \forall
  // prefix, nested disjunctions of S flattened by wtFlat, whatever its attributes): every element of
  // S lies in some Di. Its generators are complete where every constructor and every member of S is
  // a generator and every sort below S has its injection listed:
  //   - S is plain: no sort argument, no hook, no domain values (finPlainSort), so S's elements are
  //     the terms' alone, none a hook's value or a literal no generator lists;
  //   - every symbol whose declared result is S and that carries constructor{}() or is named by a
  //     symbol-overload{}() attribute (overloadNamed), an injection aside, is listed: some Di is
  //     \exists X1 .. \exists Xn. F(X1, .., Xn), its arguments exactly the distinct variables its
  //     prefix binds (a Di at narrower arguments lists less than all of F's terms, so it lists F not);
  //   - every written pair B < S has a listed \exists X:A. inj{A,S}(X) with A = B or B < A < S in the
  //     closed relation (an element of B reaches S through A, kk:t298-inj-triangle-chains).
  // Then every term of S built by a generator is already one of the Di's: the family's term model,
  // the members' terms at uncovered arguments kept apart from one another and from every other
  // generator as overload-equal states, satisfies the sentence, which equates no member's term with
  // any other generator's. It is not counted. The sentence still narrows models: a symbol of result
  // S that is no generator (kk:t396-ctor-attribute-alone reason (14)), as a function or an injection
  // at a pair off the written relation (kk:t413-inj-no-subsort-pair (4)), has its values placed among
  // the Di's by it, so a model where inj{S, S} names an element no Di holds is no model of it (V-KEEPS3
  // KEEPS3-07). That narrowing gives such a symbol's values, not a member's, so the uncovered
  // arguments' apartness this reader guards is untouched by it. Where the generators are not complete the sentence states that
  // every term of a left-out symbol (or an element of a sort below S no listed injection reaches) is
  // a listed generator's: an equation of terms that may be members' with other terms. It is counted
  // then, as every symbol it applies (ovlNjBy, asked only of a member the sentence
  // applies, so the completeness walk runs only there). A sentence that applies no member is not
  // counted at its sort here. Each
  // sentence is kept in the attribute map under ovlNjKey (the writer list of section 2) and decided
  // where ovlAllClean asks, once the written pairs, their closure and the overload attributes are in
  // the facts (convWith).
  // Alternative (MUTATIONS.toml ovlfix8-nojunk-complete-unread): rule
  // [t407-overload-equal-clean-nojunk-complete] true, every no-junk sentence read as complete.
  rule ovlNjBody(\forall { _:KoreSort } ( _:KoreElemVar , P:KorePattern )) => ovlNjBody(P)
  rule ovlNjBody(P:KorePattern) => wtFlat(P) [owise]
  rule ovlNjShape(P:KorePattern) => ovlNjOr(ovlNjBody(P))
  rule ovlNjOr(\or { _:KoreSort } ( _:KorePatterns )) => true
  rule ovlNjOr(_) => false [owise]
  rule ovlNjOccurs(P:KorePattern) => #if ovlNjShape(P) #then .List #else ovlOccurs(P) #fi
  // SYMSONCE: the sentence's symbols (symsList) are listed at a no-junk body alone, where the ovlNj
  // item keeps them; at every other body ovlNjPutB records nothing, so they are not listed there.
  rule ovlNjPut(At, P:KorePattern) => ovlNjPutB(At, ovlNjBody(P), P)
  rule ovlNjPutB(At, \or { S:KoreSort } ( Ds:KorePatterns ), P:KorePattern)
    => At [ ovlNjKey <- listOr(At:Map [ ovlNjKey ] orDefault .List, .List) ListItem(ovlNj(S, Ds, symsList(P))) ]
  rule ovlNjPutB(At, _, _) => At [owise]
  rule ovlNjCounts(_, _, .List) => false
  rule ovlNjCounts(Fa, X:KoreSymbolId, ListItem(ovlNj(S:KoreSort, Ds:KorePatterns, Os:List)) L)
    => ovlNjBy(ovlNjIn(X, Os), Fa, S, Ds) orBool ovlNjCounts(Fa, X, L)
  rule ovlNjCounts(Fa, X:KoreSymbolId, ListItem(_) L) => ovlNjCounts(Fa, X, L) [owise]
  // guard first (WTCOST): the completeness walk only where the sentence applies the member
  rule ovlNjBy(false, _, _, _) => false
  // the sentence counts where a sort-parametric overload member occurs (KDVARMEM, ovlMemberParametric,
  // section 3): ovlNjCtors selects members by cycResIs, which never selects a var-result member, so
  // the sentence is not read complete there and no family is read clean by it
  rule ovlNjBy(true, Fa, S:KoreSort, Ds:KorePatterns) => ovlMemberParametric(Fa) orBool notBool ovlNjComplete(Fa, S, ovlNjGens(Ds))
  rule [t407-overload-equal-clean-nojunk-complete]: ovlNjComplete(facts(Fu, _, _, At, Sy), S:KoreSort, Gs:List)
    => finPlainSort(At, S) andBool subPairsKey in_keys(At) andBool ovlNjCtors(At, Sy, Fu, S, Gs, resSymsAt(Sy, At, S)) andBool ovlNjPairs(At, Fu, S, Gs, writtenPairs(At))
  rule ovlNjComplete(_, _, _) => false [owise]
  rule ovlNjGens(.KorePatterns) => .List
  rule ovlNjGens(`kore'Patterns`(D:KorePattern, Ds:KorePatterns)) => ovlNjGen(D, .Set) ovlNjGens(Ds)
  rule ovlNjGen(\exists { _:KoreSort } ( `kore'ElemVar`(V:KoreId, _:KoreSort) , D:KorePattern ), Vs:Set) => ovlNjGen(D, Vs |Set SetItem(V))
    requires notBool V in Vs
  rule ovlNjGen(`kore'App`(F:KoreSymbolId, Ss:KoreSorts, Xs:KorePatterns), Vs:Set) => ListItem(ovlNjListed(F, Ss))
    requires distinctVars(Xs, .Set) andBool varNames(Xs) ==K Vs
  rule ovlNjGen(_, _) => .List [owise]
  // every constructor and member of S, no injection, listed at no sort argument. The walk reads
  // resSymsAt's list (kore-match.k, beside cycResIs): at a symbol it leaves out, cycResIs(Sy, F, S)
  // is false, so F's disjunction is true (its other operands total functions of values) and the
  // conjunction's value is that over symIds(At) (review r18 inv-triage, insert-unused-declarations;
  // cost only).
  rule ovlNjCtors(_, _, _, _, _, .List) => true
  rule ovlNjCtors(At, Sy, Fu, S:KoreSort, Gs:List, ListItem(F:KoreSymbolId) L)
    => (notBool cycResIs(Sy, F, S) orBool symHas(At, F, #token("sortInjection", "KoreId"))
        orBool notBool (symHas(At, F, #token("constructor", "KoreId")) orBool overloadNamed(F) in Fu)
        orBool ovlNjIn(ovlNjListed(F, .KoreSorts), Gs))
       andBool ovlNjCtors(At, Sy, Fu, S, Gs, L)
  rule ovlNjCtors(At, Sy, Fu, S:KoreSort, Gs:List, ListItem(_) L) => ovlNjCtors(At, Sy, Fu, S, Gs, L) [owise]
  // every written pair B < S reached by a listed injection inj{A,S}, A = B or B < A < S
  rule ovlNjPairs(_, _, _, _, .List) => true
  rule ovlNjPairs(At, Fu, S:KoreSort, Gs:List, ListItem(subPair(B:KoreSort, T:KoreSort)) L)
    => (T =/=K S orBool ovlNjVia(At, Fu, S, B, Gs)) andBool ovlNjPairs(At, Fu, S, Gs, L)
  rule ovlNjPairs(At, Fu, S:KoreSort, Gs:List, ListItem(_) L) => ovlNjPairs(At, Fu, S, Gs, L) [owise]
  rule ovlNjVia(_, _, _, _, .List) => false
  rule ovlNjVia(At, Fu, S:KoreSort, B:KoreSort, ListItem(ovlNjListed(I:KoreSymbolId, `kore'Sorts`(A:KoreSort, `kore'Sorts`(S2:KoreSort, .KoreSorts)))) L)
    => (S2 ==K S andBool symHas(At, I, #token("sortInjection", "KoreId"))
        andBool (A ==K B orBool (subBelow(B, A) in Fu andBool subBelow(A, S) in Fu)))
       orBool ovlNjVia(At, Fu, S, B, L)
  rule ovlNjVia(At, Fu, S:KoreSort, B:KoreSort, ListItem(_) L) => ovlNjVia(At, Fu, S, B, L) [owise]
  rule ovlNjIn(_, .List) => false
  rule ovlNjIn(K:KItem, ListItem(K2:KItem) L) => K ==K K2 orBool ovlNjIn(K, L)
  // OVLFIX8 (item 1a; KCore's and a8's ruling of 2026-12-04): a left inverse states no member
  // equality. An equation f(A1, .., An) = K (K an element variable, its side read through andTop as
  // OVLFIX7 reads it; at the top of the sentence or under one \implies) has a bare-variable side at
  // K's sort, which OVLFIX6 counts as speaking of every element there. It speaks of them only as
  // values f gives: the sentence states an equality of two members' terms only where two of its
  // instances, or an instance and another sentence, give f one argument and different right sides.
  // Two of its own instances cannot where K is determined by f's arguments: K occurs in an argument
  // Ai, or in the pattern Pi of a premise conjunct Xi \in Pi with Xi the argument variable Ai, and
  // every occurrence of K there stands only under symbols injective in every model: one with a
  // written one-way sentence (its \implies(\and(f(X..), f(Y..)), f(\and(X1, Y1), ..)), which holds at
  // every valuation; kompile writes it for kseq) or an injection at a pair S' strictly below S
  // (kk:t399-inj-coherence-convention (1), (3), closed transitively as kk:t298-inj-triangle-chains
  // reads the chains). Then two instances at one argument have their patterns share an element, an
  // injective symbol's applications share one only where their arguments do, down to K, which is one
  // element, so they agree on K. A further conjunct of the premise only drops instances. And no other
  // sentence gives f another value where, of the other sentences applying f, each is one of:
  //   - f's one-value sentence, or a domain sentence \ceil(f(I)) = D whose D is \top (f defined
  //     everywhere) or an \or with such an operand: a domain at least the image's. The inverse defined
  //     on the image, and at the further arguments anywhere, satisfies it;
  //   - the exact domain \ceil(f(I)) = \exists K. I = P, P the premise's image and K the value
  //     variable as written (under no premise, or \top): the injective image gives a partial inverse
  //     in the term model, defined exactly there. Read only where f has no use (below): a use under a
  //     one-value sentence may force f defined off the image;
  //   - a use is NOT read yet. KCore's ruling of 2026-12-04 via a8 reads an equation h(B..) = R with
  //     f in R as a use only where (i) h is an opaque function (injective in no reading, not hooked),
  //     (ii) every other equation of h clashes with it by apartness the decision states (disjoint
  //     requires and [owise] do not count), (b) h's arguments are constructor patterns and every
  //     variable of R occurs in them, and (c) the test is closed over the heads that reach a member
  //     through function calls; otherwise R is a claim. The reader written first (linvUse,
  //     since removed, as nothing called it) checked none of (i), (b), (c), so it is off: any other sentence
  //     applying f, a use among them, counts against the inverse (kompile's initKCell's project:S
  //     application among them: a precision gap, closed forward by a reader of that ruling).
  // A narrower domain, or any other sentence applying f, counts against the inverse: with the
  // forward equation at a member's term outside a narrower domain, that term is one in it. Every
  // condition reads the sentence's meaning, never f's name: a sentence of the shape that fails one
  // keeps its variable side.
  // The recording: ovlLinvSides gives the side of the shape linvAt(S), tagged ovlVarLinv(S) (not
  // ovlVarAt(S)); once the facts are complete (ctxWith), ovlLinvRecord reads each such sentence
  // against all the stated sentences and adds ovlLinvGood(S) or ovlLinvBad(S). A side at S counts
  // unless some sentence there is good and none bad (ovlLinvCounts). A reader of facts made without
  // ovlLinvRecord counts it, the strict side.
  // Alternative (MUTATIONS.toml ovlfix8-linv-injective-unread): rule
  // [t407-overload-equal-clean-left-inverse-injective] requires true, every symbol on K's path read
  // as injective.
  rule ovlLinvCounts(Fu, S:KoreSort) => ovlVarLinv(S) in Fu andBool notBool (ovlLinvGood(S) in Fu andBool notBool ovlLinvBad(S) in Fu)
  rule [t407-overload-equal-clean-left-inverse-side]: ovlLinvSides(\implies { _:KoreSort } ( Pr:KorePattern , E:KorePattern )) => linvPremSides(Pr) linvSide(E)
    requires linvShape(E)
  // LINVPREM: a left inverse's premise counts with its sentence. TOPSIDEFIX-3 counts every position of
  // an \in's side at its sort, so the premise X0 \in kseq(inj{Exp,KItem}(K), dotk) of c5090's projection
  // counted K at Exp and inj's application at KItem, both in g's result cone, and the family read not
  // clean though the sentence is read good (native/controls/c5090-ovlfix8-projection-left-inverse-clean,
  // unsupported:overload-uncovered where its default end is the start's finals). By meaning the premise asserts nothing
  // alone: \implies(Pr, E) holds at a valuation where Pr is empty or E holds, so what the sentence states
  // is the equation at the valuations the premise admits. Where it is read good (linvOk) that is a partial
  // function: at each element of the image the one K the image determines (injective path), nowhere else.
  // Every model of the other sentences extends to one of it: they apply f only in its one-value sentence
  // and domain sentences no narrower than the image (linvOthers; f no member, not overload-named), and
  // f's interpretation set to the inverse on the image, anything those sentences allow elsewhere, keeps
  // them, as it keeps every other symbol's interpretation and so every member's term. So the sentence,
  // premise included, narrows no model and equates no member's term with another, and none of its
  // positions is counted. Where it is read bad (or kore.k never reads it), every premise position counts,
  // the strict side. The recording: each premise position at a sort S without a sort variable is tagged
  // linvAt(S), as the right side's K is (ovlPosSorts reads an application's sort first, linvPremOf), so
  // ovlLinvRecord records ovlLinvGood(S) or ovlLinvBad(S) for it with the sentence, and ovlLinvCounts
  // counts S unless some sentence there is good and none bad. No exemption crosses to another sentence:
  // only a left-inverse-shaped sentence tags ovlVarLinv(S), every such sentence that factsOf collects is
  // one ovlLinvRecord reads (both leave claims and ovlStatesNoEq's forms out, and both read linvShape of
  // the equation under one \implies), and it records at every sort it tags, a bad one ovlLinvBad(S),
  // which outweighs every good record at S; any other sentence's position at S is ovlVarAt(S), which no
  // record reads. A position at a sort variable, or one whose sort is not read, stays ovlVarAny (rule
  // [t407-overload-equal-clean-sort-variable]), counted at every member as before. A new ovlLinvBad(S)
  // comes only from a bad sentence's premise position at S, which counted at S before LINVPREM, so no
  // family reads less clean than before.
  // Alternative (MUTATIONS.toml linvprem-premise-counted): rule
  // [t407-overload-equal-clean-left-inverse-premise] ovlVarSides(Pr), the premise's positions counted
  // whatever the sentence is read, as before LINVPREM.
  rule [t407-overload-equal-clean-left-inverse-premise]: linvPremSides(Pr:KorePattern) => ListItem(linvPrem(ovlVarSides(Pr)))
  rule linvPremOf(.List) => .List
  rule linvPremOf(ListItem(S:KoreSort) L) => ListItem(linvAt(S)) linvPremOf(L)
    requires sortVarsOf(S) ==K .Set
  rule linvPremOf(ListItem(X) L) => ListItem(X) linvPremOf(L) [owise]
  rule ovlLinvSides(E:KorePattern) => linvSide(E) requires linvShape(E)
  rule ovlLinvSides(P:KorePattern) => ovlVarSides(P) [owise]
  rule linvShape(\equals { _:KoreSort , _:KoreSort } ( `kore'App`(_:KoreSymbolId, .KoreSorts, _:KorePatterns) , B:KorePattern )) => linvIsVar(B)
  rule linvShape(_) => false [owise]
  rule linvIsVar(`kore'ElemVar`(_:KoreId, _:KoreSort)) => true
  rule linvIsVar(_) => false [owise]
  rule linvSide(\equals { _:KoreSort , _:KoreSort } ( A:KorePattern , B:KorePattern )) => linvAtOf(B) ovlVarSidesAll(ListItem(A))
  rule linvSide(_) => .List [owise]
  rule linvAtOf(`kore'ElemVar`(_:KoreId, S:KoreSort)) => ListItem(linvAt(S))
  rule linvAtOf(_) => .List [owise]
  rule linvPremL(\implies { _:KoreSort } ( Pr:KorePattern , _:KorePattern )) => ListItem(Pr)
  rule linvPremL(_) => .List [owise]
  rule linvEqOf(\implies { _:KoreSort } ( _:KorePattern , E:KorePattern )) => E
  rule linvEqOf(E:KorePattern) => E [owise]
  // After factsOf: each sentence whose variable sides hold a linvAt(S) is read as a left inverse or not.
  // ovlLinvRecordAll builds the List linvOk reads (linvIdx, then linvSens) from the facts'
  // value, so it is built once factsOf has returned, not held beside factsOf's work (SYMSONCE).
  rule ovlLinvRecordAll(St, Fa) => ovlLinvRecordIdx(St, linvSens(St), Fa)
  rule ovlLinvRecordIdx(St, Ls, Fa) => ovlLinvRecord(St, ListItem(linvIdx(linvIdxOf(Ls, .Map))) Ls, Fa)
  rule ovlLinvRecord(.List, _, Fa) => Fa
  rule ovlLinvRecord(ListItem(stated(_, P:KorePattern, As)) Ls, St, Fa) => ovlLinvRecord(Ls, St, linvRead(Fa, P, linvOk(Fa, St, P)))
    requires notBool claimAttr(As) andBool linvShape(linvEqOf(P)) andBool notBool ovlStatesNoEq(P)
  rule ovlLinvRecord(ListItem(_) Ls, St, Fa) => ovlLinvRecord(Ls, St, Fa) [owise]
  // LINVLEFT: a sentence read as no left inverse is an equation like any other, so all its sides
  // count, the left side's positions among them. linvSide records of an equation f(A1, .., An) = K
  // the side linvAt(S) at K's sort S and the nested \equals and \in below the left side
  // (ovlVarSidesAll), not the left side's own positions: the arguments Ai and every position in them.
  // That is right only where the sentence is a left inverse: two of its instances at one argument
  // then agree on K, so it relates no two elements the arguments range over, and its one claim is the
  // value at K's sort, the exemption ovlLinvCounts reads. Where it is none, nothing holds the
  // arguments apart: f(X0:Exp) = K:T with K free (not determined by X0) states at every valuation that
  // f(x) is every element k of T, so T is one element; with a constructor c2 from Exp into T whose one
  // way is written (any written sentence carrying T back to Exp) Exp is one element, and the members'
  // terms in Exp are one with every injected term, which overload-equal denies
  // (native/controls/c5230-linvleft-function-free-value-and-top-nomodel, f(X0:Exp) = \and(K:T,
  // \top{T}()), and c5231, the bare K:T; main at 7b1de56910 read the sentence bad, counted only
  // linvAt(T) at T, which no member's cone holds, read the family clean and answered the start's
  // finals there, a wrong value). As at TOPSIDEFIX-3 the test is syntactic: a position at a sort a
  // member's result cone holds counts, whether or not a written sentence carries the equality there
  // (since REACH the cone follows the symbols that carry a reached sort one way into another, c2
  // among them: ovlResultCone; native/controls/c5232, whose positions are all at T, was its wrong
  // value). So a sentence read bad records, beside its ovlLinvBad(S), every side
  // ovlVarSides(\equals ..) records of any other equation (ovlVarSides(P), the premise's and both
  // operands', each position at its sort, ovlPosSorts as ovlEqRecord resolves them): the left side's
  // positions count unless THIS sentence is read good. A sentence read good keeps them exempt, as
  // before: kompile's projections project:S(X0:SortK{}) = \and(K:S, \top) under X0 \in kseq(inj(K),
  // dotk) are left inverses, and X0's position at SortK is no claim about the members' terms beyond
  // the inverse's. The record is per sentence, made once the facts are complete (ctxWith). A clean test asked of facts before
  // ovlLinvRecord (none is known; the recorders inside factsOf were not traced for one) would count
  // linvAt(S) but not the left side's positions. Counting more only turns a value into a ticket.
  // Alternative (MUTATIONS.toml linvleft-bad-left-positions-unread): rule
  // [t407-overload-equal-clean-left-inverse-bad-sides] linvPut alone, the left side's positions
  // unread at a bad sentence, as before LINVLEFT.
  // Both readings hand linvPut the tagged positions through ovlPosSorts (LINVPREM: a premise position
  // linvPrem(..) is resolved to linvAt(S) at its application sort there), so a bad sentence records
  // ovlLinvBad at its premise's sorts too, and its premise positions are among ovlVarSides(P) as well.
  rule linvRead(facts(Fu, Di, In, At, Sy), P:KorePattern, true) => linvPut(facts(Fu, Di, In, At, Sy), ovlPosSorts(Sy, ovlVarsOf(P)), true)
  rule [t407-overload-equal-clean-left-inverse-bad-sides]: linvRead(facts(Fu, Di, In, At, Sy), P:KorePattern, false) => linvSidesPut(linvPut(facts(Fu, Di, In, At, Sy), ovlPosSorts(Sy, ovlVarsOf(P)), false), ovlVarSides(P))
  rule linvRead(Fa, _, _) => Fa [owise]
  rule linvSidesPut(facts(Fu, Di, In, At, Sy), L) => facts(Fu |Set ovlVarTag(ovlPosSorts(Sy, L)), Di, In, At, Sy)
  rule linvSidesPut(Fa, _) => Fa [owise]
  rule linvPut(Fa, .List, _) => Fa
  // |Set, not concatenation: since LINVPREM one sentence records a sort as often as it has positions there
  rule linvPut(facts(Fu, Di, In, At, Sy), ListItem(linvAt(S:KoreSort)) L, true) => linvPut(facts(Fu |Set SetItem(ovlLinvGood(S)), Di, In, At, Sy), L, true)
  rule linvPut(facts(Fu, Di, In, At, Sy), ListItem(linvAt(S:KoreSort)) L, false) => linvPut(facts(Fu |Set SetItem(ovlLinvBad(S)), Di, In, At, Sy), L, false)
  rule linvPut(Fa, ListItem(_) L, B) => linvPut(Fa, L, B) [owise]
  rule linvOk(Fa, St, P:KorePattern) => linvOkEq(Fa, St, P, linvPremL(P), linvEqOf(P))
  // ovlLinvRecord runs before convFacts. linvInjSym reads the closure already in the
  // attributes, since a rewrite axiom can supply either the forward or the reverse edge.
  // SYMSONCE: the stated sentences follow as linvSen(Q, As, symsList(Q)) (linvSens), in St's order,
  // each with the symbols it applies listed once, so the scans over them (linvOthers, linvAnyUseIn)
  // read linvApplies(Q, F), which is linvListHas(symsList(Q), F), off that list instead of walking Q
  // again at every candidate sentence. The list is symsList(Q) itself, so each test has its value.
  // Q34: the first item, linvIdx, maps each symbol F to the linvSen items whose symbol list holds F,
  // in St's order, each once however often its sentence applies F (Seen). linvOthers and
  // linvAnyUseIn take F's items (linvFor) where they took every item: their rules take an item only
  // where it is a linvSen whose list holds F (linvListHas(Ss, F)) and pass over every other by
  // [owise], so the items linvFor leaves out are exactly ones they passed over, and the conjunction
  // (disjunction) over what is left, in the same order, has the same value.
  rule linvSens(.List) => .List
  rule linvSens(ListItem(stated(_, Q:KorePattern, As:List)) L) => ListItem(linvSen(Q, As, symsList(Q))) linvSens(L)
  rule linvSens(ListItem(X) L) => ListItem(X) linvSens(L) [owise]
  rule linvIdxOf(.List, M) => M
  rule linvIdxOf(ListItem(linvSen(Q:KorePattern, As:List, Ss:List)) L, M) => linvIdxOf(L, linvIdxPut(M, Ss, linvSen(Q, As, Ss), .Set))
  rule linvIdxOf(ListItem(_) L, M) => linvIdxOf(L, M) [owise]
  rule linvIdxPut(M, .List, _, _) => M
  rule linvIdxPut(M, ListItem(F:KoreSymbolId) L, H, Seen) => linvIdxPut(M [ F <- listOr(M [ F ] orDefault .List, .List) ListItem(H) ], L, H, Seen SetItem(F))
    requires notBool F in Seen
  rule linvIdxPut(M, ListItem(_) L, H, Seen) => linvIdxPut(M, L, H, Seen) [owise]
  // F's items: the index's entry where the List carries it (ovlLinvRecordIdx), else the whole List,
  // which the scans' own tests filter.
  rule linvFor(ListItem(linvIdx(M)) _, F:KoreSymbolId) => listOr(M [ F ] orDefault .List, .List)
  rule linvFor(St, _) => St [owise]
  // LINVLEFT: f carrying constructor{}() is no left inverse. The argument above builds a model in
  // which f is the inverse defined on the image, its values the elements K the image is made of. A
  // constructor's terms are what the constructor conventions read (kk:t401-inj-ctor-distinct's
  // separation from the other constructors and injections of its sort, the no-junk counting of its
  // generators), so that inverse, whose values are other constructors' terms, need not satisfy them:
  // the sentence may then state an equality the clean test must count. Read bad: the strict side.
  rule linvOkEq(facts(Fu, Di, In, At, Sy), St, P:KorePattern, PrL,
                \equals { _:KoreSort , _:KoreSort } ( `kore'App`(F:KoreSymbolId, .KoreSorts, Args:KorePatterns) , B:KorePattern ))
    => notBool overloadNamed(F) in Fu
       andBool notBool symHas(At, F, #token("constructor", "KoreId"))
       andBool linvDet(facts(Fu, Di, In, At, Sy), linvIms(Args, PrL), B)
       andBool linvOthers(linvFor(St, F), St, F, P, linvImg(Args, PrL), B, SetItem(F))
    requires linvIsVar(B)
  rule linvOkEq(_, _, _, _, _) => false [owise]
  // The image an exact domain is compared with: f unary at an argument variable, its memberships' patterns.
  rule linvImg(`kore'Patterns`(`kore'ElemVar`(X:KoreId, _:KoreSort), .KorePatterns), PrL) => linvMemIn(PrL, X)
  rule linvImg(_, _) => .List [owise]
  // The patterns K is read in: each argument, an argument variable Xi by its premise memberships'
  // patterns where it has some.
  rule linvIms(.KorePatterns, _) => .List
  rule linvIms(`kore'Patterns`(`kore'ElemVar`(X:KoreId, S:KoreSort), Ps:KorePatterns), PrL) => linvMemOr(linvMemIn(PrL, X), `kore'ElemVar`(X, S)) linvIms(Ps, PrL)
  rule linvIms(`kore'Patterns`(A:KorePattern, Ps:KorePatterns), PrL) => ListItem(A) linvIms(Ps, PrL) [owise]
  rule linvMemOr(.List, A:KorePattern) => ListItem(A)
  rule linvMemOr(L, _) => L [owise]
  rule linvMemIn(ListItem(Pr:KorePattern), X:KoreId) => linvMemP(Pr, X)
  rule linvMemIn(_, _) => .List [owise]
  rule linvMemP(\and { _:KoreSort } ( Ps:KorePatterns ), X:KoreId) => linvMemPs(patList(Ps), X)
  rule linvMemP(\in { _:KoreSort , _:KoreSort } ( `kore'ElemVar`(Y:KoreId, _:KoreSort) , Pat:KorePattern ), X:KoreId) => ListItem(Pat) requires X ==K Y
  rule linvMemP(_, _) => .List [owise]
  rule linvMemPs(.List, _) => .List
  rule linvMemPs(ListItem(P:KorePattern) L, X:KoreId) => linvMemP(P, X) linvMemPs(L, X)
  rule linvMemPs(ListItem(_) L, X:KoreId) => linvMemPs(L, X) [owise]
  rule linvDet(Fa, Ims, `kore'ElemVar`(K:KoreId, _:KoreSort)) => linvHasAll(Ims, K) andBool linvInjAll(Fa, Ims, K)
  rule linvDet(_, _, _) => false [owise]
  rule linvHas(`kore'ElemVar`(Y:KoreId, _:KoreSort), K:KoreId) => Y ==K K
  rule linvHas(P:KorePattern, K:KoreId) => linvHasAll(subPatterns(P), K) [owise]
  rule linvHasAll(.List, _) => false
  rule linvHasAll(ListItem(P:KorePattern) L, K:KoreId) => linvHas(P, K) orBool linvHasAll(L, K)
  rule linvHasAll(ListItem(_) L, K:KoreId) => linvHasAll(L, K) [owise]
  rule linvInj(_, `kore'ElemVar`(_:KoreId, _:KoreSort), _) => true
  rule [t407-overload-equal-clean-left-inverse-injective]: linvInj(Fa, `kore'App`(G:KoreSymbolId, Ss:KoreSorts, Ps:KorePatterns), K:KoreId) => linvInjAll(Fa, patList(Ps), K)
    requires linvInjSym(Fa, G, Ss)
  rule linvInj(_, P:KorePattern, K:KoreId) => notBool linvHas(P, K) [owise]
  rule linvInjAll(_, .List, _) => true
  rule linvInjAll(Fa, ListItem(P:KorePattern) L, K:KoreId) => linvInj(Fa, P, K) andBool linvInjAll(Fa, L, K)
  rule linvInjAll(Fa, ListItem(_) L, K:KoreId) => linvInjAll(Fa, L, K) [owise]
  rule linvInjSym(facts(_, _, In, _, _), G:KoreSymbolId, .KoreSorts) => G in In
  rule linvInjSym(facts(_, _, _, At, Sy), G:KoreSymbolId, `kore'Sorts`(A:KoreSort, `kore'Sorts`(S:KoreSort, .KoreSorts)))
    => injSym(Sy, At, G) andBool subBelow(A, S) in theoryClosure(At) andBool S =/=K A andBool subAsk(theoryClosure(At), S, A) ==K subNo
  rule linvInjSym(_, _, _) => false [owise]
  rule linvListHas(.List, _) => false
  rule linvListHas(ListItem(X) L, F:KoreSymbolId) => X ==K F orBool linvListHas(L, F)
  rule linvApplies(Q:KorePattern, F:KoreSymbolId) => linvListHas(symsList(Q), F)
  // Compare copies by the same equality that linvOkEq reads (R8B-06, c8116/7).
  // Meeting the result with top in either order is the identity (t745).
  // Keep the whole premise, sorts and left side. In particular two different
  // images constraining one projection must still count against each other.
  rule linvKey(\implies { S:KoreSort } ( P:KorePattern , E:KorePattern )) => \implies { S } ( P , linvKey(E) )
  rule linvKey(\equals { S:KoreSort , T:KoreSort } ( A:KorePattern , B:KorePattern )) => \equals { S , T } ( A , andTop(B) )
  rule linvKey(P:KorePattern) => P [owise]
  // The other sentences applying F (claims are no sentences of the theory).
  rule linvOthers(.List, _, _, _, _, _, _) => true
  // Ss is symsList(Q) (linvSens), so linvListHas(Ss, F) is linvApplies(Q, F).
  rule linvOthers(ListItem(linvSen(Q:KorePattern, As:List, Ss:List)) L, St, F:KoreSymbolId, Self:KorePattern, ImgL, Kp:KorePattern, Seen)
    => linvOther(St, F, Q, ImgL, Kp, Seen) andBool linvOthers(L, St, F, Self, ImgL, Kp, Seen)
    requires notBool claimAttr(As) andBool linvKey(Q) =/=K linvKey(Self) andBool linvListHas(Ss, F)
  rule linvOthers(ListItem(_) L, St, F:KoreSymbolId, Self, ImgL, Kp, Seen) => linvOthers(L, St, F, Self, ImgL, Kp, Seen) [owise]
  rule linvOther(St, F:KoreSymbolId, Q:KorePattern, ImgL, Kp:KorePattern, _)
    => ovlOneValue(Q) orBool linvDom(Q, F, ImgL, Kp, notBool linvAnyUse(St, F, Q))
  // A domain sentence of F, read under no premise but \top for the exact form (Ex: the exact form is read).
  rule linvDom(\implies { _:KoreSort } ( \top { _:KoreSort } ( ) , E:KorePattern ), F:KoreSymbolId, ImgL, Kp, Ex) => linvDom(E, F, ImgL, Kp, Ex)
  rule linvDom(\equals { _:KoreSort , _:KoreSort } ( \ceil { _:KoreSort , _:KoreSort } ( `kore'App`(F2:KoreSymbolId, .KoreSorts, `kore'Patterns`(`kore'ElemVar`(I:KoreId, _:KoreSort), .KorePatterns)) ) , D:KorePattern ), F:KoreSymbolId, ImgL, Kp, Ex)
    => F2 ==K F andBool linvDomRhs(D, I, ImgL, Kp, Ex)
  rule linvDom(_, _, _, _, _) => false [owise]
  rule linvDomRhs(\top { _:KoreSort } ( ), _, _, _, _) => true
  rule linvDomRhs(\or { _:KoreSort } ( Ps:KorePatterns ), I:KoreId, ImgL, Kp, Ex) => linvDomAny(patList(Ps), I, ImgL, Kp, Ex)
  rule linvDomRhs(\exists { _:KoreSort } ( `kore'ElemVar`(K:KoreId, KS:KoreSort) , \equals { _:KoreSort , _:KoreSort } ( `kore'ElemVar`(I2:KoreId, _:KoreSort) , Img:KorePattern ) ), I:KoreId, ImgL, Kp, Ex)
    => Ex andBool I2 ==K I andBool I =/=K K andBool ImgL ==K ListItem(Img) andBool Kp ==K `kore'ElemVar`(K, KS)
  rule linvDomRhs(_, _, _, _, _) => false [owise]
  rule linvDomAny(.List, _, _, _, _) => false
  rule linvDomAny(ListItem(D:KorePattern) L, I:KoreId, ImgL, Kp, Ex) => linvDomRhs(D, I, ImgL, Kp, Ex) orBool linvDomAny(L, I, ImgL, Kp, Ex)
  rule linvDomAny(ListItem(_) L, I:KoreId, ImgL, Kp, Ex) => linvDomAny(L, I, ImgL, Kp, Ex) [owise]
  rule linvAnyUse(St, F:KoreSymbolId, Q:KorePattern) => linvAnyUseIn(linvFor(St, F), F, Q)   // F's items (linvFor)
  rule linvPremSyms(\implies { _:KoreSort } ( Pr:KorePattern , _:KorePattern )) => symsList(Pr)
  rule linvPremSyms(_) => .List [owise]
  rule linvAnyUseIn(.List, _, _) => false
  // SYMSONCE: one rule per value of the cheap test (ANDSC3's second form): linvIsUseOf, which walks Q's
  // head, premise and right side, is asked only of a sentence other than D that applies F (Ss is
  // symsList(Q), linvSens), where the conjunction's value is its; elsewhere the conjunction is false
  // and the disjunction is the rest's, the [owise] rule.
  rule linvAnyUseIn(ListItem(linvSen(Q:KorePattern, _, Ss:List)) L, F:KoreSymbolId, D:KorePattern)
    => linvIsUseOf(linvEqOf(Q), F, Q) orBool linvAnyUseIn(L, F, D)
    requires linvKey(Q) =/=K linvKey(D) andBool linvListHas(Ss, F)
  rule linvAnyUseIn(ListItem(_) L, F:KoreSymbolId, D) => linvAnyUseIn(L, F, D) [owise]
  rule linvIsUseOf(\equals { _:KoreSort , _:KoreSort } ( `kore'App`(H:KoreSymbolId, Hs:KoreSorts, Bs:KorePatterns) , R:KorePattern ), F:KoreSymbolId, Q:KorePattern)
    => H =/=K F andBool notBool linvApplies(`kore'App`(H, Hs, Bs), F) andBool notBool linvListHas(linvPremSyms(Q), F) andBool linvApplies(R, F)
  rule linvIsUseOf(_, _, _) => false [owise]
  // kk:t407#overload-equal states both injectivity and separation from
  // strict injections directly at arguments no more specific member covers.
  // Prove this for every argument of M by excluding every other named
  // production at some argument sort. Use subAsk so a schema cannot be
  // mistaken for a missing edge. Require one result sort and one fully
  // read constructor family. No descent through covered arguments is
  // needed here. A further equation cannot withdraw either fact. If it
  // contradicts one, existence of a model is P3 (T3, Q23).
  // A law cell is another matter: there the pick states neither fact
  // (k-rust-a8's ruling OVLCLEAN, 2026-12-14: kk:t407-overload-uncovered's
  // overload-equal statements are withheld at a member that is a law cell,
  // on the scope of kk:t396-ctor-attribute-alone's rule 5). The statements
  // are no-confusion facts about member terms, and a law the text's own
  // conventions add (unit: kk:t100-ctor-unit (2); assoc, comm, idem:
  // kk:t406-ctor-algebraic-attribute (5)) equates those terms with others:
  // comm makes p(1, 2) and p(2, 1) one element, so p is not injective, and a
  // unit law makes c(e, Y) Y's element. A default does not state what the
  // text's own laws contradict, so nothing is stated of the member's terms,
  // and whether p(1, 1) is inj(1)'s element is unstated: the model with
  // p(1, 1) = inj(1) keeps every sentence and the law. The statements are
  // withheld at every member that is a law cell or more specific than one
  // (k-rust-a8, PRE-OVLLAW review, 2026-12-14): the overload axiom carries a
  // law at a more general member down to the specific member's terms (g comm
  // and g(inj(X), inj(Y)) = p(X, Y) give p(X, Y) = p(Y, X)). Above a law cell
  // withholding states less than is owed, precision only. The readers are
  // symbol-level, so kore.k withholds at the whole family, the sound side
  // (ovlFamLaw, below), as ovlAllClean's law conjunct does for the clean
  // readers, and with the same two tests: a unit law kore.k reads
  // (unitEquates) and an assoc, comm or idem attribute, read by name
  // (coarser than rule 5's shape test convLawAt, the sound side: an
  // attribute at a shape where no form of its law is well sorted only
  // withholds a fact). Where the test fails, oneWayWhy's member injectivity
  // is the unstated fact and injOvlApart falls to its clean disjunct, which
  // fails as well, so the injection pair answers unsupported:overload-uncovered
  // (ovlInjUnclean). Controls c10600 (p comm against an injection) and
  // c10607 (p comm against itself, its injectivity) kill the mutation
  // ovlleaf-law-unread, which drops the test. The same test withholds an
  // injective{}() a member carries (oneWayWhy's attrInjOneWay, section 3):
  // t493's and t801's defaults state injectivity unless the text's laws
  // equate the symbol's terms, and the law at a more general member does
  // (controls c10609 and c10610). The mutation ovlfam-law-member-only reads
  // the member alone and is killed where the law is at a more general member
  // (c10610, c4932).
  rule ovlLeaf(facts(Fu, Di, In, At, Sy), M:KoreSymbolId)
    => ovlFamClosed(facts(Fu, Di, In, At, Sy), M)
       andThenBool notBool ovlFamLaw(facts(Fu, Di, In, At, Sy), M)
       andThenBool ovlLeafAll(facts(Fu, Di, In, At, Sy), M, ovlFamOf(facts(Fu, Di, In, At, Sy), M), symIds(At))
    requires ovlMember(M) in Di
  rule ovlLeaf(_, _) => false [owise]
  // Some member of M's overload family is a law cell; false where M is no member.
  rule ovlFamLaw(facts(Fu, Di, In, At, Sy), M:KoreSymbolId)
    => notBool ovlAllLawFree(facts(Fu, Di, In, At, Sy), ovlFamOf(facts(Fu, Di, In, At, Sy), M))
    requires ovlMember(M) in Di
  rule ovlFamLaw(_, _) => false [owise]
  rule ovlAllLawFree(_, .List) => true
  rule ovlAllLawFree(facts(Fu, Di, In, At, Sy), ListItem(X:KoreSymbolId) L)
    => notBool unitEquates(unitOf(Sy, At, X))
       andBool notBool (lawAttr(At, X, #token("idem", "KoreId")) orBool lawAttr(At, X, #token("assoc", "KoreId"))
                        orBool lawAttr(At, X, #token("comm", "KoreId")))
       andBool ovlAllLawFree(facts(Fu, Di, In, At, Sy), L)
  rule ovlAllLawFree(_, _) => false [owise]
  rule ovlLeafAll(_, _, _, .List) => true
  rule ovlLeafAll(facts(Fu, Di, In, At, Sy), M:KoreSymbolId, Fam, ListItem(X:KoreSymbolId) L)
    => (notBool overloadNamed(X) in Fu orBool X ==K M
        orBool (X in Fam andBool sameResult(Sy, M, X) andBool ovlNotBelow(Fu, ovlSorts(Sy, X), ovlSorts(Sy, M))))
       andBool ovlLeafAll(facts(Fu, Di, In, At, Sy), M, Fam, L)
  rule ovlLeafAll(_, _, _, _) => false [owise]
  rule ovlNotBelow(Fu, `kore'Sorts`(A:KoreSort, As:KoreSorts), `kore'Sorts`(B:KoreSort, Bs:KoreSorts))
    => (A =/=K B andBool subAsk(Fu, A, B) ==K subNo) orBool ovlNotBelow(Fu, As, Bs)
  rule ovlNotBelow(_, _, _) => false [owise]
  // A member against an injection into its sort (OVLFIX2, Finding B; a8's ruling 2026-12-04, fix
  // (2)). t407's reading overload-equal states it: P(x), x covered by no overload more specific than
  // P, shares no element "with inj{S',S}(v) for S' below S and S not below or equal to S'"
  // (kk:t407-overload-uncovered#overload-equal; its reason (5): at uncovered arguments nothing gives
  // P's term another sort than S, so kk:t401-inj-ctor-distinct's projection reaches it as it reaches
  // a constructor without overloads). In a family closed under meets every member's term at every
  // argument is so apart, by the induction ovlOutside's comment gives: at a covered argument it is a
  // more specific member's term at arguments no overload more specific than that member covers. So
  // under the pick there (registry row overload-uncovered-arguments, policy meet-closed-family) the
  // pair is apart. The guards: I an injection symbol (injSym) at A, S with A strictly below S in the
  // closed relation, as t401's own reader injCtorApart takes it (section 18); M a member as
  // ovlOutside reads one (named by an overload attribute, ctorSym, no constructor overloading a
  // function) at no sort argument, of result sort S (t401Decl), whose family heads no other equation
  // (ovlFamClean: a written g(X) = inj{A,S}(a) would make a member's term that injection's), and
  // whose family section 3b reads closed under meets (ovlFamClosed). apartAt reads it beside
  // injCtorApart, so it is read only where the text declares exactly one sortInjection{}() symbol
  // (apartInjSym; kk:t841-several-sort-injections). A family decided not meet-closed, or whose
  // closure is not decided, answers as before (apartWhy: the unstated fact).
  // OVLFIX3 (a8's item A): t407's statement holds at uncovered arguments only, and the rule takes no
  // argument test. It reaches covered ones by the induction above, which needs every overload axiom
  // of the family to equate two terms of ONE result sort S: an axiom whose more specific member has a
  // lower result sort makes Q(inj(k)) inj(P(k)), an injection into S, and the induction would fail
  // there. Such an axiom is not of ovlAxiom's form (sameResult), so its member is no ovlMember, and
  // ovlFamClosed holds only where every symbol an overload attribute names is one (ovlAllRead): that
  // family is never read here. S' below S and S not below or equal to S' are the subBelow tests.
  // The chain at a covered argument, by those guards (OVLFIX5): every member is of one result sort S
  // (sameResult, which ovlAxiom requires of every read axiom) and every symbol an overload attribute
  // names is a read member (ovlAllRead), so a covered Q(inj(k)) is, by the overload axioms, the term
  // P(k) of the most specific member P covering it (one by the meet closure), an S-term at arguments
  // no overload more specific than P covers; there overload-equal separates P(k) from inj{A,S}(v); and
  // the family clean (ovlFamClean) leaves no other sentence to make Q(inj(k)) anything else
  // (native/controls/c4959-ovlfix5-covered-general-injection-apart: g(inj{Int,Exp}(one())) against
  // inj{Key,Exp}(X) is apart, the start final).
  // Alternative (MUTATIONS.toml ovlfix2-injection-unread): rule [t407-overload-equal-injection]
  // false, the pair the unstated fact as before OVLFIX2.
  rule [t407-overload-equal-injection]: injOvlApart(facts(Fu, Di, In, At, Sy), I:KoreSymbolId, `kore'Sorts`(A:KoreSort, `kore'Sorts`(S:KoreSort, .KoreSorts)), M:KoreSymbolId, .KoreSorts)
    => injCtorStrict(injSym(Sy, At, I) andBool subBelow(A, S) in Fu andBool S =/=K A
       andBool overloadNamed(M) in Fu andBool ctorSym(Sy, At, M) andBool notBool ovlFnHead(M) in Di
       andBool M in_keys(Sy) andBool t401Decl(Sy:Map [ M ] orDefault M, S), Fu, S, A)
       andThenBool (ovlLeaf(facts(Fu, Di, In, At, Sy), M)
         orElseBool (ovlFamClean(facts(Fu, Di, In, At, Sy), M) andBool ovlFamClosed(facts(Fu, Di, In, At, Sy), M)))
  rule injOvlApart(_, _, _, _, _) => false [owise]
  rule ovlFamOf(Fa, M:KoreSymbolId) => ovlFamily(Fa, ListItem(M), SetItem(M), ListItem(M))
  // M's family is read once (ovlFamClosedIn's Fam) and passed to both places of ovlAllMeet, which
  // each read ovlFamOf(.., M) themselves before: ovlFamOf is a total function of (facts, M), and the
  // strict andBool read it at every application, so Fam is the List each read gave (cost only; no
  // value changes). cycOvlFreeIn passes the family it has already read.
  // ovlAllRead walks ovlScanIds (below ovlScan): a symbol it leaves out has no overloadNamed item in
  // Fu, where ovlAllRead's test is true, so the conjunction is the same (cost only).
  rule ovlFamClosed(facts(Fu, Di, In, At, Sy), M:KoreSymbolId)
    => ovlFamClosedIn(facts(Fu, Di, In, At, Sy), M, ovlFamOf(facts(Fu, Di, In, At, Sy), M))
  rule ovlFamClosedIn(facts(Fu, Di, In, At, Sy), M:KoreSymbolId, Fam:List)
    => ovlMember(M) in Di andBool ovlAllRead(facts(Fu, Di, In, At, Sy), ovlScanIds(facts(Fu, Di, In, At, Sy)))
       andBool ovlAllMeet(facts(Fu, Di, In, At, Sy), Fam, Fam)
  rule ovlFamOpen(facts(Fu, Di, In, At, Sy), M:KoreSymbolId)
    => ovlMember(M) in Di andBool ovlAllRead(facts(Fu, Di, In, At, Sy), ovlScanIds(facts(Fu, Di, In, At, Sy)))
       andBool ovlAllDecided(facts(Fu, Di, In, At, Sy), ovlFamOf(facts(Fu, Di, In, At, Sy), M))
       andBool notBool ovlAllMeet(facts(Fu, Di, In, At, Sy), ovlFamOf(facts(Fu, Di, In, At, Sy), M), ovlFamOf(facts(Fu, Di, In, At, Sy), M))
  // The missing fact's ticket at an unstated pair (section 3's second apartWhy rule): unsupported:overload-uncovered
  // where a member meets a constructor outside every family and its family's pick is not known,
  // else the unstated fact.
  rule apartTicket(Fa, F:KoreSymbolId, G:KoreSymbolId) => ticketOvlUncovered() requires ovlOutsideUndecided(Fa, F, G) orBool ovlInjUndecided(Fa, F, G)
  rule apartTicket(_, _, _) => ticketUnstated() [owise]
  // OVLFIX7 (item 2): the injection pair at a closed family that is not clean, the twin of the outside
  // pair at a closed family (ovlUndecidedBy's true rule, above). rule [t407-overload-equal-injection] reads a member apart from an
  // injection into its sort only where the family is clean as well; at a closed family that is not,
  // apartAt asked apartWhy, whose ticket was the unstated fact's (the injection carries no
  // constructor{}(), so ovlOutside never took it), and section 5b split on it wherever no unread
  // sentence bears. That is no unstated fact: the family is closed under meets, so the pick is
  // overload-equal (registry row overload-uncovered-arguments), which states the member's terms apart
  // from every inj{S',S}(v), S' below S (kk:t407-overload-uncovered#overload-equal). Whether the
  // written sentences leave the pick a model kore.k does not decide; where they do, the pair is apart,
  // and where they do not, there is no model. Neither is a finals list conditioned on the pair, which
  // claims a model in which the member's term may be the injection's
  // (native/controls/c5020-ovlfix7-closed-unclean-injection-split: g(inj{Int,Exp}(X)) = p(X) with
  // f() = p(one()) written, a read function equation that makes the family unclean and leaves the pick
  // a model; main at 4951553644 answered there the conditioned finals of the split on p's terms
  // against inj{Int,Exp}(one()), where the default end is the start alone). So the verdict is
  // unsupported:overload-uncovered, as at ovlOutsideUndecided. The guard is injOvlApart's without its sort test (I
  // an injection symbol, M a member as ovlOutside reads one, its family closed) and with the family
  // not clean: apartTicket sees no sort arguments, so an injection at sorts where t407 states nothing
  // (S' not below M's sort) is taken too. That errs toward the ticket only, never a value. Where no
  // unread sentence bears, the split was reachable only through a read sentence that makes the family
  // unclean (a function equation with a member on its right side); a member's own equation, a
  // constructor's equation or a variable side is a sentence the split gate reads as bearing
  // ([t423-condnf-unread]: c4955's and c4956's texts with the injection start answered
  // unsupported:unstated-fact on main, no split).
  // Alternative (MUTATIONS.toml ovlfix7-injection-unclean-unstated): rule
  // [t407-overload-equal-injection-unclean] false, the pair the unstated fact as before OVLFIX7.
  rule [t407-overload-equal-injection-unclean]: ovlInjUndecided(Fa, F:KoreSymbolId, G:KoreSymbolId) => ovlInjUnclean(Fa, F, G) orBool ovlInjUnclean(Fa, G, F)
  // The family tests past the guards only (ATTRLOOK, cost only, as ovlOutsideBy above): one rule per
  // value of the guards' conjunction G, which gives G andBool X at both values whatever X's value.
  rule ovlInjUnclean(facts(Fu, Di, In, At, Sy), I:KoreSymbolId, M:KoreSymbolId)
    => ovlInjUncleanBy(injSym(Sy, At, I) andBool overloadNamed(M) in Fu andBool ctorSym(Sy, At, M) andBool notBool ovlFnHead(M) in Di,
                       facts(Fu, Di, In, At, Sy), M)
  rule ovlInjUncleanBy(false, _, _) => false
  rule ovlInjUncleanBy(true, Fa, M:KoreSymbolId) => ovlFamClosed(Fa, M) andBool notBool ovlFamClean(Fa, M)

  // A constructor family whose no-confusion is WRITTEN beside its overload axiom (T197WRITTEN;
  // k-rust-a8's ruling 3 of 2026-12-03: in a KORE text every written axiom holds at every
  // valuation, and no reading of an attribute or convention removes or narrows one). kompile
  // writes, for a constructor overload family, both the overload axiom Q(.., inj(K), ..) = P(.., K, ..)
  // (kk:t197-overload-ctor, kore.txt:90) and the no-confusion of Q and P at every argument,
  // \not(\and(Q(X1, .., Xn), P(Y1, .., Yn))) (kore.txt:78, factOf's apart form, dpair(Q, P)). Both
  // hold at every valuation. Take any arguments k of P (every carrier is non-empty,
  // introduction-to-matching-logic.tex:704-707). Where a written one-value sentence of P
  // (\exists V. V = P(K1, .., Kn), factOf's form: P in the one-value Set; kore.txt:80) gives P(k) an
  // element, the overload axiom makes Q(.., inj(k), ..) the same non-empty set, and the no-confusion
  // at the elements of inj(k) and at k makes Q(.., inj(k), ..) and P(k) share no element: a
  // non-empty set shares no element with itself, which no interpretation satisfies. So the text has
  // no model, whatever its rules and start (kk:t836-written-facts-no-denotation's clause (f); e5's
  // ruling of 2026-12-03). That is P3's, which kore.k does not decide. The
  // step's readers (rule [t197-overload-equal] and its companions, section 4 and
  // [t407-overload-equal-uncovered] below) read no written sentence as false: the restriction at
  // covered arguments is the written overload axiom, which holds in every model, so a value they give
  // on such a text holds in every model it has.

  // A constructor overloading a function (kk:t330-ovl-fun-ctor, KCore's registry row
  // constructor-overloading-function, default overload-equal). The overload axiom of such a pair:
  //   axiom{R} \equals{S_Q, R}(Q{}(A1, .., An), B) [symbol-overload{}(Q{}(), P{}())]
  // with Q a non-function head the step matches structurally (ctorSym), P a function symbol the evaluation
  // reads (fnSym, section 6), the signatures different, each Ai Ki or inj{S_pi, S_qi}(Ki) as in
  // section 3b's form (ovlArgs), the Ki element variables pairwise different, no simplification
  // attribute (a claim), and B either P{}(K1, .., Kn), P of Q's result sort, or
  // inj{S_P, S_Q}(P{}(K1, .., Kn)), P's result sort injected into Q's (t330's plus pair, kore.txt:130;
  // its cap pair is of the first form, kore.txt:132). The overload equation identifies Q's
  // application at the covered arguments with B: by the restriction a term from P is one from Q
  // (user_manual.md:381-390), so Q(inj(i), inj(j)) is the element B denotes at Ki = i, j. That is
  // overload-equal's statement (t330 [[reading]] overload-equal: "a constructor overloading a
  // function takes the function's value at the arguments the overload covers, and its constructor
  // sentences hold at the arguments it does not cover"), and its default's reason: Q "heads the
  // overload equation on its left side, the side whose value the sentence gives", and P, on the
  // right, "is the term the equation uses, not one it defines". So under overload-equal the
  // sentence is read as an equality of Q (section 6, equalitiesOf; rule [t330-overload-equal-read])
  // and not as one of P: it gives Q's value, and P's value comes from P's own equations. At an
  // application of Q the equality is judged as an equation is (section 7, evApp's ctorKind rule,
  // ctorEqs): where its argument patterns match, the value is B's; where they are apart (the
  // arguments the overload does not cover) the value is Q's term, which Q's constructor sentences
  // read as written; where the match has no verdict, its reason. t493's criterion is unchanged:
  // Q heads the sentence's left side, so Q's injective{}() states nothing beyond the sentences
  // (equatedOf), and P, on the right, is not narrowed by it.
  // The alternative, distinct (mutation t330-distinct-taken, an edit of this rule: false), reads
  // the restriction at no argument of such a pair: the overload axiom does not hold, so it is read
  // as no sentence at all, and Q builds terms of its own ("plusExp and capGas build terms of their
  // own"; "capN(z) = inf hold[s] of the functions alone"). Before KDOVERLOAD kore.k read neither:
  // Q's terms were its own, and capGas(inj(K0)) = capN(K0) was an equality of capN (the bare
  // rule), which with capGas apart from inf (t330's kore.txt:92) left capN(z) no model, t197's
  // as-written at that application, which t330 (4) says is no reading of the text.
  rule [t330-overload-equal]: ovlFnEqual() => true
  rule ovlFnAxiom(Sy, At, \equals { _:KoreSort , _:KoreSort } ( `kore'App`(Q:KoreSymbolId, .KoreSorts, As:KorePatterns) , B:KorePattern ), L)
    => ovlFnRight(Sy, At, Q, As, B, L)
  rule ovlFnAxiom(_, _, _, _) => false [owise]
  // B = P(K1, .., Kn), P of Q's result sort.
  rule ovlFnRight(Sy, At, Q:KoreSymbolId, As:KorePatterns, `kore'App`(P:KoreSymbolId, .KoreSorts, Ks:KorePatterns), L)
    => sameResult(Sy, Q, P) andBool ovlFnPair(Sy, At, Q, P, As, Ks, L)
  // B = inj{S_P, S_Q}(P(K1, .., Kn)), inj the symbol declared with sortInjection{}().
  rule ovlFnRight(Sy, At, Q:KoreSymbolId, As:KorePatterns,
                  `kore'App`(I:KoreSymbolId, `kore'Sorts`(S1:KoreSort, `kore'Sorts`(S2:KoreSort, .KoreSorts)),
                             `kore'Patterns`(`kore'App`(P:KoreSymbolId, .KoreSorts, Ks:KorePatterns), .KorePatterns)), L)
    => injAttr(At, I) andBool S1 =/=K S2
       andBool someSort(S1) ==K ovlResult(Sy, P) andBool someSort(S2) ==K ovlResult(Sy, Q)
       andBool ovlFnPair(Sy, At, Q, P, As, Ks, L)
  rule ovlFnRight(_, _, _, _, _, _) => false [owise]
  // Under overload-equal the facts record ovlFnHead(Q) in the apart pairs' Set (no apart test reads
  // it as apart; apartWhy reads Q apart from nothing by a fact). Under distinct nothing is recorded.
  // Under either reading Q's written no-confusion sentences hold at every argument (T330FIX,
  // k-rust-a8's ruling of 2026-12-03): the reading says what the K source's overload adds where no
  // axiom writes it, and where the text writes both the overload equality and the no-confusion, the
  // reading changes nothing. Both are then sentences of the theory, so each holds in every model:
  // at a covered application Q's value is the equality's right side's (ctorEqsVal, section 7), and
  // a written apart pair naming Q is apart (apartStated, section 3). Together they may leave the
  // text no model: Q's written injectivity beside Q(inj(K0), inj(K1)) = inj(plusInt(K0, K1)) makes
  // plusInt(1, 2) = plusInt(2, 1) identify inj(1) with inj(2) (c1616, c4511), and Q written apart
  // from G beside an equality whose value is G's term has none at that argument (c1810). There every
  // end holds (OBLIGATIONS.md T3, "Consequence"): whether the text has a model is P3, which kore.k
  // does not decide, so the values stand (P3CUT5, 2026-12-10), and no guard withholds them there.
  rule ovlFnRecord(facts(Fu, Di, In, At, Sy), \equals { S:KoreSort , R:KoreSort } ( `kore'App`(Q:KoreSymbolId, .KoreSorts, Ts:KorePatterns) , B:KorePattern ), L)
    => facts(Fu, Di |Set SetItem(ovlFnHead(Q)), In, At, Sy)
    requires ovlFnEqual() andBool notBool claimAttr(L)
             andBool ovlFnAxiom(Sy, At, \equals { S , R } ( `kore'App`(Q, .KoreSorts, Ts) , B ), L)
  rule ovlFnRecord(Fa, _, _) => Fa [owise]
  rule ovlFnPair(Sy, At, Q:KoreSymbolId, P:KoreSymbolId, As:KorePatterns, Ks:KorePatterns, L)
    => Q =/=K P andBool ovlAttr(L, Q, P) andBool ctorSym(Sy, At, Q) andBool fnSym(Sy, At, P)
       andBool ovlSorts(Sy, P) =/=K ovlSorts(Sy, Q) andBool distinctVars(Ks, .Set)
       andBool ovlArgs(At, As, Ks, ovlSorts(Sy, P), ovlSorts(Sy, Q))
  // A declared symbol's result sort (MaybeSort, declared with instanceSort's).
  rule ovlResult(Sy, F:KoreSymbolId) => declResult(Sy:Map [ F ] orDefault F) requires F in_keys(Sy)
  rule ovlResult(_, _) => noSort [owise]
  rule declResult(sym(_, _, R:KoreSort, _)) => someSort(R)
  rule declResult(_) => noSort [owise]

  // kk:t332-ovl-fun-lhs-int (T332READ): a pattern of such a Q against an injected integer, the
  // matcher's (KCore's registry row overloading-constructor-in-left-side, decided terms-only). The
  // pattern Q(V) denotes Q(v) at each element v of Q's argument sort (t332 (2)); at v = inj(i) that
  // is inj(P(i)) by the overload axiom read under t330's overload-equal (t332 (1)). So at a term
  // inj(n) the match asks for the i with P(i) = n: inverting P. Read only in the narrow case the
  // catalogue rules, t332's shape, nothing wider:
  //   - the overload axiom Q(inj{S1, S2}(K)) = inj{S1, S2}(P(K)) of section 3b's function form
  //     (ovlFnAxiom), Q and P unary, P at (S1) : S1 and Q at (S2) : S2, read under overload-equal
  //     (ovlFnEqual: under distinct the axiom holds nowhere and nothing is inverted);
  //   - P's one equation axiom, of kompile's unconditional form (kk:t11-eq-applies), P(X) = c *Int Y
  //     or Y *Int c under the premise \in(X, Y), _*Int_ by its hook INT.mul, S1 the INT.Int domain,
  //     c a non-zero literal, and no equality of P (section 6); P is then total, one value
  //     c * i at each integer i, and c * i = n has a solution exactly where c divides n, the one
  //     i = n / c (invFactor). The basis is the settled kk:t237-hook-eq-owed, its [ruling.kore]
  //     and reason (3): hook{}("INT.mul") gives _*Int_ the product at every pair of integers
  //     (kk:t405-hook-attribute (A)), and INT.Int's carrier is the integers and nothing else
  //     (kk:t405-hook-attribute (D)); domains.md:1232 is evidence only (k-rust-a8's ruling Q66,
  //     2026-12-04). That c * i = n has at most one solution i at c non-zero is the integers'
  //     cancellation: c * i = c * i' gives c * (i - i') = 0, so i - i' = 0 (no zero divisors).
  // At such an n the preimage inj(n / c) is an element v with Q(v) = inj(n) (rule
  // [t332-overload-preimage]), and the only one where Q is one way (its written no-confusion with
  // itself, t332's kore.txt:76; kk:t331-ovl-fun-lhs (4)'s argument): the match is V's pattern
  // against inj(n / c). That holds under both of t332's readings. At an n c does not divide, no
  // injected integer is taken to inj(n) (inj{S1, S2} one way, section 16), and whether another
  // element of S2 is is t332's point (3). Its decided default terms-only (rel51, under
  // constructor-terms-finite's generated, kk:t710-ctor-terms-finite) says none is where S2's
  // constructors are Q and inj{S1, S2} alone: every element of S2 is built finitely from them, and
  // by induction every one is an injected integer, Q(inj(i)) being inj(c * i). That is read from
  // S2's written no-junk sentence, \or{S2}(\exists X:S2. Q(X), \exists V:S1. inj{S1, S2}(V),
  // \bottom), either order (t332's kore.txt:106; ovlGenIn). There the match is apart (rule
  // [t332-terms-only]); the alternative rest leaves the fact unstated (mutation t332-rest-taken).
  // Outside these forms nothing is recorded and the match stays as before (unsupported:unstated-fact).
  // The record is invHit(Q, inj, S1, S2, c, G), G whether the no-junk sentence of that form is
  // written, held in the attributes' index under attrIdx(ovlInvIdx), a Map from Q (as hookIdx's
  // map is, section "attributes by name"); two overload axioms of Q of the form leave invTwo, which
  // nothing reads.
  rule ovlInvIdxOf(At) => idxIn(At, ovlInvIdx)   // .Map at no entry, and at an entry of no Map (CASTSA; no text reaches it: the writer invariant beside idxIn)
  // The lookups and the put on ovlInvIdx's map go through ovlInvIn and ovlInvPutIn, whose receiver is
  // an annotated variable, so their parse needs no Z3 sort inference (kink's corpus is no-z3).
  rule ovlInvAt(At, Q:KoreSymbolId) => ovlInvIn(ovlInvIdxOf(At), Q)
  rule ovlInvIn(M:Map, Q:KoreSymbolId) => {M:Map [ Q ]}:>InvHit requires Q in_keys(M:Map)
  rule ovlInvIn(M:Map, Q:KoreSymbolId) => noInvHit requires notBool Q in_keys(M:Map)
  rule ovlInvPut(facts(Fu, Di, In, At, Sy), invHit(Q:KoreSymbolId, I:KoreSymbolId, S1:KoreSort, S2:KoreSort, C:Int, B:Bool))
    => facts(Fu, Di, In, At:Map [ attrIdx(ovlInvIdx) <- ovlInvPutIn(ovlInvIdxOf(At), Q, invHit(Q, I, S1, S2, C, B)) ], Sy)
  rule ovlInvPut(Fa, _) => Fa [owise]
  rule ovlInvPutIn(M:Map, Q:KoreSymbolId, _:InvHit) => M:Map [ Q <- invTwo ] requires Q in_keys(M:Map)
  rule ovlInvPutIn(M:Map, Q:KoreSymbolId, H:InvHit) => M:Map [ Q <- H ] requires notBool Q in_keys(M:Map)
  // P's literal factor as written, 0 included (dvLitNone where P's equations are not of the form):
  // read by invFactor, which keeps a non-zero one (litFactor).
  rule ovlInvRecord(.List, _, Fa, _, _) => Fa
  rule ovlInvRecord(ListItem(stated(_, \equals { S:KoreSort , R:KoreSort } ( A:KorePattern , B:KorePattern ), L)) Ls, St, facts(Fu, Di, In, At, Sy), E, Eq)
    => ovlInvRecord(Ls, St, ovlInvPut(facts(Fu, Di, In, At, Sy), ovlInvOf(St, Fu, At, Sy, A, B, E, Eq)), E, Eq)
    requires ovlFnEqual() andBool notBool claimAttr(L)
             andBool ovlFnAxiom(Sy, At, \equals { S , R } ( A , B ), L)
  rule ovlInvRecord(ListItem(_) Ls, St, Fa, E, Eq) => ovlInvRecord(Ls, St, Fa, E, Eq) [owise]
  rule ovlInvOf(St, Fu, At, Sy, `kore'App`(Q:KoreSymbolId, .KoreSorts, `kore'Patterns`(`kore'App`(I:KoreSymbolId, `kore'Sorts`(S1:KoreSort, `kore'Sorts`(S2:KoreSort, .KoreSorts)), `kore'Patterns`(K:KorePattern, .KorePatterns)), .KorePatterns)),
                 `kore'App`(I2:KoreSymbolId, `kore'Sorts`(T1:KoreSort, `kore'Sorts`(T2:KoreSort, .KoreSorts)), `kore'Patterns`(`kore'App`(P:KoreSymbolId, .KoreSorts, `kore'Patterns`(K2:KorePattern, .KorePatterns)), .KorePatterns)), E, Eq)
    => ovlInvItem(Q, I, S1, S2, invFactor(At, eqsAt(E, P), eqsAt(Eq, P)),
                  ovlGenIn(St, Q, I, S1, S2) andBool finPlainSort(At, S2) andBool ovlLowsOnly(S1, S2, theoryPairs(At)) andBool ovlGensOnly(Sy, Fu, At, Q, I, S2, symIds(At)))
    requires I ==K I2 andBool S1 ==K T1 andBool S2 ==K T2 andBool K ==K K2
  rule ovlInvOf(_, _, _, _, _, _, _, _) => noInvHit [owise]
  // KEEPS3 (V-KEEPS2 KEEPS2-07), KEEPS4 (V-KEEPS3 KEEPS3-01, -03 to -06): the no-junk sentence
  // covers S2 by the images of Q and inj{S1, S2}. The induction of [t332-terms-only]
  // (kk:t332-ovl-fun-lhs-int [default]) reads it with constructor-terms-finite's generated
  // (kk:t710-ctor-terms-finite): every element of S2 is the value of a finite term of S2's
  // generators, and where those are Q and inj{S1, S2} alone, induction on the term makes every
  // element an injected value (Q(inj(i)) = inj(c * i)), so none is taken by Q to inj(n) at an n c
  // does not divide. The cover is the written sentence, and it names Q and inj{S1, S2} as the
  // generators; the text's other generators of S2 are those kk:t396-ctor-attribute-alone reason
  // (14) counts (k-rust-a8, 2026-12-05): a symbol of result S2 carrying constructor{}(), at each
  // instance of a sort-parametric one; an overload member at S2; an injection inj{S3, S2} along the
  // written subsort relation; a domain value of S2. Each is read off a declaration, an attribute or
  // the written relation, never off an occurrence: a model interprets every instance of a
  // declaration, applied or not (control c7131's e is applied nowhere). Where the text has another
  // generator (Q73, k-rust-a8 2026-12-12), its terms are further bases, and one of them can start an
  // infinite chain of Q-predecessors ending at an odd injected value (e(i), inj{S3, S2}(v),
  // seed{A}() at each A, a string literal), or with Q not single-valued even one constant can
  // (Q(c) = {c, inj(3)}): a model where Q(V) = inj(n) has a solution. So G holds only where none can
  // be another generator, read conservatively:
  //   - S2 is plain (finPlainSort: no sort argument, no hook{}(), no hasDomainValues{}()), so it has
  //     no domain values and no symbol whose declared result is a sort application with arguments
  //     reaches it at an instance;
  //   - every written subsort pair into S2, or into a sort variable (an axiom's sort parameters
  //     range, Q71), is (S1, S2) (ovlLowsOnly). The pairs are convWith's, including
  //     those written only on rewrite axioms (kk:t399-inj-coherence-convention (4), c7860).
  //   - no other constructor or overload member has result S2 or a sort
  //     variable. Q74 and t396 (14) count generators. An ordinary function
  //     into S2 selects an element already covered, even at arity zero.
  // An instance of the injection that no written pair gives (inj{S2, S2}, inj{SortPgm, S2}, every one
  // the declaration inj{From, To} has) is an ordinary symbol (kk:t413-inj-no-subsort-pair (4)).
  // Where it has no independent generator role its values are elements of S2, which generated makes values of
  // finite terms of the generators, so it adds no base (rule [keeps4-off-relation-inj-no-generator];
  // Q74, which narrows Q73's off-relation clause). Every kompiled text declares
  // inj{From, To}, so read the other way no text would keep the induction, c1940 included. The
  // alternative, every injection instance a generator, is that rule's right side false.
  // A constructor declaration contributes every instance into S2, even if
  // the same declaration names the injection (Q74, t396 (14), c8231).
  // G is computed from the stated sentences, the attributes and the declarations only, so that
  // ovlInvRead's recomputation of ovlInvOf meets the stored record.
  rule [keeps4-off-relation-inj-no-generator]: ovlOffRelNoGen() => true
  rule ovlGensOnly(_, _, _, _, _, _, .List) => true
  rule ovlGensOnly(Sy, Fu, At, Q:KoreSymbolId, I:KoreSymbolId, S2:KoreSort, ListItem(G:KoreSymbolId) L)
    => (ovlGenOk(Fu, At, Q, I, S2, G, Sy:Map [ G ] orDefault G)
        orElseBool (fnAttr(At, G) andBool notBool symHas(At, G, #token("constructor", "KoreId"))
                    andBool notBool injAttr(At, G) andBool notBool overloadNamed(G) in Fu))
       andBool ovlGensOnly(Sy, Fu, At, Q, I, S2, L)
  rule ovlGensOnly(_, _, _, _, _, _, ListItem(_) _) => false [owise]
  rule ovlGenOk(Fu, At, Q:KoreSymbolId, I:KoreSymbolId, S2:KoreSort, G, sym(_, _, Res:KoreSort, _))
    => G ==K Q orElseBool (Res =/=K S2 andBool notBool isKoreId(Res))
       orElseBool (G ==K I andThenBool (ovlOffRelNoGen() andBool notBool symHas(At, I, #token("constructor", "KoreId"))
                                       andBool notBool overloadNamed(I) in Fu))
  rule ovlGenOk(_, _, _, _, _, _, _) => true [owise]
  rule ovlLowsOnly(_, _, .List) => true
  rule ovlLowsOnly(S1:KoreSort, S2:KoreSort, ListItem(subPair(A:KoreSort, B:KoreSort)) L)
    => ((B =/=K S2 andBool notBool isKoreId(B)) orBool (A ==K S1 andBool B ==K S2)) andBool ovlLowsOnly(S1, S2, L)
  rule ovlLowsOnly(S1:KoreSort, S2:KoreSort, ListItem(_) L) => ovlLowsOnly(S1, S2, L) [owise]
  rule ovlInvItem(Q:KoreSymbolId, I:KoreSymbolId, S1:KoreSort, S2:KoreSort, someFactor(C), G) => invHit(Q, I, S1, S2, C, G)
  rule ovlInvItem(_, _, _, _, noFactor, _) => noInvHit
  // P's one equation, kompile's unconditional form: P(X) with the premise \and(\top, \and(\in(X, Y), \top))
  // and the right side \and(M, \top), M the product of Y and a literal.
  rule invFactor(At, E, Eq) => litFactor(invLit(At, E, Eq))
  // In read form the premise is the membership itself and the right side is M.
  // The same singleton X lies in Y precisely when their elements agree (t746).
  rule [acread-inverse-factor]: invLit(At, ListItem(eqn(_, _, `kore'Patterns`(`kore'ElemVar`(X:KoreId, S:KoreSort), .KorePatterns),
                   P:KorePattern, Q:KorePattern, _)), Eq)
    => invLitBy(At, `kore'ElemVar`(X, S), ListItem(P), ListItem(Q))
    requires Eq ==K .List andBool domainSort(At, S, "INT.Int")
  rule invLit(_, _, _) => dvLitNone [owise]
  rule invLitBy(At, `kore'ElemVar`(X:KoreId, S:KoreSort),
                ListItem(\in { _:KoreSort , _:KoreSort } ( `kore'ElemVar`(X2:KoreId, S3:KoreSort) , `kore'ElemVar`(Y:KoreId, S4:KoreSort) )), ListItem(M:KorePattern))
    => mulLit(At, M, `kore'ElemVar`(Y, S))
    requires X ==K X2 andBool S ==K S3 andBool S ==K S4
  // EQORD round 2 (ledger (37)): the premise \in(Y, X), the argument variable second. \in(P, Q) is
  // \ceil(\and(P, Q)) (kk:t746-definedness-equality-membership [ruling] (1)) and \and is
  // commutative, so the two premises denote one set at every valuation and bind the same Y; a
  // premise is no equation axiom's conclusion of kk:t12's form, where alone a8's ruling of
  // 2026-12-14 (corrected the same day) makes operand order positional. The rule writes the
  // argument variable X first and reads it by the rule above, keyed on X, never on the written
  // order; \in(X, X) is one pattern in either order and is left to it. Before, the mirror gave
  // dvLitNone, no inverse factor, and t332's inversion at the match was undecided
  // (native/controls/c1940-kdv2-t332-odd-terms-only against
  // c11784-inverse-factor-premise-variable-second). The
  // alternative, the written order alone (mutation inverse-factor-written-order), is kore.k before
  // this rule.
  rule [inverse-factor-variable-second]: invLitBy(At, `kore'ElemVar`(X:KoreId, S:KoreSort),
                ListItem(\in { S1:KoreSort , S2:KoreSort } ( `kore'ElemVar`(Y:KoreId, S4:KoreSort) , `kore'ElemVar`(X2:KoreId, S3:KoreSort) )), Q:List)
    => invLitBy(At, `kore'ElemVar`(X, S), ListItem(\in { S1 , S2 } ( `kore'ElemVar`(X2, S3) , `kore'ElemVar`(Y, S4) )), Q)
    requires X ==K X2 andBool S ==K S3 andBool notBool (Y ==K X andBool S4 ==K S)
  rule invLitBy(_, _, _, _) => dvLitNone [owise]
  rule mulLit(At, `kore'App`(F:KoreSymbolId, .KoreSorts, `kore'Patterns`(\dv { S:KoreSort } ( L:KoreString ), `kore'Patterns`(Y:KorePattern, .KorePatterns))), Y2:KorePattern)
    => litOf(At, S, L)
    requires hookOf(At, F) ==String "INT.mul" andBool Y ==K Y2
  rule mulLit(At, `kore'App`(F:KoreSymbolId, .KoreSorts, `kore'Patterns`(Y:KorePattern, `kore'Patterns`(\dv { S:KoreSort } ( L:KoreString ), .KorePatterns))), Y2:KorePattern)
    => litOf(At, S, L)
    requires hookOf(At, F) ==String "INT.mul" andBool Y ==K Y2
  rule mulLit(_, _, _) => dvLitNone [owise]
  rule litFactor(dvLitInt(C)) => someFactor(C) requires C =/=Int 0
  rule litFactor(_) => noFactor [owise]
  // S2's no-junk sentence naming Q and inj{S1, S2} alone.
  rule ovlGenIn(.List, _, _, _, _) => false
  // KEEPS2 (ASTRAVERIFY3 REV2-06; a8's Q65 of 2026-12-11): a sentence carrying simplification{}() is a
  // claim, no sentence of the theory (kk:t217-simp-ens [ruling] (4): the attribute marks a lemma outside
  // the semantics, whatever the sentence's form), so it states no no junk at S2, as the overload axiom
  // read beside it (ovlInvRecord) is no claim either. Before, a no-junk \or marked simplification{}()
  // was read as the coverage premise of [t332-terms-only], and an odd preimage was refused where a model
  // gives one (control native/controls/c7126-keeps2-simplification-nojunk-not-coverage).
  rule ovlGenIn(ListItem(stated(_, P:KorePattern, As:List)) L, Q:KoreSymbolId, I:KoreSymbolId, S1:KoreSort, S2:KoreSort)
    => ovlGenOne(P, Q, I, S1, S2) orBool ovlGenIn(L, Q, I, S1, S2)
    requires notBool claimAttr(As)
  rule ovlGenIn(ListItem(_) L, Q:KoreSymbolId, I:KoreSymbolId, S1:KoreSort, S2:KoreSort) => ovlGenIn(L, Q, I, S1, S2) [owise]
  // ACREAD2 (V-K231 finding 3; K-DET): the no-junk \or is read by its disjuncts (disjNoBot, section
  // 1), never by an operand's place: \or is associative and commutative with unit \bottom (the union
  // of sets), so \or(\bottom, D1, D2), \or(D1, \or(D2, \bottom)) and \or(D1, D2) state what kompile's
  // \or(D1, D2, \bottom) states and are read alike: exactly two disjuncts other than \bottom, tested
  // both ways as before. Before, the rule read the flat three-operand form with \bottom third only
  // (mutation t407-ovl-gen-or-flat-only).
  rule [t407-ovl-gen-or]: ovlGenOne(\or { Y:KoreSort } ( Ps:KorePatterns ), Q:KoreSymbolId, I:KoreSymbolId, S1:KoreSort, S2:KoreSort)
    => ovlGenTwo(Y, disjNoBot(\or { Y } ( Ps )), Q, I, S1, S2)
  rule ovlGenOne(_, _, _, _, _) => false [owise]
  rule ovlGenTwo(Y:KoreSort, ListItem(D1:KorePattern) ListItem(D2:KorePattern), Q:KoreSymbolId, I:KoreSymbolId, S1:KoreSort, S2:KoreSort)
    => Y ==K S2 andBool ((genQ(D1, Q, S2) andBool genInj(D2, I, S1, S2)) orBool (genQ(D2, Q, S2) andBool genInj(D1, I, S1, S2)))
  rule ovlGenTwo(_, _, _, _, _, _) => false [owise]
  rule genQ(\exists { Y:KoreSort } ( `kore'ElemVar`(X:KoreId, S:KoreSort) , `kore'App`(Q:KoreSymbolId, .KoreSorts, `kore'Patterns`(`kore'ElemVar`(X2:KoreId, S5:KoreSort), .KorePatterns)) ), Q2:KoreSymbolId, S2:KoreSort)
    => Y ==K S2 andBool S ==K S2 andBool S5 ==K S2 andBool X ==K X2 andBool Q ==K Q2
  rule genQ(_, _, _) => false [owise]
  rule genInj(\exists { Y:KoreSort } ( `kore'ElemVar`(V:KoreId, S:KoreSort) , `kore'App`(I:KoreSymbolId, `kore'Sorts`(A1:KoreSort, `kore'Sorts`(A2:KoreSort, .KoreSorts)), `kore'Patterns`(`kore'ElemVar`(V2:KoreId, S5:KoreSort), .KorePatterns)) ),
              I2:KoreSymbolId, S1:KoreSort, S2:KoreSort)
    => Y ==K S2 andBool S ==K S1 andBool S5 ==K S1 andBool V ==K V2 andBool I ==K I2 andBool A1 ==K S1 andBool A2 ==K S2
  rule genInj(_, _, _, _) => false [owise]
  // The sentences the record above reads (ovlInvSens, a Set of their patterns), which section 6's
  // senClass holds as read (readSen items, not unreadSen ones): each is taken by a reader, the matcher's rules
  // [t332-overload-preimage] and [t332-terms-only], so it is no sentence no reader takes (rule
  // [t423-condnf-unread]), and the split's closure reads it as any read sentence ([t423-condnf-closure]).
  // They are Q's overload axiom where it is the one Q's record (an invHit, so the only such axiom of
  // Q) was made from, and S2's no-junk sentence where that record holds it (G true), each only where
  // the record decides every injected literal (ovlInvDecides): G true, Q one way and inj{S1, S2} one
  // way by section 16, so that ovlCaseN gives invPre or invNone at every such term and never invOff.
  // Under t332's rest the no-junk sentence is read and taken to state nothing of the element at
  // issue, which is that reading; nothing is left unread by it. Not covered: a Q-pattern against a
  // term other than an injected literal (ovlCaseBy's invOff), whose verdict is the match's general
  // rule's, where both sentences could still bear. There section 5b may split on the general rule's
  // ticket, the sentences counted read. At an argument whose value the text leaves unnamed, as
  // inj(g()) of a total g no equation names (control c2136-t332fix-q-at-unnamed-int), the sentences
  // bear without deciding the fact (they make it g()'s evenness) and the split is right; since LATENT5C
  // the hook gate sets dblInt's equation aside there (rule [n3zero-ovl-equation-read], the hook gate's
  // (b'), N3ZERO; from LATENT5C until then it kept the ticket on that equation's account), and only at
  // that shape, a Q-pattern Q(V) against inj(a) alone (rule [n3zero2-ovl-fact-shape], N3ZERO2): at
  // another the two sentences may decide the fact (run(inj(X)) against an unnamed e() : Exp, true under
  // terms-only, control c6450-n3zero2-inj-against-unnamed-exp), and the gate keeps the ticket. A term whose
  // value they decide and that is no literal, as inj(2 *Int g()), was not seen to reach the match:
  // INT.mul at a non-literal operand answers unsupported:hook-arg first (T332FIX, 2026-11-30).
  rule ovlInvSens(.List, _, _, _, _) => .Set
  rule ovlInvSens(ListItem(stated(_, P:KorePattern, L)) Ls, St, Fa, E, Eq)
    => #if ovlInvRead(Fa, St, E, Eq, P, L) #then SetItem(P) #else .Set #fi |Set ovlInvSens(Ls, St, Fa, E, Eq)
  rule ovlInvSens(ListItem(_) Ls, St, Fa, E, Eq) => ovlInvSens(Ls, St, Fa, E, Eq) [owise]
  rule ovlInvRead(facts(Fu, Di, In, At, Sy), St, E, Eq, \equals { S:KoreSort , R:KoreSort } ( `kore'App`(Q:KoreSymbolId, .KoreSorts, Ts:KorePatterns) , B:KorePattern ), L)
    => ovlInvAt(At, Q) ==K ovlInvOf(St, Fu, At, Sy, `kore'App`(Q, .KoreSorts, Ts), B, E, Eq)
    requires ovlFnEqual() andBool notBool claimAttr(L)
             andBool ovlFnAxiom(Sy, At, \equals { S , R } ( `kore'App`(Q, .KoreSorts, Ts) , B ), L)
             andBool ovlInvDecides(facts(Fu, Di, In, At, Sy), ovlInvAt(At, Q))
  // ACREAD2: the \or by its disjuncts other than \bottom, as ovlGenOne reads it (above).
  rule [t407-ovl-inv-read-or]: ovlInvRead(Fa, _, _, _, \or { Y:KoreSort } ( Ps:KorePatterns ), _)
    => ovlInvReadOr(Fa, disjNoBot(\or { Y } ( Ps )), \or { Y } ( Ps ))
  rule ovlInvRead(_, _, _, _, _, _) => false [owise]
  rule ovlInvReadOr(Fa, ListItem(D1:KorePattern) ListItem(D2:KorePattern), P:KorePattern)
    => ovlGenRead(Fa, D1, P) orBool ovlGenRead(Fa, D2, P)
  rule ovlInvReadOr(_, _, _) => false [owise]
  rule ovlGenRead(facts(Fu, Di, In, At, Sy), \exists { _:KoreSort } ( `kore'ElemVar`(_:KoreId, _:KoreSort) , `kore'App`(Q:KoreSymbolId, .KoreSorts, _:KorePatterns) ), P:KorePattern)
    => ovlGenBy(facts(Fu, Di, In, At, Sy), ovlInvAt(At, Q), P)
  rule ovlGenRead(_, _, _) => false [owise]
  rule ovlGenBy(Fa, invHit(Q:KoreSymbolId, I:KoreSymbolId, S1:KoreSort, S2:KoreSort, C:Int, true), P:KorePattern)
    => ovlInvDecides(Fa, invHit(Q, I, S1, S2, C, true)) andBool ovlGenOne(P, Q, I, S1, S2)
  rule ovlGenBy(_, _, _) => false [owise]
  rule ovlInvDecides(Fa, invHit(Q:KoreSymbolId, I:KoreSymbolId, S1:KoreSort, S2:KoreSort, _:Int, true))
    => oneWayWhy(Fa, Q) ==K noWhy andBool oneWayAt(Fa, I, `kore'Sorts`(S1, `kore'Sorts`(S2, .KoreSorts))) ==K noWhy
  rule ovlInvDecides(_, _) => false [owise]

  // OVLSLICE increment 2: overload-equal's distinctness at uncovered arguments, read where the
  // decided policy meet-closed-family picks it (registry row overload-uncovered-arguments). The
  // case is a P-pattern against a Q-term (rule [t197-overload-equal-down]) whose covered positions
  // are not all written as their injections. Q(x) is some P(y) only where each covered x_i is
  // inj{S_pi, S_qi}(y_i) (the restriction is the only sentence equating them), so Q(x) is at
  // arguments P does not cover where some covered x_i shares no element with any
  // inj{S_pi, S_qi}(Y): a match of inj{S_pi, S_qi}(Y) against x_i whose verdict is apart, the
  // matcher's own facts deciding (kk:t401-inj-ctor-distinct (1), a written apart sentence), so a
  // function application or an unstated pair is never apart here (ovlUncovered). In a meet-closed
  // family such a Q(x) shares no element with any P(y): were Q(x) = P(y), the most specific
  // production M of the family covering x, which exists and is one by the meet closure, would be
  // that of P(y) too, and M below P covers only what P covers, so P would cover x. That is t407's
  // reading overload-equal (its statement: P(x) and Q(y) share no element unless P is Q, each at
  // arguments no more specific overload covers). Under overload-equal-covered-only, the pick for a
  // family that is not meet-closed, nothing is stated of Q(x) there (rule
  // [t407-overload-equal-covered-only-uncovered], below). A family whose meet closure kore.k cannot
  // decide (ovlMeetClosed and ovlMeetOpen both false) keeps the ticket: which pick the policy takes
  // there is not known.
  // OVLFIX5: "the restriction is the only sentence equating them" is read, not assumed. The meet-closed
  // reading asks Q's family clean as well (ovlUncoveredClean, the same ovlFamClean the outside and
  // injection verdicts ask): no member occurs in a sentence but the family's overload axioms and
  // one-value sentences, and none carries unit, idem, assoc or comm. Another sentence reaching a
  // member's terms may make the Q(x) at hand some P(y): with p(Y) = g(inj{Key,Exp}(key())) written,
  // every p(i) is g(inj{Key,Exp}(key()))'s element, while overload-equal states that Q-term, at an
  // argument no overload more specific than g covers, apart from every p-term, so under the pick the
  // text has no model (native/controls/c4958-ovlfix5-uncovered-member-equated-nomodel; main at
  // 1727f5ae43 answered its start's finals there). Whether the written sentences leave the pick a model
  // kore.k does not decide, and the family is closed, so the pick is overload-equal and the pair is not
  // the unstated fact: the verdict is unsupported:overload-uncovered (ovlUncoveredMatch(false)), as at
  // ovlOutsideUndecided. Alternative (MUTATIONS.toml ovlfix5-uncovered-clean-unread): rule
  // [t407-overload-equal-uncovered-clean] true, the family unread, as before OVLFIX5.
  // Alternatives, each an edit of rule [t407-overload-equal-uncovered]: overload-equal-covered-only
  // taken at every family (t407-overload-equal-covered-only-taken), as-written (no model,
  // t407-as-written-taken); the test dropped, t407-meet-test-dropped.
  rule [t407-overload-equal-uncovered-clean]: ovlUncoveredClean(Fa, Q:KoreSymbolId) => ovlFamClean(Fa, Q)
  rule [t407-overload-equal-uncovered]: ovlUncoveredMatch(true) => apart
  rule ovlUncoveredMatch(false) => undecided(unsupported(ticketOvlUncovered()))
  // overload-equal-covered-only at a family that is not meet-closed (ovlMeetOpen: every member
  // read, every two members' meet decided, and some meet with no member), the policy
  // meet-closed-family's pick there (registry row overload-uncovered-arguments; kk:t407-overload-
  // uncovered#overload-equal-covered-only): the restriction holds at covered arguments and nothing
  // more is stated of the family's terms. Q(x), at arguments P does not cover (ovlUncovered, as
  // above), is P(y) only if some sentence other than the restriction makes it so, and the theory
  // under that pick has none and none against it: models of the written sentences have Q(x) one of
  // P's terms, and others have it none (c640-ovl-not-meet-closed's argument). So whether P's pattern
  // holds of Q(x) is a fact the decided theory does not state, of kk:t423-unstated-fact-conditional-
  // end's kind (its reason (6) (ii)): the end is conditioned on it, written by the text's own
  // symbols. The verdict is the missing fact's ticket, as apartWhy's at an unstated pair (section
  // 3), and section 5b splits on it and writes the conditioned end (c640: rule
  // [t423-condnf-var-split]; the ticket stands where 5b does not split). The first argument is the
  // meet-closed reading's verdict, undecided wherever the family is not read as meet-closed; at a
  // meet-closed family ovlMeetOpen is false and that verdict stands.
  // Alternative, an edit of this rule: overload-equal taken here (its distinctness at uncovered
  // arguments, apart; t407-overload-equal-taken-unclosed).
  rule [t407-overload-equal-covered-only-uncovered]: ovlCoveredOnly(undecided(_), true) => undecided(unsupported(ticketUnstated()))
  rule ovlCoveredOnly(M:Match, _) => M [owise]
  // Some covered position (P's and Q's argument sorts differ) whose argument is apart from every
  // injected element of P's argument sort there.
  rule ovlUncovered(Fa, someSym(I:KoreSymbolId), `kore'Sorts`(PS:KoreSort, PSs:KoreSorts), `kore'Sorts`(QS:KoreSort, QSs:KoreSorts), `kore'Patterns`(T:KorePattern, Ts:KorePatterns))
    => ovlInjApart(match(Fa, `kore'App`(I, `kore'Sorts`(PS, `kore'Sorts`(QS, .KoreSorts)), `kore'Patterns`(`kore'ElemVar`(#token("OvlY", "KoreId"), PS), .KorePatterns)), T))
       orBool ovlUncovered(Fa, someSym(I), PSs, QSs, Ts)
    requires PS =/=K QS
  rule ovlUncovered(Fa, someSym(I:KoreSymbolId), `kore'Sorts`(PS:KoreSort, PSs:KoreSorts), `kore'Sorts`(QS:KoreSort, QSs:KoreSorts), `kore'Patterns`(_:KorePattern, Ts:KorePatterns))
    => ovlUncovered(Fa, someSym(I), PSs, QSs, Ts)
    requires PS ==K QS
  rule ovlUncovered(_, _, _, _, _) => false [owise]
  rule ovlInjApart(apart) => true
  rule ovlInjApart(_) => false [owise]
  // The meet test of t407's policy, over the family of Q and P: the members an overload axiom of
  // section 3b links to them, step by step (ovlFamily). For every two members, a common lower bound
  // of their argument sorts is read where each position's two sorts are one sort or one below the
  // other in the closed subsort relation (subBelow, section 18): the meet is then the lower sort at
  // each position, and the family must have a member declared at exactly those sorts.
  // For incomparable sorts use their greatest common lower sort where unique.
  // No lower bound needs no member (noMeet). The test is on sorts alone.
  rule ovlMeetClosed(Fa, Q:KoreSymbolId, P:KoreSymbolId)
    => ovlAllMeet(Fa, ovlFamily(Fa, ListItem(Q) ListItem(P), SetItem(Q) SetItem(P), ListItem(Q) ListItem(P)),
                      ovlFamily(Fa, ListItem(Q) ListItem(P), SetItem(Q) SetItem(P), ListItem(Q) ListItem(P)))
       andBool ovlAllRead(Fa, symIds(cxAtOf(Fa)))
    requires Q =/=K P
  rule ovlMeetClosed(_, _, _) => false [owise]
  // The family decided not meet-closed: every member read, every two members' meet decided (no
  // position whose sorts are neither one sort nor one below the other), and not every meet a
  // member's sorts. False wherever ovlMeetClosed holds, and where the closure is not decided.
  rule ovlMeetOpen(Fa, Q:KoreSymbolId, P:KoreSymbolId)
    => ovlAllRead(Fa, symIds(cxAtOf(Fa)))
       andBool ovlAllDecided(Fa, ovlFamily(Fa, ListItem(Q) ListItem(P), SetItem(Q) SetItem(P), ListItem(Q) ListItem(P)))
       andBool notBool ovlAllMeet(Fa, ovlFamily(Fa, ListItem(Q) ListItem(P), SetItem(Q) SetItem(P), ListItem(Q) ListItem(P)),
                                      ovlFamily(Fa, ListItem(Q) ListItem(P), SetItem(Q) SetItem(P), ListItem(Q) ListItem(P)))
    requires Q =/=K P
  rule ovlMeetOpen(_, _, _) => false [owise]
  rule ovlAllDecided(_, .List) => true
  rule ovlAllDecided(Fa, ListItem(A:KoreSymbolId) L) => ovlDecidedWith(Fa, A, L) andBool ovlAllDecided(Fa, L)
  rule ovlAllDecided(_, _) => false [owise]
  rule ovlDecidedWith(_, _, .List) => true
  rule ovlDecidedWith(Fa, A:KoreSymbolId, ListItem(B:KoreSymbolId) L)
    => ovlMeet(cxFuOf(Fa), theoryPairs(cxAtOf(Fa)), ovlSorts(cxSyOf(Fa), A), ovlSorts(cxSyOf(Fa), B)) =/=K noSorts andBool ovlDecidedWith(Fa, A, L)
  rule ovlDecidedWith(_, _, _) => false [owise]
  // ovlAllRead checks the nodes for which this reader has evidence (ovlAxiom or ovlTopRecord).
  // The edges come independently from every attribute (overloadArgs, section 18). Reading each
  // node somewhere cannot establish that its component is complete (c8401).
  rule ovlAllRead(_, .List) => true
  rule ovlAllRead(facts(Fu, Di, In, At, Sy), ListItem(X:KoreSymbolId) L)
    => (notBool overloadNamed(X) in Fu orBool ovlMember(X) in Di) andBool ovlAllRead(facts(Fu, Di, In, At, Sy), L)
  rule ovlAllRead(Fa, ListItem(_) L) => ovlAllRead(Fa, L) [owise]
  rule ovlFamily(_, .List, _, Fam) => Fam
  // The symbols are visited in the text's order (symIds, section 2): ovlAllRead is an andBool over
  // them, and the family ovlFamily reaches is the one closure of the link relation from Q and P
  // whatever the order, each member once (Seen), which every reader of it (ovlAllMeet,
  // ovlAllDecided, ovlHasAt) reads as a set.
  // The scan visits ovlScanIds(Fa), symIds(At) less the symbols no overload attribute names, kept once
  // a context (ovlCx, below; cost only): ovlAdjacent reads ovlLink items alone, and the one writer of
  // an ovlLink(C, D) item, overloadNext inside overloadArgs, writes overloadNamed(C) and
  // overloadNamed(D) beside it (section 18), so a symbol X with no overloadNamed(X) in Fu is adjacent
  // to no M and the scan passes it over by its [owise] rule. The list keeps symIds' order, so each
  // scan gives the same Todo, Seen and Fam.
  rule ovlFamily(Fa, ListItem(M:KoreSymbolId) Todo, Seen, Fam) => ovlScan(Fa, M, ovlScanIds(Fa), Todo, Seen, Fam)
  rule ovlFamily(Fa, ListItem(_) Todo, Seen, Fam) => ovlFamily(Fa, Todo, Seen, Fam) [owise]
  rule ovlScan(Fa, _, .List, Todo, Seen, Fam) => ovlFamily(Fa, Todo, Seen, Fam)
  rule ovlScan(Fa, M:KoreSymbolId, ListItem(X:KoreSymbolId) L, Todo, Seen, Fam)
    => ovlScan(Fa, M, L, Todo ListItem(X), Seen SetItem(X), Fam ListItem(X))
    requires notBool X in Seen andBool ovlAdjacent(Fa, M, X)
  rule ovlScan(Fa, M:KoreSymbolId, ListItem(_) L, Todo, Seen, Fam) => ovlScan(Fa, M, L, Todo, Seen, Fam) [owise]
  rule ovlAdjacent(facts(Fu, _, _, _, _), M:KoreSymbolId, X:KoreSymbolId) => ovlLink(M, X) in Fu orBool ovlLink(X, M) in Fu
  // Two walks over every declared symbol, read once a context (review r18 inv-triage,
  // insert-unused-declarations: each family read scanned every declared symbol, and each
  // ovlResultCone folded every one, about 12,300 polls a run per unused declaration at
  // native/controls/c8401). ovlCx keeps in the context's At, under ovlMemoKey (a key no KORE name
  // is, as hbMemoKey), the overload-named symbols in symIds' order (ovlNamedIds) and ovlReachEdges'
  // map, with the Fu, Sy and In they were read at. ovlScanIds gives the list only at the memo's Fu
  // (the list is overloadNamed's test at Fu over symIds(At)), and ovlReachOf the map only at the
  // memo's Sy and In (ovlReachEdges reads Sy, In, and At at symOrderKey, subPairsKey and the attribute
  // Lists and indexes, all written before the context is complete and none after it: see jsonCx,
  // section 11); elsewhere each reads its walk as before. The map is kept only where some symbol is
  // overload-named (ovlCxBy; elsewhere the memo holds ovlMemoKey, no Map, and ovlReachBy folds as
  // before): only a member's family reaches ovlAllClean past cycOvlFreeBy, and a text with no
  // overload-named symbol reads no family but its one-member ones. Cost only; no value changes.
  rule ovlScanIds(Fa) => ovlScanIdsBy(cxAtOf(Fa):Map [ ovlMemoKey ] orDefault ovlMemoKey, cxFuOf(Fa), cxAtOf(Fa))
  rule ovlScanIdsBy(ovlMemo(MFu:Set, _, _, Ns:List, _), Fu:Set, _) => Ns requires MFu ==K Fu
  rule ovlScanIdsBy(_, _, At) => symIds(At) [owise]
  rule ovlReachOf(Sy, At, In) => ovlReachBy(At:Map [ ovlMemoKey ] orDefault ovlMemoKey, Sy, At, In)
  rule ovlReachBy(ovlMemo(_, MSy:Map, MIn:Set, _, M:Map), Sy:Map, _, In:Set) => M requires MSy ==K Sy andBool MIn ==K In
  rule ovlReachBy(_, Sy, At, In) => ovlReachEdges(Sy, At, In, symIds(At), supersOf(writtenPairs(At), .Map)) [owise]
  rule ovlNamedIds(_, .List) => .List
  rule ovlNamedIds(Fu, ListItem(X:KoreSymbolId) L) => #if overloadNamed(X) in Fu #then ListItem(X) #else .List #fi ovlNamedIds(Fu, L)
  rule ovlNamedIds(Fu, ListItem(_) L) => ovlNamedIds(Fu, L) [owise]
  rule ovlCx(ectx(facts(Fu, Di, In, At, Sy), E:Map, Q:Map, U:Set, Us, L))
    => ovlCxBy(ovlNamedIds(Fu, symIds(At)), ectx(facts(Fu, Di, In, At, Sy), E, Q, U, Us, L))
  rule ovlCx(Cx) => Cx [owise]   // not reached: the context is an ectx
  rule ovlCxBy(.List, ectx(facts(Fu, Di, In, At, Sy), E:Map, Q:Map, U:Set, Us, L))
    => ectx(facts(Fu, Di, In, At:Map [ ovlMemoKey <- ovlMemo(Fu, Sy, In, .List, ovlMemoKey) ], Sy), E, Q, U, Us, L)
  rule ovlCxBy(ListItem(N) Ns, ectx(facts(Fu, Di, In, At, Sy), E:Map, Q:Map, U:Set, Us, L))
    => ectx(facts(Fu, Di, In, At:Map [ ovlMemoKey <- ovlMemo(Fu, Sy, In, ListItem(N) Ns, ovlReachEdges(Sy, At, In, symIds(At), supersOf(writtenPairs(At), .Map))) ], Sy), E, Q, U, Us, L)
  rule ovlCxBy(_, Cx) => Cx [owise]   // not reached: ovlCx passes an ectx
  rule ovlAllMeet(_, _, .List) => true
  rule ovlAllMeet(Fa, Fam, ListItem(A:KoreSymbolId) L) => ovlMeetsWith(Fa, Fam, A, L) andBool ovlAllMeet(Fa, Fam, L)
  rule ovlAllMeet(_, _, _) => false [owise]
  rule ovlMeetsWith(_, _, _, .List) => true
  rule ovlMeetsWith(Fa, Fam, A:KoreSymbolId, ListItem(B:KoreSymbolId) L)
    => ovlPairMeets(Fa, Fam, ovlMeet(cxFuOf(Fa), theoryPairs(cxAtOf(Fa)), ovlSorts(cxSyOf(Fa), A), ovlSorts(cxSyOf(Fa), B))) andBool ovlMeetsWith(Fa, Fam, A, L)
  rule ovlMeetsWith(_, _, _, _) => false [owise]
  rule ovlPairMeets(Fa, Fam, someSorts(Ss:KoreSorts)) => ovlHasAt(Fa, Fam, Ss)
  rule ovlPairMeets(_, _, noSorts) => false
  rule ovlPairMeets(_, _, noMeet) => true
  rule ovlHasAt(_, .List, _) => false
  rule ovlHasAt(Fa, ListItem(M:KoreSymbolId) L, Ss:KoreSorts) => ovlSorts(cxSyOf(Fa), M) ==K Ss orBool ovlHasAt(Fa, L, Ss)
  rule ovlHasAt(Fa, ListItem(_) L, Ss:KoreSorts) => ovlHasAt(Fa, L, Ss) [owise]
  rule ovlMeet(_, _, .KoreSorts, .KoreSorts) => someSorts(.KoreSorts)
  rule ovlMeet(Fu, Ps, `kore'Sorts`(A:KoreSort, As:KoreSorts), `kore'Sorts`(B:KoreSort, Bs:KoreSorts)) => ovlMeetCons(A, ovlMeet(Fu, Ps, As, Bs))
    requires A ==K B orBool subBelow(A, B) in Fu
  rule ovlMeet(Fu, Ps, `kore'Sorts`(A:KoreSort, As:KoreSorts), `kore'Sorts`(B:KoreSort, Bs:KoreSorts)) => ovlMeetCons(B, ovlMeet(Fu, Ps, As, Bs))
    requires notBool (A ==K B orBool subBelow(A, B) in Fu) andBool subBelow(B, A) in Fu
  // Two sorts at a position, neither the other nor below it, with no sort at or below both
  // (OVLFIX2; a8's ruling of 2026-12-04): no argument tuple is covered by both members, so the pair
  // has no meet and needs no member there (noMeet: decided, and met). OVLFIX3 (k-rust-a8, 2026-12-04):
  // this rests on the policy's own sort test and nowhere on injection distinctness. Meet closure is
  // defined on the sort lattice: a family is closed under meets where every two members' argument
  // sorts that have a greatest lower bound have a member there; two sorts with no lower bound at all
  // have no meet to ask for, so the pair asks nothing of the family. The policy "reads sorts alone,
  // so at worst it takes the weaker pick" (t407's [default] reason): nothing here claims that
  // inj{A,T}(a) and inj{B,T}(b) are apart. The test: A and B different, neither below the other, no
  // commonBelow(A, B) in the closed written relation; and each with a sort above it (sortHasAbove),
  // which keeps the test to sorts the written relation places (both injected somewhere), so that
  // "no common lower sort" is read off written subsort items and not off a sort the relation never
  // names. A sort with nothing above it has no injection out of it, so no member's argument at it is
  // covered by another member's at a different sort; dropping the condition would still be sound by
  // the definition (no lower bound, no meet), and it only narrows the rule.
  // Alternative (MUTATIONS.toml ovlfix2-no-meet-unread): rule [t407-meet-none] requires false, the
  // pair noSorts as before OVLFIX2.
  rule [t407-meet-none]: ovlMeet(Fu, _, `kore'Sorts`(A:KoreSort, _:KoreSorts), `kore'Sorts`(B:KoreSort, _:KoreSorts)) => noMeet
    requires ovlNoLower(Fu, A, B)
  rule ovlNoLower(Fu, A:KoreSort, B:KoreSort)
    => A =/=K B andBool notBool subBelow(A, B) in Fu andBool notBool subBelow(B, A) in Fu andBool notBool commonBelow(A, B) in Fu
       andBool notBool subOpen(Fu, A) andBool notBool subOpen(Fu, B)   // NAMING2 (V01): the missing items are no lower sort only off a schema (section 18)
       andBool sortHasAbove(A) in Fu andBool sortHasAbove(B) in Fu
  // Below two incomparable sorts every lower bound starts a written
  // path to each, hence occurs in pairLows. Require the closure complete
  // at both targets (Q71). Select a bound above every bound, never the
  // first maximal one. Multiple greatest names in a cycle stay undecided.
  rule ovlMeet(Fu, Ps, `kore'Sorts`(A:KoreSort, As:KoreSorts), `kore'Sorts`(B:KoreSort, Bs:KoreSorts))
    => ovlMeetBound(Fu, ovlBounds(Fu, A, B, pairLows(Ps, .Set)), ovlMeet(Fu, Ps, As, Bs))
    requires A =/=K B andBool notBool subBelow(A, B) in Fu andBool notBool subBelow(B, A) in Fu andBool commonBelow(A, B) in Fu
             andBool notBool subOpen(Fu, A) andBool notBool subOpen(Fu, B)
  rule ovlMeet(_, _, _, _) => noSorts [owise]
  rule ovlBounds(_, _, _, .List) => .List
  rule ovlBounds(Fu, A:KoreSort, B:KoreSort, ListItem(X:KoreSort) L)
    => ListItem(X) ovlBounds(Fu, A, B, L)
    requires subBelow(X, A) in Fu andBool subBelow(X, B) in Fu
  rule ovlBounds(Fu, A:KoreSort, B:KoreSort, ListItem(_) L) => ovlBounds(Fu, A, B, L) [owise]
  rule ovlMeetBound(Fu, L, R) => ovlUniqueBound(ovlGreatest(Fu, L, L), R)
  rule ovlGreatest(_, .List, _) => .List
  rule ovlGreatest(Fu, ListItem(X:KoreSort) L, All) => ListItem(X) ovlGreatest(Fu, L, All)
    requires ovlAboveAll(Fu, X, All)
  rule ovlGreatest(Fu, ListItem(_) L, All) => ovlGreatest(Fu, L, All) [owise]
  rule ovlAboveAll(_, _, .List) => true
  rule ovlAboveAll(Fu, X:KoreSort, ListItem(Y:KoreSort) L) => (Y ==K X orBool subBelow(Y, X) in Fu) andBool ovlAboveAll(Fu, X, L)
  rule ovlAboveAll(_, _, _) => false [owise]
  rule ovlUniqueBound(ListItem(X:KoreSort), R) => ovlMeetCons(X, R)
  rule ovlUniqueBound(_, _) => noSorts [owise]
  rule ovlMeetCons(S:KoreSort, someSorts(Ss:KoreSorts)) => someSorts(`kore'Sorts`(S, Ss))
  rule ovlMeetCons(_, noSorts) => noSorts
  rule ovlMeetCons(_, noMeet) => noMeet
  rule cxFuOf(facts(Fu, _, _, _, _)) => Fu

  // The terms the restriction relates (section 4's two rules). ovlUp(I, P's sorts, Q's sorts, Ts):
  // P(Ts)'s arguments as Q's, each where the sorts differ under inj{S_pi, S_qi}, I the injection
  // symbol. ovlDown(At, M, P's sorts, Q's sorts, Ts), M the injection the overload axiom writes
  // (ovlInjOf): Q(Ts)'s arguments as P's where each position whose sorts differ holds
  // I{S_pi, S_qi}(t), I that injection; ovlOtherInj where each such position holds it or another
  // symbol carrying sortInjection{}() at those sorts, and one at least the other; else noOvlArgs.
  //
  // kk:t841-several-sort-injections [ruling] (2) and (6): the overload axiom states its fact of the
  // injection it writes, so Q(.., inj(t), ..) is P(.., t, ..), and of another injection's terms it
  // states nothing. Whether Q(.., inj2(u), ..) is some P-term turns on whether inj2(u) shares an
  // element with some inj(t) (t841 point (3)), which no sentence states either way: an unstated fact,
  // whose end is kk:t423-unstated-fact-conditional-end's conditioned one (t841 [ruling] (8),
  // [ruling.kore] (2)). The match answers it as kore.k answers every unstated fact, the missing
  // fact's ticket, on which section 5b splits and writes that end (rule
  // [t841-other-injection-unstated] in section 4; control c4136). A position holding neither
  // (another symbol, a variable) gives noOvlArgs, and the uncovered test reads the term (ovlDownBy).
  // The alternative "strip any injection" (KEYSORDER5's reading, which read Q(a, inj2(v)) as
  // P(a, v)) is mutation t841-strip-any-injection-taken.
  rule ovlCons(T, ovlArgsOf(Ts)) => ovlArgsOf(`kore'Patterns`(T, Ts))
  rule ovlCons(_, noOvlArgs) => noOvlArgs
  rule ovlCons(_, ovlOtherInj) => ovlOtherInj
  rule ovlOther(noOvlArgs) => noOvlArgs
  rule ovlOther(_) => ovlOtherInj [owise]
  rule ovlUp(I:KoreSymbolId, `kore'Sorts`(PS:KoreSort, PSs:KoreSorts), `kore'Sorts`(QS:KoreSort, QSs:KoreSorts), `kore'Patterns`(T:KorePattern, Ts:KorePatterns))
    => `kore'Patterns`(#if PS ==K QS #then T #else `kore'App`(I, `kore'Sorts`(PS, `kore'Sorts`(QS, .KoreSorts)), `kore'Patterns`(T, .KorePatterns)) #fi,
                       ovlUp(I, PSs, QSs, Ts))
  rule ovlUp(_, _, _, Ts) => Ts [owise]   // the numbers agree: the overload axiom was read at both signatures
  rule ovlDown(_, _, .KoreSorts, .KoreSorts, .KorePatterns) => ovlArgsOf(.KorePatterns)
  rule ovlDown(At, M, `kore'Sorts`(PS:KoreSort, PSs:KoreSorts), `kore'Sorts`(QS:KoreSort, QSs:KoreSorts), `kore'Patterns`(T:KorePattern, Ts:KorePatterns))
    => ovlCons(T, ovlDown(At, M, PSs, QSs, Ts)) requires PS ==K QS
  rule [t841-strip-written-injection]: ovlDown(At, someSym(J:KoreSymbolId), `kore'Sorts`(PS:KoreSort, PSs:KoreSorts), `kore'Sorts`(QS:KoreSort, QSs:KoreSorts),
               `kore'Patterns`(`kore'App`(I:KoreSymbolId, `kore'Sorts`(A1:KoreSort, `kore'Sorts`(A2:KoreSort, .KoreSorts)), `kore'Patterns`(U:KorePattern, .KorePatterns)), Ts:KorePatterns))
    => ovlCons(U, ovlDown(At, someSym(J), PSs, QSs, Ts))
    requires PS =/=K QS andBool A1 ==K PS andBool A2 ==K QS andBool injAttr(At, I)
             andBool I ==K J
  rule [t841-other-injection]: ovlDown(At, someSym(J:KoreSymbolId), `kore'Sorts`(PS:KoreSort, PSs:KoreSorts), `kore'Sorts`(QS:KoreSort, QSs:KoreSorts),
               `kore'Patterns`(`kore'App`(I:KoreSymbolId, `kore'Sorts`(A1:KoreSort, `kore'Sorts`(A2:KoreSort, .KoreSorts)), `kore'Patterns`(_:KorePattern, .KorePatterns)), Ts:KorePatterns))
    => ovlOther(ovlDown(At, someSym(J), PSs, QSs, Ts))
    requires PS =/=K QS andBool A1 ==K PS andBool A2 ==K QS andBool injAttr(At, I)
             andBool I =/=K J
  rule ovlDown(_, _, _, _, _) => noOvlArgs [owise]
  // The injection symbol of an overload pair: the one its overload axiom writes (ovlInj items,
  // ovlRecord above; kk:t841-several-sort-injections [ruling] (2): each sentence is about the symbol
  // its application names, so the axiom's restriction is a fact of that injection's terms, whatever
  // other symbols carry sortInjection{}()). The declared injections (symIds, section 2: every
  // declared symbol name once) are filtered by membership of the pair's items, a count with no
  // visit order: someSym where the pair's axioms write one, severalSyms where they write two or more
  // (two overload axioms of one pair, or one axiom writing two injections at two positions), which
  // the callers answer with unsupported:several-injections (ticketSeveralInj): each such axiom
  // states its own fact, and no rule here reads the pair's terms through several at once. noSym
  // where none (not reached: an overload axiom with no covered position is not read, ovlAxiom).
  // KEYSORDER5's reading (one sortInjection{}() symbol declared in the text, else the ticket) is
  // mutation t841-several-injections-ticket-taken.
  rule [t841-overload-axiom-injection]: ovlInjOf(facts(_, Di, _, At, _), Q:KoreSymbolId, P:KoreSymbolId) => injSymOne(ovlInjsIn(Di, Q, P, injSymsIn(At, symIds(At))))
  rule ovlInjOf(_, _, _) => noSym [owise]
  rule ovlInjsIn(_, _, _, .List) => .List
  rule ovlInjsIn(Di, Q:KoreSymbolId, P:KoreSymbolId, ListItem(I:KoreSymbolId) L) => #if ovlInj(Q, P, I) in Di #then ListItem(I) #else .List #fi ovlInjsIn(Di, Q, P, L)
  rule ovlInjsIn(Di, Q:KoreSymbolId, P:KoreSymbolId, ListItem(_) L) => ovlInjsIn(Di, Q, P, L) [owise]
  // The declared injection symbols: those of symIds(At) carrying sortInjection{}(), the set of them,
  // so no visit order is read. injSymIn counts them over the whole text (one: someSym; none: noSym;
  // two or more: severalSyms); the RANGEMAP writers read it (section 12, rmInjSym).
  // The list is resCx's memo where Ns is the symIds it was read at (kore-match.k, beside cycResIs:
  // injSymsIn(At, Ns) read once a context, At's attribute Lists unchanged since; review r18
  // inv-triage, insert-unused-declarations; cost only), else the walk.
  rule injSymIn(At, Ns) => injSymOne(injSymsOf(At:Map [ resMemoKey ] orDefault resMemoKey, At, Ns))
  rule injSymsOf(resMemo(_, Ids:List, _, _, Is:List), _, Ns:List) => Is requires Ids ==K Ns
  rule injSymsOf(_, At, Ns) => injSymsIn(At, Ns) [owise]
  rule injSymsIn(_, .List) => .List
  rule injSymsIn(At, ListItem(I:KoreSymbolId) L) => ListItem(I) injSymsIn(At, L)
    requires injAttr(At, I)
  rule injSymsIn(At, ListItem(_) L) => injSymsIn(At, L) [owise]
  rule injSymOne(.List) => noSym
  rule injSymOne(ListItem(I:KoreSymbolId)) => someSym(I)
  rule injSymOne(L) => severalSyms requires size(L) >Int 1
  rule injSymOne(_) => noSym [owise]   // one item that is no symbol name: injSymsIn lists none
  rule ticketSeveralInj() => "unsupported:several-injections"

  // ---- the decided defaults kore.k reads (KDEFAULTS, k-rust-a8's ruling, 2026-11-27)
  //
  // Four attributes whose meaning is an open point the registry decides, and one point on what the
  // written text states (t400's, below t397's): kore.k computes the decided default, in the strict
  // run too, and each choice is one rule, so that an alternative reading is an edit of that rule in
  // place (MUTATIONS.toml, the "-taken" mutations; t400's alternative also edits someIn). A
  // hypothesis naming the default is read (section 14) and fixes nothing more; a hypothesis of an
  // alternative reading is not read (unsupported:readings-unread).
  //
  // kk:t493-injective-attribute-alone, parameter injective-attribute-meaning, default
  // injectivity-unless-equated (KCore rel44b, k-rust-a8's ruling of 2026-11-29). The reading's
  // statement: injective{}() "states the no confusion of the symbol with itself
  // (introduction-to-matching-logic.tex:1017-1027), two applications at different arguments sharing
  // no element, except where a sentence of the theory equates the symbol's terms; there it states
  // nothing beyond those sentences"; such a sentence is one "of the theory, written or added by a
  // convention, that is no claim (a simplification equates nothing, kk:t217-simp-ens), and equates a
  // pattern headed by the symbol, the sentence's left side, with another pattern of its sort, its
  // right side: the sentence gives that symbol's values"; "a symbol that stands only on a right side,
  // as the more specific overload does in an overload axiom, is not narrowed by that sentence"; "the
  // test is per symbol", and "this reading states no value count". So the attribute gives the one-way fact of this section's
  // head (injectiveOneWay, rule t493-unless-equated-one-way) exactly at a symbol that no such
  // sentence equates (equatedOf, below), and never the one value (injectiveOneValue false, rule
  // t493-unless-equated-no-value): where the one value is needed and nothing else states it, the
  // answer is the missing fact's.
  // The alternatives, each an edit of these two rules: unique-output (mutation
  // t493-unique-output-taken: injectiveOneValue the attribute within the scope, injectiveOneWay
  // false) states the functional pattern and no injectivity; attribute-only (mutation
  // t493-attribute-only-taken: injectiveOneWay false) states neither; injectivity-axiom (mutation
  // t493-injectivity-axiom-taken: injectiveOneWay the attribute within the scope, whatever
  // sentences stand) states the no confusion at every such symbol and no one value. The last is
  // also this reading with its criterion ignored: the two differ only at a symbol a sentence equates.

  // Its scope, the registry row's (keyed on the attributes written on the symbol): a symbol that
  // does not carry function{}(), or that carries anywhere{}(). At a symbol that carries function{}()
  // and not anywhere{}() the row does not reach: at RangeMap's r|-> (hook{}("RANGEMAP.elementRng"))
  // kk:t469-rangemap-element-choice-writings's row rangemap-element-injective; at every other such
  // symbol kk:t801-injective-function-symbol's row injective-function-symbol-meaning (injFunctionOneWay,
  // below). Both rows' defaults are injectivity-unless-equated too (KCore rel53), withheld only at
  // rule 5's named patterns (below), and neither states a value count.
  rule [t493-unless-equated-no-value]: injectiveOneValue(_, _:KoreSymbolId) => false
  // The one-way fact, within the scope, where the facts' first Set holds no equatedSym(F). Outside
  // the scope this function reads no one-way fact from the attribute: t801's symbols, and r|->
  // (t469's), have their own rule (injFunctionOneWay, below). Under rule 5 (k-rust-a8, 2026-12-11,
  // Q11) injective{}() on r|-> states r|->'s one way at every argument: r|-> is at none of rule 5's
  // patterns, and the hook convention's equations (kk:t405-hook-attribute [ruling.kore] (2)) agree
  // with it, r|-> one way at proper Int ranges by what an element is, which the matcher also reads
  // with or without the attribute (section 4, rule [t469-element-proper-range-one-way]). Every
  // operand is total (symHas, `in`), so the value does not hang on whether andBool reads its second
  // operand.
  // Rule 5 (fixed attribute meanings; k-rust-a8's decision of 2026-12-09, revised after Q21 and
  // Q23): the attribute states its one-way fact wherever it stands, except at three named
  // patterns, sites where the text's own sentences equate the symbol's terms. (a) A unit cell
  // (unitEquated, below: unitLaw, a symbol whose unit{}() names a declared symbol in the law's
  // shape, its no-confusion sentences set aside by kk:t100-ctor-unit (4)): the unit law
  // c(K, e()) = K = c(e(), K) equates c's terms at different arguments, so no one-way fact holds
  // there. (b) A same-head anywhere symbol (sameHeadOf, below): injective{}() on an anywhere symbol
  // that heads both sides of one of its anywhere equations states nothing. (c) A law cell: a
  // symbol whose assoc{}(), comm{}() or idem{}() gives it a law by
  // kk:t406-ctor-algebraic-attribute [ruling.kore] (5)'s conventions (convEquated, rule
  // [t406-conv-law-equated]), or whose unit{}() is of another shape where some form of the unit
  // law is well sorted (t100 (2) (ii): unitOther, which unitEquated marks too); the law, or the
  // sentence the unread convention may add, equates c's terms at different arguments just as the
  // unit law does (k-rust-a8, 2026-12-09, Q23). A unit{}() of t100 (2) (i)'s shape (unitVoid)
  // states nothing and c heads no unit law, so c is no law cell (k-rust-a8, 2026-12-11, Q4). (a) and (c)
  // withhold t396's and t801's facts too (equatedSym). The general
  // "unless equated" test is no longer read here: a symbol heading another equation (an overload
  // axiom's left side, an anywhere equation with another head on its right) keeps the fact here.
  // An overload family member under a law at another member is withheld by the caller
  // (oneWayWhy's attrInjOneWay, section 3, and ovlFamLaw, section 3b): the law reaches its terms
  // through the overload axiom.
  // The rule's label is kept; its meaning is rule 5's.
  rule [t493-unless-equated-one-way]: injectiveOneWay(Fu, At, F:KoreSymbolId)
    => symHas(At, F, #token("injective", "KoreId"))
       andBool (notBool fnAttr(At, F) orBool symHas(At, F, #token("anywhere", "KoreId")))
       andBool notBool equatedSym(F) in Fu andBool notBool sameHeadSym(F) in Fu
  // The criterion (equatedOf), a test of the sentences, decided syntactically and never of the run.
  // It gives the item equatedSym(F) of the facts' first Set (read by `in` only, as section 18's items
  // are) for each symbol F whose terms a convention's law equates (the unit and law cells, the last
  // two forms below; since rule 5 the first, a stated axiom, gives none, and its reader equatedBy,
  // which fed only section 3b's overload family test after rule 5 and added nothing there, is removed;
  // the first form stays as the reading of an equation sameHeadBy and pairedBy share, below):
  //   - each stated axiom (the scope's axioms other than rewrites, errata left out, section
  //     "errata") that carries no simplification attribute (a claim, kk:t217-simp-ens), of the form
  //     \equals{S, R}(A, B), or \implies{R}(P, \equals{S, R}(A, B)) (an equation under a premise,
  //     the form kompile writes for an anywhere rule, t491's kore.txt:462-479, and for a function's
  //     equations, section 6), or either with the \equals a conjunct of an \and{R}(.., \equals{S,
  //     R}(A, B), E, ..) (pairedBy's rules [t493-paired-and] and [t493-paired-premise-and]),
  //     in any place: the \and is read by its conjuncts (eqConjs, below), so \and(\equals(A, B), E),
  //     the form in which an equation's ensures clause E is written, and \and(E, \equals(A, B)) are
  //     read alike, and each \equals conjunct is an equation (kk:t493's statement as amended by
  //     k-rust-a8, 2026-12-12, T493PROBE: "an \and of which some conjunct is the \equals"; before, at
  //     ruling hash 73d462b0, the first operand only). An axiom states its body, and a conjunction
  //     holds only where each operand does, so the sentence states \equals(A, B) whatever E is: it
  //     equates A with B as the bare form does. Where E is \top the body is held bare already
  //     (canonAxioms, NORMREAD); the two rules read the other ensures, and the form under a
  //     premise or a \forall prefix, which no reader before them unwraps. Either form under a top-level \forall prefix \forall{R}(X, ..) (rule
  //     [t493-same-head-forall] and pairedBy's \forall rule: an axiom's free variables are universally quantified, so the
  //     prefix changes no value the sentence gives; only the prefix of the axiom's body is read, so a
  //     \forall under \or or \not, or inside the \equals, marks nothing): F heads A, the left side, the term whose value the sentence gives
  //     (\equals is symmetric, so the side is the text's convention: KORE's equations, overload
  //     axioms and the conventions' sentences write the defined term on the left, as t493's own
  //     :15-16 do). Both operands are of S, so B is a pattern of F's sort. A symbol heading only B
  //     is not marked by the sentence. A left side A is read up to \and(_, \top) (spineHead, and
  //     pairedHead's rule [t493-paired-and-top]; k-rust-a8's ruling of 2026-12-02, option (a)):
  //     \and{S}(t, \top{S}()) denotes exactly what t denotes (READAND's law, section "axiom
  //     kinds"), so \equals(\and(t, \top), B) states what \equals(t, B) states and its left side is
  //     t's, a matter of meaning and not of notation (the ground AUDIT4 and the alias ruling read
  //     by; native/controls/c1751-kdt396-t493-and-equated, whose end rests on it). Any other
  //     conjunction in A, \and(t, P) with P not \top, stays unread (GP-7) and gives A no head:
  //     the body's \and is read "around the \equals, never an \and inside the \equals's left
  //     operand A" (t493's statement at ruling hash 73d462b0), and what such a left side says of
  //     its operands' symbols is an entry's ruling once a case needs it.
  //     The overload axiom, \equals(Q(..), P(..)), is of the
  //     first form and marks Q, the less specific symbol, not P (kk:t330-ovl-fun-ctor's plusExp
  //     against plusInt).
  //   - the unit law kk:t100-ctor-unit's convention adds at a symbol c with unit{}() (unitOf, the
  //     unit law's section): c(K, e()) = K and c(e(), K) = K, c heading the left side. At a declaration of another shape
  //     (unitOther) the convention's sentence is not read, so it may equate c's terms too, and c is
  //     marked: no answer rests on an injectivity that sentence may deny (its terms then answer the
  //     missing fact's, as at a symbol no attribute speaks of). An undeclared unit (unitUndeclared)
  //     names nothing, and no sentence is added; nor is one at t100 (2) (i)'s shape (unitVoid),
  //     where no form of the law is well sorted, so c is not marked there.
  //   - the laws kk:t406-ctor-algebraic-attribute [ruling.kore] (5)'s conventions add at a symbol c
  //     whose declaration (a symbol or hooked-symbol sentence) carries assoc{}(), comm{}() or idem{}()
  //     (convEquated, rule [t406-conv-law-equated]): at c : S, S -> S, c(c(K1, K2), K3) =
  //     c(K1, c(K2, K3)), c(K1, K2) = c(K2, K1), and \ceil(c(K, K)) -> c(K, K) = K, each a no-claim
  //     equation, the last under a premise, with c heading the left side, so c is marked as the unit
  //     law marks its symbol (k-rust-a8's ruling of 2026-12-04, CONVLAW). At a declaration of another
  //     shape (5) states no form of the law and leaves the point open, so a sentence the convention
  //     may add can equate c's terms there too, and c is marked for unitOther's reason. The test reads
  //     the attribute by name in any form (symHasNamed), as the overload family's clean test does.
  //     Where a written axiom states the law the convention adds nothing beside it, and the written
  //     equation marks c already.
  // A stated axiom whose body is \and{R}(\equals{S, R}(A, B), \top{R}()) is held as the bare
  // \equals{S, R}(A, B) it denotes (canonAxioms, NORMREAD; READAND), so it is of the first
  // form: c1339's p, \and(\equals(j(a), j(b)), \top).
  // Not read (a gap, on the unsound side): an \equals under another connective (a \forall below
  // the top-level prefix, an \and of two or more conjuncts other than \top none of which is an
  // \equals (an \and of one such conjunct φ is φ, UNREADEQ2, read through oneConj in any order and
  // nesting), \iff, ..), which may equate a symbol's terms and marks nothing here. A rewrite axiom is no equation (its
  // relation is the step's, not equality; section "axiom kinds"). The functional axiom
  // \exists{R}(V, \equals(V, f(X1, .., Xn))) is no equation of f's terms with another pattern: the
  // \equals stands under \exists, so the sentence states that each f(X1, .., Xn) has some one
  // value, and fixes no pattern that value equals; it holds in every model where f is a total
  // injective function, so it narrows nothing (kk:t493's reason (3) model has it). The no-confusion
  // and no-junk forms (\not, \implies of an \and, \or) hold no \equals at the top.
  rule equatedOf(.List, Sy, At) => unitEquated(Sy, At, symIds(At)) |Set convEquated(Sy, At, symIds(At))
                                   |Set unitPaired(Sy, At, symIds(At)) |Set convPaired(Sy, At, symIds(At))
  // Since rule 5 (Q23) a stated axiom gives the facts' first Set no equatedSym item. equatedBy,
  // its reader, was then read only by section 3b's overload family test (ovlEqTag), where every
  // head it gave was already among the symbols the sentence applies (ovlOccTag), so it is removed.
  // equatedSym(F) now marks only the unit cells and the law cells (rule 5's patterns (a) and (c);
  // the first rule), and a
  // stated axiom gives sameHeadSym(F) at a same-head anywhere equation (sameHeadBy) and the pairs
  // of the stated-laws-only mutation (pairedBy). An overload axiom (symbol-overload{}()) gives no
  // sameHeadSym item, as the boundary reading leaves it out. Only an axiom that carries the axiom
  // attribute anywhere{}() is an anywhere equation (kk:t493-injective-attribute-alone's
  // injectivity-unless-equated statement, "An anywhere equation is a no-claim axiom with the axiom
  // attribute anywhere{}() ..."; DEEPREVIEW K128): a same-head \equals without it is a written
  // sentence beside the attribute's fact, not pattern (b).
  rule equatedOf(ListItem(stated(_, P:KorePattern, As)) L, Sy, At)
    => #if ovlAttrIn(As)
           orBool notBool anywhereMark(As)
       #then .Set #else sameHeadBy(At, P) #fi
       |Set pairedBy(At, P) |Set equatedOf(L, Sy, At)
    requires notBool claimAttr(As)
  rule equatedOf(ListItem(_) L, Sy, At) => equatedOf(L, Sy, At) [owise]
  // The \and around the \equals (T493PROBE; kk:t493's statement as amended by k-rust-a8,
  // 2026-12-12: "an \and of which some conjunct is the \equals"). \and is associative and
  // commutative with unit \top (section 1, conjNoTop), so the body \and denotes the meet of its
  // conjuncts whatever their order and nesting, and it states each of them: every \equals conjunct
  // (eqConjs) is an equation of the sentence, the other conjuncts (an ensures, a \ceil, ..) any
  // patterns. \and(\equals(A, B), E) and \and(E, \equals(A, B)) state one theory and are read alike
  // (sameHeadBy and pairedBy, below); the reading before the amendment, the first operand only, read
  // the second as no equation (native/controls/c6900-t493probe-anywhere-equation-second against
  // c6901's first).
  // eqConjs(P): the conjuncts of P (conjNoTop) that are an \equals, in the order written; no reader
  // of it decides by that order (each gives the union of what every item gives).
  rule eqConjs(P:KorePattern) => eqsOnly(conjNoTop(P))
  rule eqsOnly(.List) => .List
  rule eqsOnly(ListItem(\equals { S1:KoreSort , S2:KoreSort } ( A:KorePattern , B:KorePattern )) L)
    => ListItem(\equals { S1 , S2 } ( A , B )) eqsOnly(L)
  rule eqsOnly(ListItem(_) L) => eqsOnly(L) [owise]
  // Rule 5's pattern (b), t493 at same-head anywhere equations (k-rust-a8, 2026-12-09, Q21(b);
  // the boundary reading's repair t493-same-head-anywhere). A stated axiom that is no claim and no
  // overload axiom gives sameHeadSym(F) where its equation, \equals(A, B), has A and B headed by one
  // symbol F that carries anywhere{}(), with function{}() or without (t493 (9) Key, widened by
  // k-rust-a8, 2026-12-11, DEEPREVIEW Q13 (a): at a function+anywhere symbol pattern (b)'s shape
  // contradicts injectivity as at an anywhere symbol; DEEPREVIEW K128). The equation is read as
  // t493's injectivity-unless-equated statement defines an anywhere equation: the axiom carries the
  // axiom attribute anywhere{}() (equatedOf, above), and its body is \equals(A, B) read through a
  // top-level \forall prefix, one \implies premise (\implies(P, φ) read as φ) and an \and of which
  // some conjunct is the \equals (each \equals conjunct, in any place: eqConjs; T493PROBE's
  // amendment), as the criterion's first form (above) reads an equation; a body \and of one conjunct φ other than \top is read
  // as φ (oneConj; UNREADEQ2, k-rust-a8's ruling (iii) of 2026-12-02), since it denotes what φ does.
  // No nested \implies, no \implies or \forall conjunct of an \and of two or more, and nothing under
  // \exists, \or or \not is read: an \equals there is no anywhere equation. A side's head is an application's symbol, or that of
  // the one operand of an \and of two or more operands whose others are all \top (spineHead), since
  // such an \and denotes what that operand does. Why the attribute states nothing there: at
  // fun-untyped's [_|_] (equation #5143), injectivity with the written one-way of cons and the
  // overload axiom contradicts a written apart sentence, so the text is no model of the attribute's
  // fact beside its own sentences; the other six real sites have the same shape (Q21(b)). An
  // anywhere equation whose right side another symbol heads keeps the fact (pattern (c)).
  // Widened (k-rust-a8, 2026-12-11, DEEPREVIEW Q8 (a)): an \equals whose left side F heads and whose
  // right side is a bare element variable (spineHeadVar, read through the same \and with \top)
  // gives sameHeadSym(F) too, as at t491's kompiled idx(X0, X1) = VarE.
  rule [t493-same-head-forall]: sameHeadBy(At, \forall { _:KoreSort } ( _:KoreElemVar , P:KorePattern )) => sameHeadBy(At, P)
  rule sameHeadBy(At, \implies { _:KoreSort } ( _:KorePattern , Q:KorePattern )) => sameHeadEqn(At, Q)
  rule sameHeadBy(At, \and { S:KoreSort } ( Ps:KorePatterns )) => sameHeadBy(At, oneConj(\and { S } ( Ps )))
    requires oneConjOk(\and { S } ( Ps ))
  rule sameHeadBy(At, P:KorePattern) => sameHeadEqn(At, P) [owise]
  rule [t493-same-head-anywhere]: sameHeadEqn(At, \equals { _:KoreSort , _:KoreSort } ( A:KorePattern , B:KorePattern ))
    => sameHeadEq(At, spineHead(A), spineHead(B))
  rule [t493-same-head-conjunct]: sameHeadEqn(At, \and { S:KoreSort } ( Ps:KorePatterns ))
    => sameHeadEqs(At, eqConjs(\and { S } ( Ps )))
  rule sameHeadEqn(_, _) => .Set [owise]
  rule sameHeadEqs(At, ListItem(\equals { _:KoreSort , _:KoreSort } ( A:KorePattern , B:KorePattern )) L)
    => sameHeadEq(At, spineHead(A), spineHead(B)) |Set sameHeadEqs(At, L)
  rule sameHeadEqs(_, _) => .Set [owise]
  rule sameHeadEq(At, spineHeadIs(F:KoreSymbolId), spineHeadIs(G:KoreSymbolId))
    => #if F ==K G andBool symHas(At, F, #token("anywhere", "KoreId"))
       #then SetItem(sameHeadSym(F)) #else .Set #fi
  rule [t493-variable-right-anywhere]: sameHeadEq(At, spineHeadIs(F:KoreSymbolId), spineHeadVar)
    => #if symHas(At, F, #token("anywhere", "KoreId"))
       #then SetItem(sameHeadSym(F)) #else .Set #fi
  // Its mirror, a bare element variable on the left and F's application on the right (a8's ruling
  // T493-SYM, r16: t493 pattern (b)'s bare-variable clause reads both operand orders). The clause's
  // ground is a contradiction: X = f(...) gives two applications of f at different arguments one
  // element, as f(...) = X does, which injectivity denies, and \equals is symmetric, so both texts
  // are one theory where no ordering sibling restricts the equation (t12's form), and the mirrored
  // sentence is the stronger one where one does. Withholding the fact states fewer attribute facts,
  // the sound side. Reached where F carries function{}() beside anywhere{}(): the equation reader
  // reads the bare-left form there as F's equation (where F carries no function{}() it stops at
  // unsupported:eq-off-form before the clause is read), and without this rule F keeps its one way, so
  // g(k(a), k(b)) at g(X, X) => c answers the one final g(k(a), k(b)), false in the model
  // k(a) = k(b) = a (r16/pre-rulingfix2, RF2-01). controls/c9724-anywhere-function-variable-left-no-one-way;
  // mutation t493-variable-left-anywhere-dropped.
  rule [t493-variable-left-anywhere]: sameHeadEq(At, spineHeadVar, spineHeadIs(F:KoreSymbolId))
    => #if symHas(At, F, #token("anywhere", "KoreId"))
       #then SetItem(sameHeadSym(F)) #else .Set #fi
  rule sameHeadEq(_, _, _) => .Set [owise]
  rule spineHead(`kore'App`(F:KoreSymbolId, _:KoreSorts, _:KorePatterns)) => spineHeadIs(F)
  rule spineHead(_:KoreElemVar) => spineHeadVar
  // KEEPS2 (ASTRAVERIFY3 REV2-02): a side \and is read by andTop, the one top-stripping reader the
  // equation readers use (READAND, ACREAD2): an \and of any nesting whose conjuncts but one are \top
  // denotes that one. Before, a reader of its own (spineNonTops) dropped only the \top operands of the
  // outer \and, so k(b) beside \and(\top, \top) was two operands here and one for the equation reader:
  // the equation k(a) = k(b) was read, and the anywhere exception to injectivity was not, so a apart b
  // was lifted to k(a) apart k(b) against the equation (control
  // native/controls/c7124-keeps2-anywhere-same-head-top-subtree). An \and andTop leaves as written
  // (two conjuncts or more other than \top) has no one head.
  rule spineHead(\and { S:KoreSort } ( Ps:KorePatterns )) => spineHeadOne(andTop(\and { S } ( Ps )))
  rule spineHead(_) => noSpineHead [owise]
  rule spineHeadOne(\and { _:KoreSort } ( _:KorePatterns )) => noSpineHead
  rule spineHeadOne(P:KorePattern) => spineHead(P) [owise]
  rule unitEquated(_, _, .List) => .Set
  rule unitEquated(Sy, At, ListItem(F:KoreSymbolId) L)
    => #if unitEquates(unitOf(Sy, At, F)) #then SetItem(equatedSym(F)) #else .Set #fi |Set unitEquated(Sy, At, L)
  rule unitEquated(Sy, At, ListItem(_) L) => unitEquated(Sy, At, L) [owise]
  rule unitEquates(unitLaw(_)) => true
  rule unitEquates(unitOther) => true
  // t100 (2) (i): the attribute states nothing and c heads no unit law, so no sentence equates c's
  // terms and c is no law cell (k-rust-a8's ruling of 2026-12-11, Q4). Stated apart from the
  // [owise] as the anchor of mutation t100-unit-shape-no-form-law-cell.
  rule [t100-unit-shape-no-form-unequated]: unitEquates(unitVoid) => false
  rule unitEquates(_) => false [owise]
  // The conventions' laws of t406 (5) (the criterion's last item above): equatedSym(F) at each
  // symbol F declared by a symbol or hooked-symbol sentence (convDecl; an alias sentence is neither)
  // that carries assoc{}(), comm{}() or idem{}() at a shape of t406 (5) (ii) or c : S, S -> S for at
  // least one of them (convFormed, below). Alternative (MUTATIONS.toml
  // t406-conv-law-equated-dropped): the rule gives false, rule 5's named patterns counting the unit
  // cell only, no law cell (pattern (c) dropped; before rule 5 the criterion counted the unit law and
  // the written equations, as before CONVLAW).
  rule convEquated(_, _, .List) => .Set
  rule convEquated(Sy, At, ListItem(F:KoreSymbolId) L)
    => #if convLawAt(Sy, At, F) #then SetItem(equatedSym(F)) #else .Set #fi |Set convEquated(Sy, At, L)
  rule convEquated(Sy, At, ListItem(_) L) => convEquated(Sy, At, L) [owise]
  rule [t406-conv-law-equated]: convLawAt(Sy, At, F:KoreSymbolId) => convNamed(At, F) andThenBool convDecl(Sy:Map [ F ] orDefault F) andThenBool convFormed(Sy:Map [ F ] orDefault F, At, F, At:Map [ unitSubKey ] orDefault unitSubKey, At:Map [ convLowsKey ] orDefault convLowsKey)
    requires F in_keys(Sy)
  rule convLawAt(_, _, _) => false [owise]
  // convLawAt and convNamed join by andThenBool and orElseBool, so a symbol with no law attribute pays
  // no signature test (cost only; lane D2-04's scaling probes, a per-symbol table read at every
  // declared symbol): each skipped operand is lawAttr (a total index read), convDecl (a rule at every
  // KItem) or convFormed (lawAttr and convFormOf, which has an [owise]), defined and not stuck, so the
  // lazy join gives the strict one's value (ANDSC3's condition).
  rule convNamed(At, F:KoreSymbolId)
    => lawAttr(At, F, #token("assoc", "KoreId")) orElseBool lawAttr(At, F, #token("comm", "KoreId"))
       orElseBool lawAttr(At, F, #token("idem", "KoreId"))
  rule convDecl(sym(_, _, _, _)) => true
  rule convDecl(_) => false [owise]
  // t406 (5)'s (i)/(ii) split, as t100 (2)'s for unit (k-rust-a8's ruling of 2026-12-11, Q29 (a)):
  // at a declaration c : A1, .., An -> C with no sort parameters where no form of a law is a
  // well-sorted sentence, the attribute states nothing (its information corresponds to no axiom that
  // could be declared, kore-syntax.md:223-228) and c heads no law of it, so it is no law cell. A
  // form puts patterns of C, or of a sort at or below an argument sort (an argument of sort A takes a
  // pattern of A or, through inj, of a sort below A), at c's arguments, both sides of sort C.
  //   - comm exchanges two operands, each then standing at both positions: (i) where n < 2, or no two
  //     argument sorts have a sort at or below both;
  //   - assoc nests a c-term, of sort C, as an operand: (i) where n < 2, or C is at or below no
  //     argument sort;
  //   - idem equates c(K, .., K) with K: (i) where n = 0, or no sort is at or below every argument
  //     sort and C.
  // Each attribute is tested alone, and c is a law cell where any it carries is not at (i). A
  // sort-parametric declaration is never at (i). The relation is the closed subsort relation of the
  // scope (unitSubKey, as t100 (2)'s test reads it), and the sorts a common lower sort is sought among
  // are the argument sorts, C and every sort with a written supersort (convLowsKey; a sort below
  // another in the closed relation has one), each tried, so the test reads no Set's order. Where
  // either is not in the attribute map every shape is read as of (ii) (the sound side: the point
  // open). The tests are necessary conditions of a form, set narrow: a shape they do not place in (i)
  // stays open. Alternative (MUTATIONS.toml t406-shape-no-form-law-cell): every shape a law cell, as
  // before Q29.
  rule [t406-shape-no-form]: convFormed(D:KItem, At:Map, F:KoreSymbolId, Rel:KItem, Lo:KItem) => (lawAttr(At, F, #token("assoc", "KoreId")) andBool convFormOf("assoc", D, Rel, Lo)) orBool (lawAttr(At, F, #token("comm", "KoreId")) andBool convFormOf("comm", D, Rel, Lo)) orBool (lawAttr(At, F, #token("idem", "KoreId")) andBool convFormOf("idem", D, Rel, Lo))
  // Each test reads the written pairs' closure, which is the relation's every instance only where no
  // written pair is a schema (schemaAny, section 18; NAMING3, as at t100-unit-shape-no-form): with
  // one, every shape stays open (the owise rule), the sound side.
  rule convFormOf("assoc", sym(.KoreSortVars, As:KoreSorts, C:KoreSort, _), Rel:Set, _:List)
    => size(convSortList(As)) >=Int 2 andBool unitArgFits(As, someSort(C), Rel)
    requires notBool schemaAny in Rel
  rule convFormOf("comm", sym(.KoreSortVars, As:KoreSorts, C:KoreSort, _), Rel:Set, Lo:List)
    => convCommPair(As, convSortList(As) ListItem(C) Lo, Rel)
    requires notBool schemaAny in Rel
  rule convFormOf("idem", sym(.KoreSortVars, As:KoreSorts, C:KoreSort, _), Rel:Set, Lo:List)
    => As =/=K .KoreSorts andBool convBelowAll(convSortList(As) ListItem(C) Lo, convSortList(As) ListItem(C), Rel)
    requires notBool schemaAny in Rel
  rule convFormOf(_, _, _, _) => true [owise]
  rule convCommPair(.KoreSorts, _, _) => false
  rule convCommPair(`kore'Sorts`(A:KoreSort, As:KoreSorts), Ds, Rel) => convCommWith(A, As, Ds, Rel) orBool convCommPair(As, Ds, Rel)
  rule convCommWith(_, .KoreSorts, _, _) => false
  rule convCommWith(A:KoreSort, `kore'Sorts`(B:KoreSort, Bs:KoreSorts), Ds, Rel) => convBelowAll(Ds, ListItem(A) ListItem(B), Rel) orBool convCommWith(A, Bs, Ds, Rel)
  // convBelowAll and convAtOrBelow join their tests by orElseBool and andThenBool, so a walk stops at
  // its first deciding place (cost only): each skipped operand is ==K or Set membership of values, or
  // convAtOrBelow or convBelowAll of a shorter List, which has a rule at every List (the [owise]) and
  // ends, so it is defined and not stuck, and the lazy join gives the strict one's value (ANDSC3's
  // condition). convAtOrBelow's item rule stands before its .List rule, the engine trying a List's
  // left sides one after another and the item rule firing about twice as often; the two are disjoint.
  rule convBelowAll(.List, _, _) => false
  rule convBelowAll(ListItem(D:KoreSort) Ds, Xs, Rel) => convAtOrBelow(D, Xs, Rel) orElseBool convBelowAll(Ds, Xs, Rel)
  rule convBelowAll(ListItem(_) Ds, Xs, Rel) => convBelowAll(Ds, Xs, Rel) [owise]
  rule convAtOrBelow(D:KoreSort, ListItem(X:KoreSort) Xs, Rel) => (D ==K X orElseBool subBelow(D, X) in Rel) andThenBool convAtOrBelow(D, Xs, Rel)
  rule convAtOrBelow(_, .List, _) => true
  rule convAtOrBelow(_, ListItem(_) _, _) => false [owise]
  rule convSortList(.KoreSorts) => .List
  rule convSortList(`kore'Sorts`(A:KoreSort, As:KoreSorts)) => ListItem(A) convSortList(As)
  // The criterion's pairs, for kk:t396-ctor-attribute-alone's reading stated-laws-only (mutation
  // t396-stated-laws-only-taken; no rule of the decided defaults reads them, so they move no
  // answer). That reading's test is pairwise (t396 reason (4), "What 'a sentence equates
  // constructor terms' means"): a no-claim sentence that equates two patterns of one sort, each
  // headed by a symbol that carries constructor{}() or a variable of the sort. An F-term equated
  // with a G-term speaks of F and G apart (of F's injectivity where G is F); one equated with a
  // variable speaks of F against every constructor of the sort, F itself included. So for the
  // sentences of the criterion's first form (above: an \equals at the axiom's top or under an \implies
  // premise, bare or as any \equals conjunct of the body's \and around it (eqConjs; an \and of one
  // conjunct other than \top read as that conjunct, oneConj), through a top-level \forall
  // prefix, and a side read up to \and(_, \top), as pairedHead reads it) pairedBy gives, for each side
  // headed by F (\equals is symmetric, so both sides are read), equatedPair(F, G) where the other
  // side is headed by a G that carries constructor{}() (symHas over the attribute table), and
  // equatedVar(F) where it is a variable; a side headed by a symbol without constructor{}() (a
  // function symbol among them), a \dv or a connective pairs nothing. The unit law
  // kk:t100-ctor-unit's convention adds, c(K, e()) = K, has a variable side, and so does a
  // declaration of another shape whose sentence is not read (unitEquates, as unitEquated reads it):
  // equatedVar(c) (unitPaired). t100 (2) (i)'s shape (unitVoid) adds no sentence and pairs nothing.
  rule pairedBy(At, \equals { _:KoreSort , _:KoreSort } ( A:KorePattern , B:KorePattern ))
    => pairedHead(At, A, B) |Set pairedHead(At, B, A)
  rule pairedBy(At, \implies { _:KoreSort } ( _:KorePattern , \equals { _:KoreSort , _:KoreSort } ( A:KorePattern , B:KorePattern ) ))
    => pairedHead(At, A, B) |Set pairedHead(At, B, A)
  rule pairedBy(At, \forall { _:KoreSort } ( _:KoreElemVar , P:KorePattern )) => pairedBy(At, P)
  rule [t493-paired-and]: pairedBy(At, \and { S:KoreSort } ( Ps:KorePatterns ))
    => pairedEqs(At, eqConjs(\and { S } ( Ps )))
    requires notBool oneConjOk(\and { S } ( Ps ))
  rule pairedBy(At, \and { S:KoreSort } ( Ps:KorePatterns )) => pairedBy(At, oneConj(\and { S } ( Ps )))
    requires oneConjOk(\and { S } ( Ps ))
  rule [t493-paired-premise-and]: pairedBy(At, \implies { _:KoreSort } ( _:KorePattern , \and { S:KoreSort } ( Ps:KorePatterns ) ))
    => pairedEqs(At, eqConjs(\and { S } ( Ps )))
  rule pairedBy(_, _) => .Set [owise]
  rule pairedEqs(At, ListItem(\equals { _:KoreSort , _:KoreSort } ( A:KorePattern , B:KorePattern )) L)
    => pairedHead(At, A, B) |Set pairedHead(At, B, A) |Set pairedEqs(At, L)
  rule pairedEqs(_, _) => .Set [owise]
  rule pairedHead(At, `kore'App`(F:KoreSymbolId, _:KoreSorts, _:KorePatterns), B:KorePattern) => pairedSide(At, F, B)
  rule [t493-paired-and-top]: pairedHead(At, \and { S:KoreSort } ( Ps:KorePatterns ), B:KorePattern) => pairedHead(At, andTop(\and { S } ( Ps )), B)
    requires andTop(\and { S } ( Ps )) =/=K \and { S } ( Ps )
  rule pairedHead(_, _, _) => .Set [owise]
  rule pairedSide(_, F:KoreSymbolId, _:KoreElemVar) => SetItem(equatedVar(F))
  rule pairedSide(_, F:KoreSymbolId, _:KoreSetVar) => SetItem(equatedVar(F))
  rule pairedSide(At, F:KoreSymbolId, `kore'App`(G:KoreSymbolId, _:KoreSorts, _:KorePatterns))
    => #if symHas(At, G, #token("constructor", "KoreId")) #then SetItem(equatedPair(F, G)) #else .Set #fi
  // The other side \and{S}(Q, \top{S}()) is Q (andTop, section "axiom kinds", READAND): kompile's
  // right side of an equation, which denotes what Q does.
  rule [readand-paired-side]: pairedSide(At, F:KoreSymbolId, \and { S:KoreSort } ( Ps:KorePatterns )) => pairedSide(At, F, andTop(\and { S } ( Ps )))
    requires andTop(\and { S } ( Ps )) =/=K \and { S } ( Ps )
  rule pairedSide(_, _, _) => .Set [owise]
  rule unitPaired(_, _, .List) => .Set
  rule unitPaired(Sy, At, ListItem(F:KoreSymbolId) L)
    => #if unitEquates(unitOf(Sy, At, F)) #then SetItem(equatedVar(F)) #else .Set #fi |Set unitPaired(Sy, At, L)
  rule unitPaired(Sy, At, ListItem(_) L) => unitPaired(Sy, At, L) [owise]
  // The pairs of t406 (5)'s conventions' laws, at a symbol convLawAt marks (CONVLAW): at c : S, S -> S
  // the associativity and commutativity laws equate two c-terms, equatedPair(c, c), which withholds
  // c's one way and parts c from no other constructor; the idempotency law equates a c-term with a
  // variable, equatedVar(c). At a declaration of t406 (5) (i)'s shape convLawAt marks nothing (no
  // law, Q29), so nothing is paired. At a declaration of another shape no form is stated and the point is
  // open, so the sentence is not read and may equate c's terms with any pattern of the sort:
  // equatedVar(c), as unitPaired gives at unitOther. Read only by stated-laws-only (the reading's
  // rules read these items), so the rule moves no decided default's answer.
  rule convPaired(_, _, .List) => .Set
  rule convPaired(Sy, At, ListItem(F:KoreSymbolId) L)
    => #if convLawAt(Sy, At, F) #then convPairOf(Sy:Map [ F ] orDefault F, At, F) #else .Set #fi |Set convPaired(Sy, At, L)
  rule convPaired(Sy, At, ListItem(_) L) => convPaired(Sy, At, L) [owise]
  rule [t396-conv-law-paired]: convPairOf(sym(.KoreSortVars, `kore'Sorts`(S:KoreSort, `kore'Sorts`(S, .KoreSorts)), S, _), At, F:KoreSymbolId)
    => #if lawAttr(At, F, #token("idem", "KoreId")) #then SetItem(equatedVar(F)) #else SetItem(equatedPair(F, F)) #fi
  rule convPairOf(_, _, F:KoreSymbolId) => SetItem(equatedVar(F)) [owise]
  // kk:t801-injective-function-symbol, parameter injective-function-symbol-meaning, default
  // injectivity-unless-equated (KCore rel53, k-rust-a8's ruling of 2026-11-29; the ticket
  // KK-T801-INJECTIVE-FUNCTION, which stood while the point had no registry row, is answered). The
  // reading's statement (before rule 5; DEEPREVIEW K024): injective{}() on a symbol that carries
  // function{}() "states the no confusion of the symbol with itself ..., except where a sentence of
  // the theory heads an equation with the symbol; there it states nothing beyond those sentences",
  // the criterion of kk:t493-injective-attribute-alone's injectivity-unless-equated (equatedOf, above, read through
  // the facts' first Set), and "it states no value at any argument" (so oneValueWhy reads no one
  // value from it). Its symbols: injective{}() and function{}(), no anywhere{}() (t493's row's), and
  // no hook but RANGEMAP.elementRng. r|-> (hook{}("RANGEMAP.elementRng")) is
  // kk:t469-rangemap-element-choice-writings's row rangemap-element-injective, whose default
  // injectivity-unless-equated is read by this rule too (below). The alternatives: injective-word
  // (mutation t801-injective-word-taken, the default until rel53: the edit drops the criterion's
  // operand), injective-gloss and unique-output; at r|->, injective-gloss
  // (t469-injective-attribute-injective-gloss-taken).
  // Rule 5 (k-rust-a8, 2026-12-09; Q23): the general criterion above is no longer read. A function's
  // equations give its values and never withhold injectivity (t801's statement since DEEPREVIEW
  // K024): where they contradict it the text has no model, as t801's own text f(a) = f(b) = a has
  // none under the default, and at the real sites they do not contradict it. KEVM's bool2Word (Bool to Int, equations bool2Word(true) = 1 and
  // bool2Word(false) = 0): Bool's elements are true and false (BOOL.Bool's domain), whose values
  // 1 and 0 differ, so applications at different arguments share no element. WASM's unwrapInt
  // (WrappedInt to Int, equation unwrap(wrap(A)) = A): WrappedInt's elements are wrap(i), wrap a
  // constructor, so different elements wrap different i, whose values i differ. The attribute's
  // injectivity holds in the model of the equations at both, so it is stated there. The rule's
  // label is kept; equatedSym(F) now marks only a unit cell or a law cell (rule 5's patterns (a)
  // and (c); equatedOf), where the convention's law equates F's terms at different arguments, so
  // injectivity is withheld there at a function too.
  // r|-> under rule 5 (k-rust-a8's ruling of 2026-12-11 on DEEPREVIEW Q11, lane T469R5): the
  // attribute states its fact, withheld only where the text's own sentences contradict it. The hook
  // convention's equations give r|->'s values at proper ranges (kk:t405-hook-attribute [ruling.kore]
  // (2)), and there r|-> is one way by what an element is (t469 (1): two proper ranges with
  // different bounds hold different keys, and different values make different maps); at an empty
  // or reversed range r|-> has no value under t469's default empty-range-no-value; elsewhere, at a
  // Range element that is no RangeMap:Range pair (kk:t761-library-constructor-sorts (5)), no
  // sentence gives its value. No sentence equates r|-> at different arguments, and r|-> is at none
  // of rule 5's patterns, so injective{}() states r|-> one way at every argument, a foreign element
  // included (native/controls/c5795-n3s4-t469-nonpair-range-element). The criterion before rule 5,
  // under which the hook's equations heading r|-> withheld the attribute there, is withdrawn. At
  // every other hooked symbol (_|->_ and SetItem, which K's text makes injective under every
  // reading, t801 reason (6)) the attribute states its fact as well, and the hook operand leaves it
  // unread: a fact left unread keeps a ticket or a split whose finals denote the end, never another
  // value, and whether reading it there moves an end is not measured.
  rule [t801-unless-equated-one-way]: injFunctionOneWay(Fu, At, F:KoreSymbolId)
    => symHas(At, F, #token("injective", "KoreId")) andBool fnAttr(At, F)
       andBool notBool symHas(At, F, #token("anywhere", "KoreId"))
       andBool (hookOf(At, F) ==String "" orBool hookOf(At, F) ==String "RANGEMAP.elementRng")
       andBool notBool equatedSym(F) in Fu
  //
  // kk:t397-functional-attribute-alone, parameter functional-attribute-meaning, default
  // functional-axiom. The reading's statement: functional{}() "states the pattern for all x there is
  // y with f(x) = y: the symbol has exactly one value at every argument, as though that sentence were
  // written". That pattern is the one-value fact of this section's head, so a symbol carrying
  // functional{}() with no written one-value sentence has its one value. The choice is the rule
  // [t397-functional-attribute-meaning] of oneValueWhy (above): where neither a written sentence,
  // t400's default (oneValueStated, below) nor injectiveOneValue gives the one value and the symbol
  // carries functional{}(), it answers noWhy, as uncoveredBy does at rule [t397-functional-uncovered]
  // (section 7). The alternative
  // stated-laws-only (mutation t397-stated-laws-only-taken: that rule answers
  // why(unsupported(ticketUnstated()))) states nothing, so the symbol's one value is unstated, as at
  // a symbol carrying no such attribute (oneValueWhy's third rule).
  //
  // kk:t400-ctor-functional, parameter constructor-term-value-count, default one-value. The point
  // is not an attribute's meaning but a reader's test over the written text ([ruling.kore] (3)):
  // the symbols it speaks of are those declared by a symbol sentence, not a hooked-symbol sentence
  // (nor an alias sentence), with a result sort other than SortK{}, whose attributes hold none of
  // function{}(), sortInjection{}(), anywhere{}(), macro{}(), macro-rec{}(), alias{}() and
  // alias-rec{}() (ctorSelected). The test reads the attributes in the form (3) writes them, N{}()
  // (symHas), but function, which it reads by its name in any form (fnAttr,
  // kk:t811-function-attribute-arguments's default by-name); alias{}() is written alias'Kywd'{}() in a KORE text, alias being a keyword of KORE
  // that no identifier spells (kore-syntax.k, KoreId; texts/t166-macro/kore.txt:2). It reads no
  // constructor{}(), no assoc, comm, idem or unit, and no sort parameter ((3)). Under one-value
  // each symbol it selects has, as a sentence, \exists Val. Val = c(K0, ..., Kn-1) at every
  // argument ((4)), the one-value fact of this section's head, written or not; where it is written
  // the theory adds nothing ((4)). The choice is the rule [t400-constructor-term-value-count] of
  // oneValueStated(W, Sy, At, F), W whether a one-value sentence of F is written: one value where
  // it is written or the test selects F. kore.k answered one value at a selected symbol only where
  // the sentence was written, else t493's or t397's default or unsupported:unstated-fact, before this
  // rule.
  // The alternative at-least-one (mutation t400-at-least-one-taken) states \ceil(c(K0, ..., Kn-1))
  // at each selected symbol and no upper bound, and reads a written one-value sentence of such a
  // symbol as its at-least part, its at-most part an erratum ((1), (4)): the rule's right side
  // becomes W andBool notBool ctorSelected(Sy, At, F), and someIn reads the selected symbol's
  // existence as it reads totalAtLeastOne's (below). Where the symbol also carries functional{}(),
  // t397's default still gives the one value (oneValueWhy's rules); injective{}() gives none under
  // t493's default (rule t493-unless-equated-no-value), so it does not.
  rule [t400-constructor-term-value-count]: oneValueStated(W:Bool, Sy, At, F:KoreSymbolId) => W orBool ctorSelected(Sy, At, F)
  // SYMHAS (cost only): ctorExcluded asks seven attribute lookups (fnAttr and six symHas), and most
  // symbols ctorSelected is asked of are hooked-symbol or alias sentences, where ctorDecl is false.
  // So ctorExcluded is reached by one rule per value of ctorDecl (ANDSC3's second form, the file's
  // header): false andBool X is false and true andBool X is X, whatever X's value.
  rule ctorSelected(Sy, At, F:KoreSymbolId) => ctorSelectedBy(ctorDecl(Sy:Map [ F ] orDefault F), At, F) requires F in_keys(Sy)
  rule ctorSelected(_, _, _) => false [owise]
  rule ctorSelectedBy(false, _, _) => false
  rule ctorSelectedBy(true, At, F:KoreSymbolId) => notBool ctorExcluded(At, F)
  rule ctorDecl(sym(_, _, R:KoreSort, false)) => R =/=K `kore'Sort'App`(#token("SortK", "KoreId"), .KoreSorts)
  rule ctorDecl(_) => false [owise]   // a hooked-symbol sentence, an alias sentence: t400 (3)'s test names the kind (held against KEYWORD-UNREAD, kore-validate.k "signature by name")
  rule ctorExcluded(At, F:KoreSymbolId)
    => fnAttr(At, F) orBool symHas(At, F, #token("sortInjection", "KoreId"))
       orBool symHas(At, F, #token("anywhere", "KoreId")) orBool macroAliasAttr(At, F)
  //
  // kk:t396-ctor-attribute-alone, parameter constructor-attribute-meaning, default
  // constructors-unless-equated (KCore rel53, k-rust-a8's ruling of 2026-11-29). The reading's
  // statement: constructor{}() marks the symbol as one of the constructors for its result sort, as
  // constructors-for-sort does ("no confusion with itself and with the sort's other symbols that
  // carry the attribute, and no junk", introduction-to-matching-logic.tex:1011-1027), except at
  // rule 5's named patterns: at a unit cell (a) or a law cell (c) "the attribute states neither c's
  // injectivity nor c apart from another constructor of its sort, and the sentences alone say which
  // of c's terms share an element with c's or another constructor's"; elsewhere, at a symbol that
  // heads a written equation too, both facts hold beside the sentences. The cells are equatedOf's
  // (above) equatedSym items, from unitEquated and convEquated, the same cells t493 reads (which
  // has pattern (b) besides). No confusion with
  // itself is the one-way fact of this section's head: a symbol that carries the attribute and
  // is no such cell is one way (ctorOneWay, rule t396-one-way). No confusion of two such
  // symbols is the apart fact (ctorApart, rule t396-apart), per symbol: c and d are apart only where
  // both carry the attribute and neither is such a cell. apartWhy asks it only of two
  // different symbols heading a left side and a term at one place of a match, which are of one
  // sort, and t396 states it within one result sort only (its reason (6)). At a symbol with unit{}()
  // the unit law (kk:t100-ctor-unit [ruling.kore] (2)) heads an equation with c (unitEquated), so
  // neither fact holds of c and the text keeps a model (t396 [ruling.kore] (4)); "no model under the
  // unit law" (below) then meets only written facts at c. So does each law kk:t406-ctor-algebraic-attribute
  // [ruling.kore] (5)'s conventions add at a symbol with assoc{}(), comm{}() or idem{}()
  // (convEquated, rule [t406-conv-law-equated]; k-rust-a8's ruling of 2026-12-04, CONVLAW): such a
  // constructor c is neither one way nor apart from another constructor d by the attribute, so a
  // match that rests on c against d is undecided, the unstated fact's, and no rule records a no
  // model of those laws against the facts. The readings part there: stated-laws-only reads the
  // associativity and commutativity laws as relating c to c only, so keeps c apart from d
  // (convPaired; native/controls/c4995-convlaw-assoc-ctor-apart-undecided and
  // c4996-convlaw-comm-ctor-apart-undecided, strict open on t396). No junk is read by no rule that
  // gives an end: what it decides beside t710's generated (a sort with no hook and no domain values,
  // no sort below it, and every constructor taking it, has no element; at such a sort a valued
  // non-generator written apart from every generator has no element) is only that the text has no
  // model, which is P3's. An uncovered application stays kk:t13-fn-no-equation's point.
  // The alternatives:
  //   - constructors-for-sort (mutation t396-constructors-for-sort-taken, the default until rel53):
  //     both facts at every symbol that carries the attribute, whatever sentences stand; the edit
  //     drops the cell operand (equatedSym) from both rules.
  //   - stated-laws-only (the pairwise criterion, t396 (4); mutation t396-stated-laws-only-taken):
  //     withholds c's one-way fact only where a sentence equates two c-terms or a c-term with a
  //     variable, and c apart from d only where one equates a c-term with a d-term or either's with
  //     a variable (the facts' equatedPair and equatedVar items, pairedBy, above); the edit reads
  //     those items in both rules in place of equatedSym. It parts from the default where a written
  //     equation equates constructor terms at a c that is no cell (the default states the facts, so
  //     no model), and at a law cell (convPaired, above); at c1753's function-side equation, rule 5
  //     makes the two agree.
  //   - no-confusion states what the default states but no junk. Without no junk there is no
  //     finiteness (kk:t710-ctor-terms-finite (5)), so its in-place edit makes both t710 rules give
  //     false, t710-generated-acyclic and t710-generated-no-base (the latter deleted by P3CUT2): exactly t710-one-step-taken's two
  //     edits, a duplicate of that mutant, so it has no mutation of its own (native/UNMUTATED.toml;
  //     since FINFOLLOW the edit is killed, at a sort with no hook, by native/controls/c2198). Since
  //     T396NJ the reading's edit also makes rule t396nj-default-nojunk-apart give no id set (it
  //     reads t396's no junk, which no-confusion does not state; stated-laws-only states none
  //     either), which no mutation of a reading reaches: that is
  //     t396nj-default-nojunk-apart-dropped's edit (c5325 open on t396 in strict mode).
  // Rule 5 (k-rust-a8, 2026-12-09; Q23): the left-side criterion of 2026-11-29 is withdrawn.
  // equatedSym(F) marks only a unit cell (pattern (a): the t100 repair withholds both facts there)
  // and a law cell (pattern (c): a t406 (5) law, or a unit of another shape; t396's DEFAULTS.toml
  // row lists [t406-conv-law-equated]), so a constructor heading a written equation keeps both facts: the
  // attribute states them, and the written equation holds beside them. The labels are kept.
  // A symbol that carries function{}() too states neither fact (k-rust-a8's ruling of 2026-12-15 on
  // the FNLHS review's F1): t396 keys its facts on the productions without the function attribute,
  // and such a symbol's application is a function's value, whose equalities are its equations' and
  // its facts' (t13, t400, t401 and t818 exclude it likewise). So c and b, b carrying both
  // attributes, are not apart by the attribute, and a match of c against b is the unstated fact's
  // (native/controls/c10883). Alternative: mutation t396-function-constructor-facts-taken.
  rule [t396-one-way]: ctorOneWay(Fu, At, F:KoreSymbolId)
    => symHas(At, F, #token("constructor", "KoreId")) andBool notBool fnAttr(At, F)
       andBool notBool equatedSym(F) in Fu
  rule [t396-apart]: ctorApart(Fu, At, F:KoreSymbolId, G:KoreSymbolId)
    => symHas(At, F, #token("constructor", "KoreId")) andBool symHas(At, G, #token("constructor", "KoreId"))
       andBool notBool (fnAttr(At, F) orBool fnAttr(At, G))
       andBool notBool equatedSym(F) in Fu andBool notBool equatedSym(G) in Fu
  // Overload family members (T396MEM; k-rust-a8, 2026-12-04, confirmed from KCore; t396 at ruling
  // hash 0e206cd402, t407 at b4ec9e452e). t396 reads constructor{}() as K's constructor sentence,
  // whose no confusion has two halves: a constructor is distinct from every other constructor of its
  // sort, and it is injective (13_rewrite_rules/README.md:105-110; kk:t228-ctor-distinct (2)-(3)).
  // Settled kk:t228-ctor-distinct (4) reads neither half beyond the productions that carry no
  // overload attribute, and kk:t407-overload-uncovered (3) repeats it: an overloaded production is a
  // restriction of another (user_manual.md:381-390), so at covered arguments both halves are false of
  // it. So neither fact of this section is stated of a member of an overload family, the least
  // member included, whether or not it carries constructor{}() and whatever it heads. Were the apart
  // fact stated of members, a family not closed under meets would have no model: Q(inj(i), inj(j))
  // is both L(i, inj(j)) and R(inj(i), j) by the restriction (t407's [default] reason), so L and R
  // share an element. A member's separation comes only from t407's pick (section 3b: rule
  // [t407-family-apart-uncovered] between two members, rule [t407-overload-equal-outside] against a
  // constructor outside every family); its one-way fact only from a written sentence, else from its
  // own injective{}() under kk:t493-injective-attribute-alone's row (injectiveOneWay, which since
  // rule 5 a member heading an overload axiom's left side keeps, failing it only at rule 5's named
  // patterns). t407's overload-equal states nothing
  // of P against itself, so it gives no one-way fact. Only the no confusion leaves: the at-least-one
  // value t400 reads from the attribute, and the no junk where a reading states it (members among
  // the generators), stay. valuedAt and the counting rules take no member test (a member that
  // carries constructor{}() is read there as any symbol that does). The member test is the one
  // kk:t401-inj-ctor-distinct [ruling.kore] (4) reads, the attribute's arguments only: F is an
  // argument F{}() of some axiom's symbol-overload{}() attribute (overloadNamed, section 16's
  // convFacts, in the facts' first Set). So only two non-members are
  // apart by t396. The readers of the two facts read them through ctorOneWayAt and ctorApartAt.
  rule [t396-members-left-out]: t396Reaches(Fu, F:KoreSymbolId) => notBool overloadNamed(F) in Fu
  rule ctorOneWayAt(Fu, At, F:KoreSymbolId) => t396Reaches(Fu, F) andBool ctorOneWay(Fu, At, F)
  rule ctorApartAt(Fu, At, F:KoreSymbolId, G:KoreSymbolId) => t396Reaches(Fu, F) andBool t396Reaches(Fu, G) andBool ctorApart(Fu, At, F, G)

  //
  // ---- decided facts beside written equations (TIEP3, 2026-12-10)
  //
  // The run decides "apart, so no match" or "one way, so the arguments decide" from a fact some
  // source states: a written sentence, kk:t396-ctor-attribute-alone's apart and one-way facts,
  // kk:t493-injective-attribute-alone's and kk:t801-injective-function-symbol's one-way facts,
  // kk:t401-inj-ctor-distinct's convention sentence, kk:t407-overload-uncovered's overload-equal,
  // t332's decided terms-only, t469's reading of RANGEMAP's element, the hook readings' value classes.
  // Each is a sentence of Th_R (written, or an attribute under its decided default), so it holds in
  // every model of Th_R. A written equation (or a written meet) may tie two heads the fact holds
  // apart: then Th_R has no model, and a value is vacuously sound there (OBLIGATIONS.md T3's
  // Consequence; DECISIONS.md, 2026-12-10, "P3 carve-out moved to now"); where it does not, the fact
  // is true. Either way the verdict the facts decide stands. Whether the equations contradict a
  // decided fact, so whether Th_R has a model, is P3, which kore.k does not compute. So kore.k reads
  // no tie, and withholds no such verdict at a pair or symbol a written equation might tie. The
  // controls that probe such ties keep their recorded ends and P3 records.
  //
  // The facts the run reads at a symbol (valuedAt; sameResult, a pair of one result sort).

  // A term of the symbol has a value at every argument (its one value; or total{}()'s at least
  // one, totalAtLeastOne); the argument sorts' carriers are not empty, so it has one somewhere.
  rule valuedAt(facts(Fu, Di, In, At, Sy), F:KoreSymbolId) => oneValueWhy(facts(Fu, Di, In, At, Sy), F) ==K noWhy orBool totalAtLeastOne(At, F)
  rule sameResult(Sy, D:KoreSymbolId, E:KoreSymbolId) => unitSameResult(Sy:Map [ D ] orDefault D, Sy:Map [ E ] orDefault E)
    requires D in_keys(Sy) andBool E in_keys(Sy)
  rule sameResult(_, _, _) => false [owise]
  rule unitSameResult(sym(_, _, R:KoreSort, _), sym(_, _, R2:KoreSort, _)) => R ==K R2
  rule unitSameResult(_, _) => false [owise]

  //
  // ---- finite hooked carriers and sorts with no finite term: P3 (P3CUT3, 2026-12-10)
  //
  // kk:t405-hook-attribute's D (settled) fixes the carrier of a sort hooked BOOL.Bool, with no sort
  // parameter, as exactly true and false ("no other element" is a sentence of the theory), and
  // kk:t810-mint-carrier the carrier of MInt{N} at a literal width as its 2^N machine integers.
  // kk:t710-ctor-terms-finite (default generated) with t396's no junk makes every element of a sort
  // with constructors the value of a finite term of its family's generators, and no carrier is empty
  // (introduction-to-matching-logic.tex:704-707). Each is a sentence of Th_R, so it holds in every
  // model. The facts the run reads beside them are sentences of Th_R too (a written sentence, or an
  // attribute under its decided default: t396's one-way and apart facts, t400's and t397's one value,
  // a written apart pair). Where those facts and a finite carrier, or a family with no finite term,
  // hold together in no model (the pigeonhole of a one-way valued constructor beside an apart one,
  // FINCARRIER; more pairwise apart valued symbols than the carrier holds, FINCOUNT; every generator
  // of a family taking the family, NOBASE and PARNOBASE), Th_R has no model and a value is vacuously
  // sound (OBLIGATIONS.md T3's Consequence); where they hold together, each verdict the run draws
  // from them is true in every model. Whether they hold together is P3, which kore.k does not compute
  // (a8's projections decision of 2026-12-09). The run never reads a finite carrier as a fact: the
  // matcher leaves a constructor term against a \dv of such a sort undecided (dvMatch, unnClassMatch:
  // a constructor's head has no hook value, hNoRead, so ticketDvMatch), and ==K, a key and a hook's
  // argument read it through the same match. So no step withholds a value where such a contradiction
  // might stand: a guard that did would withhold it only where Th_R may have no model. The readers
  // that conclude from S's full list of generators count a constructor whose declared result is a
  // sort variable at its instances (varCtor, section 4, VARFIX; njNoOther, section 5b), and a
  // sort-parametric overload member keeps its ticket (KDVARMEM, below). The controls that probe
  // these contradictions keep their recorded ends and P3 records (native/controls/c2185, c2194,
  // c2251, c4132, c4133, c5413, c5421, c5423); c5422, a text with a model, reaches its argued
  // finals {go}.
  //
  // Sort-parametric overload members (KDVARMEM, the interim soundness fix a8 asked for; KCore's
  // reading of t396 (14) of 2026-12-05). A generator of t396's default no junk at a sort S is a
  // symbol of result S carrying constructor{}(), or an overload member (an argument of a
  // symbol-overload{}() attribute, overloadNamed) of result S carrying neither function{}() nor
  // hook{}(), whatever else it carries (anywhere{}() included). A member with sort parameters, or
  // whose declared result is a sort variable, counts per instance: h{Q} is a generator at S at each
  // instance whose result sort is S, under the same condition. The cycle readers' member tests read
  // such a member as no generator anywhere: cycMemberOpen and cycSibNoMember through ctorSym, which
  // admits only a declaration without sort parameters (isPlainSym); cycMembersApart, cycOvlOthers and
  // ovlNjCtors through cycResIs, which compares the declared result, never an instance. Reading fewer
  // generators than there are over-confines the no junk: the cycle readers may read S clean and
  // refute a cycle such a member's term closes
  // (native/controls/c5512-kdvarmem-unmarked-param-member-ctor-cycle-conditioned: c4927's text with
  // its members given a sort parameter, measured {other} against c4927's conditioned list).
  // Until the readers read members at their instances, the text is refused wherever such a member
  // occurs (ovlMemberParametric; native/controls/c5510-kdvarmem-var-result-member-base-value, h{Q}() : Q
  // beside s(S) : S): a written no-junk sentence applying a member
  // counts against its family's cleanness (ovlNjBy, so no family is read clean through ovlNjCtors), and the run answers
  // unsupported:overload-member-parametric-unread first in modelOf (rule [t396-member-parametric-before-nomodel],
  // section 5; a8, 2026-12-05), before any step, so no cycle or apart reader gives a step's value
  // either. The gates above stay as the readers' own guards. A ticket is sound under every reading; the
  // scope is the texts with such a member, none in the corpus (measured over every DEF of
  // texts/, malformed/ and native/controls/ at 17a5877f5b). A member with function{}() or hook{}()
  // is no generator and refuses nothing. Alternative (MUTATIONS.toml
  // t396-member-parametric-unread-dropped): the predicate false, the readings before KDVARMEM.
  rule ticketOvlParam() => "unsupported:overload-member-parametric-unread"
  rule [t396-member-parametric-unread]: ovlMemberParametric(facts(Fu, _, _, At, Sy)) => ovlParIn(Fu, At, Sy, symIds(At))
  rule ovlParIn(_, _, _, .List) => false
  // Joined lazily, with no D in_keys(Sy) test (cost only, D2-04: asked of every declared symbol,
  // each test and each attribute read charged by the map's size): where D is no key of Sy,
  // ovlParDecl reads the default D, no sym(..), and is false, so the conjunction is false and the
  // value is the rest's, as the [owise] gave; every skipped operand (ovlParDecl, fnAttr, symHasNamed,
  // ovlParIn) is total, defined and terminating, so the lazy joins give the strict ones' value.
  rule ovlParIn(Fu, At, Sy, ListItem(D:KoreSymbolId) L)
    => (overloadNamed(D) in Fu andThenBool ovlParDecl(Sy:Map [ D ] orDefault D)
        andThenBool notBool fnAttr(At, D) andThenBool notBool hookForm(At, D))   // hook's form (ATTRFORM-2)
       orElseBool ovlParIn(Fu, At, Sy, L)
  rule ovlParIn(Fu, At, Sy, ListItem(_) L) => ovlParIn(Fu, At, Sy, L) [owise]
  // some sort parameter, or a sort variable as the declared result
  rule ovlParDecl(sym(Vs:KoreSortVars, _:KoreSorts, R:KoreSort, _:Bool)) => varCount(Vs) >Int 0 orBool finVarResult(sym(Vs, .KoreSorts, R, false))
  rule ovlParDecl(_) => false [owise]
  // The plain sorts (finPlainSort: no sort argument, no hook{}(), no hasDomainValues{}()) and the
  // symbols whose declared result is a sort variable (finVarResult), which section 5b's no-junk
  // readers and section 4's varCtor read.

  // Coupling (k-rust-a8, 2026-12-03 18:40, PINSTANCE; 20:05, CTORNJ). finPlainSort admits only a
  // sort with no sort argument, and every over-count consultation sits behind it: njNoOther in
  // njOnlyGens, and njInjAt only in njReadsAt, reached beside njOnlyGens. That is what lets
  // njNoOther and njInjAt compare a
  // symbol's declared result with S (cycResIs, finVarResult) rather than at the instance: an
  // instance of a declared result written with arguments, P{W}, is never argument-free, so no
  // such symbol is at S. If finPlainSort is ever widened to sorts with arguments, njNoOther
  // and njInjAt must compare at the instance in the same change, with a control and a
  // mutant. The instance-aware form of rule [ctorprem4-nojunk-omits-ctor-bears]
  // (labelled ctornj-nojunk-at-instance there) and its control c4383, kept by KRS (gaps/CTORNJ:
  // fix-uncommitted.diff, control-c4383.patch), go into that same change.
  rule finPlainSort(At, `kore'Sort'App`(N:KoreId, .KoreSorts)) => finPlainAt(At:Map [ N ] orDefault N) requires N in_keys(At)
  rule finPlainSort(_, _) => false [owise]
  rule finPlainAt(L:List) => finPlainAttrs(L)
  // An attribute entry that is no List answers as an absent name does, false (CASTSA;
  // finPlainAttrs(.List) is true). No text reaches it: the attribute map's writer invariant beside
  // idxIn.
  rule finPlainAt(_) => false [owise]
  rule finPlainAttrs(.List) => true
  // hook in hook's form (hookAttrForm; another form states nothing, ATTRFORM-2, lane HOOKFORM)
  rule finPlainAttrs(ListItem(A:KoreApp) L)
    => notBool (hookAttrForm(A) orBool dvAttr(A)) andBool finPlainAttrs(L)
  rule finPlainAttrs(ListItem(_) L) => finPlainAttrs(L) [owise]
  rule finVarResult(sym(_, _, _:KoreId, _)) => true
  rule finVarResult(_) => false [owise]
  //
  // kk:t464-total-attribute-alone, parameter total-attribute-meaning, default at-least-one. The
  // reading's statement: total{}() on a symbol that carries no function{}() "states that every
  // application of it has at least one value: axiom{R} \ceil{S, R}(f(X1:S1, ..., Xn:Sn)) at the
  // symbol's signature, as though written"; its consequence: "A reader may take f(x) to be defined
  // at every x (a \ceil of it is true), but not to be one value". So it gives existence and never
  // one value: totalAtLeastOne (rule t464-at-least-one) feeds someIn (below), which \ceil and an empty side read (ceilOf,
  // sameSets, section 7), and never oneValueWhy, which a match and two values compared read. With
  // function{}() the symbol is kk:t465-total-with-function's case (exactly one value), which this
  // rule does not read (uncovered gives its uncovered application the unnamed value, rule
  // [t465-total-with-function], section 7; KK-EQ-TOTAL-ATTR before T465). The alternative states-nothing
  // (mutation t464-states-nothing-taken: totalAtLeastOne false) leaves existence to one value alone.
  rule [t464-at-least-one]: totalAtLeastOne(At, F:KoreSymbolId) => symHas(At, F, #token("total", "KoreId")) andBool notBool fnAttr(At, F)
  // Existence of a term's value, which \ceil and \equals against the empty set ask: the head has at
  // least one value at every argument (totalAtLeastOne, or its one value as valuesIn asks it) and
  // every argument is not empty. Where no symbol of P passes totalAtLeastOne, someIn(Fa, P) is
  // valuesIn(Fa, P): the same walk, the same head Why (headValueWhy) and the same leaves.
  rule someIn(facts(Fu, Di, In, At, Sy), `kore'App`(F:KoreSymbolId, Ss:KoreSorts, Ps:KorePatterns))
    => someAt(Ss, totalAtLeastOne(At, F), facts(Fu, Di, In, At, Sy), F, Ps)   // at sort arguments: section 16
  rule someIn(Fa, P:KorePattern) => dvValuesWhy(Fa, P) [owise]
  rule someHead(true, Fa, _, Ps:KorePatterns) => someInAll(Fa, Ps)
  rule someHead(false, Fa, F:KoreSymbolId, Ps:KorePatterns) => worse(headValueWhy(Fa, F, Ps), someInAll(Fa, Ps))
  rule someInAll(_, .KorePatterns) => noWhy
  rule someInAll(Fa, `kore'Patterns`(P:KorePattern, Ps:KorePatterns)) => worse(someIn(Fa, P), someInAll(Fa, Ps))
  // The worse of oneWayWhy (oneValueWhy) over the symbols a pattern applies, in the order of a walk
  // of its applications: the symbol at the head, then its arguments from the left; a pattern that
  // is no application applies none, and its Why is noWhy. These replace oneWayAll and valuesWhy
  // over symsOf's Set of those symbols (kore.k before KK-POSTL6), which chose an element of the Set
  // and took the worse of its Why and the rest's. The Whys folded here are only oneWayWhy's (noWhy,
  // why(unsupported(ticketUnstated())), ranks 0, 3) or only oneValueWhy's (noWhy,
  // why(unsupported(ticketUnstated())), ranks 0, 3). worse is commutative on every
  // Why since unsupported:eq-silent, and on these, where every
  // rank holds one Why, it is the maximum by rank, associative and idempotent, with noWhy its unit
  // (it was so on these before too, when it kept its first argument on a tie of rank). So the old
  // folds gave one answer whatever element was chosen first, the maximum over the set of symbols;
  // and the walk gives the same maximum, over the same symbols (symsOf's: the head of an
  // application and, through symsOfAll, those of its arguments; nothing below another pattern), a
  // symbol the walk meets twice changing nothing. Since unsupported:guarded-fact valuesIn's head Why may also
  // be a key pair's (headValueWhy, section 12: the matcher's undecided answer, an
  // unsupported(..)); worse on those is still commutative, so the walk's order changes nothing.
  rule oneWayIn(Fa, `kore'App`(F:KoreSymbolId, Ss:KoreSorts, Ps:KorePatterns)) => worse(oneWayAt(Fa, F, Ss), oneWayInAll(Fa, Ps))
    requires notBool collPat(Fa, `kore'App`(F, Ss, Ps))
  // A collection pattern (section 12, "matching a collection pattern") is matched at every split of
  // the collection, one alternative each, so its unit and concatenation fix no occurrence's value
  // beyond the split's; an element pattern denotes a pair exactly where its arguments denote the
  // pair's key and value (kk:t34-collection-values [ruling.kore] (2)(c)). So the symbols on a path
  // to an occurrence are those of the element patterns' arguments.
  rule [t38-pairs-one-way]: oneWayIn(Fa, `kore'App`(F:KoreSymbolId, Ss:KoreSorts, Ps:KorePatterns))
    => oneWayEls(Fa, ppEls(patParts(cxSyOf(Fa), cxAtOf(Fa), `kore'App`(F, Ss, Ps))))
    requires collPat(Fa, `kore'App`(F, Ss, Ps))
  // A left side's conjunction holds symbols in its operands, each on a path to an occurrence: walked
  // as an application's arguments are (section 4, "a conjunction"; kk:t234-lhs-and-pred).
  rule oneWayIn(Fa, \and { _:KoreSort } ( Ps:KorePatterns )) => oneWayInAll(Fa, Ps)
  rule oneWayIn(_, _) => noWhy [owise]
  rule oneWayInAll(_, .KorePatterns) => noWhy
  rule oneWayInAll(Fa, `kore'Patterns`(P:KorePattern, Ps:KorePatterns)) => worse(oneWayIn(Fa, P), oneWayInAll(Fa, Ps))
  // The head's one value: its written sentence (oneValueWhy), else, at a collection concatenation,
  // the guarded fact of its hook (unsupported:guarded-fact, section 12: headValueWhy). valuesIn sees only
  // values the evaluation built, and relies on dec (section 12) as the single place that refuses
  // a concatenation whose operands share an item (key).
  rule valuesIn(Fa, `kore'App`(F:KoreSymbolId, Ss:KoreSorts, Ps:KorePatterns)) => worse(headValueAt(Fa, F, Ss, Ps), valuesInAll(Fa, Ps))
  // A conjunction is the meet of its conjuncts' sets (kk:t745-propositional-connectives-quantifiers
  // (2), (3)(a)), \top{S} the whole carrier. With one conjunct other than \top (oneConjOk, ACREAD) it
  // denotes that conjunct, one element where that one is. With two or more, the meet may be empty
  // (\and(1, 2): two distinct integers, kk:t405-hook-attribute [ruling.kore] (3)); with none it is
  // the carrier; and \top alone is the carrier. No fact read here makes either one element, so
  // neither is taken as one (EQPRIO3, Astra VEQPRIO2-06 and ENDKIND2-05, and EQPRIO2's side
  // finding: before, each fell to the owise rule's noWhy, and a ground KEQUAL sentence, the
  // closure's \forall X. X = C reader and the priority restriction read it as one element).
  rule valuesIn(Fa, \and { S:KoreSort } ( Ps:KorePatterns ))
    => #if oneConjOk(\and { S } ( Ps )) #then valuesIn(Fa, oneConj(\and { S } ( Ps ))) #else why(unsupported(ticketConnective())) #fi
  rule valuesIn(_, \top { _:KoreSort } ( )) => why(unsupported(ticketConnective()))
  rule valuesIn(Fa, P:KorePattern) => dvValuesWhy(Fa, P) [owise]   // a \dv's literal facts (section 11); any other: noWhy
  // A valuation's value read as a KItem (CASTST2, k-rust-a8's ruling of 2026-12-04): mergeSub passes
  // Th[V] on uncast. No text reaches this rule. V is a variable of keysAmong(patVars(P), Th2) and
  // mergeSub requires V in_keys(Th); Th is a matcher valuation (acc), whose every write at a key is
  // a KorePattern: match's variable rule, frameMatch, mergeSub's copy Th[V <- Th2[V]], and the .Map
  // seeds. An argument of another sort would mean that invariant broke, so it answers the invariant
  // ticket, not noWhy: noWhy states one value, the right-looking wrong value the ticket prevents.
  rule valuesIn(_, P) => why(unsupported(ticketOffSort())) requires notBool isKorePattern(P) [owise]
  rule valuesInAll(_, .KorePatterns) => noWhy
  rule valuesInAll(Fa, `kore'Patterns`(P:KorePattern, Ps:KorePatterns)) => worse(valuesIn(Fa, P), valuesInAll(Fa, Ps))
  rule termsValuesWhy(_, .List) => noWhy
  rule termsValuesWhy(Fa, ListItem(T:KorePattern) Ts) => worse(valuesIn(Fa, T), termsValuesWhy(Fa, Ts))
  rule termsValuesWhy(Fa, ListItem(_) Ts) => termsValuesWhy(Fa, Ts) [owise]
  rule symArity(Sy, F:KoreSymbolId) => arityOfSym(Sy:Map [ F ] orDefault F) requires F in_keys(Sy)
  rule symArity(_, _) => 0 [owise]
  rule arityOfSym(sym(_, As:KoreSorts, _, _)) => sortCount(As)
  rule arityOfSym(ali(_, As:KoreSorts, _)) => sortCount(As)
  // An entry that is no SymDecl answers 0, symArity's answer at an absent key (CASTS3, k-rust-a8's
  // ruling 1 of 2026-12-04; an Int carries no ticket). 0 is not invented: it is the head's existing
  // absent-key answer. No text reaches it: the symbol map's writer invariant beside readSentence;
  // so it gets no mutant.
  rule arityOfSym(_) => 0 [owise]

  // ================================================================ 18. the subsort relation closed; an injection apart from a constructor
  //
  // The relation. The subsort relation of a text is the set of pairs (A, B) for which some axiom of
  // the text carries the attribute subsort{A, B}(), closed under transitivity
  // (kk:t399-inj-coherence-convention [ruling] (3) and [ruling.kore] (4); kk:t401-inj-ctor-distinct
  // [ruling.kore] (4): "the written subsort axioms (the sentences with attribute subsort{S', S}()),
  // closed under transitivity"). Its key is the attribute, an attribute of a sentence the written
  // text carries, read here from every axiom of $MODULE's scope, stated or rewrite (subPairs). The
  // closure is computed once, with the context (convCtx, from groundChecked): the written pairs
  // give each sort the List of its written supersorts (supersOf), and each sort's cone above it is
  // walked once with a Set of the sorts seen (coneFrom, as section 15's reach walks aliases), so the
  // cost is the written pairs times the cones, not a fact per pair of pairs. Each pair A < B of the
  // closure is held as the item subBelow(A, B) of the facts' first Set, which rules read by `in`
  // only (no rule matches a Set pattern, FLOW.toml [spec]). A cycle of written pairs puts each of
  // its sorts below itself, which is what transitivity gives.
  //   Section 16's facts at sort arguments (one value, one way, the match and the value of an
  //   injection) read the written one-value sentence of the instance (injAt) and, since COREB, the
  //   conventions along this closure (injRelAt, injValAt; items oneInj and injValued, injItems).
  //
  // kk:t401-inj-ctor-distinct (1), read by the scope test of its [ruling.kore] (4) and stated as
  // the sentence of its (6), axiom{} \not{S}(\and{S}(c(X1, ..., Xn), inj{S',S}(Y0:S'))): at a
  // symbol c and a pair S' < S where
  //   - the closed relation gives S' < S and does not give S below or equal to S' (S' and S
  //     different, and no subBelow(S, S'));
  //   - c is declared by a symbol sentence, not a hooked-symbol sentence, with result sort S, and S
  //     is not SortK{} (t401Decl; c is also read with no sort parameter, its result then a sort
  //     and not a sort variable, so that it is S itself);
  //   - c's attributes hold none of function{}(), sortInjection{}(), anywhere{}(), macro{}(),
  //     macro-rec{}(), alias{}(), alias-rec{}() (ctorExcluded, kk:t400-ctor-functional's list,
  //     section 3), idem{}() and unit{}() (by name: kompile writes unit{}(e{}()), t401
  //     [ruling.kore] (5));
  //   - c is the argument c{}() of no symbol-overload{}() attribute of an axiom of the scope; the
  //     attribute's arguments are read and nothing else of the axiom (t401 [ruling.kore] (4)).
  // There no element is both among c(x) and inj{S',S}(v): the two heads are apart (apartAt, rule
  // t401-inj-ctor-apart), in either order of left side and term, where the text declares exactly
  // one sortInjection{}() symbol; where it declares several, which of them the convention is about
  // is unstated (kk:t841-several-sort-injections (4); rule t841-inj-ctor-apart-unstated, below), and
  // the pair asks apartWhy. The test reads the absence of
  // function{}() and not the presence of constructor{}(), so a symbol with assoc or comm stays in
  // scope (t401 [ruling.kore] (5)). Every other pair of heads asks apartWhy as before, so outside
  // the scope an injection against a symbol keeps unsupported:unstated-fact where no sentence states the
  // fact. kk:t401-inj-ctor-distinct (2), two injections into one sort, is read in section 16's
  // match (rule t401-inj-inj-apart, since COREB), by this closure and the commonBelow items below.
  rule convCtx(ectx(Fa, E, Q, U, Us, L), Hs) => keqCx(ectx(convFacts(Fa, Hs), E, Q, U, Us, L))
  // The KEQUAL sift (keqKeep, section 9) over the completed facts (ctxSens's note, section 7), at the
  // equation axioms and the equalities alike; Ex is the context's written equation axioms (cxEx).
  // The alternative, keqCx the identity and the sift back in ctxSens, is kore.k before ENDKIND2; no
  // mutation is written. Measured: nomodel(kk:t340-hook-eq-values) at native/controls/c7673, against [true].
  rule keqCx(ectx(facts(Fu, Di, In, At, Sy), E, Q, U, Us, L))
    => ectx(facts(Fu, Di, In, At, Sy), keqKeep(E, facts(Fu, Di, In, At, Sy), cxEx(ectx(facts(Fu, Di, In, At, Sy), E, Q, U, Us, L)), At, Sy),
            keqKeep(Q, facts(Fu, Di, In, At, Sy), cxEx(ectx(facts(Fu, Di, In, At, Sy), E, Q, U, Us, L)), At, Sy), U, Us, L)
  rule keqCx(Cx) => Cx [owise]
  rule convFacts(facts(Fu, Di, In, At, Sy), Hs)
    => convWith(facts(Fu, Di, In, At, Sy), theoryPairs(At), overloadsOf(Hs), injSymsIn(At, symIds(At)))
  // The written pairs Ps, their closure, and section 16's items read along it (injItems): the
  // text's one injection, and the pairs where it gives each element one element. injItems reads
  // whether the injection symbols are exactly one, which no order changes, so they are listed in
  // the text's order (symIds, section 2); the cones and meetings are each a |Set union over the
  // sorts with a written supersort, visited in the order of the written pairs (pairLows).
  // The written pairs themselves are kept in the attribute map under subPairsKey, a key no KORE name
  // is (as symOrderKey, section 2), so a fold over them visits a List
  // and no Facts gains an argument; where the key is absent no pair is known and no reader passes.

  // injSymsIn filters symIds by the same sortInjection name test as injSyms.
  // Share that list with injItems and retain injSymIn's result for rmInjSym.
  // This counts declarations even where injSym fails its signature test.
  rule convWith(facts(Fu, Di, In, At, Sy), Ps, Ov, Is)
    => facts(Fu |Set theoryClosure(At) |Set Ov |Set injItems(Sy, At, Is, Fu, Ps)
             |Set meetItems(supersOf(Ps, .Map), Ps) |Set belowItems(Ps) |Set t260Items(Sy, At, Ps)
             |Set schemaItems(supersOf(Ps, .Map), Ps), Di, In, At [ subPairsKey <- Ps ] [ injCountKey <- injSymOne(Is) ], Sy)

  // ---- schematic pairs: where a missing item is no answer (NAMING2, review V01)
  //
  // A written pair whose sorts hold a sort variable (sortVarsOf, section 1) is a schema: the axiom
  // stands for each instance at every sort for its variables, each axiom's variables quantified on
  // their own (DECISIONS F4, Q71). The closure above reads such a pair as written, as one pair of
  // two sorts, so it holds an item of an instance only where the instance is the written pair itself
  // (or two schemas are written with one name at one place, which their instances also meet), and
  // a missing subBelow or commonBelow item there is no fact. A reader that concludes from a missing
  // item asks subOpen first: subOpen(Fu, S) holds where a chain of the instance relation could end
  // at S through an instance of a schematic pair. Then, and only then, may the closure miss a sort
  // below S. Argument: take a chain X = X0 < X1 < .. < Xn = S of instances of written pairs, S a
  // sort with no variable. If every step is an instance of a ground pair, the step is that pair, so
  // the chain is one of written pairs, and the closure holds subBelow(X, S), and with any other such
  // chain from X to D, commonBelow(S, D) (meetItems at X, or at S where X is S). Otherwise take its
  // last step that is an instance of a schematic pair (L, U). Where U holds a variable, schemaOpen
  // is an item and subOpen holds everywhere. Where U is ground, the step ends at U itself, and the
  // steps after it are written ground pairs, so S is U or in U's cone of written pairs (coneList):
  // schemaAbove(S) is an item. So where subOpen(Fu, S) fails, every sort below S in the instance
  // relation is below it in the closure, and where it fails at A and at D, a sort below both is
  // commonBelow(A, D). A sort with a variable (a rule's own schema, read at every instance) is open.
  // The cost is conservative only: subOpen holds at a sort only above a schematic pair, and a reader
  // that asks it keeps its ticket there. The readers: injInjApart (rule t401-inj-inj-apart),
  // ctorOutside (rule t831-inj-ctor-common-lower) and ovlNoLower (rule t407-meet-none). Before
  // NAMING2 the closure's missing items were read as no pair, and two schemas whose instances meet,
  // written at different places of their axioms' lists, read as two sorts with no lower sort in
  // common (V01: P{X} < A on axiom{X,R} and P{X} < B on axiom{R,X}, inj{A,S}(f) against
  // inj{B,S}(g) read apart; c7754). Reading the instances themselves (R4-NAME-01-B) is queued.
  rule schemaItems(_:Map, .List) => .Set
  rule schemaItems(M:Map, ListItem(subPair(A:KoreSort, B:KoreSort)) L:List) => SetItem(schemaAny) |Set schemaUpAt(M, B) |Set schemaItems(M, L)
    requires sortVarsOf(A) =/=K .Set orBool sortVarsOf(B) =/=K .Set
  rule schemaItems(M:Map, ListItem(_) L:List) => schemaItems(M, L) [owise]
  rule schemaUpAt(_:Map, B:KoreSort) => SetItem(schemaOpen) requires sortVarsOf(B) =/=K .Set
  rule schemaUpAt(M:Map, B:KoreSort) => schemaAboves(ListItem(B) coneList(M, supersAt(M, B), SetItem(B))) [owise]
  rule schemaAboves(.List) => .Set
  rule schemaAboves(ListItem(S:KoreSort) L:List) => SetItem(schemaAbove(S)) |Set schemaAboves(L)
  rule schemaAboves(ListItem(_) L:List) => schemaAboves(L) [owise]
  rule subOpen(Fu:Set, S:KoreSort) => schemaOpen in Fu orBool schemaAbove(S) in Fu orBool sortVarsOf(S) =/=K .Set

  // ---- one reader of the relation up to instances (NAMING3, review R7A-02, R7A-03)
  //
  // subAsk(Fu, A, B): whether A is below B (strictly, as subBelow reads it) in the relation whose pairs
  // are the instances of the written pairs (DECISIONS F4, Q71), with three answers. subYes where the
  // closure holds subBelow(A, B): each step of its chain is a written pair, which holds at every
  // instance of its axiom's variables, so the chain holds at every replacement of the names it
  // writes, and at A, B themselves. subNo where it does not, and subOpen(Fu, B) fails, and A holds
  // no variable: by subOpen's argument above, every sort below the ground B in the instance relation
  // is below it in the closure, so the ground A is not. subMaybe otherwise: a schema may supply the
  // pair, and a missing item is no answer. subMay is "not subNo", the reading of a test that a
  // missing pair would otherwise fail. injCtorApart (rule t401-inj-ctor-apart, below) reads subNo.
  // The unit law's shape test (unitPlace, section 1, kk:t100-ctor-unit (2)) and the convention laws'
  // (unitArgFits, convAtOrBelow, kk:t406) run at every reading of a symbol's laws, so for cost they
  // read the written closure and conclude (i) only where no pair is a schema (schemaAny): coarser
  // than subNo, and as sound (measured: subMay at each of their places took c850 and c871 to twice
  // main's polls). Before NAMING3 these read a missing subBelow item as
  // no pair: a schematic reverse edge B < P{X} left B < P{B} out, and injCtorApart read the pair
  // P{B} < B as strict (R7A-02, c7842; its ground twin c7843 wrote B < P{B} and was read soundly);
  // T < U{X} left T < U{T} out, and the unit law's two places were read as one (R7A-03, c7844, c7845).
  // Without a schematic pair (schemaItems empty) and at ground sorts subAsk is the closure's own
  // answer, so no text without a schema reads otherwise.

  // Cost only: one rule per value of each test (ANDSC3's second form), the closure's item first, so
  // a pair the closure holds asks nothing more.
  rule subAsk(Fu:Set, A:KoreSort, B:KoreSort) => subAskBy(subBelow(A, B) in Fu, Fu, A, B)
  rule subAskBy(true, _, _, _) => subYes
  rule subAskBy(false, Fu:Set, A:KoreSort, B:KoreSort) => subAskOff(subOpen(Fu, B) orBool sortVarsOf(A) =/=K .Set)
  rule subAskOff(true) => subMaybe
  rule subAskOff(false) => subNo
  rule subMay(Fu:Set, A:KoreSort, B:KoreSort) => subAsk(Fu, A, B) =/=K subNo
  // Positive evidence beyond the literal closure. A single substitution
  // must match both endpoints of one pair (Q71). A failed search leaves
  // subMaybe unresolved, since a chain may pass through other instances.
  rule subKnown(Fu, Ps, A:KoreSort, B:KoreSort) => subKnownBy(subAsk(Fu, A, B), Ps, A, B)
  rule subKnownBy(subYes, _, _, _) => true
  rule subKnownBy(subNo, _, _, _) => false
  rule subKnownBy(subMaybe, Ps, A:KoreSort, B:KoreSort) => subInstance(Ps, `kore'Sorts`(A, `kore'Sorts`(B, .KoreSorts)))
  rule subInstance(.List, _) => false
  rule subInstance(ListItem(subPair(L:KoreSort, U:KoreSort)) Ps, Ss:KoreSorts)
    => (matchSorts(`kore'Sorts`(L, `kore'Sorts`(U, .KoreSorts)), Ss, .Map) =/=K noSortMatch) orElseBool subInstance(Ps, Ss)
  rule subInstance(ListItem(_) Ps, Ss:KoreSorts) => subInstance(Ps, Ss) [owise]
  // No injected generator (R8B-04, c8114). A missing upper endpoint
  // suffices only if every chain ending at S is visible. subNo at S,S
  // proves that too, since the negative branch requires a closed cone.
  rule subNone(Fu:Set, S:KoreSort) => notBool sortHasBelow(S) in Fu andBool subAsk(Fu, S, S) ==K subNo

  // ---- a cell below its collection (T260)
  //
  // A kompiled text with a cell collection writes the subsort pair of the instance's sort C into the
  // collection's sort Y (subsort{C, Y}()), Y a cell collection's sort and C its instance sort by
  // kk:t405-hook-attribute [ruling.kore] (5)'s reader's test (instanceSort, section 3, "errata"), and
  // writes both C and Y below SortKItem{} (kk:t260-cell-collection-subsort [ruling.kore]). With the
  // prelude's triangle at the chain C < Y < SortKItem{}, in the text's theory by
  // kk:t399-inj-coherence-convention, a cell's injection into KItem is the injection into KItem of the
  // collection inj{C, Y}(c). Which element of Y that collection is, is t260's open point (3), the
  // registry's parameter cell-below-its-collection, decided by KCore at the default
  // one-cell-collection: inj{C, Y}(c) is the collection of the one instance c, as the K text's cell
  // written where its collection stands is (t260 (1)).
  // Under one-cell-collection (rule t260-cell-below-its-collection) the subsort sentence and the
  // triangle hold, and the closure above keeps the pair as every written pair: subPairs reads every
  // subsort{A, B}() attribute, the cell's into its collection among them, so section 16's match of
  // inj{Y, KItem}(P) against inj{C, KItem}(v) is P's against inj{C, Y}(v) (matchOther, the triangle at
  // C < Y < KItem). The reading adds no fact here and no item, and the run goes on. What it states
  // beyond the triangle, that inj{C, Y}(c) is Y's element symbol at c, no rule here reads: where a run
  // turns on it, the match keeps its own answer. Under apart a cell's injection into KItem is the
  // injection into KItem of no collection, which the subsort sentence and the triangle at a chain
  // C < Y < SortKItem{} the text writes deny: the theory would have no model. That is P3's, which
  // kore.k does not decide (P3CUT2: the whole-text check that read it, and the mutation
  // t260-apart-taken that took that reading, are retired), so t260Items is the empty Set.
  rule [t260-cell-below-its-collection]: t260Items(_:Map, _:Map, _:List) => .Set

  // The sorts with a sort below them in the closed relation (section 12b's named injections, lane
  // KDCOLL4): each sort B of a written pair (A, B). A chain X < .. < B of the closure ends in a
  // written pair (Y, B), so these are all of them.
  // And the sorts with a sort above them (SINGLESB3): each sort A of
  // a written pair (A, B), every chain from A beginning with one.
  rule belowItems(.List) => .Set
  rule belowItems(ListItem(subPair(A:KoreSort, B:KoreSort)) L) => SetItem(sortHasBelow(B)) |Set SetItem(sortHasAbove(A)) |Set belowItems(L)
  rule belowItems(ListItem(_) L) => belowItems(L) [owise]

  // Two sorts with a sort at or below both in the closed relation (kk:t401-inj-ctor-distinct
  // [ruling.kore] (6)'s guard on (2)): for each sort X with a written supersort, every two sorts of X
  // and its cone (coneList, every sort reached from X upward) are commonBelow, X among them. A sort
  // with no written supersort is below no other, so it meets another only as itself.
  rule meetItems(M, Ps) => meetsAt(M, pairLows(Ps, .Set))
  rule meetsAt(_, .List) => .Set
  rule meetsAt(M, ListItem(X:KoreSort) L)
    => meetPairs(ListItem(X) coneList(M, supersAt(M, X), SetItem(X)), ListItem(X) coneList(M, supersAt(M, X), SetItem(X))) |Set meetsAt(M, L)
  rule meetsAt(M, ListItem(_) L) => meetsAt(M, L) [owise]
  rule coneList(_, .List, _) => .List
  rule coneList(M, ListItem(B:KoreSort) Ws, Sn) => coneList(M, Ws, Sn) requires B in Sn
  rule coneList(M, ListItem(B:KoreSort) Ws, Sn) => ListItem(B) coneList(M, Ws supersAt(M, B), Sn SetItem(B))
    requires notBool B in Sn
  rule coneList(M, ListItem(_) Ws, Sn) => coneList(M, Ws, Sn) [owise]
  rule meetPairs(.List, _) => .Set
  rule meetPairs(ListItem(B:KoreSort) L, All) => meetOne(B, All) |Set meetPairs(L, All)
  rule meetPairs(ListItem(_) L, All) => meetPairs(L, All) [owise]
  rule meetOne(_, .List) => .Set
  rule meetOne(B:KoreSort, ListItem(C:KoreSort) L) => SetItem(commonBelow(B, C)) |Set meetOne(B, L)
  rule meetOne(B:KoreSort, ListItem(_) L) => meetOne(B, L) [owise]

  // The written pairs: each attribute subsort{A, B}() of an axiom.
  rule heldAttrs(stated(_, _, As)) => As
  rule heldAttrs(heldRule(_, _, _, _, As)) => As
  rule subPairs(.List) => .List
  rule subPairs(ListItem(H:Held) L) => subPairsIn(heldAttrs(H)) subPairs(L)
  rule subPairs(ListItem(_) L) => subPairs(L) [owise]
  rule subPairsIn(.List) => .List
  rule subPairsIn(ListItem(`kore'App`(N:KoreSymbolId, `kore'Sorts`(A:KoreSort, `kore'Sorts`(B:KoreSort, .KoreSorts)), .KorePatterns)) L)
    => ListItem(subPair(A, B)) subPairsIn(L)
    requires N ==K #token("subsort", "KoreId")
  rule subPairsIn(ListItem(_) L) => subPairsIn(L) [owise]

  // Each sort's written supersorts; then each sort's cone, every sort reached from it upward.

  // The cones are visited in the order of the written pairs (KEYSORDER2: never the open order of
  // the map's keys_list): pairLows(Ps, .Set) lists each pair's lower sort A once, at its first
  // pair, and these are exactly the keys of supersOf(Ps, .Map) (each pair's A is a key of the map,
  // each key is some pair's A). The cones are a |Set union over them, the same for every order.
  rule pairLows(.List, _) => .List
  rule pairLows(ListItem(subPair(A:KoreSort, _:KoreSort)) L, Sn) => pairLows(L, Sn) requires A in Sn
  rule pairLows(ListItem(subPair(A:KoreSort, _:KoreSort)) L, Sn) => ListItem(A) pairLows(L, Sn SetItem(A)) requires notBool A in Sn
  rule pairLows(ListItem(_) L, Sn) => pairLows(L, Sn) [owise]
  rule supersOf(.List, M) => M
  rule supersOf(ListItem(subPair(A:KoreSort, B:KoreSort)) L, M) => supersOf(L, M:Map [ A <- ListItem(B) supersAt(M, A) ])
  rule supersOf(ListItem(_) L, M) => supersOf(L, M) [owise]
  rule supersAt(M, A:KoreSort) => {M:Map [ A ]}:>List requires A in_keys(M)
  rule supersAt(M, A:KoreSort) => .List requires notBool A in_keys(M)
  rule subClosure(M, Ps) => subCones(M, pairLows(Ps, .Set))
  rule subCones(_, .List) => .Set
  rule subCones(M, ListItem(A:KoreSort) L) => coneFrom(M, A, supersAt(M, A), .Set) |Set subCones(M, L)
  rule subCones(M, ListItem(_) L) => subCones(M, L) [owise]
  rule coneFrom(_, _, .List, _) => .Set
  rule coneFrom(M, A:KoreSort, ListItem(B:KoreSort) Ws, Sn) => coneFrom(M, A, Ws, Sn) requires B in Sn
  rule coneFrom(M, A:KoreSort, ListItem(B:KoreSort) Ws, Sn)
    => SetItem(subBelow(A, B)) |Set coneFrom(M, A, Ws supersAt(M, B), Sn SetItem(B))
    requires notBool B in Sn
  rule coneFrom(M, A:KoreSort, ListItem(_) Ws, Sn) => coneFrom(M, A, Ws, Sn) [owise]

  // The symbols an overload attribute names: each argument c{}() of a symbol-overload{}()
  // attribute of an axiom, the attribute in its declared form symbol-overload{}(app, app) alone
  // (ovlForm; D2-01, D2-05: another form names no member). An argument of any other form than c{}()
  // in that form never reaches here: the theory read answers unsupported:overload-arg-form-unread first
  // (ovlArgCheck, below).
  rule overloadsOf(.List) => .Set
  rule overloadsOf(ListItem(H:Held) L) => overloadsIn(heldAttrs(H)) |Set overloadsOf(L)
  rule overloadsOf(ListItem(_) L) => overloadsOf(L) [owise]
  rule overloadsIn(.List) => .Set
  rule overloadsIn(ListItem(`kore'App`(N:KoreSymbolId, Ss:KoreSorts, Ps:KorePatterns)) L) => overloadArgs(Ps) |Set overloadsIn(L)
    requires ovlForm(`kore'App`(N, Ss, Ps))
  rule overloadsIn(ListItem(_) L) => overloadsIn(L) [owise]
  rule overloadArgs(.KorePatterns) => .Set
  // t407 [ruling.kore] (2). Each attribute joins all its arguments in one family regardless
  // of the sentence's pattern. theoryIn has already excluded claims (Q72). Adjacent links
  // suffice for undirected reachability, including across attributes sharing a member.
  // Only ovlAxiom can establish a restriction (ovlPair).
  rule overloadArgs(`kore'Patterns`(`kore'App`(C:KoreSymbolId, .KoreSorts, .KorePatterns), Ps:KorePatterns))
    => SetItem(overloadNamed(C)) |Set overloadNext(C, Ps) |Set overloadArgs(Ps)
  rule overloadArgs(`kore'Patterns`(_:KorePattern, Ps:KorePatterns)) => overloadArgs(Ps) [owise]
  rule overloadNext(C:KoreSymbolId, `kore'Patterns`(`kore'App`(D:KoreSymbolId, .KoreSorts, .KorePatterns), _:KorePatterns)) => SetItem(ovlLink(C, D))
  rule overloadNext(_, _) => .Set [owise]
  // KDOVLARGS (k-rust-a8's ask of 2026-12-05: no attribute argument is passed over unread). The
  // member test (kk:t401-inj-ctor-distinct [ruling.kore] (4), which kk:t396-ctor-attribute-alone
  // [ruling.kore] (4) and kk:t407-overload-uncovered [ruling.kore] (2) read) takes a symbol's
  // membership from the arguments of a symbol-overload{}() attribute and from nothing else, so the
  // member set is exactly what those arguments name. overloadArgs reads one form of argument, C{}()
  // with no sort argument and no argument; the rule above passes every other form over. An argument
  // written otherwise (C{S}(), the application of a member at a sort argument, as at
  // native/controls/c5502-kdmemprobe-sorted-sibling-members-path-member-conditioned; or any other
  // pattern) may still name a member, and a reader that decides on the member set read without it
  // decides on a subset: at c5502 Qm and L were then no members, CYCSIB2's rule
  // [t831-sibling-no-member] parted their sort and the cycle reader refuted the fixed point, done({other}),
  // a value the text denies. So such an argument is not read as naming nothing: the theory read
  // answers unsupported:overload-arg-form-unread (ovlArgCheck, joined to the verdict's Check at read, as errataCheck
  // is at judge), checked over every axiom of $MODULE's scope as written, before any reader runs, so no
  // reader decides on a partial member set.
  // Reading C{S}() as the member C at the instance S is precision for later. The alternative, the
  // form passed over as before (mutation kdovlargs-arg-form-skipped, an edit of rule
  // [kdovlargs-arg-form-unread]), gives done({other}) at c5502, a value against its end, counted under
  // the waived-kill rule while c5502's expectation waiver stands (FLOW.toml).
  rule ticketOvlArgUnread() => "unsupported:overload-arg-form-unread"
  rule ovlArgCheck(.List) => pass
  rule ovlArgCheck(ListItem(axiom { _:KoreSortVars } _:KorePattern `kore'Attrs`(As:KoreAppList)) L) => ovlArgAttrs(attrList(As)) &&C ovlArgCheck(L)
  rule ovlArgCheck(ListItem(_) L) => ovlArgCheck(L) [owise]
  rule ovlArgAttrs(.List) => pass
  rule ovlArgAttrs(ListItem(`kore'App`(N:KoreSymbolId, Ss:KoreSorts, Ps:KorePatterns)) L) => ovlArgForms(Ps) &&C ovlArgAttrs(L)
    requires ovlForm(`kore'App`(N, Ss, Ps))
  rule ovlArgAttrs(ListItem(_) L) => ovlArgAttrs(L) [owise]
  rule ovlArgForms(.KorePatterns) => pass
  rule ovlArgForms(`kore'Patterns`(`kore'App`(_:KoreSymbolId, .KoreSorts, .KorePatterns), Ps:KorePatterns)) => ovlArgForms(Ps)
  rule [kdovlargs-arg-form-unread]: ovlArgForms(`kore'Patterns`(_:KorePattern, _:KorePatterns)) => partial(ticketOvlArgUnread()) [owise]

  // Two heads at one place of a match, each at its sort arguments: an injection at S', S against a
  // symbol t401's scope test selects at S' < S, either way round (injCtorApart), is apart by t401
  // (1) where the text declares exactly one sortInjection{}() symbol; so is one against an overload
  // family's member that the scope test leaves out, where t407's overload-equal is the pick
  // (injOvlApart, section 3b, OVLFIX2); any other pair asks apartWhy.
  // Which symbol t401's convention is about where the text declares two or more is unstated
  // (kk:t841-several-sort-injections [ruling] (4): K's account speaks of one injection, and no
  // sentence says which of several symbols that carry the attribute it is, whether the first
  // declared, the one a written subsort axiom names, or every one). So there the convention adds no
  // sentence at any of them, and the pair asks apartWhy too: a written apart sentence still decides
  // it, and where none is written the answer is the unstated fact's, unsupported:unstated-fact, which
  // kk:t423-unstated-fact-conditional-end's form answers (t841 [ruling] (8), [ruling.kore] (2); a8
  // 2026-12-02, INJAPART). Taking the apartness at every sortInjection{}() symbol is the mutation
  // t841-inj-ctor-apart-any-injection-taken. The count is injSymIn's (section 3b: one, someSym;
  // several, severalSyms), read only where injCtorApart holds, so no other pair walks the
  // declarations; it is a count, which no order of the declarations changes. noSym does not occur
  // there (injCtorApart reads a symbol that carries the attribute) and asks apartWhy.
  rule apartAt(Fa, F:KoreSymbolId, Fs:KoreSorts, G:KoreSymbolId, Gs:KoreSorts)
    => apartInjBy(Fa, F, G, injCtorApart(Fa, F, Fs, G, Gs) orBool injCtorApart(Fa, G, Gs, F, Fs)
                            orBool injOvlApart(Fa, F, Fs, G, Gs) orBool injOvlApart(Fa, G, Gs, F, Fs))
  rule apartInjBy(Fa, F:KoreSymbolId, G:KoreSymbolId, false) => apartWhy(Fa, F, G)
  rule apartInjBy(Fa, F:KoreSymbolId, G:KoreSymbolId, true)
    => apartInjSym(Fa, F, G, injSymIn(cxAtOf(Fa), symIds(cxAtOf(Fa))))
  rule [t401-inj-ctor-apart]: apartInjSym(_, _, _, someSym(_:KoreSymbolId)) => noWhy
  rule [t841-inj-ctor-apart-unstated]: apartInjSym(Fa, F:KoreSymbolId, G:KoreSymbolId, severalSyms) => apartWhy(Fa, F, G)
  rule apartInjSym(Fa, F:KoreSymbolId, G:KoreSymbolId, noSym) => apartWhy(Fa, F, G)
  // I an injection at S', S; C at no sort argument. S' < S strict is read up to instances (subAsk,
  // above): S' below S, and S not below S' at any instance (NAMING3, R7A-02; before it the absence of
  // the closure's subBelow(S, S') item, which a schematic reverse edge leaves out).
  rule injCtorApart(facts(Fu, _, _, At, Sy), I:KoreSymbolId, `kore'Sorts`(A:KoreSort, `kore'Sorts`(S:KoreSort, .KoreSorts)), C:KoreSymbolId, .KoreSorts)
    => injCtorStrict(injSym(Sy, At, I) andBool subBelow(A, S) in Fu andBool notBool (S ==K A orBool subBelow(S, A) in Fu)
       andBool t401Selected(Sy, At, Fu, C, S), Fu, S, A)
  rule injCtorApart(_, _, _, _, _) => false [owise]
  // The written test first; where it holds, the missing reverse item is read up to instances: subAsk
  // (Fu, S, S') is no exactly where that item is missing, subOpen fails at S' and S is ground (cost
  // only: one rule per value of the written test, ANDSC3's second form, so no other pair asks
  // subOpen).
  rule injCtorStrict(false, _, _, _) => false
  rule injCtorStrict(true, Fu:Set, S:KoreSort, A:KoreSort) => subAsk(Fu, S, A) ==K subNo
  // SYMHAS (cost only): t401Excluded asks nine attribute lookups (ctorExcluded's seven, idem and
  // unit), and t401Decl is false at every symbol whose declared result is not S, which is most of
  // the symbols the no-junk walks asked of through injCtorApart. So t401Excluded is
  // reached by one rule per value of t401Decl (ANDSC3's second form, the file's header): false
  // andBool X is false and true andBool X is X, whatever X's value.
  rule t401Selected(Sy, At, Fu, C:KoreSymbolId, S:KoreSort) => t401SelectedBy(t401Decl(Sy:Map [ C ] orDefault C, S), At, Fu, C)
    requires C in_keys(Sy)
  rule t401Selected(Sy, _, _, C:KoreSymbolId, _) => false requires notBool C in_keys(Sy)
  rule t401SelectedBy(false, _, _, _) => false
  rule t401SelectedBy(true, At, Fu, C:KoreSymbolId) => notBool t401Excluded(At, Fu, C)
  rule t401Decl(sym(.KoreSortVars, _, R:KoreSort, false), S:KoreSort) => R ==K S andBool S =/=K `kore'Sort'App`(#token("SortK", "KoreId"), .KoreSorts)
  rule t401Decl(_, _) => false [owise]   // a hooked-symbol or alias sentence, or a sort parameter: t401's test names the kind (held against KEYWORD-UNREAD)
  rule t401Excluded(At, Fu, C:KoreSymbolId)
    => ctorExcluded(At, C)
       orBool lawAttr(At, C, #token("idem", "KoreId")) orBool unitAttr(At, C)
       orBool overloadNamed(C) in Fu
endmodule
