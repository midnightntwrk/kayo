requires "kore-decls.k"

module KORE-NATIVE-MATCH
  imports KORE-NATIVE-DECLS

  // ---------------------------------------------------------------- 4. matching
  //
  // match(Fa, L, T): a left side L against a ground term T.
  //   matched(Th): every element of T is in L at the valuation Th (a Map from L's element
  //     variables to subterms of T);
  //   apart: no element of T is in L at any valuation;
  //   undecided(A): which holds rests on a fact the text does not write; A is the answer it leaves.
  // At a head f against g: apart if f and g are apart. Below a head f: apart if some argument is
  // apart and f is one way. A variable met twice at two subterms: the same subterm, matched if it
  // denotes one element; two subterms, apart if they are apart and every symbol from that head to
  // the two occurrences is one way (each symbol of the head's subpattern, which holds them).
  // A conjunction \and{S}(P1, P2), kompile's form of a left side's term reuse (go(z) => ok(z +Int z)
  // gives go(\and(z(), _Gen4))) and of #as: T is in it at a valuation exactly where T is in both
  // operands there (kk:t234-lhs-and-pred (2), (3)), each operand matched against T itself and the two
  // valuations merged on their shared variables (andDone, below). Another arity is not read (the
  // gate's walk: formTicket, section 10, unsupported:connective).
  // An unnamed value (section 7, unnamedValue): an application f(Vs) of a function symbol that a
  // value holds where no equation names its one element (kk:t14-total-no-equation's shape). A match
  // is where a verdict reads which element a term is, so this is the one place that decides whether
  // the run inspects an unnamed value: at two heads one of which is such an application, a written
  // apart fact still decides (apart), and otherwise the verdict rests on which element the value is.
  // That end is conditioned on it (kk:t423-unstated-fact-conditional-end's kind), whose ruled form is
  // t423's conditioned finals list. The matcher answers undecided(silentAnswer()), which claims
  // nothing, and section 5b builds the list from it (W1's cut and W2's predicate over the whole left
  // side, a variable met twice included; KEQUAL's and a map's or set's meet split), where its gates
  // pass. At an application of a hooked symbol whose hook states nothing at any application (a RAT
  // hook or RANGEMAP.elementRng at a foreign sort, hookSilentSym) the hook gate supplies no fact
  // since lane UNNAMED (owed-miss ledger (24): controls c10157, c11200 to c11203). Two applications
  // of one function symbol keep the verdict the facts give below the head (apart arguments under a
  // one-way fact, or the same term), and are otherwise inspected alike. No other verdict reads an
  // element: identity is the same term, and the one-value facts (valuesIn) state one element of
  // f(Vs) without naming it.

  // Several valuations (kk:t38-collection-patterns [ruling] and reason (2)): a left side may denote T
  // at more than one valuation, a collection pattern at each split of T's collection (section 12,
  // "matching a collection pattern"). matchedAll(Ths): every element of T is in L at each valuation
  // of Ths, a List of at least two Maps (one alternative each; two alternatives with one valuation
  // give one successor twice, which the seen set keeps once); one valuation is matched, none apart.
  // Only a collection pattern has alternatives (collPat, section 12), and a ground one's are each the
  // empty valuation (rule t38-cell-ground-pattern-value): at most one successor. Two ground values
  // have pairwise apart items, so each element pattern takes one item at most, and a match of two
  // ground terms never answers matchedAll.
  // Below a head the alternatives are accs(As), one acc for each, each read as an acc is (its own
  // valuation, flags and Why), and their verdicts joined (mAdd, mDone): the valuations of the
  // matched ones, the apart ones dropping out; where one is undecided, whether its valuation exists
  // rests on the fact it names, and so do T's successors, so the join is undecided, the worse Why.
  rule mAdd(mAcc(L, W), matched(Th)) => mAcc(addVal(L, Th), W)
  rule mAdd(mAcc(L, W), matchedAll(Ths)) => mAcc(addVals(L, Ths), W)
  rule mAdd(mAcc(L, W), apart) => mAcc(L, W)
  rule mAdd(mAcc(L, W), undecided(A:Answer)) => mAcc(L, worse(W, why(A)))
  rule addVal(L, Th) => L ListItem(Th)
  rule addVals(L, .List) => L
  rule addVals(L, ListItem(Th:Map) Ths) => addVals(addVal(L, Th), Ths)
  rule addVals(L, ListItem(_) Ths) => addVals(L, Ths) [owise]
  rule mDone(mAcc(_, why(A:Answer))) => undecided(A)
  rule mDone(mAcc(.List, noWhy)) => apart
  rule mDone(mAcc(ListItem(Th:Map), noWhy)) => matched(Th)
  rule mDone(mAcc(ListItem(A) ListItem(B) L, noWhy)) => matchedAll(ListItem(A) ListItem(B) L)
  rule mDone(_) => undecided(unsupported(ticketUnbuilt())) [owise]   // a valuation that is no Map: none is joined
  // The alternatives, flattened (an alternative of an alternative is one of the whole) and kept as
  // one acc where there is one.
  rule accsOf(L) => accsNorm(flatAccs(L))
  rule accsNorm(ListItem(A:Acc)) => A
  rule accsNorm(ListItem(A) ListItem(B) L) => accs(ListItem(A) ListItem(B) L)
  rule accsNorm(_) => acc(.Map, true, false, noWhy) [owise]   // no alternative: no valuation; none is built (at least two valuations)
  rule flatAccs(.List) => .List
  rule flatAccs(ListItem(accs(L1)) L) => flatAccs(L1) flatAccs(L)
  rule flatAccs(ListItem(A) L) => ListItem(A) flatAccs(L) [owise]
  rule addEach(_, _, .List, _) => .List
  rule addEach(Fa, A, ListItem(Th:Map) Ths, P:KorePattern) => ListItem(addMatch(Fa, A, matched(Th), P)) addEach(Fa, A, Ths, P)
  rule addEach(Fa, A, ListItem(_) Ths, P:KorePattern) => addEach(Fa, A, Ths, P) [owise]
  rule addAll(_, .List, _, _) => .List
  rule addAll(Fa, ListItem(A:Acc) As, M, P:KorePattern) => ListItem(addMatch(Fa, A, M, P)) addAll(Fa, As, M, P)
  rule addAll(Fa, ListItem(_) As, M, P:KorePattern) => addAll(Fa, As, M, P) [owise]

  rule match(_, `kore'ElemVar`(X:KoreId, S:KoreSort), T:KorePattern) => matched(`kore'ElemVar`(X, S) |-> T)
  rule match(Fa, `kore'App`(G:KoreSymbolId, Gs:KoreSorts, Gp:KorePatterns), `kore'App`(F:KoreSymbolId, Fs:KoreSorts, Ts:KorePatterns))
    => ovlSibling(Fa, `kore'App`(G, Gs, Gp), `kore'App`(F, Fs, Ts),
                  injWitness(Fa, G, Gs, Gp, `kore'App`(F, Fs, Ts), headsAt(unnamedSym(Fa, F), unnamedSym(Fa, G), apartAt(Fa, F, Fs, G, Gs))))
    requires F =/=K G andBool notBool unitOpen(Fa, `kore'App`(G, Gs, Gp)) andBool notBool ovlLinked(Fa, G, F) andBool notBool ovlLinked(Fa, F, G)
             andBool ovlCase(Fa, `kore'App`(G, Gs, Gp), `kore'App`(F, Fs, Ts)) ==K invOff
  // R8B-03 (c8113). At two total links j : A -> B and k : B -> A,
  // t399 gives j after k = inj{B,B}. The latter is injective and
  // idempotent by the triangle at B,B,B, hence the identity. So j(X)
  // against a value V has exactly the witness k(V). A subsort attribute
  // alone proves no totality. Require one-value sentences in both directions.
  rule injWitness(facts(Fu, _, _, At, _), I:KoreSymbolId, `kore'Sorts`(A:KoreSort, `kore'Sorts`(B:KoreSort, .KoreSorts)),
                  `kore'Patterns`(`kore'ElemVar`(X:KoreId, A), .KorePatterns), V:KorePattern, _)
    => matched(`kore'ElemVar`(X, A) |-> `kore'App`(I, `kore'Sorts`(B, `kore'Sorts`(A, .KoreSorts)), `kore'Patterns`(V, .KorePatterns)))
    requires oneInj(I) in Fu andBool subKnown(Fu, theoryPairs(At), A, B) andBool subKnown(Fu, theoryPairs(At), B, A)
       andBool instHeld(Fu, At, I, `kore'Sorts`(A, `kore'Sorts`(B, .KoreSorts)))
       andBool instHeld(Fu, At, I, `kore'Sorts`(B, `kore'Sorts`(A, .KoreSorts)))
  rule injWitness(_, _, _, _, _, M) => M [owise]
  // kk:t332-ovl-fun-lhs-int (section 3b, ovlInv): a pattern Q(V) of a constructor overloading a
  // function P against inj(n), P's equation invertible. Where P(i) = n has its one solution i, the
  // element inj(i) is the one Q takes to inj(n) (Q one way), under both of t332's readings: the
  // match is V's pattern against inj(i). The alternative owise-at-every-integer (the registry's
  // departing LLVM and Haskell columns, which never match Q's pattern at an injected integer) is
  // mutation t332-owise-at-every-integer-taken, this rule's right side apart.
  rule [t332-overload-preimage]: match(Fa, `kore'App`(G:KoreSymbolId, Gs:KoreSorts, Gp:KorePatterns), `kore'App`(F:KoreSymbolId, Fs:KoreSorts, Ts:KorePatterns))
    => ovlPreMatch(Fa, Gp, ovlCase(Fa, `kore'App`(G, Gs, Gp), `kore'App`(F, Fs, Ts)))
    requires F =/=K G andBool notBool unitOpen(Fa, `kore'App`(G, Gs, Gp)) andBool notBool ovlLinked(Fa, G, F) andBool notBool ovlLinked(Fa, F, G)
             andBool notBool (ovlCase(Fa, `kore'App`(G, Gs, Gp), `kore'App`(F, Fs, Ts)) ==K invOff)
             andBool isInvPre(ovlCase(Fa, `kore'App`(G, Gs, Gp), `kore'App`(F, Fs, Ts)))
  // Where c does not divide n no injected integer is taken to inj(n), and under the registry's
  // decided terms-only (row overloading-constructor-in-left-side; the no-junk sentence naming Q and
  // the injection alone, ovlGenIn) no other element of Q's sort is: apart. The alternative rest
  // (t332 [[reading]] rest: whether another element is taken is each interpretation's) is mutation
  // t332-rest-taken, this rule's right side the unstated fact's ticket.
  rule [t332-terms-only]: match(Fa, `kore'App`(G:KoreSymbolId, Gs:KoreSorts, Gp:KorePatterns), `kore'App`(F:KoreSymbolId, Fs:KoreSorts, Ts:KorePatterns))
    => apart
    requires F =/=K G andBool notBool unitOpen(Fa, `kore'App`(G, Gs, Gp)) andBool notBool ovlLinked(Fa, G, F) andBool notBool ovlLinked(Fa, F, G)
             andBool notBool (ovlCase(Fa, `kore'App`(G, Gs, Gp), `kore'App`(F, Fs, Ts)) ==K invOff)
             andBool notBool isInvPre(ovlCase(Fa, `kore'App`(G, Gs, Gp), `kore'App`(F, Fs, Ts)))
  // ovlCase(Fa, L, T): which of the two rules above reads L against T, else invOff. It is total and
  // its value one of the three constructors of InvCase, so the three rules at two heads apart are
  // told apart by two literals and their negations, as written (lane CRITPAIR-CHOICE): invOff (the
  // heads-apart rule), else invPre (t332-overload-preimage), else invNone (t332-terms-only).
  rule ovlCase(facts(Fu, Di, In, At, Sy), `kore'App`(G:KoreSymbolId, .KoreSorts, `kore'Patterns`(_:KorePattern, .KorePatterns)), T:KorePattern)
    => ovlCaseBy(facts(Fu, Di, In, At, Sy), ovlInvAt(At, G), T)
    requires ovlFnHead(G) in Di
  rule ovlCase(_, _, _) => invOff [owise]
  rule ovlCaseBy(facts(Fu, Di, In, At, Sy), invHit(Q:KoreSymbolId, I:KoreSymbolId, S1:KoreSort, S2:KoreSort, C:Int, B:Bool),
                 `kore'App`(F:KoreSymbolId, `kore'Sorts`(T1:KoreSort, `kore'Sorts`(T2:KoreSort, .KoreSorts)), `kore'Patterns`(\dv { S:KoreSort } ( L:KoreString ), .KorePatterns)))
    => ovlCaseN(facts(Fu, Di, In, At, Sy), invHit(Q, I, S1, S2, C, B), litOf(At, S, L))
    requires F ==K I andBool T1 ==K S1 andBool T2 ==K S2 andBool S ==K S1
  rule ovlCaseBy(_, _, _) => invOff [owise]
  rule ovlCaseN(Fa, invHit(Q:KoreSymbolId, I:KoreSymbolId, S1:KoreSort, S2:KoreSort, C:Int, _), dvLitInt(N:Int)) => invPre(I, S1, S2, N /Int C)
    requires N %Int C ==Int 0 andBool oneWayWhy(Fa, Q) ==K noWhy
  rule ovlCaseN(Fa, invHit(_, I:KoreSymbolId, S1:KoreSort, S2:KoreSort, C:Int, true), dvLitInt(N:Int)) => invNone
    requires N %Int C =/=Int 0 andBool oneWayAt(Fa, I, `kore'Sorts`(S1, `kore'Sorts`(S2, .KoreSorts))) ==K noWhy
  rule ovlCaseN(_, _, _) => invOff [owise]
  rule isInvPre(invPre(_, _, _, _)) => true
  rule isInvPre(_) => false [owise]
  rule ovlPreMatch(Fa, `kore'Patterns`(V:KorePattern, .KorePatterns), invPre(I:KoreSymbolId, S1:KoreSort, S2:KoreSort, K:Int))
    => match(Fa, V, `kore'App`(I, `kore'Sorts`(S1, `kore'Sorts`(S2, .KoreSorts)), `kore'Patterns`(intDv(S1, K), .KorePatterns)))
  rule ovlPreMatch(_, _, _) => undecided(unsupported(ticketUnbuilt())) [owise]   // not reached: the rule's guard
  // Two heads an overload axiom relates (section 3b): kk:t197-overload-ctor's decided default
  // overload-equal (registry row overload-covered-arguments), the restriction at covered arguments,
  // which both picks of kk:t407-overload-uncovered's meet-closed-family also hold. Where kore.txt:78's
  // form is written beside the overload axiom the restriction is still the written overload axiom, so
  // the written no-confusion is never read as false here (T197WRITTEN; section 3b). A Q-pattern
  // against a P-term: the P-term is the Q-term of its arguments, each covered one under its
  // injection, so the match is against that term. Its alternative distinct (the restriction
  // dropped: apart, t197-distinct-taken) is an edit of this rule; as-written's no model at a
  // written pair (t197-as-written-taken's meaning) is P3's (P3CUT2).
  rule [t197-overload-equal]: match(Fa, `kore'App`(G:KoreSymbolId, Gs:KoreSorts, Gp:KorePatterns), `kore'App`(F:KoreSymbolId, _:KoreSorts, Ts:KorePatterns))
    => ovlUpMatch(Fa, `kore'App`(G, Gs, Gp), G, ovlInjOf(Fa, G, F), ovlSorts(cxSyOf(Fa), F), ovlSorts(cxSyOf(Fa), G), Ts)
    requires F =/=K G andBool notBool unitOpen(Fa, `kore'App`(G, Gs, Gp)) andBool ovlLinked(Fa, G, F) andBool notBool ovlLinked(Fa, F, G)
  // A P-pattern against a Q-term: the Q-term is P's term where each covered position holds its
  // injection (ovlDown); otherwise the term may still be P's at arguments not written as the
  // injection, and is apart from it only under overload-equal at uncovered arguments (section 3b,
  // rule [t407-overload-equal-uncovered]).
  rule [t197-overload-equal-down]: match(Fa, `kore'App`(G:KoreSymbolId, Gs:KoreSorts, Gp:KorePatterns), `kore'App`(F:KoreSymbolId, _:KoreSorts, Ts:KorePatterns))
    => ovlDownMatch(Fa, `kore'App`(G, Gs, Gp), G, F, Ts, ovlDown(cxAtOf(Fa), ovlInjOf(Fa, F, G), ovlSorts(cxSyOf(Fa), G), ovlSorts(cxSyOf(Fa), F), Ts))
    requires F =/=K G andBool notBool unitOpen(Fa, `kore'App`(G, Gs, Gp)) andBool notBool ovlLinked(Fa, G, F) andBool ovlLinked(Fa, F, G)
  // An overload axiom each way between two symbols: no restriction is read.
  rule match(Fa, `kore'App`(G:KoreSymbolId, Gs:KoreSorts, Gp:KorePatterns), `kore'App`(F:KoreSymbolId, _:KoreSorts, _:KorePatterns))
    => undecided(unsupported(ticketOvlUncovered()))
    requires F =/=K G andBool notBool unitOpen(Fa, `kore'App`(G, Gs, Gp)) andBool ovlLinked(Fa, G, F) andBool ovlLinked(Fa, F, G)
  // ovlLinked(Fa, Q, P): an overload axiom of section 3b makes P a more specific overload of Q. The
  // four rules above read it at (G, F) and at (F, G), each pair of them told apart by a literal and
  // its negation, so exactly one applies at two heads whatever the facts hold.
  rule ovlLinked(facts(_, Di, _, _, _), Q:KoreSymbolId, P:KoreSymbolId) => ovlPair(Q, P) in Di
  // Two written restrictions through Q (kk:t407 (2), (7)). Lift the subject
  // F(ts) to Q, then read G's restriction there with its own injection.
  // At a syntactic preimage this gives exactly the G term, even where
  // (as at c4901) the family has no member at the meet. Otherwise the
  // ordinary uncovered test can prove separation in a closed family.
  // Under covered-only the question is still membership in the original
  // left side, so leave that question to W1 and W2. Require a unique Q
  // to keep the choice independent of declaration order.
  rule ovlSibling(facts(Fu, Di, In, At, Sy), `kore'App`(G:KoreSymbolId, .KoreSorts, Ps:KorePatterns),
                  `kore'App`(F:KoreSymbolId, .KoreSorts, Ts:KorePatterns), undecided(unsupported(T:String)))
    => ovlVia(facts(Fu, Di, In, At, Sy), `kore'App`(G, .KoreSorts, Ps), F, Ts,
              injSymOne(ovlParents(facts(Fu, Di, In, At, Sy), G, F, symIds(At))))
    requires T ==String ticketOvlUncovered() andBool ovlBoth(Di, G, F)
  rule ovlSibling(_, _, _, M) => M [owise]
  rule ovlParents(_, _, _, .List) => .List
  rule ovlParents(Fa, G:KoreSymbolId, F:KoreSymbolId, ListItem(Q:KoreSymbolId) L)
    => ListItem(Q) ovlParents(Fa, G, F, L)
    requires ovlLinked(Fa, Q, G) andBool ovlLinked(Fa, Q, F) andBool notBool ovlLinked(Fa, G, Q)
  rule ovlParents(Fa, G:KoreSymbolId, F:KoreSymbolId, ListItem(_) L) => ovlParents(Fa, G, F, L) [owise]
  rule ovlVia(Fa, L:KorePattern, F:KoreSymbolId, Ts:KorePatterns, someSym(Q:KoreSymbolId))
    => ovlLifted(Fa, L, F, Q, Ts, ovlInjOf(Fa, Q, F))
  rule ovlVia(_, _, _, _, _) => undecided(unsupported(ticketOvlUncovered())) [owise]
  rule ovlLifted(Fa, `kore'App`(G:KoreSymbolId, .KoreSorts, Ps:KorePatterns), F:KoreSymbolId, Q:KoreSymbolId, Ts:KorePatterns, someSym(I:KoreSymbolId))
    => ovlSiblingResult(Fa, G, match(Fa, `kore'App`(G, .KoreSorts, Ps),
         `kore'App`(Q, .KoreSorts, ovlUp(I, ovlSorts(cxSyOf(Fa), F), ovlSorts(cxSyOf(Fa), Q), Ts))))
  rule ovlLifted(_, _, _, _, _, _) => undecided(unsupported(ticketOvlUncovered())) [owise]
  // With several injection symbols, the lifted argument may have no one-value law
  // (t841 (2)-(4), c8402). As for an uncovered argument, leave membership in the
  // original left side to W1/W2. The split uses no valuation of the lifted arguments.
  rule ovlSiblingResult(Fa, G:KoreSymbolId, undecided(unsupported(T:String))) => undecided(unsupported(ticketUnstated()))
    requires (T ==String ticketOvlUncovered() orBool T ==String ticketInj()) andBool ovlFamOpen(Fa, G)
  rule ovlSiblingResult(_, _, M) => M [owise]
  rule cxAtOf(facts(_, _, _, At, _)) => At
  rule cxSyOf(facts(_, _, _, _, Sy)) => Sy
  rule ovlUpMatch(Fa, L:KorePattern, Q:KoreSymbolId, someSym(I:KoreSymbolId), PSs:KoreSorts, QSs:KoreSorts, Ts:KorePatterns)
    => match(Fa, L, `kore'App`(Q, .KoreSorts, ovlUp(I, PSs, QSs, Ts)))
  rule ovlUpMatch(_, _, _, noSym, _, _, _) => undecided(unsupported(ticketOvlUncovered()))
  // The pair's overload axioms write two or more injection symbols (ovlInjOf's note, section 3b).
  rule ovlUpMatch(_, _, _, severalSyms, _, _, _) => undecided(unsupported(ticketSeveralInj()))
  rule ovlDownMatch(Fa, L:KorePattern, P:KoreSymbolId, _:KoreSymbolId, _:KorePatterns, ovlArgsOf(Us:KorePatterns)) => match(Fa, L, `kore'App`(P, .KoreSorts, Us))
  rule ovlDownMatch(Fa, _, P:KoreSymbolId, Q:KoreSymbolId, Ts:KorePatterns, noOvlArgs) => ovlDownBy(Fa, P, Q, Ts, ovlInjOf(Fa, Q, P))
  // A covered position holds another injection's term than the one the overload axiom writes
  // (ovlDown's note, section 3b; kk:t841-several-sort-injections [ruling] (6)): whether the Q-term
  // is some P-term turns on t841's point (3), which no sentence states, so the verdict is the
  // missing fact's (kk:t423-unstated-fact-conditional-end), on which section 5b splits (control
  // c4136). Its alternative, the term read as P's of the stripped arguments, is mutation
  // t841-strip-any-injection-taken.
  rule [t841-other-injection-unstated]: ovlDownMatch(_, _, _, _, _, ovlOtherInj) => undecided(unsupported(ticketUnstated()))
  // The uncovered test reads the injected elements of P's argument sorts, written by the injection
  // the pair's overload axiom writes; where its axioms write several, the same ticket as
  // ovlUpMatch's.
  rule ovlDownBy(_, _, _, _, severalSyms) => undecided(unsupported(ticketSeveralInj()))
  rule ovlDownBy(Fa, P:KoreSymbolId, Q:KoreSymbolId, Ts:KorePatterns, M:MaybeSym)
    => ovlCoveredOnly(ovlUncoveredMatch(ovlMeetClosed(Fa, Q, P) andBool ovlUncoveredClean(Fa, Q) andBool ovlUncovered(Fa, M, ovlSorts(cxSyOf(Fa), P), ovlSorts(cxSyOf(Fa), Q), Ts)),
                      ovlMeetOpen(Fa, Q, P) andBool ovlUncovered(Fa, M, ovlSorts(cxSyOf(Fa), P), ovlSorts(cxSyOf(Fa), Q), Ts))
    requires M =/=K severalSyms
  rule match(Fa, `kore'App`(F:KoreSymbolId, Ss:KoreSorts, Ps:KorePatterns), `kore'App`(F, Ss, Ts:KorePatterns))   // one symbol at the same sorts
    => commOther(Fa, `kore'App`(F, Ss, Ps), Ts, sameHeadMatch(Fa, `kore'App`(F, Ss, Ps), Ts))
    requires notBool unitOpen(Fa, `kore'App`(F, Ss, Ps))
  rule sameHeadMatch(Fa, `kore'App`(F:KoreSymbolId, Ss:KoreSorts, Ps:KorePatterns), Ts:KorePatterns)
    => sameHead(unnamedSym(Fa, F), argsDone(Fa, `kore'App`(F, Ss, Ps), matchArgs(Fa, Ps, Ts, acc(.Map, false, false, noWhy))))
  rule sameHeadMatch(_, _, _) => undecided(unsupported(ticketUnbuilt())) [owise]   // the same-head rule passes an application: none reaches it
  // A settled comm law at the head (CONVLAW; kk:t406-ctor-algebraic-attribute [ruling.kore] (5), k-rust-a8's
  // ruling of 2026-12-14 on owed-miss ledger item (6)). Where the theory holds c(K1, K2) = c(K2, K1) at every
  // K1, K2, application is extended pointwise (introduction-to-matching-logic.tex:704-715), so c(T1, T2) and
  // c(T2, T1) denote one set in every model, whatever T1 and T2 denote (t406 (5): "f(x, y) and f(y, x) are one
  // set"). Every verdict of match is a claim about the set T denotes (matched(Th): every element of T is in L at
  // Th; apart: no element of T is in L at any valuation), so a verdict that holds of c(T2, T1) holds of
  // c(T1, T2):
  //   - where the written order gives no match (apart, or undecided: c is no one-way symbol at a law cell, so a
  //     failing argument under it is the missing fact's answer, apartBelow) and the other order matches, the
  //     match is that one, in every model (commPick; control c10915);
  //   - otherwise the written order's verdict stands: a non-match is decided only where the written order
  //     decides it, which is a claim about the same set; the other order is never needed to keep it.
  // matched(Th) does not say Th is the only valuation (oneBind's note below): the other order's valuation
  // binds L's variables below c to other subterms, and the step's oneBind reads them as below a symbol no
  // fact makes one way (c is a law cell), so a right side or requires that reads such a variable keeps the
  // missing fact's answer, as at the written order.
  // Elsewhere c(T1, T2) and c(T2, T1) need not be one set, and the other order is not tried (mutation
  // comm-match-law-unread, control c10917).
  // c's law is settled where c is a constructor-like head (ctorSym: no function{}(), no hook, no sort
  // parameter) declared c : S, S -> S carrying comm{}() (lawCommDecl, the shape t406 (5) writes the law at),
  // or where c is P of an overload axiom Q(I(K0), I(K1)) = P(K0, K1) (ovlLinked, read from the written
  // sentence by section 3b's ovlAxiom: positional, one injection symbol I, commInjOne) whose arguments are of
  // one sort (commTwoSame) and Q's law is settled: P(x, y) = Q(I(x), I(y)) = Q(I(y), I(x)) = P(y, x) at every
  // x, y (k-rust-a8's PRE-OVLLAW ruling: the overload axiom carries a law at a more general member to the
  // specific member's terms; controls c10608, c10609). The walk up the family keeps the members met (Seen),
  // so an overload cycle ends. Not read: assoc{}(), idem{}() and unit{}(), whose laws equate a term with a
  // rebracketing or with an argument, not with the same head's arguments swapped; a comm law written as an
  // axiom (writtenComm), which unitOpen sends to its own ticket where the pattern holds a variable.
  // The alternative, the written order alone (mutation comm-match-other-order-unread), answers the
  // conditioned list at c10915, c10608 and c10609 where the end is {fin}; the alternative that reads comm{}()
  // at the head only (mutation comm-match-family-law-unread) answers it at c10608 and c10609. Each list
  // denotes {fin} in every model, and every text that reaches commOther is Unjudged (LawOnConstructor).
  rule commOther(Fa, `kore'App`(F:KoreSymbolId, Ss:KoreSorts, Ps:KorePatterns), `kore'Patterns`(A:KorePattern, `kore'Patterns`(B:KorePattern, .KorePatterns)), M)
    => commPick(M, sameHeadMatch(Fa, `kore'App`(F, Ss, Ps), `kore'Patterns`(B, `kore'Patterns`(A, .KorePatterns))))
    requires (notBool commMatched(M) andBool A =/=K B) andThenBool commEquated(Fa, F)
  rule commOther(_, _, _, M) => M [owise]
  rule commMatched(matched(_)) => true
  rule commMatched(matchedAll(_)) => true
  rule commMatched(_) => false [owise]
  rule commPick(_, matched(Th)) => matched(Th)
  rule commPick(_, matchedAll(Ths)) => matchedAll(Ths)
  rule commPick(M, _) => M [owise]
  rule [comm-head-law]: commEquated(facts(Fu, Di, In, At, Sy), F:KoreSymbolId)
    => ctorSym(Sy, At, F) andThenBool commLawBy(facts(Fu, Di, In, At, Sy), F, SetItem(F))
  rule commLawBy(facts(Fu, Di, In, At, Sy), F:KoreSymbolId, Seen)
    => (lawAttr(At, F, #token("comm", "KoreId")) andBool lawCommDecl(Sy:Map [ F ] orDefault F))
       orElseBool (ovlMember(F) in Di andThenBool commTwoSame(ovlSorts(Sy, F))
                   andThenBool commUp(facts(Fu, Di, In, At, Sy), F, Seen, symIds(At)))
  rule commLawBy(_, _, _) => false [owise]
  rule commUp(_, _, _, .List) => false
  rule [comm-family-law]: commUp(Fa, P:KoreSymbolId, Seen, ListItem(Q:KoreSymbolId) L)
    => (notBool Q in Seen andThenBool ovlLinked(Fa, Q, P) andThenBool commInjOne(ovlInjOf(Fa, Q, P))
        andThenBool commLawBy(Fa, Q, Seen |Set SetItem(Q)))
       orElseBool commUp(Fa, P, Seen, L)
  rule commUp(Fa, P:KoreSymbolId, Seen, ListItem(_) L) => commUp(Fa, P, Seen, L) [owise]
  rule commTwoSame(`kore'Sorts`(S:KoreSort, `kore'Sorts`(S, .KoreSorts))) => true
  rule commTwoSame(_) => false [owise]
  rule commInjOne(someSym(_)) => true
  rule commInjOne(_) => false [owise]
  // A pattern headed by a symbol that carries a unit attribute, holding a variable: under the law
  // the match has valuations no syntactic match gives ("the unit law", section "axiom kinds").
  rule match(Fa, `kore'App`(G:KoreSymbolId, Gs:KoreSorts, Gp:KorePatterns), `kore'App`(_:KoreSymbolId, _:KoreSorts, _:KorePatterns))
    => undecided(unsupported(ticketUnitMatch()))
    requires unitOpen(Fa, `kore'App`(G, Gs, Gp))
  // A ground pattern c(P, e()) or c(e(), P) at a constructor c with unitLaw(e) (lane N4C5182). The
  // theory holds c(K, e()) = K and c(e(), K) = K at every K (kk:t100-ctor-unit [ruling.kore] (2),
  // settled, no reading). An application denotes the union of its values at the elements of its
  // arguments' sets (introduction-to-matching-logic.tex:704-715), so c(P, e()) denotes the union
  // over the elements k of P of c({k}, e()), each {k} by the law: P's set, in every model of the
  // text, whatever e's and P's sets are. So the pattern and P hold the same elements of T, and the
  // match is P's. Without this rule the step reads the law only on the terms it builds (evUnit,
  // section 7), never on a left side, which it does not evaluate: a left side's c(a, e()) against
  // the start's a met two heads, c's apartness from a withheld (equatedSym, the t100 repair under
  // kk:t396-ctor-attribute-alone's default constructors-unless-equated), and the verdict was the
  // unstated fact's, a conditioned list true in every model where the text decides {found}
  // (native/controls/c5182-lawprobe3-unit-ctor-rewrite-lhs-under-wrapper-step). Only where the
  // pattern is ground (a pattern holding a variable is unitOpen's, above, which this rule does not
  // reach) and T is no application of c, so a term the same-head rule reads as c's keeps that rule.
  // The same symbols as evUnit (ctorSym: no function, no hook; unitLaw, not unitOther's shape). The
  // law not read here is mutation t100-unit-law-pattern-unread.
  // READCOST: the pattern's walk (freeVars) is made only where the law drops an operand at a plain
  // head (andThenBool). The matcher tries this rule at every two-argument application it descends, so
  // a strict andBool walked the pattern at every level, n^2 for a pattern n deep (r14 review A,
  // OBS-1). The skipped operand, freeVars(..) ==K .Set, is defined at every pattern (kore-validate.k
  // section 1): freeVars is one unconditioned rule to freeVarsAt(varAt(P), P, B); varAt ends in an
  // owise rule; freeVarsAt has a rule for each of varAt's three values (isVar's two under the
  // complementary guards X in B and notBool X in B); subPatterns has one for each pattern production
  // of kore-syntax.k and gives a List of KorePatterns, by patList (a rule per KorePatterns shape);
  // freeVarsAll has one for .List and one for ListItem(P:KorePattern) L. The only host calls are
  // SetItem, |Set and in, total over Sets, and ==K is total. So the guard's value is the strict
  // conjunction's (ANDSC3 restated, kore-decls.k's header), and t100 (2) is read as before.
  rule [t100-unit-law-pattern]: match(facts(Fu, Di, In, At, Sy), `kore'App`(G:KoreSymbolId, Gs:KoreSorts, `kore'Patterns`(P1:KorePattern, `kore'Patterns`(P2:KorePattern, .KorePatterns))), T:KorePattern)
    => match(facts(Fu, Di, In, At, Sy), unitRest(unitOf(Sy, At, G), P1, P2), T)
    requires (unitDrops(unitOf(Sy, At, G), P1, P2) andBool ctorSym(Sy, At, G) andBool notBool headedBy(T, G))
             andThenBool freeVars(`kore'App`(G, Gs, `kore'Patterns`(P1, `kore'Patterns`(P2, .KorePatterns))), .Set) ==K .Set [priority(29)]
  rule unitDrops(unitLaw(E:KoreSymbolId), P1:KorePattern, P2:KorePattern)
    => P2 ==K `kore'App`(E, .KoreSorts, .KorePatterns) orBool P1 ==K `kore'App`(E, .KoreSorts, .KorePatterns)
  rule unitDrops(_, _, _) => false [owise]
  // The right unit law first, as unitVal reads it; otherwise P1 is e() (unitDrops), the left law.
  rule unitRest(unitLaw(E:KoreSymbolId), P1:KorePattern, P2:KorePattern) => P1
    requires P2 ==K `kore'App`(E, .KoreSorts, .KorePatterns)
  rule unitRest(_, _, P2:KorePattern) => P2 [owise]
  rule headedBy(`kore'App`(F:KoreSymbolId, _:KoreSorts, _:KorePatterns), G:KoreSymbolId) => F ==K G
  rule headedBy(_, _) => false [owise]
  // A conjunction: both operands against the same T, their valuations merged as an application's
  // arguments' are (mergeSub), and the verdict by andDone below.
  rule [t234-lhs-and-match]: match(Fa, \and { S:KoreSort } ( `kore'Patterns`(P1:KorePattern, `kore'Patterns`(P2:KorePattern, .KorePatterns)) ), T:KorePattern)
    => andDone(Fa, \and { S } ( `kore'Patterns`(P1, `kore'Patterns`(P2, .KorePatterns)) ),
               addMatch(Fa, addMatch(Fa, acc(.Map, false, false, noWhy), match(Fa, P1, T), P1), match(Fa, P2, T), P2))
  // \top (KDSIDE): it denotes the whole carrier of its sort (kk:t124-rule-lhs-top [ruling] and reason
  // (2): \top is \exists x. x, introduction-to-matching-logic.tex:679, 737-741), so every element of T
  // is in it, at every valuation, and it binds no variable. Under a symbol, c(\top) holds c(x) for
  // every x of the argument's sort (t124 (2), kk:t10-fn-innermost (2)); as a conjunction's operand,
  // \and(P, \top) is P. The matcher is the equations' too: an argument pattern \top holds every value.
  rule [t124-lhs-top-match]: match(_, \top { _:KoreSort } ( ), _:KorePattern) => matched(.Map)
  // A Map pattern holding a variable (section 12, "matching a collection pattern"): every split.
  rule [t38-collection-pattern-match]: match(Fa, P:KorePattern, T:KorePattern) => collMatch(Fa, P, T) requires collPat(Fa, P) [priority(30)]
  // Two collection values (HOOKEQC2): two ground terms of one library collection sort, each of its
  // unit, element and concatenation terms only, as a variable met twice binds (mergeSub's conflict) or
  // two values of one application are (twoValues). By kk:t34-collection-values [ruling.kore] (2)(c)
  // they are one collection exactly where they have the same items (for LIST.List in the same order;
  // for SET.Set and MAP.Map whatever the order), and otherwise have no element in common, whatever
  // facts the element symbol's own attributes state; read through (2)(b), their nesting and units
  // change nothing. So they are compared item by item, as the matcher compares a collection pattern of
  // no frame with a collection (collMatch: same length, each item against its own), never argument by
  // argument as two applications, which would ask a one-way fact of the concatenation, no one-way
  // symbol ((A B) C and A (B C) are one list). Ground, the pattern binds no variable, so no two
  // occurrences meet and collMatch's one-way Why is never read. P may be a rule's left side: the gate
  // reads a ground library collection there as a value (rule t34-ground-library-lhs-value, section 12,
  // lane COLLHIDE2), and this rule compares it with T. Not here: a cell collection's sort, whose ground
  // terms the rule above takes to collMatch (rule t38-cell-ground-pattern-value).
  rule [t34-collection-values-compared]: match(Fa, P:KorePattern, T:KorePattern) => collMatch(Fa, P, T) requires collValues(Fa, P, T) [priority(35)]
  // Two List terms with a LIST.make on one's concatenation spine and different numbers of items
  // (lane COLL; listCountApart, section 12): apart, binding nothing, whichever is written first.
  // Tried after the rules above (priority 36), which read the pairs they take item by item.
  rule [t34-held-list-count-apart]: match(Fa, P:KorePattern, T:KorePattern) => apart requires listCountApart(Fa, P, T) [priority(36)]
  // Two buffer terms (section 12 (e)): one element where their contents are one string (kk:t474-stringbuffer-modules (3)), read through their contents, not their spelling; tried before the rules above.
  rule [t474-buffer-match]: match(Fa, P:KorePattern, T:KorePattern) => bufSame(bufContent(Fa, P), bufContent(Fa, T)) requires bufHead(Fa, P) andBool bufHead(Fa, T) [priority(40)]
  // kk:t764-array-sort's pair under the registry's decided default rest (row array-value-identity;
  // k-rust-a8's ruling, 2026-11-30): at makeArray(2, 0) and makeArray(2, 0) [ 0 <- 0 ], which are
  // arr(.List, 2, 0) and arr(ListItem(0), 2, 0) (domains.md:168, 174, 177), K's text does not choose
  // between its prose, under which they are one map, and arr's constructor sentences, under which
  // they are two elements (t764 [[reading]] rest). So the instance of arr's no-confusion axiom at that
  // pair, which the kompiled text writes as at every constructor and which would make them apart, is
  // held open there, and only there (t764 [ruling.kore] (2), (3)): in each interpretation they are
  // one element or two. The matcher does not take them apart, and has no sentence that makes them
  // one: undecided, as at a value no sentence names (silentAnswer). ==K at two arguments holding
  // them at one place stays applied, the unnamed application of a symbol whose one value is stated (keqArgs,
  // section 11; t764Held). The class around the pair (one length, one default, one value at every
  // index below the length) is not read: t764's rest names the pair alone, and the class's
  // identification, maps, leaves ARRAY's sentences no model (t764 [ruling.kore] (4)).
  // rest's clause that a sentence of the user's text telling the two apart makes them two is not
  // read: the pair is held open whatever the user's sentences say of it. Where such a sentence
  // stands, the answer is undecided and ==K stays applied, which is weaker than two, not wrong.
  // representations, the no-confusion instance kept at the pair, is mutation
  // t764-representations-taken (the condition disabled, so the same-head rule takes them apart); maps
  // has no model in every text importing ARRAY, not at the pair, and is no edit of this rule: it is
  // the mutation t764-maps-taken of rule t764-rest-keeps-models (below, the whole-text check).
  rule [t764-rest-pair-open]: match(Fa, P:KorePattern, T:KorePattern) => undecided(silentAnswer()) requires t764Pair(Fa, P, T) [priority(45)]
  // Two range map elements at proper Int ranges (lane T469APART). R1 r|-> V1 at [I1, J1), I1 < J1,
  // is the range map binding each key of [I1, J1) to V1 (kk:t469-rangemap-element-choice-writings
  // (1); the hook gives r|-> that operation, one element, kk:t405-hook-attribute [ruling.kore] (2)),
  // and a range map binds keys, each to one value (kk:t467-rangemap-inclusion (2)). A proper range
  // holds a key, so its key set fixes both bounds: two such elements are one range map exactly where
  // their bounds are one and their values one element. So r|-> is one way at proper Int ranges, by
  // what an element is and not by its attribute: this fact is one of the hook convention's
  // equations, under every reading of t469's point injective-attribute (the registry's default
  // injectivity-unless-equated, under rule 5, and injective-word add it at every argument, read by
  // [t801-unless-equated-one-way], section 3; injective-gloss adds nothing). The rule reads it where both terms are ground applications of one symbol
  // hooked RANGEMAP.elementRng at t405 [ruling.kore] (2)'s signature (c1Sym), each read by RMGUARD's
  // reader (rmShown, section 12) as exactly one proper-range item: an argument pair apart makes the
  // two apart ([t469-element-apart-argument]); otherwise the verdict is the same-head rule's
  // (argsDone). Anywhere else (a variable, a bound no Int literal, an empty or reversed range, an
  // operand no range term) the same-head rule answers as before, where r|->'s one-way fact is
  // oneWayWhy's: no attribute reading enters the guard, so the rule holds without injective{}().
  rule [t469-element-proper-range-one-way]: match(Fa, P:KorePattern, T:KorePattern) => rmElemMatch(Fa, P, rmElemArgs(Fa, P, T)) requires rmElemPair(Fa, P, T) [priority(42)]
  // RANGEMAP.choice at a range map binding two or more keys, compared with a term (lane CHOICEKEYS;
  // kk:t716-rangemap-choice-which-key, under its decided default rest and t469's choice-key; section
  // 12 (d), rmChMatch): the unnamed application ch(M) denotes, in each interpretation, one of the keys
  // M binds (t716 (2), (7)), so it is apart from every term that is no key M binds, and two of them,
  // at maps M1 and M2, are apart where no key is bound by both, and one element where M1 and M2 are
  // one range map (t716 (3)). Where neither holds the verdict rests on which key the interpretation
  // chooses (undecided, silentAnswer, as at any unnamed value). Taken before the rules above it reads
  // the map from ch(M)'s own argument, a range map term the evaluation wrote (rmShown), and the other
  // side as an Int key (rmKey); any other pair is left to them.
  rule [t716-choice-keys-match]: match(Fa, P:KorePattern, T:KorePattern) => rmChMatch(Fa, rmChSide(Fa, P), rmChSide(Fa, T))
    requires rmChPair(Fa, P, T) andBool notBool rmElemPair(Fa, P, T) [priority(42)]
  // The two rules of priority 42 are apart by their operands' heads: [t469-element-proper-range-one-way]
  // reads two applications of one symbol hooked RANGEMAP.elementRng, [t716-choice-keys-match] a pair
  // with an operand headed by a symbol hooked RANGEMAP.choice (rmChHead), and one symbol has one hook.
  // The second guard's notBool rmElemPair states that, so the pair is refuted as written; it removes
  // no pair rmChPair admits.
  // Two ground range map terms of different heads among RANGEMAP's unit, element and concatenation
  // (lane COLL, ledger (30): [0, 1) r|-> 1 against .RangeMap, met at a variable bound twice, answered
  // unsupported:unstated-fact). Each term is read by RMGUARD's reader (rmShown, section 12): where both
  // read as items (decItems: proper Int ranges, pairwise disjoint, each value one element), each
  // term is one range map, the one binding exactly the keys of its items' ranges
  // (kk:t469-rangemap-element-choice-writings (1); .RangeMap binds none; a concatenation of disjoint
  // maps binds the keys of both, kk:t355-rangemap-off-domain), and a range map binds keys, each to one
  // value (kk:t467-rangemap-inclusion (2)). So the number of keys each binds is rmKeyCount of its
  // items, a fact of the value and not of the writing (t467: the ranges as written do not count),
  // and two range maps binding different numbers of keys bind different key sets: they are two
  // elements in every model, apart. Equal counts leave the pair to the rules below, as before.
  // The rule is apart from the two above: [t469-element-proper-range-one-way] reads two applications
  // of one head, this one two of different heads; [t716-choice-keys-match] reads a RANGEMAP.choice
  // head, which is none of the three.
  rule [t467-range-maps-key-count-apart]: match(Fa, P:KorePattern, T:KorePattern) => apart requires rmCountApart(Fa, P, T) [priority(42)]
  // SET.choice and MAP.choice at a collection of two or more members (keys), compared with a ground
  // term Q (N3S6, 2026-12-11; the SET and MAP analogue of [t716-choice-keys-match]). The run holds
  // such a choice as the unnamed application ch(C) (rule [t451-choice-unnamed-member], section 12b),
  // C the collection as it stands. What the hook states of it, and kore.k reads here: choice of a set
  // (map) is a member (key) of it, "an arbitrarily chosen element", "the same for the same set"
  // (domains.md:799-801, 388-390; kk:t451-collection-member-order (1)), and every reading of t451
  // states that at two or more members it is exactly one of them, the same at every occurrence,
  // naming none under the decided default value-order (t451 (2), (4)). So in every model ch(C) is one
  // of C's members (chMembers: the items of C's term, read by its unit, element and concatenation
  // hooks at c1Sym's signature, as dec read them to give ch(C)):
  //   - where Q is apart from every member, Q and ch(C) share no element (rule
  //     [t451-choice-non-member-apart]);
  //   - where Q is one of them (the members pairwise apart, as dec decided before it gave ch(C)), Q
  //     is ch(C)'s element in the models whose choice is that member and in no other, and the text
  //     names none: the verdict rests on which member the interpretation chooses, t451's open point
  //     under its decided default, as at any unnamed value (undecided, silentAnswer; rule
  //     [t451-choice-member-open]). Section 5b reads it as it reads that one (native/controls/
  //     c5770-n1c-t451-choice-inspected: t(inj 9) => u at t(ch({9, 10})), the conditioned pair).
  // This is no fact of a hook kore.k leaves unread ([t423-condnf-read]'s ground): the hook's whole
  // statement at C, a member and which one unnamed, is what both cases read, and supplying ch's apart
  // facts changes neither, since neither reads ch's head against Q's. Taken only where every member
  // is matched with the empty valuation or apart from Q (chDecided); elsewhere the heads rules answer
  // as before (an unnamed value's ticket). A choice against a choice is left to them too.
  // Alternative (MUTATIONS.toml t451-choice-member-apart-taken): ch(C) read apart from every
  // member, as if the unnamed application were a value of its own.
  rule chHead(facts(_, _, _, At, Sy), `kore'App`(F:KoreSymbolId, .KoreSorts, `kore'Patterns`(_:KorePattern, .KorePatterns)))
    => chHookAt(choiceOp(hookOf(At, F)), Sy, At, F)
  rule chHead(_, _) => false [owise]
  rule chHookAt(true, Sy, At, F:KoreSymbolId) => c1Sym(Sy, At, F)
  rule chHookAt(false, _, _, _) => false
  rule chMembers(Fa, `kore'App`(F:KoreSymbolId, _:KoreSorts, `kore'Patterns`(C:KorePattern, .KorePatterns)))
    => chMembersOf(collItems(Fa, choiceKind(hookOf(cxAtOf(Fa), F)), C))
  rule chMembers(_, _) => .List [owise]
  rule chMembersOf(itemsOk(L)) => L requires size(L) >=Int 2
  rule chMembersOf(_) => .List [owise]
  // Read by rule dispatch, one step at a time (andBool reads both its operands), so a pair with no
  // choice head costs the two head tests alone.
  rule chPair(Fa, P:KorePattern, T:KorePattern) => chPairBy(chHead(Fa, P), chHead(Fa, T), Fa, P, T)
  rule chPairBy(false, true, Fa, P:KorePattern, T:KorePattern) => chPairAt(Fa, T, P)
  rule chPairBy(true, false, Fa, P:KorePattern, T:KorePattern) => chPairAt(Fa, P, T)
  rule chPairBy(_, _, _, _, _) => false [owise]   // no choice head, or a choice against a choice
  rule chPairAt(Fa, A:KorePattern, Q:KorePattern) => chPairGround(freeVars(Q, .Set) ==K .Set, Fa, A, Q)
  rule chPairGround(true, Fa, A:KorePattern, Q:KorePattern) => chPairMembers(Fa, chMembers(Fa, A), Q)
  rule chPairGround(false, _, _, _) => false
  rule chPairMembers(Fa, Ms, Q:KorePattern) => chDecided(Fa, Ms, Q) requires size(Ms) >=Int 2
  rule chPairMembers(_, _, _) => false [owise]
  rule chDecided(_, .List, _) => true
  rule chDecided(Fa, ListItem(M:KorePattern) L, Q:KorePattern) => chDecidedBy(chDec(match(Fa, M, Q)), Fa, L, Q)
  rule chDecided(_, _, _) => false [owise]   // collItems' items are patterns: none reaches it
  rule chDecidedBy(true, Fa, L, Q:KorePattern) => chDecided(Fa, L, Q)
  rule chDecidedBy(false, _, _, _) => false
  rule chDec(matched(Th:Map)) => Th ==K .Map
  rule chDec(apart) => true
  rule chDec(_) => false [owise]
  rule chHits(_, .List, _) => 0
  rule chHits(Fa, ListItem(M:KorePattern) L, Q:KorePattern) => chHit(match(Fa, M, Q)) +Int chHits(Fa, L, Q)
  rule chHits(_, _, _) => 0 [owise]   // as chDecided's
  rule chHit(matched(_)) => 1
  rule chHit(_) => 0 [owise]
  rule [t451-choice-member-match]: match(Fa, P:KorePattern, T:KorePattern) => chMatch(Fa, P, T) requires chPair(Fa, P, T) [priority(43)]
  rule chMatch(Fa, P:KorePattern, T:KorePattern) => chVerdict(chHits(Fa, chMembers(Fa, T), P)) requires chHead(Fa, T)
  rule chMatch(Fa, P:KorePattern, T:KorePattern) => chVerdict(chHits(Fa, chMembers(Fa, P), T)) requires notBool chHead(Fa, T)
  rule [t451-choice-non-member-apart]: chVerdict(N) => apart requires N ==Int 0
  rule [t451-choice-member-open]: chVerdict(N) => undecided(silentAnswer()) requires N =/=Int 0
  rule match(facts(_, Di, _, _, _), P:KorePattern, Q:KorePattern) => apart
    requires groundApart(P, Q) in Di [priority(23)]
  // At a singleton carrier any two nonempty ground terms meet. The
  // injection's second sort is the result sort, by injDecl.
  rule match(facts(Fu, Di, In, At, Sy),
      `kore'App`(I:KoreSymbolId, `kore'Sorts`(D:KoreSort, `kore'Sorts`(S:KoreSort, .KoreSorts)), `kore'Patterns`(P:KorePattern, .KorePatterns)), T:KorePattern)
    => matched(.Map)
    requires singletonSort(S) in Di andThenBool injSym(Sy, At, I)
     andThenBool (fcPlain(facts(Fu, Di, In, At, Sy), P) andBool fcPlain(facts(Fu, Di, In, At, Sy), T)
        andBool someIn(facts(Fu, Di, In, At, Sy), P) ==K noWhy andBool someIn(facts(Fu, Di, In, At, Sy), T) ==K noWhy
        andBool oneValueAt(facts(Fu, Di, In, At, Sy), I, `kore'Sorts`(D, `kore'Sorts`(S, .KoreSorts))) ==K noWhy) [priority(24)]
  // Pointwise extension gives g(i(P),Q) = i(P) whenever Q is nonempty.
  // The equality is written for every element of P and every element of Q.
  rule match(facts(Fu, Di, In, At, Sy),
      `kore'App`(G:KoreSymbolId, .KoreSorts, `kore'Patterns`(T:KorePattern, `kore'Patterns`(Q:KorePattern, .KorePatterns))),
      `kore'App`(I:KoreSymbolId, Ss:KoreSorts, Ps:KorePatterns)) => matched(.Map)
    requires leftImage(G, I, Ss) in Di andThenBool T ==K `kore'App`(I, Ss, Ps)
     andThenBool (fcPlain(facts(Fu, Di, In, At, Sy), T) andBool fcPlain(facts(Fu, Di, In, At, Sy), Q)
        andBool someIn(facts(Fu, Di, In, At, Sy), Q) ==K noWhy andBool someIn(facts(Fu, Di, In, At, Sy), T) ==K noWhy
        andBool valuesIn(facts(Fu, Di, In, At, Sy), T) ==K noWhy) [priority(25)]
  // t406 (5) or the written law: c(x,y) = c(y,x) at each pair, hence also at argument
  // sets by pointwise extension. At ground terms with a value this gives
  // the empty substitution, including when comparing collection items.
  // It does not make c one way or choose a binding for a variable.
  rule [t406-comm-ground-meet]: match(facts(Fu, Di, In, At, Sy),
      `kore'App`(F:KoreSymbolId, .KoreSorts, `kore'Patterns`(A:KorePattern, `kore'Patterns`(B:KorePattern, .KorePatterns))),
      `kore'App`(F, .KoreSorts, `kore'Patterns`(B, `kore'Patterns`(A, .KorePatterns)))) => matched(.Map)
    requires (A =/=K B andBool (lawAttr(At, F, #token("comm", "KoreId")) orBool writtenComm(F) in Di))
     andThenBool (ctorSym(Sy, At, F) andBool lawCommDecl(Sy:Map [ F ] orDefault F))
     andThenBool lawGround(facts(Fu, Di, In, At, Sy), F, A, B) [priority(26)]
  // The diagonal law is conditional. Require one element for the operand
  // (two different elements could also give off-diagonal pairs) and a
  // value for c itself. Compare at the operand, keeping the written state.
  rule [t406-idem-ground-state]: match(facts(Fu, Di, In, At, Sy), L:KorePattern,
      `kore'App`(F:KoreSymbolId, .KoreSorts, `kore'Patterns`(A:KorePattern, `kore'Patterns`(A, .KorePatterns))))
    => match(facts(Fu, Di, In, At, Sy), L, A)
    requires (lawAttr(At, F, #token("idem", "KoreId")) andBool notBool headedBy(L, F))
     andThenBool (ctorSym(Sy, At, F) andBool lawCommDecl(Sy:Map [ F ] orDefault F) andBool fcPlain(facts(Fu, Di, In, At, Sy), L))
     andThenBool lawGround(facts(Fu, Di, In, At, Sy), F, A, A) [priority(27)]
  rule lawGround(Fa, F:KoreSymbolId, A:KorePattern, B:KorePattern)
    => fcPlain(Fa, A) andThenBool fcPlain(Fa, B) andThenBool
       (oneValueWhy(Fa, F) ==K noWhy andBool termsValuesWhy(Fa, ListItem(A) ListItem(B)) ==K noWhy
        andBool someIn(Fa, A) ==K noWhy andBool someIn(Fa, B) ==K noWhy)
  // A forced equality (FORCEDEQ, section 5, "forced equalities", after the carrier bound's check): L and T, two ground terms of plain
  // symbols, are one set in every model of the text (forcedRecord's sources, each argued at its
  // rule). Every element of T is then L's, the empty valuation (L is ground). The guard keeps the
  // step's definedness: T has exactly one value (valuesIn, each symbol's one-value fact), so T is not
  // the empty set and the step's fact "T is L's element" is not vacuous (k-rust-a8's ruling G1b of
  // 2026-12-02: a true \equals(T, L) makes T meet L only with the set non-empty). The pair is
  // recorded whatever the matcher without it answers (FCP3: where that is apart, the text has no
  // model, P3), and it is apart from the collection, buffer and range-map rules above, which read hooked symbols, which no
  // recorded term holds; it is tried before them (priority 28) and decides only where the pair is
  // recorded.
  // READCOST: the condition is forcedMeets, one rule per value of the recorded-pair test (ANDSC3
  // restated, kore-decls.k's header): for a recorded pair, the one-value test; for any other pair,
  // false by the owise rule, without reading valuesIn. The matcher tries this rule at every
  // application of the two patterns it descends, and valuesIn walks all of T, so a single conjunction
  // cost a walk of T at every level, n^2 for a term n deep (r14 review A, OBS-1; with it the legacy
  // cases c20 and c36 run past the poll bound). A rule not taken discards no operand, so this needs no
  // argument that valuesIn is defined at a pair not recorded. That is not shown: valuesIn reaches
  // headValueAt, oneValueAt, headValueWhy (headGuard, rmShown) and printHeadAt, and at a \dv every
  // domain's litOf decoder, a chain not read to its end for a failing host call. Ruling G1b is read
  // as before.
  rule [forcedeq-meet]: match(facts(Fu, Di, In, At, Sy), L:KorePattern, T:KorePattern) => matched(.Map)
    requires forcedMeets(facts(Fu, Di, In, At, Sy), L, T) [priority(28)]
  rule forcedMeets(facts(Fu, Di, In, At, Sy), L:KorePattern, T:KorePattern) => valuesIn(facts(Fu, Di, In, At, Sy), T) ==K noWhy
    requires forcedEq(L, T) in Di:Set
  rule forcedMeets(_, _, _) => false [owise]
  rule match(Fa, P:KorePattern, T:KorePattern) => matchOther(Fa, P, T) [owise]   // two injections at different sorts (section 16), two \dv values (section 11), else ticketDvMatch
  // A valuation's value read as a KItem (CASTST2, k-rust-a8's ruling of 2026-12-04): bindBy passes
  // Th[X] and merged passes Th[V] and Th2[V] on uncast; every other caller passes KorePatterns. No
  // text reaches this rule. bindBy reads the literal \in conjunct's ElemVar X, which bindIns
  // guards by in_keys(Th); merged reads V of keysAmong(patVars(T), Th2) under its requires V
  // in_keys(Th). Every write of a valuation at such a key is a KorePattern: match's variable rule,
  // frameMatch, mergeSub's and merged's copies Th[V <- Th2[V]], selfVals, and the copy of an
  // ElemVar's value by t750-exists-witness-equals and t750-exists-witness-equals-r. exMark's
  // exWit(V) keys hold true, but exWit is no KorePattern, so no key read here is one. An argument
  // of another sort would mean that invariant broke: the invariant ticket, never a value.
  rule match(_, P, T) => undecided(unsupported(ticketOffSort()))
    requires notBool (isKorePattern(P) andBool isKorePattern(T)) [owise]
  // A symbol carries a unit attribute where unitOf reads one: an attribute naming an undeclared
  // symbol states no law (t100 [ruling.kore] (2)(i); t100-unit-undeclared-no-law), and nor does one
  // of t100 (2) (i)'s shape (unitVoid; k-rust-a8's ruling of 2026-12-11, Q4): no unit law holds
  // there, so a syntactic match misses no valuation.
  // A written reversal likewise admits valuations missed by matching
  // in one order. The ground meet above supplies no variable bindings.
  // READCOST: the walk of the whole application (freeVars) is made only at a head with a unit law or
  // a written reversal (andThenBool). Every application rule of match asks unitOpen at each level of
  // the pattern, so a strict andBool walked the pattern at every level, n^2 for a pattern n deep (r14
  // review A, OBS-1). The skipped operand, freeVars(..) =/=K .Set, is defined at every pattern, by
  // the reading of freeVars at [t100-unit-law-pattern] above (every rule shape covered, host calls
  // SetItem, |Set and in only), and =/=K is total. So the value is the strict conjunction's (ANDSC3
  // restated, kore-decls.k's header), and kk:t100-ctor-unit (2) and the written reversal are read as
  // before.
  rule unitOpen(facts(_, Di, _, At, Sy), `kore'App`(G:KoreSymbolId, Gs:KoreSorts, Gp:KorePatterns))
    => (unitStates(unitOf(Sy, At, G)) orBool writtenComm(G) in Di) andThenBool freeVars(`kore'App`(G, Gs, Gp), .Set) =/=K .Set
  rule unitOpen(_, _) => false [owise]
  rule unitStates(noUnit) => false
  rule unitStates(unitVoid) => false
  rule unitStates(_) => true [owise]
  // t764's pair, recognised by its terms as the start's evaluation writes them: arr(L, 2, 0), L the
  // empty list (.List) in one and the list of the one item 0 (ListItem(0)) in the other, either way
  // round. L, a term of a LIST hook, is read by its items, as the matcher reads a collection
  // value's (termPairs: the LIST unit, element and concatenation terms at the library's
  // signature, section 9), not by its spelling. The entry rules about the two values, so any term
  // that denotes the empty list or the one-item list of 0 is that list (k-rust-a8's ruling,
  // T764FIX, 2026-11-30). In a kompiled text an evaluated makeArray(2, 0) [ 0 <- 0 ] holds its list
  // as ARRAY's update equation builds it, ensureOffsetList's .List makeList(1, 0) updated at 0
  // (domains.md:174, 177): at ==K the list is the concatenation .List ListItem(0), written
  // Lbl'Unds'List'Unds'{}(Lbl'Stop'List{}(), LblListItem{}(inj{SortInt{}, SortKItem{}}(\dv{SortInt{}}("0"))))
  // (T764FIX, measured by a scratch probe at keqArgs on cases/c1343's stand-in), which a reading of
  // the one element term alone missed (control c1263). Still only the pair: no item, or exactly
  // one item, the KItem 0 (the injection of the INT literal 0 into SortKItem{}).
  // arr is the constructor of the sort Array, which t764 rules by its whole name SortArray{}
  // (its [rules]), as kore.k reads SortK{} (kk:t453-k-kitem-sort-hooks); it is declared at
  // (List, Int, KItem) (domains.md:166): a constructor{}() symbol of result SortArray{}, no sort
  // parameter, no hook, its arguments of the sorts LIST.List and INT.Int hook and SortKItem{}
  // (kitemSort). .List, ListItem and concatenation are LIST.unit, LIST.element and LIST.concat by
  // their hooks at the library's signature (termPairs), 2 an INT.Int literal of value 2 (litOf), and 0, as a KItem, the literal 0
  // under the injection into SortKItem{} (the symbol declared with sortInjection{}()). No name of a
  // symbol is read. Recognition reads the sort's declared name SortArray{} and arr's ARRAY structure
  // together, as a conjunction. The entry rules about ARRAY's arrays, those of the sort K's ARRAY
  // module declares, and in the text no hook gives that sort its identity: arr sits over the LIST
  // and INT hooks, and the sort Array carries none. So the declared name is the text's own statement
  // of which sort this is. h1-domain-sort-by-name guards a different mistake, reading a domain sort
  // by its name where a hook is its meaning; here no hook is. Requiring both keeps the rule exact: a
  // structural twin under another sort name keeps its kompiled no-confusion, which rightly takes the
  // two apart (false), and a sort merely named SortArray{} without ARRAY's structure does not fire.
  // t764Held(P, T): P and T are the pair, or have one head at one sort instance and
  // the pair at some one place of both (the two patterns walked in step), where the matcher meets it.
  rule t764Pair(Fa, P:KorePattern, T:KorePattern)
    => (t764Arr(Fa, P, true) andBool t764Arr(Fa, T, false)) orBool (t764Arr(Fa, P, false) andBool t764Arr(Fa, T, true))
  rule t764Arr(Fa, `kore'App`(G:KoreSymbolId, .KoreSorts, `kore'Patterns`(L:KorePattern, `kore'Patterns`(N:KorePattern, `kore'Patterns`(D:KorePattern, .KorePatterns)))), E:Bool)
    => t764ArrHead(Fa, G) andBool t764List(Fa, L, E) andBool t764IntIs(Fa, N, 2) andBool t764ZeroItem(Fa, D)
  rule t764Arr(_, _, _) => false [owise]
  rule t764ArrHead(facts(_, _, _, At, Sy), G:KoreSymbolId)
    => symHas(At, G, #token("constructor", "KoreId")) andBool t764ArrDecl(At, Sy:Map [ G ] orDefault G)
    requires G in_keys(Sy)
  rule t764ArrHead(_, _) => false [owise]
  rule t764ArrDecl(At, sym(.KoreSortVars, `kore'Sorts`(SL:KoreSort, `kore'Sorts`(SN:KoreSort, `kore'Sorts`(SK:KoreSort, .KoreSorts))), R:KoreSort, _:Bool))
    => R ==K `kore'Sort'App`(#token("SortArray", "KoreId"), .KoreSorts) andBool domainSort(At, SL, "LIST.List")
       andBool domainSort(At, SN, "INT.Int") andBool SK ==K kitemSort()
  rule t764ArrDecl(_, _) => false [owise]
  rule t764List(facts(Fu, Di, In, At, Sy), `kore'App`(U:KoreSymbolId, .KoreSorts, Ps:KorePatterns), E:Bool)
    => t764Items(facts(Fu, Di, In, At, Sy), termPairs(Sy, At, `kore'App`(U, .KoreSorts, Ps)), E)
    requires collKindOf(hookOf(At, U)) ==K collList
  rule t764List(_, _, _) => false [owise]
  rule t764Items(_, itemsOk(.List), true) => true
  rule t764Items(Fa, itemsOk(ListItem(`kore'App`(_:KoreSymbolId, .KoreSorts, `kore'Patterns`(X:KorePattern, .KorePatterns)))), false) => t764ZeroItem(Fa, X)
  rule t764Items(_, _, _) => false [owise]
  rule t764IntIs(facts(_, _, _, At, _), \dv { S:KoreSort } ( L:KoreString ), I:Int)
    => domainSort(At, S, "INT.Int") andBool litOf(At, S, L) ==K dvLitInt(I)
  rule t764IntIs(_, _, _) => false [owise]
  rule t764ZeroItem(facts(Fu, Di, In, At, Sy), `kore'App`(J:KoreSymbolId, `kore'Sorts`(_:KoreSort, `kore'Sorts`(K:KoreSort, .KoreSorts)), `kore'Patterns`(V:KorePattern, .KorePatterns)))
    => injAttr(At, J) andBool K ==K kitemSort() andBool t764IntIs(facts(Fu, Di, In, At, Sy), V, 0)
  rule t764ZeroItem(_, _) => false [owise]
  rule t764Held(Fa, P:KorePattern, T:KorePattern) => true requires t764Pair(Fa, P, T)
  rule t764Held(Fa, `kore'App`(F:KoreSymbolId, Ss:KoreSorts, Ps:KorePatterns), `kore'App`(F, Ss, Ts:KorePatterns)) => t764HeldAll(Fa, Ps, Ts)
    requires notBool t764Pair(Fa, `kore'App`(F, Ss, Ps), `kore'App`(F, Ss, Ts))
  rule t764Held(_, _, _) => false [owise]
  rule t764HeldAll(Fa, `kore'Patterns`(P:KorePattern, Ps:KorePatterns), `kore'Patterns`(T:KorePattern, Ts:KorePatterns)) => t764Held(Fa, P, T) orBool t764HeldAll(Fa, Ps, Ts)
  rule t764HeldAll(_, _, _) => false [owise]
  // The two elements' guard and verdict ([t469-element-proper-range-one-way], above).
  // READCOST: the head test is the rule's condition, one rule per value of it (ANDSC3 restated,
  // kore-decls.k's header): at RANGEMAP.elementRng's head the two elements' verdicts, at any other
  // pair false by the owise rule. A rule not taken discards no operand, so this needs no argument that
  // rmElemProper is defined where the head test fails. That is not shown: there F may be
  // RANGEMAP.concat, where rmShown recurses into the operands and reaches rmRange at an element head,
  // then rmBounds, rmKey, oneValueWhy and a \dv's litOf decoders, a chain not read to its end for a
  // failing host call; and rmElemPair is read under notBool (t716's guard, above), not only as a
  // rule's condition. The two walks of the whole applications (rmElemProper's freeVars and rmShown)
  // are so made only at that head. The matcher asks rmElemPair at every pair of applications of one
  // head it descends, twice (t469's rule and t716's), and a single conjunction walked both at every
  // level, n^2 for a pattern n deep (r14 review A, OBS-1).
  rule rmElemPair(facts(Fu, Di, In, At, Sy), `kore'App`(F:KoreSymbolId, .KoreSorts, Ps:KorePatterns), `kore'App`(F, .KoreSorts, Ts:KorePatterns))
    => rmElemProper(facts(Fu, Di, In, At, Sy), `kore'App`(F, .KoreSorts, Ps))
       andBool rmElemProper(facts(Fu, Di, In, At, Sy), `kore'App`(F, .KoreSorts, Ts))
    requires c1Sym(Sy, At, F) andBool hookOf(At, F) ==String "RANGEMAP.elementRng"
  rule rmElemPair(_, _, _) => false [owise]
  rule rmElemProper(Fa, P:KorePattern) => freeVars(P, .Set) ==K .Set andBool rmOneItem(rmShown(noWhy, Fa, P))
  rule rmOneItem(decItems(ListItem(_:RItem))) => true
  rule rmOneItem(_) => false [owise]
  // The guard and reading of [t467-range-maps-key-count-apart] (above). The head tests are the rule's
  // condition (READCOST, as rmElemPair's), so the terms are read only at two RANGEMAP heads that
  // differ; a term with a free variable is not read (decStop), so only two ground terms compare.
  rule rmCountApart(Fa, `kore'App`(F:KoreSymbolId, .KoreSorts, Ps:KorePatterns), `kore'App`(G:KoreSymbolId, .KoreSorts, Ts:KorePatterns))
    => rmCountsDiffer(rmGroundShown(freeVars(`kore'App`(F, .KoreSorts, Ps), .Set) ==K .Set, Fa, `kore'App`(F, .KoreSorts, Ps)),
                      rmGroundShown(freeVars(`kore'App`(G, .KoreSorts, Ts), .Set) ==K .Set, Fa, `kore'App`(G, .KoreSorts, Ts)))
    requires F =/=K G andBool rmTermHead(cxSyOf(Fa), cxAtOf(Fa), F) andBool rmTermHead(cxSyOf(Fa), cxAtOf(Fa), G)
  rule rmCountApart(_, _, _) => false [owise]
  rule rmTermHead(Sy, At, F:KoreSymbolId) => c1SymIf(collRole(collRMap, hookOf(At, F)) =/=K roleOther, Sy, At, F)
  rule rmGroundShown(true, Fa, P:KorePattern) => rmShown(noWhy, Fa, P)
  rule rmGroundShown(false, _, _) => decStop(evStop(unsupported(ticketUnbuilt())))   // not read: rmCountsDiffer gives false
  rule rmCountsDiffer(decItems(L1), decItems(L2)) => rmKeyCount(L1) =/=Int rmKeyCount(L2)
  rule rmCountsDiffer(_, _) => false [owise]
  rule rmElemArgs(Fa, `kore'App`(_:KoreSymbolId, _:KoreSorts, Ps:KorePatterns), `kore'App`(_:KoreSymbolId, _:KoreSorts, Ts:KorePatterns))
    => matchArgs(Fa, Ps, Ts, acc(.Map, false, false, noWhy))
  rule rmElemArgs(_, _, _) => acc(.Map, false, false, why(unsupported(ticketUnbuilt()))) [owise]   // rmElemPair reads two applications: none reaches it
  rule [t469-element-apart-argument]: rmElemMatch(_, _, acc(_, true, _, _)) => apart
  rule rmElemMatch(Fa, P:KorePattern, A) => argsDone(Fa, P, A) [owise]
  rule headsApart(noWhy) => apart
  rule headsApart(why(A:Answer)) => undecided(A)
  // Whether a head is an unnamed value's: a function symbol the evaluation reads (fnSym), since a
  // value holds no other application of one. Dispatch by rule on the two tests, as the context's
  // facts are never left in an operand a backend may skip.
  rule unnamedSym(facts(_, _, _, At, Sy), F:KoreSymbolId) => fnSym(Sy, At, F)
  rule headsAt(false, false, W) => headsApart(W)
  rule headsAt(_, _, W) => unnamedApart(W) [owise]
  rule unnamedApart(noWhy) => apart
  rule unnamedApart(why(_)) => undecided(silentAnswer())
  rule sameHead(true, undecided(_)) => undecided(silentAnswer())
  rule sameHead(_, M) => M [owise]

  rule matchArgs(Fa, `kore'Patterns`(P:KorePattern, Ps:KorePatterns), `kore'Patterns`(T:KorePattern, Ts:KorePatterns), A)
    => matchArgs(Fa, Ps, Ts, addMatch(Fa, A, match(Fa, P, T), P))
  rule matchArgs(_, _, _, A) => A [owise]   // the numbers agree: the patterns are valid

  // A match's valuation Th merged into the accumulated one, each variable Th binds visited once
  // (mergeSub). The verdict is the same for every visit order (KEYSORDER4): each visit reads only
  // the accumulated valuation's entry at its own variable, which no other visit writes (a visit
  // adds only a variable the accumulated valuation lacks, and every visited variable is a
  // different key of Th); C only ever becomes true; and W folds by worse, which on the Whys met
  // here is commutative and associative. Every why(A) the matcher builds holds
  // unsupported(..) (worse's note, section 3: undecided(A) is built only with it, or with
  // silentAnswer(), an unsupported(..)), and on those worse is a join: the least ticket, noWhy its
  // unit. So no order of the Map's keys is
  // read (keys_list's order is kk:t451-collection-member-order's open point): the variables are
  // visited in the order of their first occurrence in the pattern P matched (patVars), a structure
  // the text fixes. Th's keys are variables of P: the matcher binds a variable only where P has it
  // (the variable rule, a collection pattern's frame, and the merges of P's parts). mergeBy checks
  // that the variables listed are all of Th's keys; elsewhere the merge is the construct this
  // definition does not read, never a valuation with a binding dropped (none reaches it).
  rule addMatch(Fa, acc(Th0, B, C, W), matched(Th), P:KorePattern) => mergeBy(Fa, acc(Th0, B, C, W), Th, keysAmong(patVars(P, .List), Th))
  rule addMatch(_, acc(Th, _, C, W), apart, _) => acc(Th, true, C, W)
  rule addMatch(_, acc(Th, B, C, W), undecided(A:Answer), _) => acc(Th, B, C, worse(W, why(A)))
  // Several valuations: one alternative for each (matchedAll, above); alternatives take each
  // further verdict alike.
  rule addMatch(Fa, acc(Th0, B, C, W), matchedAll(Ths), P:KorePattern) => accsOf(addEach(Fa, acc(Th0, B, C, W), Ths, P))
  rule addMatch(Fa, accs(As), M, P:KorePattern) => accsOf(addAll(Fa, As, M, P))
  rule mergeBy(Fa, A, Th, Vs) => mergeSub(Fa, A, Th, Vs) requires size(Vs:List) ==Int size(Th:Map)
  rule mergeBy(_, acc(Th0, B, C, W), _, _) => acc(Th0, B, C, worse(W, why(unsupported(ticketUnbuilt())))) [owise]

  // The variables of a pattern, element and set variables, each once, in order of first
  // occurrence, through every construct (subPatterns, section 1), a bound one included.
  rule patVars(`kore'ElemVar`(X:KoreId, S:KoreSort), Vs) => patVarNew(`kore'ElemVar`(X, S), Vs)
  rule patVars(`kore'SetVar`(X:KoreSetVarId, S:KoreSort), Vs) => patVarNew(`kore'SetVar`(X, S), Vs)
  rule patVars(P:KorePattern, Vs) => patVarsAll(subPatterns(P), Vs) [owise]
  rule patVarsAll(.List, Vs) => Vs
  rule patVarsAll(ListItem(P:KorePattern) Ps, Vs) => patVarsAll(Ps, patVars(P, Vs))
  rule patVarsAll(ListItem(_) Ps, Vs) => patVarsAll(Ps, Vs) [owise]
  rule patVarNew(V:KorePattern, Vs) => #if listHas(Vs, V) #then Vs #else Vs ListItem(V) #fi

  // The valuations are read by total lookups (CASTST2, family T2; k-rust-a8's ruling of 2026-12-04):
  // an absent key gives noValuation(), of a sort no KorePattern is or injects into, so match,
  // valuesIn and sameAt answer it by their off-sort ticket (unsupported:invariant-off-sort), never a value.
  // No absent key reaches these reads: V is one of keysAmong(patVars(P), Th2), so V in_keys(Th2),
  // and the reads of Th stand under V in_keys(Th) (CASTR1's reading of R1).
  rule mergeSub(_, A, _, .List) => A
  rule mergeSub(Fa, acc(Th, B, C, W), Th2, ListItem(V) Vs) => mergeSub(Fa, acc(Th:Map [ V <- Th2:Map [ V ] orDefault noValuation() ], B, C, W), Th2, Vs)
    requires notBool V in_keys(Th)
  rule mergeSub(Fa, acc(Th, B, C, W), Th2, ListItem(V) Vs)
    => mergeSub(Fa, acc(Th, B, C, worse(W, valuesIn(Fa, Th:Map [ V ] orDefault noValuation()))), Th2, Vs)
    requires V in_keys(Th) andBool sameBinding(cxAtOf(Fa), Th:Map [ V ] orDefault noValuation(), Th2:Map [ V ] orDefault noValuation())
  rule mergeSub(Fa, acc(Th, B, C, W), Th2, ListItem(V) Vs)
    => mergeSub(Fa, conflict(acc(Th, B, C, W), sameAt(Fa, Th:Map [ V ] orDefault noValuation(), Th2:Map [ V ] orDefault noValuation())), Th2, Vs)
    requires V in_keys(Th) andBool notBool sameBinding(cxAtOf(Fa), Th:Map [ V ] orDefault noValuation(), Th2:Map [ V ] orDefault noValuation())
  rule conflict(acc(Th, B, _, W), apart) => acc(Th, B, true, W)
  rule conflict(acc(Th, B, C, W), undecided(A:Answer)) => acc(Th, B, C, worse(W, why(A)))
  rule conflict(A, _) => A [owise]   // two ground subterms that differ never match

  rule argsDone(Fa, `kore'App`(F:KoreSymbolId, Ss:KoreSorts, Ps:KorePatterns), acc(_, B, C, W))
    => apartBelow(oneWayBelow(Fa, F, `kore'App`(F, Ss, Ps), C), W)
    requires B orBool C
  rule argsDone(_, _, acc(_, false, false, why(A:Answer))) => undecided(A)
  rule argsDone(_, _, acc(Th, false, false, noWhy)) => matched(Th)
  rule argsDone(Fa, P:KorePattern, accs(As)) => mDone(argsEach(Fa, P, As, mAcc(.List, noWhy)))   // each alternative's verdict, joined
  rule argsDone(_, _, _) => undecided(unsupported(ticketUnbuilt())) [owise]
  rule argsEach(_, _, .List, M) => M
  rule argsEach(Fa, P:KorePattern, ListItem(A:Acc) As, M) => argsEach(Fa, P, As, mAdd(M, argsDone(Fa, P, A)))
  rule argsEach(Fa, P:KorePattern, ListItem(_) As, M) => argsEach(Fa, P, As, M) [owise]
  rule andEach(_, _, .List, M) => M
  rule andEach(Fa, P:KorePattern, ListItem(A:Acc) As, M) => andEach(Fa, P, As, mAdd(M, andDone(Fa, P, A)))
  rule andEach(Fa, P:KorePattern, ListItem(_) As, M) => andEach(Fa, P, As, M) [owise]
  // The symbols that must be one way for an apart argument (C false) or two apart occurrences (C
  // true) to make the head apart: the head alone, or every symbol of the head's subpattern. Before
  // KK-POSTL6 this was oneWayAll over SetItem(F) or over symsOf(P); oneWayAll of one symbol is
  // worse(oneWayWhy(Fa, F), noWhy), which is oneWayWhy(Fa, F) (every rank is at least noWhy's),
  // and oneWayIn walks the symbols symsOf collected (oneWayIn, above).
  rule oneWayBelow(Fa, F:KoreSymbolId, P:KorePattern, false) => oneWayAt(Fa, F, sortsOf(P))   // the head at its sorts (section 16)
  rule oneWayBelow(Fa, _, P:KorePattern, true) => oneWayIn(Fa, P)
  rule apartBelow(noWhy, _) => apart
  rule apartBelow(why(A:Answer), W) => undecidedOf(worse(why(A), W))
  rule undecidedOf(why(A:Answer)) => undecided(A)
  rule undecidedOf(noWhy) => undecided(unsupported(ticketUnbuilt()))

  // The verdict of a conjunction P = \and(P1, P2) at T, from the two operands' (kk:t234-lhs-and-pred
  // [ruling] (2), (3) and reason (1): \and denotes the intersection of what its operands denote,
  // introduction-to-matching-logic.tex:732-736; kk:t18-as-pattern [ruling.kore], the operand a
  // variable). Dispatched on the accumulator's two flags by complementary literals:
  //   - an operand apart (no element of T in it at any valuation): no element of T is in the
  //     intersection either, whatever the other operand and whatever symbol is one way;
  //   - both matched, a variable they share bound at two subterms that are apart: at a valuation
  //     each operand holds T only where the variable is the subterm its own match bound, where every
  //     symbol of P is one way (as at an application's two occurrences, oneWayBelow); then no
  //     valuation holds T in both, apart; otherwise the missing one-way fact's answer;
  //   - an operand undecided, the other not apart: undecided, its reason;
  //   - both matched, the shared variables at one subterm (mergeSub, that subterm one element by
  //     kk:t17-nonlinear's reading of a variable met twice): every element of T is in both at the
  //     merged valuation, matched.
  rule andDone(_, _, acc(_, true, _, _)) => apart
  rule andDone(Fa, P:KorePattern, acc(_, false, true, W)) => apartBelow(oneWayIn(Fa, P), W)
  rule andDone(_, _, acc(_, false, false, why(A:Answer))) => undecided(A)
  rule andDone(_, _, acc(Th, false, false, noWhy)) => matched(Th)
  rule andDone(Fa, P:KorePattern, accs(As)) => mDone(andEach(Fa, P, As, mAcc(.List, noWhy)))   // each alternative's verdict, joined

  // A rule's matched verdict read with its right side and requires (KDINJSTEPFIX). matched(Th) says
  // every element of T is in L at Th (above); it does not say Th is the only valuation that holds
  // one. The axiom L => R holds at every valuation of L's variables (kk:t02-step-successors
  // [ruling.kore] (1), (2)), so each element s of T has a successor in R at every valuation at
  // which s is in L, and by the closure only there. Where a variable X of L sits below a symbol f
  // (on the path from L's root to X) that no fact makes one way, f(a) and f(b) may share an element
  // for some b other than the subterm a the match bound: s is then also in L at X = b. Where R
  // (its ensures included, section 2) or the requires reads X, that other valuation gives R[b/X]
  // or another requires verdict, which the run at Th never builds, and an end from Th alone is a
  // wrong value (native/controls/c5520-kdinjstep-noninjective-lhs-step: go => c(r), c(X) => e(X),
  // c no one-way fact, ends in e(r) only in a model where c is one to one). The finals are then
  // \exists X. \and(R, \ceil(\and(L, T))) (kk:t423-unstated-fact-conditional-end (5)), which no end
  // shape of ../SCHEMA.md 2.3 writes: the verdict is the missing fact's undecided answer, the Why
  // oneWayAt gives (unsupported:unstated-fact at a plain symbol; an unread injection's or a tied
  // symbol's own ticket), as apartBelow passes it. A valuation that names X at one occurrence on a
  // path of one-way symbols fixes X's subterm: every valuation at which s is in L binds X there to
  // the same subterm (one way: f(a) and f(b) share an element only where a and b do), so such an X is
  // read freely. A variable R and the requires do not read changes nothing (c741: c(X) => d steps
  // to d at every valuation), and neither does a verdict other than matched: apart and undecided
  // are kept. The symbols on a path are walked as oneWayIn walks them: an application's head at its
  // sorts, a conjunction's operands, and at a collection pattern its element patterns' arguments
  // and its frames, each with the Why of the path above the pattern (each alternative of the split
  // is a valuation of its own, matchedAll, so the collection's own unit and concatenation bind the
  // element and the frame at it; the symbols above it do not, [kdinjstep-frames-on-path]). The facts are oneWayAt's, the decided defaults included (t396's
  // constructors-unless-equated, t493's injectivity-unless-equated, t801's: section 3). At the step's
  // funnel a read by the requires alone is judged with the requires (stepBind, BINDREFINE, below).
  rule oneBind(Fa, L:KorePattern, R:KorePattern, matched(Th)) => oneBindBy(bindWhy(Fa, lhsTerm(L), freeVars(R, .Set) |Set reqVars(lhsReq(L))), guardOne(Fa, L, R, matched(Th)))
  rule oneBind(Fa, L:KorePattern, R:KorePattern, matchedAll(Ths)) => oneBindBy(bindWhy(Fa, lhsTerm(L), freeVars(R, .Set) |Set reqVars(lhsReq(L))), guardOne(Fa, L, R, matchedAll(Ths)))
  rule oneBind(_, _, _, M:Match) => M [owise]
  rule [kdinjstep-bind-not-one-way]: oneBindBy(why(A:Answer), _) => undecided(A)
  rule oneBindBy(noWhy, M:Match) => M
  // The step's read (BINDREFINE): oneBind as above, except where R reads no variable without an
  // occurrence on a one-way path and only the requires does. Let s be an element of T, Th the
  // match's valuation, and b any valuation at which s is in L. Every variable R reads has an
  // occurrence on a one-way path, so b binds it as Th does (above), and R at b is R at Th: one
  // successor, R[Th], whichever such valuation the rule applies at. The rule applies to s at b
  // exactly where the requires holds at b (kk:t01-rule-applies [ruling]; kk:t234-lhs-and-pred
  // [ruling] (1): the left side with its requires denotes L's elements where the requires holds and
  // nothing elsewhere). So:
  //   - the requires holds at Th: the rule applies to s at Th in every model, s's successors by it
  //     are R[Th] alone (every other valuation that applies gives the same R[Th]), and a rule of a
  //     larger number is guarded off at s (kk:t01-rule-applies [ruling.kore]: its instance is
  //     guarded by \not of this left side, requires included, which s is in at Th). That is the
  //     matched verdict, read as at a one-way path: no successor is missed;
  //   - the requires fails at Th: in a model where L's path symbol f shares an element of f(a) with
  //     f(b), b another subterm at which the requires holds, the rule applies to s at b, gives R[Th]
  //     and guards the larger numbers off; in a model where f is one to one it does not apply at
  //     all. The ends part across models (native/controls/c5621-bindrefine-req-fails-not-one-way:
  //     {d} where go is one to one, {c} where go(1) = go(7)), so the failure at Th is one model's
  //     verdict: the missing fact's undecided answer, the Why of the requires' reads
  //     ([bindrefine-req-fails-loose], below);
  //   - the requires answers no verdict at Th: that answer, as at any requires.
  // So the requires-only Why is not a verdict here: it rides in the valuation to the requires'
  // judgement (reqMark, the key reqLoose |-> the Why, a key of its own sort, as section 7's loose(X)
  // marks are), where judgeAt takes it off before the requires and the right side read the
  // valuation, and answers it where the requires fails (reqLooseJd). A mark is set only where L
  // has a requires (reqVars(noReq) is empty, so bindWhy is noWhy), so reqRes always pends a marked
  // valuation (rule t01-requires-pending) and judgeAt is its one reader; section 4b's ngJudged reads
  // a pend as no step (ngPend), never a judged requires. Read at the step's funnel alone (results,
  // residResultsBy); condRes's W3 and reqSplitAt keep oneBind, which tickets the requires-only read
  // (W3 then reads crOpen and goes through residResults; reqSplitAt does not split), so neither
  // takes a loose requires' failure as a cut. Where R reads a loose variable the verdict is
  // oneBind's, the requires' reads joined (stepBindBy's first argument a why). The alternative,
  // every requires-only read the missing fact's ticket (KDINJSTEPFIX's reading), is mutation
  // bindrefine-req-at-valuation-dropped (killers native/controls/c5622-bindrefine-req-holds-not-one-way
  // and the t03 document of c5620-bindrefine-req-holds-after-empty, each {c}).
  rule stepBind(Fa, L:KorePattern, R:KorePattern, matched(Th))
    => stepBindBy(bindWhy(Fa, lhsTerm(L), freeVars(R, .Set)), bindWhy(Fa, lhsTerm(L), freeVars(R, .Set) |Set reqVars(lhsReq(L))), guardOne(Fa, L, R, matched(Th)))
  rule stepBind(Fa, L:KorePattern, R:KorePattern, matchedAll(Ths))
    => stepBindBy(bindWhy(Fa, lhsTerm(L), freeVars(R, .Set)), bindWhy(Fa, lhsTerm(L), freeVars(R, .Set) |Set reqVars(lhsReq(L))), guardOne(Fa, L, R, matchedAll(Ths)))
  rule stepBind(_, _, _, M:Match) => M [owise]
  rule stepBindBy(why(_:Answer), W:Why, M:Match) => oneBindBy(W, M)
  rule stepBindBy(noWhy, W:Why, M:Match) => reqMark(W, M)
  rule reqMark(noWhy, M:Match) => M
  rule [bindrefine-req-at-valuation]: reqMark(why(A:Answer), M:Match) => reqMarkAt(A, M)
  rule reqMarkAt(A:Answer, matched(Th)) => matched(Th:Map [ reqLoose <- why(A) ])
  rule reqMarkAt(A:Answer, matchedAll(Ths)) => matchedAll(reqMarkEach(A, Ths))
  rule reqMarkAt(_, M:Match) => M [owise]   // stepBind marks matched and matchedAll alone; guardOne's undecided passes
  rule reqMarkEach(_, .List) => .List
  rule reqMarkEach(A:Answer, ListItem(Th:Map) Ths) => ListItem(Th:Map [ reqLoose <- why(A) ]) reqMarkEach(A, Ths)
  rule reqMarkEach(A:Answer, ListItem(X) Ths) => ListItem(X) reqMarkEach(A, Ths) [owise]   // a valuation that is no Map: none is built (matchedAll's)
  rule reqLooseOf(Th) => reqLooseAs(Th:Map [ reqLoose ] orDefault noWhy)
  rule reqLooseAs(W:Why) => W
  rule reqLooseAs(_) => noWhy [owise]
  rule reqUnmark(Th) => removeAll(Th, SetItem(reqLoose))
  rule [bindrefine-req-fails-loose]: reqLooseJd(why(A:Answer), jFails) => jStop(evStop(A))
  rule reqLooseJd(_, J:Jd) => J [owise]
  // A requires read at the match's valuation. matched(Th) says every element of T
  // is in L at Th, Th mapping each variable to a pattern; it does not say that pattern is one element.
  // An element variable denotes one element at each valuation (kk:t750-element-variable (2)), so where
  // Th[X] may denote several, no valuation takes X to it: each element s of T is in L at a valuation
  // taking X to one element of Th[X], which one varying with s, and in a model where Th[X] has two
  // elements a guard read at X = Th[X] is not the guard at any of those valuations. The rule applies
  // to s where its requires holds at s's valuation (kk:t01-rule-applies [ruling]; kk:t234-lhs-and-pred
  // [ruling] (1)). Judged at Th[X] instead, \equals(X, P) with Th[X] the pattern P holds as the
  // equality of P with itself, although X = P holds at no valuation where P has two elements, and
  // \not of it fails, although it holds at every valuation there. The right side, its ensures
  // included, needs no test here: it reads a value only through evaluation, where an application's
  // arguments (apply, section 7) and two compared terms (sameTerms) are each read for one element,
  // and every successor, and T, is read for its one element after the step (steppedWhy).
  // So a requires is judged at Th only where each value it reads has one element by the facts (valuesIn,
  // section 3: a written sentence or a decided default, kk:t397-functional-attribute-alone,
  // kk:t400-ctor-functional, kk:t399-inj-coherence-convention's written pairs). Elsewhere which
  // element the value is, and so whether the guard holds, rests on an unstated fact: the verdict is
  // the one-value fact's undecided answer (its Why). The values read are those of the requires' free
  // variables, walked in their written order (freeVarList), and worse folds them order-free (its
  // note, section 3); at several valuations (matchedAll) every one's.
  // Not several is what the argument needs, not exactly one (r16 pre-match PM-2). A value of at most
  // one element by the facts (guardMost, below) is read at Th too:
  //   - where it has one element e, every element of T is in L at a valuation taking X to e alone,
  //     so the guard at Th is the guard at those valuations, as for a value of exactly one;
  //   - where it has none, L at Th denotes nothing (X stands in L's term under applications, each
  //     applied to the empty set giving the empty set: kk:t10-fn-innermost (2)), and matched(Th)
  //     puts every element of T there, so T denotes nothing and no element of T steps; the guard's
  //     verdict there bears on nothing, provided each successor the step writes denotes nothing
  //     there too. That is the step's own read of T after it (steppedWhy, kore-step.k section 5):
  //     T passes only where each of its values is one element by the facts or a residual of unknown
  //     definedness ([t13-rest]), so T denotes nothing exactly where such a residual R does; and
  //     each successor either holds R, and so denotes nothing there, or is written under \ceil(R)
  //     (rule [t13-rest-dropped], section 5b: kk:t423-unstated-fact-conditional-end (5), the
  //     conditioned end of ../SCHEMA.md 2.3); otherwise the step answers the missing fact's ticket.
  //     Where T has no such residual it has an element in every model, and so the value has one.
  // At most one element: kk:t244-eq-many-valued-no-functional [ruling.kore] (1) and (5) make the
  // bound a convention keyed on function{}(): f(x) holds at most one element at every argument
  // (kk:t13-fn-no-equation reason (2) reads it so). So an application whose head carries
  // function{}() at arguments of at most one element each has at most one (application at a set is
  // the union over its elements, introduction-to-matching-logic.tex:704-715), as does one whose head
  // has its one-value fact (headValueAt); any other value is valuesIn's. A collection pattern's head
  // keeps valuesIn's guarded fact (unsupported:guarded-fact): a frame the matcher builds is no term of T, so
  // the second point above does not cover it. Take go(X) => done where \equals(X, pf(a())), pf
  // declared function{}() alone, at go(pf(a())) (controls/c9608): the guard holds at Th where pf(a())
  // has a value, and the end is \and(done, \ceil(pf(a()))). The alternative, exactly one asked of
  // every value (the ticket there), is mutation guard-value-function-bound-dropped.
  rule guardOne(Fa, L:KorePattern, _:KorePattern, M:Match) => guardOneBy(guardMostWhy(Fa, reqReadList(lhsReq(L)), M), M)
  rule [guard-value-one-element]: guardOneBy(why(A:Answer), _) => undecided(A)
  rule guardOneBy(noWhy, M:Match) => M
  rule guardMostWhy(Fa, Vs, matched(Th)) => guardMostAt(Fa, Vs, Th)
  rule guardMostWhy(Fa, Vs, matchedAll(Ths)) => guardMostEach(Fa, Vs, Ths)
  rule guardMostWhy(_, _, _) => noWhy [owise]
  rule guardMostEach(_, _, .List) => noWhy
  rule guardMostEach(Fa, Vs, ListItem(Th:Map) Ths) => worse(guardMostAt(Fa, Vs, Th), guardMostEach(Fa, Vs, Ths))
  rule guardMostEach(Fa, Vs, ListItem(_) Ths) => guardMostEach(Fa, Vs, Ths) [owise]
  rule guardMostAt(_, .List, _) => noWhy
  rule guardMostAt(Fa, ListItem(V) Vs, Th) => worse(guardMost(Fa, Th:Map [ V ] orDefault V), guardMostAt(Fa, Vs, Th))
    requires V in_keys(Th)
  rule guardMostAt(Fa, ListItem(_) Vs, Th) => guardMostAt(Fa, Vs, Th) [owise]
  rule [guard-value-function-bound]: guardMost(facts(Fu, Di, In, At, Sy), `kore'App`(F:KoreSymbolId, Ss:KoreSorts, Ps:KorePatterns))
    => worse(#if fnAttr(At, F) andBool notBool collPat(facts(Fu, Di, In, At, Sy), `kore'App`(F, Ss, Ps)) #then noWhy #else headValueAt(facts(Fu, Di, In, At, Sy), F, Ss, Ps) #fi,
             guardMostAll(facts(Fu, Di, In, At, Sy), Ps))
  rule guardMost(Fa, P) => valuesIn(Fa, P) [owise]
  rule guardMostAll(_, .KorePatterns) => noWhy
  rule guardMostAll(Fa, `kore'Patterns`(P:KorePattern, Ps:KorePatterns)) => worse(guardMost(Fa, P), guardMostAll(Fa, Ps))
  rule guardValsEach(_, _, .List) => noWhy
  rule guardValsEach(Fa, Vs, ListItem(Th:Map) Ths) => worse(guardValsAt(Fa, Vs, Th), guardValsEach(Fa, Vs, Ths))
  rule guardValsEach(Fa, Vs, ListItem(_) Ths) => guardValsEach(Fa, Vs, Ths) [owise]
  rule guardValsAt(_, .List, _) => noWhy
  rule guardValsAt(Fa, ListItem(V) Vs, Th) => worse(valuesIn(Fa, Th:Map [ V ] orDefault V), guardValsAt(Fa, Vs, Th))
    requires V in_keys(Th)
  rule guardValsAt(Fa, ListItem(_) Vs, Th) => guardValsAt(Fa, Vs, Th) [owise]
  rule reqReadList(req(Q:KorePattern)) => freeVarList(Q, .Set)
  rule reqReadList(_) => .List [owise]
  rule reqVars(req(Q:KorePattern)) => freeVars(Q, .Set)
  rule reqVars(_) => .Set [owise]
  rule bindWhy(_, _, .Set) => noWhy
  rule bindWhy(Fa, P:KorePattern, Vs:Set) => bindAt(Fa, P, Vs, owVars(Fa, P), noWhy) [owise]
  rule bindAt(_, `kore'ElemVar`(X:KoreId, S:KoreSort), Vs, Ow, W) => W
    requires `kore'ElemVar`(X, S) in Vs andBool notBool `kore'ElemVar`(X, S) in Ow
  rule bindAt(Fa, `kore'App`(F:KoreSymbolId, Ss:KoreSorts, Ps:KorePatterns), Vs, Ow, W) => bindAtAll(Fa, Ps, Vs, Ow, worse(W, oneWayAt(Fa, F, Ss)))
    requires notBool collPat(Fa, `kore'App`(F, Ss, Ps))
  rule bindAt(Fa, `kore'App`(F:KoreSymbolId, Ss:KoreSorts, Ps:KorePatterns), Vs, Ow, W)
    => bindAtParts(Fa, patParts(cxSyOf(Fa), cxAtOf(Fa), `kore'App`(F, Ss, Ps)), Vs, Ow, W)
    requires collPat(Fa, `kore'App`(F, Ss, Ps))
  // A collection pattern's frames are walked with the path's Why as its element patterns' arguments
  // are (DEEPREVIEW K127): each split of the collection is a valuation of its own (matchedAll), so
  // the collection's own unit and concatenation bind a frame at it, but a symbol above the pattern
  // that no fact makes one way (W) lets f(.., c1, ..) and f(.., c2, ..) share an element for
  // another collection c2, at which the frame is bound to another value: R or the requires read
  // there gives a successor the run at the matched valuations never builds, as at an element
  // argument (the comment above, c5520's argument).
  rule [kdinjstep-frames-on-path]: bindAtParts(Fa, pp(Es:List, Fs:List, _), Vs, Ow, W) => worse(bindAtEls(Fa, Es, Vs, Ow, W), bindAtFrames(Fa, Fs, Vs, Ow, W))
  rule bindAtParts(_, _, _, _, _) => noWhy [owise]
  rule bindAtFrames(_, .List, _, _, _) => noWhy
  rule bindAtFrames(Fa, ListItem(P:KorePattern) L, Vs, Ow, W) => worse(bindAt(Fa, P, Vs, Ow, W), bindAtFrames(Fa, L, Vs, Ow, W))
  rule bindAtFrames(Fa, ListItem(_) L, Vs, Ow, W) => bindAtFrames(Fa, L, Vs, Ow, W) [owise]
  rule bindAt(Fa, \and { _:KoreSort } ( Ps:KorePatterns ), Vs, Ow, W) => bindAtAll(Fa, Ps, Vs, Ow, W)
  rule bindAt(_, _, _, _, _) => noWhy [owise]
  rule bindAtAll(_, .KorePatterns, _, _, _) => noWhy
  rule bindAtAll(Fa, `kore'Patterns`(P:KorePattern, Ps:KorePatterns), Vs, Ow, W) => worse(bindAt(Fa, P, Vs, Ow, W), bindAtAll(Fa, Ps, Vs, Ow, W))
  rule bindAtEls(_, .List, _, _, _) => noWhy
  rule bindAtEls(Fa, ListItem(`kore'App`(_:KoreSymbolId, _:KoreSorts, Ps:KorePatterns)) L, Vs, Ow, W) => worse(bindAtAll(Fa, Ps, Vs, Ow, W), bindAtEls(Fa, L, Vs, Ow, W))
  rule bindAtEls(Fa, ListItem(_) L, Vs, Ow, W) => bindAtEls(Fa, L, Vs, Ow, W) [owise]
  rule owVars(_, `kore'ElemVar`(X:KoreId, S:KoreSort)) => SetItem(`kore'ElemVar`(X, S))
  rule owVars(Fa, `kore'App`(F:KoreSymbolId, Ss:KoreSorts, Ps:KorePatterns)) => owVarsBy(oneWayAt(Fa, F, Ss), Fa, Ps)
    requires notBool collPat(Fa, `kore'App`(F, Ss, Ps))
  rule owVars(Fa, `kore'App`(F:KoreSymbolId, Ss:KoreSorts, Ps:KorePatterns)) => owVarsEls(Fa, ppEls(patParts(cxSyOf(Fa), cxAtOf(Fa), `kore'App`(F, Ss, Ps))))
    requires collPat(Fa, `kore'App`(F, Ss, Ps))
  rule owVars(Fa, \and { _:KoreSort } ( Ps:KorePatterns )) => owVarsAll(Fa, Ps)
  rule owVars(_, _) => .Set [owise]
  rule owVarsBy(noWhy, Fa, Ps:KorePatterns) => owVarsAll(Fa, Ps)
  rule owVarsBy(_, _, _) => .Set [owise]
  rule owVarsAll(_, .KorePatterns) => .Set
  rule owVarsAll(Fa, `kore'Patterns`(P:KorePattern, Ps:KorePatterns)) => owVars(Fa, P) |Set owVarsAll(Fa, Ps)
  rule owVarsEls(_, .List) => .Set
  rule owVarsEls(Fa, ListItem(`kore'App`(_:KoreSymbolId, _:KoreSorts, Ps:KorePatterns)) L) => owVarsAll(Fa, Ps) |Set owVarsEls(Fa, L)
  rule owVarsEls(Fa, ListItem(_) L) => owVarsEls(Fa, L) [owise]
  rule subst(Th, `kore'ElemVar`(X:KoreId, S:KoreSort)) => {Th:Map [ `kore'ElemVar`(X, S) ]}:>KorePattern
    requires `kore'ElemVar`(X, S) in_keys(Th)
  rule subst(Th, `kore'App`(F:KoreSymbolId, Ss:KoreSorts, Ps:KorePatterns)) => `kore'App`(F, Ss, substAll(Th, Ps))
  rule subst(_, P:KorePattern) => P [owise]
  rule substAll(_, .KorePatterns) => .KorePatterns
  rule substAll(Th, `kore'Patterns`(P:KorePattern, Ps:KorePatterns)) => `kore'Patterns`(subst(Th, P), substAll(Th, Ps))

  // ---------------------------------------------------------------- 4b. a start with free variables (NONGROUND)
  //
  // A start that holds element variables, built of non-function heads matched structurally (ctorSym,
  // with or without constructor{}()) and injections (injApp) over them and nothing else (ngStart): no
  // function, hook, domain value or connective, so no evaluation reads a variable. At each valuation each variable denotes one element
  // (kk:t750-element-variable (2)), and the start one state there. What kore.k reads of it, and only
  // that, is the part of its run that is the same at every valuation and in every model:
  //   - a left side's variable binds any subterm, a variable among them, at every valuation alike;
  //   - a variable met twice by a left side (mergeSub) at two subterms U and W of the start: where
  //     both are ground, they are compared as before (match); where one is a variable Y and the other
  //     holds Y below the family's constructors, with or without injections along the written subsort
  //     relation between them (cycleIn), every sort on the path with no sort hook, the two are apart
  //     at every valuation (rules t710-generated-acyclic and t711-injection-inclusion, below; at a
  //     hooked sort the cycle is possible, FINFOLLOW2); any other pair is undecided,
  //     unsupported:nonground (split on where it is the one open verdict, rule
  //     [ng-split-verdict-varies]), as is a left side's application or domain value met at a
  //     variable (the match is that variable's value, which varies by valuation; not split on);
  //   - the state steps only where no verdict that bears is undecided, no rule of the run's sort
  //     with a requires matches (its requires would be judged at a valuation holding the variable),
  //     a rule matches, and every successor is ground or built as the start is over the start's
  //     variables (ngSteps); such a successor is read as the start is, by the same guards. A state
  //     with a free variable no rule applies to at any valuation, every verdict apart, is a final
  //     holding the start's variables, written with their names (rule ng-final-holds-start-var,
  //     NONGROUND1). Where the step varies by valuation the end is ruled (k-rust-a8's ruling of
  //     2026-11-30, ../SCHEMA.md 2.3, the finals row: it is read at each valuation of the start's
  //     free variables, a conditioned list over them). kore.k builds it where the one open verdict
  //     is a variable met twice that sameAt leaves undecided: the run splits on it, W2's predicate
  //     and W1's cut holding the start's variables free (rule [ng-split-verdict-varies],
  //     NONGROUND2), and each branch, a state under conditions, is read by the same guards (rule
  //     [ng-cond-state-guarded]). Every other case answers unsupported:nonground: a left side's
  //     application at a variable of the state, several open verdicts, a requires at a free state.
  rule ngStart(Sy, At, P:KorePattern) => fnTerm(Sy, At, P, true) andBool ngCtor(Sy, At, P)
  rule ngCtor(_, _, `kore'ElemVar`(_:KoreId, _:KoreSort)) => true
  rule ngCtor(Sy, At, `kore'App`(F:KoreSymbolId, .KoreSorts, Ps:KorePatterns)) => ctorSym(Sy, At, F) andBool ngCtors(Sy, At, Ps)
  rule ngCtor(Sy, At, `kore'App`(F:KoreSymbolId, `kore'Sorts`(S:KoreSort, Ss:KoreSorts), Ps:KorePatterns))
    => injApp(Sy, At, `kore'App`(F, `kore'Sorts`(S, Ss), Ps)) andBool ngCtors(Sy, At, Ps)
  rule ngCtor(_, _, _) => false [owise]
  rule ngCtors(_, _, .KorePatterns) => true
  rule ngCtors(Sy, At, `kore'Patterns`(P:KorePattern, Ps:KorePatterns)) => ngCtor(Sy, At, P) andBool ngCtors(Sy, At, Ps)

  // The start's valuation: each free variable its own element (begin, section 5).
  rule startVals(P:KorePattern) => selfVals(P, .Map)
  rule selfVals(`kore'ElemVar`(X:KoreId, S:KoreSort), M:Map) => M:Map [ `kore'ElemVar`(X, S) <- `kore'ElemVar`(X, S) ]
  rule selfVals(`kore'App`(_:KoreSymbolId, _:KoreSorts, Ps:KorePatterns), M) => selfValsAll(Ps, M)
  rule selfVals(_, M) => M [owise]   // ngStart admits no other form that holds a variable
  rule selfValsAll(.KorePatterns, M) => M
  rule selfValsAll(`kore'Patterns`(P:KorePattern, Ps:KorePatterns), M) => selfValsAll(Ps, selfVals(P, M))

  // A state the step reads with a free variable (explore, ngJudged): no undecided verdict that
  // bears, no requires, a least matched number, and every successor of that number read as the
  // start is (ngSucc). Such a successor U is subst(Th, R) for a matched rule: Th binds each
  // variable of the left side to a subterm of the state, so U's free variables are the state's,
  // hence the start's (a rule whose right side has a variable its left side lacks is not read,
  // allFormed). At each valuation of the start's variables U then denotes one element
  // where it is built as ngStart admits a start, constructor heads and injections over variables
  // (kk:t750-element-variable (2); its one-value facts are checked at the step, steppedWhy), and
  // the run goes on from it as from the start: explore reads it again here, its verdicts by the
  // same guards, so a verdict that varies by valuation keeps the ticket (k-rust-a8's per-valuation
  // ruling of 2026-11-30, ../SCHEMA.md 2.3's finals row: at every valuation the run steps the
  // start's element to U's). A ground successor is read as before. A successor that holds a
  // variable not the start's, or holds one below a function, a domain value or a connective (its
  // value would be computed from the variable's), stops the step at the ticket.
  // A state with a free variable that no rule reaches (noLeast), where no verdict that bears is
  // undecided and no rule with a requires matches, is a final holding the start's variables (rule
  // ng-final-holds-start-var, NONGROUND1). Every verdict is then apart, and apart at every valuation:
  // match gives apart only where no instance of the left side meets the state's constructors and
  // injections, whatever the variables' values (a left side's application or domain value at a
  // variable of the state is undecided, below; a variable met twice is apart only by cycleIn). So at
  // each valuation of the start's variables the state's one element (kk:t750-element-variable (2))
  // has no rule that applies, and it is a final configuration (kk:t06-final-configuration). The end
  // is read at each valuation (k-rust-a8's ruling of 2026-11-30, ../SCHEMA.md 2.3, the finals row):
  // the final is written as the state, the start's variables free and keeping their names
  // (CONDALPHA/ENDNORM: a start variable is one variable across the end's finals, and a final with
  // no binder is renamed nowhere). Its free variables are the start's: the start's own, or a
  // successor's, which ngSucc admits only so. An undecided verdict, or a matched requires, makes
  // ngSteps false: the end would vary by valuation, and the state is split where
  // [ng-split-verdict-varies] takes the verdict (ngJudged), else it answers the ticket.
  rule ngSteps(Sy, At, Vs, Res, least(I)) => relevantWhy(Res, least(I)) ==K noWhy andBool notBool ngPend(Res) andBool ngSuccs(Sy, At, Vs, Res, I)
  rule [ng-final-holds-start-var]: ngSteps(_, _, _, Res, noLeast) => relevantWhy(Res, noLeast) ==K noWhy andBool notBool ngPend(Res)
  rule ngPend(.List) => false
  rule ngPend(ListItem(pend(_, _, _, _)) _) => true
  rule ngPend(ListItem(_) Rs) => ngPend(Rs) [owise]
  rule ngSuccs(_, _, _, .List, _) => true
  rule ngSuccs(Sy, At, Vs, ListItem(res(J, matched(Th), R:KorePattern)) Rs, I) => ngSucc(Sy, At, Vs, subst(Th, R)) andBool ngSuccs(Sy, At, Vs, Rs, I)
    requires J ==Int I
  rule ngSuccs(Sy, At, Vs, ListItem(_) Rs, I) => ngSuccs(Sy, At, Vs, Rs, I) [owise]
  rule ngSucc(Sy, At, Vs, U:KorePattern) => freeVars(U, .Set) ==K .Set orBool (freeVars(U, .Set) <=Set Vs andBool ngStart(Sy, At, U))

  // A left side's application or domain value at a variable of the state: whether the variable's
  // element is in it varies by valuation. Tried before the collection, buffer and t764 rules.
  rule match(_, `kore'App`(_:KoreSymbolId, _:KoreSorts, _:KorePatterns), `kore'ElemVar`(_:KoreId, _:KoreSort))
    => undecided(unsupported(ticketNonGround())) [priority(25)]
  rule match(_, \dv { _:KoreSort } ( _:KoreString ), `kore'ElemVar`(_:KoreId, _:KoreSort))
    => undecided(unsupported(ticketNonGround())) [priority(25)]

  // Two subterms of the state a variable met twice binds (mergeSub): ground, compared by match,
  // unless one is a term of one value on a cycle the family's finiteness excludes (unnCycle, below);
  // with a variable, apart where one is a variable on such a cycle (cycleIn), else undecided.
  rule sameAt(Fa, U:KorePattern, W:KorePattern) => sameAtBy(freeVars(U, .Set) ==K .Set andBool freeVars(W, .Set) ==K .Set, Fa, U, W)
  // A valuation's value read as a KItem (CASTST2, k-rust-a8's ruling of 2026-12-04): mergeSub, the
  // one caller, passes Th[V] and Th2[V] on uncast. No text reaches this rule. V is a variable of
  // keysAmong(patVars(P), Th2) and mergeSub requires V in_keys(Th); both maps are matcher
  // valuations, whose every write at a key is a KorePattern: match's variable rule, frameMatch,
  // mergeSub's copy Th[V <- Th2[V]], and the .Map seeds. An argument of another sort would mean
  // that invariant broke: the invariant ticket, never apart or a match.
  rule sameAt(_, _, _) => undecided(unsupported(ticketOffSort())) [owise]
  rule sameAtBy(true, Fa, U:KorePattern, W:KorePattern) => sameGround(unnCycle(Fa, U, W), Fa, U, W)
  rule sameAtBy(false, Fa, U:KorePattern, W:KorePattern) => cycleVerdict(cycleIn(Fa, U, W) orBool cycleIn(Fa, W, U))
  // Two ground subterms U and W, one of which, Y, has exactly one value (valuesIn: each symbol's
  // one-value fact, as an unnamed value f() has by f's functional axiom, kk:t14-total-no-equation)
  // and is held strictly below the other on a path cycleIn reads (cycBelow, below: constructors of
  // a family and injections along the written subsort relation, every test on the path as for a
  // variable) (N3S4, 2026-12-10). cycleIn's argument shows that Y' = T has no solution for any
  // element Y' (kk:t710-ctor-terms-finite under its decided default generated, and through an
  // injection kk:t711-ctor-cycle-through-inj under its decided default injection-inclusion: no
  // element of a family is a proper subterm of itself), whatever the values of T's other subterms.
  // A universal statement holds at every element, so at Y's one element too (DECISIONS 2026-12-10,
  // N3S2 (3)), and both occurrences of Y are the one ground term, so they denote that one element:
  // in every model U and W share no element, apart (rule [t710-unnamed-value-acyclic]). Where Y
  // has no one-value fact (a residual, an application of a symbol with none) its denotation may hold
  // several elements, or none, and one of them may be the other's: the match decides as before.
  // The readings that leave the cycle open (t710's one-step, t711's injection-leaf) make cycAt give
  // false, so they reach match here as at a variable. Controls: native/controls/c5771-n1c-t710-
  // unnamed-cycle-ground (f() against s(f())) and c5772-n1c-t711-unnamed-cycle-inj-ground (through
  // inj), both {other}. Alternative (MUTATIONS.toml t710-unnamed-value-cycle-unread): the cycle
  // left unread at a ground term, so the match decides there, as before N3S4. The order of the
  // tests is cost only, each later one asked where the earlier holds: Y written strictly inside T
  // (heldBelow, comparing by value as cycBelow does), then the path (cycBelow, whose
  // family tests read the whole theory at each node), then Y's one value (valuesIn), since this is
  // asked at every ground pair a variable met twice binds. Each test is dispatched by a rule, not by
  // a short-circuiting andThenBool or orBool, so no test is an operand a backend may skip.
  rule unnCycle(Fa, `kore'App`(F:KoreSymbolId, Ss:KoreSorts, Ps:KorePatterns), T:KorePattern)
    => unnCyclePath(heldBelow(cxAtOf(Fa), `kore'App`(F, Ss, Ps), T), Fa, `kore'App`(F, Ss, Ps), T)
  rule unnCycle(_, _, _) => false [owise]
  rule unnCyclePath(true, Fa, Y:KorePattern, T:KorePattern) => unnCycleBy(cycBelow(Fa, Y, T, false), Fa, Y)
  rule unnCyclePath(false, _, _, _) => false
  rule [t710-unnamed-value-acyclic]: unnCycleBy(true, Fa, Y:KorePattern) => valuesIn(Fa, Y) ==K noWhy
  rule unnCycleBy(false, _, _) => false
  rule sameGround(true, _, _, _) => apart
  rule sameGround(false, Fa, U:KorePattern, W:KorePattern) => sameGroundBack(unnCycle(Fa, W, U), Fa, U, W)
  rule sameGroundBack(true, _, _, _) => apart
  // a8's merge of BURN-EQ and round 9 (R9-OVL-02): BURN-EQ's sameByLaw widens the comparison by
  // t406's laws, and round 9's sameElement then checks one value on both sides before the match binds.
  rule sameGroundBack(false, Fa, U:KorePattern, W:KorePattern) => sameElement(sameByLaw(Fa, U, W, match(Fa, U, W)), Fa, U, W)
  // t406 (5) and t17. Only S,S -> S carries the settled reversal
  // law from the mark alone (lawCommDecl). At S,S -> U the equation
  // is well sorted but open by (5)(ii), so leave the meet undecided.
  // Both sets must be singletons before binding the repeated variable.
  rule sameByLaw(facts(Fu, Di, In, At, Sy),
        `kore'App`(F:KoreSymbolId, .KoreSorts, `kore'Patterns`(X:KorePattern, `kore'Patterns`(Y:KorePattern, .KorePatterns))),
        `kore'App`(F, .KoreSorts, `kore'Patterns`(Y, `kore'Patterns`(X, .KorePatterns))), undecided(_))
    => matched(.Map)
    requires symHas(At, F, #token("comm", "KoreId")) andBool lawCommDecl(Sy:Map [ F ] orDefault F)
     andBool oneValueWhy(facts(Fu, Di, In, At, Sy), F) ==K noWhy
     andBool valuesIn(facts(Fu, Di, In, At, Sy), X) ==K noWhy andBool valuesIn(facts(Fu, Di, In, At, Sy), Y) ==K noWhy
  // At that identity, two distinct constructor constants apart by
  // the text remain apart under the unary head. t818Pair checks the
  // key and the root classes. No general injectivity follows.
  rule sameByLaw(facts(Fu, Di, In, At, Sy),
        `kore'App`(F:KoreSymbolId, .KoreSorts, `kore'Patterns`(`kore'App`(A:KoreSymbolId, .KoreSorts, .KorePatterns), .KorePatterns)),
        `kore'App`(F, .KoreSorts, `kore'Patterns`(`kore'App`(B:KoreSymbolId, .KoreSorts, .KorePatterns), .KorePatterns)), undecided(_))
    => apart
    requires identityAt(F) in Fu andBool t818Pair(F, A) in Fu andBool t818Pair(F, B) in Fu
     andBool apartWhy(facts(Fu, Di, In, At, Sy), A, B) ==K noWhy andBool A =/=K B
     andBool anyRootsFree(ListItem(A) ListItem(B), Fu, At)
  rule sameByLaw(_, _, _, M) => M [owise]
  // t17 (1). A successful ground comparison gives inclusion. Even equality of two
  // sets would allow independent choices at the two occurrences (c8402). Check
  // one value on both sides before merging, just as mergeSub does for identical
  // bindings. Disjointness needs no count and an undecided comparison stays so.
  rule sameElement(apart, _, _, _) => apart
  rule sameElement(undecided(A:Answer), _, _, _) => undecided(A)
  rule sameElement(M, Fa, U:KorePattern, W:KorePattern) => sameElementBy(worse(valuesIn(Fa, U), valuesIn(Fa, W)), M) [owise]
  rule sameElementBy(noWhy, M) => M
  rule sameElementBy(why(A:Answer), _) => undecided(A)
  rule cycleVerdict(true) => apart
  rule cycleVerdict(false) => undecided(unsupported(ticketNonGround()))

  // The split on a verdict that varies by valuation (NONGROUND2, rule [ng-split-verdict-varies]).
  // Take a state T with the start's free variables, and a left side L with no requires whose verdict
  // at T is the one open one where its number bears, undecided because L meets a variable twice at
  // two subterms of T that are not both ground and that cycleIn does not part (sameAt): r1
  // check(X, X) => found at check(Y, z) (native/controls/c2093-nonground-verdict-varies), or at
  // check(Y, s(Y)) at a sort with a sort hook (c2094, c2252; through an injection, c2184). At each
  // valuation of the start's variables T denotes one element (kk:t750-element-variable (2); the
  // step's one-value facts, kk:t400-ctor-functional's default one-value), and \exists X1 .. Xn. L
  // (L's variables bound, condBound) the union of L's instances, so at that valuation T is within
  // that union or shares no element with it: the argument of section 5b (kk:t423-unstated-fact-
  // conditional-end (6)(ii), (7)) holds at each valuation, where it held in each model at a ground
  // T. The end is read at each valuation of the start's variables (../SCHEMA.md 2.3, the finals row,
  // conditioned finals; k-rust-a8's per-valuation ruling of 2026-11-30): the run goes on from T
  // twice, as rule [t423-condnf-split] makes it, under W2's predicate \ceil(\and(\exists X. L, T))
  // with T's variables free, and cut by L (W1), the cut carried past a step by another rule as the
  // \not of that predicate ([t423-condnf-var-cut-steps], ../SCHEMA.md 2.3, "W1's cut, carried past
  // a step"). The predicate holds at a valuation exactly where the start's element meets L there;
  // so each branch states the step at the valuations it stands for, and the list, the same at every
  // valuation and in every model, denotes at each valuation that valuation's finals. Each branch is
  // read by section 4b's guards again (rule [ng-cond-state-guarded]): under W2 L is matched at the
  // valuation nobody names ([t14-condnf-decided]), so its right side must hold none of L's
  // variables (condRhsOk), and under W1 it is apart ([t13-condnf-cut-apart]).
  // Taken only where the verdict rests on the variable met twice alone: the left side's
  // applications meet no variable of T (ngCover; a left side's application or domain value at a
  // variable of T is the other undecided verdict of section 4b, not split here), and the gates of
  // section 5b's split hold (condTaken, condRhsOk, splitRead, and no unread sentence left in the
  // List [t423-condnf-nojunk-apart] leaves, unreadBearsOn, the same gate as rule
  // [t423-condnf-var-split]'s and with the same arguments: an unread sentence, or a no-junk
  // sentence with no base, an over-count not excluded or a read sentence at its sort the
  // establishment does not cover, may leave the text no model whatever the valuation; the state's
  // conditions not deciding it, condKnown). No other verdict where the
  // number bears is open and no matched rule has a requires (ngPend), as ngSteps reads them.
  rule ngSplit(Cx, Sg, Rs, T:KorePattern, Res, Lo)
    => ngSplitIf(notBool ngPend(Res) andBool openVerdicts(Res, Lo) ==Int 1 andBool relevantWhy(Res, Lo) ==K why(unsupported(ticketNonGround())),
                 Cx, Sg, Rs, T, Lo)
  rule ngSplitIf(true, Cx, Sg, Rs, T:KorePattern, Lo) => ngSplitAt(Cx, Sg, Rs, T, Lo)
  rule ngSplitIf(false, _, _, _, _, _) => noSplit
  rule ngSplitAt(_, _, .List, _, _) => noSplit
  rule ngSplitAt(Cx, Sg, ListItem(rl(I, L:KorePattern, R:KorePattern)) Rs, T:KorePattern, Lo)
    => splitOne(ngSplitRule(relevantAt(I, Lo), Cx, Sg, L, R, T), ngSplitAt(Cx, Sg, Rs, T, Lo))
  rule ngSplitAt(Cx, Sg, ListItem(_) Rs, T:KorePattern, Lo) => ngSplitAt(Cx, Sg, Rs, T, Lo) [owise]   // the rules are rl's: not reached
  rule ngSplitRule(true, Cx, Sg, L:KorePattern, R:KorePattern, T:KorePattern) => ngSplitWhere(Cx, Sg, L, R, T, match(cxFa(Cx), lhsTerm(L), T))
  rule ngSplitRule(false, _, _, _, _, _) => noSplit
  rule ngSplitWhere(_, _, _, _, _, matched(_)) => noSplit
  rule ngSplitWhere(_, _, _, _, _, matchedAll(_)) => noSplit
  rule ngSplitWhere(_, _, _, _, _, apart) => noSplit
  rule [ng-split-verdict-varies]: ngSplitWhere(Cx, Sg, L:KorePattern, R:KorePattern, T:KorePattern, undecided(A:Answer))
    => ngSplitTake(A ==K unsupported(ticketNonGround())
                   andBool condTaken(L) andBool condRhsOk(L, R) andBool ngCover(lhsTerm(L), T)
                   andBool splitRead(Cx, lhsTerm(L), T)
                   andBool gatePass(Cx, lhsTerm(L), T),
                   Cx, Sg, lhsTerm(L), T, A)
  rule ngSplitTake(true, Cx, Sg, L:KorePattern, T:KorePattern, A:Answer) => ngSplitBy(stateSort(cxSy(Cx), T), Sg, L, T, A)
  rule ngSplitTake(false, _, _, _, _, _) => noSplit
  rule ngSplitBy(condSortOf(S:KoreSort), Sg, L:KorePattern, T:KorePattern, A:Answer) => ngSplitKnown(condKnown(condsOf(Sg), S, L, T), L, S, A)
  rule ngSplitBy(noCondSort, _, _, _, _) => noSplit
  rule ngSplitKnown(false, L:KorePattern, S:KoreSort, A:Answer) => split(L, S, A)
  rule ngSplitKnown(true, _, _, _) => noSplit
  // A left side whose applications meet no variable of T: walked with T, a ground subterm of T holds
  // no variable to meet, and a variable of L covers the subterm it meets; an application of L meets
  // one of T's head, argument by argument; at a variable of T, or at another head over a variable,
  // it does not (the latter kept out, not read).
  rule ngCover(L:KorePattern, T:KorePattern) => ngCoverAt(freeVars(T, .Set) ==K .Set, L, T)
  rule ngCoverAt(true, _, _) => true
  rule ngCoverAt(false, `kore'ElemVar`(_:KoreId, _:KoreSort), _) => true
  rule ngCoverAt(false, `kore'App`(F:KoreSymbolId, Ss:KoreSorts, Ps:KorePatterns), `kore'App`(G:KoreSymbolId, Gs:KoreSorts, Ts:KorePatterns))
    => ngCoverApp(F ==K G andBool Ss ==K Gs, Ps, Ts)
  rule ngCoverAt(false, `kore'App`(_:KoreSymbolId, _:KoreSorts, _:KorePatterns), `kore'ElemVar`(_:KoreId, _:KoreSort)) => false
  rule ngCoverAt(_, _, _) => false [owise]   // a left side's \dv or connective, or a state's other form, over a variable: not read
  rule ngCoverApp(true, Ps:KorePatterns, Ts:KorePatterns) => ngCoverAll(Ps, Ts)
  rule ngCoverApp(false, _, _) => false
  rule ngCoverAll(.KorePatterns, .KorePatterns) => true
  rule ngCoverAll(.KorePatterns, `kore'Patterns`(_:KorePattern, _:KorePatterns)) => false
  rule ngCoverAll(`kore'Patterns`(_:KorePattern, _:KorePatterns), .KorePatterns) => false
  rule ngCoverAll(`kore'Patterns`(P:KorePattern, Ps:KorePatterns), `kore'Patterns`(T:KorePattern, Ts:KorePatterns)) => ngCover(P, T) andBool ngCoverAll(Ps, Ts)

  // cycleIn(Fa, Y, T): Y is a variable that T holds strictly below a path of symbols each of which is
  // a constructor of a family (cycFam) or an injection along the written subsort relation (cycInj),
  // at least one a constructor, no constructor's result sort or injection's target sort on it has
  // domain values (cycUnhooked, below), and each such symbol's terms are parted from the injections
  // into that sort, at an injection inj{A,B} at B, at each sort strictly between A and B and at
  // each sort below B beside A with a sort below both (cycInjParted, cycInjFree, cycMidFree,
  // below). Then Y = T has no solution:
  //   - kk:t710-ctor-terms-finite, parameter constructor-terms-finite, default generated (KCore's
  //     registry): every element of each sort of a family is the value of a finite term of the
  //     family's constructors, and with no confusion no element is a proper subterm of itself, so an
  //     equation X = c(..., X, ...) at a constructor c of the family has no solution (the reading's
  //     consequence). Generation is this reading's own statement, a decided default taken (native/
  //     DEFAULTS.toml): kk:t396-ctor-attribute-alone's constructors-unless-equated states no junk,
  //     "every element of the sort built by one of the symbols", the one-step pattern, which gives
  //     no acyclicity. A constructor of the family is one the constructors property holds of, under
  //     kk:t396-ctor-attribute-alone's default constructors-unless-equated a symbol that carries
  //     constructor{}() and is no unit or law cell (ctorOneWay), declared by a symbol sentence (cycDecl),
  //     SortK{}'s kseq and dotk among them since K170 (DEEPREVIEW Q48 (a): K's sequences' finiteness,
  //     kk:t104-kseq-attributes's point (c), is carried by their constructor{}() under these defaults). No confusion is what gives acyclicity
  //     (t710 (1)), so the sort of each constructor on the path must hold no symbol that carries
  //     constructor{}() and is such a cell (cycSortClean): such a symbol's terms may share an
  //     element with another constructor's, and finiteness alone excludes no cycle there. The
  //     alternative one-step (mutation t710-one-step-taken: the rule gives false) states neither
  //     finiteness nor acyclicity: the verdict is undecided.
  //   - kk:t711-ctor-cycle-through-inj, parameter constructor-cycle-through-injection, default
  //     injection-inclusion (KCore's registry): under generated the finite construction passes
  //     through an injection inj{A,B} along the written subsort relation, the closure of the subsort
  //     axioms (subBelow, section 18), inj{A,B}(v) being v taken as an element of B, so the cycle
  //     X = c(..., inj{A,B}(... X ...), ...) has no solution where c is a constructor of the family.
  //     An injection at an unwritten pair, and a cycle through injections alone, are outside it (t711
  //     (7)): the path holds a constructor, and the pair is in the closure. The alternative
  //     injection-leaf (mutation t711-injection-leaf-taken: the rule gives false) stops the
  //     construction at the injection: the verdict is undecided.
  // A cycle below a function, a collection, a domain value or a connective is not read (t711 (7)).
  rule cycleIn(Fa, `kore'ElemVar`(X:KoreId, S:KoreSort), T:KorePattern) => cycBelow(Fa, `kore'ElemVar`(X, S), T, false)
  rule cycleIn(_, _, _) => false [owise]
  rule cycBelow(_, Y:KorePattern, `kore'ElemVar`(X:KoreId, S:KoreSort), C:Bool) => C andBool Y ==K `kore'ElemVar`(X, S)
  // Y met as a subterm, Y a ground application of one value (unnCycle, sameAt's ground case): the
  // path's end, as the variable is in the rule above. A variable Y never equals an application, so
  // the rule leaves cycleIn's walk as it was.
  rule cycBelow(Fa, Y:KorePattern, `kore'App`(F:KoreSymbolId, Ss:KoreSorts, Ps:KorePatterns), C:Bool) => C
    requires sameReadTerm(cxAtOf(Fa), Y, `kore'App`(F, Ss, Ps)) [priority(45)]
  rule cycBelow(Fa, Y:KorePattern, `kore'App`(F:KoreSymbolId, Ss:KoreSorts, Ps:KorePatterns), C:Bool)
    => cycAt(cycFam(Fa, F) andBool Ss ==K .KoreSorts, cycInj(Fa, F, Ss), Fa, Y, Ps, C)
  rule cycBelow(_, _, _, _) => false [owise]
  rule [t710-generated-acyclic]: cycAt(true, _, Fa, Y:KorePattern, Ps:KorePatterns, _) => cycArgs(Fa, Y, Ps, true)
  rule [t711-injection-inclusion]: cycAt(false, true, Fa, Y:KorePattern, Ps:KorePatterns, C:Bool) => cycArgs(Fa, Y, Ps, C)
  rule cycAt(false, false, _, _, _, _) => false
  rule cycArgs(_, _, .KorePatterns, _) => false
  rule cycArgs(Fa, Y:KorePattern, `kore'Patterns`(P:KorePattern, Ps:KorePatterns), C:Bool) => cycBelow(Fa, Y, P, C) orBool cycArgs(Fa, Y, Ps, C)
  // A member F (T396MEM) is a constructor of the family where its one way is written (F in the
  // one-way Set): the attribute states none of it, a written sentence does; its apartness from the
  // sort's other constructors is cycSortClean's test, F being one of them. Or where t407's
  // overload-equal states it (OVLATTR, cycOvlFree below: a member of a closed, clean family).
  rule cycFam(facts(Fu, Di, In, At, Sy), F:KoreSymbolId)
    => (ctorOneWayAt(Fu, At, F) orBool (ctorOneWay(Fu, At, F)
                                         andBool (F in In orBool cycOvlFree(facts(Fu, Di, In, At, Sy), F, resultIn(Sy:Map [ F ] orDefault F)))))
       andBool cycDecl(Sy:Map [ F ] orDefault F)
       andBool cycSortClean(resSymsAt(Sy, At, resultIn(Sy:Map [ F ] orDefault F)), facts(Fu, Di, In, At, Sy), resultIn(Sy:Map [ F ] orDefault F))
       andBool cycUnhooked(At, resultIn(Sy:Map [ F ] orDefault F))
       andBool cycInjParted(facts(Fu, Di, In, At, Sy), F, resultIn(Sy:Map [ F ] orDefault F))
    requires F in_keys(Sy)
  rule cycFam(_, _) => false [owise]
  // A symbol or hooked-symbol sentence (the keyword states nothing: KEYWORD-UNREAD, kore-validate.k
  // "signature by name"; before, a hooked-symbol was left out), not an alias sentence, at any result sort, SortK{} included:
  // kseq and dotk carry constructor{}() in every kompiled text, and under kk:t396-ctor-attribute-alone's
  // decided constructors-unless-equated that attribute states SortK{}'s no junk, which t710's generated
  // reads as generation by finite constructor terms, so every element of SortK{} is a finite sequence
  // and kk:t104-kseq-attributes's point (c) is carried by the written attribute under the decided
  // defaults (k-rust-a8, 2026-12-11, DEEPREVIEW Q48 (a), R029a-01, K170). Before K170 SortK{} was left
  // out here (ctorDecl, since ca09a1800c), citing t104 (c) as unstated by the written KORE; that holds
  // only under readings off those defaults (t104's stated-laws-only). The alternative, taken
  // (MUTATIONS.toml t710-generated-at-k-unread): SortK{} left out again, the verdict undecided there.
  rule [t710-generated-at-k]: cycDecl(sym(_, _, _:KoreSort, _:Bool)) => true   // either keyword (KEYWORD-UNREAD)
  rule cycDecl(_) => false [owise]   // an alias sentence
  rule cycInj(facts(Fu, Di, In, At, Sy), F:KoreSymbolId, `kore'Sorts`(A:KoreSort, `kore'Sorts`(B:KoreSort, .KoreSorts)))
    => injSym(Sy, At, F) andBool subBelow(A, B) in Fu andBool cycSortClean(resSymsAt(Sy, At, B), facts(Fu, Di, In, At, Sy), B)
       andBool cycUnhooked(At, B) andBool cycInjFree(facts(Fu, Di, In, At, Sy), B)
       andBool cycMidFree(facts(Fu, Di, In, At, Sy), A, B, writtenPairs(At))
  rule cycInj(_, _, _) => false [owise]
  // The injections into a sort on the path (CYCINJ, 2026-12-05, from PROBEC's finding). The
  // acyclicity above rests on a least term argument: a least y with y = T, Y held properly in T, is
  // the value of a finite term of the generators, and each element on the path must be the value of
  // a term headed by the path's symbol at that place, or the argument gives no smaller term. Under
  // kk:t396-ctor-attribute-alone's constructors-unless-equated the no junk at a sort S counts as
  // generators (t396 (14)) S's symbols carrying constructor{}() (cycSortClean's test, those heading an
  // equation included), the members of the overload families of result S (cycMemberOpen,
  // cycWrittenFree), the domain values where S has them (cycUnhooked), and the injections
  // inj{A,S}(v) along the written subsort relation. Nothing but a stated fact parts a constructor's
  // terms from an injected element: native/controls/c5320 (two sortInjection{}() symbols) and c5321
  // (s carrying anywhere{}()) each have a model with s(inj(a)) = inj(a), every element a finite term
  // of the generators (inj(a) is one), keeping every sentence, the no junk and generated, so
  // y = s(y) has a solution there. The facts that part them:
  //   - at a constructor c of result S on the path (cycInjParted, rule [t710-injections-parted]):
  //     S has no sort below it in the closed written relation (sortHasBelow, section 18: no injected
  //     element at all); or kk:t401-inj-ctor-distinct (1) states c's terms apart from inj{A,S}(v) for
  //     every A strictly below S: c selected by its scope test at S (t401Selected, section 18), S not
  //     below itself (a subsort cycle through S puts a sort below S that S is below too, where (1)
  //     says nothing, injCtorApart's own test), and the text declaring exactly one sortInjection{}()
  //     symbol (injSymIn's someSym: with several, which one t401 speaks of is unstated,
  //     kk:t841-several-sort-injections [ruling] (4)), the condition apartAt reads t401 under (rule
  //     [t401-inj-ctor-apart]); or c is a member whose apartness from the injections t407's
  //     overload-equal states (cycOvlFree, which asks one injection symbol or no sort below S
  //     itself); a member whose one way is written keeps S clean only with no sort below S
  //     (cycWrittenFree's cycOthersApart), so this adds nothing there;
  //   - at an injection inj{A,B} on the path (cycInjFree, rule [t711-injection-parted]): the element
  //     inj{A,B}(w) must have no term headed by another generator of B, so every symbol of result B
  //     carrying constructor{}() is one t401's scope test selects at B, or a member t407 states apart
  //     (cycOvlFree), with one sortInjection{}() symbol and B not below itself; B's members and
  //     equated constructors are cycSortClean's, B's domain values cycUnhooked's. In c2091's text
  //     with a constant b of B carrying anywhere{}() (native/controls/c5363), b = inj(e) and
  //     c(inj(e)) = e is a model (e = c(b()) a finite term), so y = c(inj(y)) has a solution there;
  //   - at each sort M strictly between A and B in the closed written relation (cycMidFree, rule
  //     [t711-mid-sorts-parted]; CYCMID, 2026-12-05, from CYCINJ's finding): inj{M,B} is a generator
  //     of B too (t396 (14)), and by the triangle at A < M < B (kk:t399-inj-coherence-convention)
  //     inj{A,B}(w) is inj{M,B}(m) with m = inj{A,M}(w), the one such m (under t711's
  //     injection-inclusion inj{M,B}(m) is m taken as an element of B). So m, too, must have no term
  //     headed by another generator of M, and M is tested as B is: every symbol of result M carrying
  //     constructor{}() selected by t401's scope test at M (kk:t401-inj-ctor-distinct (1) at the pair
  //     A < M: one sortInjection{}() symbol, which cycInjFree asks, and M not below itself, so not
  //     below A) or a member t407 states apart (cycOvlFree), M clean (cycSortClean) and with no
  //     domain values (cycUnhooked). A sort strictly between A and M is strictly between A and B,
  //     tested by the same rule, so the injections into M along the path are read there. In c2091's
  //     text with A < M < B and a constant d of M carrying anywhere{}() (native/controls/c5364),
  //     d = inj{A,M}(e) and c(inj{A,B}(e)) = e is a model (e = c(inj{M,B}(d())) a finite term,
  //     every sentence, the no junk and generated kept), so y = c(inj(y)) has a solution there.
  //     The mid sorts are read from the written pairs (writtenPairs): each M above A is the upper
  //     sort of a written pair (section 18's sortHasBelow), so no M is missed, a symbol-less one
  //     with domain values included.
  // Of the other injections into B, inj{A',B}(v') with A' not A: A' strictly between A and B is
  // cycMidFree's (above). A' below A gives inj{A,B}(inj{A',A}(v')) by the triangle, an injected
  // element at A, which the tests at the path's symbol of result A read (a constructor's
  // cycInjParted; an injection's own cycInjFree and cycMidFree at its target A). A' with no sort at
  // or below both A and A' is parted from A by kk:t401-inj-ctor-distinct (2) (one sortInjection{}()
  // symbol, which cycInjFree asks; section 16's rule [t401-inj-inj-apart]). The rest:
  //   - A' beside A, neither below nor above it, with a sort at or below both (cycMidOrSib, rule
  //     [t711-sibling-sorts-parted]; CYCSIB, 2026-12-05, from CYCMID's note): t401 says nothing of
  //     the two injections there (its (3): the images meet at the common lower sorts' elements),
  //     and kk:t831-inj-ctor-common-lower (2) leaves unruled whether they meet elsewhere, so
  //     inj{A,B}(w) may be inj{A',B}(m) for an m of A' that no fact relates to w, and m must have no
  //     term headed by a generator of A' that leads off the path. A' is tested as a mid sort is
  //     (cycMidAt). A constructor g of A' that t401's scope test selects at A' is parted by t831 (1)
  //     at S1 = A', S2 = A (A' not below or equal to A): inj{A',B}(g(..)) holds no element of
  //     inj{A,B}(w), whatever w. A''s domain values and equated constructors are cycUnhooked's and
  //     cycSortClean's. An injected element inj{Z,A'}(v) is inj{Z,B}(v) by the triangle at
  //     Z < A' < B, with Z below or equal to A (an injected element at A, read as above), beside A
  //     with a common lower sort (Z is the upper sort of a written pair below B, tested by this
  //     rule), or with none (t401 (2)); Z is never above A, A' not being above A. In
  //     native/controls/c5367 (D < A, D < M, A < B, M < B; z and c(B) of D; A symbol-less; d of M
  //     carrying anywhere{}(); the start check(Y, inj{D,A}(c(inj{A,B}(Y))))) the interpretation
  //     D = {z_0, z_1, .., e}, d = inj{D,M}(e), c(inj{D,B}(z_n)) = z_(n+1), c(inj{D,B}(e)) = e keeps
  //     every sentence, the no junk and generated (e = c(inj{M,B}(d())) a finite term), and
  //     y = inj{D,A}(e) is inj{D,A}(c(inj{A,B}(y))): t831 (1) is silent, A holding no production
  //     and d outside t401's scope. Before CYCSIB the reader answered {other} there. In c5368, the
  //     same text with d carrying constructor{}() alone, t831 (1) at M parts d, and {other} stays.
  //     The test is coarser than the facts where w is the value of a term of a constructor that
  //     t401's scope test selects at A: t831 (1) at S1 = A parts inj{A,B}(c(..)) from every
  //     inj{A',B}(v'). The reader does not see which symbol builds w (where the injection's argument
  //     is Y it is the cycle's top), so it splits there too: native/controls/c5366 (c5364's text
  //     with M beside A above a symbol-less D, the start check(Y, c(inj{A,B}(Y)))) has no solution
  //     in any model, and its end is the conditioned list, sound, whose condition no model meets.
  //   - Since CYCSIB2, t831 (1)'s two other conditions are read too (cycSibAt, below): B is not
  //     SortK{} (its [ruling] (1) asks S not K), and A' holds no overload member, which t831 (1)
  //     leaves out and t407's overload-equal parts only from the injections into A' (enough at a
  //     mid sort, where inj{A,B}(w) is an injected element of M, but beside A it says nothing of
  //     inj{A,B}(w)). Before CYCSIB2 both were open points, and both gave {other} where a model
  //     keeps the cycle (native/controls/c5430, c5431, c5432).
  // Where these do not hold the reader decides nothing and section 4b splits on the unstated fact,
  // the conditioned list every model satisfies. Alternatives (MUTATIONS.toml): the rules give true
  // (cycinj-ctor-injections-unparted, cycinj-inj-target-unparted, cycmid-mid-sorts-unparted), or
  // the sorts beside A untested (cycsib-sibling-sorts-unparted), or tested without t831 (1)'s
  // S not K (cycsib2-target-k-parted) or with members read as at a mid sort
  // (cycsib2-sibling-member-parted).
  rule [t710-injections-parted]: cycInjParted(facts(Fu, Di, In, At, Sy), F:KoreSymbolId, S:KoreSort)
    => subNone(Fu, S)
       orBool (t401Selected(Sy, At, Fu, F, S) andBool subAsk(Fu, S, S) ==K subNo andBool cycOneInj(injSymIn(At, symIds(At))))
       orBool cycOvlFree(facts(Fu, Di, In, At, Sy), F, S)
  rule [t711-injection-parted]: cycInjFree(facts(Fu, Di, In, At, Sy), B:KoreSort)
    => cycOneInj(injSymIn(At, symIds(At))) andBool subAsk(Fu, B, B) ==K subNo
       andBool cycCtorsSelected(facts(Fu, Di, In, At, Sy), B, resSymsAt(Sy, At, B))
  rule cycCtorsSelected(_, _, .List) => true
  // A constructor H whose result is a sort variable is a symbol of B at its instance B (varCtor, rule
  // [varfix-var-ctor-instance]), so it is asked t401's scope test as one declared at B. t401Decl
  // selects no declaration with a sort parameter and cycOvlFree no symbol of another declared result,
  // so B is never parted beside such an H: native/controls/c5563 (b{R}() : R carrying anywhere{}(),
  // which t401 leaves out at every instance; b{B} = inj(e), c(inj(e)) = e is a model, so {other} was
  // wrong).
  // The test is read only at an H carrying constructor{}() of B (cycCtorsSelBy's true: symHas(.., H,
  // constructor) and cycResIs(Sy, H, B) or varCtor(At, Sy, H)), as cycSortClean's: at any other H its
  // first disjunct is notBool of a conjunction holding a false operand, so true, and the other disjuncts (t401Selected, cycOvlFree: total functions of
  // values, so defined; ANDSC3, ANDSC4) leave the disjunction true, and true andThenBool R is R. So a
  // symbol of another sort costs the walk one test (review r18 inv-triage, insert-unused-declarations).
  // Cost only; no value changes.
  rule cycCtorsSelected(facts(Fu, Di, In, At, Sy), B:KoreSort, ListItem(H:KoreSymbolId) L)
    => cycCtorsSelBy(symHas(At, H, #token("constructor", "KoreId")) andThenBool (cycResIs(Sy, H, B) orBool varCtor(At, Sy, H)), facts(Fu, Di, In, At, Sy), B, H, L)
  rule cycCtorsSelBy(false, Fa:Facts, B:KoreSort, _, L) => cycCtorsSelected(Fa, B, L)
  rule cycCtorsSelBy(_, Fa:Facts, B:KoreSort, _, L) => cycCtorsSelected(Fa, B, L) [owise]   // not reached: cycCtorsSelected passes facts(..)
  rule [varfix-ctors-selected-instance]: cycCtorsSelBy(true, facts(Fu, Di, In, At, Sy), B:KoreSort, H:KoreSymbolId, L)
    => (notBool (symHas(At, H, #token("constructor", "KoreId")) andBool (cycResIs(Sy, H, B) orBool varCtor(At, Sy, H)))
        orBool t401Selected(Sy, At, Fu, H, B) orBool cycOvlFree(facts(Fu, Di, In, At, Sy), H, B))
       andThenBool cycCtorsSelected(facts(Fu, Di, In, At, Sy), B, L)
  rule cycCtorsSelected(Fa:Facts, B:KoreSort, ListItem(_) L) => cycCtorsSelected(Fa, B, L) [owise]
  rule cycOneInj(someSym(_:KoreSymbolId)) => true
  rule cycOneInj(_) => false [owise]
  // The sorts M strictly between A and B (CYCMID, the comment above), and since CYCSIB the sorts M
  // below B beside A with a sort at or below both (cycMidOrSib): each written pair's upper sort M
  // with M < B in the closed relation and one of the two is tested; a sort met at several pairs is
  // tested at each, the same Bool. This enumeration is exhaustive only with a closed
  // lower cone at B. cycInjFree requires subNo at B,B, so subOpen fails at B
  // and every chain into B is written ground (section 18). Otherwise a schema
  // A < M{X} can hide M{A} on a path into B (R8B-05, c8115).
  // A sort beside A (not above it) is tested by cycSibAt besides
  // (CYCSIB2, below cycMidAt).
  rule cycMidFree(_:Facts, _:KoreSort, _:KoreSort, .List) => true
  rule cycMidFree(facts(Fu, Di, In, At, Sy), A:KoreSort, B:KoreSort, ListItem(subPair(_:KoreSort, M:KoreSort)) L:List)
    => (subAsk(Fu, M, B) ==K subNo orBool notBool cycMidOrSib(Fu, A, M)
        orBool (cycMidAt(facts(Fu, Di, In, At, Sy), M) andBool (subBelow(A, M) in Fu orBool cycSibAt(facts(Fu, Di, In, At, Sy), B, M))))
       andThenBool cycMidFree(facts(Fu, Di, In, At, Sy), A, B, L)
  rule cycMidFree(Fa:Facts, A:KoreSort, B:KoreSort, ListItem(_) L:List) => cycMidFree(Fa, A, B, L) [owise]
  // M strictly above A (a mid sort), or M beside A (CYCSIB): M not A, not below A, and a sort at or
  // below both (commonBelow, section 18), where kk:t401-inj-ctor-distinct (2) does not part
  // inj{M,B} from inj{A,B} (the comment above, "A' beside A"). The second disjunct holds at a sort
  // above A too (A is at or below both); the first keeps a subsort cycle through A and M, where M
  // is below A as well, among the mid sorts, as CYCMID read it.
  rule [t711-sibling-sorts-parted]: cycMidOrSib(Fu:Set, A:KoreSort, M:KoreSort)
    => subBelow(A, M) in Fu
       orBool (M =/=K A andBool subAsk(Fu, M, A) ==K subNo andBool commonBelow(A, M) in Fu)
  rule [t711-mid-sorts-parted]: cycMidAt(facts(Fu, Di, In, At, Sy), M:KoreSort)
    => subAsk(Fu, M, M) ==K subNo andBool cycUnhooked(At, M)
       andBool cycSortClean(resSymsAt(Sy, At, M), facts(Fu, Di, In, At, Sy), M)
       andBool cycCtorsSelected(facts(Fu, Di, In, At, Sy), M, resSymsAt(Sy, At, M))
  // CYCSIB2 (2026-12-05, KCore's ruling of that day on CYCSIB's two open points): at a sort M beside
  // A, not above it, cycMidAt's test is not enough. There it parts M's generators from the injected
  // elements of M (t401 (1) at a selected constructor, t407's overload-equal at a member), but
  // inj{A,B}(w) is no injected element of M, and the one fact that parts inj{M,B}(g(..)) from it is
  // kk:t831-inj-ctor-common-lower (1) at S = B, S1 = M, which states it only where its conditions hold
  // (cycSibAt):
  //   - S not K (rule [t831-sibling-target-not-k]). kk:t401-inj-ctor-distinct reason (5) puts S = K
  //     out of the projection's scope (K is not below KItem; its elements are sequences built by K's
  //     own constructors), and t831 (1) asks the same. In native/controls/c5430 (c5366's text with
  //     B = SortK{} and d of M carrying constructor{}() alone, the start check(Y, c(inj{A,K}(Y)))) the
  //     interpretation inj{A,K}(e) = inj{M,K}(d()), e = c(inj{M,K}(d())) a finite term, keeps every
  //     sentence, t401 (1) at D < A and D < M, the no junk and generated (t401 (2) at A, M < K is
  //     silent, D being below both), and y = e is c(inj{A,K}(y)). Before CYCSIB2 the reader answered
  //     {other} there. The refusal at B = K is sound whether or not the text declares constructors of
  //     result K: it only gives up a verdict, and section 4b's conditioned list holds in every model.
  //     Elsewhere at K: cycInjFree at B = K and cycMidAt at a mid or sibling sort that is K accept no
  //     selected constructor of result K (t401Selected is false at K), and since CYCSIB3 no member of
  //     result K with a sort below K either (cycOvlFree's S not K, rule
  //     [t407-overload-equal-cycle-member]: t407's overload-equal states inj{S',S} apart only at S not
  //     SortK). t401 (2) at a common upper sort K (two sorts with no common lower sort) parts the two
  //     injections there, rightly: t401 (6) writes (2)'s sentence at every pair of the closed relation
  //     with no common lower sort and says none of (1)'s exclusions bears on (2).
  //   - c not overloaded (rule [t831-sibling-no-member]): t831 (1)'s scope is t401 [ruling.kore] (4)'s
  //     test, which leaves out every symbol named by a symbol-overload{}() attribute.
  //     kk:t396-ctor-attribute-alone states no member's no confusion, and t407's overload-equal
  //     (kk:t407-overload-uncovered) parts a member's terms from another member's, from a constructor
  //     of M outside every family and from inj{S',M}(v), S' below M: all at M, none of them
  //     inj{M,B}(P(x)) against inj{A,B}(w). In native/controls/c5431 (D < A, D < M, A < B, M < B; z of
  //     D; the closed families {Qa, c} of A and {Qm, L} of M by symbol-overload{}() alone, c and L
  //     carrying constructor{}(); the start check(Y, c(z(), inj{A,B}(Y)))) the interpretation
  //     inj{A,B}(e) = inj{M,B}(L(z())), e = c(z(), inj{M,B}(L(z()))) a finite term, keeps every
  //     sentence, t407's enumerated statements, the no junk and generated, and y = e is
  //     c(z(), inj{A,B}(y)); and in c5432, the same with L carrying anywhere{}() and no constructor{}()
  //     (M then has no no junk at all; L read by cycSortClean through cycMemberOpen, not by
  //     cycCtorsSelected). So any member of result M that is a non-function head leaves M unparted,
  //     whether or not it carries constructor{}(). Where w is a selected constructor's term at A,
  //     t831 (1) from A's side parts it whatever M holds (c5366); the reader does not see w's head, so
  //     it refuses there too, the conditioned list.
  //     The projection t407's overload-equal names adds no sentence (KCore, 2026-12-05): the reading
  //     writes only t401 (1)'s shape, a member's uncovered term apart from inj{S',S}(v) into its own
  //     result sort, and t831 (1) excludes every symbol-overload{}()-named symbol by its own scope
  //     test. t831 (2) shows the gap: with the common lower sort D, t401 (1)'s shape plus coherence
  //     and injectivity part inj{A,B}(c(x)) only from D's image in B, and inj{M,B}(L(z)) lies outside.
  // A sort above A (A < M) is a mid sort, where cycMidAt's parting from M's injected elements is the
  // fact needed, and is not tested here. Alternatives (MUTATIONS.toml): cycsib2-target-k-parted (S not
  // K unread) and cycsib2-sibling-member-parted (members at a sibling read as at a mid sort).
  // A third condition of cycSibAt, M's no junk stated (KDCYCSIBMEM, rule
  //     [t396-sibling-nojunk-stated]; mutation kdcycsibmem-sibling-nojunk-unread): a symbol of result M
  //     carries constructor{}(). t831 (1) parts inj{M,B}(g(..)) from inj{A,B}(w) only at a generator
  //     g of M, so the sibling is parted only where every element of M is a generator's term or an
  //     injected element, the no junk. kk:t396-ctor-attribute-alone states it at a sort with a symbol
  //     carrying the attribute; at a sort with none, M need only be non-empty (KCore, 2026-12-05, as
  //     c5432's end reads it), and M may hold an element m with inj{M,B}(m) = inj{A,B}(e) whatever
  //     M's symbols are. Which members are generators bears only where the no junk is stated: under
  //     KCore's narrowed ruling of 2026-12-05 a member carrying function{}() or a hook is none, so
  //     cycSibNoMember's ctorSym gate stays. In native/controls/c5494-kdcycsibmem-sibling-function-
  //     symbol-no-junk-unstated-conditioned (c5432 with M's family replaced by one L : D -> M carrying
  //     function{}()) M has no member, every member test passed, and the run answered {other}, a
  //     wrong value: L(ζ) = m, e = c(ζ, inj{M,B}(m)) keeps every sentence and has the cycle. Not read:
  //     a written no-junk sentence at M (a sort with no constructor{}() symbol and a written \or of
  //     generators); the reader refuses there too, which only gives up a verdict.
  rule [t831-sibling-target-not-k]: cycSibAt(Fa:Facts, B:KoreSort, M:KoreSort)
    => B =/=K `kore'Sort'App`(#token("SortK", "KoreId"), .KoreSorts) andBool cycSibNoJunk(Fa, M) andBool cycSibPlain(Fa, M)
  rule [t396-sibling-nojunk-stated]: cycSibNoJunk(facts(_, _, _, At, Sy), M:KoreSort) => cycSibCtorIn(At, Sy, M, resSymsAt(Sy, At, M))
  rule cycSibCtorIn(_, _, _, .List) => false
  rule cycSibCtorIn(At, Sy, M:KoreSort, ListItem(H:KoreSymbolId) L)
    => (symHas(At, H, #token("constructor", "KoreId")) andBool cycResIs(Sy, H, M)) orElseBool cycSibCtorIn(At, Sy, M, L)
  rule cycSibCtorIn(At, Sy, M:KoreSort, ListItem(_) L) => cycSibCtorIn(At, Sy, M, L) [owise]
  rule [t831-sibling-no-member]: cycSibPlain(facts(Fu, _, _, At, Sy), M:KoreSort)
    => cycSibNoMember(Fu, At, Sy, M, resSymsAt(Sy, At, M))
  rule cycSibNoMember(_, _, _, _, .List) => true
  rule cycSibNoMember(Fu, At, Sy, M:KoreSort, ListItem(H:KoreSymbolId) L)
    => notBool (overloadNamed(H) in Fu andBool cycResIs(Sy, H, M) andBool ctorSym(Sy, At, H))
       andThenBool cycSibNoMember(Fu, At, Sy, M, L)
  rule cycSibNoMember(Fu, At, Sy, M:KoreSort, ListItem(_) L) => cycSibNoMember(Fu, At, Sy, M, L) [owise]
  // A sort with a sort hook is outside both rules, at a constructor's result sort (cycFam) and at an
  // injection's target sort (cycInj) (FINFOLLOW2, k-rust-a8's ruling Q2 of 2026-11-30, on
  // kk:t396-ctor-attribute-alone (13)). The acyclicity above rests on every element of each sort on
  // the path being the value of one finite term of the family's constructors, so that Y = T, Y held
  // properly in T, would make a term its own proper subterm, of smaller size. At a sort with no hook
  // that holds: the constructors are the sort's only generators. At a sort with a sort hook the
  // domain values are generators too (t396 (13): no junk reads as every element being a constructor
  // term or a domain value; kk:t405-hook-attribute's D gives them), and nothing makes a
  // constructor's terms apart from the domain values: at a sort hooked INT.Int with s(T) : T, both
  // s(n) = n + 1 and s the identity meet no junk, s's no confusion and generated (each integer is a
  // domain value, a finite term), and the identity is cyclic. So the cycle is possible there under
  // every reading of t396, t710 and t711, and the verdict stays undecided: unsupported:nonground,
  // on which section 4b splits (rule [ng-split-verdict-varies]): the end is the list conditioned on
  // the start's variables (native/controls/c2094, c2184, c2252). Not read: a written sentence, no erratum, that makes the
  // constructor's terms apart from the domain values, which would bring the acyclicity back (the
  // ruling's exception); kore.k keeps the ticket there too. A sort with hasDomainValues{}() and no
  // hook is outside both rules too (CYCINJ, 2026-12-05, KCore's ruling on PROBEC's note (a)): its
  // \dv's are generators of t396 (14)'s set, which is keyed on the sort having domain values
  // (hasDomainValues{}() or a sort hook), not on the hook alone. Nothing makes a constructor's terms
  // apart from them there either (t396 (13)'s point holds at a hookless token sort), and a \dv is a
  // finite term (a leaf) under every reading of kk:t440-hookless-token-dv, so the hooked case's
  // identity interpretation (s(d) = d at each domain value d) is a model at such a sort too: in
  // native/controls/c5360 (c2094's text at a sort with hasDomainValues{}() and no hook) y = d is
  // s(y). Counting the \dv's is sound under every t440 reading; leaving them out assumes the sort
  // has none. This is finPlainSort's key (the no-base reader's, rule t710-generated-no-base, which P3CUT2 deleted),
  // which already counts them. Alternative (MUTATIONS.toml cycinj-token-dv-uncounted): the hook alone. A sort variable as a result or target sort is outside both rules.
  // Before FINFOLLOW2 both rules read a hooked sort as any other (kore.k at ea56b28f88, where c2094
  // and c2184 answered {other}). At a finite hooked carrier (Bool, MInt) the same holds: the sort is
  // hooked, so both rules leave the cycle undecided. A recursive constructor there with a base apart
  // from it leaves the theory no model (the pigeonhole, section 3), which is P3's; since P3CUT3 the
  // run is not stopped before the step there (finOpen's ticket is carved out), and its verdict at
  // the cycle is this undecided one (c2185).
  // The sort hook is read in hook's form (hookForm, kore-theory.k): the head in another form names no
  // hook and states nothing (a8's ruling ATTRFORM-2 of 2026-12-15), so the sort is read as its twin
  // without it; this is sortValueless's question (lane HOOKFORM).
  rule [t396-domain-values-generators]: cycUnhooked(At, `kore'Sort'App`(N:KoreId, _:KoreSorts))
    => notBool (hookForm(At, N) orBool dvSortAttr(At, N))
  rule cycUnhooked(_, _) => false [owise]
  // cycSortClean(Gs, Fu, At, Sy, S): no symbol of Gs (the text's symbols, in the text's order,
  // symIds: an andBool, the same for every order) of result sort S carries constructor{}() and
  // is a unit cell or a law cell (equatedSym, the facts' first Set; since rule 5, Q23, a constructor
  // heading a written equation is neither), or is an overload family member
  // (t396Reaches false, rule [t396-members-left-out]; T396MEM) whose no confusion is not written
  // (cycWrittenFree). A member is a generator of S where no junk is stated, but the attribute states
  // no no confusion of it, so where nothing is written its terms may share an element with another
  // constructor's, as an equated symbol's may: L(v) = c(L(v)) is excluded by no fact there. What
  // leaves t396's scope is only what the attribute states (k-rust-a8, 2026-12-04): a written
  // sentence holds at every valuation, members included, and kompile writes a member's no confusion
  // with itself and with every other constructor of its sort (texts/t197-overload-ctor/kore.txt:78
  // and the same-constructor axioms beside it). So a member whose one-way sentence is written (the
  // one-way Set, factOf's form) and whose apart sentence against every other symbol of S that
  // carries constructor{}() is written (dpair, recorded both ways), and whose terms no other
  // generator of S may meet (cycOthersApart, below), is free as the sort's other constructors are,
  // and keeps the sort clean. A member of result S carrying no constructor{}() is read too
  // (cycMemberOpen, rule [t710-member-generator-apart], below).
  // The other generators (CYCWRIT, from OVLCTRL's finding, 2026-12-04). Acyclicity at a member G
  // (t710 (1)) rests on G's terms sharing no element with any other generator's: a least y with
  // y = G(.., y, ..) is the value of a finite term, whose head is G (then G's one way gives a
  // smaller one) or another generator, which only a fact apart from G excludes. Where no junk is
  // stated, S's generators are its symbols carrying constructor{}() (cycWrittenApart), the other
  // members of overload families of result S, the attribute counting members whatever they carry
  // (kk:t396-ctor-attribute-alone [ruling.kore], on members), and the injections into S along the
  // written subsort relation (inj{A,S}(v), v taken as an element of S). No t396 fact separates a
  // member from any of them (rule [t396-members-left-out]), and kk:t401-inj-ctor-distinct (1)
  // leaves overloaded productions out (kk:t407-overload-uncovered (3)). Only t407's overload-equal
  // states a member apart from the injections and from the other members' terms at uncovered
  // arguments; under overload-equal-covered-only, the pick at a family not closed under meets,
  // nothing is stated of uncovered terms, and y = G(.., y, ..) may hold at an injection's element
  // or another member's: in native/controls/c4926-cycwrit-member-open-family-cycle-conditioned
  // (Q, L, R, no member at L's and R's meet, L's one way and L apart from z written) T the
  // elements z, a = inj(v) and k1, k2, .., L(v, z) = k1, L(v, k_n) = k_n+1, L(v, a) = a, Q and R
  // the constant z, keeps every written sentence, the no junk and generated, and has y = a. So a
  // written sentence (t197 [ruling.kore] (3): written F2 sentences stay) must state each such pair:
  //   - every other member H of result S: dpair(G, H), a written apart sentence;
  //   - every injection into S: no written apart sentence is recorded (factOf's apart form reads
  //     applications at no sort argument, and inj{A,S}(..) has two), so S must have no sort below
  //     it (sortHasBelow, section 18's closure facts).
  // Or t407's overload-equal states them, with G's one way, where kore.k reads G's family closed under
  // meets and clean (OVLATTR, rule [t407-overload-equal-cycle-member], below; cycWrittenFree's second
  // disjunct). A run does reach the
  // reader on a text writing both an overload axiom applying G and G's one way (cycWrittenFree's
  // first conjunct; C4946WHY, 2026-12-04). The reading stays safe: leaving S unclean gives no value
  // here, since the cycle reader decides nothing and section 5b splits on the unstated fact, an end
  // every model satisfies. Where kore.k does not decide the family's pick
  // (ovlFamClosed false: not closed, closure undecided, or a member not read), the split stands too.
  rule cycSortClean(.List, _, _) => true
  // A constructor whose result is a sort variable is a symbol of S at its instance S (varCtor, rule
  // [varfix-var-ctor-instance], below): it keeps S clean as a constructor declared at S does, unless
  // it is a unit cell or a law cell (equatedSym, read at the symbol, so at any instance: an over-count, which
  // only leaves S unclean) or is a member not written free (KDVARMEM refuses such a member first).
  // Since rule 5 (Q23) equatedSym marks only a unit cell or a law cell (rule 5's patterns (a) and (c)) (section 3,
  // equatedOf): a constructor heading a written equation keeps t396's facts and S clean.
  // G's written apartness (cycWrittenApart, cycOthersApart) and its overload-equal freedom
  // (cycOvlFree) are read once here and passed to both readers of them (cycWrittenFree,
  // cycMemberOpen), which each read all three themselves before: each is a total function of its
  // arguments, and the strict andBool, orBool and notBool around both readers read all three at
  // every application, so the Bools passed are the ones each read gave (cost only; no value changes).
  // The three are read only at a G of S (cycSortCleanBy's true: cycResIs(Sy, G, S) or varCtor(At,
  // Sy, G); varCtor is read only at a G carrying constructor{}(), its own first conjunct, so the lazy
  // joins give the strict test's value, symHas, cycResIs and varCtor being total functions of values,
  // so defined, ANDSC3), each a walk over the text's symbols, so that a symbol of another sort costs the walk one
  // test and not three walks (review r18 inv-triage, insert-unused-declarations: a text's unused
  // declarations cost the square of their count here). At a G of no S, cycCleanAt's value is
  // cycSortClean(L, ..) whatever A, B and O are: its first operand is notBool of a conjunction with
  // the operand (cycResIs(Sy, G, S) orBool varCtor(At, Sy, G)) false, so true, and its second is
  // notBool cycMemberOpen(..), whose conjunction holds cycResIs(Sy, G, S), false, so true too; every
  // operand there is a total function applied to values (symHas, t396Reaches, cycWrittenFree,
  // ctorSym, the Set membership tests), so each is defined and true andThenBool R is R. The three
  // skipped walks are total functions of values as well (cycWrittenApart, cycMembersApart and
  // cycOvlOthers end in [owise] steps over a List, cycOvlFreeIn's other operands are folds of the
  // same kind), so skipping them drops no undefinedness the strict form would have met (ANDSC3,
  // kore-decls.k's header; the costly test reached by one rule per value of the cheap one, ANDSC4).
  // Cost only; no value changes.
  rule cycSortClean(ListItem(G:KoreSymbolId) L, facts(Fu, Di, In, At, Sy), S:KoreSort)
    => cycSortCleanBy(cycResIs(Sy, G, S) orElseBool (symHas(At, G, #token("constructor", "KoreId")) andThenBool varCtor(At, Sy, G)), G, L, facts(Fu, Di, In, At, Sy), S)
  rule cycSortCleanBy(false, _, L, Fa:Facts, S:KoreSort) => cycSortClean(L, Fa, S)
  rule cycSortCleanBy(true, G:KoreSymbolId, L, facts(Fu, Di, In, At, Sy), S:KoreSort)
    => cycCleanAt(G, L, facts(Fu, Di, In, At, Sy), S, cycWrittenApart(Di, At, Sy, G, S, resSymsAt(Sy, At, S)), cycOthersApart(Fu, Di, At, Sy, G, S),
                  cycOvlFree(facts(Fu, Di, In, At, Sy), G, S))
  rule cycSortCleanBy(_, _, L, Fa:Facts, S:KoreSort) => cycSortClean(L, Fa, S) [owise]   // not reached: cycSortClean passes facts(..)
  rule [varfix-sort-clean-instance]: cycCleanAt(G:KoreSymbolId, L, facts(Fu, Di, In, At, Sy), S:KoreSort, A:Bool, B:Bool, O:Bool)
    => (notBool (symHas(At, G, #token("constructor", "KoreId")) andBool (cycResIs(Sy, G, S) orBool varCtor(At, Sy, G))
                 andBool (equatedSym(G) in Fu orBool notBool (t396Reaches(Fu, G) orBool cycWrittenFree(G in In, A, B, O))))
        andBool notBool cycMemberOpen(facts(Fu, Di, In, At, Sy), G, S, A, B, O))
       andThenBool cycSortClean(L, facts(Fu, Di, In, At, Sy), S)
  // A member that carries no constructor{}() (CYCWRIT2). The test above reads only symbols carrying
  // constructor{}(), but the no junk counts every member of an overload family of result S among S's
  // generators, whatever it carries (kk:t396-ctor-attribute-alone [ruling.kore], on members: "The no
  // junk, where a reading states it, still counts members among the sort's generators"; kompile
  // writes the less specific member with anywhere{}() and no constructor{}(), texts/t197-overload-
  // ctor/kore.txt:8). A generator is a non-function head (ctorSym: no function{}(), no hook, a plain
  // declaration). Acyclicity at a constructor c of S (t710 (1)) rests on a least y with y = c(.., y,
  // ..) being the value of a finite term whose head is c, which needs c's terms apart from such a
  // member's: no t396 fact separates a member from anything (rule [t396-members-left-out]), and
  // kk:t401-inj-ctor-distinct (1) leaves overloaded productions out. In native/controls/c4927-cycwrit-
  // unmarked-member-ctor-cycle-conditioned (c of T outside every family, Q, L and R of result T with
  // no constructor{}(), a family by attributes alone with no member at L's and R's meet, nothing
  // written of them) T the elements z, a and c1, c2, .., c(z) = c1, c(c_n) = c_n+1, c(a) = a, Q, L and
  // R the constant a, keeps every written sentence, t396's facts, the no junk and generated, and has
  // y = a. So such a member keeps S clean only where it is written apart from every symbol of S
  // carrying constructor{}() (cycWrittenApart) and from every other generator (cycOthersApart: no
  // sort below S, every other member of result S written apart), the written facts cycWrittenFree
  // reads at a member carrying constructor{}(), its one way aside (a member with no constructor{}()
  // is on no cycle's path: cycFam reads only symbols carrying it). Acyclicity at a constructor outside
  // every family needs only the first; asking the second too is sound and may leave S unclean where
  // the first alone would keep it clean (not ruled). Or t407's overload-equal states both, where
  // kore.k reads the member's family closed under meets and clean (OVLATTR, rule
  // [t407-overload-equal-cycle-member], below): there the general member, equated with a more
  // specific one by the overload axiom at covered arguments, is apart from it at uncovered ones, and
  // its covered terms are the more specific member's. Elsewhere S is not clean, the cycle reader
  // decides nothing, and section 5b splits on the unstated fact (c4927: the family by attributes
  // alone, read since OVLATTR, has no member at L's and R's meet, so it is not closed).
  // A, B and O are cycWrittenApart(Di, At, Sy, G, S, resSymsAt(Sy, At, S)), cycOthersApart(Fu, Di, At, Sy, G, S)
  // and cycOvlFree(facts(Fu, Di, In, At, Sy), G, S), read once by cycSortClean (cycCleanAt).
  rule [t710-member-generator-apart]: cycMemberOpen(facts(Fu, _, _, At, Sy), G:KoreSymbolId, S:KoreSort, A:Bool, B:Bool, O:Bool)
    => overloadNamed(G) in Fu andBool notBool symHas(At, G, #token("constructor", "KoreId")) andBool ctorSym(Sy, At, G) andBool cycResIs(Sy, G, S)
       andBool notBool ((A andBool B) orBool O)
  rule cycSortClean(ListItem(_) L, Fa:Facts, S:KoreSort) => cycSortClean(L, Fa, S) [owise]
  // I is G in In; A, B and O as at cycMemberOpen.
  rule cycWrittenFree(I:Bool, A:Bool, B:Bool, O:Bool) => (I andBool A andBool B) orBool O
  // OVLATTR (a8's option (A), 2026-12-04): a member's freedom as t407's overload-equal states it.
  // G is a member section 3b reads (ovlMember: of an overload axiom of ovlAxiom's form, or of a \top
  // one), a non-function head (ctorSym) and no constructor overloading a function (ovlFnHead), of
  // result S, whose family kore.k reads closed under meets (ovlFamClosed) and clean (ovlFamClean:
  // KCore's criterion, no member occurring in a sentence but the family's overload axioms and the
  // forms that force no equality at member terms, the no-junk sentence counted, OVLFIX7's variable
  // sides). Clean is the "not equated" here: the only sentences reaching a member's terms are the
  // overload axioms, which equate the general member's covered terms with a more specific member's.
  // At a closed family the policy meet-closed-family (registry row overload-uncovered-arguments)
  // picks kk:t407-overload-uncovered#overload-equal, which states, for x covered by no overload more
  // specific than P and y by none more specific than Q: P(x) and Q(y) share no element unless P is
  // Q; P(x) shares none with a constructor d of S outside every family in kk:t228-ctor-distinct's
  // scope, nor with inj{S',S}(v), S' below S, S not below or equal to S' and S not SortK; and (T407SELF, KCore 2026-12-04, at f8a0131377)
  // P(x) and P(y) share no element unless x is y. In a family closed under meets this makes every
  // member injective at every argument (a covered x gives the term of its most specific covering
  // member, one by the meet closure, at arguments that member leaves uncovered), and every member's
  // term at every argument apart from d's terms, from the injections' and from another member's
  // unless the restriction makes the two one (then both are the most specific member's term, which
  // the least-term argument below handles as that member's). The clean family leaves the pick a
  // model (the term model of the family, Q's covered terms identified with the more specific
  // member's). So under kk:t396-ctor-attribute-alone's constructors-unless-equated (no junk, members
  // among the generators) and kk:t710-ctor-terms-finite's generated, y = G(.., y, ..) has no
  // solution: take a least term whose value is y; its head is not d, an injection or another
  // member at uncovered arguments (apart), a member at covered ones is the more specific member's
  // term of the same arguments, and G's own term gives a smaller one by G's one way. The cycle reader
  // reads G free there (cycFam's one way, cycWrittenFree, cycMemberOpen), as it reads a member whose
  // one way and apartness are written.
  // Two guards keep the statement to what the pick states. Members of S of another family: the pick
  // states nothing across families, so every member of result S outside G's family must be written
  // apart from G (dpair), as cycMembersApart asks. Injections: where the text declares several
  // symbols carrying sortInjection{}(), which of them the statement's inj{S',S} is is unstated
  // (kk:t841-several-sort-injections [ruling] (4)), so S must then have no sort below it. And
  // (CYCSIB3, the owner's a8 of 2026-12-05, e5-t407k) the reading's inj{S',S} clause is stated at S
  // not SortK, as t401 [ruling.kore] (4) is: a member of result SortK{} is parted from nothing
  // injected into K, so where K has a sort below it the member is not free (native/controls/c5433:
  // a closed family of result K beside the injection inj{A,K} on a cycle's path). This also leaves
  // a member of result K out of cycFam's one way and keeps cycMemberOpen open at K there, weaker and
  // sound: the reader then decides nothing and section 4b splits. The clause's other condition, S not
  // below or equal to S' (t407 overload-equal's statement), is read as notBool subBelow(S, S) in the
  // closed relation (DEEPREVIEW K129): some S' below S with S at or below S' exists exactly where S
  // is on a cycle (S' < S <= S' gives S < S; S < S has a first step S < S2 with S2 <= S). On a cycle
  // the member is parted from no injection into S, so it is not free; where S also has a sort below
  // it off the cycle the test is coarser than the statement, and sound in the same way.
  // It decides only under the overload-equal pick, the decided default of kk:t407 (DEFAULTS.toml row
  // overload-uncovered-arguments), with t396's constructors-unless-equated and t710's generated;
  // under overload-equal-covered-only, distinct or as-written, and under t396's stated-laws-only or
  // no-confusion and t710's one-step, the end is the strict one's open point, never this verdict
  // silently (native/controls/c4923-ovlctrl-member-written-free-acyclic and
  // c4924-ovlctrl-member-unwritten-cycle-conditioned: strict open on t396, t407 and t710, default
  // {other}).
  // Alternative (MUTATIONS.toml ovlattr-cycle-member-unread): rule [t407-overload-equal-cycle-member]
  // false, the member free only by written sentences, as before OVLATTR; and
  // cycsib3-member-k-inj-parted: the injection clause read at S = SortK{} too, as before CYCSIB3.
  // G's family is read once (cycOvlFreeIn's Fam) and passed to the three readers of it: ovlFamClosed
  // (through ovlFamClosedIn), ovlFamClean (whose rule is ovlAllClean of ovlFamOf(.., G)) and
  // cycOvlOthers, which read ovlFamOf(.., G) four times before. ovlFamOf is a total function of
  // (facts, G), and the strict andBool read every one of those at every application, so Fam is the
  // List each read gave (cost only; no value changes).
  rule [t407-overload-equal-cycle-member]: cycOvlFree(facts(Fu, Di, In, At, Sy), G:KoreSymbolId, S:KoreSort)
    => cycOvlFreeIn(facts(Fu, Di, In, At, Sy), G, S, ovlFamOf(facts(Fu, Di, In, At, Sy), G))
  // The conjunction is read past its first test only where G is a member section 3b reads
  // (cycOvlFreeBy's true): at any other G it is false andBool .., false, every other operand being a
  // total function of values (ctorSym, cycResIs, Set tests, ovlFamClosedIn's and ovlAllClean's folds
  // over a List, injSymIn, cycOvlOthers), so defined (ANDSC3; the costly test reached by one rule per
  // value of the cheap one, ANDSC4). So a constructor of no family folds no family's cones (review
  // r18 inv-triage, insert-unused-declarations). Cost only; no value changes.
  rule cycOvlFreeIn(facts(Fu, Di, In, At, Sy), G:KoreSymbolId, S:KoreSort, Fam:List)
    => cycOvlFreeBy(ovlMember(G) in Di, facts(Fu, Di, In, At, Sy), G, S, Fam)
  rule cycOvlFreeBy(false, _, _, _, _) => false
  rule cycOvlFreeBy(true, facts(Fu, Di, In, At, Sy), G:KoreSymbolId, S:KoreSort, Fam:List)
    => ctorSym(Sy, At, G) andBool notBool ovlFnHead(G) in Di andBool cycResIs(Sy, G, S)
       andBool ovlFamClosedIn(facts(Fu, Di, In, At, Sy), G, Fam) andBool ovlAllClean(facts(Fu, Di, In, At, Sy), Fam)
       andBool (subNone(Fu, S)
                orBool (S =/=K `kore'Sort'App`(#token("SortK", "KoreId"), .KoreSorts) andBool subAsk(Fu, S, S) ==K subNo
                        andBool injSymIn(At, symIds(At)) =/=K severalSyms))
       andBool cycOvlOthers(Fu, Di, Sy, G, S, Fam, resSymsAt(Sy, At, S))
  rule cycOvlOthers(_, _, _, _, _, _, .List) => true
  rule cycOvlOthers(Fu, Di, Sy, G:KoreSymbolId, S:KoreSort, Fam:List, ListItem(H:KoreSymbolId) L)
    => (cycInFam(H, Fam) orBool notBool (overloadNamed(H) in Fu andBool cycResIs(Sy, H, S)) orBool dpair(G, H) in Di)
       andBool cycOvlOthers(Fu, Di, Sy, G, S, Fam, L)
  rule cycOvlOthers(Fu, Di, Sy, G:KoreSymbolId, S:KoreSort, Fam:List, ListItem(_) L) => cycOvlOthers(Fu, Di, Sy, G, S, Fam, L) [owise]
  rule cycInFam(_, .List) => false
  rule cycInFam(H:KoreSymbolId, ListItem(X) L) => H ==K X orBool cycInFam(H, L)
  rule [t710-member-others-apart]: cycOthersApart(Fu, Di, At, Sy, G:KoreSymbolId, S:KoreSort)
    => subNone(Fu, S) andBool cycMembersApart(Fu, Di, Sy, G, S, resSymsAt(Sy, At, S))
  rule cycMembersApart(_, _, _, _, _, .List) => true
  rule cycMembersApart(Fu, Di, Sy, G:KoreSymbolId, S:KoreSort, ListItem(H:KoreSymbolId) L)
    => (H ==K G orBool notBool (overloadNamed(H) in Fu andBool cycResIs(Sy, H, S)) orBool dpair(G, H) in Di)
       andBool cycMembersApart(Fu, Di, Sy, G, S, L)
  rule cycMembersApart(Fu, Di, Sy, G:KoreSymbolId, S:KoreSort, ListItem(_) L) => cycMembersApart(Fu, Di, Sy, G, S, L) [owise]
  rule cycWrittenApart(_, _, _, _, _, .List) => true
  // A constructor H whose result is a sort variable is a symbol of S carrying constructor{}() at its
  // instance S (varCtor, below), so G must be written apart from H{S}. No written sentence states it
  // that kore.k reads: factOf's apart form reads applications at no sort argument, and a dpair(G, H),
  // keyed on the symbol, could not speak for the instance S anyway. So G is not read free there, S is
  // not clean, and section 4b splits on the unstated fact (native/controls/c5561: y = L(v, w, u{T}())
  // = u{T}() is a model, so {other} was wrong).
  rule [varfix-written-apart-instance]: cycWrittenApart(Di, At, Sy, G:KoreSymbolId, S:KoreSort, ListItem(H:KoreSymbolId) L)
    => (H ==K G orBool notBool (symHas(At, H, #token("constructor", "KoreId")) andBool cycResIs(Sy, H, S)) orBool dpair(G, H) in Di)
       andBool (H ==K G orBool notBool varCtor(At, Sy, H))
       andBool cycWrittenApart(Di, At, Sy, G, S, L)
  rule cycWrittenApart(Di, At, Sy, G:KoreSymbolId, S:KoreSort, ListItem(_) L) => cycWrittenApart(Di, At, Sy, G, S, L) [owise]
  rule cycResIs(Sy, G:KoreSymbolId, S:KoreSort) => cycResDecl(Sy:Map [ G ] orDefault G, S) requires G in_keys(Sy)
  rule cycResIs(_, _, _) => false [owise]
  rule cycResDecl(Gd:SymDecl, S:KoreSort) => resultOf(Gd) ==K S
  // An entry that is no SymDecl answers false, as an absent key does (CASTS2, k-rust-a8's ruling 1
  // of 2026-12-04; resultIn's kitemSort() would give true at S = SortKItem, and cycFam's readers
  // agree only where cycResIs answers false there, CASTS1B). No text reaches it: the symbol map's
  // writer invariant beside readSentence.
  rule cycResDecl(_, _) => false [owise]
  // The symbols a walk over S's symbols reads (review r18 inv-triage, insert-unused-declarations,
  // ledger item 49: cycSortClean, cycCtorsSelected, cycWrittenApart, cycMembersApart, cycOvlOthers,
  // cycSibCtorIn and cycSibNoMember each walked every declared symbol at each call, about 2,000 to
  // 4,900 polls a run per unused declaration at native/controls/c5431 and its kin). Each of those
  // walks is a fold over its List of one test per symbol H, and at an H with cycResIs(Sy, H, S) false
  // and varCtor(At, Sy, H) false that test is the fold's unit, so leaving H out gives the same value:
  //   - cycSortClean, cycCtorsSelected: H's test is read only where cycResIs(Sy, H, S) or varCtor
  //     holds (cycSortCleanBy's, cycCtorsSelBy's false: the rest of the walk, nothing of H);
  //   - cycSibCtorIn: (symHas(..) andBool cycResIs(Sy, H, M)) orElseBool .., false orElseBool R is R;
  //   - cycWrittenApart: both conjuncts true (notBool of a conjunction holding cycResIs false, and
  //     notBool varCtor), true andBool R is R; cycMembersApart, cycOvlOthers and cycSibNoMember: a
  //     disjunct (or the operand) notBool of a conjunction holding cycResIs false, so true.
  // Every operand is a total function applied to values (symHas, cycResIs, varCtor, overloadNamed's
  // and dpair's Set tests, ctorSym, cycInFam), so each is defined and dropping it drops no
  // undefinedness (ANDSC3). And each fold's value is a conjunction or a disjunction of those defined
  // Bools, whose value does not depend on the order the List gives them in.
  // resSymsAt(Sy, At, S) lists, from resCx's memo, the H of symIds(At) whose entry in Sy is a SymDecl
  // of declared result S that is not a sort variable (in symIds' order), then those whose entry is a
  // sym(..) of a sort-variable result (finVarResult, in symIds' order). Every other H of symIds(At)
  // has cycResIs false (no entry: its [owise]; an entry of no SymDecl: cycResDecl's [owise]; a
  // SymDecl of another result: resultOf =/=K S) and varCtor false (no entry: its [owise]; an entry
  // that is no sym(..) of a sort-variable result: finVarResult false). So at such an H every walk's
  // test is its unit, and the walks give their values over symIds(At). The memo is read only at the
  // Sy and the symIds(At) it was built at (two ==K; elsewhere resSymsAt gives symIds(At) itself, the
  // walk as before): cycResIs and varCtor's finVarResult read Sy alone, and the list's members are
  // symIds(At). Cost only; no value changes.
  rule resSymsAt(Sy, At, S:KoreSort) => resSymsBy(At:Map [ resMemoKey ] orDefault resMemoKey, Sy, At, S)
  rule resSymsBy(resMemo(MSy:Map, Ids:List, By:Map, Vs:List, _), Sy:Map, At:Map, S:KoreSort)
    => listOr(By [ S ] orDefault .List, .List) Vs
    requires MSy ==K Sy andBool Ids ==K symIds(At)
  rule resSymsBy(_, _, At, _) => symIds(At) [owise]   // no memo, or one read at another Sy or symIds
  // resCx keeps the memo in the context's At under resMemoKey (a key no KORE name is, as ovlMemoKey),
  // once a context, right after convCtx (kore-step.k, groundChecked): the result sort map (resByIds)
  // and the sort-variable list (resVarIds), each one pass over symIds(At) reading Sy alone, and the
  // injection symbols injSymsIn(At, symIds(At)) that injSymIn reads (kore-theory.k, injSymsOf). The
  // injection list reads At at the names' attribute Lists only (injAttr), which putAttrs writes while
  // the theory is read, before the context is built, and no writer touches after it (the writers'
  // list beside idxIn, kore-theory.k section 3, and jsonCx's argument, kore-hooks.k section 11).
  rule resCx(ectx(facts(Fu, Di, In, At, Sy), E:Map, Q:Map, U:Set, Us, L))
    => ectx(facts(Fu, Di, In, At:Map [ resMemoKey <- resMemo(Sy, symIds(At), resByIds(Sy, symIds(At), .Map), resVarIds(Sy, symIds(At)), injSymsIn(At, symIds(At))) ], Sy), E, Q, U, Us, L)
  rule resCx(Cx) => Cx [owise]   // not reached: the context is an ectx
  rule resByIds(_, .List, M) => M
  rule resByIds(Sy, ListItem(H:KoreSymbolId) L, M) => resByIds(Sy, L, resPut(M, H, Sy:Map [ H ] orDefault H))
  rule resByIds(Sy, ListItem(_) L, M) => resByIds(Sy, L, M) [owise]
  rule resPut(M, H:KoreSymbolId, D:SymDecl) => M [ resultOf(D) <- listOr(M [ resultOf(D) ] orDefault .List, .List) ListItem(H) ]
    requires notBool resVarAt(D)
  rule resPut(M, _, _) => M [owise]   // no SymDecl (no entry: H itself), or a sort-variable result
  rule resVarIds(_, .List) => .List
  rule resVarIds(Sy, ListItem(H:KoreSymbolId) L) => #if resVarAt(Sy:Map [ H ] orDefault H) #then ListItem(H) #else .List #fi resVarIds(Sy, L)
  rule resVarIds(Sy, ListItem(_) L) => resVarIds(Sy, L) [owise]
  rule resVarAt(D:SymDecl) => finVarResult(D)
  rule resVarAt(_) => false [owise]
  // VARFIX (2026-12-05; KCore's ruling of that day, relayed by a8: a sort-parametric symbol is one
  // symbol per instance, kk:t454 (1), kk:t407 [ruling.kore] (2)). A symbol v{R}(..) : R carrying
  // constructor{}() is a constructor of S at its instance v{S}, at every sort S, so it is in every
  // walk over "the constructors of S". cycResIs compares the declared result, a sort variable here,
  // and never selects it. varCtor names such a symbol: it carries constructor{}(), its declared
  // result is a sort variable (finVarResult), and it carries no sortInjection{}() (an injection
  // inj{A,B}(A) : B is no constructor of B; its instances are the injections, read as such). The
  // walks that conclude from S's full list of constructors count it (rules [varfix-sort-clean-instance],
  // [varfix-written-apart-instance], [varfix-ctors-selected-instance]);
  // each reads the instance only through facts that hold at every instance (attributes) or that
  // over-mark it (equatedSym), so counting it can only withhold a positive verdict. Alternatives (MUTATIONS.toml
  // varfix-*-dropped): each rule's varCtor disjunct removed, the declared-result walk before VARFIX.
  rule [varfix-var-ctor-instance]: varCtor(At, Sy, H:KoreSymbolId)
    => symHas(At, H, #token("constructor", "KoreId")) andBool notBool symHas(At, H, #token("sortInjection", "KoreId"))
       andBool finVarResult(Sy:Map [ H ] orDefault H)
    requires H in_keys(Sy)
  rule varCtor(_, _, _) => false [owise]
endmodule
