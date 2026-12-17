requires "kore-decls.k"

module KORE-NATIVE-STEP
  imports KORE-NATIVE-DECLS

  // ---------------------------------------------------------------- 5. the search
  //
  // One term at a time, from the start, each term once. At a term T, each rule's verdict:
  //   - the least number of a rule that matches T (t02 (1): a rule of a larger number is guarded by
  //     it at every element of T, and one of a smaller number does not match);
  //   - a rule whose verdict is undecided and whose number is not larger than that (or any, where
  //     none matches) leaves the successors of T open: the answer is its reason;
  //   - no rule matches: T is final (t02 (2): no element of T is in any rule's left side, so none
  //     has a successor; and no rule applies to it, t06);
  //   - otherwise the successors of T are the right sides, at their valuations and evaluated
  //     (section 7: an application of a function symbol has the value the equation axioms state,
  //     innermost first, kk:t10-fn-innermost), of the rules of that number (each a successor, t02
  //     (1)), each of which must denote one element, as T must: every element of T has a successor
  //     in the one element of the result (the result restriction (3) keeps the instance, its \ceil
  //     holding), and by the closure no other. A right side whose value is empty gives no
  //     successor there (the result restriction). Where one rule of that number gives a value, App'
  //     of kk:t03-applied-rule-blocks's two readings holds at T alike (stepEv); where none does,
  //     t03's point is met (section 8). A result with no value through a function's equations is
  //     empty through its right side, not through an ensures. A result emptied by its rule's ensures
  //     is no point of t03's: the rule has applied (kk:t05-rule-ensures-result; stepRule, KDSIDE6).
  // Each term the step reaches is of the start's sort, since a rule's two sides are of its sort.

  rule results(_, _, .List, _) => .List
  rule results(Cx, Sg, ListItem(rl(I, L:KorePattern, R:KorePattern)) Rs, T:KorePattern)
    => resOf(I, lhsReq(L), stepBind(cxFa(Cx), L, R, stepMeet(Cx, L, R, T, ccMatch(Cx, lhsTerm(L), T, match(cxFa(Cx), lhsTerm(L), T)))), R) results(Cx, Sg, Rs, T)
  rule results(Cx, Sg, ListItem(_) Rs, T:KorePattern) => results(Cx, Sg, Rs, T) [owise]
  // kk:t02 (1), kk:t423 (5). Where neither a requires nor the result reads a
  // variable, only existence of a valuation matters. A proof of coverage gives
  // the step an empty substitution, never a binding for use in a later term.
  rule stepMeet(Cx, `kore'App`(F:KoreSymbolId, .KoreSorts, Ps:KorePatterns), R:KorePattern,
                    `kore'App`(F, .KoreSorts, Ts:KorePatterns), undecided(unsupported(S:String)))
    => argMeet(Cx, F, Ps, Ts, undecided(unsupported(S)))
    requires (S ==String ticketUnstated() orBool unsupported(S) ==K silentAnswer())
       andBool freeVars(R, .Set) ==K .Set andBool termsValuesWhy(cxFa(Cx), patList(Ts)) ==K noWhy
  rule stepMeet(_, _, _, _, M) => M [owise]
  // With F one way, F(t,t) can meet F(P,Q) only if P and Q
  // intersect. In particular inj(n) fixes the very integer whose divisibility
  // t332 asks, even when t has no literal spelling (c6453).
  rule argMeet(Cx, F:KoreSymbolId, `kore'Patterns`(P:KorePattern, `kore'Patterns`(Q:KorePattern, .KorePatterns)),
               `kore'Patterns`(T:KorePattern, `kore'Patterns`(T, .KorePatterns)), _)
    => apart
    requires oneWayWhy(cxFa(Cx), F) ==K noWhy
       andBool (ovlCase(cxFa(Cx), P, Q) ==K invNone orBool ovlCase(cxFa(Cx), Q, P) ==K invNone)
  // t405 (2)-(3): INT.add is commutative at every integer pair,
  // including pairs whose values have no literal name in the text.
  rule sumMeet(Cx, `kore'Patterns`(`kore'ElemVar`(X:KoreId, S:KoreSort), `kore'Patterns`(`kore'ElemVar`(X, S), .KorePatterns)),
               `kore'Patterns`(`kore'App`(G:KoreSymbolId, .KoreSorts, `kore'Patterns`(A:KorePattern, `kore'Patterns`(B:KorePattern, .KorePatterns))),
               `kore'Patterns`(`kore'App`(G, .KoreSorts, `kore'Patterns`(B, `kore'Patterns`(A, .KorePatterns))), .KorePatterns)), _)
    => matched(.Map)
    requires hookOf(cxAt(Cx), G) ==String "INT.add" andBool h1Sym(cxSy(Cx), cxAt(Cx), G)
  rule sumMeet(_, _, _, M) => M [owise]
  rule argMeet(Cx, _, `kore'Patterns`(P:KorePattern, .KorePatterns), `kore'Patterns`(T:KorePattern, .KorePatterns), M)
    => #if coversValue(Cx, P, T) orElseBool singletonCover(Cx, P) #then matched(.Map) #else M #fi
  rule argMeet(Cx, _, Ps:KorePatterns, Ts:KorePatterns, M) => sumMeet(Cx, Ps, Ts, M) [owise]

  // t710: a disjunction with just a constant after removing bottom
  // covers every element at its sort, even an off-relation injection.
  rule singletonCover(Cx, `kore'App`(C:KoreSymbolId, .KoreSorts, .KorePatterns))
    => soleGenerator(theoryBodies(cxSens(Cx)), `kore'App`(C, .KoreSorts, .KorePatterns))
  rule singletonCover(_, _) => false [owise]
  rule soleGenerator(ListItem(\or { S:KoreSort } ( Ps:KorePatterns )) L, P:KorePattern)
    => disjNoBot(\or { S } ( Ps )) ==K ListItem(P) orElseBool soleGenerator(L, P)
  rule soleGenerator(ListItem(_) L, P:KorePattern) => soleGenerator(L, P) [owise]
  rule soleGenerator(.List, _) => false

  // t332's record (section 3b). Under terms-only, induction on a finite
  // generator term makes every element of B an I-image. Under either
  // reading Q(I(i)) = I(c*i), so for |c| = 1 take i = c*n at I(n).
  rule coversValue(Cx, `kore'App`(I:KoreSymbolId, `kore'Sorts`(A:KoreSort, `kore'Sorts`(B:KoreSort, .KoreSorts)),
                       `kore'Patterns`(`kore'ElemVar`(_:KoreId, A), .KorePatterns)), _)
    => imageCover(cxFa(Cx), symIds(cxAt(Cx)), I, A, B)
  rule coversValue(Cx, `kore'App`(Q:KoreSymbolId, .KoreSorts, `kore'Patterns`(`kore'ElemVar`(_:KoreId, _:KoreSort), .KorePatterns)), T:KorePattern)
    => coversImage(Cx, ovlInvAt(cxAt(Cx), Q), T)
  rule coversValue(_, _, _) => false [owise]
  rule imageCover(Fa, ListItem(Q:KoreSymbolId) Qs, I:KoreSymbolId, A:KoreSort, B:KoreSort)
    => coversSort(Fa, ovlInvAt(cxAtOf(Fa), Q), I, A, B) orElseBool imageCover(Fa, Qs, I, A, B)
  rule imageCover(_, _, _, _, _) => false [owise]
  rule coversSort(Fa, invHit(Q:KoreSymbolId, I:KoreSymbolId, A:KoreSort, B:KoreSort, C:Int, true), I, A, B)
    => ovlInvDecides(Fa, invHit(Q, I, A, B, C, true))
  rule coversSort(_, _, _, _, _) => false [owise]
  rule coversImage(Cx, invHit(Q:KoreSymbolId, I:KoreSymbolId, A:KoreSort, B:KoreSort, C:Int, _),
                   `kore'App`(I, `kore'Sorts`(A, `kore'Sorts`(B, .KoreSorts)), Ts:KorePatterns))
    => absInt(C) ==Int 1 orElseBool fixedImage(Cx, theoryBodies(cxSens(Cx)), Q, A, `kore'App`(I, `kore'Sorts`(A, `kore'Sorts`(B, .KoreSorts)), Ts))
  rule coversImage(_, _, _) => false [owise]
  // A second map W need not be the injection. A written Q(W(x)) = W(P(x))
  // and the single equations P(x) = c*x and W(0) = t imply Q(t) = t.
  // Read the equation at its own symbols, independently of axiom order.
  rule fixedImage(Cx, ListItem(\equals { _:KoreSort , _:KoreSort } (
           `kore'App`(Q:KoreSymbolId, .KoreSorts, `kore'Patterns`(`kore'App`(W:KoreSymbolId, .KoreSorts, `kore'Patterns`(`kore'ElemVar`(X:KoreId, A:KoreSort), .KorePatterns)), .KorePatterns)) ,
           `kore'App`(W, .KoreSorts, `kore'Patterns`(`kore'App`(P:KoreSymbolId, .KoreSorts, `kore'Patterns`(`kore'ElemVar`(X, A), .KorePatterns)), .KorePatterns)) )) Ss, Q, A, T:KorePattern)
    => (invFactor(cxAt(Cx), cxEqs(Cx, P), cxEqualities(Cx, P)) =/=K noFactor
        andBool atZero(cxAt(Cx), cxEqs(Cx, W), T)) orElseBool fixedImage(Cx, Ss, Q, A, T)
  rule fixedImage(Cx, ListItem(_) Ss, Q:KoreSymbolId, A:KoreSort, T:KorePattern) => fixedImage(Cx, Ss, Q, A, T) [owise]
  rule fixedImage(_, .List, _, _, _) => false
  rule atZero(At, ListItem(eqn(_, _, `kore'Patterns`(\dv { A:KoreSort } ( L:KoreString ), .KorePatterns), \top { _:KoreSort } ( ), T:KorePattern, _)), T)
    => litOf(At, A, L) ==K dvLitInt(0)
  rule atZero(_, _, _) => false [owise]
  // A rule's verdicts at T: one for each valuation of its left side (kk:t38-collection-patterns
  // [ruling] "a rule gives a successor for each such substitution", reason (2): the axiom holds at
  // every valuation, and at each every element the left side denotes has a successor among the
  // right side's), each of the rule's number, its requires judged at its own valuation; every other
  // verdict is one.
  rule [t38-successor-each-substitution]: resOf(I, Q, matchedAll(Ths), R:KorePattern) => resEach(I, Q, Ths, R)
  rule resOf(I, Q, M, R:KorePattern) => ListItem(reqRes(I, Q, M, R)) [owise]
  rule resEach(_, _, .List, _) => .List
  rule resEach(I, Q, ListItem(Th:Map) Ths, R:KorePattern) => ListItem(reqRes(I, Q, matched(Th), R)) resEach(I, Q, Ths, R)
  rule resEach(I, Q, ListItem(_) Ths, R:KorePattern) => resEach(I, Q, Ths, R) [owise]

  // A rule's requires at T (KDREQ; section 2, lhsReq), judged where the term part matches, at the
  // match's valuation Th, as a premise is (jdg, section 7): evaluated with no application around it,
  // as a right side is, so that the hooks and \dv read there are read in it. kk:t01-rule-applies
  // [ruling]: the rule applies to T where its left side matches T and its requires, under the
  // match, evaluates to true; where it evaluates to anything else, false or no value, the rule does
  // not apply, gives no step, and the rules of a larger number are tried as where its left side does
  // not match.
  //
  // Judged in number order, and only as far as a number bears (KDREQ2). A rule of a larger number
  // is tried only where no rule of a smaller number applies (t01 [ruling] and reason (1), "only
  // tried after the first rule has been shown not to apply"; in the axioms, its instance is guarded
  // by \not of the smaller rules' left sides, requires included, t01 [ruling.kore]). So where a
  // number below a rule's has a rule that applies, the larger rule states nothing at T, whatever its
  // requires denotes, and the requires bears on no consequence: it is not judged. Its evaluation may
  // not end (kk:c46-prio-nonterm-requires: a requires loop(X) whose equations never end, beside a
  // smaller rule that applies), so judging it at all is no harmless extra work. The matches are
  // made first, for every rule (a match ends); a matched rule with a requires is pend(I, Q, Th, R),
  // not judged yet. judgeReqs then takes the least number N that has a pend:
  //   - where a number below N has a matched rule (one that applies) or a verdict that leaves the
  //     answer open (undecided, resStop), N does not bear: the pends stay unjudged (settledBelow).
  //     An open verdict at J < N bears whatever N's rules give, since no number below J applies;
  //   - otherwise every pend of number N is judged (all the rules of the least applying number give
  //     successors), and the walk goes on to the next number.
  // A pend left is no verdict: leastMatched, relevantWhy, reqStopsAt, stepEv and dropAt pass over
  // it. The search's least number is the lesser of the least matched and the least pend
  // (leastBound), so an open verdict below a pend is read at a number no larger than the pend's.
  // A judged requires gives:
  //   - jHolds: the rule's verdict is the match's (rule t01-requires-holds);
  //   - jFails: no element of T is in the left side at any valuation the match leaves, which is
  //     apart, the verdict of a left side that does not match (rule t01-requires-not-true). A
  //     requires with no value fails here: \equals(e, true) with e empty compares the empty set with
  //     {true} (sameSets, section 7; t01 (3)), so it is not true, as t01 rules. Where the valuation
  //     carries section 4's mark (stepBind: the requires reads a variable bound below a symbol no
  //     fact makes one way), the failure is one model's, and the verdict is the mark's undecided
  //     answer (reqLooseJd, rule [bindrefine-req-fails-loose]); judgeAt takes the mark off first;
  //   - jStop(evStop(A)): which holds rests on what A stands for; the verdict is undecided(A), as a
  //     match's that rests on a missing fact;
  //   - jStop(E), E another answer that is no value (a parameter to fork on, no model): resStop(I, E),
  //     which the search reads where the rule's number bears (judged, below): a fork there, as at a
  //     right side (stepAt), or the run's end.
  // A verdict that is not matched is the match's: where the left side is apart from T the requires
  // states nothing, and where the match is undecided no valuation is known to judge it at.
  rule [t01-requires-pending]: reqRes(I, req(Q:KorePattern), matched(Th), R:KorePattern) => pend(I, Q, Th, R)
  rule reqRes(I, _, M, R:KorePattern) => res(I, M, R) [owise]
  rule judgeReqs(Cx, Sg, Rs) => judgeNext(Cx, Sg, Rs, leastPend(Rs, noLeast))
  rule judgeNext(_, _, Rs, noLeast) => Rs
  rule judgeNext(Cx, Sg, Rs, least(N)) => judgeReqs(Cx, Sg, judgeAt(Cx, Sg, Rs, N)) requires notBool settledBelow(Rs, N)
  rule [t01-requires-larger-unjudged]: judgeNext(_, _, Rs, least(N)) => Rs requires settledBelow(Rs, N)
  rule judgeAt(_, _, .List, _) => .List
  rule [t01-requires-judged]: judgeAt(Cx, Sg, ListItem(pend(I, Q:KorePattern, Th, R:KorePattern)) Rs, N)
    => ListItem(reqBy(I, reqUnmark(Th), reqLooseJd(reqLooseOf(Th), reqJdg(reqAtBool(cxAt(Cx), Q), rootCx(Cx, Q), Sg, reqUnmark(Th), Q)), R)) judgeAt(Cx, Sg, Rs, N)
    requires I ==Int N
  rule judgeAt(Cx, Sg, ListItem(E) Rs, N) => ListItem(E) judgeAt(Cx, Sg, Rs, N) [owise]
  // The requires judged (reqAtBool's verdict first). A requires that is a predicate E at Bool,
  // \equals(E, true) (section 2, reqAtBool), is kk:t307-req-predicate-at-bool's point: E denotes
  // nothing where it fails and both Booleans where it holds, never true alone, so whether the rule
  // applies where E holds is whether a requires that denotes true among other values evaluates to
  // true (t307 (4); kk:t125-req-or's question). The registry decides it, requires-predicate-at-bool,
  // default can-evaluate-to-true (kk:t307-req-predicate-at-bool [default]): a requires holds where
  // true is among the values it denotes. Under it the requires holds exactly where E holds, so it is
  // judged as E (jdg: jHolds, jFails or no verdict). The alternative evaluates-to-true (the requires
  // holds where it denotes true alone) holds nowhere: t307-evaluates-to-true-taken, jFails. Every
  // other requires is judged as written.

  // requires-predicate-at-bool: kk:t307-req-predicate-at-bool#can-evaluate-to-true.
  rule [t307-req-predicate-default]: reqJdg(true, Cx, Sg, Th, \equals { _:KoreSort , _:KoreSort } ( E:KorePattern , _:KorePattern )) => jdg(Cx, Sg, .List, Th, E)
  // A left side's \ceil conjunct (section 2, rule t234-lhs-ceil-read): judged as written, holding where
  // its operand, evaluated at the match's valuation, denotes something and failing where it denotes
  // nothing (kk:t746-definedness-equality-membership [ruling] (1); kk:t234-lhs-and-pred [ruling] (1)).
  rule [t234-lhs-ceil-judged]: reqJdg(false, Cx, Sg, Th, \ceil { S1:KoreSort , S2:KoreSort } ( A:KorePattern )) => jdg(Cx, Sg, .List, Th, \ceil { S1 , S2 } ( A ))
  rule reqJdg(_, Cx, Sg, Th, Q:KorePattern) => jdg(Cx, Sg, .List, Th, Q) [owise]
  // A verdict below N that applies or leaves the answer open.
  rule settledBelow(.List, _) => false
  rule settledBelow(ListItem(res(J, matched(_), _)) _, N) => true requires numLess(J, N)
  rule settledBelow(ListItem(res(J, undecided(_), _)) _, N) => true requires numLess(J, N)
  rule settledBelow(ListItem(resStop(J, _)) _, N) => true requires numLess(J, N)
  rule settledBelow(ListItem(_) Rs, N) => settledBelow(Rs, N) [owise]
  rule leastPend(.List, Lo) => Lo
  rule leastPend(ListItem(pend(I, _, _, _)) Rs, noLeast) => leastPend(Rs, least(I))
  rule leastPend(ListItem(pend(I, _, _, _)) Rs, least(J)) => leastPend(Rs, least(I)) requires numLess(I, J)
  rule leastPend(ListItem(_) Rs, Lo) => leastPend(Rs, Lo) [owise]
  rule leastBound(Rs) => leastOfTwo(leastMatched(Rs, noLeast), leastPend(Rs, noLeast))
  rule leastOfTwo(noLeast, Lo) => Lo
  rule leastOfTwo(least(I), noLeast) => least(I)
  rule leastOfTwo(least(I), least(J)) => least(lesser(I, J))
  rule [t01-requires-holds]: reqBy(I, Th, jHolds, R:KorePattern) => res(I, matched(Th), R)
  rule [t01-requires-not-true]: reqBy(I, _, jFails, R:KorePattern) => res(I, apart, R)
  rule reqBy(I, _, jStop(E), R:KorePattern) => reqStopBy(I, E, R)
  rule reqStopBy(I, evStop(A:Answer), R:KorePattern) => res(I, undecided(A), R)
  rule reqStopBy(I, E, _) => resStop(I, E) [owise]

  // The requires' answers that are no value, of the rules whose number bears at the least number
  // Lo (relevantAt, as relevantWhy reads the undecided verdicts), combined as commuting operands'
  // (worseEv, section 7); vals(.List) where there is none.
  rule reqStopsAt(.List, _) => vals(.List)
  rule reqStopsAt(ListItem(resStop(I, E)) Rs, Lo) => worseEv(E, reqStopsAt(Rs, Lo)) requires relevantAt(I, Lo)
  rule reqStopsAt(ListItem(_) Rs, Lo) => reqStopsAt(Rs, Lo) [owise]
  rule whyEv(noWhy) => vals(.List)
  rule whyEv(why(A:Answer)) => evStop(A)
  rule leastMatched(.List, Lo) => Lo
  rule leastMatched(ListItem(res(I, matched(_), _)) Rs, noLeast) => leastMatched(Rs, least(I))
  rule leastMatched(ListItem(res(I, matched(_), _)) Rs, least(J)) => leastMatched(Rs, least(I)) requires numLess(I, J)
  rule leastMatched(ListItem(_) Rs, Lo) => leastMatched(Rs, Lo) [owise]
  rule relevantAt(_, noLeast) => true
  rule relevantAt(I, least(J)) => notBool numLess(J, I)
  rule relevantWhy(.List, _) => noWhy
  rule relevantWhy(ListItem(res(I, undecided(A:Answer), _)) Rs, Lo) => worse(why(A), relevantWhy(Rs, Lo))
    requires relevantAt(I, Lo)
  rule relevantWhy(ListItem(_) Rs, Lo) => relevantWhy(Rs, Lo) [owise]

  // The results of the rules of the least number I that match T: each right side at its valuation,
  // evaluated (section 7). Each gives one element, none, or no value answer:
  //   succs(Us): every right side that has a value has one element, and Us holds them, in the
  //     order of the rules; a right side with none adds nothing. Where one rule of number I gives a
  //     value, the rules of I that give none change nothing under either of
  //     kk:t03-applied-rule-blocks's readings: under applied-blocks they apply and add no
  //     successor, under undefined-rhs-does-not-block they do not apply, and the number I still
  //     has an applying rule, so no larger rule is tried under either;
  //   stepEmpty: no rule of number I gives a value, t03's point (section 8);
  //   stepDead: no rule of number I gives a value, and one of them has applied all the same, its
  //     ensures false where its term part has a value (stepRule, below; kk:t05-rule-ensures-result);
  //   stepStop(E): a right side with no value answer E, or several values (unsupported), the
  //     worse of them (worseEv).
  rule stepEv(_, _, .List, _) => stepEmpty
  rule stepEv(Cx, Sg, ListItem(res(J, matched(Th), R:KorePattern)) Rs, I)
    => stepRule(stepEv(Cx, Sg, Rs, I), Cx, Sg, Th, ensSplit(cxAt(Cx), R))
    requires J ==Int I
  rule stepEv(Cx, Sg, ListItem(_) Rs, I) => stepEv(Cx, Sg, Rs, I) [owise]
  // One matched rule's result (KDSIDE6). A right side with no ensures split off (ensSplit, section 2)
  // is evaluated as before. One with an ensures E over the term part T denotes T's value where E holds
  // under the match and nothing where it does not (kk:t05-rule-ensures-result [ruling] (1)); the two
  // are read apart, since whether the rule applies rests on T alone (t05 (2); kk:t03-applied-rule-
  // blocks [ruling.kore], App' under either reading):
  //   - E holds: T's values, as a right side's;
  //   - E answers no verdict: as ev reads \and (evAnd's andJd, section 7): an empty T still decides,
  //     else E's answer;
  //   - E fails: stepFailed, on T's answer.
  rule stepRule(S, Cx, Sg, Th, ensNone(R:KorePattern)) => stepAdd(S, ev(rootCx(Cx, R), Sg, .List, Th, R))
  rule stepRule(S, Cx, Sg, Th, ensPart(T:KorePattern, E:KorePattern)) => stepEns(S, jdg(rootCx(Cx, E), Sg, .List, Th, E), ev(rootCx(Cx, T), Sg, .List, Th, T))
  // A plain meet \and(T, E) not written as an ensures (ensPlain, section 2): T's values where E holds,
  // as ev reads \and where E answers no verdict, and the empty set where E fails, t03's point as at
  // any right side with no value (stepEmpty), never stepDead: the applied rule with no successor is
  // t05's convention, read from its written form only (a8's ruling FORM-BEFORE-IDEM, amended).
  rule stepRule(S, Cx, Sg, Th, ensPlain(T:KorePattern, E:KorePattern)) => stepPlainMeet(S, jdg(rootCx(Cx, E), Sg, .List, Th, E), ev(rootCx(Cx, T), Sg, .List, Th, T))
  rule stepPlainMeet(S, jHolds, V) => stepAdd(S, V)
  rule stepPlainMeet(S, jStop(X), V) => stepAdd(S, andJd(jStop(X), V))
  rule stepPlainMeet(S, jFails, _) => stepAdd(S, vals(.List))
  rule stepEns(S, jHolds, V) => stepAdd(S, V)
  rule stepEns(S, jStop(X), V) => stepAdd(S, andJd(jStop(X), V))
  rule stepEns(S, jFails, V) => stepFailed(S, V)
  // E is false and T has one element: the rule has applied and its result has no value, so it gives
  // no successor; the state it applied at is no final configuration (kk:t06-final-configuration: a
  // rule applies to it), and no rule of a larger number is tried (t05 [ruling] (1), (2); in the
  // axioms the result restriction, kk:t02-step-successors [ruling.kore] (3), keeps the state with no
  // successor by that instance). Both readings of kk:t03-applied-rule-blocks agree: T has a value, so
  // under undefined-rhs-does-not-block the rule has not failed by its right side either. The
  // alternatives, taken (MUTATIONS.toml): t05-ensures-dropped-taken (the rule run without its
  // ensures, T's value a successor), t05-ensures-as-requires-taken (stepDead's rule at stepAt,
  // section 5: the rule not applied, the next number tried) and t05-ensures-false-as-empty-rhs-taken
  // (the empty result read as t03's point). Where T has no value the ensures changes nothing: T's
  // empty set is t03's point as at any right side (stepEmpty). Where T answers no value or several,
  // that answer stands, since under undefined-rhs-does-not-block whether the rule applied rests on it.
  rule [t05-ensures-false-applied]: stepFailed(S, vals(ListItem(_:KorePattern))) => stepDeadAdd(S)
  rule stepFailed(S, V) => stepAdd(S, V) [owise]
  // A dead rule beside the others of its number: another's value is a successor (succs); with none
  // the number has an applying rule, so stepDead, whether the others gave nothing (stepEmpty, whose
  // rules then apply or not as t03 reads, leaving no successor either way) or were dead too.
  rule stepDeadAdd(stepEmpty) => stepDead
  rule stepDeadAdd(stepDead) => stepDead
  rule stepDeadAdd(succs(Us)) => succs(Us)
  rule stepDeadAdd(stepStop(E)) => stepStop(E)
  rule stepAdd(stepDead, vals(.List)) => stepDead
  rule stepAdd(stepDead, vals(ListItem(V:KorePattern))) => succs(ListItem(V))
  rule stepAdd(stepDead, E) => stepStop(E) requires notBool isValue(E)
  rule stepAdd(stepStop(E1), E2) => stepStop(worseEv(E2, E1)) requires notBool isValue(E2)
  rule stepAdd(stepStop(E1), E2) => stepStop(E1) requires isValue(E2)
  rule stepAdd(stepEmpty, E) => stepStop(E) requires notBool isValue(E)
  rule stepAdd(succs(_), E) => stepStop(E) requires notBool isValue(E)
  rule stepAdd(stepEmpty, vals(.List)) => stepEmpty
  rule stepAdd(stepEmpty, vals(ListItem(V:KorePattern))) => succs(ListItem(V))
  rule stepAdd(succs(Us), vals(.List)) => succs(Us)
  rule stepAdd(succs(Us), vals(ListItem(V:KorePattern))) => succs(ListItem(V) Us)
  rule stepAdd(S, vals(ListItem(_) ListItem(_) _)) => stepStop(evStop(unsupported(ticketEqS1()))) requires notBool isStepStop(S)
  rule isStepStop(stepStop(_)) => true
  rule isStepStop(_) => false [owise]

  // The successors not seen yet, each once.
  rule unseen(.List, _) => .List
  rule unseen(ListItem(U) Us, Seen) => ListItem(U) unseen(Us, Seen SetItem(U)) requires notBool U in Seen
  rule unseen(ListItem(U) Us, Seen) => unseen(Us, Seen) requires U in Seen
  rule listSet(.List) => .Set
  rule listSet(ListItem(U) Us) => SetItem(U) |Set listSet(Us)
  rule whyAnswer(why(A:Answer)) => A
  rule whyAnswer(noWhy) => unsupported(ticketUnbuilt())

  // A run's end, before it is an answer (endAnswer): the finals reached, as a Set and as a List in
  // the order they were reached (the List serves the end's canonical form, endInOrder, section 13,
  // so that no rule matches the Set); no model, by no entry yet (noModelEnd) or by settled entries,
  // the Set of their full ids (noModelEndAt, the shape of the answer nomodel(Ids)); or another answer.
  rule endOfEv(evStop(A:Answer)) => stopEnd(A)
  rule endOfEv(evNoModel) => noModelEnd
  rule endOfEv(evNoModelAt(Ids:Set)) => noModelEndAt(Ids)
  rule endOfEv(evCondOn(_)) => stopEnd(silentAnswer())   // the premise's answer where it is not split on
  rule endOfEv(_) => stopEnd(unsupported(ticketEqS1())) [owise]   // several values where one is due
  // Whether a run's finals name no datum (names-no-datum, answerNamesNoDatum, beside the declared
  // ends; an observation that decides no end and changes no answer): read where the run
  // ends with its finals (explore), under the readings it ran under, before they are written
  // (endInOrder). Each run of the program (ordersRun's, a fork's one reading) joins its own, so the
  // cell holds true only where every final of every run that reached its finals holds such an
  // element; noFinalsRun where no run did (begun at no value, or a run that stopped). A run of no
  // final is false: done of the empty set names that no state exists, a decided end.
  // A final holds an element no datum names where it holds, at any depth, an application that is
  //   - marked a residual in the readings (pResid, section 7, residual: [t13-rest], a hook's rest
  //     through hookRestBy, t409's classes), whatever its mark (resUnnamed's value is one no
  //     sentence names); or
  //   - an unnamed value: of a function symbol the evaluation reads (unnamedSym, as match reads it,
  //     section 4: a value holds no other application of one), or of an H1 hook whose value at
  //     these arguments is hUnnamed (hookUnnamedAt, as headValueWhy reads it, section 12).
  // Every other application is entered by its arguments; a \dv, a variable or another form names
  // its datum or is no element of this kind.
  rule noDatumJoin(noFinalsRun, B) => noDatum(B)
  rule noDatumJoin(noDatum(A), B) => noDatum(A andBool B)
  rule finalsNameNoDatum(_, _, .List) => false
  rule finalsNameNoDatum(Fa, Sg, L) => everyNamesNoDatum(Fa, Sg, L) [owise]
  rule everyNamesNoDatum(_, _, .List) => true
  rule everyNamesNoDatum(Fa, Sg, ListItem(P:KorePattern) L) => namesNone(Fa, Sg, P) andBool everyNamesNoDatum(Fa, Sg, L)
  rule everyNamesNoDatum(_, _, _) => false [owise]
  rule namesNone(_, Sg, P:KorePattern) => true requires pResid(P) in_keys(Sg)
  rule namesNone(Fa, Sg, `kore'App`(F:KoreSymbolId, Ss:KoreSorts, Ps:KorePatterns))
    => namesNoneAt(unnamedSym(Fa, F) orBool hookUnnamedAt(h1Sym(cxSyOf(Fa), cxAtOf(Fa), F), Fa, F, Ps), Fa, Sg, Ps)
    requires notBool pResid(`kore'App`(F, Ss, Ps)) in_keys(Sg)
  rule namesNone(_, _, _) => false [owise]
  rule namesNoneAt(true, _, _, _) => true
  rule namesNoneAt(false, Fa, Sg, Ps) => namesNoneAll(Fa, Sg, Ps)
  rule namesNoneAll(_, _, .KorePatterns) => false
  rule namesNoneAll(Fa, Sg, `kore'Patterns`(P:KorePattern, Ps:KorePatterns)) => namesNone(Fa, Sg, P) orBool namesNoneAll(Fa, Sg, Ps)
  rule endAnswer(finalsEnd(Fs, _)) => done(Fs)
  rule endAnswer(noModelEnd) => noModelAnswer()
  rule endAnswer(noModelEndAt(Ids:Set)) => nomodel(Ids)
  rule endAnswer(stopEnd(A:Answer)) => A

  // The start: a pattern of the theory, its sort S read as any pattern's. A start that fails a
  // validity condition of a pattern is refused by kk:t463-start-not-valid-pattern (rule
  // t463-start-refused, below; unsupported:invalid-start-guard until L2). Its constructs are slice 1's, and it is
  // ground; it may apply function symbols (fnTerm), and is evaluated first (begin).
  rule <k> stepFrom => sortChecked(sortOf(names(So, Sy), P), P) </k>
       <start> P:KorePattern </start>
       <written> W </written>
       <sorts> So </sorts>
       <symbols> Sy </symbols>
    requires notBool writtenBindFault(W)
  // MINTCENSUS3 (VMINT-05): a binder of the start as written whose bound name occurs free in its
  // body at another sort (\exists{S}(X:B, X:S)) fails kk:t418-variable-binding (3), and
  // kk:t463-start-not-valid-pattern (5) case 5 refuses such a start, (6)-(7) after the text's
  // verdict. Validity is the written pattern's: an alias whose right side drops the argument holding
  // the binder (ignore{}(@X) := a) erases it from <start>, and sortOf compares no binder's sort, so
  // the condition is read on <written>, after the text's verdict and the start's raw literals.
  rule [t463-start-binder-refused]: <k> stepFrom => .K </k>
       <written> W </written>
       <answer> _ => refused(startNotValidPattern()) </answer>
    requires writtenBindFault(W)
  rule writtenBindFault(P:KorePattern) => notBool bindersAgree(P)
  rule writtenBindFault(_) => false [owise]
  // Only a checked start denotes a set at S. It selects no written rule or
  // equation class. The same set identities as in the theory therefore preserve
  // all initial states (t07). Keep the original for validity and the census.
  // In particular oneRead must not erase an ill-sorted fixpoint body before
  // sortOf has checked its meet and every operand against the bound sort.
  rule <k> sortChecked(sorted(S:KoreSort, pass), P:KorePattern) => checkedStart(S, oneBuilt(canonPat(At, .Map, oneRead(names(So, Sy), P)), P)) </k>
       <sorts> So </sorts>
       <symbols> Sy </symbols>
       <attrs> At </attrs>
  rule <k> checkedStart(S:KoreSort, P:KorePattern) => groundChecked(fnTerm(Sy, At, P, false), S, P) </k>
       <start> _ => P </start>
       <symbols> Sy </symbols>
       <attrs> At </attrs>
  rule <k> sortChecked(sorted(_, partial(T)), _) => .K </k>
       <answer> _ => unsupported(T) </answer>
  rule <k> sortChecked(unsorted(partial(T)), _) => .K </k>
       <answer> _ => unsupported(T) </answer>
  // The start fails a validity condition of a pattern against the declarations in $MODULE's scope,
  // as sortOf reads them (undeclared or ill: pattern conditions 3, 1a, 1b, 2 and 4; or noOperand, a
  // chain of no operand at a head declared binary, kk:t691-assoc-chain (1)(f), t463 (5)'s case 6,
  // a8's ruling Q37), with no construct ticket beside it (a construct not read leaves the start's
  // validity unknown, and answers its ticket, above). kk:t463-start-not-valid-pattern (settled): such a start is no
  // pattern of the module's signature at any sort and denotes nothing in any model of its theory
  // ((2), (5)); it is not a start that denotes the empty set ((3)), and the fault is the request's,
  // not the text's ((4)). The request is refused naming the entry ((7)), after the text's verdict and
  // t462's ((6): this is read only once the text is valid and $MODULE names one of its modules).
  // Until L2 it answered unsupported:invalid-start-guard. The alternative, taken (MUTATIONS.toml):
  // t463-start-empty-taken, the start read as denoting the empty set, no finals.
  rule [t463-start-refused]: <k> sortChecked(_, _) => .K </k>
       <answer> _ => refused(startNotValidPattern()) </answer>
    [owise]

  // A start the ground gate refuses may still be read where its only departure from it is element
  // variables, and it is built of non-function heads and injections over them (ngStart, section 4b,
  // NONGROUND): at each valuation such a start denotes one element, its variables theirs
  // (kk:t750-element-variable (2)), and section 4b reads it. Any other start answers the gate's
  // ticket, unsupported:nonground at a variable among them.
  // The gate reads the start alone (P3CUT2, a8's projections decision of 2026-12-09; OBLIGATIONS.md T3,
  // "Consequence"; DECISIONS.md, 2026-12-10). Whether the theory has a model is P3, which kore.k does not
  // compute. The whole-text checks once read here (MODELFIRST) took the stated sentences, the rules, the
  // attributes and the symbols, never the start: a no model they found was no fact a run of the start
  // reaches. Without them a start the gate refuses answers the gate's ticket, which
  // claims nothing about the finals, and a start ngStart admits runs as a ground one does (modelOf, then
  // the run), whose value claims its finals in every model, so where the text has none it holds
  // vacuously. The answer stands beside the text's P3 record (native/controls/c4311-modelfirst-ng-start-
  // bottom-axiom-nomodel's among them), never in place of it.
  rule <k> groundChecked(false, S:KoreSort, P:KorePattern) => ngChecked(ngStart(Sy, At, P), S, P) </k> <symbols> Sy </symbols> <attrs> At </attrs>
  rule <k> ngChecked(true, S:KoreSort, P:KorePattern) => groundChecked(true, S, P) </k>
  rule <k> ngChecked(false, _, P:KorePattern) => .K </k> <symbols> Sy </symbols> <attrs> At </attrs>
       <answer> _ => unsupported(gateTicket(rhsGate(Sy, At, P, false))) </answer>
  // A ground start reads the text's context (ctxOf, convCtx, freePremCx, cplCx, stepTermsCx), then modelOf: the rules
  // (prepare).
  // The context also holds the closed subsort relation and the symbols an overload attribute names,
  // read from the attributes of every axiom of the scope, rules among them (section 18).
  // jsonCx and ovlCx, last, keep the text's JSON walks and its overload walks once (section 11, JSONK's
  // jsonTextOf; section 3b, ovlScanIds and ovlReachOf; cost only).
  // resCx, first after convCtx, keeps the symbols by result sort and the injection symbols once
  // (kore-match.k, beside cycResIs; cost only).
  rule <k> groundChecked(true, S:KoreSort, P:KorePattern) => modelOf(ovlCx(jsonCx(keptCx(linkCx(stepTermsCx(cplCx(freePremCx(resCx(convCtx(ctxOf(St, At, Sy, S), St Hs)), St Hs, P)), Hs, P))))), S, P) </k>
       <symbols> Sy </symbols>
       <attrs> At </attrs>
       <stated> St </stated>
       <rules> Hs </rules>
  // modelOf: the step from the context to the rules (prepare). It checks no model: kore.k owns P1 and
  // P2, and whether the theory has any model is P3, which kore.k does not compute (a8's projections
  // decision of 2026-12-09; OBLIGATIONS.md T3, "Consequence"; DECISIONS.md 2026-12-10). A done(Fs)
  // claims that Fs denotes the finals in every model of the text, and undetermined(E) and
  // unwritable(S, E) state their claims about every model too, so where the text has no model each
  // holds vacuously; unsupported(T) claims nothing about the finals. So the run reads no check of the
  // whole text for a contradiction, and withholds no value where the text might have no model. A
  // nomodel the ground run itself reaches (t836 during the steps, a hook's own sentence decided false
  // where the run applies its symbol) must be true (T3), and the run's own derivation is its argument.
  // A no-model text's P3 record stands beside whatever the run answers (native/tools/expect.ts's rule
  // P3_BESIDE). The name modelOf and the label [t396-member-parametric-before-nomodel] are kept as
  // the mutations and records name them; neither names a model check.
  // One ticket comes first (KDVARMEM; a8's ruling of 2026-12-05 on KCore's reading of t396 (14)): where a
  // sort-parametric overload member occurs (ovlMemberParametric, section 3; rule
  // [t396-member-parametric-before-nomodel]) the run answers unsupported:overload-member-parametric-unread, since the
  // step's readers may miss the member's instances as generators (ctorSym's isPlainSym, cycResIs's
  // declared result): native/controls/c5510-kdvarmem-var-result-member-base-value. A ticket is never wrong.
  rule [t396-member-parametric-before-nomodel]: <k> modelOf(Cx, _, _) => .K </k>
       <answer> _ => unsupported(ticketOvlParam()) </answer>
    requires ovlMemberParametric(cxFa(Cx))
  rule <k> modelOf(Cx, S:KoreSort, P:KorePattern) => prepared(prepare(Cx, Sy, At, Hs, St, S), Cx, P) </k>
       <symbols> Sy </symbols>
       <attrs> At </attrs>
       <rules> Hs </rules>
       <stated> St </stated>
    requires notBool ovlMemberParametric(cxFa(Cx))
  rule totalWithFnEntry() => "kk:t465-total-with-function"
  rule convLawEntry() => "kk:t406-ctor-algebraic-attribute"
  rule writtenPairs(At) => listOr(At:Map [ subPairsKey ] orDefault .List, .List)   // .List at no entry, and at an entry of no List (CASTSA; no text reaches it: the writer invariant beside idxIn)
  // No injection is admitted as a generator: a read sentence at S that applies an injection into S
  // fails section 5b's set-aside (njInjIntoA). (An injection inj{A, S} that S's no-junk sentence
  // lists, \exists V:A. inj{A, S}(V), is a generator, not an over-count, by k-rust-a8's ruling of
  // 2026-12-03 20:10 on COUNT2's overload texts, c1616 and c1810; the argument for admitting it, for
  // a reader that would, is kore.k's at cbe500386e.)
  // A cell collection's sort over S whose only written pair below it is its own cell's (KDC2051,
  // native/controls/c2051-kdt260apart-cell-meets-collection). kompile writes the subsort pair of a
  // cell collection's instance sort C into the collection's sort L (kk:t260-cell-collection-subsort
  // [ruling.kore]), so sortHasBelow(L) holds and [listhole-nojunk-coll-closed] counted L's own unit,
  // element and concatenation over S (no caller asks it since lane NJGUARD). Where C is S itself (L's instance sort by kk:t405-hook-attribute
  // [ruling.kore] (5)'s reader's test, instanceSort) and every written pair into L is (S, L), the
  // restriction stays closed: under the registry's decided reading one-cell-collection (parameter
  // cell-below-its-collection, t260 (3); rule t260-cell-below-its-collection) inj{S, L}(c) is the
  // collection of the one instance c (for a Map collection, the binding of c's key to c), so at c in C
  // it is one of L's restricted collections (kk:t34-collection-values (2), (3): the finite collections
  // of items of the restricted carriers), and every other element below L is injected through S (a
  // chain X < .. < L ends in a written pair, here (S, L); X < S is the sortHasBelow(S) test).
  // Under t260's reading apart the text has no model (P3's); under the meet alone (inj{S, L}(c)
  // some collection) a collection holding an item outside C may be its value, so the condition rests
  // on the decided reading, as c2051's default end does. A second written pair (X, L) keeps the ticket:
  // inj{X, L}'s values are the model's to choose, elements the argument does not cover.
  // L's concatenation of two restricted collections that share an instance is t207 (5)'s open point
  // (kk:t207-hook-result-sort): under dedup it is their union, a finite collection of items of C, in
  // L's restricted carrier; under no-value it is the empty set. Either way the restriction is closed
  // under it, so the argument reads no t207 (5) reading.
  // The guard is njCellPair, one test at the sites that use it (through rule [kdc2051-cell-inj-kept] section 5b's njReadForms and SINGLEWIT's witnessed
  // disjuncts): the reading is one-cell-collection (t260OneCell, rule t260-one-cell-collection-value,
  // native/DEFAULTS.toml's row cell-below-its-collection; any other reading of that point, the meet
  // alone among them, is no value of it and keeps the ticket), (S, L) is a written pair, S is L's
  // instance sort by kk:t405-hook-attribute [ruling.kore] (5) (instanceSort), and (S, L) is the only
  // written pair into L (njOnlyBelow). Alternative (MUTATIONS.toml kdc2051-cell-inj-any): every read
  // injection into L is let through at [listhole-nojunk-coll-inj], the guard dropped there (killed by
  // c4504). Dropping it at this branch alone is masked: the pair's read subsort sentence applies
  // inj{X, L}, which [listhole-nojunk-coll-inj] still refuses.

  // The registry's decided reading of kk:t260-cell-collection-subsort (3), one-cell-collection
  // (native/DEFAULTS.toml, row cell-below-its-collection): inj{C, Y}(c) is the collection of the one
  // instance c. kore.k takes it at every run (KDEFAULTS, section 14), and reads it here, at
  // njCellPair (rule kdc2051-cell-below-kept). No mutation takes the reading apart: its only effect
  // was a no model, P3's (t260-apart-taken is retired with the check that read it, P3CUT2).
  rule [t260-one-cell-collection-value]: t260OneCell() => true
  rule [kdc2051-cell-below-kept]: njCellPair(Sy, At, S:KoreSort, L:KoreSort)
    => t260OneCell() andBool subPair(S, L) in writtenPairs(At) andBool instanceSort(Sy, At, cellsIn(At), L) ==K someSort(S)
       andBool njOnlyBelow(S, L, writtenPairs(At))
  rule njOnlyBelow(_, _, .List) => true
  rule njOnlyBelow(S:KoreSort, L:KoreSort, ListItem(subPair(A:KoreSort, B:KoreSort)) Ps:List) => (B =/=K L orBool A ==K S) andBool njOnlyBelow(S, L, Ps)
  rule njOnlyBelow(S:KoreSort, L:KoreSort, ListItem(_) Ps:List) => njOnlyBelow(S, L, Ps) [owise]
  // nested disjunctions of one sort, flattened
  rule wtFlat(\or { S:KoreSort } ( Ds:KorePatterns )) => \or { S } ( toPats(wtFlatL(S, patList(Ds))) )
  rule wtFlat(P:KorePattern) => P [owise]
  rule wtFlatL(_, .List) => .List
  rule wtFlatL(S:KoreSort, ListItem(\or { S2:KoreSort } ( Es:KorePatterns )) L) => wtFlatL(S, patList(Es)) wtFlatL(S, L)
    requires S2 ==K S
  rule wtFlatL(S:KoreSort, ListItem(D) L) => ListItem(D) wtFlatL(S, L) [owise]
  // the disjuncts other than \bottom, each with its vacuous \exists prefix dropped (ledger (32),
  // r17 blind1-step5b's note N1). A disjunct written twice reaches here once: the sentence is read in
  // NORMREAD's form, whose \or holds each operand once (NORMREAD-IDEM, canonJoin). Not read (a
  // residue): copies that differ in a vacuous binder, \or(\exists X. c(), c(), ..), list c twice and
  // the form is not the one-generator one, a ticket. \exists{D}(X:T, P) denotes the
  // union over every element of M_T of [P] at X valued so (kk:t745-propositional-connectives-
  // quantifiers (2); introduction-to-matching-logic.tex:727-742); with no variable free in P, [P] is
  // one set at each of them, and M_T is non-empty in every model (tex:705-707;
  // kk:t192-sort-no-constructor (1)), so it denotes [P]; \exists X. \bottom is \bottom, dropped. Only a
  // closed body is unwrapped (freeVars empty), so no binder that holds a variable is dropped. So the
  // one-generator form below ([forcedeq-nojunk-one]) is read where the sentence denotes c's set
  // whatever the copies and vacuous binders around it. The alternative, the binder kept, is the
  // mutation nojunk-one-generator-binder-kept (MUTATIONS.toml): PRECISION-ONLY, since kayo's boundary
  // reads that sentence as UnreadAxiom (kayo item 44), so its control,
  // controls/c12303-nojunk-one-generator-vacuous-binder, is Unjudged and its ticket no kill.
  rule njOneGens(.KorePatterns) => .List
  rule njOneGens(`kore'Patterns`(P:KorePattern, Ds:KorePatterns)) => njOneAdd(njOneBare(P), njOneGens(Ds))
  rule njOneBare(\exists { _:KoreSort } ( _:KoreElemVar , P:KorePattern )) => njOneBare(P)
    requires freeVars(P, .Set) ==K .Set
  rule njOneBare(P:KorePattern) => P [owise]
  rule njOneAdd(\bottom { _:KoreSort } ( ), L:List) => L
  rule njOneAdd(P:KorePattern, L:List) => ListItem(P) L [owise]
  // the body's disjuncts, at D with no sort variable
  rule cbBodyOk(Ds:List, Ns:List, D:KoreSort, M:Int) => cbPairsOk(Ds, Ns, D, .Set, 0, M)
    requires sortVarsOf(D) ==K .Set
  rule cbBodyOk(_, _, _, _) => false [owise]
  // the disjuncts: \or flattened at any number of operands and any nesting
  rule cbDisj(\or { _:KoreSort } ( Ps:KorePatterns )) => cbDisjs(Ps)
  rule cbDisj(P:KorePattern) => ListItem(P) [owise]
  rule cbDisjs(.KorePatterns) => .List
  rule cbDisjs(`kore'Patterns`(P:KorePattern, Ps:KorePatterns)) => cbDisj(P) cbDisjs(Ps)
  // each disjunct \equals{D, _}(Xi:D, Xj:D) with i < j, each pair once; then every pair is met
  // (the pairs met are distinct, so their count is the Set's size; at M(M - 1)/2 every pair is met)
  rule cbPairsOk(.List, _, _, _, C:Int, M:Int) => C ==Int (M *Int (M -Int 1)) /Int 2
  rule cbPairsOk(ListItem(P:KorePattern) Ds:List, Ns:List, D:KoreSort, Ps:Set, C:Int, M:Int) => cbPairsAt(cbPairOf(P, Ns, D), Ds, Ns, D, Ps, C, M)
  rule cbPairsOk(_, _, _, _, _, _) => false [owise]
  rule cbPairsAt(cbPr(I:Int, J:Int), Ds:List, Ns:List, D:KoreSort, Ps:Set, C:Int, M:Int) => cbPairsOk(Ds, Ns, D, Ps |Set SetItem(cbPr(I, J)), C +Int 1, M)
    requires notBool (cbPr(I, J) in Ps:Set)
  rule cbPairsAt(_, _, _, _, _, _, _) => false [owise]
  rule cbPairOf(\equals { D:KoreSort , _:KoreSort } ( `kore'ElemVar`(X:KoreId, D) , `kore'ElemVar`(Y:KoreId, D) ), Ns:List, D)
    => cbPairIdx(cbIdx(Ns, X, 0), cbIdx(Ns, Y, 0))
  // T842W: \in{D, _}(Xi:D, Xj:D) denotes the whole carrier where Xi's element is in Xj's set, that is
  // where the two are one element (both singletons, tex:727), and nothing elsewhere: \equals' set
  // (tex:880-885), so the pair is read alike (native/controls/c5315).
  rule cbPairOf(\in { D:KoreSort , _:KoreSort } ( `kore'ElemVar`(X:KoreId, D) , `kore'ElemVar`(Y:KoreId, D) ), Ns:List, D)
    => cbPairIdx(cbIdx(Ns, X, 0), cbIdx(Ns, Y, 0))
  rule cbPairOf(_, _, _) => cbNoPair [owise]
  // EQORD (review r17 blind1-step5b's sweep): the pair {i, j} in either operand order. \equals{D, _}(Xi,
  // Xj) and \equals{D, _}(Xj, Xi) denote one set at every valuation, the carrier where [Xi] and [Xj]
  // are the same set (kk:t746-definedness-equality-membership [ruling] (1)), and so do \in{D, _}(Xi, Xj)
  // and \in{D, _}(Xj, Xi), the carrier where they share an element (\ceil of their \and, which is
  // commutative). The operand order is a same-theory relation (a8's ruling of 2026-12-14, corrected
  // the same day: outside an equation axiom's conclusion, here a disjunct of the bound sentence), so
  // the disjunct names the same pair of positions either way; the count above (M(M - 1)/2 distinct
  // pairs) is unchanged. Before EQORD a disjunct written with the later-bound variable first was no
  // pair, the bound sentence was not read and its pigeonhole forced nothing: c10751's text with
  // \equals(Z, Y) for \equals(Y, Z) answered unsupported:eq-silent against {done}
  // (controls/c10751-pigeonhole-function-constants against c11753-bound-pair-written-reversed).
  // The alternative, the pair read in the written order alone, is the mutation
  // bound-pair-written-order (MUTATIONS.toml).
  rule cbPairIdx(I:Int, J:Int) => cbPr(I, J) requires I >=Int 0 andBool I <Int J
  rule [bound-pair-either-order]: cbPairIdx(I:Int, J:Int) => cbPr(J, I) requires J >=Int 0 andBool J <Int I
  rule cbPairIdx(_, _) => cbNoPair [owise]
  rule cbIdx(.List, _, _) => -1
  rule cbIdx(ListItem(X:KoreId) _:List, X, I:Int) => I
  rule cbIdx(ListItem(_) Ns:List, X:KoreId, I:Int) => cbIdx(Ns, X, I +Int 1) [owise]
  // (2): the nullary symbols at D with a written one-value sentence, once each, in the text's order
  rule cbHeads(_, _, .List) => .List
  rule cbHeads(Sy, D:KoreSort, ListItem(stated(_, P:KorePattern, As:List)) L) => cbAddNew(cbOneVal(Sy, D, P), cbHeads(Sy, D, L))
    requires notBool claimAttr(As)
  rule cbHeads(Sy, D:KoreSort, ListItem(_) L) => cbHeads(Sy, D, L) [owise]
  rule cbOneVal(Sy, D:KoreSort, \exists { _:KoreSort } ( `kore'ElemVar`(V:KoreId, D) ,
                  \equals { D , _:KoreSort } ( `kore'ElemVar`(V, D) , `kore'App`(C:KoreSymbolId, .KoreSorts, .KorePatterns) ) ))
    => ListItem(C) requires cbNullaryAt(Sy, C, D)
  rule cbOneVal(Sy, D:KoreSort, \exists { _:KoreSort } ( `kore'ElemVar`(V:KoreId, D) ,
                  \equals { D , _:KoreSort } ( `kore'App`(C:KoreSymbolId, .KoreSorts, .KorePatterns) , `kore'ElemVar`(V, D) ) ))
    => ListItem(C) requires cbNullaryAt(Sy, C, D)
  rule cbOneVal(_, _, _) => .List [owise]
  rule cbNullaryAt(Sy, C:KoreSymbolId, D:KoreSort) => cbNullaryDecl(Sy:Map [ C ] orDefault C, D) requires C in_keys(Sy)
  rule cbNullaryAt(_, _, _) => false [owise]
  rule cbNullaryDecl(sym(.KoreSortVars, .KoreSorts, R:KoreSort, _), D:KoreSort) => R ==K D
  rule cbNullaryDecl(_, _) => false [owise]
  rule cbAddNew(.List, L:List) => L
  rule cbAddNew(ListItem(C) _:List, L:List) => #if C in L:List #then L #else ListItem(C) L #fi
  // (3): the written apart pairs at D of two nullary applications
  rule cbAparts(_, .List) => .Set
  rule cbAparts(D:KoreSort, ListItem(stated(_, \not { D } ( \and { D } ( `kore'Patterns`(`kore'App`(C:KoreSymbolId, .KoreSorts, .KorePatterns),
                  `kore'Patterns`(`kore'App`(E:KoreSymbolId, .KoreSorts, .KorePatterns), .KorePatterns)) ) ), As:List)) L)
    => SetItem(cbAp(C, E)) |Set SetItem(cbAp(E, C)) |Set cbAparts(D, L)
    requires C =/=K E andBool notBool claimAttr(As)
  rule cbAparts(D:KoreSort, ListItem(_) L) => cbAparts(D, L) [owise]
  // (4): cbBest(Ap, P, Sum, B, Cap), as FINCOUNT's exact search (KEYSORDER5) at weight one: the
  // largest count of a set of pairwise apart patterns that extends a set already chosen, Sum that
  // set's count, P the patterns after the chosen ones in the list that are apart from every chosen
  // one, B the best so far; the larger of B and that count, or B where B has reached Cap. At P's
  // first pattern C both branches are taken: the sets with C (P narrowed to the later patterns apart
  // from C, cbPick) and those without. A branch is cut (cbBestAt false) only where Sum plus every
  // pattern left cannot exceed B, or where B has reached Cap. cbAp is recorded both ways, so testing
  // C against each later pattern reads the pair once.
  rule cbBest(_, .List, Sum:Int, B:Int, _) => maxInt(Sum, B)
  rule cbBest(Ap, ListItem(C:KoreSymbolId) L:List, Sum:Int, B:Int, Cap:Int)
    => cbBestAt(B <Int Cap andBool Sum +Int size(L:List) +Int 1 >Int B, Ap, C, L, Sum, B, Cap)
  rule cbBest(Ap, ListItem(_) L:List, Sum:Int, B:Int, Cap:Int) => cbBest(Ap, L, Sum, B, Cap) [owise]
  rule cbBestAt(false, _, _, _, Sum:Int, B:Int, _) => maxInt(Sum, B)
  rule cbBestAt(true, Ap, C:KoreSymbolId, L:List, Sum:Int, B:Int, Cap:Int)
    => cbBest(Ap, L, Sum, cbBest(Ap, cbPick(Ap, C, L), Sum +Int 1, B, Cap), Cap)
  rule cbPick(_, _, .List) => .List
  rule cbPick(Ap:Set, C:KoreSymbolId, ListItem(E:KoreSymbolId) L:List) => ListItem(E) cbPick(Ap, C, L)
    requires cbAp(C, E) in Ap:Set
  rule cbPick(Ap:Set, C:KoreSymbolId, ListItem(_) L:List) => cbPick(Ap, C, L) [owise]

  // Forced equalities (FORCEDEQ; k-rust-a8's ruling G1b of 2026-12-02: ground congruence closure over
  // read equalities is sound in every model and in scope, and so is the finite-carrier pigeonhole,
  // a no-junk sentence taken as the carrier). Two ground terms the text makes one set in every model,
  // though no sentence writes them equal by name, are recorded in the facts (forcedEq, both ways, in
  // the apart Set, as ovlPair is) once, when the context is built (ctxRead, section 6), and the
  // matcher reads them by membership (rule forcedeq-meet, section 4). Each source below holds in
  // every model of the text; the argument is at its rule. They are read from written sentences
  // (<stated>, the theory after the errata filter; a sentence with simplification{}() is a claim and
  // states nothing, kk:t217-simp-ens), never from <rules>.
  //   (a) A written ground equality \equals{S, R}(A, B), A and B applications all the way down of
  //       symbols that carry no hook, at sort arguments with no sort variable (fcPlain): \equals
  //       denotes the whole carrier where its operands denote one set and nothing elsewhere
  //       (introduction-to-matching-logic.tex:880-885), and an axiom holds where it denotes the whole
  //       carrier, so A and B are one set in every model (rule forcedeq-written). The bare form only:
  //       canonPat has already read \implies(\top, Q) as Q and \and(t, \top) as t wherever the
  //       form is no key (OWEDFIX, UNITS), so those spellings reach here bare; an equation axiom
  //       of a function symbol keeps its \implies and is not read here.
  //   (b) A written carrier bound (rule forcedeq-pigeonhole): the bound sentence t842's check reads
  //       (the form cbBodyOk reads) makes the carrier of D at most n elements
  //       (kk:t842-carrier-bound-nomodel reason (4)(i)). Let C and E be two of cbHeads' nullary
  //       symbols at D, each with a written one-value sentence, whose at-least part gives it an
  //       element (tex:960-964), not written apart, and let X be n - 1 of cbHeads' symbols each
  //       written apart from C and from E and pairwise apart (cbAparts; the largest such set is
  //       cbBest's exact maximum over the symbols apart from both, fcCommon). Then X with C is n
  //       non-empty pairwise disjoint subsets of a carrier of at most n elements: each is one
  //       element and together they are all of D. E is non-empty and shares no element with any of
  //       X, so E lies within C, one element: E and C are one set. Only the at-least parts and
  //       written apartness are read, so this holds under each reading of kk:t400-ctor-functional,
  //       as t842's check does; no default is read. The test is symmetric in C and E and a maximum,
  //       so it reads no visit order. Where C and E are written apart, X with both is n + 1 apart
  //       symbols and t842's check has answered nomodel before this is read. At n = 1, X is empty:
  //       any two such symbols at D are one.
  //   (c) A one-element no-junk sentence (rule forcedeq-nojunk-one): \or{D}(c{}(), \bottom{D}()), the
  //       form rule t192-nojunk-one-collapse reads, denotes c's set at every valuation, and holds
  //       only where c's set is all of D (kk:t192-sort-no-constructor (3)); where c has exactly one
  //       value (oneValueWhy: its at-most part, which at a symbol kk:t400-ctor-functional's test
  //       selects is its default one-value only, as at t192-nojunk-one-collapse), D has exactly one
  //       element. A nullary symbol e at D with a value (valuedAt: the at-least part) is a non-empty
  //       subset of D, so e and c are one set.
  //   Congruence (rule forcedeq-congruence): one set is an equivalence, and a symbol's application
  //   to a set is the union of its applications at the set's elements (tex:704-715, the pointwise
  //   extension), so f(s1, .., sn) and f(t1, .., tn) at one sort arguments are one set wherever each
  //   si and ti are. The closure is taken over the terms the seeds hold and their subterms (fcTerms):
  //   the least congruence holding the seeds on those terms, computed as classes (kore-eval.k,
  //   section 6, "the forced equalities' closure"), the same Set whatever order the terms are listed in.
  //   The closure's pairs are recorded with no consistency test (FCP3, below the closure's rules):
  //   where they meet a fact in no model, the text has none, which is P3.
  // Not read: equalities under a premise or with variables, terms holding a hooked symbol or a \dv,
  // a no-junk sentence of two generators or more, t842's class (ii) (decided where it leaves no model
  // since T842W, not read for forced equalities), an apartness not written.
  rule forcedRecord(Fa, St) => forcedWith(Fa, St, fcSeeds(Fa, St))
  rule forcedWith(Fa, _, .List) => Fa
  rule forcedWith(Fa, _, Seeds:List) => forcedFrom(Fa, fcClassesOf(Seeds)) [owise]
  rule forcedFrom(Fa, C:FcCls) => fcOnes(forcedPut(Fa, fcClose(C)), C)
  rule forcedPut(facts(Fu, Di, In, At, Sy), R:Set) => facts(Fu, Di |Set R, In, At, Sy)
  rule forcedPut(Fa, _) => Fa [owise]
  // Derived one-value facts (a8's FORCEDEQ ruling on ledger (15), "one-value facts unread at an
  // equation's argument", (1a) and (1b)). Each closed class is one set in every model (above). Where
  // a member is one element (valuesIn noWhy: each of its heads' one-value facts) the class is one
  // element (ONE), and a non-empty class is NE. The candidates are the terms c{}() of U whose
  // nullary symbol c is declared without sort parameters (isPlainSym: oneValueWhy is keyed on the
  // symbol) and has no one-value fact yet (fcCand). For a candidate c in class R:
  //   (1a) R ONE: c is that one element, so c has exactly one value (rule
  //        [forcedeq-one-value-member]). A written a = b with b one element gives a's, and so does
  //        every other pair the closure holds, each one set in every model.
  //   (1b) R NE and c carries function{}() (fnAttr, by name: kk:t811-function-attribute-arguments's
  //        default): c is non-empty and has at most one element
  //        (kk:t244-eq-many-valued-no-functional's bound on function{}()), so exactly one (rule
  //        [forcedeq-one-value-argument]). R is NE where it is ONE, or where a holder t of R (a term of
  //        U with a member of R as an argument) lies in an NE class: t is then non-empty, an
  //        application of a symbol to sets is the union of its applications at their elements, empty
  //        where an argument is (introduction-to-matching-logic.tex:704-715), so that member is
  //        non-empty, and R is one set (fcHeldNonEmpty walks the holders' classes up from R, each once,
  //        until a ONE class). So a written g(a) = v with v one element makes a non-empty.
  // Only written sentences reach the closure (the seeds above, never an equation axiom, which keeps
  // its \implies and its number), so every source is unconditional; an equation instance whose
  // premise holds is not read here. Each fact holds in every model of the text, and oneValueWhy's
  // readers read a one-value fact as a premise (the term is one element), so a reader that decides
  // with it decides truly; a reader that decides only where the fact is absent (zeroStepHeld's
  // take of an unread sentence at a partial function, above) then keeps its ticket. A new fact can
  // make another class ONE, so the rounds go on until a round adds none: each adds at least one
  // fact of a finite set of symbols. A candidate's verdict reads its class and the classes above it
  // only, never the order of members or of U. Where U holds no candidate nothing here reads valuesIn.
  rule fcOnes(Fa, C:FcCls) => fcOnesBy(Fa, C, fcOnesNew(Fa, C, fcCandsIn(Fa, fcTermsOf(C))))
  // a round that adds no fact not already in Fu ends the rounds (so they end whatever reads Fu)
  rule fcOnesBy(facts(Fu, Di, In, At, Sy), C:FcCls, N:Set) => fcOnes(facts(Fu |Set N, Di, In, At, Sy), C)
    requires N -Set Fu =/=K .Set
  rule fcOnesBy(Fa, _, _) => Fa [owise]
  rule fcCandsIn(_, .List) => .List
  rule fcCandsIn(Fa, ListItem(`kore'App`(C:KoreSymbolId, .KoreSorts, .KorePatterns)) L:List)
    => #if fcCand(Fa, C) #then ListItem(`kore'App`(C, .KoreSorts, .KorePatterns)) #else .List #fi fcCandsIn(Fa, L)
  rule fcCandsIn(Fa, ListItem(_) L:List) => fcCandsIn(Fa, L) [owise]
  rule fcCand(facts(Fu, Di, In, At, Sy), C:KoreSymbolId)
    => isPlainSym(Sy:Map [ C ] orDefault C) andBool oneValueWhy(facts(Fu, Di, In, At, Sy), C) =/=K noWhy
    requires C in_keys(Sy)
  rule fcCand(_, _) => false [owise]
  rule fcOnesNew(_, _, .List) => .Set
  rule fcOnesNew(Fa, C:FcCls, ListItem(T:KorePattern) L:List) => fcOneAt(Fa, C, T) |Set fcOnesNew(Fa, C, L)
  rule fcOnesNew(Fa, C:FcCls, ListItem(_) L:List) => fcOnesNew(Fa, C, L) [owise]
  rule [forcedeq-one-value-member]: fcOneAt(Fa, fcCls(_, Cl:Map, Mb:Map, _, _), `kore'App`(A:KoreSymbolId, .KoreSorts, .KorePatterns))
    => SetItem(fcOne(A))
    requires fcClsOne(Fa, Mb, Cl [ `kore'App`(A, .KoreSorts, .KorePatterns) ] orDefault `kore'App`(A, .KoreSorts, .KorePatterns))
  rule [forcedeq-one-value-argument]: fcOneAt(Fa, fcCls(_, Cl:Map, Mb:Map, Ho:Map, _), `kore'App`(A:KoreSymbolId, .KoreSorts, .KorePatterns))
    => SetItem(fcOne(A))
    requires notBool fcClsOne(Fa, Mb, Cl [ `kore'App`(A, .KoreSorts, .KorePatterns) ] orDefault `kore'App`(A, .KoreSorts, .KorePatterns))
     andBool fnAttr(cxAtOf(Fa), A)
     andBool fcHeldNonEmpty(Fa, Cl, Mb, Ho, fcMembers(Ho, Cl [ `kore'App`(A, .KoreSorts, .KorePatterns) ] orDefault `kore'App`(A, .KoreSorts, .KorePatterns)),
                            SetItem(Cl [ `kore'App`(A, .KoreSorts, .KorePatterns) ] orDefault `kore'App`(A, .KoreSorts, .KorePatterns)))
  rule fcOneAt(_, _, _) => .Set [owise]
  rule fcClsOne(Fa, Mb:Map, R:KItem) => fcAnyOne(Fa, fcMembers(Mb, R))
  rule fcAnyOne(_, .List) => false
  rule fcAnyOne(Fa, ListItem(T:KorePattern) L:List) => valuesIn(Fa, T) ==K noWhy orElseBool fcAnyOne(Fa, L)
  rule fcAnyOne(Fa, ListItem(_) L:List) => fcAnyOne(Fa, L) [owise]
  // the holders to read, each read at its class's representative, each class once
  rule fcHeldNonEmpty(_, _, _, _, .List, _) => false
  rule fcHeldNonEmpty(Fa, Cl:Map, Mb:Map, Ho:Map, ListItem(T) W:List, Seen:Set) => fcHeldNonEmpty(Fa, Cl, Mb, Ho, W, Seen)
    requires (Cl [ T ] orDefault T) in Seen
  rule fcHeldNonEmpty(Fa, Cl:Map, Mb:Map, Ho:Map, ListItem(T) W:List, Seen:Set)
    => fcClsOne(Fa, Mb, Cl [ T ] orDefault T)
       orElseBool fcHeldNonEmpty(Fa, Cl, Mb, Ho, W fcMembers(Ho, Cl [ T ] orDefault T), Seen SetItem(Cl [ T ] orDefault T))
    [owise]
  rule fcSeeds(Fa, St) => fcWritten(Fa, St) fcBounds(cxSyOf(Fa), St, St) fcNj(Fa, St)
  // (a): a written ground equality of plain terms
  rule fcWritten(_, .List) => .List
  rule [forcedeq-written]: fcWritten(Fa, ListItem(stated(_, \equals { _:KoreSort , _:KoreSort } ( A:KorePattern , B:KorePattern ), As:List)) L)
    => fcPairIf(A =/=K B andBool fcPlain(Fa, A) andBool fcPlain(Fa, B), A, B) fcWritten(Fa, L)
    requires notBool claimAttr(As)
  rule fcWritten(Fa, ListItem(_) L) => fcWritten(Fa, L) [owise]
  rule fcPlain(Fa, `kore'App`(F:KoreSymbolId, Ss:KoreSorts, Ps:KorePatterns))
    => hookOf(cxAtOf(Fa), F) ==String "" andBool sortVarsIn(sortList(Ss)) ==K .Set andBool fcPlainAll(Fa, Ps)
    requires F in_keys(cxSyOf(Fa))
  rule fcPlain(_, _) => false [owise]
  rule fcPlainAll(_, .KorePatterns) => true
  rule fcPlainAll(Fa, `kore'Patterns`(P:KorePattern, Ps:KorePatterns)) => fcPlain(Fa, P) andBool fcPlainAll(Fa, Ps)
  rule fcPairIf(true, A:KorePattern, B:KorePattern) => ListItem(fcPair(A, B))
  rule fcPairIf(false, _, _) => .List
  rule fcNullPair(B:Bool, C:KoreSymbolId, E:KoreSymbolId)
    => fcPairIf(B, `kore'App`(C, .KoreSorts, .KorePatterns), `kore'App`(E, .KoreSorts, .KorePatterns))
  // (b): the bound sentence, read by cbBodyOk, then the pigeonhole at each pair of heads
  rule fcBounds(_, _, .List) => .List
  rule fcBounds(Sy, St, ListItem(stated(_, \forall { _:KoreSort } ( `kore'ElemVar`(X:KoreId, D:KoreSort) , B:KorePattern ), As:List)) L)
    => fcPeel(Sy, St, B, ListItem(X), D, 1, true) fcBounds(Sy, St, L)
    requires notBool claimAttr(As)
  rule fcBounds(Sy, St, ListItem(_) L) => fcBounds(Sy, St, L) [owise]
  rule fcPeel(Sy, St, \forall { _:KoreSort } ( `kore'ElemVar`(X:KoreId, E:KoreSort) , B:KorePattern ), Ns:List, D:KoreSort, M:Int, Ok:Bool)
    => fcPeel(Sy, St, B, Ns ListItem(X), D, M +Int 1, Ok andBool E ==K D andBool notBool (X in Ns:List))
  rule fcPeel(Sy, St, B:KorePattern, Ns:List, D:KoreSort, M:Int, Ok:Bool)
    => fcPigeon(Ok andBool M >=Int 2 andBool cbBodyOk(cbDisj(B), Ns, D, M), cbAparts(D, St), cbHeads(Sy, D, St), M -Int 1)
    [owise]
  rule fcPigeon(true, Ap:Set, Hs:List, N:Int) => fcPigeonOf(Ap, Hs, Hs, N)
  rule fcPigeon(false, _, _, _) => .List
  rule fcPigeonOf(_, _, .List, _) => .List
  rule fcPigeonOf(Ap:Set, Hs:List, ListItem(C:KoreSymbolId) L:List, N:Int) => fcPigeonWith(Ap, Hs, C, Hs, N) fcPigeonOf(Ap, Hs, L, N)
  rule fcPigeonOf(Ap:Set, Hs:List, ListItem(_) L:List, N:Int) => fcPigeonOf(Ap, Hs, L, N) [owise]
  rule fcPigeonWith(_, _, _, .List, _) => .List
  rule [forcedeq-pigeonhole]: fcPigeonWith(Ap:Set, Hs:List, C:KoreSymbolId, ListItem(E:KoreSymbolId) L:List, N:Int)
    => fcNullPair(C =/=K E andBool notBool (cbAp(C, E) in Ap:Set) andBool cbBest(Ap, fcCommon(Ap, C, E, Hs), 0, 0, N -Int 1) >=Int N -Int 1, C, E)
       fcPigeonWith(Ap, Hs, C, L, N)
  rule fcPigeonWith(Ap:Set, Hs:List, C:KoreSymbolId, ListItem(_) L:List, N:Int) => fcPigeonWith(Ap, Hs, C, L, N) [owise]
  // the heads written apart from both C and E, in cbHeads' order
  rule fcCommon(_, _, _, .List) => .List
  rule fcCommon(Ap:Set, C:KoreSymbolId, E:KoreSymbolId, ListItem(H:KoreSymbolId) L:List)
    => #if cbAp(C, H) in Ap:Set andBool cbAp(E, H) in Ap:Set #then ListItem(H) #else .List #fi fcCommon(Ap, C, E, L)
  rule fcCommon(Ap:Set, C:KoreSymbolId, E:KoreSymbolId, ListItem(_) L:List) => fcCommon(Ap, C, E, L) [owise]
  // (c): a no-junk sentence of one generator c with exactly one value, then each valued nullary
  // symbol at D, in the text's order (symIds; the pairs are a Set, so the order is not read)
  rule fcNj(_, .List) => .List
  rule fcNj(Fa, ListItem(stated(_, \or { D:KoreSort } ( Ds:KorePatterns ), As:List)) L)
    => fcNjSort(Fa, D, njOneGens(Ds)) fcNj(Fa, L)
    requires notBool claimAttr(As) andBool sortVarsOf(D) ==K .Set
  rule fcNj(Fa, ListItem(_) L) => fcNj(Fa, L) [owise]
  rule [forcedeq-nojunk-one]: fcNjSort(Fa, D:KoreSort, ListItem(`kore'App`(C:KoreSymbolId, .KoreSorts, .KorePatterns)))
    => fcNjWith(Fa, D, C, symIds(cxAtOf(Fa)))
    requires oneValueWhy(Fa, C) ==K noWhy
  rule fcNjSort(_, _, _) => .List [owise]
  rule fcNjWith(_, _, _, .List) => .List
  rule fcNjWith(Fa, D:KoreSort, C:KoreSymbolId, ListItem(E:KoreSymbolId) L)
    => fcNullPair(E =/=K C andBool cbNullaryAt(cxSyOf(Fa), E, D) andBool valuedAt(Fa, E), C, E) fcNjWith(Fa, D, C, L)
  rule fcNjWith(Fa, D:KoreSort, C:KoreSymbolId, ListItem(_) L) => fcNjWith(Fa, D, C, L) [owise]
  // The terms, the classes and the closure's pairs: kore-eval.k, section 6, "the forced equalities'
  // closure" (THEORYLOAD).
  // No consistency test (FCP3, 2026-12-10; k-rust-a8's decision of 2026-12-10, DECISIONS.md
  // "FCTICKET is reversed"). Every pair the closure holds is one set in every model of the text
  // under the run's reading: each seed is argued above from written sentences, or from an attribute
  // under its decided default ((c)'s one value), and congruence and transitivity hold in every
  // model. So a pair is recorded whatever the matcher answers at it without it. Where that answer
  // is a decided apart (a written sentence, or an attribute under its decided default), the decided
  // fact and the pair hold together in no model: the text has no model, where a value is vacuously
  // sound (OBLIGATIONS.md T3's Consequence). Where it is undecided (an unread construct, a missing
  // fact's ticket, a reading point the run leaves open), the pair holds in every model there is,
  // and any sentence kore.k does not read that makes the two apart leaves the text no model, as at
  // native/controls/c5290-fcticket-unread-apart-pigeonhole-nomodel. Whether the closure meets a
  // fact in no model is P3, which kore.k does not compute, so no test withholds the record, and the
  // controls that probe such a meet keep their recorded ends and [[p3]] records.

  // t839 (1)-(2). A sole rule F(X) => R(Y) at F(a) forces a
  // successor for EVERY Y when R is one-valued at each valuation.
  // The closure permits only that image. If its head is apart from F,
  // every member is final (t06). Keep the gate's answer otherwise.
  rule unformedRule(ListItem(nrule(_, L:KorePattern, R:KorePattern)), A:Answer) => rightImage(L, R, A)
  rule unformedRule(_, A:Answer) => stopWith(A) [owise]
  // Where the image test does not apply (universalImage's [owise] gives back the gate's own
  // answer), the run takes the same stopWith path as any other unformed rule set, so the
  // readers there (paramEnd) still see it.
  rule <k> prepared(rightImage(L:KorePattern, R:KorePattern, A:Answer), Cx, P:KorePattern)
        => imageOr(universalImage(Cx, L, R, P, freeVarList(R, .Set), A), A, Cx, P) </k>
  rule <k> imageOr(stopEnd(A:Answer), A, Cx, P:KorePattern) => prepared(stopWith(A), Cx, P) </k>
  rule <k> imageOr(E:RunEnd, _, _, _) => ended(E) </k> [owise]
  rule universalImage(Cx, `kore'App`(F:KoreSymbolId, .KoreSorts, `kore'Patterns`(X:KoreElemVar, .KorePatterns)),
        R:KorePattern, `kore'App`(F, .KoreSorts, Ps:KorePatterns), ListItem(Y:KoreElemVar), _)
    => singleFinalEnd(condAlpha(.Set, \exists { resultAt(cxSy(Cx), F) } ( Y , R )))
    requires X =/=K Y andThenBool fixedTerm(Cx, `kore'App`(F, .KoreSorts, Ps))
       andThenBool imageApart(cxFa(Cx), F, R) andThenBool totalPath(Cx, R, Y)
  rule universalImage(_, _, _, _, _, A:Answer) => stopEnd(A) [owise]
  // t818 (5) separates ground terms. An arbitrary carrier element
  // need not have such a name (c9206). Use only separation of images
  // at all arguments, as stated or given by constructor no-confusion.
  rule imageApart(facts(Fu, Di, _, At, _), F:KoreSymbolId, `kore'App`(G:KoreSymbolId, .KoreSorts, _:KorePatterns))
    => F =/=K G andBool notBool ovlBoth(Di, G, F) andBool carrierApart(Fu, Di, At, G, F)
  rule imageApart(_, _, _) => false [owise]
  rule totalPath(_, X:KoreElemVar, X) => true
  rule totalPath(Cx, `kore'App`(F:KoreSymbolId, Ss:KoreSorts, `kore'Patterns`(P:KorePattern, .KorePatterns)), X:KoreElemVar)
    => oneValueAt(cxFa(Cx), F, Ss) ==K noWhy andThenBool totalPath(Cx, P, X)
  rule totalPath(_, _, _) => false [owise]
  rule <k> prepared(stopWith(A:Answer), Cx, P:KorePattern) => .K </k>
       <answer> _ => paramEnd(A, Cx, So, St, Hs, P) </answer>
       <sorts> So </sorts>
       <stated> St </stated>
       <rules> Hs </rules>
  // t423 (7), as at setVarEnd. A widthless MINT.integer instance
  // carries no hook sentence (t823 (4)). With only its hook and no
  // sentence applying it, its image at an Int may contain two elements.
  // Check the whole context for the two-model witness. The other
  // symbols are free tree constructors at the plain state sort, and
  // every theory axiom is true of those trees (K224's complete covers
  // and tree facts). No other symbol can bound the widthless carrier.
  // Give it two elements u,v, and take the state carrier to be the
  // finite trees over them. The single ground rule permits choosing
  // just C(u) or just C(v) from the source, by t02 (3). These distinct
  // trees are final since the source is a constant. Every symbol has
  // the same interpretation in both models, so no finals list works.
  rule paramEnd(unsupported(T), Cx, So, St, ListItem(heldRule(.KoreSortVars, S:KoreSort,
          `kore'App`(B:KoreSymbolId, .KoreSorts, .KorePatterns),
          `kore'App`(C:KoreSymbolId, .KoreSorts, `kore'Patterns`(P:KorePattern, .KorePatterns)), As)),
          `kore'App`(B, .KoreSorts, .KorePatterns))
    => undetermined(heldEntry())
    requires T ==String ticketParam() andBool B =/=K C andBool nameAttrsOnly(As) andBool appSortFree(cxAt(Cx), So, S)
      andBool noWidthApp(cxSy(Cx), cxAt(Cx), P)
      andBool widthPair(cxSy(Cx), cxAt(Cx), S, P, keptMemoOf(Cx), St)
  rule paramEnd(A:Answer, _, _, _, _, _) => A [owise]
  rule widthPair(Sy, At, S:KoreSort, `kore'App`(H:KoreSymbolId, `kore'Sorts`(W:KoreSort, .KoreSorts),
         `kore'Patterns`(\dv { I:KoreSort } ( L:KoreString ), .KorePatterns)), keptMemo(Fs:Set, Ws:List, _), St)
    => hookOf(At, H) ==String "MINT.integer" andBool widthHead(Sy:Map [ H ] orDefault H)
      andBool widthAttrs(attrsAt(At, H), true) andBool litWhy(litOf(At, I, L)) ==K noWhy
      andBool widthTrees(Sy, At, S, instResult(Sy:Map [ H ] orDefault H, `kore'Sorts`(W, .KoreSorts)), H, Fs, symIds(At))
      andBool widthFacts(St, Ws, H)
  rule widthPair(_, _, _, _, _, _) => false [owise]
  // t400 excludes a hooked-symbol. An ordinary symbol with the same
  // attribute can have a count of its own. The mark is read here as kk:t400-ctor-functional
  // [ruling.kore] (3)'s test reads the sentence kind, not as the keyword's meaning, and is held
  // against KEYWORD-UNREAD (kore-validate.k "signature by name"; reported to a8 as a conflict:
  // reading the two alike turns c9306's and nine other width controls' undetermined into the ticket).
  rule widthHead(sym(_, _, _, true)) => true
  rule widthHead(_) => false [owise]
  rule widthTrees(_, _, _, _, _, _, .List) => true
  rule widthTrees(Sy, At, S:KoreSort, M:KoreSort, H:KoreSymbolId, Fs, ListItem(F:KoreSymbolId) L)
    => (F ==K H orBool (F in Fs andBool symHas(At, F, #token("constructor", "KoreId"))
          andBool (svDeclIs(Sy, F, sym(.KoreSortVars, .KoreSorts, S, false))
           orBool svDeclIs(Sy, F, sym(.KoreSortVars, `kore'Sorts`(M, .KoreSorts), S, false)))
          andBool widthAttrs(attrsAt(At, F), false))) andBool widthTrees(Sy, At, S, M, H, Fs, L)
  rule widthTrees(_, _, _, _, _, _, _) => false [owise]
  rule widthFacts(.List, _, _) => true
  rule widthFacts(ListItem(stated(_, P:KorePattern, As)) L, Ws, H:KoreSymbolId)
    => keptForm(Ws, P, H) andBool notBool H in symsList(P) andBool widthAttrs(As, false) andBool widthFacts(L, Ws, H)
  rule widthFacts(_, _, _) => false [owise]
  rule widthAttrs(.List, _) => true
  // constructor, functional and injective pass in their declared form N{}() at a symbol sentence.
  // A convention attribute in another form (attrInert, kore-theory.k "attributes by name") states
  // nothing (a8's ruling of 2026-12-15, B1M), so the test reads the declaration as its twin without
  // that attribute reads it: it passes, at a symbol or a hooked symbol alike (ATTRFORM's pre-land
  // review: read as an unknown attribute, c9306's shape with injective{}("x") answered a ticket where
  // its twin answers undetermined, a K-DET pair; c11469 ~ c11470). Since ATTR2 nameAttrsOnly passes an
  // inert attribute itself (A2R-02), and this test passes it through nameAttrsOnly. Alternative
  // (MUTATIONS.toml width-attr-inert-unread): an inert attribute refused at this test.
  // At the hooked symbol H (Hook) its hook attributes pass in hook's form (hookAttrForm); the head in
  // another form is inert (attrInert, kore-theory.k; a8's ruling ATTRFORM-2 of 2026-12-15), so it
  // passes through nameAttrsOnly at H and at a tree symbol alike, as the list without it would pass
  // (lane HOOKFORM). Alternative (MUTATIONS.toml hook-form-inert-unread): that head not inert.
  rule widthAttrs(ListItem(A:KoreApp) L, Hook)
    => (nameAttrsOnly(ListItem(A)) orBool (Hook andBool hookAttrForm(A))
        orBool (notBool Hook andBool (hasBare(ListItem(A), #token("constructor", "KoreId"))
          orBool hasBare(ListItem(A), #token("functional", "KoreId")) orBool hasBare(ListItem(A), #token("injective", "KoreId")))))
       andBool widthAttrs(L, Hook)
  rule widthAttrs(_, _) => false [owise]
  // A free set variable section 2a leaves in place: its ticket, or t423 (7)'s undetermined where
  // setVarEnd shows the pair (section 2a, rule [t411-rhs-undetermined]); the start is read here.
  rule <k> prepared(setVarStop(Rs), Cx, P:KorePattern) => .K </k>
       <answer> _ => setImage(Cx, Rs, P, readingsMap(H), setVarEnd(So, Sy, At, St, Hs, Rs, P)) </answer>
       <readings> H:KorePattern </readings>
       <sorts> So </sorts>
       <symbols> Sy </symbols>
       <attrs> At </attrs>
       <stated> St </stated>
       <rules> Hs </rules>
  // At the inhabited source of the sole rule, each q in Q is
  // forced by @X = {q}. Closure permits only Q. Separation makes
  // every q final, and applied-blocks excludes the source even at
  // empty Q (t411, t02, t03, t06). Keep Q as a pattern.
  rule [t411-model-condition-image]: setImage(Cx, ListItem(nrule(_, `kore'App`(F:KoreSymbolId, .KoreSorts, .KorePatterns),
         \and { _:KoreSort } ( `kore'Patterns`(Q:KorePattern, `kore'Patterns`(V:KorePattern, .KorePatterns)) ))),
         `kore'App`(F, .KoreSorts, .KorePatterns), Sg, _)
    => done(SetItem(Q))
    requires isSetVar(V) andThenBool appTerm(Q, false) andThenBool rawFunctional(Cx, F)
       andThenBool (Sg[pBlocks] orDefault blocksDefault()) ==K true andThenBool imageApart(cxFa(Cx), F, Q)
  rule setImage(_, _, _, _, A:Answer) => A [owise]
  rule <k> prepared(ready(Rs), Cx, P:KorePattern) => begin(Cx, Rs, readingsMap(H), P) ... </k>
       <readings> H:KorePattern </readings>
  // Rules whose left sides hold a ground function application the gate reads (section 2, rule
  // [t02-lhs-function-read]): each one read by its value is evaluated here, under the run's
  // readings, and its value put in its place (lhsVals); the run then begins as at ready. Where an
  // evaluation gives no single value the lhsValueRead test reads, the rule keeps the gate's ticket.
  // An application read by its facts is left as written. Under a later fork the run keeps the rules
  // as valued here, as it keeps the start's values (a fork adds a reading, never changes one).
  rule <k> prepared(lhsReady(Rs), Cx, P:KorePattern) => lhsBegin(lhsVals(Cx, readingsMap(H), Rs, .List), Cx, readingsMap(H), P) ... </k>
       <readings> H:KorePattern </readings>
  rule <k> lhsBegin(lhsValsOk(Rs), Cx, Sg, P:KorePattern) => begin(Cx, Rs, Sg, P) ... </k>
  rule <k> lhsBegin(lhsValsStop, _, _, _) => ended(stopEnd(unsupported(ticketFnLhs()))) ... </k>
  rule lhsVals(_, _, .List, Acc) => lhsValsOk(Acc)
  rule lhsVals(Cx, Sg, ListItem(rl(N:Int, L:KorePattern, R:KorePattern)) Rs, Acc)
    => lhsValsRule(Cx, Sg, N, lhsValPat(Cx, Sg, L), R, Rs, Acc)
  rule lhsVals(Cx, Sg, ListItem(I) Rs, Acc) => lhsVals(Cx, Sg, Rs, Acc ListItem(I)) [owise]
  rule lhsValsRule(Cx, Sg, N, lpOk(L:KorePattern), R:KorePattern, Rs, Acc) => lhsVals(Cx, Sg, Rs, Acc ListItem(rl(N, L, R)))
  rule lhsValsRule(_, _, _, _, _, _, _) => lhsValsStop [owise]
  // The walk: a predicate as written (the requires, read by reqRes), a conjunction's operands, an
  // application's arguments, and a ground application read by its value replaced by its value.
  rule lhsValPat(Cx, Sg, P:KorePattern) => lhsValPatBy(isPred(P), Cx, Sg, P)
  rule lhsValPatBy(true, _, _, P:KorePattern) => lpOk(P)
  rule lhsValPatBy(false, Cx, Sg, \and { S:KoreSort } ( Ps:KorePatterns )) => lpAnd(S, lhsValPats(Cx, Sg, Ps))
  rule lhsValPatBy(false, Cx, Sg, `kore'App`(F:KoreSymbolId, .KoreSorts, Ps:KorePatterns))
    => lhsValApp(lhsFnHead(cxSy(Cx), cxAt(Cx), F) andBool lhsFnByValue(Cx, F) andBool freeVars(`kore'App`(F, .KoreSorts, Ps), .Set) ==K .Set,
                 Cx, Sg, `kore'App`(F, .KoreSorts, Ps))
  rule lhsValPatBy(false, Cx, Sg, `kore'App`(F:KoreSymbolId, `kore'Sorts`(S1:KoreSort, Ss:KoreSorts), Ps:KorePatterns))
    => lpApp(F, `kore'Sorts`(S1, Ss), lhsValPats(Cx, Sg, Ps))
  rule lhsValPatBy(_, _, _, P:KorePattern) => lpOk(P) [owise]
  rule lhsValApp(true, Cx, Sg, A:KorePattern) => lhsValOf(Cx, ev(rootCx(Cx, A), Sg, .List, .Map, A))
  rule lhsValApp(false, Cx, Sg, `kore'App`(F:KoreSymbolId, Ss:KoreSorts, Ps:KorePatterns)) => lpApp(F, Ss, lhsValPats(Cx, Sg, Ps))
  rule lhsValApp(_, _, _, P:KorePattern) => lpOk(P) [owise]
  rule lhsValOf(Cx, vals(ListItem(V:KorePattern))) => lpOk(V) requires lhsValueRead(Cx, V)
  rule lhsValOf(_, _) => lpStop [owise]
  rule lpAnd(S:KoreSort, lpsOk(Ps:KorePatterns)) => lpOk(\and { S } ( Ps ))
  rule lpAnd(_, _) => lpStop [owise]
  rule lpApp(F:KoreSymbolId, Ss:KoreSorts, lpsOk(Ps:KorePatterns)) => lpOk(`kore'App`(F, Ss, Ps))
  rule lpApp(_, _, _) => lpStop [owise]
  rule lhsValPats(_, _, .KorePatterns) => lpsOk(.KorePatterns)
  rule lhsValPats(Cx, Sg, `kore'Patterns`(P:KorePattern, Ps:KorePatterns)) => lpCons(lhsValPat(Cx, Sg, P), lhsValPats(Cx, Sg, Ps))
  rule lpCons(lpOk(P:KorePattern), lpsOk(Ps:KorePatterns)) => lpsOk(`kore'Patterns`(P, Ps))
  rule lpCons(_, _) => lpsStop [owise]
  // t409 at a rule site (prepareAt, ruleOrders): the whole run once per class of the t409 rule's
  // number, each from the start, in order; the classes' ends, each in the canonical form as a
  // fork's are (endsInOrder), combined by orderEnds.
  rule <k> prepared(orders(Os), Cx, P:KorePattern) => runOrders(ordersKept(Os, possibleOrders(Os, Sy, At, St)), Cx, P) ... </k>
       <symbols> Sy </symbols> <attrs> At </attrs> <stated> St </stated>
  rule <k> runOrders(ListItem(Pr:Prep) Os, Cx, P:KorePattern) => prepared(Pr, Cx, P) ~> ordersRun(Os, Cx, P, .List) ... </k>
  // t409's order is fixed in each model. At a globally least number the guard is empty,
  // so a rule c => c on a t400 singleton forces a loop, even in a tie (t02).
  // The stated exclusion of two consecutive steps at that very sort forbids this loop.
  // Such a class contributes no model to the comparison. If none survive, keep the
  // original runs and their guard below. This test draws no conclusion about existence.
  rule possibleOrders(.List, _, _, _) => .List
  rule possibleOrders(ListItem(ready(Rs)) Os, Sy, At, St)
    => #if forcedLoop(Rs, Rs, Sy, At, St) #then .List #else ListItem(ready(Rs)) #fi possibleOrders(Os, Sy, At, St)
  rule possibleOrders(ListItem(lhsReady(Rs)) Os, Sy, At, St)   // the same test at rules a left-side value awaits (lhsReady)
    => #if forcedLoop(Rs, Rs, Sy, At, St) #then .List #else ListItem(lhsReady(Rs)) #fi possibleOrders(Os, Sy, At, St)
  rule possibleOrders(ListItem(O) Os, Sy, At, St) => ListItem(O) possibleOrders(Os, Sy, At, St) [owise]
  rule ordersKept(Os, .List) => Os
  rule ordersKept(_, Ks) => Ks requires Ks =/=K .List
  rule forcedLoop(.List, _, _, _, _) => false
  rule forcedLoop(ListItem(rl(N, `kore'App`(C:KoreSymbolId, .KoreSorts, .KorePatterns), R:KorePattern)) Rs, All, Sy, At, St)
    => ((R ==K `kore'App`(C, .KoreSorts, .KorePatterns)) andThenBool leastRule(N, All)
         andThenBool oneValueStated(false, Sy, At, C) andThenBool forbidsLoop(Sy:Map [ C ] orDefault C, St))
       orBool forcedLoop(Rs, All, Sy, At, St)
  rule forcedLoop(ListItem(_) Rs, All, Sy, At, St) => forcedLoop(Rs, All, Sy, At, St) [owise]
  rule leastRule(_, .List) => true
  rule leastRule(N, ListItem(rl(M, _, _)) Rs) => notBool numLess(M, N) andBool leastRule(N, Rs)
  rule leastRule(_, _) => false [owise]
  rule forbidsLoop(sym(.KoreSortVars, .KoreSorts, S:KoreSort, K:Bool),   // either keyword (KEYWORD-UNREAD)
                   ListItem(stated(_, \not { T:KoreSort } ( \next { _:KoreSort } ( \next { _:KoreSort } ( \top { _:KoreSort } ( ) ) ) ), _)) St)
    => S ==K T orBool forbidsLoop(sym(.KoreSortVars, .KoreSorts, S, K), St)
  rule forbidsLoop(D, ListItem(_) St) => forbidsLoop(D, St) [owise]
  rule forbidsLoop(_, .List) => false
  rule <k> ended(E:RunEnd) ~> ordersRun(ListItem(Pr:Prep) Os, Cx, P:KorePattern, Es) => prepared(Pr, Cx, P) ~> ordersRun(Os, Cx, P, Es ListItem(E)) ... </k>
       <searchRetry> Rt => noRetry </searchRetry> <searchShare> Sh </searchShare> <searchPortion> Pt </searchPortion>
    requires notBool retryable(E, Rt, Sh, Pt)
  rule <k> ended(F:RunEnd) ~> ordersRun(.List, Cx, _, Fs) => ended(orderShown(stepsByRules(St, AR), orderEnds(cxFa(Cx), endsInOrder(Sy, At, Fs ListItem(F))))) ... </k>
       <symbols> Sy </symbols> <attrs> At </attrs> <stated> St </stated> <rules> AR </rules>
       <searchRetry> Rt => noRetry </searchRetry> <searchShare> Sh </searchShare> <searchPortion> Pt </searchPortion>
    requires notBool retryable(F, Rt, Sh, Pt)
  // ENDKIND (Astra R3-REF-01): the refusal claims that the classes of t409's number give different
  // ends in some models (../SCHEMA.md 2.3, refused, KDRULESITE). Each class's run reads the rewrite
  // axioms alone as the transitions; a stated sentence that speaks of the transitions otherwise
  // (\not(\next(\next(\top))): no element is two steps from another) may leave a class with no model,
  // and then the classes left can agree (R3-REF-01: every class with a => a unblocked has the loop,
  // which that sentence forbids, so every model has the end {b}). Where such a sentence stands
  // (stepsByRules false, section 5a) the classes' disagreement is not shown, and the answer is the
  // undecided ticket, not the refusal.
  rule orderShown(false, stopEnd(refused(R:String))) => stopEnd(unsupported(ticketEndsUndecided())) requires R ==String priorityNotNumeral()
  rule orderShown(_, E:RunEnd) => E [owise]

  // The classes' ends combined: the classes are interpretations of one reading, unstated, as at an
  // equation (rule [t409-unstated-ends]), never the readings of an open point.
  //   - A class whose run reaches no model makes the end no model (k-rust-a8, RULESITE review). The
  //     priority classes differ only in the priority encoding of the rewrite axioms (ruleListAt
  //     changes only the t409 rule's number; every run reads the same cells). A no-model comes from
  //     the facts kore.k's no-model checks read, <stated> and the attributes, meaning equations and
  //     attribute facts, and those are identical in every class: a rule's number restricts no
  //     equation (kk:t12-eq-priority-owise [ruling.kore]: only f's own equations restrict). So
  //     reaching a no-model in one class shows the shared theory has none, and nomodel is the end,
  //     kept by the NOMODEL rule over the classes that reached it (keptEnd), whatever the other
  //     classes end in: their ends are stated under the hypothesis that the theory has a model
  //     (../SCHEMA.md 2.3, nomodel). This differs from the equation case, where the class does
  //     change the equations (rule [t409-unstated-ends]). Control: c188-t409-rule-nomodel-one-class.
  //   - Otherwise a class that ends in no end gives its ticket: the request's answer rests on that
  //     class's run, which has none (stopsOf, below).
  //   - Otherwise every class ends in finals: where all are the same (allSame), that end; where two
  //     differ, each interpretation has its own end and none is the same in every model, so the
  //     request has no answer under the decided reading: refused, naming
  //     kk:t409-priority-not-numeral (k-rust-a8's ruling, KDRULESITE; ../SCHEMA.md 2.3, refused).
  //     Where the comparison is not told, ticketEndsUndecided's ticket: neither the end nor the
  //     refusal is shown.
  rule noModelsOf(.List) => .List
  rule noModelsOf(ListItem(E:RunEnd) L) => #if isNoModelEnd(E) #then ListItem(E) noModelsOf(L) #else noModelsOf(L) #fi
  rule noModelsOf(ListItem(_) L) => noModelsOf(L) [owise]
  // The classes that end in no end (stopEnd), their stops combined as worseEv combines two
  // operands' (section 7), which is the same whatever the order of the classes: an unsupported
  // class's ticket, the lesser of two. The answer: the ticket where
  // a class rests on a construct this definition does not read. Another stop is not told
  // (ticketEndsUndecided); vals(.List), no stop, is a
  // totality guard, since stopsOf is read only where anyStopEnd holds.
  rule anyStopEnd(.List) => false
  rule anyStopEnd(ListItem(stopEnd(_)) _) => true
  rule anyStopEnd(ListItem(_) L) => anyStopEnd(L) [owise]
  rule stopsOf(.List) => vals(.List)
  rule stopsOf(ListItem(stopEnd(A:Answer)) L) => worseEv(evStop(A), stopsOf(L))
  rule stopsOf(ListItem(_) L) => stopsOf(L) [owise]
  rule stopAnswerOf(evStop(unsupported(T))) => unsupported(T)
  rule stopAnswerOf(_) => unsupported(ticketEndsUndecided()) [owise]
  rule orderEnds(Fa, Es) => orderEndsBy(Fa, Es, noModelsOf(Es))
  rule orderEndsBy(_, _, ListItem(E:RunEnd) L) => keptEnd(E, L)
  rule orderEndsBy(_, Es, .List) => stopEnd(stopAnswerOf(stopsOf(Es))) requires anyStopEnd(Es)
  rule orderEndsBy(Fa, Es, .List) => orderBy(Es, allSame(Fa, Es)) requires notBool anyStopEnd(Es)
  rule orderEndsBy(_, _, _) => stopEnd(unsupported(ticketEndsUndecided())) [owise]
  rule orderBy(ListItem(E:RunEnd) _, cmpSame) => E
  rule orderBy(_, cmpDiffer) => stopEnd(refused(priorityNotNumeral()))
  rule orderBy(_, _) => stopEnd(unsupported(ticketEndsUndecided())) [owise]

  // The classes' ends compared, local to orderEnds: orderEndsBy compares only where no class
  // reaches no model and none ends in no end, so every end compared is finals. Two finals ends are
  // the same where they denote the same set: each final of one is an element of the other's, a
  // final being one element (it was stepped from or reached as one, the step's one-value facts).
  // Two finals are one element where they match, two where they are apart (section 4), and
  // otherwise the comparison is not told. Their sets differ where some final of one is apart from
  // every final of the other and denotes an element (valuesIn), since that element is then in one
  // set and not the other. Three values, since a comparison may be not told (orderBy's [owise]).

  // The conjunction of comparisons: all the same where each is; different where one is, whatever
  // the others (one difference shows the ends are not all the same); otherwise not told.
  rule cmpAnd(cmpDiffer, _) => cmpDiffer
  rule cmpAnd(C, cmpDiffer) => cmpDiffer requires C =/=K cmpDiffer
  rule cmpAnd(cmpSame, C) => C requires C =/=K cmpDiffer
  rule cmpAnd(cmpUndecided, C) => cmpUndecided requires C =/=K cmpDiffer
  // All the ends the same: each the same as the first (sameness of what ends denote is an
  // equivalence). allSame at .List and the [owise] rules are totality guards: orderEnds passes
  // endsInOrder's List of one RunEnd per class, at least one.
  rule allSame(_, .List) => cmpSame
  rule allSame(Fa, ListItem(E:RunEnd) L) => allSameAs(Fa, E, L)
  rule allSame(_, _) => cmpUndecided [owise]
  rule allSameAs(_, _, .List) => cmpSame
  rule allSameAs(Fa, E, ListItem(E2:RunEnd) L) => cmpAnd(finalsCmp(Fa, E, E2), allSameAs(Fa, E, L))
  rule allSameAs(_, _, _) => cmpUndecided [owise]
  // Two finals ends: the same set where each covers the other. An end of another kind is a
  // totality guard (orderEndsBy compares finals alone, above).
  // ENDKIND3 (Astra VENDKIND-09): covers reads each final as one element, which a term is (appTerm,
  // its heads' one-value facts read by valuesIn) and a conditioned final is not: \and(b, \ceil(f()))
  // denotes b's element where f() has one and nothing where it has none, and a sentence kore.k does not
  // read (\equals(X, Y) at f's sort, with f() apart from the one constant) may leave it empty in every
  // model. So where either end holds a final that is no term, the two are the same where they are one
  // list (one pattern each denotes one set in every model) and otherwise not told; neither the
  // refusal (some final in one and not the other) nor sameness is read from such a final.
  rule finalsCmp(Fa, finalsEnd(_, L1), finalsEnd(_, L2)) => cmpAnd(covers(Fa, L1, L2), covers(Fa, L2, L1))
    requires finalTerms(L1) andBool finalTerms(L2)
  rule finalsCmp(_, finalsEnd(_, L1), finalsEnd(_, L2)) => #if L1 ==K L2 #then cmpSame #else cmpUndecided #fi
    requires notBool (finalTerms(L1) andBool finalTerms(L2))
  rule finalsCmp(_, _, _) => cmpUndecided [owise]
  rule finalTerms(.List) => true
  rule finalTerms(ListItem(X:KorePattern) L) => appTerm(X, true) andThenBool finalTerms(L)
  rule finalTerms(_) => false [owise]
  rule covers(_, .List, _) => cmpSame
  rule covers(Fa, ListItem(X:KorePattern) L1, L2) => cmpAnd(elemIn(Fa, X, L2, cmpDiffer), covers(Fa, L1, L2))
  rule covers(_, _, _) => cmpUndecided [owise]
  // elemIn(Fa, X, L, C): X matches some element of L (cmpSame); C, cmpDiffer while every element
  // so far is apart from X, cmpUndecided once one is not told. Apart from all, X differs only if
  // it denotes an element (valuesIn).
  rule elemIn(Fa, X:KorePattern, .List, cmpDiffer) => #if valuesIn(Fa, X) ==K noWhy #then cmpDiffer #else cmpUndecided #fi
  rule elemIn(_, _, .List, C) => C requires C =/=K cmpDiffer
  rule elemIn(Fa, X:KorePattern, ListItem(Y:KorePattern) L, C) => elemAt(Fa, X, L, C, finalMatch(Fa, X, Y))
  // Two finals compared as states. match reads its first argument as a left side, whose variables
  // bind: right for a ground final, but a final that holds the start's variables (section 4b, rule
  // ng-final-holds-start-var) is read at each valuation of them, its variables fixed there, not
  // ranging (../SCHEMA.md 2.3, the finals row). So such a final is the same state as another only
  // where the two are one pattern, and apart from it where match says so (apart at every instance
  // of its variables, so at each valuation); a match that binds its variables is not told.
  rule finalMatch(Fa, X:KorePattern, Y:KorePattern) => finalMatchBy(freeVars(X, .Set) ==K .Set, sameReadTerm(cxAtOf(Fa), X, Y), Fa, X, Y)
  rule finalMatchBy(true, _, Fa, X:KorePattern, Y:KorePattern) => match(Fa, X, Y)
  rule finalMatchBy(false, true, _, _, _) => matched(.Map)
  rule finalMatchBy(false, false, Fa, X:KorePattern, Y:KorePattern) => finalMatchHeld(match(Fa, X, Y))
  rule finalMatchHeld(M:Match) => #if M ==K apart #then apart #else undecided(unsupported(ticketNonGround())) #fi
  rule elemIn(_, _, _, _) => cmpUndecided [owise]
  rule elemAt(_, _, _, _, matched(_)) => cmpSame
  rule elemAt(_, _, _, _, matchedAll(_)) => cmpSame   // two finals have no alternatives (collPat): none reaches it
  rule elemAt(Fa, X:KorePattern, L, C, apart) => elemIn(Fa, X, L, C)
  rule elemAt(Fa, X:KorePattern, L, _, undecided(_)) => elemIn(Fa, X, L, cmpUndecided)

  // The start is evaluated (kk:t10-fn-innermost); one element is where the search starts. A start
  // that denotes nothing has no element, so no configuration is reached from it and the finals are
  // none (kk:t07-undefined-initial-term). A start's free variable (section 4b) is evaluated at the
  // valuation that gives it its own element (kk:t750-element-variable (2)): it stands as itself
  // (startVals; .Map at a ground start).
  // Each run (each t409 order, a fork of the start) is charged from nothing: the start's evaluation
  // its share (section 5, "the bounded search"), against the budget its start and theory set.
  rule <k> begin(Cx, Rs, Sg, P:KorePattern) => startEval(Cx, Rs, Sg, P) ... </k>
       <stated> St </stated>
       <searchSpent> _ => 0 </searchSpent>
       <searchVisited> _ => .Set </searchVisited>
       <searchDispatched> _ => .Set </searchDispatched>
       <searchDepths> _ => .Map </searchDepths>
       <searchAt> _ => 0 -Int 1 </searchAt>
       <searchFronted> _ => .Set </searchFronted>
       <searchCap> _ => searchCapOf(cxAt(Cx), P, Rs, St) </searchCap>
       <searchShare> _ => stateShare(cxAt(Cx), startEv(P)) </searchShare>
       <searchPortion> _ => searchCapOf(cxAt(Cx), P, Rs, St) </searchPortion>
       <searchRetry> _ => retryAt(startEval(Cx, Rs, Sg, P), evalMax() *Int stateWeight(cxAt(Cx), startEv(P))) </searchRetry>
  rule <k> startEval(Cx, Rs, Sg, P:KorePattern) => begun(Cx, Rs, Sg, P, ev(rootCx(cxShared(Cx, Sh), P), Sg, .List, startVals(P), P)) ... </k>
       <searchShare> Sh </searchShare>
  rule <k> begun(Cx, Rs, Sg, _, vals(ListItem(V:KorePattern))) => explore(Cx, Rs, Sg, ListItem(V), SetItem(V), .Set, .List) ... </k>
  rule <k> begun(_, _, _, _, vals(.List)) => ended(finalsEnd(.Set, .List)) ... </k>
  rule <k> begun(Cx, Rs, Sg, P:KorePattern, E) => startStop(Cx, Rs, Sg, St, P, stateStop(Cx, Rs, ListItem(P), E)) ... </k>
       <stated> St </stated>
    requires ((notBool isValue(E) andBool notBool isNeeds(E)) orBool sizeOfVals(E) >=Int 2)
     andBool notBool zeroStepHeld(Cx, Rs, P, E)
  rule <k> begun(Cx, Rs, Sg, P:KorePattern, evNeeds(Pm, Rds)) => fork(Pm, Rds, begin(Cx, Rs, Sg, P)) ... </k>
  // A run of zero steps (lane K238; ../SCHEMA.md 2.3, the unwritable row; Q62 (a), ENDFIX). The
  // start's value is unwritable(S, E) where stateStop keeps it, so finalTops holds at the start: the
  // start is an application of a head that a fact of the text states apart from the head of every
  // rewrite axiom's left side (noRuleAt; vacuously, where the text writes none). Then no rule applies
  // at any element the start denotes, whatever value the application inside it has, so the run takes
  // no step: evaluating a function inside the start is no step (kk:t10-fn-innermost reads what the
  // start denotes, kk:t02-step-successors moves only by a rewrite axiom), and the finals are exactly
  // the elements the start denotes (kk:t06-final-configuration). The start as written is a pattern of
  // the text's own symbols that denotes that set in every model, so it is the end, finals [P], and
  // unwritable(S, E), which claims that no finals pattern can be written, is false there. The value
  // only goes unwritten where a step reaches it (a right side, stepAt's stateStop): there the state
  // reached is the right side's value, not a pattern of the text, and unwritable stands
  // (native/controls/c6287-k224c-projection-free-over-make, c3660-ffifree-t778-free-unwritable). The
  // heldStartEnd writes that finals list directly. Controls
  // native/controls/c2507-kdsmall2-unwritable-set-difference and
  // c5901-krules-t356-make-in-range-unwritable; mutation k238-zero-step-unwritable-kept.
  rule [k238-zero-step-start-held]: zeroStepHeld(Cx, Rs, P:KorePattern, evStop(unwritable(_, _))) => finalTops(Cx, Rs, ListItem(P))
  // The same run of zero steps where the start's value is silentAnswer (lane HELDDV): a hook's value
  // that drops a part of unknown definedness (keptOf, section 12; rule [int-mul-zero-absorbs]
  // at s(mul(D, 0))) is no value on a first evaluation, and only a step's right side is evaluated once
  // more with the drops marked (markStepAt). The argument above does not read the value: where no
  // rule applies at any element the start denotes, the run takes no step, and the start as written
  // denotes the finals in every model (kk:t02-step-successors, kk:t06-final-configuration). That no
  // rule applies is read as the next rule reads it, on the written start against every left side
  // (heldFinal of results: each apart, so the whole image is excluded), the start an application of a
  // head that is no function, so its elements are those of that head at the arguments' elements. So
  // the start is the end here too, as it was before that hook rule, when the application was held as
  // written and the search found it apart from every left side. Elsewhere the ticket stands.
  rule [zero-step-start-silent]: zeroStepHeld(Cx, Rs, `kore'App`(F:KoreSymbolId, .KoreSorts, Ps:KorePatterns), evStop(unsupported(S:String)))
    => heldFinal(results(Cx, .Map, Rs, `kore'App`(F, .KoreSorts, Ps)))
    requires Rs =/=K .List andBool S ==String ticketSilent() andBool notBool fnAttr(cxAt(Cx), F)
  // t02 closure and t06. With no rewrite rules at the start sort every
  // initial element is final, even if evaluating an argument would need
  // a missing fact. A ground term itself writes exactly that set, including
  // the empty set. appTerm excludes connectives and variables throughout.
  // Keep the equation reader's verdict where a function equation
  // may supply a more specific writing (c4970 and c7672). For an
  // unread sentence take only a function with no defining equation
  // and no equality, as at the argument of an injection in c4562.
  // The argument does not read F's one-value fact, so neither does the
  // rule (a8's FORCEDEQ ruling 1: no reader takes a true fact's absence
  // as a premise). Where the fact holds the start is one element and
  // still writes exactly the finals; where an unread sentence leaves no
  // model, a value claims nothing about existence (DECISIONS 2026-12-10,
  // the P3 carve-out). Before the derived one-value facts this rule asked
  // the fact absent, and c4562 lost {a} once (1b) derived a's.
  // For a non-ground constructor term this argument holds separately
  // at each start valuation, even if an equation premise varies with it.
  rule zeroStepHeld(Cx, .List, `kore'App`(F:KoreSymbolId, Ss:KoreSorts, Ps:KorePatterns), evStop(unsupported(S:String)))
    => (S ==String ticketNonGround() andThenBool ngStart(cxSy(Cx), cxAt(Cx), `kore'App`(F, Ss, Ps)))
       orElseBool (appTerms(Ps, false) andBool cxEqs(Cx, F) ==K .List
       andBool (S ==String ticketUnstated() orBool S ==String ticketSilent()
         orBool (S ==String ticketOffForm() andBool fnAttr(cxAt(Cx), F)
                 andBool cxEqualities(Cx, F) ==K .List)))
  // A constructor equation can leave a premise undecided even where
  // no rule asks it. Test the written start itself against every left side.
  // An apart verdict excludes the entire image, including an instance
  // at which the equation identifies the start with another term (t06).
  rule zeroStepHeld(Cx, Rs, `kore'App`(F:KoreSymbolId, .KoreSorts, Ps:KorePatterns), evStop(unsupported(S:String)))
    => heldFinal(results(Cx, .Map, Rs, `kore'App`(F, .KoreSorts, Ps)))
    requires Rs =/=K .List andBool S ==String ticketUnstated() andBool notBool fnAttr(cxAt(Cx), F)
       andBool cxEqualities(Cx, F) =/=K .List andBool startConstants(cxFa(Cx), Ps)
  // These arguments are still in their written form. Do not apply an
  // evaluated collection's guarded one-value fact to a raw concatenation.
  rule startConstants(_, .KorePatterns) => true
  rule startConstants(Fa, `kore'Patterns`(`kore'App`(G:KoreSymbolId, .KoreSorts, .KorePatterns), Ps:KorePatterns))
    => oneValueWhy(Fa, G) ==K noWhy andBool startConstants(Fa, Ps)
  rule startConstants(_, _) => false [owise]
  rule zeroStepHeld(_, _, _, _) => false [owise]
  rule <k> begun(Cx, Rs, _, P:KorePattern, E) => ended(heldStartEnd(P, theoryBodies(cxSens(Cx)))) ... </k>
    requires zeroStepHeld(Cx, Rs, P, E)
  // A theory sentence not(F(X)) at a free element variable forbids
  // every image at that exact unary instance (t750). Applications are
  // strict by pointwise extension. No inference through a connective,
  // a different instance or a claim (theoryBodies). Otherwise t06
  // leaves the held term as the exact finals list.
  rule heldStartEnd(P:KorePattern, St) => #if emptyImage(P, St) #then finalsEnd(.Set, .List) #else singleFinalEnd(P) #fi
  rule emptyImage(`kore'App`(F:KoreSymbolId, Ss:KoreSorts, Ps:KorePatterns), St)
    => emptyUnaryAt(F, Ss, St) orElseBool emptyArgument(Ps, St)
  rule emptyImage(_, _) => false [owise]
  rule emptyArgument(`kore'Patterns`(P:KorePattern, Ps:KorePatterns), St)
    => emptyImage(P, St) orElseBool emptyArgument(Ps, St)
  rule emptyArgument(.KorePatterns, _) => false
  rule emptyUnaryAt(F:KoreSymbolId, Ss:KoreSorts, ListItem(\not { _:KoreSort } ( `kore'App`(F, Ss, `kore'Patterns`(_:KoreElemVar, .KorePatterns)) )) _) => true
  rule emptyUnaryAt(F:KoreSymbolId, Ss:KoreSorts, ListItem(_) St) => emptyUnaryAt(F, Ss, St) [owise]
  rule emptyUnaryAt(_, _, .List) => false

  // A stopped collection at the start. Only a ground term of the expanded text can
  // stand as its own final here. With no rewrite at this sort, Fin is exactly the
  // denotation of that term (t06, Q62), including in models where it is empty or
  // many-valued. In particular do not drop a held item (K228), distribute copies
  // of a default, or project an off-relation injection through a range operation.
  rule hasListWriter(At, `kore'Patterns`(`kore'App`(F:KoreSymbolId, _, As:KorePatterns), Ps:KorePatterns))
    => hookIs(At, F, "LIST.make") orBool hookIs(At, F, "LIST.range") orBool hasListWriter(At, As) orBool hasListWriter(At, Ps)
  rule hasListWriter(At, `kore'Patterns`(_, Ps:KorePatterns)) => hasListWriter(At, Ps) [owise]
  rule hasListWriter(_, .KorePatterns) => false
  rule startStop(Cx, .List, Sg, St, P:KorePattern, evStop(unsupported(T)))
    => listStopped(Cx, Sg, T, P, listRead(Cx, St, P))
    requires (T ==String ticketUnstated() orBool T ==String ticketListUnwritten())
       andBool T =/=String ticketRangeArg()
       andBool appTerm(P, false)
       andBool hasListWriter(cxAt(Cx), `kore'Patterns`(P, .KorePatterns))
  rule startStop(Cx, .List, Sg, St, P:KorePattern, evStop(unsupported(T)))
    => rangeStopped(Cx, Sg, P, emptyArgumentIn(St, `kore'Patterns`(P, .KorePatterns)))
    requires T ==String ticketRangeArg() andBool appTerm(P, false)
  // With exactly one rule r(X) => a, X an element variable, every element
  // of r(empty) steps to a. The functional facts ensure both applications
  // exist (t02). The rule admits no competitor, requirement, repeated
  // variable or dependence of a on X.
  rule startStop(Cx, ListItem(rl(_, `kore'App`(F:KoreSymbolId, .KoreSorts, `kore'Patterns`(`kore'ElemVar`(_:KoreId, S:KoreSort), .KorePatterns)),
                                   `kore'App`(G:KoreSymbolId, .KoreSorts, .KorePatterns))), Sg, St,
                 `kore'App`(F, .KoreSorts, `kore'Patterns`(P:KorePattern, .KorePatterns)), evStop(unsupported(T)))
    => listSuccessor(Cx, Sg, F, G, `kore'App`(G, .KoreSorts, .KorePatterns) in listEqualities(Cx, St, F, S))
    requires T ==String ticketListUnwritten() andBool appTerm(P, false) andBool listIsEmpty(Cx, P)
       andBool rawFunctional(Cx, F) andBool rawFunctional(Cx, G)
  rule startStop(_, _, _, _, _, E) => ended(endOfEv(E)) [owise]
  // A nullary G in listEqualities comes from a bare equality or an
  // overlap of singletons at the rule variable's sort. Thus G() belongs to
  // the left side at the empty list too. The only successor steps back
  // to itself, so no reachable state is final (t12, t06, COLL-01).
  // In the absence of that equality, only apartness from the whole
  // image of F proves that G() is final. Otherwise keep the ticket.
  rule listSuccessor(_, _, _, _, true) => ended(finalsEnd(.Set, .List))
  rule listSuccessor(Cx, Sg, F:KoreSymbolId, G:KoreSymbolId, false)
    => collFinal(Cx, Sg, `kore'App`(G, .KoreSorts, .KorePatterns))
    requires F =/=K G andBool apartWhy(cxFa(Cx), F, G) ==K noWhy
  rule listSuccessor(_, _, _, _, false) => ended(stopEnd(unsupported(ticketListUnwritten()))) [owise]
  rule collFinal(Cx, Sg, P:KorePattern) => explore(Cx, .List, Sg, .List, SetItem(P), SetItem(P), ListItem(P))

  // A stated negation of F{Ss}(X) at every element X forces exactly
  // this instance's image empty. Neither an edge nor its absence says
  // this (t399, t413). The expanded ground term has only applications
  // above the occurrence, so emptiness propagates to the root (t30).
  // Without that proof the whole term still denotes Fin by zero steps.
  rule rangeStopped(_, _, _, true) => ended(finalsEnd(.Set, .List))
  rule rangeStopped(Cx, Sg, P:KorePattern, false) => collFinal(Cx, Sg, P)
  // a8's merge: renamed from emptyArgument, a name BURN-EQ's emptyArgument(KorePatterns, List) also takes.
  rule emptyArgumentIn(_, .KorePatterns) => false
  rule emptyArgumentIn(St, `kore'Patterns`(`kore'App`(F:KoreSymbolId, Ss:KoreSorts, As:KorePatterns), Ps:KorePatterns))
    => emptyInstance(St, F, Ss) orBool emptyArgumentIn(St, As) orBool emptyArgumentIn(St, Ps)
  rule emptyArgumentIn(St, `kore'Patterns`(_, Ps:KorePatterns)) => emptyArgumentIn(St, Ps) [owise]
  rule emptyInstance(.List, _, _) => false
  rule emptyInstance(ListItem(stated(.KoreSortVars, \not { _:KoreSort } (
         `kore'App`(F:KoreSymbolId, Ss:KoreSorts, `kore'Patterns`(`kore'ElemVar`(_:KoreId, _:KoreSort), .KorePatterns)) ), _)) _, F, Ss) => true
  rule emptyInstance(ListItem(_) St, F:KoreSymbolId, Ss:KoreSorts) => emptyInstance(St, F, Ss) [owise]

  // These are raw arguments, before dec has established any collection
  // invariant. Use only element variables, Int literals (t405) and plain
  // functional applications (t397). In particular a partial element or a
  // held literal cannot supply the existence of a dropped item (K228).
  rule rawFunctional(Cx, F:KoreSymbolId)
    => symHas(cxAt(Cx), F, #token("functional", "KoreId")) andBool notBool hookForm(cxAt(Cx), F)   // hook's form (ATTRFORM-2)
       andBool oneValueWhy(cxFa(Cx), F) ==K noWhy
  rule rawSingle(_, `kore'ElemVar`(_:KoreId, _:KoreSort)) => true
  rule rawInt(dvLitInt(_)) => true
  rule rawInt(_) => false [owise]
  rule rawSingle(Cx, \dv { S:KoreSort } ( L:KoreString )) => rawInt(litOf(cxAt(Cx), S, L))
  rule rawSingle(Cx, `kore'App`(F:KoreSymbolId, .KoreSorts, Ps:KorePatterns)) => rawFunctional(Cx, F) andBool rawSingles(Cx, Ps)
  rule rawSingle(_, _) => false [owise]
  rule rawSingles(_, .KorePatterns) => true
  rule rawSingles(Cx, `kore'Patterns`(P:KorePattern, Ps:KorePatterns)) => rawSingle(Cx, P) andBool rawSingles(Cx, Ps)
  rule emptyListOp(Cx, F:KoreSymbolId, H)
    => hookIs(cxAt(Cx), F, H) andBool c1Sig(cxSy(Cx), cxAt(Cx), cxSy(Cx)::Map [ F ] orDefault F, cSigOf(H))
  // t356 (1), t34. With the hook signatures checked, zero copies of
  // an existing item, or a singleton cut by one in total, give precisely
  // the empty sequence. No collection role is inferred from a name.
  rule listIsEmpty(Cx, `kore'App`(F:KoreSymbolId, .KoreSorts, `kore'Patterns`(\dv { S:KoreSort } ( L:KoreString ), `kore'Patterns`(V:KorePattern, .KorePatterns))))
    => emptyListOp(Cx, F, "LIST.make") andBool litOf(cxAt(Cx), S, L) ==K dvLitInt(0) andBool rawSingle(Cx, V)
  rule listIsEmpty(Cx, `kore'App`(F:KoreSymbolId, .KoreSorts,
             `kore'Patterns`(`kore'App`(G:KoreSymbolId, .KoreSorts, `kore'Patterns`(V:KorePattern, .KorePatterns)),
             `kore'Patterns`(\dv { S:KoreSort } ( A:KoreString ), `kore'Patterns`(\dv { R:KoreSort } ( B:KoreString ), .KorePatterns)))))
    => emptyListOp(Cx, F, "LIST.range") andBool emptyListOp(Cx, G, "LIST.element") andBool rawSingle(Cx, V)
       andBool ((litOf(cxAt(Cx), S, A) ==K dvLitInt(1) andBool litOf(cxAt(Cx), R, B) ==K dvLitInt(0))
         orBool (litOf(cxAt(Cx), S, A) ==K dvLitInt(0) andBool litOf(cxAt(Cx), R, B) ==K dvLitInt(1)))
  rule listIsEmpty(_, _) => false [owise]

  // In a zero-step run replace an argument only by an equal pattern.
  // Application extends pointwise to sets, so this also holds under partial
  // heads. Where no replacement is proved keep the held term intact (t423).
  rule listStopped(Cx, Sg, _, P:KorePattern, Q:KorePattern) => collFinal(Cx, Sg, Q)
    requires P =/=K Q orBool heldSome(cxAt(Cx), P)
  rule listStopped(_, _, T, _, _) => ended(stopEnd(unsupported(T))) [owise]
  rule listRead(Cx, St, `kore'App`(F:KoreSymbolId, .KoreSorts, `kore'Patterns`(P:KorePattern, .KorePatterns)))
    => listUse(Cx, St, F, P) requires listIsEmpty(Cx, P)
  rule listRead(Cx, St, `kore'App`(F:KoreSymbolId, .KoreSorts, `kore'Patterns`(P:KorePattern, .KorePatterns)))
    => `kore'App`(F, .KoreSorts, `kore'Patterns`(listRead(Cx, St, P), .KorePatterns)) requires notBool listIsEmpty(Cx, P)
  rule listRead(_, _, P:KorePattern) => P [owise]
  // t34 (3). The length of the proved empty list is zero in the
  // declared Int result sort, which need not be the index sort.
  rule listUse(Cx, _, F:KoreSymbolId, _) => intDv(resultIn(cxSy(Cx)::Map [ F ] orDefault F), 0)
    requires emptyListOp(Cx, F, "LIST.size")
  // The unique equation of a monomorphic function has no higher-ranked
  // sibling (t12). Its premise must hold at every argument, and its
  // result must be closed. A bare equality needs no rank in either order.
  rule listUse(Cx, St, F:KoreSymbolId, `kore'App`(G:KoreSymbolId, .KoreSorts, Ps:KorePatterns))
    => listUnique(listEquation(eqsAt(cxEx(Cx), F)) |Set listEqualities(Cx, St, F, resultIn(cxSy(Cx)::Map [ G ] orDefault G)),
                  `kore'App`(F, .KoreSorts, `kore'Patterns`(`kore'App`(G, .KoreSorts, Ps), .KorePatterns)))
    requires notBool emptyListOp(Cx, F, "LIST.size")
  rule listUse(_, _, F:KoreSymbolId, P:KorePattern) => `kore'App`(F, .KoreSorts, `kore'Patterns`(P, .KorePatterns)) [owise]
  rule listUnique(SetItem(P:KorePattern), _) => P
  rule listUnique(_, P:KorePattern) => P [owise]
  rule listEquation(ListItem(eqn(_, _, `kore'Patterns`(`kore'ElemVar`(_:KoreId, _:KoreSort), .KorePatterns), P:KorePattern, Q:KorePattern, As:List)))
    => listConstant(Q) requires listPremise(P) andBool plainSen(As)   // no mark; any other attribute states nothing (A2RR-02)
  rule listEquation(_) => .Set [owise]
  rule listPremise(\top { _:KoreSort } ( )) => true
  // Both variables can take the argument element, whether distinct or
  // identical. There is no other premise or second argument to constrain them.
  rule listPremise(\in { S:KoreSort , _:KoreSort } ( `kore'ElemVar`(_:KoreId, S) , `kore'ElemVar`(_:KoreId, S) )) => true
  rule listPremise(_) => false [owise]
  rule listConstant(\dv { S:KoreSort } ( L:KoreString )) => SetItem(\dv { S } ( L )) requires sortVarsOf(S) ==K .Set
  rule listConstant(`kore'App`(A:KoreSymbolId, .KoreSorts, .KorePatterns)) => SetItem(`kore'App`(A, .KoreSorts, .KorePatterns))
  rule listConstant(_) => .Set [owise]
  rule listEqualities(_, .List, _, _) => .Set
  // t746. An intersection of two singletons is inhabited only when
  // they coincide. Check both counts before using membership as equality.
  rule listEqualities(Cx, ListItem(stated(_, \in { _:KoreSort , _:KoreSort } ( P:KorePattern , Q:KorePattern ), _)) St, F:KoreSymbolId, S:KoreSort)
    => listSide(Cx, F, S, P, Q) |Set listSide(Cx, F, S, Q, P) |Set listEqualities(Cx, St, F, S)
    requires rawSingle(Cx, P) andThenBool rawSingle(Cx, Q)
  // A bare equality is read whatever its attributes, as the \in rule above reads a membership. It is no
  // equation axiom (kk:t12-eq-priority-owise [ruling.kore]: an equation axiom is exactly
  // \implies(P, \equals(f(..), Q)), "neither a bare \equals{S,R}(f(T1, ..., Tn), Q)"), so owise{}() and
  // priority{}("N") give it no rank ("its marks give it no rank here ... Any other such axiom is a
  // sentence of the theory as written"), and it holds at every valuation as written. A claim mark
  // never reaches here: theoryIn (kore-theory.k) leaves a claim out of the stated sentences. Nor does
  // anywhere{}() narrow the sentence: t818 reads it as adding sentences beside the equation, never
  // as restricting it. So r(X) = g with owise{}() or priority{}("40") is read as r(X) = g is (blind
  // round 3's twins; native/controls/c12906 and c12907 against c12905). Before, plainSen withheld the
  // marked sentence (the ATTR2 re-review's A2RR-02 had made it read the off-form marks). Alternative
  // (MUTATIONS.toml bare-equality-marks-withhold): the marks withhold the sentence (plainSen).
  rule listEqualities(Cx, ListItem(stated(_, \equals { _:KoreSort , _:KoreSort } ( P:KorePattern , Q:KorePattern ), _)) St, F:KoreSymbolId, S:KoreSort)
    => listSide(Cx, F, S, P, Q) |Set listSide(Cx, F, S, Q, P) |Set listEqualities(Cx, St, F, S)
  rule listEqualities(Cx, ListItem(_) St, F:KoreSymbolId, S:KoreSort) => listEqualities(Cx, St, F, S) [owise]
  // F(X) = Q holds at the empty list by universal closure.
  rule listSide(_, F:KoreSymbolId, S:KoreSort, `kore'App`(F, .KoreSorts, `kore'Patterns`(`kore'ElemVar`(_:KoreId, S), .KorePatterns)), Q:KorePattern)
    => listConstant(Q)
  // A nullary name equated to a list empty at every valuation writes
  // the argument only at that very sort. Test the signature as well as Q.
  rule listSide(Cx, F:KoreSymbolId, S:KoreSort, `kore'App`(A:KoreSymbolId, .KoreSorts, .KorePatterns), Q:KorePattern)
    => SetItem(`kore'App`(F, .KoreSorts, `kore'Patterns`(`kore'App`(A, .KoreSorts, .KorePatterns), .KorePatterns)))
    requires resultIn(cxSy(Cx)::Map [ A ] orDefault A) ==K S andBool listIsEmpty(Cx, Q)
  rule listSide(_, _, _, _, _) => .Set [owise]

  rule <k> explore(Cx, _, Sg, .List, _, Fs, FL) => ended(finalsEnd(Fs, FL)) ... </k>
       <namesNoDatum> S => noDatumJoin(S, finalsNameNoDatum(cxFa(Cx), marksAll(Sg), FL)) </namesNoDatum>
    requires notBool (pNoModelDropped in_keys(Sg) andBool Fs ==K .Set)
  // No branch left holds a final and some branch was dropped as having no model (lane RESIDFIX,
  // [t836-branch-no-model-dropped], below): whether the text has a model at all, the run has not
  // shown (the branches left may each end nowhere). So no finals are claimed (an
  // empty list states that no model's run ends) and no model is not either: the silent fact's answer.
  // It may under-answer (precision, not soundness; DEEPREVIEW V-K227-FIX): where every leaf of the
  // split tree was closed by a no model, the splits being exhaustive, the text has no model, and
  // where the branches left end nowhere the end is done({}); telling these apart needs per-leaf
  // bookkeeping kore.k does not keep. No program of the corpus reaches this rule (lane RESIDFIX2's
  // whole-corpus run: every recorded nomodel end unchanged).
  rule <k> explore(_, _, Sg, .List, _, Fs, _) => ended(stopEnd(silentAnswer())) ... </k>
    requires pNoModelDropped in_keys(Sg) andBool Fs ==K .Set
  // ---- the bounded search
  // A finite signature or carrier need not bound the terms a run reaches: a rule a(X) => a(s(X)),
  // or an equation f(s(X)) = f(s(s(X))), reaches a new term at every step. kore.k must still answer
  // (OBLIGATIONS T2), and an answer must claim nothing it has not shown (T3): the finals are the
  // final configurations reachable from the start (kk:t06-final-configuration,
  // kk:t02-step-successors), and a state not yet visited may reach one more, so a search cut short
  // concludes no finals, the empty finals included. It ends at unsupported:search-bound, which claims nothing
  // about Fin (T3, "unsupported(T)").
  //
  // One measure, on terms. A pattern's weight (patWeight) counts its nodes: an application, a
  // variable, a connective one each; a \dv one, plus one per litUnit() characters of its literal's
  // text, whatever its sort (an Int's, a String's, a token's, Bytes', an MInt's or a Float's); a
  // Set's, Map's or RangeMap's concatenation pairUnit() more for each pair of items its operands
  // hold (bounded-search-pairs, below). A state's weight is stateBase() plus the weight of its term
  // and its conditions (stateWeight): the base charges the work a visit does at any state, so the
  // count of states is bounded too. Computing a weight costs polls per node: a literal's weight
  // reads its text's length, never decodes it. Reading a literal elsewhere (a hook's argument, a
  // comparison) costs polls per character, about 82 a decimal digit (review r15 pre-bound2, PB2-08):
  // a literal's weight is O(1) per litUnit() characters, its reading is not O(1).
  //
  // One budget a run, charged by every value it makes. The budget (searchCapOf, fixed where the
  // run begins) is searchBudget() plus inputFactor() per unit the start and the theory weigh as
  // written (the start before it is evaluated), so a larger input has a proportionally larger
  // budget. The budget is per run: begin sets the charge to zero for each of t409's rule orders and
  // for each fork of the start, so a text's work is that of each of its runs, and a text with k
  // runs may spend k budgets. It is charged:
  //   - by each state the search visits, its weight, once. A state is its term and its conditions
  //     (stateKey): a state queued as cst(T, C) and the bare T a fork dispatches again while the run
  //     holds C are one state, and the second dispatch charges nothing.
  //   - by each evaluation, for the share it takes past its free one. A visit's evaluations (the
  //     start's; a rule's requires, right side and ensures at a state) have the share evalFactor()
  //     times the state's weight, free; each evaluation root divides it among its push sites of
  //     no leaf head (rootCx, shareSites), and an application that an equation or an equality may rewrite is pushed as a
  //     frame only within its frame's share (place (2), the frames, below). Where a frame is past
  //     its share the run ends at the ticket, and the visit is made again from its dispatch with
  //     twice the share, the added share charged, up to the least of the state's part of its level
  //     and evalMax() times its weight (bounded-search-retry): the added share is whatever that
  //     leaves, which may be less than the state's weight. At that most, the ticket stands.
  //     evalMax() is a second limit beside the budget: it keeps a visit's evaluation within a
  //     constant times its state's weight, a constant measured, not derived (below).
  // So a step and the evaluations it makes draw on one total, and every value the run makes (a
  // state, or the frames of an evaluation) is charged by its weight. The total is tested against
  // the budget only where a level starts and where a level past it would grow (below): a retry's
  // charge and a split's charge are not tested where they are made, so the total may pass the
  // budget within a level by its retries (each up to its state's part) and its splits (each
  // charged its weight, keeping a whole part), before the next level's start ends the run.
  //
  // Levels. A level is the set of states queued at one depth (<searchDepths>): the start is depth 0,
  // a successor is one deeper than the state whose visit queued it, and an item a visit puts at the
  // queue's front (a split of the state it visits, under a condition, section 5b; stoppedStep's
  // successor, a final; injFinals' pair: <searchFronted>, the keys the fronting rule names) is as
  // deep as that state. Every other successor goes to the back, t03's right-side split's included
  // (PB3-03). The queue is first in, first out and only those items go to its front, so the states
  // of one depth are dispatched together, after every shallower one. A level starts where a state
  // deeper than the last dispatched one is
  // dispatched; its charge is every state the queue holds at that depth not yet charged, together
  // (searchCharge), however the queue orders them; a split, dispatched later, is charged alone and
  // keeps its level's part. What the level's charge leaves is split equally among its states: each
  // one's part, the most its visit's share may reach (portionAfter). A state keeps its depth where a
  // split rewrites the queue (condQueue puts a bare U under empty conditions, and condKey of empty
  // conditions is U, so its stateKey is unchanged). The depths, the charge and the
  // parts read neither the order of the states nor the order of the sentences that made them (review
  // r15 pre-bound2, PB2-01: the pairs f223, f322, f323, f332 and g223's three orders agree), and nor
  // does a state's first share, which it takes at its own first dispatch, not from the state
  // dispatched before it (shareAfter; pre-bound3, PB3-03: q1f's r111 to r333 agree, c9478/c9479).
  //
  // The bound limits expansion (a8's ruling on PB2-08). A level is charged where it is reached and
  // tested where it would grow:
  //   - where a level starts and the total (the levels before, their splits and their evaluations)
  //     is past the budget, the level before grew past it: it was expanded and had successors, this
  //     level. The run ends at the ticket;
  //   - where the level's own charge takes the total past the budget, its part is -1 (no retry
  //     reaches it) and its states are still visited, each with its free share, so that a level whose
  //     states have no successor ends the search at its finals whatever its charge: nothing grew.
  //     Where a rule applies at such a state (its requires held), the run ends at the ticket before
  //     its right side is built (judged); where a visit queues a state the run had not queued (a
  //     path judged does not cover), it ends at the next dispatch (grew); and an evaluation cut at
  //     its free share ends it too. A rule that applies and yields no value (stepEmpty, stepDead)
  //     would have made no successor: there the run ends at the ticket, which claims nothing, where
  //     the ruling's wording gives the finals (a8, 2026-12-14: accepted, sound and stated; probe
  //     pow-start-rule-ensures-false, c(pow(10, 30000)) with c(X) => go ensures X < 0: the ticket
  //     here, finals on main).
  // Level 0 is the start: a start at which no rule applies ends at its value whatever its value
  // weighs, the budget being read from the start as written (probe hp-pow-start-3e4,
  // c(pow(10, 30000)): main's value; so too pow-start-rule-requires-false, the same start with a
  // rule c(X) => go requires X < 0).
  // Probes named in this section are kept, each a directory <name> with its kore-k.toml, under
  // <review-probe> (FLOW.toml there runs them all): the reviews' probes
  // copied from round 14's pre-bound review and round 15's pre-bound2 review, and lane BOUND's own.
  // Within a level, where the visit of a state ends the run (a stop: no model, a ticket of its own,
  // an evaluation cut at its most share), the states are visited in queue order, which is the order
  // of the sentences that made them, and the first such visit decides the end (PB2-03).
  //
  // Why it bounds the work. For a fixed definition, a run's polls past reading the definition and
  // the start are at most a constant times its charge, so at most a constant times its budget, which
  // is linear in the weight of the start and the theory:
  //   - a visit matches the left side of each rule it tries against the state (every rule, but
  //     those the index leaves out as apart, "the rules a visit tries", below), at a cost linear in
  //     the state's weight per rule; its evaluations push frames whose weights total at most the share for each
  //     root (place (2)), and a frame's work is linear in its weight per equation of its head;
  //   - a retry doubles the share and charges the added share; a visit is retried at most
  //     log2(evalMax() / evalFactor()) times, each a repeated matching linear in the state's
  //     weight, so the retries cost at most a constant times the state's weight;
  //   - past the budget, one level more is read: its states were made by the expansion of a level
  //     inside the budget, so it weighs at most a constant times that expansion (the definition's
  //     right sides' copies of a variable), and each of its visits stops at the first rule that
  //     applies, before building anything;
  //   - a literal's reading costs polls per character, which its weight counts per litUnit()
  //     characters, and a Set's or Map's reading costs per pair of items (concatDec's crossAsk),
  //     which the pair term weighs.
  // The constant depends on the definition: the count of rules a visit tries, the roots a rule has
  // (each root gets the visit's share, so a visit's frames weigh at most the roots' count times the
  // share), and the fan-out of the heads' equations. So a run's polls are at most R + c (B + W),
  // B = searchBudget(), W the input's weight times inputFactor(), R the cost of reading the
  // definition and the start, and c the definition's polls per unit of charge. The count of rules a
  // visit tries is a term of c, not of the budget: a theory of n rules adds about 4n to W while each
  // visit may try all n, so where every visit tries every rule c grows with n and the polls with n^2
  // (review r19 blind round 3, B3S-01: a chain of 34 ground rules k(i) => k(i+1) reached the poll
  // bound). The index (below) leaves out the rules apart from the state by their first literal, so
  // at such a chain a visit tries one rule and c no longer grows with n.
  // c was measured (R as the polls of the run at a budget of zero, on every probe of the review and
  // every program of FLOW) in the poll unit before the work-charged one, against the bound of that
  // unit. FLOW.toml's bound (its [budget]) is re-derived for the work-charged unit, and c is not
  // re-measured in it, so no figure of the size that bound covers is stated here. What the
  // measurement showed holds as a shape, not as a size: over the runs the budget cut, c was of the
  // order of the bound divided by a few hundred units of charge (probe batch4--v0-control-r555), and
  // over all runs one definition's c was about five times that (c5368, which finishes at a charge
  // of 23, its visits costly), so that for such a definition no input size is covered: its runs end
  // within the bound because they finish early, not by this guarantee.
  // The size the poll bound covers is therefore stated per definition, through its c, and is not a
  // fixed size for every definition. Inputs past it end within the bound where their c is lower or
  // their R small: probe c9431-int-literal-long (not a program of this tree: a 20,000-digit
  // literal, charge 2,510, budget 2,772) spent nearly all of its polls (in the earlier unit)
  // reading its literal (R), and its search almost nothing; c9458 (a theory of weight 1,164)
  // ends at the ticket where its visits reach evalMax(), not the budget.
  // The input's weight raises the budget whatever the input holds, so text that no run reads raises
  // it too: probes grow-pad-480 and grow-pad-960 (a growing rule c(X, Y) => c(s(f(X)), Y) beside a
  // rewrite axiom no state reaches, u("x" * n) with a literal of 480 and 960 characters) reach the
  // poll bound where grow-pad-000 and grow-pad-240 end at the ticket (PB2-04, a8: the stated
  // per-definition limit, through W).
  // A theory whose reading alone nears the poll bound is outside it: R14C-01's h-fn-20 and h-fn-40
  // (22 and 42 equalities of one head) cost 1.19M and 7.5M polls to read with no search, a
  // theory-load cost, not a search's (a8, 2026-12-14: out of this bound's scope).
  // Hooks are outside the bound's reach: a hook's evaluation is one step of an evaluation, which
  // the bound neither weighs nor cuts, so a hook whose cost or result is not linear in its inputs'
  // weight passes the poll bound in one step, before anything weighs its result (review r15
  // pre-bound2, PB2-06, probes hp-pow-3e4, hp-pow-3e5, hp-shl-1e5, hp-make-*, hp-pad-*, on main as
  // here): INT.pow, INT.shl and BYTES.padLeft,
  // padRight and memset make a literal exponentially longer than their inputs, and LIST.make and
  // LIST.fill build as many items as their count's value, in K.
  //
  // Constants. No ruling fixes them: OBLIGATIONS T2 asks only for an answer, and any finite budget
  // gives one. Each is chosen inside a window measured with the others fixed, between the finite
  // runs it must let finish and the growing ones it must cut within the poll bound (the review's
  // probes and the corpus, kayo check). Measured on the two reviews' probes and FLOW; the window's
  // ends are the last values measured inside it (the probes, by name, under bound-probes, above):
  //   searchBudget() 270, window 200 to 290: at 180 g223-m-first, g223-m-middle and g223-m-last
  //     (three orders of one theory) fall to the ticket where main gives their finals, and at 160
  //     c2132, an owed program (total 313 at input weight 67), does; at 300 batch4--v0-control-r555
  //     reaches the poll bound, and at 310 OBS-free-var-doubling and
  //     batch7-all--fv1-free-var-doubling.
  //   inputFactor() 1, window {1}: at 2 batch4--v0-control-r555, batch2--sb1 (a growing Set) and
  //     grow-pad-240 reach the poll bound; c9431-int-literal-long needs at least 1.
  //   evalFactor() 2, window 1 to 3 measured, no run moving across it.
  //   evalMax() 16, window 15 to 16: at 14 e5-eq-fin2-then-true and e6-eq-true-then-fin2 (an
  //     equation of g whose premise has two conjuncts, one of nine frames, in either order, PB2-07)
  //     fall to the ticket where main gives finals, rootCx halving the share between the premise's
  //     two push sites; the window's lower end rests on that one shape, no longer on c9453. (With
  //     \in premises read in liveEqs, al-102-once, al-202-once and al1-once, c9454's recursion in
  //     kompile's form, give main's value at 15 and 16, where before they gave the ticket at every
  //     evalMax() the review tried; e5 and e6 have no \in premise, and only the constant moves them.)
  //     At 17 SOUND-rule-requires-finite-cut-owise, batch4--v2-rule-requires-finite-cut-owise,
  //     batch4--v2p-rule-requires-finite-cut-priority and iadd reach the poll bound.
  //     The window is narrow, and 16 sits at its top: evalMax() trades a finite evaluation's room
  //     against the polls a cut evaluation spends, and polls do not measure work evenly (a frame's
  //     polls vary with its head's equations and its arguments' reading, not only with its weight),
  //     so the same constant is just enough for one shape and nearly too much for another
  //     (KAYO-CORPUS-FOLLOWUP item 8; a8, 2026-12-14: recorded, accepted for now).
  //   stateBase() 8, window 8 to 10: at 12 the rule-requires probes above, batch4--v0-control-r555
  //     and f323-A and f323-B reach the poll bound.
  //   litUnit() 8, window 8 to 16: at 4 grow-pad-240 reaches the poll bound.
  //   pairUnit() 8, window 6 to 12 measured, no run moving across it.
  //   evalBudget() 256, window 64 to 1024 measured, no run moving across it: it is the share of an
  //     evaluation outside any run's search (reading the theory), where no state's share is in the
  //     context.
  // The windows above were measured in the poll unit before the work-charged one, against that
  // unit's bound; the probes named were then the runs nearest it (c5367-next-start-two-layers,
  // c9431-int-literal-20000, batch4--v0-control-r555, and in FLOW c5367-cycsib-sibling-lower-inj-
  // anywhere-conditioned and c9478/c9479's documents). Their polls in that unit are not restated
  // here: FLOW.toml's bound is re-derived for the work-charged unit, and the gate's report gives
  // each run's polls in it. Re-measured after a level's states took their own first shares (review
  // r15 pre-bound3, PB3-03): no probe's answer moved, and evalMax() 17 still took the same four
  // probes to the poll bound.
  rule searchBudget() => 270
  rule inputFactor() => 1
  rule evalFactor() => 2
  rule evalMax() => 16
  rule evalBudget() => 256
  rule stateBase() => 8
  rule litUnit() => 8
  rule pairUnit() => 8
  // The weight of a pattern (pw: its weight, and the items it stands for in a Set or Map
  // concatenation, which only a concatenation reads).
  rule patWeight(At, P:KorePattern) => wtSum(ListItem(pw(At, P)))
  // A literal weighs one node, plus one for each further litUnit() characters of its read text (the
  // \dv's string decoded, as every reader of a literal decodes it first, litOf, section 11), whatever
  // its sort: an integer's, a string's, a token's, bytes', an MInt's or a float's.
  rule [bounded-search-literal]: pw(_, \dv { _:KoreSort } ( L:KoreString )) => wt(1 +Int readLen(L) /Int litUnit(), 1)
  rule pw(At, `kore'App`(G:KoreSymbolId, _:KoreSorts, Ps:KorePatterns)) => pwApp(hookOf(At, G), pwList(At, patList(Ps)))
  rule pw(At, P:KorePattern) => wt(1 +Int wtSum(pwList(At, subPatterns(P))), 1) [owise]
  // A Set's or Map's concatenation weighs, beside its nodes, one per pair of items its two operands
  // hold: its value is read pair by pair (concatDec's crossAsk, section 12, asks whether each item of
  // one operand meets each of the other's), so a collection of n items is read at n(n-1)/2 pairs.
  rule [bounded-search-pairs]: pwApp(H, ListItem(wt(A, I)) ListItem(wt(B, J))) => wt(1 +Int A +Int B +Int I *Int J *Int pairUnit(), I +Int J) requires pairedConcat(H)
  rule pwApp(H, Ws) => wt(1 +Int wtSum(Ws), 0) requires pairedUnit(H)
  rule pwApp(_, Ws) => wt(1 +Int wtSum(Ws), 1) [owise]
  rule pairedConcat(H) => H ==String "SET.concat" orBool H ==String "MAP.concat" orBool H ==String "RANGEMAP.concat"
  rule pairedUnit(H) => H ==String "SET.unit" orBool H ==String "MAP.unit" orBool H ==String "RANGEMAP.unit"
  rule pwList(_, .List) => .List
  rule pwList(At, ListItem(P:KorePattern) L) => ListItem(pw(At, P)) pwList(At, L)
  rule pwList(At, ListItem(_) L) => pwList(At, L) [owise]
  rule wtSum(.List) => 0
  rule wtSum(ListItem(wt(W, _)) L) => W +Int wtSum(L)
  rule wtSum(ListItem(_) L) => wtSum(L) [owise]
  rule readLen(L) => lengthString(kstring(L))
  rule patWeightAll(_, .List) => 0
  rule patWeightAll(At, ListItem(P:KorePattern) L) => patWeight(At, P) +Int patWeightAll(At, L)
  rule patWeightAll(At, ListItem(_) L) => patWeightAll(At, L) [owise]
  rule stateWeight(At, V) => stateBase() +Int stateSize(At, V)
  rule stateSize(At, P:KorePattern) => patWeight(At, P)
  rule stateSize(At, cst(P:KorePattern, conds(_, Ps, Ls, _))) => patWeight(At, P) +Int patWeightAll(At, Ps) +Int patWeightAll(At, Ls)
  rule stateSize(At, cst(P:KorePattern, noConds)) => patWeight(At, P)
  rule stateSize(At, startEv(P:KorePattern)) => patWeight(At, P)
  rule stateSize(_, _) => 1 [owise]
  // A state's charge: its weight, and the share its visit's evaluations may spend.
  rule stateShare(At, K) => evalFactor() *Int stateWeight(At, K)
  rule stateCharge(At, K) => stateWeight(At, K)
  rule keysCharge(_, .List) => 0
  rule keysCharge(At, ListItem(K) Ks) => stateCharge(At, K) +Int keysCharge(At, Ks)
  // The state a queued item is judged as: a conditioned state with its conditions (a bare term the
  // search holds while a run holds conditions is the current state's, visitQueue makes it
  // cst(T, condsOf(Sg))), and a state with no condition as its term.
  rule stateKey(_, cst(T:KorePattern, C:CondSet)) => condKey(T, C)
  rule stateKey(Sg, T:KorePattern) => #if pCond in_keys(Sg) #then condKey(T, condsOf(Sg)) #else T #fi
  rule stateKey(_, V) => V [owise]
  rule condKey(T:KorePattern, conds(_, .List, .List, _)) => T
  rule condKey(T:KorePattern, noConds) => T
  rule condKey(T:KorePattern, C) => cst(T, C) [owise]
  // The depths of the states queued (<searchDepths>): a state the queue holds for the first time is
  // a successor of the state visited last, one deeper, unless that visit put it at the queue's
  // front (<searchFronted>, the keys of the items it put there: the state itself under a condition,
  // a split; stoppedStep's final successor; injFinals' pair), which is as deep as the state visited.
  // The keys are named by the rule that fronts them, so a visit that also queued a successor at the
  // back (t03's right-side split) leaves that successor one deeper (review r15 pre-bound3, PB3-03).
  rule depthsAdd(_, .List, Dm, _, _) => Dm
  rule depthsAdd(Sg, ListItem(V) Q, Dm, Fr, At)
    => depthsAdd(Sg, Q, #if stateKey(Sg, V) in_keys(Dm) #then Dm #else Dm [ stateKey(Sg, V) <- #if stateKey(Sg, V) in Fr #then At #else At +Int 1 #fi ] #fi, Fr, At)
  rule frontKeys(_, .List) => .Set
  rule frontKeys(Sg, ListItem(V) L) => SetItem(stateKey(Sg, V)) frontKeys(Sg, L)
  rule stopFront(Sg, T:KorePattern, ListItem(R:KorePattern)) => SetItem(stateKey(Sg, cst(R, condCarry(condsOf(Sg), T))))
  rule stopFront(_, _, _) => .Set [owise]
  rule depthOf(Dm, K, D) => intOr(Dm [ K ] orDefault D, D)
  // The states a dispatch charges: none where the state is charged already (a fork's branch or a
  // retry dispatches it again); at a level's start (the first state of a depth past the last one
  // dispatched), every state of the queue at that depth not yet charged, which is the whole level,
  // the states of the depth before having all been visited (the queue is first in, first out); else
  // (a split of the state a visit made, as deep as its parent) the state alone.
  rule searchCharge(New, Sg, ListItem(V) Q, Dm, D, Vis)
    => #if stateKey(Sg, V) in Vis #then .List
       #else #if New #then levelOf(Sg, ListItem(V) Q, Dm, D, Vis, .List)
       #else ListItem(stateKey(Sg, V)) #fi #fi
  rule searchCharge(_, _, _, _, _, _) => .List [owise]
  rule levelOf(_, .List, _, _, _, L) => L
  rule levelOf(Sg, ListItem(V) Q, Dm, D, Vis, L) => levelOf(Sg, Q, Dm, D, Vis SetItem(stateKey(Sg, V)), L ListItem(stateKey(Sg, V)))
    requires notBool stateKey(Sg, V) in Vis andBool depthOf(Dm, stateKey(Sg, V), D) ==Int D
  rule levelOf(Sg, ListItem(_) Q, Dm, D, Vis, L) => levelOf(Sg, Q, Dm, D, Vis, L) [owise]
  // The share of the visit's evaluations rides in the context (cxShare, read by lastFrame).
  rule cxShared(ectx(facts(Fu, Di, In, At, Sy), E, Q, U, Us, L), N) => ectx(facts(Fu, Di, In, At:Map [ evalShareKey <- N ], Sy), E, Q, U, Us, L)
  rule cxShared(Cx, _) => Cx [owise]
  rule cxShare(Cx) => intOr(cxAt(Cx):Map [ evalShareKey ] orDefault evalBudget(), evalBudget())
  // An evaluation's root (a right side, a requires, an ensures, the start): each of its push sites
  // a part of the visit's share, so that the root's frames together stay within it.
  rule rootCx(Cx, P:KorePattern) => cxShared(Cx, cxShare(Cx) /Int maxInt(1, shareSites(Cx, P)))
  rule intOr(I:Int, _) => I
  rule intOr(_, D) => D [owise]
  rule ticketSearchBound() => "unsupported:search-bound"
  // The one dispatch of a state (place (1): the states, charged by level). In a level past the
  // budget (its part is -1), a visit that queued a state the run had not queued before (a
  // successor; a split, as deep as its parent, is not one) grew the search past the budget, and the
  // run ends at the ticket.
  rule [bounded-search-step]: <k> explore(Cx, Rs, Sg, ListItem(V) Q, Seen, Fs, FL)
        => #if Pt <Int 0 andBool grew(Sg, ListItem(V) Q, Dm, Fr)
           #then ended(stopEnd(unsupported(ticketSearchBound())))
           #else depthsAt(depthsAdd(Sg, ListItem(V) Q, Dm, Fr, At), Cx, Rs, Sg, ListItem(V) Q, Seen, Fs, FL) #fi ... </k>
       <searchDepths> Dm </searchDepths> <searchAt> At </searchAt> <searchFronted> Fr => .Set </searchFronted>
       <searchPortion> Pt </searchPortion>
  rule grew(_, .List, _, _) => false
  rule grew(Sg, ListItem(V) Q, Dm, Fr) => (notBool stateKey(Sg, V) in_keys(Dm) andBool notBool stateKey(Sg, V) in Fr) orElseBool grew(Sg, Q, Dm, Fr)
  rule <k> depthsAt(Dm, Cx, Rs, Sg, ListItem(V) Q, Seen, Fs, FL)
        => charged(depthOf(Dm, stateKey(Sg, V), At) >Int At,
                   searchCharge(depthOf(Dm, stateKey(Sg, V), At) >Int At, Sg, ListItem(V) Q, Dm, depthOf(Dm, stateKey(Sg, V), At), Vis),
                   depthOf(Dm, stateKey(Sg, V), At), Cx, Rs, Sg, ListItem(V) Q, Seen, Fs, FL) ... </k>
       <searchDepths> _ => Dm </searchDepths> <searchAt> At </searchAt> <searchVisited> Vis </searchVisited>
  // At a level's start the level before was expanded and had successors, this level. Where the
  // states charged so far and their evaluations took the total past the budget, the run ends at the
  // ticket. Where this level's own charge takes it past the budget, its states are still visited,
  // each with its free share and no retry (its part is -1, which no share reaches), so that a
  // level whose states have no successor ends the search at its finals (explore's empty queue,
  // above), nothing having grown past it; the first visit that makes a successor ends the run at
  // the ticket (the dispatch, above), and so does an evaluation cut at its free share.
  rule <k> charged(New, Ks, D, Cx, Rs, Sg, ListItem(V) Q, Seen, Fs, FL)
        => #if New andBool N >Int Cap
           #then ended(stopEnd(unsupported(ticketSearchBound())))
           #else visitQueue(cxShared(Cx, shareAfter(cxAt(Cx), Dd, Sh, stateKey(Sg, V))), Rs, Sg, ListItem(V) Q, Seen, Fs, FL) #fi ... </k>
       <searchSpent> N => N +Int keysCharge(cxAt(Cx), Ks) </searchSpent>
       <searchVisited> Vis => Vis |Set listSet(Ks) </searchVisited>
       <searchDispatched> Dd => Dd |Set SetItem(stateKey(Sg, V)) </searchDispatched>
       <searchAt> _ => D </searchAt>
       <searchCap> Cap </searchCap>
       <searchShare> Sh => shareAfter(cxAt(Cx), Dd, Sh, stateKey(Sg, V)) </searchShare>
       <searchPortion> Pt => portionAfter(New, Ks, Pt, Cap -Int (N +Int keysCharge(cxAt(Cx), Ks))) </searchPortion>
       <searchRetry> _ => #if New andBool N >Int Cap #then noRetry #else retryAt(explore(Cx, Rs, Sg, ListItem(V) Q, Seen, Fs, FL), evalMax() *Int stateWeight(cxAt(Cx), stateKey(Sg, V))) #fi </searchRetry>
  // The share a visit's evaluations start with: the state's first share at its first dispatch, else
  // (a fork's branch, a retry) the share the visit holds. The first dispatch is read from the states
  // dispatched (<searchDispatched>), not from the states this dispatch charged: a level is charged at
  // its first state's dispatch, and a later state of it would otherwise take the share of the state
  // visited before it, which reads the order of the level's states (review r15 pre-bound3, PB3-03's
  // pair, controls c9478 and c9479: with go's two rules swapped, the run's charge differed by about
  // a hundred units and one order ended at the ticket, the other at the finals).
  rule shareAfter(At, Dd, Sh, K) => #if K in Dd #then Sh #else stateShare(At, K) #fi
  // A level's states each may raise their share up to an equal part of what the level's charge
  // left (at a level's start), -1 where it left nothing; a split, as deep as its parent, keeps its
  // level's part.
  rule portionAfter(New, Ks, Pt, Left) => #if New andBool Ks =/=K .List #then #if Left <Int 0 #then 0 -Int 1 #else Left /Int size(Ks) #fi #else Pt #fi
  // A visit whose evaluation was cut at its share (the run's end is unsupported:search-bound) is made again
  // from its dispatch with twice the share, at most the least of its level's part and evalMax()
  // times its state's weight, the added share charged; where the share is at that most already, the
  // ticket stands. An evaluation is charged what it spent to within a factor two, and the states of
  // a level have the same part whatever their order.
  rule [bounded-search-retry]: <k> ended(E:RunEnd) => X ... </k>
       <searchRetry> retryAt(X, Mx) </searchRetry> <searchShare> Sh => minInt(2 *Int Sh, minInt(Pt, Mx)) </searchShare>
       <searchSpent> N => N +Int minInt(2 *Int Sh, minInt(Pt, Mx)) -Int Sh </searchSpent> <searchPortion> Pt </searchPortion>
    requires retryable(E, retryAt(X, Mx), Sh, Pt)
  rule retryable(E, retryAt(_, Mx), Sh, Pt) => E ==K stopEnd(unsupported(ticketSearchBound())) andBool Sh <Int minInt(Pt, Mx)
  rule retryable(_, _, _, _) => false [owise]
  // The run's budget: searchBudget(), and inputFactor() for each unit the start and the theory
  // weigh (a rule its left and right sides, any other sentence its pattern), so that the budget,
  // and the polls it allows, are linear in the input's weight.
  rule searchCapOf(At, P:KorePattern, Rs, St) => searchBudget() +Int inputFactor() *Int (patWeight(At, P) +Int theoryWeight(At, Rs) +Int theoryWeight(At, St))
  rule theoryWeight(_, .List) => 0
  rule theoryWeight(At, ListItem(rl(_, L:KorePattern, R:KorePattern)) Xs) => patWeight(At, L) +Int patWeight(At, R) +Int theoryWeight(At, Xs)
  rule theoryWeight(At, ListItem(stated(_, P:KorePattern, _)) Xs) => patWeight(At, P) +Int theoryWeight(At, Xs)
  rule theoryWeight(At, ListItem(_) Xs) => 1 +Int theoryWeight(At, Xs) [owise]

  // Place (2), the evaluation's frames. A frame is the item frameMark(A, C) pushed just below the
  // application on the stack: A is the share each child frame of it may spend, C the weight of the
  // path of applications from the evaluation's root to it, it included. The innermost frameMark
  // on the stack is the parent's (lastFrame); with none the root's share is the context's (cxShare:
  // the visit's share divided among the root's push sites of no leaf head, rootCx; evalBudget() outside a run's
  // search) and its path is empty. An application F(Vs) of weight w under a frame (A, C) is cut
  // where C + w > A; else it is pushed with path C + w and child share A / b, b = fanOut(F, Vs).
  //
  // Why it bounds the work. b counts the push sites of F(Vs)'s frame whose head is no leaf
  // (shareSites): each application of a function, or of a constructor with equalities, in the
  // premise and right side of an equation or equality of F that may apply, times 8 where they hold
  // law symbols (lawBy evaluates at most 2^3 variants: more than three law nodes is its ticket). A
  // leaf head (leafHead) is one none of whose equations and equalities holds a push site in its
  // premise or right side (and that has no item of another kind), so a frame of it pushes no frame
  // below it. Each push site gives a child at most a bounded number of times (the value, and
  // evCondOn's evaluation once more), each child, leaf or not, is admitted under share A / b, and a
  // frame of share below one pushes nothing (every weight is at least one). So the depth is at most
  // evalBudget() (the path weight grows by at least one a frame); the non-leaf frames of share one
  // or more at one depth number at most evalBudget() (their shares sum to at most the root's); and
  // each frame has at most a constant of the definition of leaf children (twice its head's leaf
  // sites), each weighing at most that frame's child share and pushing nothing. The frames of one
  // root are finitely many, and their weights at one depth sum to at most (1 + 2 L) times the
  // root's share, L the most leaf sites of a head's sentences. evalBudget() stands for the root's
  // share here.
  // A linear recursion has b = 1 and stops where its path weight passes the share, also where its
  // recursive call sits under a leaf's application (d(s(N)) = g(d(N)), g(X) = X: the frame of g(v)
  // takes its weight from d's frame and no part of its share; review r19 blind round 3, EVAL-T2-1,
  // where dividing by both sites halved the share at each level and cut d(s^4(z)) though its work
  // is linear: probes p30 to p38, the series now reaching n = 16 as the bare d(s(N)) = d(N) does,
  // both cut at n = 32, where the path's weight, about n^2 / 2, passes the level's part of the
  // budget, linear in the input's weight). A branching one (fst(d(N), d(N))) divides the share at
  // each level, so growth in width spends it as growth in depth does.
  //
  // Determinate: w and the path read only terms; b reads the equations of F whose arguments are not
  // apart from Vs (argsApart, section 5a'''s one rule: some argument the matcher reads apart, from
  // stated facts only, each argument alone, so two occurrences of one variable are never read apart
  // from each other; an argument an \in premise binds read as that premise's pattern, inArgs), so an
  // equation that cannot apply at Vs, or another symbol's, moves no cut. An \in premise whose
  // pattern is a function's application (\in(X, z0()), z0() = a) is not read apart, and its
  // equation counts as live: the review's q4/in-fn-202 (r15 pre-bound3) falls to the ticket there
  // where the constructor form gives main's value (PB2-07's residue, a8: accepted). A duplicated equation, or
  // a copy whose variables are renamed, is read once where axiomsOnce's key makes the two meet
  // (theoryHeld, kore-validate.k); a renaming the key does not undo (an operand order no round of
  // axKey settles) is read twice, and halves the share.
  rule lastFrame(Cx, .List) => frameMark(cxShare(Cx), 0)
  rule lastFrame(_, _ ListItem(frameMark(A, C))) => frameMark(A, C)
  rule lastFrame(Cx, L ListItem(_)) => lastFrame(Cx, L) [owise]
  rule framed(Cx, Stk, P:KorePattern, Es) => framedBy(lastFrame(Cx, Stk), Cx, Stk, P, Es)
  rule [bounded-search-frame]: framedBy(frameMark(A, C), Cx, Stk, `kore'App`(F:KoreSymbolId, Ss:KoreSorts, Vs:KorePatterns), Es)
    => #if C +Int patWeight(cxAt(Cx), `kore'App`(F, Ss, Vs)) >Int A
       #then framedCut
       #else framedOk(Stk ListItem(frameMark(A /Int fanOut(Cx, F, Vs, Es), C +Int patWeight(cxAt(Cx), `kore'App`(F, Ss, Vs)))) ListItem(`kore'App`(F, Ss, Vs))) #fi
  rule framedBy(_, _, _, _, _) => framedCut [owise]
  rule fanOut(Cx, _:KoreSymbolId, Vs:KorePatterns, Es) => fanOf(Cx, liveEqs(Cx, Vs, Es))
  rule fanOf(Cx, Es) => maxInt(1, lawFan(Cx, Es) *Int fanSites(Cx, Es))
  rule lawFan(Cx, Es) => #if lawSymsEqs(cxSy(Cx), cxAt(Cx), false, Es) ==K .Set #then 1 #else 8 #fi
  // The equations that may apply at Vs: those whose arguments the matcher does not find apart
  // from Vs. An argument written as a variable X that the premise binds by a conjunct \in(X, T)
  // (the form kompile writes every function equation in) is read as T: the equation applies only
  // where the argument is in T, so where T is apart from it the equation cannot apply. Another kind
  // of item is kept (it counts one site).
  rule liveEqs(_, _, .List) => .List
  rule liveEqs(Cx, Vs:KorePatterns, ListItem(written(E:EqAx)) Es) => liveEqs(Cx, Vs, ListItem(E) Es)
  rule liveEqs(Cx, Vs:KorePatterns, ListItem(eqn(I, F, Ts:KorePatterns, P:KorePattern, Q:KorePattern, As)) Es)
    => #if argsApart(cxFa(Cx), inArgs(Ts, conjOf(P)), Vs) #then .List #else ListItem(eqn(I, F, Ts, P, Q, As)) #fi liveEqs(Cx, Vs, Es)
  rule inArgs(.KorePatterns, _) => .KorePatterns
  rule inArgs(`kore'Patterns`(T:KorePattern, Ts:KorePatterns), Cs) => `kore'Patterns`(inBound(T, Cs), inArgs(Ts, Cs))
  rule inBound(`kore'ElemVar`(X:KoreId, S:KoreSort), ListItem(\in { _:KoreSort , _:KoreSort } ( `kore'ElemVar`(X, S) , T:KorePattern )) _) => T
  rule inBound(P:KorePattern, .List) => P
  rule inBound(P:KorePattern, ListItem(_) Cs) => inBound(P, Cs) [owise]
  rule liveEqs(Cx, Vs:KorePatterns, ListItem(E) Es) => ListItem(E) liveEqs(Cx, Vs, Es) [owise]
  rule fanSites(_, .List) => 0
  rule fanSites(Cx, ListItem(E) Es) => eqSites(Cx, E) +Int fanSites(Cx, Es)
  rule eqSites(Cx, eqn(_, _, _, P:KorePattern, Q:KorePattern, _)) => shareSites(Cx, P) +Int shareSites(Cx, Q)
  rule eqSites(_, _) => 1 [owise]
  // The sites a frame's share is divided among: the push sites whose head is no leaf. A leaf head
  // (leafHead) has no equation or equality whose premise or right side holds a push site, so a
  // frame of it pushes no frame below it: it spends its own weight and nothing more.
  rule shareSites(Cx, `kore'App`(F:KoreSymbolId, Ss:KoreSorts, Ps:KorePatterns))
    => #if pushHead(Cx, F) andThenBool notBool leafHead(Cx, F) #then 1 #else 0 #fi +Int shareSitesAll(Cx, subPatterns(`kore'App`(F, Ss, Ps)))
  rule shareSites(Cx, P:KorePattern) => shareSitesAll(Cx, subPatterns(P)) [owise]
  rule shareSitesAll(_, .List) => 0
  rule shareSitesAll(Cx, ListItem(P:KorePattern) L) => shareSites(Cx, P) +Int shareSitesAll(Cx, L)
  rule shareSitesAll(Cx, ListItem(_) L) => shareSitesAll(Cx, L) [owise]
  // Read sentence by sentence, ending at the first that holds a push site (andThenBool over total
  // tests), so a head with a recursive first equation costs one sentence's walk.
  rule leafHead(Cx, F:KoreSymbolId) => leafAll(Cx, cxEqs(Cx, F) cxEqualities(Cx, F))
  rule leafAll(_, .List) => true
  rule leafAll(Cx, ListItem(written(E:EqAx)) Es) => leafAll(Cx, ListItem(E) Es)
  rule leafAll(Cx, ListItem(eqn(_, _, _, P:KorePattern, Q:KorePattern, _)) Es)
    => pushSites(Cx, P) ==Int 0 andThenBool pushSites(Cx, Q) ==Int 0 andThenBool leafAll(Cx, Es)
  rule leafAll(_, ListItem(_) _) => false [owise]   // an equality, or another item: no leaf
  rule pushSites(Cx, `kore'App`(F:KoreSymbolId, Ss:KoreSorts, Ps:KorePatterns))
    => #if pushHead(Cx, F) #then 1 #else 0 #fi +Int pushSitesAll(Cx, subPatterns(`kore'App`(F, Ss, Ps)))
  rule pushSites(Cx, P:KorePattern) => pushSitesAll(Cx, subPatterns(P)) [owise]
  rule pushSitesAll(_, .List) => 0
  rule pushSitesAll(Cx, ListItem(P:KorePattern) L) => pushSites(Cx, P) +Int pushSitesAll(Cx, L)
  rule pushSitesAll(Cx, ListItem(_) L) => pushSitesAll(Cx, L) [owise]
  rule pushHead(Cx, F:KoreSymbolId) => fnSym(cxSy(Cx), cxAt(Cx), F) orBool cxEqualities(Cx, F) =/=K .List
  // The rules a visit tries (cost only; review r19 blind round 3, B3S-01). A visit's verdicts are one
  // item a rule, in the rules' order (results, residResults), and before this index every visit
  // matched every rule, so a run of v visits over n rules made v * n matches: a chain of n ground
  // rules k(i) => k(i+1) cost n^2 matches and reached the poll bound at n = 34. The visit now reads
  // the verdicts of a sublist of the rules (ixCands): every rule but those whose verdict at the state
  // is apart, by a test made once a run per rule (ruleIndexOf) and, at the visit, one lookup. Rs
  // itself is passed on unchanged (judging, the splits, the budget, searchCapOf, read it whole).
  //
  // Which rules the index leaves out. A rule rl(I, L, R) is keyed ixKey(ixGroup(F, Ss, S), N) where
  // its left side's term (lhsTerm(L), what results matches) is F{Ss}(\dv{S}(A), P2, .., Pn), the
  // literal A is the integer N (litOf, read by its decoded text, so "07" and "\x37" key as 7), and
  // ixApartBy holds of the term. At a state T = F{Ss}(\dv{S}(B), T2, .., Tn) with B the integer M,
  // a rule of the group (F, Ss, S) is left out where N =/= M. Its verdict there is apart, as the
  // matcher computes it (section 4), whatever P2..Pn and T2..Tn are:
  //   - the match rules that read two applications of one head before the same-head rule do not
  //     apply or answer apart: groundApart's (apart); the singleton carrier's (an injection head:
  //     ixApartBy asks notBool injSym); the left image's (its first argument would be T itself, an
  //     application, where L's is a \dv); the comm meet's (no comm attribute, no written comm law);
  //     the idem and unit-law patterns' (they read two heads); forcedeq-meet's (forcedEq pairs hold
  //     terms of the forced closure, which holds applications of plain symbols only: fcPlain refuses a
  //     \dv, the pigeonhole and no-junk seeds are constants, fcAddSub adds applications only, so no
  //     pair holds L or a \dv); the collection rules' (collPat and collValueSA false of L; a list
  //     count apart answers apart); the buffer, range map and choice rules' (F has no hook, and each
  //     reads a hooked head); t764's (t764Arr false of L both ways). The unit test unitOpen is false
  //     of L, so the same-head rule applies;
  //   - at the first arguments, two \dv of the one sort S: none of the rules above applies to two \dv
  //     (each reads an application, a hooked head, or a forced pair, which holds none), so matchOther
  //     and dvMatch read them: sameDv is false (every litOf reads the text only through its decoded
  //     string, so two equal decoded strings give one literal, and N =/= M), and dvMatchBy reads two
  //     dvLitInt by litMatch, no Why and no width, apart;
  //   - the same-head rule: the first argument apart sets the accumulator's apart flag (addMatch), in
  //     every alternative a later collection argument may add (addEach, addAll keep it), so argsDone
  //     answers apartBelow(oneWayBelow(..), W): oneWayAt of F at Ss where no variable met twice
  //     conflicts, else oneWayIn of L, both noWhy by ixApartBy, so apart whatever W; sameHead keeps
  //     apart; commOther changes only a verdict at a head commEquated reads, which ixApartBy refuses.
  // Then the rule's item is res(I, apart, R): ccMatch, stepMeet, residMatch and stepBind change
  // only an undecided or matched verdict, and resOf and reqRes give res(I, apart, R) at apart. The
  // index reads Fa as the visit's match does: ixFor keeps an index only where the visit's facts,
  // cxFa(Cx), are those it was built from, and builds it again elsewhere.
  //
  // Why leaving the item out changes nothing. Every reader of a visit's verdict list passes over
  // res(_, apart, _): leastMatched, leastPend, settledBelow, judgeAt (keeps it unjudged), relevantWhy,
  // reqStopsAt, openVerdicts, openNum, stepEv, rhsAt, heldStopRes (skips it), dropAt (drops it by
  // number, as any item of that number), ngPend, ngSuccs, and ngSplit through these. Each answers on
  // matched, undecided, pend and resStop items only, which the index never leaves out, and ixMerge
  // keeps the order of those left in (both of its lists are in the rules' order, by place). So the
  // judgement, its least number, the successors and their order are those of the whole list: the
  // answers are unchanged, and so are the matching rules, priority and owise (each rule's number
  // rides in its item).
  //
  // Not keyed (always tried): a rule whose term is not F(\dv, ..), whose literal is no Int or is
  // spelled in more than ixLitMax() characters, or where ixApartBy fails. A state whose first
  // argument is no Int \dv, is spelled past ixLitMax(), or whose group no rule is keyed in, tries
  // every rule. The index is built for the very rules and facts a visit reads (ixFor: a run's first
  // visit, or a visit under other rules or facts, builds it again), at O(rules x groups); a visit's
  // lookup is O(rules tried). A run of one visit pays the index without using it (about one match of
  // each rule; more at a collection's left side, where collPat and t764Arr are read: controls
  // c12513 and c12514, about 73,000 polls); building it at a run's second visit instead was measured
  // over FLOW and cost as much in total, the runs of two or three visits paying a whole visit more. Checked, as evidence beside the argument,
  // by a scratch build that at every visit compared the two lists, apart items dropped from both:
  // no difference over FLOW, LEGACY-FLOW and the review's probes.
  rule <k> visitQueue(Cx, Rs, Sg, ListItem(T:KorePattern) Q, Seen, Fs, FL)
        => visitIx(ixFor(Ix, Cx, Rs), true, Cx, Rs, Sg, T, Q, Seen, Fs, FL) ... </k>
       <ruleIndex> Ix </ruleIndex>
    requires notBool pCond in_keys(Sg)   // a run with no conditioned state (section 5b)
     andBool freeVars(T, .Set) ==K .Set  // a ground state; a state with a free variable is section 4b's (ngJudged)
  rule <k> visitIx(Ix:RuleIx, true, Cx, Rs, Sg, T:KorePattern, Q, Seen, Fs, FL)
        => judging(Cx, Rs, Sg, T, judgeReqs(Cx, Sg, residResults(Cx, Sg, ixCands(Ix, Rs, cxAt(Cx), T), T)), Q, Seen, Fs, FL) ... </k>
       <ruleIndex> _ => Ix </ruleIndex>
  // A state with a free variable (the start, or a successor that holds the start's variables,
  // section 4b): stepped only where its step is the same at every valuation, and every successor
  // read as the start is (ngSteps); else unsupported:nonground, the ticket of an end kore.k does not
  // build yet (section 4b). The index reads it as a ground state: a left out rule's first argument
  // is apart from the state's \dv, whatever the other arguments hold (a variable among them is
  // section 4b's undecided, which the apart flag outweighs, argsDone).
  rule <k> visitQueue(Cx, Rs, Sg, ListItem(T:KorePattern) Q, Seen, Fs, FL)
        => visitIx(ixFor(Ix, Cx, Rs), false, Cx, Rs, Sg, T, Q, Seen, Fs, FL) ... </k>
       <ruleIndex> Ix </ruleIndex>
    requires notBool pCond in_keys(Sg) andBool freeVars(T, .Set) =/=K .Set
  rule <k> visitIx(Ix:RuleIx, false, Cx, Rs, Sg, T:KorePattern, Q, Seen, Fs, FL)
        => ngJudged(Cx, Rs, Sg, T, results(Cx, Sg, ixCands(Ix, Rs, cxAt(Cx), T), T), Q, Seen, Fs, FL) ... </k>
       <ruleIndex> _ => Ix </ruleIndex>

  // The index (above). ruleIndexOf keys each rule once (ixKeyed: its place and key), and gives each
  // group its base (the rules not keyed in it, in order) and its keyed rules by value (in order).
  // The index is kept only for the rules and the facts it was read from (one ==K each a visit), so a
  // visit under other rules or other facts builds its own. The facts are compared without At's
  // evalShareKey entry (ixFacts), which cxShared rewrites at every visit with evaluations and which
  // no test of the index reads (ixApartBy reads hooks, attributes, Di's comm entries, the unit,
  // collection and t764 tests and the one-way facts, none of them that key).
  rule ixFor(ruleIx(Rs0, Fa0, G), Cx, Rs) => ruleIx(Rs0, Fa0, G) requires Rs0 ==K Rs andBool Fa0 ==K ixFacts(cxFa(Cx))
  rule ixFor(_, Cx, Rs) => ruleIndexOf(Cx, Rs) [owise]
  rule ixFacts(facts(Fu, Di, In, At, Sy)) => facts(Fu, Di, In, removeAll(At, SetItem(evalShareKey)), Sy)
  rule ixFacts(Fa) => Fa [owise]
  rule ruleIndexOf(Cx, Rs) => ruleIndexBy(Rs, ixFacts(cxFa(Cx)), ixKeyed(Cx, Rs, 0))
  rule ruleIndexBy(Rs, Fa, Ks) => ruleIx(Rs, Fa, ixGroups(ixGroupsIn(Ks, .List), Ks))
  rule ixKeyed(_, .List, _) => .List
  rule ixKeyed(Cx, ListItem(X) Rs, P) => ListItem(ixk(P, X, ixKeyOf(Cx, X))) ixKeyed(Cx, Rs, P +Int 1)
  rule ixKeyOf(Cx, rl(_, L:KorePattern, _)) => ixKeyAt(cxFa(Cx), lhsTerm(L))
  rule ixKeyOf(_, _) => noIxKey [owise]
  rule ixKeyAt(facts(Fu, Di, In, At, Sy), `kore'App`(F:KoreSymbolId, Ss:KoreSorts, `kore'Patterns`(\dv { S:KoreSort } ( A:KoreString ), Ps:KorePatterns)))
    => ixValKey(ixGroup(F, Ss, S), litOf(At, S, A))
    requires lengthString(kstring(A)) <=Int ixLitMax()
     andThenBool ixApartBy(facts(Fu, Di, In, At, Sy), `kore'App`(F, Ss, `kore'Patterns`(\dv { S } ( A ), Ps)))
  // A literal is read (litOf) at a cost per character: a spelling past ixLitMax() characters is
  // not keyed (its rule is tried at every visit, as before the index), and a state's literal past it
  // is not looked up (the visit tries every rule). Cost only.
  rule ixLitMax() => 32
  rule ixKeyAt(_, _) => noIxKey [owise]
  rule ixValKey(G, dvLitInt(N:Int)) => ixKey(G, N)
  rule ixValKey(_, _) => noIxKey [owise]
  // The tests the argument above reads at F and the left side's term (each in the order of the
  // argument; andThenBool, so a failing test ends them).
  rule ixApartBy(facts(Fu, Di, In, At, Sy), `kore'App`(F:KoreSymbolId, Ss:KoreSorts, Ps:KorePatterns))
    => hookOf(At, F) ==String ""
       andThenBool notBool injSym(Sy, At, F)
       andThenBool notBool lawAttr(At, F, #token("comm", "KoreId"))
       andThenBool notBool writtenComm(F) in Di
       andThenBool notBool commEquated(facts(Fu, Di, In, At, Sy), F)
       andThenBool notBool unitOpen(facts(Fu, Di, In, At, Sy), `kore'App`(F, Ss, Ps))
       andThenBool notBool collPat(facts(Fu, Di, In, At, Sy), `kore'App`(F, Ss, Ps))
       andThenBool notBool collValueSA(Sy, At, `kore'App`(F, Ss, Ps))
       andThenBool notBool t764Arr(facts(Fu, Di, In, At, Sy), `kore'App`(F, Ss, Ps), true)
       andThenBool notBool t764Arr(facts(Fu, Di, In, At, Sy), `kore'App`(F, Ss, Ps), false)
       andThenBool oneWayAt(facts(Fu, Di, In, At, Sy), F, Ss) ==K noWhy
       andThenBool oneWayIn(facts(Fu, Di, In, At, Sy), `kore'App`(F, Ss, Ps)) ==K noWhy
  rule ixApartBy(_, _) => false [owise]
  rule ixGroupsIn(.List, Gs) => Gs
  rule ixGroupsIn(ListItem(ixk(_, _, ixKey(G, _))) Ks, Gs) => ixGroupsIn(Ks, #if listHas(Gs, G) #then Gs #else Gs ListItem(G) #fi)
  rule ixGroupsIn(ListItem(_) Ks, Gs) => ixGroupsIn(Ks, Gs) [owise]
  rule ixGroups(.List, _) => .Map
  rule ixGroups(ListItem(G) Gs, Ks) => ixGroups(Gs, Ks) [ G <- ixGrp(ixBase(G, Ks), ixVals(G, Ks, .Map)) ]
  rule ixGroups(ListItem(_) Gs, Ks) => ixGroups(Gs, Ks) [owise]
  rule ixBase(_, .List) => .List
  rule ixBase(G, ListItem(ixk(_, _, ixKey(G, _))) Ks) => ixBase(G, Ks)
  rule ixBase(G, ListItem(ixk(P, X, _)) Ks) => ListItem(ixr(P, X)) ixBase(G, Ks) [owise]
  rule ixVals(_, .List, M) => M
  rule ixVals(G, ListItem(ixk(P, X, ixKey(G, N))) Ks, M) => ixVals(G, Ks, M [ N <- listOr(M [ N ] orDefault .List, .List) ListItem(ixr(P, X)) ])
  rule ixVals(G, ListItem(_) Ks, M) => ixVals(G, Ks, M) [owise]
  // A visit's rules: the group's base and its keyed rules at the state's value, merged by place.
  rule ixCands(ruleIx(Rs0, _, G), Rs, At, T:KorePattern) => ixPick(G, Rs, ixStateGroup(T), At, T) requires Rs0 ==K Rs
  rule ixCands(_, Rs, _, _) => Rs [owise]
  rule ixStateGroup(`kore'App`(F:KoreSymbolId, Ss:KoreSorts, `kore'Patterns`(\dv { S:KoreSort } ( _:KoreString ), _:KorePatterns))) => ixGroup(F, Ss, S)
  rule ixStateGroup(_) => noIxKey [owise]
  rule ixPick(G, Rs, Gk, At, `kore'App`(_:KoreSymbolId, _:KoreSorts, `kore'Patterns`(\dv { S:KoreSort } ( B:KoreString ), _:KorePatterns)))
    => ixPickAt(G [ Gk ] orDefault noIxKey, Rs, litOf(At, S, B))
    requires Gk in_keys(G) andThenBool lengthString(kstring(B)) <=Int ixLitMax()
  rule ixPick(_, Rs, _, _, _) => Rs [owise]
  rule ixPickAt(ixGrp(Base, Vs), _, dvLitInt(N:Int)) => ixMerge(Base, listOr(Vs:Map [ N ] orDefault .List, .List))
  rule ixPickAt(_, Rs, _) => Rs [owise]
  rule ixMerge(.List, L) => ixStrip(L)
  rule ixMerge(ListItem(I) L, .List) => ixStrip(ListItem(I) L)
  rule ixMerge(ListItem(ixr(P, X)) A, ListItem(ixr(Q, Y)) B) => ListItem(X) ixMerge(A, ListItem(ixr(Q, Y)) B) requires P <Int Q
  rule ixMerge(ListItem(ixr(P, X)) A, ListItem(ixr(Q, Y)) B) => ListItem(Y) ixMerge(ListItem(ixr(P, X)) A, B) requires Q <Int P
  rule ixMerge(A, B) => ixStrip(A) ixStrip(B) [owise]   // not reached: the places are distinct Ints; no rule is dropped
  rule ixStrip(.List) => .List
  rule ixStrip(ListItem(ixr(_, X)) L) => ListItem(X) ixStrip(L)
  rule ixStrip(ListItem(X) L) => ListItem(X) ixStrip(L) [owise]   // not reached: every item is an ixr; none is dropped
  rule <k> ngJudged(Cx, Rs, Sg, T:KorePattern, Res, Q, Seen, Fs, FL) => judged(Cx, Rs, Sg, T, Res, leastBound(Res), Q, Seen, Fs, FL) ... </k>
       <symbols> Sy </symbols> <attrs> At </attrs> <start> P:KorePattern </start>
    requires ngSteps(Sy, At, freeVars(P, .Set), Res, leastBound(Res))
  // Else the split of section 4b's [ng-split-verdict-varies] where it is taken (ngSplit), the run
  // going on under W1's cut and W2's predicate as at a ground state (rule [t423-condnf-split]); where
  // it is not, the ticket (undecidedAt(noSplit, ..), rule [t423-condnf-ticket]).
  rule <k> ngJudged(Cx, Rs, Sg, T:KorePattern, Res, Q, Seen, Fs, FL)
        => undecidedAt(ngSplit(Cx, Sg, Rs, T, Res, leastBound(Res)), unsupported(ticketNonGround()), Cx, Rs, Sg, T, Q, Seen, Fs, FL) ... </k>
       <symbols> Sy </symbols> <attrs> At </attrs> <start> P:KorePattern </start>
    requires notBool ngSteps(Sy, At, freeVars(P, .Set), Res, leastBound(Res))
  // The verdicts, the requires judged as far as a number bears (judgeReqs, above), once; then the
  // least number they bound (leastBound).
  rule <k> judging(Cx, Rs, Sg, T:KorePattern, Res, Q, Seen, Fs, FL) => judged(Cx, Rs, Sg, T, Res, leastBound(Res), Q, Seen, Fs, FL) ... </k>

  // The verdicts at a residual the readings mark as defined (residual, section 7; resDefined(Ls),
  // made where the classes of kk:t409-priority-not-numeral's number disagree, rule
  // [t409-unstated-ends]): in each model the residual T denotes one of the values Ls, the value of
  // the class that model interprets. So a left side apart from every value of Ls has no element of
  // T in any model, and is apart from T; where the match against T is undecided and not every
  // value of Ls is apart, the verdict stays undecided, the gap (the end would be conditioned on
  // which value T is). Only a configuration that is itself the residual is read so: a residual
  // inside a configuration's argument is the matcher's gap as before. A residual of unknown
  // definedness ([t13-rest]) is read by its head as before.
  // A rule's requires is judged after residMatch, at the valuation of the term part's match, and
  // only where its number bears (reqRes, judgeReqs).
  rule residResults(Cx, Sg, Rs, T:KorePattern) => residResultsBy(Cx, Sg, Sg[pResid(T)] orDefault resUnknown, Rs, T)
    requires pResid(T) in_keys(Sg)
  rule residResults(Cx, Sg, Rs, T:KorePattern) => results(Cx, Sg, Rs, T) [owise]
  rule residResultsBy(_, _, _, .List, _) => .List
  rule residResultsBy(Cx, Sg, D, ListItem(rl(I, L:KorePattern, R:KorePattern)) Rs, T:KorePattern)
    => resOf(I, lhsReq(L), stepBind(cxFa(Cx), L, R, residMatch(cxFa(Cx), lhsTerm(L), D, match(cxFa(Cx), lhsTerm(L), T))), R) residResultsBy(Cx, Sg, D, Rs, T)
  rule residResultsBy(Cx, Sg, D, ListItem(_) Rs, T:KorePattern) => residResultsBy(Cx, Sg, D, Rs, T) [owise]
  rule residMatch(Fa, L:KorePattern, resDefined(Ls), undecided(A:Answer)) => residApart(apartAll(Fa, L, Ls), undecided(A))
    requires Ls =/=K .List
  rule residMatch(_, _, _, M) => M [owise]
  rule residApart(true, _) => apart
  rule residApart(false, M) => M
  rule apartAll(_, _, .List) => true
  rule apartAll(Fa, L:KorePattern, ListItem(V:KorePattern) Ls) => match(Fa, L, V) ==K apart andBool apartAll(Fa, L, Ls)
  rule apartAll(_, _, _) => false [owise]

  // An undecided verdict where its number bears: the run ends with its answer, unless section 5b
  // splits on it (the one such verdict, or each of several a ground left side split on: splitOnly,
  // undecidedAt): then the end is conditioned (CONDNF).
  rule <k> judged(Cx, Rs, Sg, T:KorePattern, Res, Lo, Q, Seen, Fs, FL)
        => undecidedAt(injEnd(splitOnly(openVerdicts(Res, Lo), splitCount(Cx, Sg, Rs, T, Lo), splitAt(Cx, Sg, Rs, T, Lo), reqSplitAt(Cx, Sg, Rs, openNum(Res, Lo), T)),
                              whyAnswer(relevantWhy(Res, Lo)), Cx, Rs, Sg, T),
                       whyAnswer(relevantWhy(Res, Lo)), Cx, Rs, Sg, T, Q, Seen, Fs, FL) ... </k>
    requires relevantWhy(Res, Lo) =/=K noWhy andBool reqStopsAt(Res,Lo) ==K vals(.List)
  rule <k> judged(Cx, Rs, Sg, T:KorePattern, Res, noLeast, Q, Seen, Fs, FL) => explore(Cx, Rs, Sg, Q, Seen, Fs SetItem(T), FL ListItem(T)) ... </k>
    requires relevantWhy(Res, noLeast) ==K noWhy andBool reqStopsAt(Res,noLeast) ==K vals(.List) andBool notBool pCond in_keys(Sg)
  // In a level past the budget (its part is -1, section 5), a rule that applies at the state ends the
  // run at the ticket before its right side is built: the state may have a successor, and the
  // search does not grow past the budget (a right side with no value, stepEmpty or stepDead, would
  // have made none; the ticket claims nothing there either).
  rule <k> judged(Cx, Rs, Sg, T:KorePattern, Res, least(I), Q, Seen, Fs, FL)
        => #if Pt <Int 0
           #then ended(stopEnd(unsupported(ticketSearchBound())))
           #else stepAt(Cx, Rs, Sg, T, Res, I, stepEv(cxUnder(Cx, Sg), Sg, Res, I), Q, Seen, Fs, FL) #fi ... </k>
       <searchPortion> Pt </searchPortion>
    requires relevantWhy(Res, least(I)) ==K noWhy andBool reqStopsAt(Res,least(I)) ==K vals(.List)
  // A requires whose answer is no value where its rule's number bears (resStop, reqStopsAt): with the
  // undecided verdicts' answers, combined by worseEv. A parameter to fork on forks there, T explored
  // again under each reading, as a right side's does at stepAt; any other answer ends the run.
  rule <k> judged(Cx, Rs, Sg, T:KorePattern, Res, Lo, Q, Seen, Fs, FL)
        => reqStopped(worseEv(reqStopsAt(Res,Lo), whyEv(relevantWhy(Res, Lo))), explore(Cx, Rs, Sg, ListItem(T) Q, Seen, Fs, FL)) ... </k>
    requires reqStopsAt(Res,Lo) =/=K vals(.List)
  rule <k> reqStopped(evNeeds(Pm, Rds), St) => fork(Pm, Rds, St) ... </k>
  rule <k> reqStopped(E, K) => ended(endOfEv(reqBranchEv(E, K))) ... </k> requires notBool isNeeds(E) andBool notBool reqNoModel(E, K)
  // A requires whose answer is a no model at a state under conditions: the branch is closed, as at
  // [t836-branch-no-model-dropped] (below), and the states queued run on; an undetermined or
  // unwritable answer there is the branch's, a ticket (reqBranchEv, branchEv).
  rule [t836-branch-req-no-model-dropped]: <k> reqStopped(E, explore(Cx, Rs, Sg, ListItem(_) Q, Seen, Fs, FL))
        => explore(Cx, Rs, Sg [ pNoModelDropped <- true ], Q, Seen, Fs, FL) ... </k>
    requires condNoModel(Sg, E)

  rule <k> stepAt(Cx, Rs, Sg, T:KorePattern, _, _, succs(Us), Q, Seen, Fs, FL) => stepped(Cx, Rs, Sg, T, Us, Q, Seen, Fs, FL) ... </k>
    requires rhsSplitOf(Cx, Sg, T, Us) ==K noRhsSplit
  // A successor whose value rests on a residual of unknown definedness the state does not hold,
  // under t03's undefined-rhs-does-not-block (rule [t03-rhs-undefined-split], section 5b).
  rule <k> stepAt(Cx, Rs, Sg, T:KorePattern, Res, I, succs(Us), Q, Seen, Fs, FL)
        => rhsUndefAt(rhsSplitOf(Cx, Sg, T, Us), Cx, Rs, Sg, T, Res, I, Q, Seen, Fs, FL) ... </k>
    requires rhsSplitOf(Cx, Sg, T, Us) =/=K noRhsSplit
  rule <k> stepAt(Cx, Rs, Sg, T:KorePattern, Res, I, stepStop(E), Q, Seen, Fs, FL)
        => heldStopped(heldStopEnd(Cx, Rs, Sg, T, Res, I, E, Q, Seen, Fs, St, AR),   // lane HELDDV (below)
             fixedStop(Cx, Rs, Sg, T, rhsAt(Res, I), E, Q, Seen, Fs,   // a8's merge: BURN-EQ's fixedStop around round 9's stoppedStep (T423-01)
               stoppedStep(Cx, Rs, Sg, T, rhsAt(Res, I), stateStop(Cx, Rs, rhsAt(Res, I), srcStop(srcShown(Cx, Sg, T), E)), Q, Seen, Fs, FL))) ... </k>
       <searchFronted> _ => stopFront(Sg, T, rhsAt(Res, I)) </searchFronted>   // stoppedStep's successor, at the queue's front, is as deep as T: stateStop keeps its unwritable end only where finalTops holds (no rule applies at it), so it makes no successor and no chain of them grows uncharged
       <stated> St </stated> <rules> AR </rules>
    requires notBool isNeeds(E) andBool E =/=K evStop(silentAnswer()) andBool notBool condNoModel(Sg, E)
  // A held \dv beside an unwritable argument (lane HELDDV; owed miss (8) of the OWED-MISS LEDGER,
  // OWEDDIAG-1, a8's ruling: the unwritable argument is counted as one element, and section 5a's
  // tests decide). The step's right side R = F(P1, .., Pn) stops where an argument Pi's value is
  // unwritable and a sibling is a held \dv: K224B keeps an unwritable argument at a holding head only
  // where each sibling is one element in every model (keptArgs, sibHolds, section 7), and a held \dv
  // (kk:t405-hook-attribute (11): no literal, no sentence) may denote none, one or several elements,
  // so the evaluation answers the writer's unwritten ticket (readStop). The end is t423 (7)'s
  // undetermined where these hold, read from R itself, not from the ticket:
  //   (1) as at heldDvEnd: the run so far is one line (no state queued, no final, no condition), T
  //       is ground, its facts hold and it holds no residual of unknown definedness (srcShown's
  //       test), one rule applies at T and every other rule's verdict at T is apart (heldStopRes),
  //       and nothing but the rewrite axioms speaks of the transitions (stepsByRules);
  //   (2) F keeps its arguments (keepsStop: its application is one element holding its arguments'
  //       values in every model, and no sentence equates it with another term) and is injective one
  //       way (oneWayWhy); each argument holding no held \dv is one element in every model by
  //       sibHolds (a value whose walk finds no missing fact, or an unwritable end, which
  //       unwrAt answers only where the value is one element in every model, kk:t356-list-off-range
  //       [ruling.kore] (1) at LIST.make and LIST.range); each argument holding one passes
  //       section 5a's walk (heldWhy: its only missing facts are the held \dvs' one values);
  //   (3) every held \dv of R occurs in no stated sentence (St) and in no left side of a rule of the
  //       step's sort (Rs) (heldFree); a rewrite axiom of another sort is not read, and the pair
  //       below needs none: it takes every rule's transitions again;
  //   (4) F is apart from the head of every rule's left side (noRuleAt), so no rule applies at any
  //       element R denotes: each is final (kk:t06-final-configuration);
  //   (5) for witnesses w0 and wi of the held \dvs' sorts (heldWits, section 5a), each argument
  //       holding a held \dv evaluates, with every held \dv at wj (heldSub), to one value of known
  //       one-valuedness at j = 0 and at j = i, and at least one such argument's two values are
  //       apart (the matcher's verdict).
  // The pair (HOOKSENT (b): both models satisfy every sentence of the text). Take any model M of the
  // text. By (3) no stated sentence writes a held \dv (a rewrite axiom may), and a held \dv has
  // no literal sentence, so M with each held \dv's denotation replaced by a set holding w0 and wi
  // satisfies every sentence M does that holds no \next, \rewrites or \mu; by (1) those are all the
  // sentences but the rewrite axioms. R then denotes, among others, u0 = F(.., P[w0], ..) and
  // ui = F(.., P[wi], ..), each one element by (2) and (5) (the unwritable arguments the same element
  // ε in both, holding no held \dv), and apart by F's injectivity at the argument (5) found apart.
  // M's own transitions need not satisfy the rewrite axioms once the held \dvs are replaced: a rule
  // whose side writes a held \dv denotes another set there, and its successor may need to be
  // chosen again. The pair still exists. Take as transitions every rule instance, in the model with the
  // held \dvs replaced: each element a rule's left side denotes at a valuation, restricted by its
  // priority guard and \ceil of its right side (kk:t02-step-successors [ruling.kore] (1), (3)), steps
  // to each element its right side denotes at that valuation. Each restricted axiom then holds (its
  // right side has an element wherever its restricted left side has one), and so does the closure
  // (t02 [ruling.kore] (2): every step is an instance). Then let M0 restrict T's element's
  // transitions to u0 alone and Mi to ui alone: each still satisfies the rule T => R (u0 and ui lie
  // in R's set, one successor of T's element) and the closure, and every other rewrite axiom, since
  // T's element is in no other rule's left side (1), so no other axiom asks a successor of it. By (4)
  // u0 and ui are final, so the finals from T are {u0} and {ui}, while every pattern
  // without \next, \rewrites or \mu denotes one set in both: kk:t423-unstated-fact-conditional-end (7)'s
  // pair, under each reading of kk:t03-applied-rule-blocks (which bears only where a held \dv is
  // empty), so no list is the end: undetermined (as at native/controls/c30-h0-int-not-literal).
  // Anywhere a test fails, the writer's ticket stands. Control c10450 (go => r(mk(0, k(0)), D)).
  // Read at stepAt's stop (above), before fixedStop: each test is asked only where the ones before it
  // hold (andThenBool), the ticket's string first, so no other stop pays for it. Only the list
  // writer's ticket is read: (2)'s one element for an unwritable argument is argued at LIST.make and
  // LIST.range alone, and no control reaches a set or map writer's ticket beside a held \dv.
  rule [unwritable-sibling-held-dv-undetermined]: heldStopped(true, _) => ended(stopEnd(undetermined(heldEntry())))
  rule heldStopped(false, K:KItem) => K
  rule heldStopEnd(Cx, Rs, Sg, T:KorePattern, Res, I, evStop(unsupported(U:String)), Q, Seen, Fs, St, AR)
    => U ==String ticketListUnwritten()
       andThenBool (Q ==K .List andBool Fs ==K .Set andBool Seen ==K SetItem(T) andBool notBool pCond in_keys(Sg))
       andThenBool freeVars(T, .Set) ==K .Set andThenBool heldStopRes(Res, 0)
       andThenBool srcShown(Cx, Sg, T) andThenBool stepsByRules(St, AR)
       andThenBool heldStopOne(Cx, Rs, Sg, rhsAt(Res, I), St)
  rule heldStopEnd(_, _, _, _, _, _, _, _, _, _, _, _) => false [owise]
  // One verdict matched, every other apart.
  rule heldStopRes(.List, N) => N ==Int 1
  rule heldStopRes(ListItem(res(_, apart, _)) L, N) => heldStopRes(L, N)
  rule heldStopRes(ListItem(res(_, matched(_), _)) L, N) => heldStopRes(L, N +Int 1)
  rule heldStopRes(_, _) => false [owise]
  rule heldStopOne(Cx, Rs, Sg, ListItem(`kore'App`(F:KoreSymbolId, .KoreSorts, Ps:KorePatterns)), St)
    => heldSomeAll(cxAt(Cx), Ps) andThenBool noRuleAt(Cx, Rs, F) andThenBool oneWayWhy(cxFa(Cx), F) ==K noWhy
       andThenBool keepsStop(Cx, F) andThenBool heldFree(cxAt(Cx), `kore'App`(F, .KoreSorts, Ps), St, Rs)
       andThenBool heldStopArgs(Cx, Sg, Ps) andThenBool heldStopVaries(Cx, Sg, Ps, 1)
  rule heldStopOne(_, _, _, _, _) => false [owise]
  rule heldStopArgs(_, _, .KorePatterns) => true
  rule heldStopArgs(Cx, Sg, `kore'Patterns`(P:KorePattern, Ps:KorePatterns))
    => #if heldSome(cxAt(Cx), P)
       #then heldWhy(cxFa(Cx), Sg, P) ==K noWhy andBool unknownResids(Sg, P) ==K .List
       #else sibHolds(Cx, Sg, ev(Cx, Sg, .List, .Map, P)) #fi
       andThenBool heldStopArgs(Cx, Sg, Ps)
  // (5) at the witness index I, for I up to 3 (heldVaries' range).
  rule heldStopVaries(Cx, Sg, Ps:KorePatterns, I) => heldStopApart(Cx, Sg, Ps, I, false) orBool heldStopVaries(Cx, Sg, Ps, I +Int 1)
    requires I <Int 4
  rule heldStopVaries(_, _, _, _) => false [owise]
  rule heldStopApart(_, _, .KorePatterns, _, B:Bool) => B
  rule heldStopApart(Cx, Sg, `kore'Patterns`(P:KorePattern, Ps:KorePatterns), I, B:Bool)
    => #if heldSome(cxAt(Cx), P)
       #then heldStopWit(Cx, Sg, ev(Cx, Sg, .List, .Map, heldSub(cxAt(Cx), P, 0)), ev(Cx, Sg, .List, .Map, heldSub(cxAt(Cx), P, I)), Ps, I, B)
       #else heldStopApart(Cx, Sg, Ps, I, B) #fi
  rule heldStopWit(Cx, Sg, vals(ListItem(V0:KorePattern)), vals(ListItem(V:KorePattern)), Ps:KorePatterns, I, B:Bool)
    => heldStopApart(Cx, Sg, Ps, I, B orBool match(cxFa(Cx), V0, V) ==K apart)
    requires valuesIn(cxFa(Cx), V0) ==K noWhy andBool valuesIn(cxFa(Cx), V) ==K noWhy
  rule heldStopWit(_, _, _, _, _, _, _) => false [owise]
  // t02, t06. No other branch, one reached source and one matched
  // closed right side. Written one-value facts suffice even if the
  // equations do not normalize it. Its head must exclude every rule.
  rule fixedStop(Cx, Rs, Sg, T:KorePattern, ListItem(R:KorePattern), evStop(unsupported(U:String)), .List, Seen, .Set, _)
    => ended(singleFinalEnd(R))
    requires U ==String ticketOffForm() andBool Seen ==K SetItem(T) andBool notBool pCond in_keys(Sg)
     andBool appTerm(T, false) andBool srcShown(Cx, Sg, T) andBool appTerm(R, false) andBool fixedTerm(Cx, R)
     andBool fixedFinal(Cx, Rs, R)
  rule fixedFinal(Cx, Rs, `kore'App`(F:KoreSymbolId, .KoreSorts, _:KorePatterns)) => noRuleAt(Cx, Rs, F)
  rule fixedFinal(_, _, _) => false [owise]
  rule fixedStop(_, _, _, _, _, _, _, _, _, Next) => Next [owise]
  // K227. stateStop proves the value final and srcStop proves the
  // source inhabited. With a single closed result the written term names
  // precisely that value on this branch (t503, c6404). Preserve the branch
  // predicate and finish the other branches before reporting any finals.
  // As on an ordinary step, carry a cut on T as a predicate about T
  // before changing the state (SCHEMA 2.3 W1, c8230).
  rule stoppedStep(Cx, Rs, Sg, T:KorePattern, ListItem(R:KorePattern), evStop(unwritable(S, E)), Q, Seen, Fs, FL)
    => explore(Cx, Rs, Sg, ListItem(cst(R, condCarry(condsOf(Sg), T))) Q, Seen, Fs, FL)
    requires branchEv(Sg, evStop(unwritable(S, E))) ==K evStop(silentAnswer()) andBool appTerm(R, false)
  rule stoppedStep(_, _, Sg, _, _, E, _, _, _, _) => ended(endOfEv(branchEv(Sg, E))) [owise]
  // K224: an unwritable end at the start or a right side (stateStop). unwritable(S, E) claims a value
  // of S in the run's end (../SCHEMA.md 2.3; OBLIGATIONS.md T3), so it stands only where the state
  // that holds the value is final: where a rule may still apply to it, the end is that rule's and need
  // not hold the value (r(mk(0, k(0))) with r(X) => a ends at a; control c6263-k224-step-after-make-zero).
  // The state's value is not written, so no rule is matched against it; the state is final where each
  // pattern Ps it is the value of (the start, or the right side of each rule of the number that
  // applied) is an application of a head F whose application is one element holding its arguments'
  // values in every model (keepsStop, section 7, the test evArgsAt keeps an argument's stop by, so
  // that every head from the top down to the writer passed it and each sibling on the way is one
  // element; K224B, DEEPREVIEW V-K224: a constructor alone is no such head, c(X) = a giving a), and
  // the left side of every rewrite rule is an application of another symbol G that a fact of the text
  // states apart from F (apartWhy): then no element of F(..) is an element of any left side, whatever
  // F's arguments are, so no rule applies (kk:t06-final-configuration). Anywhere else the end is the
  // writer's unwritten ticket (readStop), which claims nothing. At the start, where finalTops holds the
  // run takes no step and its end is the start as written, not unwritable (begun's zeroStepHeld, lane
  // K238); stateStop's unwritable end stands at a right side, after a step.
  rule [k224-state-unwritable-final]: stateStop(Cx, Rs, Ps, evStop(unwritable(S, E))) => evStop(unwritable(S, E)) requires finalTops(Cx, Rs, Ps)
  rule [k224-state-unwritable-ticket]: stateStop(Cx, Rs, Ps, evStop(unwritable(S, E))) => readStop(evStop(unwritable(S, E))) requires notBool finalTops(Cx, Rs, Ps)
  rule stateStop(_, _, _, X) => X [owise]
  // ENDKIND (Astra R2B-01, K238-02, UNWR-01): unwritable(S, E) claims the value in Fin of every
  // model (OBLIGATIONS.md T3), so the state T the step leaves must be reached in every model: T one
  // element at each model, its heads' one-value facts held (stepValuesIn noWhy) and no residual of
  // unknown definedness in it (unknownResids), the test heldOne asks of T (section 5a). Where T may
  // denote nothing (e(f()) with f() of unknown definedness; go(D), D a \dv no sentence constrains;
  // a start go(quot(D, 0)) whose divisor leaves no value), a model with no state T has no final, and
  // the end is not unwritable there: the writer's ticket stands (readStop), which claims nothing.
  rule srcShown(Cx, Sg, T:KorePattern) => stepValuesIn(cxFa(Cx), Sg, T) ==K noWhy andBool unknownResids(Sg, T) ==K .List
  rule srcStop(false, evStop(unwritable(S, E))) => readStop(evStop(unwritable(S, E)))
  rule srcStop(_, X) => X [owise]
  rule finalTops(_, _, .List) => true
  rule finalTops(Cx, Rs, ListItem(`kore'App`(F:KoreSymbolId, .KoreSorts, _:KorePatterns)) Ps)
    => keepsStop(Cx, F) andBool noRuleAt(Cx, Rs, F) andBool finalTops(Cx, Rs, Ps)
  rule finalTops(_, _, _) => false [owise]
  rule noRuleAt(_, .List, _) => true
  rule noRuleAt(Cx, ListItem(rl(_, L:KorePattern, _)) Rs, F:KoreSymbolId) => lhsApart(Cx, lhsTerm(L), F) andBool noRuleAt(Cx, Rs, F)
  rule noRuleAt(_, _, _) => false [owise]
  rule lhsApart(Cx, `kore'App`(G:KoreSymbolId, .KoreSorts, _:KorePatterns), F:KoreSymbolId) => F =/=K G andBool apartWhy(cxFa(Cx), F, G) ==K noWhy
  rule lhsApart(_, _, _) => false [owise]
  rule rhsAt(.List, _) => .List
  rule rhsAt(ListItem(res(J, matched(_), R:KorePattern)) Rs, I) => ListItem(R) rhsAt(Rs, I) requires J ==Int I
  rule rhsAt(ListItem(_) Rs, I) => rhsAt(Rs, I) [owise]
  // An end the evaluation reaches at a state under section 5b's conditions (lane RESIDFIX, DEEPREVIEW
  // K227). The state's step is evaluated under its branch's predicates (5b's splits: a left side, a
  // rule's requires, an equation's premise, a \ceil); what that evaluation finds holds of the text
  // together with those predicates, not of the text. Each split is exhaustive (P and \not P), and the
  // predicates of two splits need not be independent: two premises over one unnamed value against
  // two apart literals or constructors exclude each other, so a branch may assume both, and the text
  // with that branch's predicates has no model though the text has one.
  //   - A no model there (evNoModel, evNoModelAt): no model of the text satisfies the branch's
  //     predicates, so no model's run passes through the branch and it adds no final. The branch is
  //     closed, and the run goes on with the states queued, the other branches among them; the end
  //     is the finals of the branches left, each under its own predicates
  //     ([t836-branch-no-model-dropped]). Where no branch left holds a final, the end is the silent
  //     fact's answer (explore's end, above), not no model: that every branch has none is not what
  //     the run shows.
  //   - An undetermined or unwritable answer there (branchEv): it states the branch's models'
  //     finals disagree, or a value of the branch has no symbol to write it; neither is the text's,
  //     so the run ends at the silent fact's answer, a ticket ([t423-branch-fact-ticket];
  //     native/controls/c6404-residfix-branch-unwritable, mutation t423-branch-fact-ticket-unread).
  // At a state under no predicate (condsHeld false: a run with no split, or a state queued before
  // the first) the end is the text's and ends the run, as before. The alternative, the branch's no
  // model taken as the text's, is mutation t836-branch-no-model-ends-run (killed by the controls
  // c6401 and c6403: two premises over unnamed values, both assumed held in one branch, where
  // f's two equations tie; the text has models).
  rule [t836-branch-no-model-dropped]: <k> stepAt(Cx, Rs, Sg, _, _, _, stepStop(E), Q, Seen, Fs, FL)
        => explore(Cx, Rs, Sg [ pNoModelDropped <- true ], Q, Seen, Fs, FL) ... </k>
    requires condNoModel(Sg, E)
  rule condNoModel(Sg, E) => isNoModelEv(E) andBool condsHeld(condsOf(Sg))
  // The invariant the drop rests on (DEEPREVIEW V-K227-FIX): every producer of evNoModel and
  // evNoModelAt is a no-model derivation of the theory together with the state's predicates, never
  // "kore.k cannot tell". Before RESIDFIX the id-less evNoModel ended a run as a ticket and claimed
  // nothing; it now closes a branch and drops that branch's finals, so a producer that answered it
  // for a fact kore.k does not compute would make the drop unsound. Its producers today, each a
  // derivation by reading: agreed(jFails, _, false) (two written equalities at apart values);
  // meetJd(jFails) (an empty member against a non-empty one at one number); emptyTieBy(false)
  // (meetJd's, re-wrapped); twoValues(noWhy, apart) (two applying members at apart one-element
  // values); settled's no value beside a one-value fact (written, t400's default, functional{}() or
  // t465's function and total); and classesAt through evOfEnd(noModelEnd) (every live class ended
  // no model, from the same producers). A new producer must keep the invariant.
  rule isNoModelEv(evNoModel) => true
  rule isNoModelEv(evNoModelAt(_)) => true
  rule isNoModelEv(_) => false [owise]
  rule isBranchFact(evStop(undetermined(_))) => true
  rule isBranchFact(evStop(unwritable(_, _))) => true
  rule isBranchFact(_) => false [owise]
  rule [t423-branch-fact-ticket]: branchEv(Sg, E) => evStop(silentAnswer()) requires isBranchFact(E) andBool condsHeld(condsOf(Sg))
  rule branchEv(_, E) => E [owise]
  rule condsHeld(conds(_, Ps, Ns, _)) => Ps =/=K .List orBool Ns =/=K .List
  rule condsHeld(_) => false [owise]
  rule reqNoModel(E, explore(_, _, Sg, ListItem(_) _, _, _, _)) => condNoModel(Sg, E)
  rule reqNoModel(_, _) => false [owise]
  rule reqBranchEv(E, explore(_, _, Sg, _, _, _, _)) => branchEv(Sg, E)
  rule reqBranchEv(E, _) => E [owise]
  // A right side whose value a collection hook or KEQUAL.ite drops a residual from (keptOf's
  // silentAnswer, section 12): the right side is evaluated once more with the drops marked
  // (pDropMark, dropMark, section 12), and the step goes on under each dropped residual's \ceil
  // where markStepGo holds (rule [t423-cond-end-hook-dropped]); else the right side is evaluated
  // once more under pEqProbe, and the run splits on an equation's premise that the theory leaves
  // undecided (rule [t423-eq-premise-split], section 5b); else silentAnswer, as before.
  rule <k> stepAt(Cx, Rs, Sg, T:KorePattern, Res, I, stepStop(E), Q, Seen, Fs, FL)
        => terminalMake(Cx, Rs, Sg, T, rhsAt(Res, I), Q, Seen, Fs,
             markStepAt(Cx, Rs, Sg, T, stepEv(Cx, Sg [ pDropMark <- true ], Res, I), Res, I, Q, Seen, Fs, FL)) ... </k>
    requires E ==K evStop(silentAnswer())
  // t03 applied-blocks, t02 and t06. One reached source, one closed
  // right side, no pending branch or earlier final. If that side denotes
  // at most one element and its head excludes every rule, it writes Fin
  // even when empty. A second result or an ensures needs the ordinary walk.
  rule terminalMake(Cx, Rs, Sg, T:KorePattern, ListItem(`kore'App`(F:KoreSymbolId, .KoreSorts, `kore'Patterns`(A:KorePattern, .KorePatterns))), .List, Seen, .Set, Next)
    => terminalUnary(Cx, Rs, T, F, A, Next)
    requires Seen ==K SetItem(T) andBool notBool pCond in_keys(Sg)
     andBool (Sg[pBlocks] orDefault blocksDefault()) ==K true andBool srcShown(Cx, Sg, T)
     andBool appTerm(T, false) andBool appTerm(A, false)
  rule terminalMake(_, _, _, _, _, _, _, _, Next) => Next [owise]
  rule terminalUnary(Cx, Rs, _, F:KoreSymbolId, A:KorePattern, Next) => terminalList(Cx, F, A, Next)
    requires oneValueWhy(cxFa(Cx), F) ==K noWhy andBool noRuleAt(Cx, Rs, F)
  // t11, t12, t128. Read the input sort from the declaration, independently of
  // which sibling is listed first. Each element x has a written covering instance
  // whose equation gives bottom (emptyFamily).
  rule terminalUnary(Cx, Rs, T:KorePattern, F:KoreSymbolId, A:KorePattern, Next)
    => #if emptyFamily(Cx, F, cxSy(Cx):Map [ F ] orDefault F)
       #then coveredEnd(pointArgs(Cx, eqsAt(cxEx(Cx), F)), Cx, Rs, T, F, A, Next)
       #else Next #fi [owise]
  // If EVERY competitor's argument denotes one element at each valuation
  // (an element variable, a one-valued constant, or a fixed term), an overlap
  // with {x} is exactly {x}, so a least-numbered written instance at x survives
  // t12 and forces bottom. This fails for a set argument that can meet a
  // smaller sibling elsewhere; that case goes to coveredEnd(false, ...).
  rule pointArgs(_, .List) => true
  rule pointArgs(Cx, ListItem(eqn(_, _, `kore'Patterns`(P:KorePattern, .KorePatterns), _, _, _)) Es)
    => (singleInput(Cx, `kore'Patterns`(P, .KorePatterns)) orElseBool fixedTerm(Cx, P)) andThenBool pointArgs(Cx, Es)
  rule pointArgs(_, _) => false [owise]
  rule coveredEnd(true, _, _, _, _, _, _) => ended(finalsEnd(.Set, .List))
  // c8710. A set can meet two disjoint arguments, so a written cover
  // alone does not survive restriction. For a sole ground T => F(A),
  // terminalMake proves T present and blocked (t03). A is one element
  // and F a function, so the rule reaches exactly F(A), even if empty.
  // A return to T adds nothing. All other results are final (t02, t06).
  // The prepared source and the reached term may write a literal
  // differently. Require the same ground term up to literal value.
  rule coveredEnd(false, Cx,
        ListItem(rl(_, L:KorePattern, `kore'App`(F:KoreSymbolId, .KoreSorts, `kore'Patterns`(A:KorePattern, .KorePatterns)))), T:KorePattern, F, A, _)
    => ended(singleFinalEnd(condAnd(noKey, resultAt(cxSy(Cx), F),
         ListItem(`kore'App`(F, .KoreSorts, `kore'Patterns`(A, .KorePatterns))) ListItem(\not { resultAt(cxSy(Cx), F) } ( T )))))
    requires sameReadTerm(cxAt(Cx), L, T) andBool fnAttr(cxAt(Cx), F) andBool fixedTerm(Cx, A)
  rule coveredEnd(_, _, _, _, _, _, Next) => Next [owise]
  rule emptyFamily(Cx, F:KoreSymbolId, sym(.KoreSortVars, `kore'Sorts`(S:KoreSort, .KoreSorts), _, _))
    => fnSym(cxSy(Cx), cxAt(Cx), F) andThenBool notBool cxUnread(Cx, F) andThenBool cxEqOff(Cx) ==K .Set
       andThenBool allEmptyEq(Cx, eqsAt(cxEx(Cx), F)) andThenBool hasCover(theoryBodies(cxSens(Cx)), S, eqsAt(cxEx(Cx), F))
  rule emptyFamily(_, _, _) => false [owise]
  rule singleInput(_, `kore'Patterns`(_:KoreElemVar, .KorePatterns)) => true
  rule singleInput(Cx, `kore'Patterns`(`kore'App`(G:KoreSymbolId, .KoreSorts, .KorePatterns), .KorePatterns))
    => oneValueAt(cxFa(Cx), G, .KoreSorts) ==K noWhy
  rule singleInput(_, _) => false [owise]
  rule allEmptyEq(_, .List) => true
  rule allEmptyEq(Cx, ListItem(eqn(I, F:KoreSymbolId, Ts:KorePatterns, P:KorePattern, Q:KorePattern, As)) Es)
    => senInTheory(As) andBool rhsNothing(Q) andBool notBool numOpen(eqn(I, F, Ts, P, Q, As))
       andBool notBool isNonExec(eqn(I, F, Ts, P, Q, As)) andBool allEmptyEq(Cx, Es)
  rule allEmptyEq(_, _) => false [owise]
  rule hasCover(ListItem(\or { S:KoreSort } ( Ps:KorePatterns )) St, S, Es)
    => emptyCases(dropBottoms(disjAll(Ps)), Es) orElseBool hasCover(St, S, Es)
  rule hasCover(ListItem(_) St, S:KoreSort, Es) => hasCover(St, S, Es) [owise]
  rule hasCover(.List, _, _) => false
  rule emptyCases(.List, _) => true
  rule emptyCases(ListItem(A:KorePattern) As, Es) => coveredCase(Es, A) andThenBool emptyCases(As, Es)
  rule emptyCases(_, _) => false [owise]
  rule coveredCase(ListItem(eqn(_, _, `kore'Patterns`(V:KoreElemVar, .KorePatterns), P:KorePattern, _, _)) Es, A:KorePattern)
    => coversArm(V, conjNoTop(P), A) orElseBool coveredCase(Es, A)
  rule coveredCase(ListItem(_) Es, A:KorePattern) => coveredCase(Es, A) [owise]
  rule coveredCase(.List, _) => false
  // At a unary image the input of the generator must be free to
  // take the existential witness independently of the argument V.
  rule coversArm(V:KoreElemVar, ListItem(\in { _:KoreSort , _:KoreSort } ( V , A:KorePattern )), A) => true requires appTerm(A, false)
  rule coversArm(V:KoreElemVar, ListItem(\in { _:KoreSort , _:KoreSort } ( V , `kore'App`(G:KoreSymbolId, .KoreSorts, `kore'Patterns`(W:KoreElemVar, .KorePatterns)) )),
         \exists { _:KoreSort } ( B:KoreElemVar , `kore'App`(G, .KoreSorts, `kore'Patterns`(B, .KorePatterns)) )) => V =/=K W
  // EQORD (the sweep after review r17 blind1-step5b): the premise's membership in either operand
  // order. \in{S1, S2}(P, Q) is \ceil{S1, S2}(\and{S1}(P, Q)) (kk:t746-definedness-equality-membership
  // [ruling] (1)) and \and is commutative, so \in(A, V) and \in(V, A) denote one set at every
  // valuation: the equation holds where V is in A either way. An equation's premise is no equation
  // axiom's conclusion, so its operand order is a same-theory relation (a8's ruling of 2026-12-14,
  // corrected the same day). The rule reads the mirror as the rules above read the written form;
  // A =/=K V keeps it apart from them (a leaf \in(V, V) is the whole carrier and covers no case).
  // Before EQORD controls/c11755-cover-premise-variable-second (c8710 with \in(a, X)) answered
  // unsupported:eq-silent against c8710's default end. The alternative, the written order alone, is the
  // mutation cover-premise-written-order (MUTATIONS.toml).
  rule [cover-premise-either-order]: coversArm(V:KoreElemVar, ListItem(\in { S1:KoreSort , S2:KoreSort } ( A:KorePattern , V )), C:KorePattern)
    => coversArm(V, ListItem(\in { S1 , S2 } ( V , A )), C)
    requires A =/=K V
  rule coversArm(_, _, _) => false [owise]
  // t356 (1). At a checked LIST.make and a literal zero, every
  // element of V yields the same empty list. At no element the image
  // is empty by t30. Thus the whole application has at most one value.
  rule madeZero(Cx, `kore'App`(M:KoreSymbolId, .KoreSorts, `kore'Patterns`(N:KorePattern, `kore'Patterns`(_:KorePattern, .KorePatterns))))
    => hookOf(cxAt(Cx), M) ==String "LIST.make" andBool h1Sym(cxSy(Cx), cxAt(Cx), M)
       andBool plainHook(Cx, M) andBool idxOf(cxAt(Cx), "LIST.make", N) ==K idx(0)
  rule madeZero(_, _) => false [owise]
  rule terminalList(Cx, F:KoreSymbolId, A:KorePattern, _) => ended(singleFinalEnd(`kore'App`(F, .KoreSorts, `kore'Patterns`(A, .KorePatterns))))
    requires madeZero(Cx, A)
  rule terminalList(Cx, F:KoreSymbolId, `kore'App`(G:KoreSymbolId, .KoreSorts, `kore'Patterns`(A:KorePattern, .KorePatterns)), Next)
    => terminalSize(Cx, F, G, A, condDeclSort(cxSy(Cx)::Map [ F ] orDefault F), Next)
    requires hookOf(cxAt(Cx), G) ==String "LIST.size" andBool c1Sym(cxSy(Cx), cxAt(Cx), G)
     andBool plainHook(Cx, G) andBool madeZero(Cx, A)
  rule terminalList(_, _, _, Next) => Next [owise]
  // t34 (3). size of that list is zero precisely where V has an
  // element. Both sorts in the condition come from the declarations.
  rule terminalSize(Cx, F:KoreSymbolId, G:KoreSymbolId, `kore'App`(_:KoreSymbolId, .KoreSorts, `kore'Patterns`(_:KorePattern, `kore'Patterns`(V:KorePattern, .KorePatterns))), condSortOf(S:KoreSort), Next)
    => terminalCount(stateSort(cxSy(Cx), V), S, `kore'App`(F, .KoreSorts, `kore'Patterns`(intDv(resultAt(cxSy(Cx), G), 0), .KorePatterns)), V, Next)
  rule terminalSize(_, _, _, _, _, Next) => Next [owise]
  rule terminalCount(condSortOf(K:KoreSort), S:KoreSort, R:KorePattern, V:KorePattern, _)
    => ended(singleFinalEnd(condAnd(noKey, S, ListItem(R) ListItem(\ceil { K , S } ( V )))))
  rule terminalCount(_, _, _, _, Next) => Next [owise]
  rule <k> stepAt(Cx, Rs, Sg, T:KorePattern, _, _, stepStop(evNeeds(Pm, Rds)), Q, Seen, Fs, FL)
        => fork(Pm, Rds, explore(Cx, Rs, Sg, ListItem(T) Q, Seen, Fs, FL)) ... </k>
    requires notBool isMeetAsk(Pm)
  // A right side whose value rests on whether two one-valued ground terms meet, a fact no sentence
  // states (pMeet, asked from inside the evaluation: section 5b, "a fact asked from inside an
  // evaluation"): the split of W3 on that predicate, or the fact's ticket.
  rule [t423-meet-split]: <k> stepAt(Cx, Rs, Sg, T:KorePattern, _, _, stepStop(evNeeds(pMeet(K:KoreSort, X:KorePattern, Y:KorePattern), _)), Q, Seen, Fs, FL)
        => undecidedAt(meetSplit(Cx, Sg, K, X, Y, T, stateSort(cxSy(Cx), T)), unsupported(ticketUnstated()), Cx, Rs, Sg, T, Q, Seen, Fs, FL) ... </k>
  // No rule of the least number I gives T a value: kk:t03-applied-rule-blocks's point, whose
  // readings part on whether those rules apply (section 8). A hypothesis of t03 fixes pBlocks
  // (section 14); with none, the reading is the registry's decided default, blocksDefault (below),
  // and no fork is made. Under applied-blocks (true) they apply and give T no successor, and T is
  // no final configuration (kk:t06-final-configuration: a rule applies to it); under
  // undefined-rhs-does-not-block (false) they have been tried and failed, and the rules of the
  // next number that match T are tried (the rules of I dropped), T final where none does.
  // The point bears whether or not a rule of a larger number matches T: kk:t06-final-configuration's
  // statement leaves to t03 whether a configuration a rule applies to with a result that has no value
  // is one to which a rule can be applied, so where no other rule matches T the readings still part,
  // on whether T is final ({} under applied-blocks, {T} under undefined-rhs-does-not-block:
  // native/controls/c704-rhs-bottom-inside, go(X) => pair(X, \bottom) alone at go(a), and c75's
  // d => f(a)). The run with no hypothesis is the default mode (KDEFAULTS), so its end there is the
  // default's; the strict end, what the text settles, is open(kk:t03-applied-rule-blocks), a
  // control's [[end]] beside its [default_end], never the default's value alone (KCore's c704
  // check, 2026-12-05). This rule is applied-blocks's: T is no final configuration and is dropped.
  // The alternative, T made final with the rules of larger numbers not tried, reads "final" as "has
  // no successor", which t06's [ruling.kore] rejects ("a configuration with no successor is final
  // only where no rule applies to it"): the mutation applied-empty-step-final (MUTATIONS.toml).
  rule [t06-applied-empty-not-final]: <k> stepAt(Cx, Rs, Sg, _, _, _, stepEmpty, Q, Seen, Fs, FL) => explore(Cx, Rs, Sg, Q, Seen, Fs, FL) ... </k>
    requires (Sg[pBlocks] orDefault blocksDefault()) ==K true
  // A rule of the least number I applied with a false ensures and none gave a value (stepDead, rule
  // t05-ensures-false-applied, KDSIDE6): T is a dead state under either reading of
  // kk:t03-applied-rule-blocks, whose point bears only on a right side whose term part has no value
  // (t03 [ruling.kore], R0 the right side without its ensures). T has no successor, is no final
  // configuration (kk:t06-final-configuration), and no rule of a larger number is tried
  // (kk:t05-rule-ensures-result [ruling] (2)). No pBlocks test: t03 does not bear.
  rule [t05-ensures-dead-state]: <k> stepAt(Cx, Rs, Sg, _, _, _, stepDead, Q, Seen, Fs, FL) => explore(Cx, Rs, Sg, Q, Seen, Fs, FL) ... </k>
  rule <k> stepAt(Cx, Rs, Sg, T:KorePattern, Res, I, stepEmpty, Q, Seen, Fs, FL)
        => judging(Cx, Rs, Sg, T, judgeReqs(Cx, Sg, dropAt(Res, I)), Q, Seen, Fs, FL) ... </k>
    requires (Sg[pBlocks] orDefault blocksDefault()) ==K false andBool freeVars(T, .Set) ==K .Set
  // A state with a free variable (section 4b): the next number's verdicts are read as its first were.
  rule <k> stepAt(Cx, Rs, Sg, T:KorePattern, Res, I, stepEmpty, Q, Seen, Fs, FL)
        => ngJudged(Cx, Rs, Sg, T, dropAt(Res, I), Q, Seen, Fs, FL) ... </k>
    requires (Sg[pBlocks] orDefault blocksDefault()) ==K false andBool freeVars(T, .Set) =/=K .Set
  // The decided default (KDEFAULTS, k-rust-a8's ruling (A), 2026-11-27): kk:t03-applied-rule-blocks,
  // parameter rule-blocks-with-undefined-result, reading applied-blocks. Its statement: "Whether a
  // rule applies is decided by its left side and its requires": a rule whose left side matches and
  // whose requires holds applies, whatever its right side denotes, and blocks the rules of larger
  // numbers. So the strict run takes pBlocks true. The alternative undefined-rhs-does-not-block is
  // the mutation t03-undefined-rhs-does-not-block-taken (blocksDefault false); its hypothesis is
  // still read (section 14) and fixes pBlocks false, as applied-blocks's fixes it true.
  rule [t03-applied-blocks-default]: blocksDefault() => true
  rule dropAt(.List, _) => .List
  rule dropAt(ListItem(res(J, _, _)) Rs, I) => dropAt(Rs, I) requires J ==Int I
  rule dropAt(ListItem(R) Rs, I) => ListItem(R) dropAt(Rs, I) [owise]

  // The step's answer where a fact is missing: the missing fact's (whyAnswer), unless the one fact
  // missing is the one value of a held \dv, or of a held application no sentence bounds, at a step
  // whose end t423 (7) rules undetermined (heldDvEnd, section 5a, L3COND and UNSTATED2).
  rule <k> stepped(Cx, Rs, Sg, T:KorePattern, Us, Q, _, Fs, _)
        => ended(heldResult(Cx, Rs, Sg, T, Us, Q, Fs, heldEnd(heldDvEnd(Cx, Rs, Sg, T, Us, Q, Fs, St, So, AR), whyAnswer(steppedWhy(cxFa(Cx), Sg, T, Us))))) ... </k>
       <stated> St </stated> <sorts> So </sorts> <rules> AR </rules>
    requires steppedWhy(cxFa(Cx), Sg, T, Us) =/=K noWhy andBool notBool dropStated(Cx, Sg, T, Us)
  rule <k> stepped(Cx, Rs, Sg, T:KorePattern, Us, Q, Seen, Fs, FL)
        => nextStates(Cx, Rs, Sg, Q unseen(Us, Seen), Seen |Set listSet(Us), Fs, FL) ... </k>
    requires steppedWhy(cxFa(Cx), Sg, T, Us) ==K noWhy andBool notBool pCond in_keys(Sg)
  // t02, t05, t06. With the sole source X and a total result term
  // at every X the rule always applies. An ensures restricts only
  // the successor, so even failure leaves no final state.
  rule nextStates(Cx, ListItem(rl(_, X:KoreElemVar, R:KorePattern)), _, _, _, _, _)
    => ended(finalsEnd(.Set, .List))
    requires totalResult(Cx, ensSplit(cxAt(Cx), R), X)
  // Under applied-blocks, an unconditional F() or F(X) source
  // excludes its entire image from the finals. After the first step
  // every reachable state lies in some result image (t02). If each
  // such image is covered, even a partial argument which later
  // drops out of the state cannot leave a final (c9208).
  rule nextStates(Cx, Rs, Sg, Q, Seen, Fs, FL)
    => #if Fs ==K .Set andThenBool (Sg[pBlocks] orDefault blocksDefault()) ==K true
           andThenBool resultsCovered(Rs, sourceHeads(Rs))
       #then ended(finalsEnd(.Set, .List))
       #else explore(Cx, Rs, Sg, Q, Seen, Fs, FL) #fi [owise]
  rule sourceHeads(ListItem(rl(_, `kore'App`(F:KoreSymbolId, .KoreSorts, .KorePatterns), _)) Rs)
    => SetItem(F) |Set sourceHeads(Rs)
  rule sourceHeads(ListItem(rl(_, `kore'App`(F:KoreSymbolId, .KoreSorts, `kore'Patterns`(_:KoreElemVar, .KorePatterns)), _)) Rs)
    => SetItem(F) |Set sourceHeads(Rs)
  rule sourceHeads(ListItem(_) Rs) => sourceHeads(Rs) [owise]
  rule sourceHeads(.List) => .Set
  rule resultsCovered(.List, _) => true
  rule resultsCovered(ListItem(rl(_, _, `kore'App`(F:KoreSymbolId, .KoreSorts, _:KorePatterns))) Rs, Hs)
    => F in Hs andThenBool resultsCovered(Rs, Hs)
  rule resultsCovered(_, _) => false [owise]
  rule totalResult(Cx, ensNone(R:KorePattern), X:KoreElemVar) => totalPath(Cx, R, X)
  rule totalResult(Cx, ensPart(R:KorePattern, _), X:KoreElemVar) => totalPath(Cx, R, X)
  // A plain meet (ensPlain) is empty where its predicate fails, and under undefined-rhs-does-not-block
  // the rule then does not apply, so its result is not read as total.
  rule totalResult(_, ensPlain(_, _), _) => false
  // A step from T to the successors Us passes where T and each successor is read so (stepValuesWhy,
  // below) and every successor keeps each residual of unknown definedness T holds (residsKeptWhy).
  // Where such a residual R denotes nothing, T, an application holding it, denotes nothing too
  // (a symbol applied to the empty set gives the empty set), so no state T is reached there and T's
  // successors are the states reached only where R has a value. A successor U holding R denotes
  // nothing exactly where R does, so U is those states in every model. A successor U that does not
  // hold R (a rule c(X) => d whose match binds X to R and whose right side drops X) denotes its
  // states in every model, also where R has none and no state was reached: U is reached exactly
  // where R has a value, the state U under the predicate \ceil(R). Section 5b writes that
  // conditioned state (rule [t13-rest-dropped]); silentAnswer stands where the condition cannot be
  // stated (dropStated). So for go => c(root(2.0, 2)), c(X) => d (control c741) the end is {d}
  // where the root has a value and, where it has none, {} under t03's applied-blocks (go's rule
  // applies and gives no successor, and go is no final configuration, stepEmpty above) and {go}
  // under undefined-rhs-does-not-block (go's rule failed, no other applies, go is final). Where the
  // residual stays in every successor nothing changes; a defined residual (resDefined, resUnnamed) and an
  // unnamed value (hUnnamed, one element by a fact) are not read here. A residual that a right side
  // takes and drops within itself does not reach this point: an equation's argument that is a
  // residual falls to its gap or ticket (apply, termsValuesWhy), an H1 hook's to argTicket, KEQUAL.eq's
  // and .ne's to valuesIn's missing one-value fact (keqArgs), and a collection hook, KEQUAL.ite or
  // a SUBSTITUTION hook whose one value does not hold a residual (or a \dv with no one-value fact,
  // keptResids) its evaluated arguments hold answers silentAnswer there (keptOf, section 12, which
  // argues each route; lane DEFDROP): no right side holds a value computed from one that drops it.
  rule steppedWhy(Fa, Sg, T:KorePattern, Us) => worse(stepValuesWhy(Fa, Sg, ListItem(T) Us), residsKeptWhy(cxAtOf(Fa), unknownResids(Sg, T), Us))
  rule residsKeptWhy(_, .List, _) => noWhy
  rule residsKeptWhy(_, Ds, .List) => noWhy requires Ds =/=K .List
  rule residsKeptWhy(At, Ds, ListItem(U:KorePattern) Us) => #if allHeldIn(At, Ds, U) #then residsKeptWhy(At, Ds, Us) #else why(silentAnswer()) #fi
    requires Ds =/=K .List
  rule residsKeptWhy(At, Ds, ListItem(_) Us) => residsKeptWhy(At, Ds, Us) [owise]
  // The residuals of unknown definedness T holds, walked as stepValuesIn walks it: a marked
  // application is read by its mark and not entered; another application by its arguments.
  rule unknownResids(Sg, P:KorePattern) => #if (Sg[pResid(P)] orDefault resUnknown) ==K resUnknown #then ListItem(P) #else .List #fi
    requires pResid(P) in_keys(Sg)
  rule unknownResids(Sg, `kore'App`(F:KoreSymbolId, Ss:KoreSorts, Ps:KorePatterns)) => unknownResidsAll(Sg, Ps)
    requires notBool pResid(`kore'App`(F, Ss, Ps)) in_keys(Sg)
  rule unknownResids(_, _) => .List [owise]
  rule unknownResidsAll(_, .KorePatterns) => .List
  rule unknownResidsAll(Sg, `kore'Patterns`(P:KorePattern, Ps:KorePatterns)) => unknownResids(Sg, P) unknownResidsAll(Sg, Ps)
  rule allHeldIn(_, .List, _) => true
  rule allHeldIn(At, ListItem(R:KorePattern) Ds, U:KorePattern) => heldIn(At, R, U) andThenBool allHeldIn(At, Ds, U)
  rule allHeldIn(_, _, _) => false [owise]
  rule heldIn(At, R:KorePattern, U:KorePattern) => sameReadTerm(At, R, U) orElseBool heldBelow(At, R, U)
  rule heldBelow(At, R:KorePattern, `kore'App`(_:KoreSymbolId, _:KoreSorts, Ps:KorePatterns)) => heldInAll(At, R, Ps)
  rule heldBelow(At, R:KorePattern, dropMark(V:KorePattern, Ds)) => readMember(At, R, Ds) orElseBool heldIn(At, R, V)
  rule heldBelow(_, _, _) => false [owise]
  rule heldInAll(_, _, .KorePatterns) => false
  rule heldInAll(At, R:KorePattern, `kore'Patterns`(P:KorePattern, Ps:KorePatterns)) => heldIn(At, R, P) orElseBool heldInAll(At, R, Ps)
  // termsValuesWhy, where a residual the readings mark (residual, beside unnamedValue) is read by
  // its definedness instead of a one-value fact of its head, which it does not rest on. Its
  // arguments are values apply checked. A residual of unknown definedness ([t13-rest]) passes
  // under t03's applied-blocks: where it denotes nothing, the successor holding it does too, the
  // rule applies there and gives no successor, so the pattern denotes the successors in every
  // model while it holds the residual (a later step that drops it is residsKeptWhy's, above);
  // under undefined-rhs-does-not-block whether the state is final turns on it, an end
  // conditioned on its definedness: a residual the step's one successor holds and the state does
  // not is split on there (rule [t03-rhs-undefined-split], section 5b, before this is read), one
  // whose \ceil the state's predicates hold passes (stepValuesIn's second rule), and any other
  // answers silentAnswer.
  rule stepValuesWhy(_, _, .List) => noWhy
  rule stepValuesWhy(Fa, Sg, ListItem(T:KorePattern) Ts) => worse(stepValuesIn(Fa, Sg, T), stepValuesWhy(Fa, Sg, Ts))
  rule stepValuesWhy(Fa, Sg, ListItem(_) Ts) => stepValuesWhy(Fa, Sg, Ts) [owise]
  rule stepValuesIn(Fa, Sg, P:KorePattern) => residStepBy(Sg[pBlocks] orDefault blocksDefault(), Sg[pResid(P)] orDefault resUnknown)
    requires pResid(P) in_keys(Sg) andThenBool notBool ceilHeld(cxAtOf(Fa), condsOf(Sg), P)
  // A residual whose definedness is one of the state's predicates (\ceil(P), written by rule
  // [t03-rhs-undefined-split] or [t13-rest-dropped], section 5b): the state stands for the models
  // where P has a value, so there the successor holding P denotes its one state and the step passes,
  // under either reading of kk:t03-applied-rule-blocks.
  rule stepValuesIn(Fa, Sg, P:KorePattern) => noWhy
    requires pResid(P) in_keys(Sg) andThenBool ceilHeld(cxAtOf(Fa), condsOf(Sg), P)
  rule stepValuesIn(Fa, Sg, `kore'App`(F:KoreSymbolId, Ss:KoreSorts, Ps:KorePatterns)) => worse(headValueAt(Fa, F, Ss, Ps), stepValuesInAll(Fa, Sg, Ps))
    requires notBool pResid(`kore'App`(F, Ss, Ps)) in_keys(Sg)
  rule stepValuesIn(Fa, _, P:KorePattern) => valuesIn(Fa, P) [owise]
  rule stepValuesInAll(_, _, .KorePatterns) => noWhy
  rule stepValuesInAll(Fa, Sg, `kore'Patterns`(P:KorePattern, Ps:KorePatterns)) => worse(stepValuesIn(Fa, Sg, P), stepValuesInAll(Fa, Sg, Ps))
  rule residStepBy(true, _) => noWhy
  rule residStepBy(false, resDefined(_)) => noWhy
  // A residual marked resUnnamed is one element in every model (section 7, residual): the
  // successor holding it denotes one state in every model, and nothing turns on its definedness.
  rule residStepBy(false, resUnnamed) => noWhy
  rule residStepBy(false, resUnknown) => why(silentAnswer())
  rule residStepBy(_, _) => why(unsupported(ticketUnbuilt())) [owise]

  // ---------------------------------------------------------------- 5a. a held \dv at the step's result (L3COND)
  //
  // kk:t423-unstated-fact-conditional-end (7), settled: where two models of the text, alike in
  // every symbol's interpretation, have different finals, every pattern without \next, \rewrites or
  // \mu denotes one set in both, so no finals list states the end, and no other form holds there:
  // the end is undetermined (../SCHEMA.md 2.3, the undetermined row; k-rust-a8's ruling,
  // 2026-11-30). Its first instance is a step whose result holds a \dv that no sentence of the text
  // constrains (dvLitNone: kk:t405-hook-attribute (11)-(13) at Int and Bool, kk:t815-dv-outside-
  // domain's decided no-sentence at Float; the \dv held as written, rules t405-no-literal-held,
  // t815-no-sentence-held and t815-hook-held). Write D for such a \dv. No sentence fixes what D
  // denotes, so in some model D denotes two elements d1 and d2 of its sort's carrier; the result
  // then denotes the result at d1 and the result at d2, and the step's successor is either one
  // (kk:t02-step-successors [ruling.kore] (3); the rewrite axiom asks a successor in the result's
  // set, the closure no more). Where the two are apart and each is final, the model where the
  // state steps to the first and the model where it steps to the second are t423 (7)'s pair: the
  // finals {u1} and {u2} differ. That pair exists under each reading of kk:t03-applied-rule-blocks
  // (which bears only at an empty D), so no reading fixes a list (the single test, SCHEMA 2.3).
  // kore.k writes undetermined where it can show the pair from the facts it reads (heldDvEnd), and
  // keeps the missing fact's ticket (unsupported:unstated-fact, rule t423-held-dv-one-value-unstated)
  // everywhere else; each test below only narrows where it writes it:
  //   (1) the run so far is one line: no state is queued and no final is reached (Q and Fs empty),
  //       no condition is carried (no pCond: section 5b), the state T is ground and the step has
  //       one successor U, so the finals are U's alone, and the pair's finals are {u1} and {u2};
  //   (2) the missing fact is D's one value alone: T's own facts hold, T holds no residual of
  //       unknown definedness, and the walk of U that stepValuesIn makes finds no missing fact but
  //       held \dvs of a sort heldWits gives witnesses for (heldWhy), so U is one element at each
  //       element D denotes;
  //   (3) D is constrained by no sentence: it occurs in no stated sentence and in no rule's left
  //       side (heldFree), in any spelling of its string (occursIn, sameDv); a rewrite axiom's right side constrains the transitions, not D;
  //   (4) U is final in every model: every rule's verdict against U is apart (heldFinal), which
  //       the matcher gives only where D's value is not asked;
  //   (5) the context above D is not constant: for two witnesses w0 and wi of D's sort, elements
  //       of its carrier (INT.Int, BOOL.Bool and FLOAT.Float, whose carriers their hooks fix,
  //       heldWits), U evaluated at D = w0 and at D = wi gives two values apart in some model: the
  //       matcher decides them apart, or the theory leaves undecided whether they meet (the split
  //       gate of section 5b, splitWhere, whose ground is that both kinds of model exist). Every
  //       held \dv of U is read at the same witness index (two held \dvs denote two subsets, each
  //       may hold both witnesses, and the result set holds every combination).
  // MInt at a width its sort's name writes has witnesses (rule t423-held-dv-mint-wits): its first
  // instance a literal of another suffix, no literal of the sort under
  // kk:t829-mint-literal-suffix-against-marks's decided marks-width (rule t829-marks-width-no-literal).
  // At a sort with no witnesses here (a bare sort under t815, MInt of no named width, Bytes) the ticket stays: a
  // sentence that never names D may bound the carrier there. The alternative reading, the held \dv
  // taken as one element, is t423-held-dv-one-value-taken (killed by value at
  // native/controls/c30-h0-int-not-literal: undetermined against plain finals).
  // Tests (3), (4) and (5) have no mutant yet (L3COND3), but test (3)'s sort-instance reading
  // (keeps2-dv-sort-instance-unread, killed by c7125, whose waiver makes the ticket its measured end): each can only turn the ticket into
  // undetermined or back, so no kill is measurable while kore.k answers the ticket where one fails
  // (a mutant that drops or strengthens one swaps the two answers there). heldEnd reaches an answer
  // only at the stepped rule above, as heldEnd(heldDvEnd(..), whyAnswer(steppedWhy(..))), and
  // only where steppedWhy is not noWhy. Where (1) and (2) hold, that second operand is the ticket
  // unsupported:unstated-fact: heldWhy noWhy at U means no marked residual stands in U (heldWhyBy(true)
  // answers silentAnswer) and every head and \dv of U has its fact but the held \dvs, and stepValuesIn
  // walks U as heldWhy does except at a held \dv, where it reads valuesIn, litWhy(dvLitNone), the
  // ticket, and at an INT.tdiv head over a nonzero literal divisor, where heldWhy reads the hook's
  // one-value fact (heldHeadAt, below) and stepValuesIn the head's ticket; T's walk is noWhy and T holds no residual of unknown definedness ((2)), so residsKeptWhy
  // is noWhy; and steppedWhy is not noWhy, so U holds a held \dv. worse of that one ticket is the
  // ticket. So heldEnd's Bool, which (3)-(5) narrow, chooses between undetermined and the ticket,
  // and a ticket is no kill (a8's OVERASK). Where a test fails the end by meaning need not be
  // undetermined: c30 beside a rule c(X) => d fails (4), and its finals are d where the \dv has an
  // element and none where it has none (applied-blocks), a conditioned end, so a mutant dropping (4)
  // is wrong by meaning there; kore.k answers the ticket there (by the rules above, not measured).
  // Such a control, with its end by meaning and waived kill, is owed for (4); (3) at a left side
  // apart from U constrains transitions only, and dropping that half gives undetermined, right by
  // meaning; (3) at a stated sentence and (5) are not probed.
  rule heldEntry() => "kk:t423-unstated-fact-conditional-end (7)"
  rule [t423-held-dv-undetermined]: heldEnd(true, _) => undetermined(heldEntry())
  rule heldEnd(false, A:Answer) => A
  // A single applied ground rule, with no other frontier. Under t03's
  // applied-blocks even an empty result leaves the source nonfinal.
  // t421 (4): not next(Y) for every Y forbids every edge at S.
  // t405 (3): at Bool all elements apart from the source coincide.
  // Thus in the latter case the whole result denotes exactly the finals,
  // whether it is empty or supplies the unique possible successor.

  // stepped supplies the evaluated state and successor of the only rule.
  // Either may spell a literal differently from the axiom (t405, t427).
  rule heldResult(Cx, ListItem(rl(_, L:KorePattern, R:KorePattern)), Sg, T:KorePattern, ListItem(U:KorePattern), .List, .Set, unsupported(A:String))
    => heldCarrier(Cx, stateSort(cxSy(Cx), T), T, U, unsupported(A))
    requires notBool pCond in_keys(Sg) andBool (Sg[pBlocks] orDefault blocksDefault()) ==K true
       andBool sameReadTerm(cxAt(Cx), L, T)
       andBool srcShown(Cx, Sg, T) andBool appTerm(T, false) andBool appTerm(U, false)
       andBool heldSome(cxAt(Cx), U) andBool appTerm(R, false)
  rule heldResult(Cx, Rs, Sg, T:KorePattern, Us, Q, Fs, A:Answer)
    => #if Q ==K .List andBool Fs ==K .Set andBool notBool pCond in_keys(Sg)
       #then injectionEnd(Cx, Rs, T, Us, A) #else stopEnd(A) #fi [owise]
  // One ground rule I(a) => I(b), reached at I(a). With singleton
  // images the successor is final exactly outside the left side. With
  // an empty source there is no successor at all (t07).
  rule injectionEnd(Cx, ListItem(rl(_, L:KorePattern, R:KorePattern)), T:KorePattern, ListItem(U:KorePattern), unsupported(A:String))
    => imageEnd(cxFa(Cx), theoryBodies(cxSens(Cx)), T, U, unsupported(A))
    requires A ==String ticketUnstated() andBool appTerm(L, false) andBool appTerm(R, false)
       andBool sameReadTerm(cxAt(Cx), L, T) andBool sameReadTerm(cxAt(Cx), R, U)
  rule injectionEnd(_, _, _, _, A:Answer) => stopEnd(A) [owise]
  rule imageEnd(facts(Fu, Di, In, At, Sy), Ps,
      `kore'App`(I:KoreSymbolId, `kore'Sorts`(A:KoreSort, `kore'Sorts`(C:KoreSort, .KoreSorts)), Xs:KorePatterns),
      `kore'App`(I, `kore'Sorts`(A, `kore'Sorts`(C, .KoreSorts)), Ys:KorePatterns), E:Answer)
    => #if emptyLink(Fu, At, I, A, C, Ps) #then finalsEnd(.Set, .List)
       #else #if instHeld(Fu, At, I, `kore'Sorts`(A, `kore'Sorts`(C, .KoreSorts)))
            andBool startConstants(facts(Fu, Di, In, At, Sy), Xs)
            andBool startConstants(facts(Fu, Di, In, At, Sy), Ys)
       #then singleFinalEnd(condAnd(noKey, C, ListItem(`kore'App`(I, `kore'Sorts`(A, `kore'Sorts`(C, .KoreSorts)), Ys))
                              ListItem(\not { C } ( `kore'App`(I, `kore'Sorts`(A, `kore'Sorts`(C, .KoreSorts)), Xs) ))))
       #else stopEnd(E) #fi #fi
    requires oneInj(I) in Fu
  rule imageEnd(_, _, _, _, E:Answer) => stopEnd(E) [owise]
  // t406 (5): a total idempotent operation covers B on its diagonal.
  // An image disjoint from it is empty. Extend emptiness along the
  // triangle of t399 (5), using the theory's links only (Q72).
  rule emptyLink(Fu, At, I:KoreSymbolId, A:KoreSort, C:KoreSort, ListItem(\not { B:KoreSort } ( P:KorePattern )) Ps)
    => (subKnown(Fu, theoryPairs(At), A, B) andBool subKnown(Fu, theoryPairs(At), B, C)
        andBool emptyPair(At, I, A, B, conjNoTop(P))) orElseBool emptyLink(Fu, At, I, A, C, Ps)
  rule emptyLink(Fu, At, I:KoreSymbolId, A:KoreSort, C:KoreSort, ListItem(_) Ps) => emptyLink(Fu, At, I, A, C, Ps) [owise]
  rule emptyLink(_, _, _, _, _, .List) => false
  rule emptyPair(At, I:KoreSymbolId, A:KoreSort, B:KoreSort, ListItem(P:KorePattern) ListItem(Q:KorePattern))
    => disjointDiagonal(At, I, A, B, P, Q) orBool disjointDiagonal(At, I, A, B, Q, P)
  rule emptyPair(_, _, _, _, _) => false [owise]
  rule disjointDiagonal(At, I:KoreSymbolId, A:KoreSort, B:KoreSort,
        `kore'App`(I, `kore'Sorts`(A, `kore'Sorts`(B, .KoreSorts)), `kore'Patterns`(`kore'ElemVar`(_:KoreId, A), .KorePatterns)),
        `kore'App`(M:KoreSymbolId, .KoreSorts, `kore'Patterns`(`kore'ElemVar`(_:KoreId, B), `kore'Patterns`(`kore'ElemVar`(_:KoreId, B), .KorePatterns))))
    => A =/=K B andBool fnAttr(At, M) andBool symHas(At, M, #token("total", "KoreId")) andBool symHas(At, M, #token("idem", "KoreId"))
  rule disjointDiagonal(_, _, _, _, _, _) => false [owise]
  rule heldCarrier(_, noCondSort, _, _, A:Answer) => stopEnd(A)
  rule heldCarrier(Cx, condSortOf(S:KoreSort), T:KorePattern, U:KorePattern, A:Answer)
    => #if noEdges(theoryBodies(cxSens(Cx)), S) #then finalsEnd(.Set, .List)
       #else #if (domainSort(cxAt(Cx), S, "BOOL.Bool") andBool match(cxFa(Cx), T, U) ==K apart)
              orBool (fixedTerm(Cx, U) andBool fixedApart(Cx, T, U))
             #then finalsEnd(SetItem(U), ListItem(U)) #else namedResult(Cx, T, U, A) #fi #fi
  // a8's merge of BURN-EQ and BURN-COLL (2026-12-12): both lanes showed independently that the held
  // result U is the unique successor and final. BURN-EQ's test (fixedTerm, fixedApart) is asked first,
  // and BURN-COLL's (namedResult) where it fails. Each concludes the same end {U} from its own checked
  // premises, so their disjunction is sound if each is.
  // heldResult has one ground rule at its inhabited source under
  // applied-blocks. A singleton target apart from the only left head
  // is the unique successor and is final (t02, t06).
  rule fixedApart(Cx, T:KorePattern, `kore'App`(F:KoreSymbolId, .KoreSorts, _:KorePatterns)) => lhsApart(Cx, T, F)
  rule fixedApart(_, _, _) => false [owise]
  // A singleton at every argument and a one-value head suffice.
  rule fixedTerm(Cx, `kore'App`(F:KoreSymbolId, Ss:KoreSorts, Ps:KorePatterns))
    => oneValueAt(cxFa(Cx), F, Ss) ==K noWhy andThenBool fixedArgs(Cx, Ps)
  rule fixedTerm(Cx, \dv { S:KoreSort } ( L:KoreString ))
    => litWhy(litOf(cxAt(Cx), S, L)) ==K noWhy orElseBool pinnedBy(Cx, \dv { S } ( L ), keysAmong(symIds(cxAt(Cx)), cxEx(Cx)))
  rule fixedTerm(_, _) => false [owise]
  rule fixedArgs(_, .KorePatterns) => true
  rule fixedArgs(Cx, `kore'Patterns`(P:KorePattern, Ps:KorePatterns)) => fixedTerm(Cx, P) andThenBool fixedArgs(Cx, Ps)
  rule pinnedBy(Cx, P:KorePattern, ListItem(F:KoreSymbolId) Fs) => pinsValue(Cx, F, P, eqsAt(cxEx(Cx), F)) orElseBool pinnedBy(Cx, P, Fs)
  rule pinnedBy(_, _, _) => false [owise]
  // t11, t12 and t405 (11). A constant with one value equated
  // unconditionally to this very domain value fixes its cardinality.
  // Require the sole written equation, no unread restriction, no claim,
  // and identity at the actual sort up to decoding.
  rule pinsValue(Cx, F:KoreSymbolId, P:KorePattern, ListItem(eqn(I, F, .KorePatterns, H:KorePattern, Q:KorePattern, As)))
    => fnSym(cxSy(Cx), cxAt(Cx), F) andBool oneValueWhy(cxFa(Cx), F) ==K noWhy
       andBool notBool cxUnread(Cx, F) andBool cxEqOff(Cx) ==K .Set andBool senInTheory(As)
       andBool notBool isNonExec(eqn(I, F, .KorePatterns, H, Q, As)) andBool notBool numOpen(eqn(I, F, .KorePatterns, H, Q, As))
       andBool conjNoTop(H) ==K .List andBool sameReadTerm(cxAt(Cx), P, Q)
  rule pinsValue(_, _, _, _) => false [owise]
  // heldResult has a single ground rule T => U, reached at T. If the
  // result is one element and the two images are apart, this is the
  // unique successor and is final (t02, t06). Do not infer a number
  // from the one-value fact of a domain value (t405 (11)).
  rule namedResult(Cx, `kore'App`(F:KoreSymbolId, .KoreSorts, .KorePatterns), `kore'App`(G:KoreSymbolId, .KoreSorts, Ps:KorePatterns), _)
    => finalsEnd(SetItem(`kore'App`(G, .KoreSorts, Ps)), ListItem(`kore'App`(G, .KoreSorts, Ps)))
    requires F =/=K G andBool apartWhy(cxFa(Cx), F, G) ==K noWhy
       andBool rawFunctional(Cx, F) andBool rawFunctional(Cx, G) andBool namedSingles(Cx, Ps)
  rule namedResult(_, _, _, A) => stopEnd(A) [owise]
  // A total function takes one element to one element at each tuple
  // (t465). Check every argument, including each occurrence of a DV.
  rule namedSingles(_, .KorePatterns) => true
  rule namedSingles(Cx, `kore'Patterns`(P:KorePattern, Ps:KorePatterns)) => namedSingle(Cx, P) andBool namedSingles(Cx, Ps)
  rule namedSingle(Cx, `kore'App`(F:KoreSymbolId, .KoreSorts, Ps:KorePatterns))
    => (rawFunctional(Cx, F) orBool totalFunction(cxSy(Cx), cxAt(Cx), F)) andBool namedSingles(Cx, Ps)
  rule namedSingle(Cx, \dv { S:KoreSort } ( L:KoreString ))
    => rawInt(litOf(cxAt(Cx), S, L)) orBool namesDv(Cx, symIds(cxAt(Cx)), S, L)
  rule namedSingle(_, _) => false [owise]
  // Only a total nullary function's sole equation in the unsifted
  // theory, with true premise and no restriction by a sibling (t12),
  // transfers its one value to D. Require exact sort and successful
  // decoding on both sides. A mention or another instance is insufficient.
  rule namesDv(_, .List, _, _) => false
  rule namesDv(Cx, ListItem(G:KoreSymbolId) Gs, S:KoreSort, L:KoreString)
    => (totalFunction(cxSy(Cx), cxAt(Cx), G) andBool namesDvEq(cxAt(Cx), eqsAt(cxEx(Cx), G), S, L)) orElseBool namesDv(Cx, Gs, S, L)
  rule namesDv(Cx, ListItem(_) Gs, S:KoreSort, L:KoreString) => namesDv(Cx, Gs, S, L) [owise]
  rule namesDvEq(At, ListItem(eqn(_, _, .KorePatterns, P:KorePattern, Q:KorePattern, As:List)), S:KoreSort, L:KoreString)
    => plainSen(As) andBool conjNoTop(P) ==K .List andBool sameReadTerm(At, Q, \dv { S } ( L ))   // no mark (A2RR-02)
  rule namesDvEq(_, _, _, _) => false [owise]
  rule noEdges(ListItem(\not { S:KoreSort } ( \next { S } ( `kore'ElemVar`(_:KoreId, S) ) )) _, S) => true
  rule noEdges(ListItem(_) Ps, S:KoreSort) => noEdges(Ps, S) [owise]
  rule noEdges(.List, _) => false
  rule heldDvEnd(Cx, Rs, Sg, T:KorePattern, Us, Q, Fs, St, So, AR)
    => Q ==K .List andBool Fs ==K .Set andBool notBool pCond in_keys(Sg) andBool freeVars(T, .Set) ==K .Set
       andBool stepsByRules(St, AR)
       andBool heldOne(Cx, Rs, Sg, T, Us, St, So, AR)
  // ENDKIND (Astra UND-03, UND-05a, UND-05b): t423 (7)'s pair is two models alike in every symbol
  // that differ in their transitions alone, so it needs that nothing but the rewrite axioms, each read
  // as a rule of the step, constrains the transitions. A stated sentence or a rewrite axiom's side that
  // holds \next, \rewrites, \mu or \nu speaks of the transitions otherwise (\not(\next(Y)) at c30's
  // text leaves no edge, and a held \dv the rule's result asks then denotes nothing in every model;
  // a rewrite axiom at another sort whose left side holds \next(Y) forces the one edge p -> q), and
  // neither model of the pair is shown one. There the missing fact's ticket stands.
  rule stepsByRules(.List, .List) => true
  rule stepsByRules(ListItem(stated(_, P:KorePattern, _)) St, AR) => notBool modalIn(P) andThenBool stepsByRules(St, AR)
  rule stepsByRules(.List, ListItem(heldRule(_, _, L:KorePattern, R:KorePattern, _)) AR)
    => notBool (modalIn(L) orBool modalIn(R)) andThenBool stepsByRules(.List, AR)
  rule stepsByRules(_, _) => false [owise]
  // ENDKIND3 (Astra VENDKIND-07, VENDKIND-08): \next(P) where P is empty in every model (emptyAll:
  // \bottom, a conjunction with such an operand, a disjunction of such, a \next of one; an application is
  // not read, an alias's body not being strict)
  // denotes nothing under every transition relation: no element has a successor in the empty set
  // (kk:t421-next-control (4)). So it speaks of no transition and is no modal occurrence.
  rule modalIn(\next { _:KoreSort } ( P:KorePattern )) => notBool emptyAll(P)
  rule emptyAll(\bottom { _:KoreSort } ( )) => true
  rule emptyAll(\and { _:KoreSort } ( Ps:KorePatterns )) => emptyAny(Ps)
  rule emptyAll(\or { _:KoreSort } ( Ps:KorePatterns )) => emptyEvery(Ps)
  rule emptyAll(\next { _:KoreSort } ( P:KorePattern )) => emptyAll(P)
  rule emptyAll(_) => false [owise]
  rule emptyAny(.KorePatterns) => false
  rule emptyAny(`kore'Patterns`(P:KorePattern, Ps:KorePatterns)) => emptyAll(P) orBool emptyAny(Ps)
  rule emptyEvery(.KorePatterns) => true
  rule emptyEvery(`kore'Patterns`(P:KorePattern, Ps:KorePatterns)) => emptyAll(P) andBool emptyEvery(Ps)
  rule modalIn(\rewrites { _:KoreSort } ( _:KorePattern , _:KorePattern )) => true
  rule modalIn(\mu { } ( _:KoreSetVar , _:KorePattern )) => true
  rule modalIn(\nu { } ( _:KoreSetVar , _:KorePattern )) => true
  rule modalIn(P:KorePattern) => modalInList(subPatterns(P)) [owise]
  rule modalInList(.List) => false
  rule modalInList(ListItem(P:KorePattern) L) => modalIn(P) orBool modalInList(L)
  rule modalInList(ListItem(_) L) => modalInList(L) [owise]
  // The held \dv (tests (2) to (5)), or the held application (section 5a', heldAppEnd). The two are
  // apart: the first asks that U hold a held \dv (heldFree's heldSome), the second that U's
  // arguments hold none and U itself is no \dv.
  rule heldOne(Cx, Rs, Sg, T:KorePattern, ListItem(U:KorePattern), St, So, AR)
    => (stepValuesIn(cxFa(Cx), Sg, T) ==K noWhy andBool unknownResids(Sg, T) ==K .List
        andBool heldWhy(cxFa(Cx), Sg, U) ==K noWhy
        andBool heldFree(cxAt(Cx), U, St, Rs)
        andBool heldFinal(residResults(Cx, Sg, Rs, U))
        andBool heldVaries(Cx, Sg, heldSplitShown(Cx, St, So, U), U, ev(Cx, Sg, .List, .Map, heldSub(cxAt(Cx), U, 0)), 1))
       orBool heldAppEnd(Cx, Rs, Sg, T, U, St, So, AR)
       orBool heldAppStartEnd(Cx, Rs, Sg, T, U, St, So, AR)
  rule heldOne(_, _, _, _, _, _, _, _) => false [owise]
  // A held \dv: no literal of its sort, at a sort heldWits gives witnesses for.
  rule heldDv(At, S:KoreSort, L:KoreString) => litOf(At, S, L) ==K dvLitNone andBool heldWits(At, S) =/=K .List
  // (2) stepValuesIn's walk, a held \dv read as no missing fact and a marked residual as one.
  rule heldWhy(Fa, Sg, P:KorePattern) => heldWhyBy(pResid(P) in_keys(Sg), Fa, Sg, P)
  rule heldWhyBy(true, _, _, _) => why(silentAnswer())
  rule heldWhyBy(false, Fa, Sg, `kore'App`(F:KoreSymbolId, Ss:KoreSorts, Ps:KorePatterns)) => worse(heldHeadAt(heldSomeAll(cxAtOf(Fa), Ps), headOneAt(Fa, F, Ss, Ps)), heldWhyAll(Fa, Sg, Ps))
  // The head's own one value (headOneAt), then the witness rule below (heldHeadAt; COLAND3 kept both:
  // RULINGS2's tdiv fact and UNSTATED2's witnesses each decide test (2) at c51 alone, on different
  // grounds, and each reaches heads the other does not).
  // (2) at an INT.tdiv head (L3COND3; k-rust-a8's ruling of 2026-12-01 for L3COND3 (1), c51 stands, and
  // of 23:50, existence basis (b)). INT.tdiv's sentences state one value, t-division's quotient, at
  // every integer dividend when the divisor is nonzero (domains.md:1256-1258; kk:t31-int-division):
  // a hook-domain sentence stating a value at every argument of its domain, so a one-value fact of
  // the head wherever the divisor is a nonzero Int literal, the dividend whatever element it is
  // (HOOK-PLAN.md 6.2 (a)). It is read where the symbol's hook is INT.tdiv and its declaration passes
  // INT.tdiv's signature (kk:t405-hook-attribute [ruling.kore] (2), sigPasses as h1Sym reads it),
  // and the divisor is a \dv whose literal is a nonzero integer (litOf, dvLitInt). At a held \dv
  // dividend the head is then one element at each element the \dv denotes, so test (2) holds
  // (native/controls/c51-h2-int-hook-lit: undetermined, t423 (7)). Every other head reads
  // headValueAt as before. No catalogue reading is the alternative (t31 is settled and states the
  // value), so no mutant: dropping the fact gives back the ticket unsupported:unstated-fact at c51, no
  // kill (a8's OVERASK), as for tests (3)-(5) above.
  rule [t31-tdiv-one-value-nonzero-divisor]: headOneAt(Fa, F:KoreSymbolId, .KoreSorts, Ps:KorePatterns) => noWhy
    requires tdivNonzeroAt(Fa, F, Ps)
  rule headOneAt(Fa, F:KoreSymbolId, Ss:KoreSorts, Ps:KorePatterns) => headValueAt(Fa, F, Ss, Ps) [owise]
  rule tdivNonzeroAt(facts(_, _, _, At, Sy), F:KoreSymbolId, `kore'Patterns`(_:KorePattern, `kore'Patterns`(\dv { S:KoreSort } ( L:KoreString ), .KorePatterns)))
    => hookOf(At, F) ==String "INT.tdiv" andBool sigPasses(At, Sy:Map [ F ] orDefault F, hookSig("INT.tdiv")) andBool nonzeroIntLit(litOf(At, S, L))
    requires F in_keys(Sy)
  rule tdivNonzeroAt(_, _, _) => false [owise]
  rule nonzeroIntLit(dvLitInt(I:Int)) => I =/=Int 0
  rule nonzeroIntLit(_) => false [owise]
  // A head applied to a held \dv (L3COND3, c51): t423 (7)'s pair needs U's value at two witnesses of
  // D only, not at every element D may denote. So the head's one value is not asked at D, where its
  // only missing fact is the one value no sentence states of it at D's unnamed elements
  // (ticketUnstated); test (5) asks it at the witnesses instead, where the head is applied to
  // literals: heldApart takes a witness's value only where valuesIn reads it one element. At
  // INT.tdiv(D, 2) (c51), tdiv's sentences state one value at each integer and the divisor 2
  // (kk:t31-int-division, the hook-domain fact; HOOK-PLAN 6.2 (a), a8's L3COND3 ruling), which is
  // what the witnesses' evaluation reads. Any other missing fact of the head (an open point, another
  // ticket) stands. The alternative, the head's one value asked at D (mutation
  // t423-held-head-at-d-asked), kept c51's ticket before RULINGS2's tdiv fact (headOneAt above),
  // which now decides c51 alone; its killer is a non-tdiv head at a held \dv (COLAND3).
  rule [t423-held-head-at-witnesses]: heldHeadAt(true, why(unsupported(T:String))) => noWhy requires T ==String ticketUnstated()
  rule heldHeadAt(_, W) => W [owise]
  rule heldWhyBy(false, Fa, _, \dv { S:KoreSort } ( L:KoreString ))
    => #if heldDv(cxAtOf(Fa), S, L) #then noWhy #else valuesIn(Fa, \dv { S } ( L )) #fi
  rule heldWhyBy(false, Fa, _, P:KorePattern) => valuesIn(Fa, P) [owise]
  rule heldWhyAll(_, _, .KorePatterns) => noWhy
  rule heldWhyAll(Fa, Sg, `kore'Patterns`(P:KorePattern, Ps:KorePatterns)) => worse(heldWhy(Fa, Sg, P), heldWhyAll(Fa, Sg, Ps))
  // (3) Every held \dv of U is mentioned in no stated sentence (St) and in no left side of the step
  // sort's rules (Rs); U holds one.
  rule heldFree(At, U:KorePattern, St, Rs) => heldSome(At, U) andBool notBool heldMentionedAll(At, `kore'Patterns`(U, .KorePatterns), St, Rs)
  rule heldMentionedAll(_, .KorePatterns, _, _) => false
  rule heldMentionedAll(At, `kore'Patterns`(\dv { S:KoreSort } ( L:KoreString ), Ps:KorePatterns), St, Rs)
    => (heldDv(At, S, L) andBool (heldInStated(\dv { S } ( L ), St) orBool heldInRules(\dv { S } ( L ), Rs)))
       orBool heldMentionedAll(At, Ps, St, Rs)
  rule heldMentionedAll(At, `kore'Patterns`(`kore'App`(_:KoreSymbolId, _:KoreSorts, As:KorePatterns), Ps:KorePatterns), St, Rs)
    => heldMentionedAll(At, As, St, Rs) orBool heldMentionedAll(At, Ps, St, Rs)
  rule heldMentionedAll(At, `kore'Patterns`(_:KorePattern, Ps:KorePatterns), St, Rs) => heldMentionedAll(At, Ps, St, Rs) [owise]
  rule heldSome(At, \dv { S:KoreSort } ( L:KoreString )) => heldDv(At, S, L)
  rule heldSome(At, `kore'App`(_:KoreSymbolId, _:KoreSorts, Ps:KorePatterns)) => heldSomeAll(At, Ps)
  rule heldSome(_, _) => false [owise]
  rule heldSomeAll(_, .KorePatterns) => false
  rule heldSomeAll(At, `kore'Patterns`(P:KorePattern, Ps:KorePatterns)) => heldSome(At, P) orBool heldSomeAll(At, Ps)
  rule heldInStated(_, .List) => false
  rule heldInStated(D:KorePattern, ListItem(stated(_, P:KorePattern, _)) L) => occursIn(D, P) orElseBool heldInStated(D, L)
  rule heldInStated(D:KorePattern, ListItem(_) L) => heldInStated(D, L) [owise]
  rule heldInRules(_, .List) => false
  rule heldInRules(D:KorePattern, ListItem(rl(_, L:KorePattern, _)) Rs) => occursIn(D, L) orElseBool heldInRules(D, Rs)
  rule heldInRules(D:KorePattern, ListItem(_) Rs) => heldInRules(D, Rs) [owise]
  // A \dv is one \dv by its sort and its decoded string, whatever escapes spell it
  // (kk:t405-hook-attribute reason (11): \dv{S}("7") and \dv{S}("\x37") hold one string; DEEPREVIEW
  // K134), so a sentence that writes D in another spelling constrains D. Two literals that do not
  // decode (decBad, which no lexed text gives) compare equal here, which only keeps the ticket.
  rule occursIn(D:KorePattern, P:KorePattern) => (D ==K P orBool sameDv(D, P)) orBool occursInList(D, subPatterns(P))
  // KEEPS2 (ASTRAVERIFY3 REV2-03): and by its sort up to the sentence's sort variables. A sentence is
  // stated at every assignment of its sort variables (kk:t454-sort-parametric-hook-signature
  // [ruling.kore] (3)), so \dv{Z}("7.0") in axiom{Z} .. writes \dv{N}("7.0") at Z = N: the sentence
  // constrains D at that instance (\equals{Z, Z}(\dv{Z}("7.0"), \dv{Z}("1")) makes D the integer 1).
  // A sort variable of the written \dv matches every sort, each occurrence on its own (sortInstOf);
  // two occurrences of one variable read at two sorts only make the test hold more, which keeps the
  // ticket (test (3) fails), never a value (control
  // native/controls/c7125-keeps2-held-dv-sort-instance-stated).
  rule [t405-dv-decoded-identity]: sameDv(\dv { S:KoreSort } ( L:KoreString ), \dv { S2:KoreSort } ( L2:KoreString ))
    => sortInstOf(S, S2) andBool decodeLit(unquote(kstring(L))) ==K decodeLit(unquote(kstring(L2)))
  rule sameDv(_, _) => false [owise]
  // Whether the sort S is an instance of the written sort S2: S2 itself, or S2 with its sort variables
  // replaced.
  rule sortInstOf(_, _:KoreId) => true
  rule sortInstOf(`kore'Sort'App`(N:KoreId, Ss:KoreSorts), `kore'Sort'App`(N2:KoreId, Ss2:KoreSorts)) => N ==K N2 andBool sortsInstOf(Ss, Ss2)
  rule sortInstOf(_, _) => false [owise]
  rule sortsInstOf(.KoreSorts, .KoreSorts) => true
  rule sortsInstOf(`kore'Sorts`(S:KoreSort, Ss:KoreSorts), `kore'Sorts`(S2:KoreSort, Ss2:KoreSorts)) => sortInstOf(S, S2) andBool sortsInstOf(Ss, Ss2)
  rule sortsInstOf(_, _) => false [owise]
  rule occursInList(_, .List) => false
  rule occursInList(D:KorePattern, ListItem(P:KorePattern) L) => occursIn(D, P) orBool occursInList(D, L)
  rule occursInList(D:KorePattern, ListItem(_) L) => occursInList(D, L) [owise]
  // (4) Every verdict at U is apart.
  rule heldFinal(.List) => true
  rule heldFinal(ListItem(res(_, apart, _)) Rs) => heldFinal(Rs)
  rule heldFinal(_) => false [owise]
  // (5) U at the witness w0 against U at wi, for i up to 3; a held \dv whose sort has fewer
  // witnesses is read at its last.
  rule heldVaries(Cx, Sg, B:Bool, U:KorePattern, vals(ListItem(V0:KorePattern)), I)
    => heldApart(Cx, Sg, B, V0, ev(Cx, Sg, .List, .Map, heldSub(cxAt(Cx), U, I))) orBool heldVaries(Cx, Sg, B, U, vals(ListItem(V0)), I +Int 1)
    requires I <Int 4
  rule heldVaries(_, _, _, _, _, _) => false [owise]
  rule heldApart(Cx, Sg, B:Bool, V0:KorePattern, vals(ListItem(V:KorePattern)))
    => notBool sameReadTerm(cxAt(Cx), V0, V) andBool valuesIn(cxFa(Cx), V0) ==K noWhy andBool valuesIn(cxFa(Cx), V) ==K noWhy   // each one element (heldHeadAt, above)
       andBool (match(cxFa(Cx), V0, V) ==K apart
                orBool (B andBool heldLitArgs(cxAt(Cx), V0, V) andBool splitTaken(splitWhere(Cx, Sg, V0, V0, V))))
  rule heldApart(_, _, _, _, _) => false [owise]
  // ENDKIND (Astra UND-04a, UND-04b, UND-04c): the split gate's verdict says that the facts kore.k
  // reads do not decide whether V0 and V meet. That is no model in which they are apart: a sentence
  // kore.k reads otherwise (UND-04a's bare \equals(fixed(), c(X)) makes c constant), a law
  // (UND-04b's assoc and idem make m(t, m(t, f)) and m(t, m(f, f)) one element) or a carrier its
  // hook fixes (UND-04c's S at BOOL.Bool: go takes one of the two elements and every c-term the
  // other) decides them equal in every model. So an undecided meet stands for "apart in some model"
  // only where that model is built here. Write U = F(..), S its sort, and V0 = F(A0), V = F(A1),
  // where A0 and A1 differ only at domain literals of different values, so at different elements
  // (heldLitArgs). Take any model M with D the two witnesses (no sentence names D, test (3)), and let
  // M' be M with one new element e of S, a copy of x = F(A1)'s element: every symbol applied at a
  // tuple holding e gives what it gives at x, and F(A1) := {e}. M' is a model where (heldSplitShown):
  //   - S is declared with no parameter, no hook and no attribute (appSortFree), and no symbol but F
  //     takes S as an argument or carries constructor{}() at S, none has sort parameters or is an
  //     alias (appSortAlone): no convention keyed on a declaration bounds S or sees e beside x;
  //   - F carries no hook, and no head of U carries a law attribute (appLawFree);
  //   - every stated sentence is an apart axiom \not(\and(A, B)) or a one-value axiom
  //     \exists(V, \equals(V, t)) of terms built of applications, \dv literals and element variables
  //     (appTerm): each term's set in M' is its set in M with x replaced by e where it came through
  //     F(A1) alone, so one-value axioms keep one element and apart axioms stay apart;
  //   - the transitions are M's, those into x through F(A1) redirected to e (stepsByRules: nothing
  //     but the rewrite axioms speaks of them), and e is final as x is (test (4)).
  // In M', V0 and V are apart, which is the pair test (5) asks. Elsewhere the ticket stands.
  rule heldSplitShown(Cx, St, So, `kore'App`(F:KoreSymbolId, .KoreSorts, Ps:KorePatterns))
    => appSortFree(cxAt(Cx), So, resultIn(cxSy(Cx)::Map [ F ] orDefault F))
       andBool appSortAlone(cxAt(Cx), cxSy(Cx), F, resultIn(cxSy(Cx)::Map [ F ] orDefault F), symIds(cxAt(Cx)))
       andBool notBool hookForm(cxAt(Cx), F)   // no hook in hook's form (ATTRFORM-2)
       andBool heldLawFree(cxAt(Cx), `kore'App`(F, .KoreSorts, Ps))
       andBool heldSplitStated(St)
    requires F in_keys(cxSy(Cx))
  rule heldSplitShown(_, _, _, _) => false [owise]
  rule heldSplitStated(.List) => true
  // ENDKIND3 (Astra VENDKIND-03, VENDKIND-04): the argument above holds of any apart axiom
  // \not(\and(A1, .., An)), n >= 1, its conjunction nested in any way (kk:t745 (2), (3)(a): a one-operand
  // conjunction is its operand), and of a one-value axiom in either orientation (equality of sets is
  // symmetric, kk:t746 (1)). Collapsing e onto x maps each term's set in M' into its set in M, so
  // operands with no common element in M have none in M', and a singleton stays one.
  rule heldSplitStated(ListItem(stated(_, \not { _:KoreSort } ( \and { _:KoreSort } ( Ps:KorePatterns ) ), _)) L)
    => (Ps =/=K .KorePatterns andBool appConj(Ps)) andThenBool heldSplitStated(L)
  rule heldSplitStated(ListItem(stated(_, \exists { _:KoreSort } ( `kore'ElemVar`(V:KoreId, S:KoreSort) , \equals { _:KoreSort , _:KoreSort } ( `kore'ElemVar`(V, S) , T:KorePattern ) ), _)) L)
    => appTerm(T, true) andThenBool heldSplitStated(L)
  rule heldSplitStated(ListItem(stated(_, \exists { _:KoreSort } ( `kore'ElemVar`(V:KoreId, S:KoreSort) , \equals { _:KoreSort , _:KoreSort } ( T:KorePattern , `kore'ElemVar`(V, S) ) ), _)) L)
    => appTerm(T, true) andThenBool heldSplitStated(L)
    requires T =/=K `kore'ElemVar`(V, S)
  rule heldSplitStated(_) => false [owise]
  rule appConj(.KorePatterns) => true
  rule appConj(`kore'Patterns`(\and { _:KoreSort } ( Qs:KorePatterns ), Ps:KorePatterns))
    => (Qs =/=K .KorePatterns andBool appConj(Qs)) andThenBool appConj(Ps)
  rule appConj(`kore'Patterns`(P:KorePattern, Ps:KorePatterns)) => appTerm(P, true) andThenBool appConj(Ps) [owise]
  rule heldLawFree(At, `kore'App`(G:KoreSymbolId, _:KoreSorts, Ps:KorePatterns)) => appLawFree(At, G) andBool heldLawFreeAll(At, Ps)
  rule heldLawFree(_, _) => true [owise]
  rule heldLawFreeAll(_, .KorePatterns) => true
  rule heldLawFreeAll(At, `kore'Patterns`(P:KorePattern, Ps:KorePatterns)) => heldLawFree(At, P) andBool heldLawFreeAll(At, Ps)
  rule heldLitArgs(At, `kore'App`(F:KoreSymbolId, Ss:KoreSorts, Ps:KorePatterns), `kore'App`(F2:KoreSymbolId, Ss2:KoreSorts, Qs:KorePatterns))
    => F ==K F2 andBool Ss ==K Ss2 andBool heldLitPairs(At, Ps, Qs, false)
  rule heldLitArgs(_, _, _) => false [owise]
  rule heldLitPairs(_, .KorePatterns, .KorePatterns, B:Bool) => B
  rule heldLitPairs(At, `kore'Patterns`(P:KorePattern, Ps:KorePatterns), `kore'Patterns`(Q:KorePattern, Qs:KorePatterns), B:Bool)
    => #if sameReadTerm(At, P, Q) #then heldLitPairs(At, Ps, Qs, B)
       #else heldLitsApart(At, P, Q) andThenBool heldLitPairs(At, Ps, Qs, true) #fi
  rule heldLitPairs(_, _, _, _) => false [owise]
  rule heldLitsApart(At, \dv { S:KoreSort } ( L:KoreString ), \dv { S2:KoreSort } ( L2:KoreString ))
    => S ==K S2 andBool heldWits(At, S) =/=K .List andBool litOf(At, S, L) =/=K dvLitNone andBool litOf(At, S, L2) =/=K dvLitNone
       andBool litOf(At, S, L) =/=K litOf(At, S, L2)
  rule heldLitsApart(_, _, _) => false [owise]
  rule splitTaken(split(_, _, _)) => true
  rule splitTaken(_) => false [owise]
  // U with each held \dv replaced by the I-th witness of its sort (the last where it has fewer).
  rule heldSub(At, `kore'App`(F:KoreSymbolId, Ss:KoreSorts, Ps:KorePatterns), I) => `kore'App`(F, Ss, heldSubAll(At, Ps, I))
  rule heldSub(At, \dv { S:KoreSort } ( L:KoreString ), I)
    => #if heldDv(At, S, L) #then heldWit(S, L, heldWits(At, S), I) #else \dv { S } ( L ) #fi
  rule heldSub(_, P:KorePattern, _) => P [owise]
  rule heldSubAll(_, .KorePatterns, _) => .KorePatterns
  rule heldSubAll(At, `kore'Patterns`(P:KorePattern, Ps:KorePatterns), I) => `kore'Patterns`(heldSub(At, P, I), heldSubAll(At, Ps, I))
  rule heldWit(S:KoreSort, L:KoreString, ListItem(W:String) Ws:List, I)
    => #if I <=Int 0 orBool Ws ==K .List #then \dv { S } ( koreString(W) ) #else heldWit(S, L, Ws, I -Int 1) #fi
  rule heldWit(S:KoreSort, L:KoreString, _, _) => \dv { S } ( L ) [owise]
  // The witnesses: literals of the sort, elements of its carrier, which its hook fixes.
  rule heldWits(At, S:KoreSort)
    => #if domainSort(At, S, "INT.Int") #then intWits()
       #else #if domainSort(At, S, "BOOL.Bool") #then boolWits()
       #else #if domainSort(At, S, "FLOAT.Float") #then floatWits()
       #else #if domainSort(At, S, "MINT.MInt") #then mintWits(resultWidth(S))
       #else .List #fi #fi #fi #fi
  // MINT.MInt at a sort SortMInt{X} whose X's name writes the width W (t800's by-name, read as
  // resultWidth reads it, rule t800-result-width-by-name): its carrier is the machine integers of W
  // bits (kk:t427-mint-literal-width (1)), which the hook fixes as INT.Int's fixes the integers, so
  // no sentence that never names D bounds it. The witnesses are literals of that sort, in range
  // under every reading of t427's point (0 <= v, 2v < 2^W), so no reading of it is leaned on: 0p<W>
  // and 1p<W> from W = 2, and 2p<W> and 3p<W> too from W = 3. A sort whose width no name writes
  // (a literal's width, (3a), or t800 (8)'s unruled spelling), or of width 1, has none here, and the
  // ticket stays. (MINTCENSUS reads a literal's width at the result-width hooks, sortWidth, section
  // 11; these witnesses do not read it yet: no control holds a \dv no literal of a sort its literals
  // mark.)
  rule mintWit(W, U) => "\"" +String Int2String(U) +String "p" +String Int2String(W) +String "\""
  rule [t423-held-dv-mint-wits]: mintWits(rwN(W)) => ListItem(mintWit(W, 0)) ListItem(mintWit(W, 1)) ListItem(mintWit(W, 2)) ListItem(mintWit(W, 3))
    requires W >=Int 3
  rule mintWits(rwN(W)) => ListItem(mintWit(W, 0)) ListItem(mintWit(W, 1)) requires W ==Int 2
  rule mintWits(_) => .List [owise]
  rule intWits() => ListItem("\"0\"") ListItem("\"1\"") ListItem("\"2\"") ListItem("\"-1\"")
  rule boolWits() => ListItem("\"true\"") ListItem("\"false\"")
  rule floatWits() => ListItem("\"0.0\"") ListItem("\"1.0\"") ListItem("\"2.0\"") ListItem("\"-1.0\"")

  // ---------------------------------------------------------------- 5a'. a held application (UNSTATED2)
  //
  // t423 (7)'s pair at a step whose one successor U is an application F(P1, .., Pn) no sentence
  // bounds (c135: d; c132: k(b); kk:t423-unstated-fact-conditional-end (7)). The missing fact is F's
  // one value at U alone (its Why is ticketUnstated), each Pi is one element by its facts and holds
  // no held \dv, and no reading speaks of F's count: F carries no hook (hook{}("H") as written,
  // symHasNamed), function{}() (the at-most-one
  // of kk:t244-eq-many-valued-no-functional (5)), functional{}(), total{}(), constructor{}() or law
  // attribute (assoc, comm, idem, unit: appLawFree, below), and
  // kk:t400-ctor-functional's test leaves it out (ctorSelected false). The pair, built from any
  // model M of the text: M' is M with two new elements e1 and e2 of U's sort S, F(p1, .., pn) := {e1, e2}
  // at the Pi's elements, and every symbol applied at an argument tuple holding e1 or e2 the empty
  // set. M' satisfies every sentence where the text is of this narrow shape (appStated, appRules,
  // appSortAlone):
  //   - S is declared with no parameter, no hook and no attribute (sort S{} []), so its carrier is
  //     fixed by sentences alone; no symbol but F takes S as an argument sort and none has sort
  //     parameters or is an alias, so the new elements reach no other symbol's value; no symbol of
  //     result sort S carries constructor{}() (kk:t396-ctor-attribute-alone's no junk would bound S);
  //   - every stated sentence is an apart axiom \not(\and(A, B)) of two applications, at most one
  //     holding F, or a one-value axiom \exists(V, \equals(V, t)) of a ground t holding no F, each
  //     side and t built of applications and \dv literals alone (appTerm, below). An apart
  //     axiom only shrinks under M' (the side holding F denotes e1 and e2 there or nothing, the other
  //     side M's elements or nothing); a one-value axiom's t keeps M's value. F's injective{}(), under
  //     kk:t493-injective-attribute-alone's default (one way, no count), holds of M' as of M;
  //   - F occurs in no rewrite axiom's left side, and in a right side only at its top, at arguments
  //     holding no F: every right side keeps a value wherever it had one, so each rewrite axiom holds
  //     with M's transitions, those into F(p1, .., pn) redirected to e1.
  // Two models M1 and M2, alike in every symbol's interpretation, in which T's element steps to e1
  // alone and to e2 alone, satisfy every sentence; e1 and e2 are final in both (heldFinal: every
  // rule's left side apart from U in every model, M1 and M2 among them), so the finals are {e1} and
  // {e2}, under each reading of kk:t03-applied-rule-blocks (the result is defined). That is t423
  // (7)'s pair: the end is undetermined. Where the text has any other sentence (a no-junk axiom,
  // an equation, a one-value axiom with variables) the ticket stays: such a sentence may bound S or
  // F's value, and M' is not shown a model. The alternative, the held application's ticket kept
  // (mutation t423-held-app-ticket), is the removal of rule t423-held-app-undetermined.
  rule [t423-held-app-undetermined]: heldAppEnd(Cx, Rs, Sg, T:KorePattern, `kore'App`(F:KoreSymbolId, .KoreSorts, Ps:KorePatterns), St, So, AR)
    => stepValuesIn(cxFa(Cx), Sg, T) ==K noWhy andBool unknownResids(Sg, T) ==K .List
       andBool freeVars(`kore'App`(F, .KoreSorts, Ps), .Set) ==K .Set
       andBool heldWhyAll(cxFa(Cx), Sg, Ps) ==K noWhy andBool notBool heldSomeAll(cxAt(Cx), Ps)
       andBool headValueAt(cxFa(Cx), F, .KoreSorts, Ps) ==K why(unsupported(ticketUnstated()))
       andBool notBool ctorSelected(cxSy(Cx), cxAt(Cx), F)
       andBool appFreeDecl(cxAt(Cx), So, F, cxSy(Cx)::Map [ F ] orDefault F)
       andBool appSortAlone(cxAt(Cx), cxSy(Cx), F, resultIn(cxSy(Cx)::Map [ F ] orDefault F), symIds(cxAt(Cx)))
       andBool appStated(F, St) andBool appRules(F, AR)
       andBool heldFinal(residResults(Cx, Sg, Rs, `kore'App`(F, .KoreSorts, Ps)))
    requires F in_keys(cxSy(Cx))
  rule heldAppEnd(_, _, _, _, _, _, _, _) => false [owise]
  rule appFreeDecl(At, So, F:KoreSymbolId, sym(.KoreSortVars, _:KoreSorts, R:KoreSort, _:Bool))   // either keyword (KEYWORD-UNREAD)
    => appSortFree(At, So, R)
       andBool notBool fnAttr(At, F) andBool notBool symHas(At, F, #token("functional", "KoreId"))
       andBool notBool symHas(At, F, #token("total", "KoreId")) andBool notBool symHas(At, F, #token("constructor", "KoreId"))
       andBool notBool hookForm(At, F) andBool notBool symHas(At, F, #token("sortInjection", "KoreId"))   // hook's form (ATTRFORM-2)
       andBool appLawFree(At, F)
  rule appFreeDecl(_, _, _, _) => false [owise]
  // F carries no law attribute (DEEPREVIEW K122, K24-01, K25-01): kk:t406-ctor-algebraic-attribute
  // [ruling.kore] (5) adds a convention's law at a symbol whose declaration carries assoc{}(),
  // comm{}() or idem{}(), keyed on the attribute alone, and kk:t100-ctor-unit adds the unit law at
  // unit{}(). Such a law may bound F's value at the held tuple (idem: F(b, b) is at most b's
  // element) or tie it to another tuple's (comm: F(a, b) and F(b, a) are one set), and M' above
  // sets F freely, so M' is not shown a model; the ticket stays. assoc alone keeps the pair (F
  // empty off the held tuples satisfies it at M'), but no reader here shows that M, and the
  // attribute is left out with the others, which only withholds the verdict.
  rule [t423-held-app-law-free]: appLawFree(At, F:KoreSymbolId)
    => notBool (convNamed(At, F) orBool unitAttr(At, F))
  rule appSortFree(At, So, `kore'Sort'App`(N:KoreId, .KoreSorts))
    => {So:Map [ N ]}:>SortDecl ==K srt(.KoreSortVars, false) andBool sortValueless(At, N)   // no hook{}("H"), no hasDomainValues{}() (A2R-02, A2RR-01)
    requires N in_keys(So)
  rule appSortFree(_, _, _) => false [owise]
  rule appSortAlone(_, _, _, _, .List) => true
  rule appSortAlone(At, Sy, F:KoreSymbolId, S:KoreSort, ListItem(G:KoreSymbolId) Gs)
    => appAloneDecl(At, Sy, F, S, G, Sy:Map [ G ] orDefault G, Gs)
    requires G in_keys(Sy)
  rule appSortAlone(_, _, _, _, _) => false [owise]
  rule appAloneDecl(At, Sy, F:KoreSymbolId, S:KoreSort, G:KoreSymbolId, Sd:SymDecl, Gs:List)
    => (G ==K F orBool appOther(At, G, S, Sd)) andThenBool appSortAlone(At, Sy, F, S, Gs)
  // An entry that is no SymDecl answers as an absent key does, false (CASTS1B, k-rust-a8's ruling 1
  // of 2026-12-04; G ==K F would otherwise carry on). No text reaches it: the symbol map's writer
  // invariant beside readSentence.
  rule appAloneDecl(_, _, _, _, _, _, _) => false [owise]
  rule appOther(At, G:KoreSymbolId, S:KoreSort, sym(.KoreSortVars, As:KoreSorts, R:KoreSort, _))
    => notBool sortIn(S, As) andBool (R =/=K S orBool notBool symHas(At, G, #token("constructor", "KoreId")))
  // ENDKIND3 (c1583, Astra VENDKIND-11): a symbol with sort parameters stands for its instances
  // (kk:t454 [ruling.kore] (2)). S is a sort application with no argument (appSortFree), so an instance's
  // argument or result is S only where the declaration writes S there or a bare sort variable; a sort
  // application over a variable (SortM{W}) is never S. Where no argument can be S and the result can be S
  // only on a symbol without constructor{}(), no instance reads S or builds it, as for G without
  // parameters (uv{W}(SortM{W}) : SortInt).
  rule appOther(At, G:KoreSymbolId, S:KoreSort, sym(Vs:KoreSortVars, As:KoreSorts, R:KoreSort, _))
    => notBool sortCanIn(S, As) andBool (notBool sortCan(S, R) orBool notBool symHas(At, G, #token("constructor", "KoreId")))
    requires Vs =/=K .KoreSortVars
  rule appOther(_, _, _, _) => false [owise]   // an alias
  rule sortCan(S:KoreSort, `kore'Sort'App`(N:KoreId, Ss:KoreSorts)) => S ==K `kore'Sort'App`(N, Ss)
  rule sortCan(_, _) => true [owise]   // a sort variable
  rule sortCanIn(_, .KoreSorts) => false
  rule sortCanIn(S:KoreSort, `kore'Sorts`(A:KoreSort, As:KoreSorts)) => sortCan(S, A) orBool sortCanIn(S, As)
  rule sortIn(_, .KoreSorts) => false
  rule sortIn(S:KoreSort, `kore'Sorts`(A:KoreSort, As:KoreSorts)) => S ==K A orBool sortIn(S, As)
  rule appStated(_, .List) => true
  rule appStated(F:KoreSymbolId, ListItem(stated(_, P:KorePattern, _)) L) => appSentence(F, oneValFirst(P)) andThenBool appStated(F, L)   // either operand order (EQORD, oneValFirst, section 5b)
  rule appStated(_, _) => false [owise]
  // R8A-06: nesting does not change the intersection (kk:t745 (2), (3)(a)).
  // The witness above still needs two applications with F on at most one side.
  rule appSentence(F:KoreSymbolId, \not { _:KoreSort } ( P:KorePattern )) => appApartPair(F, conjOf(P))
  rule appApartPair(F:KoreSymbolId, ListItem(A:KoreApp) ListItem(B:KoreApp))
    => notBool (symIn(F, A) andBool symIn(F, B)) andBool appTerm(A, true) andBool appTerm(B, true)
  rule appApartPair(_, _) => false [owise]
  rule appSentence(F:KoreSymbolId, \exists { _:KoreSort } ( `kore'ElemVar`(V:KoreId, S:KoreSort) ,
         \equals { _:KoreSort , _:KoreSort } ( `kore'ElemVar`(V, S) , `kore'App`(G:KoreSymbolId, Gs:KoreSorts, As:KorePatterns) ) ))
    => freeVars(`kore'App`(G, Gs, As), .Set) ==K .Set andBool notBool symIn(F, `kore'App`(G, Gs, As))
       andBool appTerm(`kore'App`(G, Gs, As), false)
  rule appSentence(_, _) => false [owise]
  // A sentence's terms are applications and \dv literals all the way down, and element variables at
  // the apart form (its K0) (DEEPREVIEW K122, K24-02): a predicate or connective inside an argument
  // (h(\floor(\or(a(), b())))) may bound S's carrier, which M''s new elements would then leave
  // outside the term's value (an application at the empty set is empty), so the sentence would
  // fail at M'; such a sentence keeps the ticket.
  rule [t423-held-app-terms-only]: appTerm(`kore'App`(_:KoreSymbolId, _:KoreSorts, Ps:KorePatterns), V:Bool) => appTerms(Ps, V)
  rule appTerm(\dv { _:KoreSort } ( _:KoreString ), _) => true
  rule appTerm(`kore'ElemVar`(_:KoreId, _:KoreSort), V:Bool) => V
  rule appTerm(_, _) => false [owise]
  rule appTerms(.KorePatterns, _) => true
  rule appTerms(`kore'Patterns`(P:KorePattern, Ps:KorePatterns), V:Bool) => appTerm(P, V) andThenBool appTerms(Ps, V)
  rule appRules(_, .List) => true
  rule appRules(F:KoreSymbolId, ListItem(heldRule(_, _, L:KorePattern, R:KorePattern, _)) Rs)
    => (notBool symIn(F, L) andBool appRight(F, R)) andThenBool appRules(F, Rs)
  rule appRules(_, _) => false [owise]
  rule appRight(F:KoreSymbolId, `kore'App`(G:KoreSymbolId, _:KoreSorts, Ps:KorePatterns)) => notBool symInList(F, patList(Ps))
    requires G ==K F
  rule appRight(F:KoreSymbolId, R:KorePattern) => notBool symIn(F, R) [owise]
  rule symIn(F:KoreSymbolId, `kore'App`(G:KoreSymbolId, _:KoreSorts, _:KorePatterns)) => true requires G ==K F
  rule symIn(F:KoreSymbolId, P:KorePattern) => symInList(F, subPatterns(P)) [owise]
  rule symInList(_, .List) => false
  rule symInList(F:KoreSymbolId, ListItem(P:KorePattern) L) => symIn(F, P) orBool symInList(F, L)
  rule symInList(F:KoreSymbolId, ListItem(_) L) => symInList(F, L) [owise]

  // ---------------------------------------------------------------- 5a''. a held application at a held start (UNSTATED3)
  //
  // Section 5a''s pair where the start T is itself an application of F that lacks its one value
  // (c442: T = inj{S,T}(a), U = inj{S,T}(b), the rewrite axiom inj(a) => inj(b), no subsort
  // sentence written; kk:t423-unstated-fact-conditional-end (7)). The shape:
  //   - T = F{Ss}(A1, .., An) and U = F{Ss}(P1, .., Pn), ground, at one instance; each Ai and Pi is
  //     one element by its facts and holds no held \dv and no F; F's one value is the only missing
  //     fact at both (its Why ticketUnstated, at A and at P); at some position i, Ai and Pi are apart
  //     (match), so in every model the two argument tuples differ (appStart, argsApart).
  //   - The text is of section 5a''s narrow shape (appStated, appSortAlone, appSortFree; F carries no
  //     hook, function{}(), functional{}(), total{}(), constructor{}() or law attribute (appLawFree:
  //     comm{}() makes F(a, b) and F(b, a) one set, so a rule F(a, b) => F(b, a) reaches no final in
  //     any model, K25-01); kk:t400-ctor-functional's
  //     test leaves F out), except that F may have sort parameters and carry sortInjection{}()
  //     (appStartDecl). That attribute adds nothing here where the text's subsort relation is empty
  //     (subPairs, below): kk:t399-inj-coherence-convention's conventions hold along the written
  //     relation only ([ruling] (3); kk:t413-inj-no-subsort-pair [ruling] (2), (3)), so at every
  //     instance F is a symbol as any other, whose facts are the written sentences.
  //     MINTCENSUS2 (REV3-02): the relation is the pairs of every attribute subsort{A, B}() the text
  //     writes, on any axiom (t413 (3)), whatever the axiom's form. appStated reads a sentence's
  //     pattern and not its attributes, and admits a ground one-value axiom, so a subsort{A, B}()
  //     written there (or on a rewrite axiom) is a pair the shape check does not see. Such a pair
  //     brings t399's triangle and one-to-one in (t399 [ruling.kore] (5)), which can bound F's value
  //     (A < B < C makes inj{A,C}(a) = inj{B,C}(inj{A,B}(a)), and an apart axiom can empty
  //     inj{A,B}), so M' is not shown a model. The premise is read from the attributes themselves:
  //     subPairs over the stated sentences and every rewrite axiom finds no pair.
  //     MINTCENSUS3 (VMINT-09): or no pair the conventions read at F{Ss}. M' changes F at the
  //     instance Ss alone. t399 [ruling.kore] (5) adds, at a chain A < B < C of the closed relation,
  //     a sentence at the instances (B, C), (A, B) and (A, C), and at a pair A < B one at (A, B):
  //     every instance a convention sentence names is a pair of the closed relation. So where Ss is
  //     two ground sorts (S, T) and (S, T) is not in the closure of the written pairs (unitSubOf's,
  //     every pair ground), no convention sentence names F{S, T}: each holds in M' as in M, and the
  //     pair (U, V) of a sentence that touches neither keeps the proof. Any other Ss, a pair with a
  //     sort variable, or (S, T) in the closure (directly or by a chain, S < U < T) keeps the ticket.
  //   - The rewrite axioms (appStartRules): F occurs in a right side only at its top at arguments
  //     holding no F (appRight); a left side holding F is F{Ss}(A'1, .., A'n) itself, ground, its
  //     arguments holding no F (appLeftShape). At the step's sort (appStepRules) each left side is T
  //     itself with right side U and no requires, or F{Ss} at arguments apart from both T's and U's
  //     at some position each (appLeftApart), or holds no F and is apart from T and from U (match).
  // The pair, from any model M of the text: M' is M with three new elements e0, e1 and e2 of U's
  // sort, F{Ss} := {e0} at A's elements and {e1, e2} at P's, and every symbol applied at a tuple
  // holding a new element the empty set; M''s transitions are defined anew, each element of a left
  // side where its rule applies (kk:t02-step-successors's restrictions read in M') stepping into
  // that rule's right side. M' satisfies every sentence:
  //   - an apart axiom: its side holding F denotes M's elements or new ones (no symbol but F takes
  //     U's sort, and F at a new element is empty), its other side M's elements alone, which it
  //     denoted in M, so the two still share none;
  //   - a one-value axiom: its ground t, of applications and \dv literals alone (appTerm), holds no F
  //     and keeps M's value;
  //   - a rewrite axiom and t02's conventions: F at any tuple other than A's and P's keeps M's value,
  //     so a left side apart from A's and P's keeps M's elements; a right side holding F at its top
  //     is defined wherever it was in M (F at A's and P's is nonempty in M'); the transitions are
  //     defined from M''s own left and right sides.
  // e0 is in the left side T alone (every other is apart from T), whose right side is U; e1 and e2
  // are in no left side (each is apart from U, or F at arguments apart from P's, which keeps M's
  // elements). So M1 and M2, alike in every symbol's interpretation, e0 stepping to e1 alone in one
  // and to e2 alone in the other, satisfy every sentence, and their finals from T are {e1} and {e2}:
  // t423 (7)'s pair, under each reading of kk:t03-applied-rule-blocks (the result is defined) and of
  // kk:t400-ctor-functional (F is not in its test; at-least-one only widens the models M is drawn
  // from). The end is undetermined. The alternative, the held start's ticket kept (mutation
  // t423-held-app-start-ticket), is the removal of rule t423-held-app-start-undetermined.
  rule [t423-held-app-start-undetermined]: heldAppStartEnd(Cx, Rs, Sg, T:KorePattern, `kore'App`(F:KoreSymbolId, Ss:KoreSorts, Ps:KorePatterns), St, So, AR)
    => unknownResids(Sg, T) ==K .List
       andBool appStart(Cx, Sg, T, F, Ss, Ps)
       andBool freeVars(`kore'App`(F, Ss, Ps), .Set) ==K .Set
       andBool heldWhyAll(cxFa(Cx), Sg, Ps) ==K noWhy andBool notBool heldSomeAll(cxAt(Cx), Ps)
       andBool notBool symInList(F, patList(Ps))
       andBool headValueAt(cxFa(Cx), F, Ss, Ps) ==K why(unsupported(ticketUnstated()))
       andBool notBool ctorSelected(cxSy(Cx), cxAt(Cx), F)
       andBool appStartDecl(cxAt(Cx), So, F, cxSy(Cx)::Map [ F ] orDefault F, Ss)
       andBool appSortAlone(cxAt(Cx), cxSy(Cx), F, instResult(cxSy(Cx)::Map [ F ] orDefault F, Ss), symIds(cxAt(Cx)))
       andBool appStated(F, St) andBool heldSubFree(Ss, writtenPairs(cxAt(Cx)), theoryClosure(cxAt(Cx)))   // no subsort pair the conventions read at F{Ss} (MINTCENSUS2, MINTCENSUS3, above)
       andBool appStartRules(F, Ss, AR)
       andBool appStepRules(Cx, F, Ss, T, `kore'App`(F, Ss, Ps), Rs)
    requires F in_keys(cxSy(Cx))
  rule heldAppStartEnd(_, _, _, _, _, _, _, _) => false [owise]
  // MINTCENSUS3 (VMINT-09, above): the written pairs leave F{Ss} out of every convention sentence.
  rule heldSubFree(_, .List, _) => true
  rule heldSubFree(`kore'Sorts`(S:KoreSort, `kore'Sorts`(T:KoreSort, .KoreSorts)), Ps:List, Rel:Set)
    => sortGround(S) andBool sortGround(T) andBool pairsGround(Ps)
       andBool notBool subBelow(S, T) in Rel
    requires Ps =/=K .List
  rule heldSubFree(_, _, _) => false [owise]
  rule pairsGround(.List) => true
  rule pairsGround(ListItem(subPair(A:KoreSort, B:KoreSort)) L) => sortGround(A) andBool sortGround(B) andBool pairsGround(L)
  rule pairsGround(_) => false [owise]
  rule sortGround(`kore'Sort'App`(_:KoreId, Ss:KoreSorts)) => sortsGround(Ss)
  rule sortGround(_) => false [owise]   // a sort variable
  rule sortsGround(.KoreSorts) => true
  rule sortsGround(`kore'Sorts`(S:KoreSort, Ss:KoreSorts)) => sortGround(S) andBool sortsGround(Ss)
  rule appStart(Cx, Sg, `kore'App`(G:KoreSymbolId, Gs:KoreSorts, As:KorePatterns), F:KoreSymbolId, Ss:KoreSorts, Ps:KorePatterns)
    => G ==K F andBool Gs ==K Ss
       andBool freeVars(`kore'App`(G, Gs, As), .Set) ==K .Set
       andBool heldWhyAll(cxFa(Cx), Sg, As) ==K noWhy andBool notBool heldSomeAll(cxAt(Cx), As)
       andBool notBool symInList(F, patList(As))
       andBool headValueAt(cxFa(Cx), F, Ss, As) ==K why(unsupported(ticketUnstated()))
       andBool argsApart(cxFa(Cx), As, Ps)
  rule appStart(_, _, _, _, _, _) => false [owise]
  rule appStartDecl(At, So, F:KoreSymbolId, sym(Vs:KoreSortVars, As:KoreSorts, R:KoreSort, K:Bool), Ss:KoreSorts)   // either keyword (KEYWORD-UNREAD)
    => appSortFree(At, So, instResult(sym(Vs, As, R, K), Ss))
       andBool notBool fnAttr(At, F) andBool notBool symHas(At, F, #token("functional", "KoreId"))
       andBool notBool symHas(At, F, #token("total", "KoreId")) andBool notBool symHas(At, F, #token("constructor", "KoreId"))
       andBool notBool hookForm(At, F)   // hook's form (ATTRFORM-2)
       andBool appLawFree(At, F)
  rule appStartDecl(_, _, _, _, _) => false [owise]
  rule argsApart(Fa, `kore'Patterns`(A:KorePattern, As:KorePatterns), `kore'Patterns`(P:KorePattern, Ps:KorePatterns))
    => match(Fa, A, P) ==K apart orBool argsApart(Fa, As, Ps)
  rule argsApart(_, _, _) => false [owise]
  rule appStartRules(_, _, .List) => true
  rule appStartRules(F:KoreSymbolId, Ss:KoreSorts, ListItem(heldRule(_, _, L:KorePattern, R:KorePattern, _)) Rs)
    => ((notBool symIn(F, L) orBool appLeftShape(F, Ss, L)) andBool appRight(F, R)) andThenBool appStartRules(F, Ss, Rs)
  rule appStartRules(_, _, _) => false [owise]
  rule appLeftShape(F:KoreSymbolId, Ss:KoreSorts, `kore'App`(G:KoreSymbolId, Gs:KoreSorts, As:KorePatterns))
    => G ==K F andBool Gs ==K Ss andBool freeVars(`kore'App`(G, Gs, As), .Set) ==K .Set andBool notBool symInList(F, patList(As))
  rule appLeftShape(_, _, _) => false [owise]
  rule appStepRules(_, _, _, _, _, .List) => true
  rule appStepRules(Cx, F:KoreSymbolId, Ss:KoreSorts, T:KorePattern, U:KorePattern, ListItem(rl(_, L:KorePattern, R:KorePattern)) Rs)
    => appStepRule(Cx, F, Ss, T, U, L, R) andThenBool appStepRules(Cx, F, Ss, T, U, Rs)
  rule appStepRules(_, _, _, _, _, _) => false [owise]
  rule appStepRule(Cx, F:KoreSymbolId, Ss:KoreSorts, T:KorePattern, U:KorePattern, L:KorePattern, R:KorePattern)
    => (sameReadTerm(cxAt(Cx), L, T) andThenBool sameReadTerm(cxAt(Cx), R, U))
       orBool appLeftApart(cxFa(Cx), F, Ss, T, U, L)
       orBool (notBool symIn(F, L) andBool match(cxFa(Cx), lhsTerm(L), T) ==K apart andBool match(cxFa(Cx), lhsTerm(L), U) ==K apart)
  rule appLeftApart(Fa, F:KoreSymbolId, Ss:KoreSorts, `kore'App`(_:KoreSymbolId, _:KoreSorts, As:KorePatterns), `kore'App`(_:KoreSymbolId, _:KoreSorts, Ps:KorePatterns),
         `kore'App`(G:KoreSymbolId, Gs:KoreSorts, Bs:KorePatterns))
    => G ==K F andBool Gs ==K Ss andBool argsApart(Fa, Bs, As) andBool argsApart(Fa, Bs, Ps)
  rule appLeftApart(_, _, _, _, _, _) => false [owise]

  // ---------------------------------------------------------------- 5b. conditioned ends (CONDNF)
  //
  // Where an undecided verdict of the step at a term T is a ground left side L against T (several:
  // below), and the verdict rests on which element T is (an unnamed value or a residual
  // inspected, silentAnswer: kk:t13-fn-no-equation's rest, kk:t14-total-no-equation's unnamed
  // value) or on an apart or one-way fact no sentence states (kk:t423-unstated-fact-
  // conditional-end (6)(ii); the apart fact of two heads, or below a shared head the one-way
  // fact of a symbol), the theory leaves undecided whether T is in L. That needs the sentences
  // that could state the fact read: where the verdict rests on a fact of a hooked symbol, whose
  // hook's equations kore.k does not read for it, the theory may decide it, and the ticket stands
  // ([t423-condnf-read], below; c1784). T is a state, at most one
  // element (the step's one-value facts; a residual of unknown definedness none or one), and L is
  // ground, so in each model either every element of T is in L or none is: T meets L exactly where
  // \ceil(\and(L, T)) holds, and lies outside it exactly where it does not. So the run goes on
  // from T twice (rule [t423-condnf-split]), and the finals are the union of the two runs' finals:
  //   - L not taken: T cut by L, the state's own condition (../SCHEMA.md 2.3, CONDNF, W1:
  //     \and{S}(T, \not{S}(L))); the rule is apart from T there. Where T is then final, that is the
  //     final (rule [t423-condnf-final]). Where T steps by another rule, the cut stands beside
  //     each successor as a predicate, \not{S}(\ceil{S, S}(\and{S}(L, T))), "T shares no element
  //     with L" (k-rust-a8's spelling, 2026-11-29): the predicate form of W1's cut, true in exactly
  //     the models the branch stands for, and carried with the state's other predicates
  //     ([t13-condnf-cut-steps]);
  //   - L taken: the predicate \ceil{S, S}(\and{S}(L, T)) (W2), carried to every state reached from
  //     T ([t13-condnf-successors]); under it L matches T, at the empty valuation, since T has at
  //     most one element and meets L ([t14-condnf-decided]). A state is its term with its
  //     conditions, and is seen once as such, so a successor that is the same term under the same
  //     predicate (c13: f(c) steps to f(c) again where f(c) is d's) is a state seen.
  // The condition is the meaning of the inspection; kore.k computes no fact of the text for it. The
  // finals are written in CONDNF's normal form (condFinal): the state, then its conditions, the
  // operands of each \and in SCHEMA 2.3's order (patOrder, section 13), one operand alone written
  // as itself (A6); the residual's definedness is not written (absorption).
  // A requires the theory leaves undecided (W3, rules [t14-condreq-verdict], [t14-condreq-split]):
  // where the step's one undecided verdict is a rule's requires, judged at the valuation Th of its
  // term part's match (judgeReqs, section 5), and the judgment rests on a value matched against a
  // literal (dvMatch's ticket: the requires \equals(g, \dv) where g is one element no sentence
  // names, kk:t14-total-no-equation's unnamed value, as cases/c42-total-no-equation's even(3)),
  // the rule applies exactly where its requires holds (kk:t01-rule-applies), and the requires
  // instantiated by Th, P, is a predicate: in each model it holds or it does not, whichever
  // element T is. So the run goes on from T twice, under P and under \not{S}(P), both predicates
  // carried to every successor (unlike W1's cut): under P the rule's verdict is matched at Th
  // ([t14-condreq-taken]), under \not{S}(P) apart ([t14-condreq-cut]); nothing is evaluated for
  // either. P is the axiom's own predicate, its sides in SCHEMA 2.3's order (E1; reqInst).
  // Several undecided verdicts where the number bears, each a ground left side split on as above
  // ([t14-condnf-each]): each is a predicate that holds or not in each model (the predicates need
  // not be independent: two may exclude each other, and a branch assuming both has no model, so it
  // denotes nothing; each split is exhaustive, P or \not{S}(P), so the union of the branches'
  // conditioned finals is the end, and nothing else a branch derives is lifted to the run:
  // [t836-branch-no-model-dropped], DEEPREVIEW K227), so the run splits on one and asks T again under the new condition, where the others
  // are still undecided and split in turn (c26: m against g(f(c)), then g(b) against it). A left
  // side with T's head is split on as one with another head: T is at most one element and L is
  // ground, so the argument above does not read the heads.
  // A left side with variables whose right side holds none of them is split on, alone or beside
  // other left sides split on ([t423-condnf-var-split], [t423-condnf-var-several]), its variables bound by
  // \exists in the conditions ([t423-condnf-bound]; c640: Q(a, a) against L(X, Y) => c), and in
  // the cut its successors carry where the cut state steps by another rule
  // ([t423-condnf-var-cut-steps]; c1990).
  // Kept as the verdict's ticket: another undecided verdict where the number bears beside one that
  // is not split on (openVerdicts, splitCount), or beside W3's; a left side with variables whose
  // right side names one of them; a requires (but
  // W3's); a verdict that rests on a fact of a hooked symbol ([t423-condnf-read]: the hook's
  // equations, which kore.k does not read for it, may state it; c1784, r|->'s one-way fact); a
  // verdict a sentence no reader takes may bear on ([t423-condnf-unread]; c99's no-junk
  // \or and c1660's family's k(c) = a, FLOW.toml's SPLITGATE2 waivers); and a verdict that rests on another fact (a one-value fact, an overload family's ticket
  // unsupported:overload-uncovered). A one-way fact no sentence states is split on as an apart fact is (KDC26,
  // below a shared head). The current state's conditions ride in the readings as pCond, which
  // only this section reads; a run where no split was made never holds it.
  rule condsOf(Sg) => {Sg [ pCond ] orDefault noConds}:>CondSet

  // A state under conditions: its conditions are the readings' pCond while it is judged. A term the
  // search holds bare while a run holds conditions (a fork's term explored again, stepAt) is the
  // current state's; it is queued, never seen, bare (the states seen are cst's, condSeen).
  // The readings it is judged under are its branch's: the forks' marks made in another branch are
  // dropped (branchSg, section 8, [presid-branch-scope]).
  rule <k> visitQueue(Cx, Rs, Sg, ListItem(cst(T:KorePattern, C:CondSet)) Q, Seen, Fs, FL)
        => judging(Cx, Rs, branchSg(Sg, C), T, judgeReqs(Cx, branchSg(Sg, C), condResults(Cx, branchSg(Sg, C), Rs, T)), Q, Seen, Fs, FL) ... </k>
    requires freeVars(T, .Set) ==K .Set
  // A state under conditions that holds the start's free variables (section 4b: the split of
  // [ng-split-verdict-varies], or a successor of one of its branches): its verdicts under its
  // conditions (condResults), read by section 4b's guards as a bare free state's are (ngJudged,
  // ngSteps): stepped, or final ([t423-condnf-final], its finals keeping the start's variables'
  // names, condAlpha), only where its step is the same at every valuation the conditions leave;
  // split again where [ng-split-verdict-varies] takes the one open verdict; else the ticket.
  rule [ng-cond-state-guarded]: <k> visitQueue(Cx, Rs, Sg, ListItem(cst(T:KorePattern, C:CondSet)) Q, Seen, Fs, FL)
        => ngJudged(Cx, Rs, branchSg(Sg, C), T, condResults(Cx, branchSg(Sg, C), Rs, T), Q, Seen, Fs, FL) ... </k>
    requires freeVars(T, .Set) =/=K .Set
  rule <k> visitQueue(Cx, Rs, Sg, ListItem(T:KorePattern) Q, Seen, Fs, FL)
        => visitQueue(Cx, Rs, Sg, ListItem(cst(T, condsOf(Sg))) Q, Seen, Fs, FL) ... </k>
    requires pCond in_keys(Sg) andBool freeVars(T, .Set) ==K .Set
  // A bare term that holds a free variable of the start (section 4b) while a run holds conditions (a
  // fork's term explored again) is not built: unsupported:nonground. A queued one is made a state
  // under conditions at the first split (condQueue) and read by section 4b's guards
  // ([ng-cond-state-guarded]).
  rule <k> visitQueue(_, _, Sg, ListItem(T:KorePattern) _, _, _, _) => ended(stopEnd(unsupported(ticketNonGround()))) ... </k>
    requires pCond in_keys(Sg) andBool freeVars(T, .Set) =/=K .Set

  // The verdicts at a state under conditions: a ground left side with no requires that the state's
  // predicates say it meets is matched ([t14-condnf-decided]), one it is cut by, or whose cut a
  // predicate carries (\not of the same \ceil, condCarry), is apart; every other verdict is the
  // search's (residResults).
  rule condResults(_, _, .List, _) => .List
  rule condResults(Cx, Sg, ListItem(rl(I, L:KorePattern, R:KorePattern)) Rs, T:KorePattern) => condRes(condsOf(Sg), Cx, Sg, I, L, R, T) condResults(Cx, Sg, Rs, T)
  rule condResults(Cx, Sg, ListItem(_) Rs, T:KorePattern) => condResults(Cx, Sg, Rs, T) [owise]
  rule [t14-condnf-decided]: condRes(conds(S:KoreSort, Ps, _, _), _, _, I, L:KorePattern, R:KorePattern, T:KorePattern) => ListItem(res(I, matched(.Map), R))
    requires condTaken(L) andBool condRhsOk(L, R) andBool condHas(Ps, condMeet(S, lhsTerm(L), T))
  rule [t13-condnf-cut-apart]: condRes(conds(S:KoreSort, Ps, Ns, _), _, _, I, L:KorePattern, R:KorePattern, T:KorePattern) => ListItem(res(I, apart, R))
    requires condTaken(L) andBool notBool condHas(Ps, condMeet(S, lhsTerm(L), T))
     andBool (condCutHas(S, Ns, lhsTerm(L)) orBool condHas(Ps, \not { S } ( condMeet(S, lhsTerm(L), T) )))
  rule condRes(_, Cx, Sg, I, L:KorePattern, R:KorePattern, T:KorePattern) => residResults(Cx, Sg, ListItem(rl(I, L, R)), T) [owise]
  // W3: a rule with a requires whose term part matches T at Th, and whose requires instantiated
  // by Th (or its \not) is one of the state's predicates.
  rule condRes(conds(S:KoreSort, Ps, _, _), Cx, Sg, I, L:KorePattern, R:KorePattern, T:KorePattern)
    => condReqRes(Cx, Sg, I, L, R, T, condReqAt(Ps, S, lhsReq(L), oneBind(cxFa(Cx), L, R, match(cxFa(Cx), lhsTerm(L), T))))
    requires lhsReq(L) =/=K noReq
  rule condReqAt(Ps, S:KoreSort, req(Q:KorePattern), matched(Th)) => condReqBy(Ps, S, reqInst(Th, Q), Th)
  rule condReqAt(_, _, _, _) => crOpen [owise]
  rule condReqBy(Ps, _, reqEq(_, P:KorePattern), Th) => crTaken(Th) requires listHas(Ps, P)
  rule condReqBy(Ps, S:KoreSort, reqEq(_, P:KorePattern), _) => crCut requires notBool listHas(Ps, P) andBool listHas(Ps, \not { S } ( P ))
  rule condReqBy(_, _, _, _) => crOpen [owise]
  rule [t14-condreq-taken]: condReqRes(_, _, I, _, R:KorePattern, _, crTaken(Th)) => ListItem(res(I, matched(Th), R))
  rule [t14-condreq-cut]: condReqRes(_, _, I, _, R:KorePattern, _, crCut) => ListItem(res(I, apart, R))
  rule condReqRes(Cx, Sg, I, L:KorePattern, R:KorePattern, T:KorePattern, crOpen) => residResults(Cx, Sg, ListItem(rl(I, L, R)), T)

  // A requires instantiated (W3): \equals{S1, S2}(A, B) at the valuation Th, its two sides in SCHEMA
  // 2.3's order (E1, patOrder; an order it does not tell keeps the written one), S2 the rule's
  // sort. Another form (\top, the owise rule's) is none. The sides are terms, which bind nothing, so
  // each is its own key (noKey), and a free variable of the start in one is ordered by its name
  // (lane ORDERVAR: \equals(X, Y) and \equals(Y, X) are one predicate).
  rule reqInst(Th, \equals { S1:KoreSort , S2:KoreSort } ( A:KorePattern , B:KorePattern ))
    => reqEqBy(S1, S2, opsSort(noKey, ListItem(subst(Th, A)) ListItem(subst(Th, B))), subst(Th, A), subst(Th, B))
  // By t746 (1), membership of a domain value in itself is exactly
  // nonemptiness, including when it denotes several elements. Compare
  // the actual sort and decoded value. No valuation can change a dv.
  rule reqInst(_, \in { K:KoreSort , S:KoreSort } ( \dv { K } ( L:KoreString ) , \dv { K } ( L ) ))
    => reqEq(S, \ceil { K , S } ( \dv { K } ( L ) ))
  // A left side's \ceil conjunct (rule t234-lhs-ceil-read; ledger (9) residue, the review's p17): the
  // rule applies exactly where its operand, at the match's valuation, denotes something
  // (kk:t234-lhs-and-pred [ruling] (1), kk:t746-definedness-equality-membership [ruling] (1)), and
  // \ceil{S1, S2}(A) instantiated by Th is a predicate at the rule's sort S2: in each model it holds
  // or it does not, whichever element T is. So it splits as an \equals requires does: under it the
  // rule is taken, under its \not cut. Where A is a value of unknown definedness (a collection hook's
  // value that drops a held \dv, keptOf's silentAnswer), the run was a ticket where the conditioned
  // end is owed.
  rule [t234-lhs-ceil-split]: reqInst(Th, \ceil { S1:KoreSort , S2:KoreSort } ( A:KorePattern ))
    => reqEq(S2, \ceil { S1 , S2 } ( subst(Th, A) ))
  rule reqInst(_, _) => noReqEq [owise]
  rule reqEqBy(S1:KoreSort, S2:KoreSort, opsOk(ListItem(X:KorePattern) ListItem(Y:KorePattern)), _, _) => reqEq(S2, \equals { S1 , S2 } ( X , Y ))
  rule reqEqBy(S1:KoreSort, S2:KoreSort, _, A:KorePattern, B:KorePattern) => reqEq(S2, \equals { S1 , S2 } ( A , B )) [owise]
  // A left side split on: no requires, and a term (applications over element variables, \dv and
  // constants) each of whose variables is an element variable termVars finds, so that W1's cut and
  // W2's predicate bind them by \exists (condBound, [t423-condnf-bound]). At a left side with
  // variables the match is taken at a valuation nobody names, so the rule is decided matched only
  // where its right side holds no variable (condRhsOk: then subst(.Map, R) is R, the one successor
  // at every valuation the match may take); at a ground left side the valuation is empty, as before.
  rule condTaken(L:KorePattern) => lhsReq(L) ==K noReq andBool listSet(termVars(L, .List)) ==K freeVars(L, .Set)
  rule condRhsOk(L:KorePattern, R:KorePattern) => freeVars(lhsTerm(L), .Set) ==K .Set orBool freeVars(R, .Set) ==K .Set
  rule listHas(.List, _) => false
  rule listHas(ListItem(X) L, Y) => X ==K Y orBool listHas(L, Y)
  rule listHas(_, _) => false [owise]
  // A condition the state already holds, up to a renaming of its bound variables (owed-miss ledger
  // (34), lane SPLITORD's precision lead). W2's predicate \ceil(\and(condBound(L), T)) binds L's
  // variables by \exists, and a pattern denotes the same set under any injective renaming of the
  // variables it binds (kk:t745-propositional-connectives-quantifiers (2): \exists x. P is the union
  // over x's carrier, whatever x is called; tex:727-742). So two left sides one up to such a
  // renaming, r(X, X) and r(Y, Y), have one W2 predicate and one W1 cut, holding in the same models:
  // where the state holds one, the other is decided the same way (taken under the predicate, apart
  // under the cut or the predicate's \not) and is not split on again. Split on again, as before, the
  // branch assuming the predicate and the \not of its renaming has no model, a leaf that denotes
  // nothing (c11604's mixed leaves), and k such left sides build 2^k leaves where one split leaves
  // two. Compared by condAlpha (section 13's renaming of a final's binders, by first binder), each
  // side renamed with the free names of both kept (Xs), so no new name is a free variable's and the
  // start's free variables are compared by name. Equal results are alpha-equivalent patterns only
  // where alphaApply renames under every construct of both: element variables, applications, \and,
  // \not, \ceil, \equals and \exists of an element variable, with \dv, \top and \bottom as leaves
  // (condWalked). Under any other construct a bound variable keeps its written name, so two
  // patterns that bind differently could rename to one (r(X, Y, \or(X, X)) and r(Y, X, \or(X, X))
  // under \exists X, Y, which part at a model k = n /= m of the state r(k, m, n)), and condSame is
  // false there: the test then falls back to K identity (review r17 theory-review, finding JUSTIFY
  // F1). Today lhsGate (kore-hooks.k) keeps every other connective out of a split left side, so the
  // guard changes no answer; it keeps the test sound for a lane that admits one. A cut
  // (Ns) holds a left side whose variables W1 binds (condNots), so cuts are compared bound
  // (condBound). The exact test is tried first, so a run with no renamed twin computes no renaming.
  // The alternatives, each test by K identity alone as before, are the mutations
  // split-condition-renamed-twin-kept (condHas) and split-cut-renamed-twin-kept (condCutHas)
  // (MUTATIONS.toml; each killed by the pair c11604/c12302-split-renamed-left-side-written-alike,
  // relation rename, same_kind: c12302 writes both left sides r(X, X), so it splits once either way,
  // and the mutant's c11604 then answers more leaves). c12301-split-three-renamed-left-sides holds
  // three such left sides: one split where there were 2^3 leaves.
  rule condHas(L:List, P:KorePattern) => listHas(L, P) orElseBool condHasAlpha(L, P)
  rule condHasAlpha(.List, _) => false
  rule condHasAlpha(ListItem(Q:KorePattern) L, P:KorePattern) => condSame(Q, P) orElseBool condHasAlpha(L, P)
  rule condHasAlpha(ListItem(_) L, P:KorePattern) => condHasAlpha(L, P) [owise]
  rule condSame(Q:KorePattern, P:KorePattern)
    => condWalked(Q) andThenBool condWalked(P)
       andThenBool condAlpha(freeNames(Q, .Set) |Set freeNames(P, .Set), Q) ==K condAlpha(freeNames(Q, .Set) |Set freeNames(P, .Set), P)
  rule condWalked(`kore'ElemVar`(_:KoreId, _:KoreSort)) => true
  rule condWalked(`kore'App`(_:KoreSymbolId, _:KoreSorts, Ps:KorePatterns)) => condWalkedAll(Ps)
  rule condWalked(\and { _:KoreSort } ( Ps:KorePatterns )) => condWalkedAll(Ps)
  rule condWalked(\not { _:KoreSort } ( P:KorePattern )) => condWalked(P)
  rule condWalked(\ceil { _:KoreSort , _:KoreSort } ( P:KorePattern )) => condWalked(P)
  rule condWalked(\equals { _:KoreSort , _:KoreSort } ( P:KorePattern , Q:KorePattern )) => condWalked(P) andBool condWalked(Q)
  rule condWalked(\exists { _:KoreSort } ( `kore'ElemVar`(_:KoreId, _:KoreSort) , P:KorePattern )) => condWalked(P)
  rule condWalked(\dv { _:KoreSort } ( _:KoreString )) => true
  rule condWalked(\top { _:KoreSort } ( )) => true
  rule condWalked(\bottom { _:KoreSort } ( )) => true
  rule condWalked(_) => false [owise]
  rule condWalkedAll(.KorePatterns) => true
  rule condWalkedAll(`kore'Patterns`(P:KorePattern, Ps:KorePatterns)) => condWalked(P) andBool condWalkedAll(Ps)
  rule condCutHas(S:KoreSort, Ns:List, L:KorePattern) => listHas(Ns, L) orElseBool condCutAlpha(S, Ns, condBound(S, L))
  rule condCutAlpha(_, .List, _) => false
  rule condCutAlpha(S:KoreSort, ListItem(N:KorePattern) Ns, B:KorePattern) => condSame(condBound(S, N), B) orElseBool condCutAlpha(S, Ns, B)
  rule condCutAlpha(S:KoreSort, ListItem(_) Ns, B:KorePattern) => condCutAlpha(S, Ns, B) [owise]

  // The undecided verdicts where the number bears, and the left side split on: the one verdict's
  // (a left side split on, ground or with variables, or W3's requires), or, of several, the one
  // splitAt picks ([split-rule-order-free], below: the least number, then SCHEMA 2.3's pattern
  // order) where every one is a left side split on, ground or with variables (splitCount, the
  // number of those, equals openVerdicts).
  rule openVerdicts(.List, _) => 0
  rule openVerdicts(ListItem(res(I, undecided(_), _)) Rs, Lo) => 1 +Int openVerdicts(Rs, Lo) requires relevantAt(I, Lo)
  rule openVerdicts(ListItem(_) Rs, Lo) => openVerdicts(Rs, Lo) [owise]
  rule splitOnly(1, _, P, Q) => splitOne(P, Q)
  rule [t14-condnf-each]: splitOnly(N:Int, K:Int, P, _) => P requires N >Int 1 andBool K ==Int N
  rule splitOnly(_, _, _, _) => noSplit [owise]
  rule splitCount(_, _, .List, _, _) => 0
  rule splitCount(Cx, Sg, ListItem(rl(I, L:KorePattern, R:KorePattern)) Rs, T:KorePattern, Lo) => splitHas(splitWhere(Cx, Sg, L, R, T)) +Int splitCount(Cx, Sg, Rs, T, Lo)
    requires relevantAt(I, Lo)
  rule splitCount(Cx, Sg, ListItem(_) Rs, T:KorePattern, Lo) => splitCount(Cx, Sg, Rs, T, Lo) [owise]
  // Of several open verdicts each left side split on counts, ground or with variables
  // ([t423-condnf-var-several]; k-rust-a8's ruling of 2026-12-02, which withdraws the 2026-11-30
  // var-alone limit): each verdict's condition is nameable (W1's cut and W2's predicate, L's
  // variables bound by \exists, condBound), T is at most one element, and \exists X1 .. Xn. L
  // denotes the union of L's instances, so in each model T is within it or shares no element with
  // it (whatever the other verdicts' predicates: those may exclude it, and a branch assuming both
  // denotes nothing, its own end closed or a ticket, [t836-branch-no-model-dropped]); the run splits on one and asks the state
  // again under the new condition, where the others are split in turn, and the end is one finals
  // list in every model (kk:t423-unstated-fact-conditional-end (5), (6)(ii), (7); ../SCHEMA.md
  // 2.3, CONDNF; native/controls/c1935-two-tickets-unsplit: g(b) and \exists X. h(X), four finals).
  rule [t423-condnf-var-several]: splitHas(split(_:KorePattern, _, _)) => 1
  rule splitHas(_) => 0 [owise]
  // Which of several left sides split on is split on first (splitAt: one pass over the rules whose
  // number bears, keeping the better candidate, splitPick and pickBy). The choice changes the end's
  // form and the run's cost, never its meaning: each split is exhaustive in every model (T, one
  // element, is within L's instances or shares no element with them), so whichever is first, the
  // leaves' conditions cover every model, a leaf assuming predicates no model satisfies together
  // denotes nothing, and at the leaf whose conditions a model M satisfies every open left side's
  // meet is decided as in M, so the step there is M's (the least number among the rules that apply,
  // kk:t01-rule-applies, kk:t04-rule-priority-owise) and the leaf's finals are M's. The union of the
  // conditioned finals denotes M's finals in each M, in every order (the argument above,
  // kk:t423-unstated-fact-conditional-end (5)). The rules' list is in the order their axioms are
  // written, and a text's theory is its set of sentences, priority an attribute and never a
  // position (a8, 2026-12-14, "sentence order is a same-theory relation"), so the choice must not
  // read the list's order ([split-rule-order-free], R17S-01). It reads:
  //   - the number first, the least first: it is the rule a model tries first, and under its W2
  //     predicate it is matched, so the rules of greater numbers no longer bear there (relevantAt
  //     against leastMatched) and that branch is not split again; split on a greater number first,
  //     both branches keep the lesser open and split on it again (q2-prio against q2b, three finals
  //     against four, the same models; with k such rules a chain of k splits against a full tree,
  //     controls c11600 to c11603);
  //   - on one number, SCHEMA 2.3's pattern order (E1, patOrder, the order the end writes a
  //     conjunction's operands in) of the two left sides as the conditions bind them (condBound),
  //     each keyed as an operand holding a binder is (ordKey, keyFixing: its bound variables renamed
  //     by first binder), so that the order reads no name a rule's writer gave a variable; the
  //     lesser first. It reads symbol names, which is allowed where the alternatives are spellings of
  //     one exact meaning, as the split's nesting is (a8, 2026-12-14, REPRESENTATIVE round 2, the
  //     ruling [split-premise-order-free] rests on for equation premises).
  // At one number the nesting does not change the leaves: under one candidate's W2 predicate the
  // others still bear (same number), so every order splits on all of them and reaches the same
  // conditions; the tie order moves the cost only (measured at lane SPLITORD: c26 and c1935 answer
  // kast-equal before and after, their polls moved by +6,546 and -35,129).
  // Equal keys (ordEq) are two left sides one up to a renaming of their variables, and an order
  // patOrder does not tell (ordStop: only a \dv text that does not decode, ordTextBy); there the
  // candidate met first is kept, as opsSort and condPremFirst keep a pair they do not tell. Both are
  // ties at one number, so by the argument just above the list's order still reads only the nesting
  // and the cost, never the leaves. At equal keys the two written conditions differ only in their
  // bound variable's name, and the state holding one decides the other (condHas, condCutHas, owed-miss
  // ledger (34)), so the run splits once (c11604/c11605, r(X, X) and r(Y, Y) in two orders: one list
  // of three finals, kast-equal; before (34) five, with two mixed leaves denoting nothing). With one
  // open verdict there is one candidate, and the pick is it.
  // The alternative, the first in the list kept (mutation split-rule-first-written, an edit of rule
  // [split-rule-order-free]), is killed by the pair c11600/c11601 (same_kind), whose answers then
  // differ.
  rule splitAt(Cx, Sg, Rs, T:KorePattern, Lo) => splitPicked(splitPick(Cx, Sg, Rs, T, Lo, noKept))
  rule splitPick(_, _, .List, _, _, B) => B
  rule splitPick(Cx, Sg, ListItem(rl(I, L:KorePattern, R:KorePattern)) Rs, T:KorePattern, Lo, B)
    => splitPick(Cx, Sg, Rs, T, Lo, pickBy(I, splitWhere(Cx, Sg, L, R, T), B))
    requires relevantAt(I, Lo)
  rule splitPick(Cx, Sg, ListItem(_) Rs, T:KorePattern, Lo, B) => splitPick(Cx, Sg, Rs, T, Lo, B) [owise]
  rule pickBy(I, split(L:KorePattern, S:KoreSort, A:Answer), noKept) => splitKept(I, split(L, S, A))
  rule [split-rule-order-free]: pickBy(I, split(L:KorePattern, S:KoreSort, A:Answer), splitKept(J, split(L2:KorePattern, S2:KoreSort, A2:Answer)))
    => #if splitFirst(I, condBound(S, L), J, condBound(S2, L2)) #then splitKept(I, split(L, S, A)) #else splitKept(J, split(L2, S2, A2)) #fi
  rule pickBy(_, _, B) => B [owise]
  rule splitFirst(I, P:KorePattern, J, Q:KorePattern)
    => numLess(I, J) orBool (I ==Int J andBool patOrder(ordKey(keyFixing(.Set), P), ordKey(keyFixing(.Set), Q)) ==K ordLt)
  rule splitPicked(splitKept(_, P)) => P
  rule splitPicked(noKept) => noSplit
  rule splitOne(split(L:KorePattern, S:KoreSort, A:Answer), _) => split(L, S, A)
  rule splitOne(noSplit, P) => P
  // A left side with variables (kk:t423-unstated-fact-conditional-end (6)(ii), (7); k-rust-a8's
  // ruling of 2026-11-30, CONDEND2): where the fact the step needs is that the state T is some
  // instance of L, \exists X1 .. Xn. L, a pattern of the text's own symbols, the argument above
  // holds unchanged: T is at most one element, so in each model T is within the instances' union
  // or shares no element with it, and the theory decides neither. The run splits on it as on a
  // ground L, W1's cut and W2's predicate binding L's variables (condBound). (7)'s limit is the
  // step's own: T one element and the successor R one value (stepValuesWhy), R holding none of L's
  // variables (condRhsOk), so the successor is R whichever instance T is; a right side that names
  // the match's valuation is no pattern of the text's symbols alone, and keeps the ticket.
  rule [t423-condnf-var-split]: splitWhere(Cx, Sg, L:KorePattern, R:KorePattern, T:KorePattern) => splitTest(cxFa(Cx), Sg, lhsTerm(L), T, stateSort(cxSy(Cx), T))
    requires (condTaken(L) andBool condRhsOk(L, R))
     andThenBool splitRead(Cx, lhsTerm(L), T)
     andThenBool (ovlResidual(cxFa(Cx), lhsTerm(L), T) orElseBool gatePass(Cx, lhsTerm(L), T))
  rule splitWhere(_, _, _, _, _) => noSplit [owise]
  // kk:t332 (2)-(3). Without the induction of [t332-terms-only], c not dividing n
  // rules out only injected preimages. Even a written cover by Q and I allows
  // an infinite chain ending at I(n) when further generators name its elements.
  // Keep the exact question whether T meets some instance of L. The overload,
  // multiplication and cover sentences can restrict which condition holds,
  // but the successor here reads no witness (condRhsOk). In each model W2
  // selects that successor exactly on a match and its complement permits
  // the lower priorities. This reads no new apart fact or coverage premise.
  rule ovlResidual(Fa, `kore'App`(F:KoreSymbolId, .KoreSorts, `kore'Patterns`(L:KorePattern, .KorePatterns)),
                       `kore'App`(F, .KoreSorts, `kore'Patterns`(T:KorePattern, .KorePatterns)))
    => ovlResidual(Fa, L, T)
  rule ovlResidual(facts(_, Di, _, At, _),
                   `kore'App`(Q:KoreSymbolId, .KoreSorts, `kore'Patterns`(`kore'ElemVar`(_:KoreId, S:KoreSort), .KorePatterns)),
                   `kore'App`(I:KoreSymbolId, `kore'Sorts`(A:KoreSort, `kore'Sorts`(S, .KoreSorts)), `kore'Patterns`(\dv { A } ( N:KoreString ), .KorePatterns)))
    => ovlResidualAt(ovlInvAt(At, Q), I, A, S, litOf(At, A, N))
    requires ovlFnHead(Q) in Di
  // Q74, c8231. The constructor instances of I supply bases outside
  // this image. A total constant can select one of them. Test membership
  // in this instance by W2 at the full left side, retaining W1 on failure.
  rule ovlResidual(facts(Fu, _, _, At, _),
                   `kore'App`(I:KoreSymbolId, `kore'Sorts`(A:KoreSort, `kore'Sorts`(B:KoreSort, .KoreSorts)),
                              `kore'Patterns`(`kore'ElemVar`(_:KoreId, A), .KorePatterns)),
                   `kore'App`(E:KoreSymbolId, .KoreSorts, .KorePatterns))
    => oneInj(I) in Fu andBool symHas(At, I, #token("constructor", "KoreId"))
       andBool instHeld(Fu, At, I, `kore'Sorts`(A, `kore'Sorts`(B, .KoreSorts)))
       andBool fnAttr(At, E) andBool symHas(At, E, #token("total", "KoreId"))
  rule ovlResidual(_, _, _) => false [owise]
  rule ovlResidualAt(invHit(_, I:KoreSymbolId, A:KoreSort, S:KoreSort, C:Int, false), I, A, S, dvLitInt(N:Int))
    => N %Int C =/=Int 0
  rule ovlResidualAt(_, _, _, _, _) => false [owise]
  // The split's ground is a fact the theory does not decide (kk:t423-unstated-fact-conditional-end
  // (6)(ii)); a verdict undecided because kore.k does not read a sentence that states the fact is
  // not that ground, and keeps its ticket. The source this test gates is the hook: at a hooked
  // symbol the hook convention adds the equations that give
  // its values (kk:t405-hook-attribute [ruling.kore] (2)), from which neither its one-way fact (rule
  // [t801-unless-equated-one-way] excludes every hooked symbol but r|->, whose one way it reads from
  // injective{}() under rule 5; without the attribute, t469 (1) makes r|-> one way at
  // proper ranges, which the matcher reads at two ground elements there, rule
  // [t469-element-proper-range-one-way], and nowhere else) nor its apart facts are read (section 3). A missing fact there answers the
  // ticket an unstated fact answers, so the answer cannot tell them apart; the match can: with the
  // hooked symbols' one-way facts, and their apart facts against every other symbol of L and T,
  // supplied (readSupplied), a verdict that rested on one of them changes, and one that did not
  // is the same term ([t423-condnf-read]). The split is taken only where it is the same: then the
  // verdict does not rest on a hooked symbol's one-way or apart fact, and the ticket stands where
  // it does (g(X, X) against g([0, 1) r|-> 1, .RangeMap), whose two range maps are apart only by
  // r|->'s apart fact against the unit, which the hook states and kore.k does not read, by the
  // rules, not measured; at c1784's
  // g(m1, m2) the matcher reads r|->'s one way since T469APART, [t469-element-proper-range-one-way],
  // and no split is asked). The supplied facts decide no answer:
  // only the comparison is read. Its limits: it supplies the facts one way only (apart, one way),
  // so a verdict a hook would decide by equating two terms (p(h(a)) against p(h(b)), p with no
  // one-way fact, where h's hook made h(a) and h(b) one element) is the same term under both and
  // is split on. The other source kore.k does not read, a stated sentence no reader takes, is gated
  // by its own rule below ([t423-condnf-unread]).
  rule [t423-condnf-read]: splitRead(Cx, L:KorePattern, T:KorePattern)
    => match(readSupplied(cxFa(Cx), unreadOf(Cx, symsList(L) symsList(T)), symsList(L) symsList(T)), L, T)
       ==K match(cxFa(Cx), L, T)
  rule readSupplied(facts(Fu, Di, In, At, Sy), H, Ls) => facts(Fu, Di |Set listSet(apartWith(H, Ls)), In |Set listSet(H), At, Sy)
  rule readSupplied(Fa, _, _) => Fa [owise]
  rule symsList(`kore'App`(F:KoreSymbolId, _:KoreSorts, Ps:KorePatterns)) => ListItem(F) symsListAll(patList(Ps))
  rule symsList(P:KorePattern) => symsListAll(subPatterns(P)) [owise]
  rule symsListAll(.List) => .List
  rule symsListAll(ListItem(P:KorePattern) L) => symsList(P) symsListAll(L)
  rule symsListAll(ListItem(_) L) => symsListAll(L) [owise]
  rule unreadOf(_, .List) => .List
  rule unreadOf(Cx, ListItem(F:KoreSymbolId) L)
    => #if hookOf(cxAt(Cx), F) =/=String "" andBool notBool hookSilentSym(Cx, F) #then ListItem(F) #else .List #fi unreadOf(Cx, L)
  rule unreadOf(Cx, ListItem(_) L) => unreadOf(Cx, L) [owise]
  // A hooked symbol whose hook states nothing at any of its applications supplies no fact here
  // (lane UNNAMED, owed-miss ledger (24); a8's ruling at KILLERS AB5: a hook's library graph at a
  // declared argument sort that is not the library's, at the library's arity, states nothing at a
  // foreign element; grounds Q21, Q26). The supplied facts stand for what the hook's equations,
  // which kore.k does not read, might state; a graph that states nothing at a tuple adds no equation
  // there, so neither a one-way nor an apart fact of the symbol comes from the hook at such an
  // application, and supplying one would block a split on a fact the theory leaves open. The test is
  // of the declaration, so it holds at every application: RAT.add, RAT.mul and RAT.div at two
  // argument sorts that are not the library's (ratForeignRead, rule
  // [t405-rat-foreign-elements-unnamed]'s test), and RANGEMAP.elementRng whose value place is no
  // KItem (rmValAt false, rule [t207-element-range-foreign-value-unnamed]'s test). Every other hooked
  // symbol, a library one beside them included (the unit of a range map sort, whose hook does state
  // its value), is supplied as before. Such a symbol's applications are the unnamed values those
  // readers make, one element no sentence names (each total with its one-value sentence written), so
  // the verdict rests on which element they are, the ground section 5b splits on (c10157, c11200 to
  // c11203). Alternatives (MUTATIONS.toml): unnamed-hook-silent-gate-dropped (never silent: the
  // ticket before lane UNNAMED); every hook silent is t423-condnf-unread-split-taken's edit in effect
  // (no fact supplied, so the two matches are one), with that row's mutation waiver.
  rule hookSilentSym(Cx, F:KoreSymbolId) => ratForeignRead(cxSy(Cx), cxAt(Cx), F) orBool notBool rmValAt(cxFa(Cx), F)
  rule apartWith(.List, _) => .List
  rule apartWith(ListItem(F:KoreSymbolId) H, Ls) => apartOne(F, Ls) apartWith(H, Ls)
  rule apartWith(ListItem(_) H, Ls) => apartWith(H, Ls) [owise]
  rule apartOne(_, .List) => .List
  rule apartOne(F:KoreSymbolId, ListItem(G:KoreSymbolId) Ls)
    => #if G =/=K F #then ListItem(dpair(F, G)) ListItem(dpair(G, F)) #else .List #fi apartOne(F, Ls)
  rule apartOne(F:KoreSymbolId, ListItem(_) Ls) => apartOne(F, Ls) [owise]
  // The other source kore.k does not read: a stated sentence no reader takes (an unreadSen item, section
  // 6; at c1881 and c1940 before T332READ the overload axiom dblExp(inj(K0)) = inj(dblInt(K0)),
  // which section 3b's ovlInvRecord now reads, Exp's no-junk sentence with it, so that senClass
  // holds both as read where it does). Such a sentence may state the fact
  // the verdict rests on, so where it may bear on it the split is not taken and the ticket stands
  // (kk:t423-unstated-fact-conditional-end (6)(ii): the split's ground is a fact the theory does
  // not decide; k-rust-a8's ruling of 2026-11-30, SPLITGATE2: an unread sentence blocks the split
  // where it could bear on the fact, per sentence, by a test that may block where nothing bears and
  // never splits where something could). Whether a sentence decides a fact is a question about
  // every model of the theory, which kore.k does not answer; the test over-approximates it from
  // the sentence's form. A sentence bears on the end in two ways. Through the fact: by
  // constraining the value of a symbol at the elements L and T denote, or the elements of a sort
  // they are of. And through no model, whatever the fact: a sentence at a sort apart from L's and
  // T's can leave the text no model (a, b and c pairwise apart with \forall X Y Z. X = Y \/ Y = Z
  // \/ X = Z at their sort, native/controls/c3980-condnfgaps-unread-apart-nomodel; from CARRIERBOUND
  // and T842W to P3CUT2 whole-text rules decided it and c4281's bound before the start was read), and
  // no model was its own end, distinct from every finals list (k-rust-a8's ruling (5) of 2026-11-30,
  // CONDNFNARROW2), so the split's finals were wrong there, not vacuous. Since the projections
  // decision of 2026-12-09 (OBLIGATIONS.md T3, "Consequence") a finals list holds vacuously at a text
  // with no model: the second way is P3's, which kore.k does not compute (P3CUT5, 2026-12-10; from
  // k-rust-a8's ruling of 2026-12-01 on CONDNF3's measure (a) until then every unread sentence bore,
  // whatever the closure). The first way alone is what the test is for, and it is P2's: the
  // sentences split into those that meet the set below (T1, the closure's read sentences and the
  // unread ones that meet it) and the rest (T2), whose symbols and sorts are apart from T1's and
  // whose carriers are independent of T1's (the set is closed under collection coupling, rule
  // [t423-condnf-closure-couple]). Where T2 has a model, a model of T1 and one of T2 put together
  // (each sort's carrier and each symbol's value from the side whose sentences are written at it)
  // is a model of both, so T1 and T2 together decide of the fact what T1 alone does; where T2 has
  // none, the text has none and every end holds. So a sentence that meets nothing of the set is set
  // aside (rule [t423-condnf-unread], and a no-junk sentence by rule [t423-condnf-nojunk-apart]
  // before the List reaches it). A sentence is held to meet the fact where (rule
  // [t423-condnf-unread], and [t423-condnf-nojunk-apart]'s elemMeets on the element closure):
  //   (i)   it applies a symbol L or T applies (symsIn);
  //   (ii)  a sort it is written at is a sort of L's or T's terms (every sort written in
  //         them, a binder's variable's, an injection's, a \dv's, and each applied symbol's
  //         declared argument and result sorts), the sentence's sorts taken the same way (a
  //         binder's and its variable's, a connective's, an equality's two, an injection's
  //         arguments, each applied symbol's declared ones), \forall X:S. X = a among them; a sort
  //         variable counts as every sort where it can constrain an element (termSortVars): as a
  //         variable's sort (a bound one's too), an application's sort argument (inj{S, R}), a
  //         \dv's sort, or \next's or \rewrites's, a sort variable within a sort application
  //         included. Elsewhere it is the sort of a connective or a predicate, as R in axiom{R}
  //         \equals{S, R}(t, u) or \implies{R}(\top{R}(), ..): carriers being non-empty, a pattern at
  //         R built from connectives, \top, \bottom and predicates alone denotes nothing or all of
  //         R, whichever model and whichever instance of R, so R there constrains no element of any
  //         sort, and the sentence holds at one instance exactly where it holds at every other.
  // A sentence neither meets applies none of L's or T's symbols, at none of their sorts, so it
  // constrains no value the fact reads. A subsort or injection axiom is no third case: an
  // injection's sort arguments are its application's, (ii)'s, and a subsort{S1, S2}() attribute is
  // read, from every axiom of the scope, by section 18's closure (subPairs, convCtx), not unread.
  // The symbols and sorts (i) and (ii) test are not L's and T's alone but their closure over the
  // sentences kore.k reads (factRel, rule [t423-condnf-closure]; k-rust-a8's ruling of 2026-11-30,
  // SPLITGATE4): bearing travels through read sentences. With p(d1) = k(a) and p(d2) = k(b) read
  // and d1 = d2 unread (read since READCTOR, and counted here among the unread, rule
  // [t423-condnf-ctor-combined], since READCTOR3 and READCTOR4), at a sort D no term of k(a) or k(b) is written
  // at, d1 = d2 gives p(d1) = p(d2), so k(a) = k(b), which decides whether k(b) meets k(a); d1 = d2
  // applies none of k, a and b and is at none of their sorts, and it bears all the same (c1222). So the set starts
  // from L's and T's symbols and sorts and takes in the symbols and sorts of each read sentence that
  // meets it, (i) and (ii) taken as for an unread one, until no read sentence that does not already
  // lie within it meets it; a read sentence's sort variable that can constrain an element (as in
  // (ii)) puts every sort in it (everySort, which every sentence written at a sort meets). A read
  // sentence that meets nothing of the closed set is a sentence of symbols and sorts apart from the
  // fact's, through any chain of read sentences, and the sentences that meet it are themselves apart
  // from the fact. The read sentences are the context's stated sentences senClass holds as read
  // (readSen items: no simplification axiom, each read as an equation, an equality, a fact or an overload
  // axiom, less the constructor equations, which the gate counts as unread, rule
  // [t423-condnf-ctor-combined]), held in the same List as readSen(P, I) items, which
  // unreadBears passes over. (i) stays
  // beside (ii): a parametric symbol's application contributes its sort arguments (sortsHere), not
  // its declared sorts (declSorts reads an unparameterised declaration only), so only (i) meets an
  // unread sentence that applies a symbol of the set at other sort arguments.
  // The set takes no sort variable written where it constrains no element (k-rust-a8's ruling (6)
  // of 2026-11-30, CONDNFNARROW2): R in axiom{R} \exists{R}(Val:S, \equals{S, R}(Val, f(..))) ranges
  // over every sort and is the sort of a predicate, which is \top or \bottom at each instance, so it
  // constrains no carrier ((ii) above) and is bound by each axiom apart; taken as a sort of the set,
  // it made every one-value axiom meet every other through their shared name R, bringing in each
  // sort a one-value axiom is written at (c3570's YCell and Cmd). The set is built as the element
  // closure below (elemClose: a read sentence's sorts by elemSorts, noVarSorts dropping a sort
  // variable written as a sort, a sort variable that can constrain an element, termSortVars, still
  // putting every sort in it); L's and T's own sorts are taken the same way.
  // The set's sorts are also closed under carrier coupling (CLOSECOUPLE, rule
  // [t423-condnf-closure-couple]). A sentence apart from the set is set aside because a model of the
  // set's sentences and a model of the others can be put together: each sort's carrier is taken from
  // the model whose sentences are written at it. That holds only where the two sides' carriers are
  // independent. A sort a collection hook fixes is not independent: its carrier is fixed by its
  // element sorts' carriers (kk:t34-collection-values: a LIST.List sort over E is the finite sequences
  // of E's elements, a SET.Set sort the finite sets, a MAP.Map sort the finite maps from its keys to
  // its values; a RANGEMAP.RangeMap sort the finite maps from ranges to its values, by kk:t405
  // [ruling.kore] (2) and kk:t798 (2), section 12 (d)). So a sentence at a
  // collection sort constrains its element sorts and one at an element sort constrains the
  // collections over it, with no written sentence between them: c5783's no-junk sentence at E with
  // one generator makes E one element and SL = SET.Set over E two, so e, apart from d as c is, is
  // c, and the fact st(e) against st(c), at SL and T, is decided though the sentence applies none of
  // its symbols and is at none of its sorts; a sentence at SL bounding its elements would in the
  // same way bound E's. So a collection sort in the set puts its
  // element symbol's argument sorts in it, and a collection sort one of whose element argument sorts
  // is in the set joins it, to a fixed point. Where kore.k reads no element symbol for a collection
  // sort (no element{}() attribute, or one naming no declared symbol), or the symbol's argument is
  // written with a sort variable, the carrier may follow any sort: everySort(), as njCollOver holds
  // such a sort over every sort. Every other hook fixes a carrier that no sentence of the text
  // changes (a domain's: INT.Int, BOOL.Bool, STRING.String and the others), or leaves it the model's
  // (a foreign hook, rule t405-foreign-hook, as an unhooked sort), so it couples no two sorts. A
  // written subsort pair couples A and B only through inj{A, B}'s one value, which the subsort axiom
  // writes (kk:t399-inj-coherence-convention (2), (5)) and which applies inj{A, B} at both sorts, so
  // the closure meets it as any sentence (native/controls/c5780-p3cut5-subsort-bound-decides).
  rule factRel(Cx, L:KorePattern, T:KorePattern) => factRelBy(Cx, cplOf(cxAt(Cx)), L, T)
  rule [t423-condnf-closure]: factRelBy(Cx, C:Cpl, L:KorePattern, T:KorePattern)
    => elemClose(cxSens(Cx), cxSy(Cx), C, rel(symsIn(L) |Set symsIn(T), coupleClose(C, cxSy(Cx), elemSorts(cxSy(Cx), L) |Set elemSorts(cxSy(Cx), T))))
  // SENTCLASS: a symbol's injection couples its sorts (rule [sentclass-attr-injection-couples]). Where
  // f : S1 .. Sn -> R has one way (f(x) and f(y) meet only in f(x and y)) and one value at every
  // argument, f is an injection of S1 x .. x Sn into R in every model, so R's carrier bounds the
  // Si's and theirs bound R's: a sentence at R can decide whether two elements of Si are one, with no
  // sentence applying f (native/controls/c5960-sentclass-attr-inj-bound-decides: w : E -> W carrying
  // constructor{}() alone, \forall X Y:W. X = Y, and the fact a = b at E, which W's bound decides
  // through w). Where either fact is a written sentence (F in Fu, F in In) that sentence applies f and
  // the closure takes f's sorts with it (elemPass), so only a symbol both of whose facts are held
  // otherwise (an attribute under its decided default: t396's one way and t400's one value of a
  // constructor, t493's and t801's one way, t397's and t465's one value) is listed here. Each such
  // symbol's sorts are one group: a group with a sort in the set joins it, as a collection sort and
  // its element sorts do above. The groups are computed once per run (cplCx, after convCtx and
  // freePremCx, at the facts the evaluation reads) and kept in the attribute map under cplKey, a
  // key no KORE name is (as subPairsKey). Coupling only grows the closure, so a sentence that bore
  // still bears; the no-junk rules that set a sentence aside each carry their own argument.
  // The alternative (mutation sentclass-attr-injection-uncoupled) lists no group: kore.k before
  // SENTCLASS, which split c5960 on a = b and answered its conditioned list.
  rule cplCx(ectx(facts(Fu, Di, In, At, Sy), E:Map, Q:Map, U:Set, Us, L))
    => ectx(facts(Fu, Di, In, At:Map [ cplKey <- cplGroups(facts(Fu, Di, In, At, Sy), symIds(At)) ] [ cplSortsKey <- collSortsIn(At, attrIds(At)) ], Sy), E, Q, U, Us, L)
  rule cplCx(Cx) => Cx [owise]
  rule cplGroupsIn(At) => listOr(At:Map [ cplKey ] orDefault .List, .List)   // .List at no entry
  rule cplGroups(_, .List) => .List
  rule cplGroups(facts(Fu, Di, In, At, Sy), ListItem(F:KoreSymbolId) L)
    => cplGroupOf(facts(Fu, Di, In, At, Sy), F, Sy:Map [ F ] orDefault F) cplGroups(facts(Fu, Di, In, At, Sy), L)
  rule cplGroups(Fa, ListItem(_) L) => cplGroups(Fa, L) [owise]
  // The declaration's keyword and sort parameters are no condition of the group (LATENT5B, K185): the
  // two facts are what make F an injection, and both are asked below whatever the declaration says
  // (a hooked-symbol sentence carrying constructor{}() and functional{}() has them by
  // kk:t396-ctor-attribute-alone's and kk:t397-functional-attribute-alone's defaults, the keyword
  // stating no fact and removing none). A sort-parametric F gives one symbol per instance, each with
  // the declaration's attributes (t396 (4)); at a sort written with a sort variable the instance may
  // be any sort, so that place of the group is everySort (collArgsList, as for a collection's element
  // written with a variable), and injCouple joins a group holding everySort wherever the set holds a
  // sort: w{X} : X -> W injects every sort's carrier into W's
  // (native/controls/c5972-latent5b-couple-parametric-bound-decides; the hooked-symbol keyword,
  // native/controls/c5973-latent5b-couple-hooked-bound-decides). Alternatives (MUTATIONS.toml):
  // latent5b-couple-symbol-keyword-only, the group formed only at a symbol-keyword declaration, and
  // latent5b-couple-parametric-dropped, the group formed only at a declaration with no sort
  // parameter, each as before LATENT5B.
  rule [sentclass-attr-injection-couples]: cplGroupOf(facts(Fu, Di, In, At, Sy), F:KoreSymbolId, sym(_:KoreSortVars, As:KoreSorts, R:KoreSort, _:Bool))
    => ListItem(collArgsList(sortList(As) ListItem(R)))
    requires As =/=K .KoreSorts andThenBool notBool F in Fu andThenBool notBool F in In
             andThenBool oneWayWhy(facts(Fu, Di, In, At, Sy), F) ==K noWhy
             andThenBool oneValueWhy(facts(Fu, Di, In, At, Sy), F) ==K noWhy
  rule cplGroupOf(_, _, _) => .List [owise]
  rule injCouple(.List, _) => .Set
  rule injCouple(ListItem(G:Set) Gs, Ss) => #if intersectSet(G, Ss) =/=K .Set orBool injEvery(G, Ss) #then G #else .Set #fi |Set injCouple(Gs, Ss)
  // A group holding everySort (a sort-parametric symbol's place written with a sort variable) meets
  // every non-empty set, as coupleOne's collection does.
  rule [latent5b-couple-every-sort]: injEvery(G, Ss) => everySort() in G andBool Ss =/=K .Set
  rule injCouple(ListItem(_) Gs, Ss) => injCouple(Gs, Ss) [owise]
  // The collection sorts: each name with attributes (attrIds: every sort and symbol the scope
  // declares) that a collection hook names (njCollHooked, the hooks njCollHook lists).
  // The list is a function of At alone, read once a run where the context is built (cplCx, beside
  // cplKey) and kept under cplSortsKey, a key no KORE name is (review r18 inv-triage,
  // insert-unused-declarations: each factRel walked every declared name, about 3,600 polls a run per
  // unused declaration at native/controls/c1935). collSortsIn reads At only at attrOrderKey (attrIds),
  // at the names' attribute Lists and at the hook index (njCollHooked), all written while the theory
  // is read (putAttrs, withSymOrder) and none after it (every other writer of At writes a key
  // collSortsIn never reads: the list beside idxIn, section 3 of kore-theory.k), so the entry is the
  // walk's value at every At holding it; an At without it (a map no context built) reads the walk as
  // before. Cost only.
  rule cplOf(At) => cpl(At, cplSortsOf(At))
  rule cplSortsOf(At) => cplSortsBy(At:Map [ cplSortsKey ] orDefault cplSortsKey, At)
  rule cplSortsBy(Ns:List, _) => Ns
  rule cplSortsBy(_, At) => collSortsIn(At, attrIds(At)) [owise]
  rule collSortsIn(_, .List) => .List
  rule collSortsIn(At, ListItem(N:KoreId) L) => ListItem(`kore'Sort'App`(N, .KoreSorts)) collSortsIn(At, L)
    requires njCollHooked(At, N)
  rule collSortsIn(At, ListItem(_) L) => collSortsIn(At, L) [owise]
  rule [t423-condnf-closure-couple]: coupleClose(cpl(At, Hs), Sy, Ss) => coupleNext(cpl(At, Hs), Sy, Ss, Ss |Set couplePart(At, Sy, Hs, Ss) |Set injCouple(cplGroupsIn(At), Ss))
  rule coupleClose(_, _, Ss) => Ss [owise]   // not reached: cplOf gives a cpl
  rule coupleNext(C, Sy, Ss, Ts) => #if Ts <=Set Ss #then Ss #else coupleClose(C, Sy, Ts) #fi
  rule couplePart(_, _, .List, _) => .Set
  rule couplePart(At, Sy, ListItem(H:KoreSort) Hs, Ss) => coupleOne(H, collArgs(At, Sy, H), Ss) |Set couplePart(At, Sy, Hs, Ss)
  rule couplePart(At, Sy, ListItem(_) Hs, Ss) => couplePart(At, Sy, Hs, Ss) [owise]
  // In the set, H brings its element sorts; out of it, H joins where an element sort is in it (or
  // may be any sort, with the set holding some sort).
  rule coupleOne(H:KoreSort, As, Ss) => As requires H in Ss
  rule coupleOne(H:KoreSort, As, Ss) => SetItem(H)
    requires notBool H in Ss andBool (intersectSet(As, Ss) =/=K .Set orBool (everySort() in As andBool Ss =/=K .Set))
  rule coupleOne(_, _, _) => .Set [owise]
  rule collArgs(At, Sy, `kore'Sort'App`(N:KoreId, .KoreSorts)) => collArgsAt(Sy, At:Map [ N ] orDefault N)
    requires N in_keys(At)
  rule collArgs(_, _, _) => SetItem(everySort()) [owise]   // not reached: collSortsIn lists keys of At
  rule collArgsAt(Sy, L:List) => collArgsBy(Sy, elemOf(L, noElem))
  rule collArgsAt(_, _) => SetItem(everySort()) [owise]   // an entry of no List: no text reaches it (the writer invariant beside idxIn)
  rule collArgsBy(Sy, elemIs(E:KoreSymbolId)) => collArgsDecl(Sy:Map [ E ] orDefault E)
    requires E in_keys(Sy)
  rule collArgsBy(_, _) => SetItem(everySort()) [owise]
  rule collArgsDecl(Sd:SymDecl) => collArgsList(njDeclArgs(Sd))
  rule collArgsDecl(_) => SetItem(everySort()) [owise]
  rule collArgsList(.List) => .Set
  rule collArgsList(ListItem(S:KoreSort) L) => (#if sortVarsOf(S) ==K .Set #then SetItem(S) #else SetItem(everySort()) #fi) |Set collArgsList(L)
  rule collArgsList(ListItem(_) L) => collArgsList(L) [owise]
  rule unreadBearsOn(Us, Sy, rel(Fs, Ss)) => unreadBears(Us, Sy, Fs, Ss)
  rule unreadBearsOn(_, _, _) => true [owise]   // not reached: factRel gives a rel
  // The split gate, one test for every split W3 makes on whether a term meets another (section 5b's
  // at a left side, [t423-condnf-var-split] and [ng-split-verdict-varies], and the fact asked from
  // inside an evaluation, meetSplit): it passes where no sentence left in the List
  // [t423-condnf-nojunk-apart] leaves bears on the fact (unreadBearsOn). Under the denotation test
  // (k-rust-a8's ruling of 2026-12-02, UNSTG4: SPLITGATE2 loosened) a sentence that bears only on
  // which branch's condition holds is out of that List already (read, or set aside by
  // [t423-condnf-free-premise] and the no-junk rules); what stays holds the split, a branch's own
  // steps applying it or the sentence possibly denying every model. gatePass itself is declared with
  // the ground congruence closure below ([t423-condnf-cc-open]), the context, L, T.
  rule unreadBears(.List, _, _, _) => false
  // An unread sentence left in the List bears where it meets the closure, (i) or (ii) above (P3CUT5:
  // apart from the closure it can bear only through no model, see above; from 2026-12-01 until then
  // every unread sentence bore). sortsTouch is (ii), the sentence's sorts by factSorts, a sort
  // variable it writes counting as every sort. The sentence's symbols (symsIn), its factSorts and
  // whether it writes a sort variable (termSortVars) are its senInfo's, computed once (senClass,
  // section 6).
  rule [t423-condnf-unread]: unreadBears(ListItem(unreadSen(_, _:KorePattern, _, senInfo(Gs, Ts, _, V:Bool, _))) Us, Sy, Fs, Ss)
    => intersectSet(Gs, Fs) =/=K .Set
       orBool sortsTouch(V, Ts, Ss)
       orBool unreadBears(Us, Sy, Fs, Ss)
  rule unreadBears(ListItem(_) Us, Sy, Fs, Ss) => unreadBears(Us, Sy, Fs, Ss) [owise]
  rule sortsTouch(V:Bool, Ts, Ss) => V orBool intersectSet(Ts, Ss) =/=K .Set
                                     orBool (everySort() in Ss andBool Ts =/=K .Set)
  rule factSorts(Sy, P:KorePattern) => listSet(sortsHere(P)) |Set declSorts(Sy, P) |Set factSortsAll(Sy, subPatterns(P))
  rule factSortsAll(_, .List) => .Set
  rule factSortsAll(Sy, ListItem(P:KorePattern) L) => factSorts(Sy, P) |Set factSortsAll(Sy, L)
  rule factSortsAll(Sy, ListItem(_) L) => factSortsAll(Sy, L) [owise]
  rule termSortVars(P:KorePattern) => termSortVarsHere(P) |Set termSortVarsAll(subPatterns(P))
  rule termSortVarsAll(.List) => .Set
  rule termSortVarsAll(ListItem(P:KorePattern) L) => termSortVars(P) |Set termSortVarsAll(L)
  rule termSortVarsAll(ListItem(_) L) => termSortVarsAll(L) [owise]
  rule termSortVarsHere(`kore'ElemVar`(_:KoreId, S:KoreSort)) => sortVarsOf(S)
  rule termSortVarsHere(`kore'SetVar`(_:KoreSetVarId, S:KoreSort)) => sortVarsOf(S)
  rule termSortVarsHere(`kore'App`(_:KoreSymbolId, Ss:KoreSorts, _:KorePatterns)) => sortVarsIn(sortList(Ss))
  rule termSortVarsHere(\dv { S:KoreSort } ( _:KoreString )) => sortVarsOf(S)
  rule termSortVarsHere(\next { S:KoreSort } ( _:KorePattern )) => sortVarsOf(S)
  rule termSortVarsHere(\rewrites { S:KoreSort } ( _:KorePattern , _:KorePattern )) => sortVarsOf(S)
  rule termSortVarsHere(\exists { _:KoreSort } ( `kore'ElemVar`(_:KoreId, T:KoreSort) , _:KorePattern )) => sortVarsOf(T)
  rule termSortVarsHere(\forall { _:KoreSort } ( `kore'ElemVar`(_:KoreId, T:KoreSort) , _:KorePattern )) => sortVarsOf(T)
  rule termSortVarsHere(\mu { } ( `kore'SetVar`(_:KoreSetVarId, T:KoreSort) , _:KorePattern )) => sortVarsOf(T)
  rule termSortVarsHere(\nu { } ( `kore'SetVar`(_:KoreSetVarId, T:KoreSort) , _:KorePattern )) => sortVarsOf(T)
  rule termSortVarsHere(\left-assoc { } ( `kore'App`(_:KoreSymbolId, Ss:KoreSorts, _:KorePatterns) )) => sortVarsIn(sortList(Ss))
  rule termSortVarsHere(\right-assoc { } ( `kore'App`(_:KoreSymbolId, Ss:KoreSorts, _:KorePatterns) )) => sortVarsIn(sortList(Ss))
  rule termSortVarsHere(_:KorePattern) => .Set [owise]
  rule declSorts(Sy, `kore'App`(F:KoreSymbolId, .KoreSorts, _:KorePatterns)) => declSortsOf(Sy:Map [ F ] orDefault F)
    requires F in_keys(Sy)
  rule declSorts(_, _) => .Set [owise]
  rule declSortsOf(sym(.KoreSortVars, As:KoreSorts, R:KoreSort, _)) => listSet(sortList(As) ListItem(R))
  rule declSortsOf(_) => .Set [owise]
  // A no-junk sentence at a sort apart from the fact's (k-rust-a8's ruling of 2026-11-30,
  // CONDNFNARROW; LISTCELL found the gate blocking a List cell collection's split on the no-junk
  // sentences at Cmd and YCell, sorts no term of the split is written at). A no-junk sentence
  // \or{S}(D1, .., Dn), each Di \bottom{S}() or a generator applied to variables its \exists
  // prefix binds, states that every element of S is in the image of a generator (t710 (2), (5):
  // a written no-junk sentence states the one-step property). Two ways it can bear on the fact
  // (kk:t423-unstated-fact-conditional-end (6)(ii)): through the symbols and sorts the fact reads,
  // by the count it puts on S's carrier (the pigeonhole of c1221, carried by a read sentence as at
  // c1222); and through no model, whatever the split's terms: carriers are non-empty
  // (kk:t192-sort-no-constructor (1), settled), so where no generator yields an element of S the
  // sentence leaves the text no model, and no split is the end. Until P3CUT4 a text with no model
  // had no model as its end, distinct from every finals list, so finals given there were wrong
  // (k-rust-a8's ruling (5) of 2026-11-30, CONDNFNARROW2), and rule [t423-condnf-nojunk-apart]
  // set such a sentence aside only where kore.k established that the second way is excluded too,
  // by the last four tests below (before CONDNFNARROW the sentence was let through, c3571; before
  // CONDNFNARROW2 a base was enough, c3573's three constants pairwise apart beside a no-junk
  // sentence of two). The second way is P3: since the projections decision of 2026-12-09
  // (OBLIGATIONS.md T3, "Consequence") a finals list holds vacuously at a text with no model, and
  // whether the text has one kore.k does not compute. So since P3CUT4 (2026-12-10) the rule sets
  // aside every unread no-junk sentence that meets nothing of the fact's element closure (the
  // first test below): where the text has a model the sentence decides no fact the split reads,
  // its symbols and sorts apart from the closure; where it has none the split's finals hold
  // vacuously. The other four tests are kept for [t423-condnf-nojunk-generated] (below), a
  // sentence that meets the closure, where they establish the cut model that shows the sentence
  // decides no fact (P2), and they read as the establishment that argument needs:
  //   - it meets nothing of the fact's element closure (factRel, the set of [t423-condnf-closure]
  //     itself, which takes no sort variable written at a predicate or a connective, R in
  //     axiom{R} \exists{R}(V:S, \equals{S, R}(V, f(..))): those constrain no element of any sort
  //     ((ii) above) and are bound by each axiom apart, so two sentences that share one share no
  //     sort. A sort variable that can constrain an element (termSortVars) still meets everything.
  //     A subsort or injection axiom between S and the closure's sorts applies inj at both, so it
  //     meets the closure and brings S in.
  //   - one of its disjuncts is a base, a generator whose image has an element in every model
  //     (njBase): a symbol whose terms have a value at every argument as the text states it
  //     (njStated, rule [wtbase3-nojunk-base-stated]: a read one-value sentence, functional{}() or
  //     total{}() written; not t400's selection alone, k-rust-a8's ruling of 2026-12-03 15:40 (1)),
  //     or an injection at a written pair of the subsort relation (injAt, its written one-value
  //     sentence), applied at argument sorts none of which is S at any instance (rule
  //     [t423-condnf-nojunk-base-carrier], WTBASE2; njOtherSort, rule
  //     [wtbase3-nojunk-base-instance], the ruling's (2)). By meaning: every carrier is non-empty
  //     (kk:t192-sort-no-constructor (1), settled), so in any model of the other sentences each
  //     argument sort T other than S has an element, and the generator's value there is an element
  //     of S built from carriers the set-aside leaves as they are (it restricts S's alone). That is
  //     the ruling's condition, S known to keep an element (k-rust-a8, CONDNFNARROW). Before
  //     WTBASE2 an argument sort needed a ground term kore.k established without S (a valued plain
  //     symbol of such sorts, or a sort with hook{}() or hasDomainValues{}()), which left out a
  //     sort built only by an injection (KItem from a hooked Int, c1250) or an instance of a
  //     parametric hooked sort (MInt{8}, c3597): no model needs that term, only the carrier's
  //     element. Alternative (MUTATIONS.toml wtbase2-nojunk-base-carrier-dropped): no argument
  //     sort is a base's, so only a nullary generator is a base.
  //     A generator that takes S is no base: the ruling's condition is a ground generator, and
  //     such a sentence stays blocked conservatively (a written no-junk sentence states the
  //     one-step property only, t710 (5) and [ruling.kore] (2), under which s(e) = e keeps a
  //     model; kk:t710-ctor-terms-finite is unsettled). Nor is S's own hook a base: its domain
  //     values must then lie in the generators' images (t446's erratum, t813).
  //   - no over-count (njOnlyGens, rule [t423-condnf-nojunk-count]): the sentence cannot leave S's
  //     carrier short of the distinct elements the read sentences need there. A base keeps S from
  //     being empty, not from being too small: with a, b and c valued and pairwise apart and
  //     \or{S}(a, b, \bottom{S}()), c's element is a's or b's, which its apartness denies (c3573:
  //     the read apartness needs three, the generators supply at most two). A count of pairwise
  //     apart valued symbols, as FINCOUNT's count took it before P3CUT2 (the largest pairwise apart set, of
  //     constructor{}() carriers only, so not of c3573's a, b and c), is a lower bound of that need: it can refute a
  //     model but never establish one (five valued constants apart around a cycle need three though
  //     no three are pairwise apart, and an equation may fold a generator's image). So no count is
  //     computed here. What kore.k establishes is the case where no count can exceed the supply
  //     because the need is made of the supply: every symbol whose result sort is S is a
  //     generator of the sentence (no other symbol, and no parametric one but inj, can be at S:
  //     finPlainSort below is the reason. It admits only an S with no sort argument, and an
  //     instance of a declared result written with arguments, P{W}, is never argument-free, so a
  //     symbol is at S only where its declared result is S itself (cycResIs) or a bare sort
  //     parameter (finVarResult, which njNoOther fails but at inj); k-rust-a8, 2026-12-03 18:40),
  //     no sort lies below S in the written subsort relation's closure (sortHasBelow, section 18:
  //     no injected element), and S carries neither hook{}() nor hasDomainValues{}()
  //     (finPlainSort: no domain value, and no carrier a hook fixes); where every symbol whose result
  //     is a collection sort hooked over S is that collection's own unit, element or concatenation,
  //     such a sort's carrier, which follows S's, stays closed too (LISTHOLE's test njCollClosed;
  //     asked no more since lane NJGUARD and since removed, where it is not the cut is
  //     not shown and the set-aside rests on the SOUND-WEAKER argument at njOnlyGens). Then every element a read
  //     sentence names at S is a generator's value, and the elements the generators build from
  //     the other sorts' carriers (closed under the generators, which are S's only symbols) are,
  //     in a model of the other sentences, a carrier for S at which the sentences kore.k reads at
  //     S (one-value, equation, equality and apart sentences of S's symbols) still hold and the
  //     no-junk sentence holds too. Elsewhere, an over-count refuted (by meaning no model, which
  //     kore.k does not answer here) or one not excluded, the sentence is held as bearing and the
  //     ticket stands.
  //   - every read sentence at S is one the establishment covers (njReadsAt, rule
  //     [t423-condnf-nojunk-readforms]; k-rust-a8's ruling of 2026-12-01 on CONDNF3's measure (b)).
  //     The argument above holds the sentences kore.k reads at S to one-value, equation, equality
  //     and apart sentences of S's symbols, and one-way sentences of a symbol no equation equates
  //     (rule [t423-condnf-nojunk-oneway], ONEWAY). A read sentence at S of another form is not
  //     shown to hold at the generators' carrier, and the set-aside fails there: the one way form
  //     of a symbol heading an equation's left side, a no-junk sentence section 3b reads, and a one-value sentence of a symbol applied at sort
  //     arguments (factInst). The last is an existential at S that names no generator's element:
  //     inj{E, S}(X) is no generator (injections are left to the written subsort relation,
  //     sortHasBelow, and njNoOther passes them over), so its one-value sentence puts an element
  //     of S at each element of E whether or not it lies in a generator's image. With
  //     f(inj{E, S}(X)) = X read and two apart elements of E, \or{S}(a, \bottom{S}()) leaves the
  //     text no model (native/controls/c3981-condnfgaps-nojunk-exists-inst-nomodel). The one-value
  //     form is covered at a symbol with no sort arguments (its result sort is S only where it is
  //     a generator, njNoOther), and at one applied at sort arguments only where its witness sort
  //     is other than S at every instance and its arguments are variables (njOneValInst, rule
  //     [njparam-nojunk-onevalue-inst], NJPARAM: an element of another sort's carrier, which the
  //     restriction leaves as it was). (ITEREAD's form for ite's one-value sentence went with P3CUT3:
  //     where ite is declared, njOnlyGens fails, njNoOther holding ite as another symbol at S.)
  //   - no read sentence applies a symbol whose declared result is a sort parameter at an instance
  //     whose result is S, or one that may be S (a sort variable in it) (njInjIntoA, rule
  //     [t423-condnf-nojunk-inj]; k-rust-a8's ruling of 2026-12-01 on CONDNF6: the inj hole is a
  //     soundness hole). The over-count test above counts the symbols whose declared result sort is
  //     S (njNoOther, cycResIs) and passes inj over: its result is the parameter To, and an
  //     injected element is left to the written subsort relation (sortHasBelow). That relation is
  //     only what the subsort attributes write (kk:t399-inj-coherence-convention [ruling.kore] (4));
  //     inj{E, S} applied in a read sentence is a symbol at S all the same, whatever pairs are
  //     written, and its values are elements of S's carrier no generator need build. A symbol
  //     applied to the empty set denotes the empty set (introduction-to-matching-logic.tex:704-715,
  //     which t399 [ruling.kore] (5) reads), so the read equation f(inj{E, S}(X)) = X alone, with
  //     no one-value sentence of inj written, makes inj{E, S}(x) a nonempty set of S's elements at
  //     every x of E, and f's values there tell them apart: with two apart elements of E,
  //     \or{S}(a, \bottom{S}()) leaves the text no model, while the read sentence is an equation,
  //     a covered form (native/controls/c4190-condnfinj-nojunk-inj-equation-nomodel; before
  //     CONDNFINJ the sentence was set aside there and the split answered a value at a text with
  //     no model). The generators' carrier is a carrier for S only where every symbol a read
  //     sentence applies at S is among the generators, so the set-aside fails wherever a read
  //     sentence injects into S. Every symbol whose declared result is a bare sort parameter but
  //     inj fails njNoOther already (finVarResult), and one whose declared result is written with
  //     arguments, P{W}, is never at S here: njReadsAt is read only beside njOnlyGens, which opens
  //     with finPlainSort, and finPlainSort
  //     admits only an S with no sort argument, and an instance of P{W} never is one
  //     (finPlainSort is the reason, not njNoOther's declared comparison; k-rust-a8, 2026-12-03
  //     18:40). So the test is inj's in effect; it is written over every bare-parameter symbol, the declaration's
  //     result read at the instance (instResult), and needs no attribute. ITEREAD's exception for
  //     ite's one-value sentence (njIteOne) went with P3CUT3: njNoOther holds ite as another symbol at
  //     S unless the no-junk sentence lists ite as a generator, so it changed a value only at such a
  //     text, where the sentence is now held as bearing (a ticket, never a value; see below).
  // Every other unread sentence, and a no-junk sentence that meets the closure (which lies within
  // [t423-condnf-closure]'s set, so it meets that too), stays in the gate's List, where
  // [t423-condnf-unread] holds it as bearing where it meets the closure.

  // Apart from the closure, the sentence leaves the List (P3CUT4: until then only where it had a
  // base, no over-count and covered read sentences, and otherwise held as one that bears, njEmpty).
  rule njKeep(.List, _, _, _) => .List
  rule [t423-condnf-nojunk-apart]: njKeep(ListItem(unreadSen(_, P:KorePattern, _, I:SenInfo)) Us, As:List, facts(Fu, Di, In, At, Sy), rel(Fs, Ss))
    => njKeep(Us, As, facts(Fu, Di, In, At, Sy), rel(Fs, Ss))
    requires njAt(P) andBool notBool elemMeets(I, Fs, Ss)
  // The read sentences at S (readSen items of the gate's whole List: at S where S is a sort of
  // theirs as the element closure takes them, or where a sort variable of theirs can constrain an
  // element), each of a form the establishment covers and none injecting into S (njInjIntoA).
  rule njReadsAt(Fu, At, Sy, \or { S:KoreSort } ( _:KorePatterns ), As:List) => njReadForms(Fu, At, Sy, S, As)
  rule njReadsAt(_, _, _, _, _) => false [owise]
  rule njReadForms(_, _, _, _, .List) => true
  // Every read sentence, at S or not, injects nothing into a collection sort over S (njCollInj, rule
  // [listhole-nojunk-coll-inj]).
  // Each read sentence P at S must satisfy, with G = njAtS(Sy, S, P) and C = njCollAt(At, Sy, S, P):
  // (notBool G orBool Y) andBool (notBool (G orBool C) orBool njWit(At, Sy, S, P)) andBool njCollFree,
  // Y the covered-form test (a covered form injecting nothing into S). Guard first
  // (NJREADCOST, cost only; k-rust-a8's ruling of 2026-12-05): G is computed once per sentence and
  // sort and passed as njReadBy's first argument. At G = true the first conjunct is Y and the second is
  // njWit, so C is not asked; at G = false the first conjunct is true and the second is njWit at
  // C = true and true at C = false (njWitAt, which asks njWit only at its guard true). Each skipped
  // function (Y's tests, C, njWit) is total, so evaluating it where the guard already decides its
  // conjunct changes no value: at every guard value both forms give the same Bool.
  // No exemption reads ite's one-value sentence (P3CUT3): ite's declared result is a sort variable, so njNoOther
  // fails at every S unless ite is a generator of the sentence (njNoOtherDecl), and then njOnlyGens,
  // the conjunct beside njReadsAt in [t423-condnf-nojunk-generated], is false; there the exemption could
  // make njReadsAt true only where the set-aside failed anyway. Where a text does list ite as a
  // generator, ite's one-value sentence is now uncovered and the sentence held as bearing: a ticket
  // where the exemption gave a value. No control has that shape (kompile writes no-junk sentences
  // over constructors, and ite is a hooked function); the loss is a ticket, never a wrong value.
  // The loss is accepted (the coordinator's decision on P3CUT3, 2026-12-10): if real compiler
  // output ever shows a no-junk sentence listing a hooked function as a generator, it becomes a
  // control and the exemption is decided then.
  rule [t423-condnf-nojunk-readforms]: njReadForms(Fu, At, Sy, S:KoreSort, ListItem(readSen(P:KorePattern, _)) L)
    => njReadBy(njAtS(Sy, S, P), Fu, At, Sy, S, P) andBool njReadForms(Fu, At, Sy, S, L)
  rule njReadBy(true, Fu, At, Sy, S:KoreSort, P:KorePattern)
    => (njFormOk(P) orBool njOneWayOk(Fu, P) orBool njOneValInst(Fu, Sy, S, P)) andBool notBool njInjIntoA(Sy, S, P)
       andBool njWitAt(true, At, Sy, S, P) andBool njCollFree(At, Sy, S, P)
  rule njReadBy(false, _, At, Sy, S:KoreSort, P:KorePattern)
    => njWitAt(njCollAt(At, Sy, S, P), At, Sy, S, P) andBool njCollFree(At, Sy, S, P)
  rule njCollFree(At, Sy, S:KoreSort, P:KorePattern) => notBool njCollInj(At, Sy, S, P)
  rule njReadForms(Fu, At, Sy, S:KoreSort, ListItem(_) L) => njReadForms(Fu, At, Sy, S, L) [owise]
  // Every binder over the restricted carriers witnessed (SINGLEWIT; k-rust-a8's NJALONE review, its
  // CONDITION, on the single-sort path). The set-aside's argument ([t423-condnf-nojunk-generated];
  // [t423-condnf-nojunk-apart] until P3CUT4) takes a model M of every sentence but the no-junk one and cuts S's carrier, and the
  // carriers of the collections over S, to the generators' image C, giving M'. Every symbol of result
  // S is a generator (njOnlyGens), so C is closed under every symbol a read sentence
  // applies, and the cut keeps the value of every TERM (variables and applications) at each valuation
  // into M'. That is all the read forms' "still hold" uses where the only existential is the
  // one-value sentence's \exists V. V = f(X..), whose witness is the term f(X..), a value in M'. But
  // njFormOk's equation forms take any premise and sides, and an existential over S inside one has no
  // term for its witness: \not(\exists X:T. h(X) = e2) as a premise is the empty set at M where a junk
  // element x has h(x) = e2, and the whole carrier at M', which drops x; the conclusion it then demands
  // need not hold (native/controls/c4660-singlewit-read-exists-nomodel: T = {a} no-junk, h(a) = e1,
  // f() = e1, f() = e2 under that premise, a text with no model whose every read sentence a form
  // covers). So each read sentence at S or at a collection over S (njAtS, njCollAt) must also be shown to hold at M' by its class at the
  // restricted sorts (wtResT: S, a collection over S, a sort written with a variable that may be S):
  // 2, its denotation at M' is M's at every valuation into M'; 1, it is M's intersected with M''s
  // carrier of its sort; 0, neither is shown. A variable and \bottom are 2, a \dv 2 but at a restricted
  // sort with no domain values (rule [t396nj-dv-plain-not-kept] below); an application of 2s
  // is 2 (closure), of anything else 0; \top is 1; \and is 2 where an operand is 2, else 1 where every
  // operand is 1 or 2; \or the least of its operands; \not, \implies, \iff 1 of 1s (intersecting with
  // the carrier commutes with union, intersection and complement within it); \exists and \forall keep
  // their body's class where the bound variable's sort is restricted at no instance, else 0 (the union
  // or intersection is over fewer elements), but for a one-point \exists, which keeps its body's class
  // at any sort (wtOnePoint, rule [c10reads-nojunk-onepoint] below); \equals, \in and \ceil are 1 of 2s (a set's equality,
  // meeting or non-emptiness is kept where the sets are), \floor too where its operand's sort is no
  // restricted sort (a set that is not the whole of M's carrier may be the whole of C); \mu and \nu
  // are 0 at a restricted set variable. At an unrestricted sort M''s carrier is M's, so 1 is 2 there.
  // A sentence of class 1 or 2 denotes at M' what it denotes at M (M's whole carrier) cut to M''s
  // carrier, M''s whole carrier: it holds. At the top (njWitTop): a \forall prefix is stripped (the
  // sentence holds at fewer valuations); a one-value sentence holds where its witness is 2 (one
  // element of M, kept: the existential is witnessed by a term, as the one-value forms njFormOk and
  // njOneValInst take it). Anything else is 0, an existential over a
  // restricted sort in particular, and the sentence is not covered (READS). Rewrite axioms are no read sentence (readAxiom takes none), and the
  // sentences are read through their aliases (axiomsRead), so an application here is a symbol's.
  // This test only removes acceptances. This is narrower than
  // preservation by polarity (an existential in negative position and a \forall in positive position
  // are kept by a substructure, as a universal sentence is); widening to it is its own change. The
  // classifier is NJALONE2's; here the restricted sorts are the one sort S. Alternative (MUTATIONS.toml
  // singlewit-nojunk-read-witnessed-dropped): the read forms as 5b took them.

  // notBool B orBool njWit, its guard B first (NJREADCOST: njWit only where B holds; njReadBy passes B).
  rule njWitAt(true, At, Sy, S:KoreSort, P:KorePattern) => njWit(At, Sy, S, P)
  rule njWitAt(false, _, _, _, _) => true
  rule [singlewit-nojunk-read-witnessed]: njWit(At, Sy, S:KoreSort, P:KorePattern) => njWitTop(At, Sy, ListItem(S), P)
  rule njWitTop(At, Sy, Rs, \forall { _:KoreSort } ( _:KoreElemVar , Q:KorePattern )) => njWitTop(At, Sy, Rs, Q)
  rule njWitTop(At, Sy, Rs, \exists { _:KoreSort } ( `kore'ElemVar`(V:KoreId, T:KoreSort) , \equals { _:KoreSort , _:KoreSort } ( `kore'ElemVar`(V, T) , W:KorePattern ) ))
    => wtCl(At, Sy, Rs, W) ==Int 2
  rule njWitTop(At, Sy, Rs, \exists { _:KoreSort } ( `kore'ElemVar`(V:KoreId, T:KoreSort) , \equals { _:KoreSort , _:KoreSort } ( W:KorePattern , `kore'ElemVar`(V, T) ) ))
    => wtCl(At, Sy, Rs, W) ==Int 2
  rule njWitTop(At, Sy, Rs, P:KorePattern) => wtCl(At, Sy, Rs, P) >=Int 1 [owise]
  // a restricted sort: S, a collection over S, or one written with a variable that may be S
  rule wtResT(_, _, .List, _) => false
  rule wtResT(At, Sy, ListItem(S:KoreSort) L, T:KoreSort) => T ==K S orBool njSortMayBe(T, S) orBool njCollOver(At, Sy, S, T) orBool wtResT(At, Sy, L, T)
  rule wtResT(At, Sy, ListItem(_) L, T:KoreSort) => wtResT(At, Sy, L, T) [owise]
  rule wtUp(_, _, _, _, 0) => 0
  rule wtUp(At, Sy, Rs, T:KoreSort, C:Int) => #if wtResT(At, Sy, Rs, T) #then C #else 2 #fi [owise]
  rule wtClH(0) => 0
  rule wtClH(_) => 1 [owise]
  rule wtClPred(2) => 1
  rule wtClPred(_) => 0 [owise]
  rule wtClAnd(Mn:Int, Mx:Int) => #if Mn ==Int 0 #then 0 #else #if Mx ==Int 2 #then 2 #else 1 #fi #fi
  rule wtClBind(true, _, _, _, _, _) => 0
  rule wtClBind(false, At, Sy, Rs, T:KoreSort, C:Int) => wtUp(At, Sy, Rs, T, C)
  rule wtClMin(_, _, _, .List) => 2
  rule wtClMin(At, Sy, Rs, ListItem(P:KorePattern) L) => minInt(wtCl(At, Sy, Rs, P), wtClMin(At, Sy, Rs, L))
  rule wtClMin(_, _, _, ListItem(_) _) => 0 [owise]
  rule wtClMax(_, _, _, .List) => 1
  rule wtClMax(At, Sy, Rs, ListItem(P:KorePattern) L) => maxInt(wtCl(At, Sy, Rs, P), wtClMax(At, Sy, Rs, L))
  rule wtClMax(_, _, _, ListItem(_) _) => 0 [owise]
  rule wtCl(_, _, _, `kore'ElemVar`(_:KoreId, _:KoreSort)) => 2
  rule wtCl(_, _, _, `kore'SetVar`(_:KoreSetVarId, _:KoreSort)) => 2
  // A \dv at a restricted sort is 2 only where the sort has domain values (T396NJ; it was 2 at any
  // sort). At a sort with a hook or hasDomainValues{}() its domain values are generators
  // (kk:t396-ctor-attribute-alone (13)-(14)), so they lie within C and keep their denotation. At a
  // restricted sort with neither (a plain S, which finPlainSort admits) a \dv is no
  // generator: (14) counts domain values only at a sort with domain values, and under
  // kk:t815-dv-outside-domain's default no-sentence it is a pattern of S that no convention
  // constrains, so in a model M of the other sentences its set may hold elements outside C, which the
  // cut to C drops: its denotation is not kept, class 0 (a sort variable that may be S, or a sort
  // with arguments, likewise: no domain value is shown a generator there). Control
  // native/controls/c5327-probec3-nojunk-bare-dv-kept-nomodel: n puts g(\dv{S}("x")) = c's \dv within
  // {a}; read as kept, the set-aside passed n and the run answered {b} where the default end is no
  // model. Alternative (MUTATIONS.toml t396nj-dv-plain-kept): 2 at every sort, as before.
  rule [t396nj-dv-plain-not-kept]: wtCl(At, Sy, Rs, \dv { T:KoreSort } ( _:KoreString )) => #if wtResT(At, Sy, Rs, T) andBool notBool wtDvGen(At, T) #then 0 #else 2 #fi
  rule wtDvGen(At, `kore'Sort'App`(N:KoreId, .KoreSorts)) => notBool finPlainSort(At, `kore'Sort'App`(N, .KoreSorts)) requires N in_keys(At)
  rule wtDvGen(_, _) => false [owise]
  rule wtCl(_, _, _, \bottom { _:KoreSort } ( )) => 2
  rule wtCl(At, Sy, Rs, \top { T:KoreSort } ( )) => wtUp(At, Sy, Rs, T, 1)
  rule wtCl(At, Sy, Rs, `kore'App`(_:KoreSymbolId, _:KoreSorts, Ps:KorePatterns)) => #if wtClMin(At, Sy, Rs, patList(Ps)) ==Int 2 #then 2 #else 0 #fi
  rule wtCl(At, Sy, Rs, \and { T:KoreSort } ( Ps:KorePatterns )) => wtUp(At, Sy, Rs, T, wtClAnd(wtClMin(At, Sy, Rs, patList(Ps)), wtClMax(At, Sy, Rs, patList(Ps))))
  rule wtCl(At, Sy, Rs, \or { T:KoreSort } ( Ps:KorePatterns )) => wtUp(At, Sy, Rs, T, wtClMin(At, Sy, Rs, patList(Ps)))
  rule wtCl(At, Sy, Rs, \not { T:KoreSort } ( A:KorePattern )) => wtUp(At, Sy, Rs, T, wtClH(wtCl(At, Sy, Rs, A)))
  rule wtCl(At, Sy, Rs, \implies { T:KoreSort } ( A:KorePattern , B:KorePattern )) => wtUp(At, Sy, Rs, T, wtClH(minInt(wtCl(At, Sy, Rs, A), wtCl(At, Sy, Rs, B))))
  rule wtCl(At, Sy, Rs, \iff { T:KoreSort } ( A:KorePattern , B:KorePattern )) => wtUp(At, Sy, Rs, T, wtClH(minInt(wtCl(At, Sy, Rs, A), wtCl(At, Sy, Rs, B))))
  rule wtCl(At, Sy, Rs, \exists { T:KoreSort } ( `kore'ElemVar`(Y:KoreId, V:KoreSort) , A:KorePattern )) => wtClBind(wtResT(At, Sy, Rs, V) andBool notBool wtOnePoint(Y, V, A), At, Sy, Rs, T, wtCl(At, Sy, Rs, A))
  rule wtCl(At, Sy, Rs, \forall { T:KoreSort } ( `kore'ElemVar`(_:KoreId, V:KoreSort) , A:KorePattern )) => wtClBind(wtResT(At, Sy, Rs, V), At, Sy, Rs, T, wtCl(At, Sy, Rs, A))
  rule wtCl(At, Sy, Rs, \equals { _:KoreSort , T:KoreSort } ( A:KorePattern , B:KorePattern )) => wtUp(At, Sy, Rs, T, wtClPred(minInt(wtCl(At, Sy, Rs, A), wtCl(At, Sy, Rs, B))))
  rule wtCl(At, Sy, Rs, \in { _:KoreSort , T:KoreSort } ( A:KorePattern , B:KorePattern )) => wtUp(At, Sy, Rs, T, wtClPred(minInt(wtCl(At, Sy, Rs, A), wtCl(At, Sy, Rs, B))))
  rule wtCl(At, Sy, Rs, \ceil { _:KoreSort , T:KoreSort } ( A:KorePattern )) => wtUp(At, Sy, Rs, T, wtClPred(wtCl(At, Sy, Rs, A)))
  rule wtCl(At, Sy, Rs, \floor { S:KoreSort , T:KoreSort } ( A:KorePattern )) => wtClBind(wtResT(At, Sy, Rs, S), At, Sy, Rs, T, wtClPred(wtCl(At, Sy, Rs, A)))
  rule wtCl(At, Sy, Rs, \mu { } ( `kore'SetVar`(_:KoreSetVarId, V:KoreSort) , A:KorePattern )) => wtClBind(wtResT(At, Sy, Rs, V) orBool wtCl(At, Sy, Rs, A) =/=Int 2, At, Sy, Rs, V, 2)
  rule wtCl(At, Sy, Rs, \nu { } ( `kore'SetVar`(_:KoreSetVarId, V:KoreSort) , A:KorePattern )) => wtClBind(wtResT(At, Sy, Rs, V) orBool wtCl(At, Sy, Rs, A) =/=Int 2, At, Sy, Rs, V, 2)
  rule wtCl(_, _, _, _) => 0 [owise]
  // A one-point \exists (C10READS, at
  // native/controls/c10-t211-owise-premise):\exists{T}(Y:V, \and{T}(\in{V, T}(X:V, Y:V), Q)), X an
  // element variable other than Y, the shape of an owise premise's sibling argument; since C10READS2
  // the \in conjunct anywhere in a tree of \and under the binder (below). By meaning: an element variable denotes one
  // element at a valuation, and \in(X, Y) is \ceil(X \and Y) (introduction-to-matching-logic.tex's
  // definedness, kk:t746-definedness-equality-membership), so it denotes T's whole carrier where X and
  // Y are one element and the empty set elsewhere. So at a valuation r the \and is empty at every
  // value of Y but r(X), and the union \exists takes over Y's carrier is the \and at the one valuation
  // r[r(X)/Y] (kk:t745-propositional-connectives-quantifiers). At a valuation r into the cut model M'
  // ([singlewit-nojunk-read-witnessed] above), r(X) lies in M''s carrier of V whether V is restricted
  // or not, so r[r(X)/Y] is a valuation into M' too, and the union over M's carrier and the union over
  // M''s carrier are both the \and at that valuation: the binder is witnessed by the variable X, as the
  // one-value sentence's binder is by its term, and the \exists keeps its body's class as at an
  // unrestricted binder (wtClBind's false flag). Q's own class still decides: a binder inside Q that no
  // term witnesses gives 0 as before. Where it bears: c10's owise premise
  // \not(\or(\exists Y:S. \and(X0 \in Y, Y \in a), \bottom)), beside X0 \in Z, puts an \exists over the
  // no-junk sort S under a \not; its truth at X0 is "X0 is not a's element", the same at each X0 of
  // the generators' carrier in M and in M', so the owise equation holds at that carrier, the read
  // forms are covered, and c10's end {b} is answered with no ticket. X =/=K Y: where X is Y the
  // conjunct is \in(Y, Y), the whole carrier at every Y, and the \exists is \exists Y. Q, a union over
  // fewer elements at M' (native/controls/c4871-c10reads-self-in-exists-nomodel, the near-miss of
  // c4660; alternative MUTATIONS.toml c10reads-nojunk-onepoint-self). The rule has no removal mutant:
  // removing it turns njWit false only, which removes an acceptance (njWit's test only removes
  // acceptances, above), so it withholds c10's end and gives no other value or nomodel set.
  // The \and tree (C10READS2, rule [c10reads2-nojunk-onepoint-nested]): kompile nests an owise
  // premise's conjuncts, \and(\top, \and(\in(X0, Y), \top)) at t211 and deeper beside more arguments,
  // so the \in conjunct is looked for at any operand of the body's \and, and of an \and among them, at
  // any depth and arity; \top and every other operand is a leaf, a binder among them. By meaning:
  // \and denotes the intersection of its operands (kk:t745-propositional-connectives-quantifiers), so
  // a tree of \and denotes the intersection of its leaves however it is nested, and where one leaf is
  // \in(X, Y), X other than Y, the tree is empty at every value of Y but r(X), whatever the other
  // leaves are: the argument above holds with Q the intersection of the other leaves. One such leaf
  // suffices, wherever it sits, and a leaf \in(Y, Y) beside it changes nothing (it is the whole
  // carrier). Only \and is descended: under \or a disjunct \in(X, Y) leaves Y free at the other
  // disjuncts' values, and under \not or \implies the \in's complement is the whole carrier at
  // every Y but r(X), so neither forces Y. Where it bears: native/controls/c4872-c10reads2-nested-onepoint,
  // c10 with kompile's nesting, f's result a sort other than the bound one, answers c10's end {b}. A
  // reading that stops at the body's own operands (MUTATIONS.toml c10reads2-nojunk-onepoint-depth1)
  // answers the ticket there, no value, so c4872 does not tell it apart. It is killed at
  // controls/c10402-c10reads2-onepoint-below-ceil (lane KILLERS D3), Inside and owed: canonAxioms writes
  // the body's \ceil(Y) first and nests the \in conjunct one \and down, the depth-1 reading classes the
  // \exists 0, and the mutant answers a ticket where the argued end is a conditioned list (a8's kill
  // rule: an owed end that rejects the mutant's answer and accepts the baseline's). (The COUNT check's premise reader
  // used the same search from C10READS3 until P3CUT2 retired that check with the other whole-text
  // checks.)
  rule wtOnePoint(Y:KoreId, V:KoreSort, \and { _:KoreSort } ( Ps:KorePatterns )) => wtOnePointAll(Y, V, patList(Ps))
  rule wtOnePoint(_, _, _) => false [owise]
  rule wtOnePointAll(_, _, .List) => false
  rule wtOnePointAll(Y:KoreId, V:KoreSort, ListItem(P:KorePattern) L) => wtOnePointAt(Y, V, P) orBool wtOnePointAll(Y, V, L)
  rule wtOnePointAll(Y:KoreId, V:KoreSort, ListItem(_) L) => wtOnePointAll(Y, V, L) [owise]
  rule [c10reads-nojunk-onepoint]: wtOnePointAt(Y:KoreId, V:KoreSort, \in { _:KoreSort , _:KoreSort } ( `kore'ElemVar`(X:KoreId, V) , `kore'ElemVar`(Y, V) ))
    => X =/=K Y
  // PREMBIND (review r17 blind1-step5b, S5B-03): the same leaf written \in(Y, X). \in(P, Q) is
  // \ceil(\and(P, Q)) (kk:t746-definedness-equality-membership (1)) and \and is commutative, so
  // \in(Y, X) is the whole carrier exactly where \in(X, Y) is, and empty elsewhere: the argument above
  // holds as written (DECISIONS 2026-12-14: \in operand order is a same-theory relation in premises,
  // F2). X =/=K Y keeps the two rules apart: a leaf \in(Y, Y) is the rule above's alone.
  // native/controls/c11712 (c10402 with the leaf swapped) answers c10402's end.
  rule [premise-in-onepoint-second]: wtOnePointAt(Y:KoreId, V:KoreSort, \in { _:KoreSort , _:KoreSort } ( `kore'ElemVar`(Y, V) , `kore'ElemVar`(X:KoreId, V) ))
    => true
    requires X =/=K Y
  rule [c10reads2-nojunk-onepoint-nested]: wtOnePointAt(Y:KoreId, V:KoreSort, \and { _:KoreSort } ( Ps:KorePatterns )) => wtOnePointAll(Y, V, patList(Ps))
  rule wtOnePointAt(_, _, _) => false [owise]
  // A sentence at S: S among its sorts as the element closure takes them, or a sort of one of its
  // elements, written with a sort variable, that some instance makes S (rule
  // [wtbase2-nojunk-at-sort-var], WTBASE2). By meaning: a sentence with sort variables holds where
  // each instance holds, and the restriction of S's carrier changes an instance's truth only where
  // one of its elements (a variable's, a bound variable's, a \dv's, \next's or \rewrites's sort, or
  // an application's argument and result sorts, the declaration's at the application's sort
  // arguments) is at S. Sorts are terms, so an instance of a sort variable may be S, while an
  // instance of a sort application keeps its head: MInt{W} is at S at no W unless S is an MInt
  // instance. A connective's or a predicate's sort constrains no element (R in axiom{R}, above).
  // The closure's test (termSortVars, elemMeets) is not narrowed: it asks whether a sentence can
  // meet any sort of a set, an instance of MInt{W} among them. Before WTBASE2 every sentence with a
  // sort variable in an element's sort was at S: c3653's one-value schemas of MINT's hooks at
  // MInt{W}, an instance of which is never S. Alternative (MUTATIONS.toml
  // wtbase2-nojunk-at-sort-var-dropped): any sort variable written at an element puts the sentence at S.

  // njAtS(Sy, S, P) is S in elemFactSorts(Sy, P) orBool njVarAt(Sy, S, P), where njVarAt(Sy, S, P)
  // is njVarAtHere(Sy, S, Q) at some subpattern Q of P (P itself among them). One walk (COSTJSON2,
  // cost only; before it njAtS walked P twice, building elemFactSorts' Set, and njVarAt with its List
  // walker carried the label now on njAtHere). By its rules elemFactSorts(Sy, P) is the union, over
  // the same Q (subPatterns' KorePattern items, recursively; elemFactSortsAll and njAtWalkAll pass
  // over the same other items), of noVarSorts(sortsHere(Q)) |Set declSorts(Sy, Q). S is in
  // noVarSorts(L) exactly where S is in L and sortVarsOf(S) is empty (noVarSorts keeps an item of L
  // just when it has no sort variable), so njAtS is the disjunction over those Q of njAtHere's three
  // tests, which njAtWalk takes in tree order, by induction on P. Every function the walk skips
  // after a true test is total, so stopping there changes no value.
  rule njAtS(Sy, S:KoreSort, P:KorePattern) => njAtWalk(Sy, S, sortVarsOf(S) ==K .Set, P)
  rule njAtWalk(Sy, S:KoreSort, G:Bool, P:KorePattern) => njAtHere(Sy, S, G, P) orBool njAtWalkAll(Sy, S, G, subPatterns(P))
  rule njAtWalkAll(_, _, _, .List) => false
  rule njAtWalkAll(Sy, S:KoreSort, G:Bool, ListItem(P:KorePattern) L) => njAtWalk(Sy, S, G, P) orBool njAtWalkAll(Sy, S, G, L)
  rule njAtWalkAll(Sy, S:KoreSort, G:Bool, ListItem(_) L) => njAtWalkAll(Sy, S, G, L) [owise]
  rule [wtbase2-nojunk-at-sort-var]: njAtHere(Sy, S:KoreSort, G:Bool, P:KorePattern)
    => (G andBool S in sortsHere(P)) orBool S in declSorts(Sy, P) orBool njVarAtHere(Sy, S, P)
  rule njVarAtHere(_, S:KoreSort, `kore'ElemVar`(_:KoreId, T:KoreSort)) => njSortMayBe(T, S)
  rule njVarAtHere(_, S:KoreSort, `kore'SetVar`(_:KoreSetVarId, T:KoreSort)) => njSortMayBe(T, S)
  rule njVarAtHere(Sy, S:KoreSort, `kore'App`(F:KoreSymbolId, Ss:KoreSorts, _:KorePatterns)) => njVarAtDecl(Sy:Map [ F ] orDefault F, Ss, S)
    requires F in_keys(Sy)
  rule njVarAtHere(Sy, S:KoreSort, `kore'App`(F:KoreSymbolId, Ss:KoreSorts, _:KorePatterns)) => njSortsMayBe(sortList(Ss), S)
    requires notBool F in_keys(Sy)
  // An entry that is no SymDecl answers as an absent key does, the rule just above, by a rule of its
  // own (CASTS1B, k-rust-a8's ruling 1 of 2026-12-04), not by njDeclMayBe's [owise], which is there
  // for an alias. No text reaches it: the symbol map's writer invariant beside readSentence.
  rule njVarAtDecl(Sd:SymDecl, Ss:KoreSorts, S:KoreSort) => njDeclMayBe(Sd, Ss, S)
  rule njVarAtDecl(_, Ss:KoreSorts, S:KoreSort) => njSortsMayBe(sortList(Ss), S) [owise]
  rule njVarAtHere(_, S:KoreSort, \dv { T:KoreSort } ( _:KoreString )) => njSortMayBe(T, S)
  rule njVarAtHere(_, S:KoreSort, \next { T:KoreSort } ( _:KorePattern )) => njSortMayBe(T, S)
  rule njVarAtHere(_, S:KoreSort, \rewrites { T:KoreSort } ( _:KorePattern , _:KorePattern )) => njSortMayBe(T, S)
  rule njVarAtHere(_, S:KoreSort, \exists { _:KoreSort } ( `kore'ElemVar`(_:KoreId, T:KoreSort) , _:KorePattern )) => njSortMayBe(T, S)
  rule njVarAtHere(_, S:KoreSort, \forall { _:KoreSort } ( `kore'ElemVar`(_:KoreId, T:KoreSort) , _:KorePattern )) => njSortMayBe(T, S)
  rule njVarAtHere(_, S:KoreSort, \mu { } ( `kore'SetVar`(_:KoreSetVarId, T:KoreSort) , _:KorePattern )) => njSortMayBe(T, S)
  rule njVarAtHere(_, S:KoreSort, \nu { } ( `kore'SetVar`(_:KoreSetVarId, T:KoreSort) , _:KorePattern )) => njSortMayBe(T, S)
  rule njVarAtHere(_, S:KoreSort, \left-assoc { } ( `kore'App`(_:KoreSymbolId, Ss:KoreSorts, _:KorePatterns) )) => njSortsMayBe(sortList(Ss), S)
  rule njVarAtHere(_, S:KoreSort, \right-assoc { } ( `kore'App`(_:KoreSymbolId, Ss:KoreSorts, _:KorePatterns) )) => njSortsMayBe(sortList(Ss), S)
  rule njVarAtHere(_, _, _:KorePattern) => false [owise]
  // an application's argument and result sorts, the declaration's at its sort arguments (an
  // argument that is no variable, \top{W}() say, is an element position too); the sort arguments
  // themselves where the declaration does not instantiate
  rule njDeclMayBe(sym(Vs:KoreSortVars, As:KoreSorts, R:KoreSort, _), Ss:KoreSorts, S:KoreSort) => njInstMayBe(instOf(Vs, Ss, .Map), sortList(As) ListItem(R), S, Ss)
  rule njDeclMayBe(_, Ss:KoreSorts, S:KoreSort) => njSortsMayBe(sortList(Ss), S) [owise]
  rule njInstMayBe(theta(_), .List, _, _) => false
  rule njInstMayBe(theta(Th), ListItem(T:KoreSort) L, S:KoreSort, Ss:KoreSorts) => njSortMayBe(substSort(Th, T), S) orBool njInstMayBe(theta(Th), L, S, Ss)
  rule njInstMayBe(_, _, S:KoreSort, Ss:KoreSorts) => njSortsMayBe(sortList(Ss), S) [owise]
  rule njSortsMayBe(.List, _) => false
  rule njSortsMayBe(ListItem(T:KoreSort) L, S:KoreSort) => njSortMayBe(T, S) orBool njSortsMayBe(L, S)
  rule njSortsMayBe(ListItem(_) L, S:KoreSort) => njSortsMayBe(L, S) [owise]
  // a sort written with a variable, of which some instance may be S
  rule njSortMayBe(T:KoreSort, S:KoreSort) => sortVarsOf(T) =/=K .Set andBool njHeadMayBe(T, S)
  rule njHeadMayBe(`kore'Sort'App`(N:KoreId, _:KoreSorts), `kore'Sort'App`(N2:KoreId, _:KoreSorts)) => N ==K N2
  rule njHeadMayBe(_, _) => true [owise]
  // An application, anywhere in the sentence, of a symbol whose declared result is a sort
  // parameter, at an instance whose result is S or holds a sort variable.
  rule njInjIntoA(Sy, S:KoreSort, `kore'App`(F:KoreSymbolId, Ss:KoreSorts, Ps:KorePatterns))
    => njInjAt(S, Sy:Map [ F ] orDefault F, Ss) orBool njInjIntoAll(Sy, S, patList(Ps))
    requires F in_keys(Sy)
  rule njInjIntoA(Sy, S:KoreSort, P:KorePattern) => njInjIntoAll(Sy, S, subPatterns(P)) [owise]
  // Represent the same test for all S at once. Only a declaration with a sort variable as
  // result contributes. Its instance counts at that result alone if ground, at every S if
  // any sort variable remains. keptAnySort is a separate KItem, never a KoreSort.
  rule njInjAt(S:KoreSort, D, Ss:KoreSorts) => njTargetsSort(njInjTargets(D, Ss), S)
  rule [t423-condnf-nojunk-inj]: njInjTargets(D:SymDecl, Ss:KoreSorts)
    => njTarget(instResult(D, Ss)) requires finVarResult(D)
  rule njInjTargets(_, _) => .Set [owise]   // includes a non-SymDecl entry (CASTS3)
  rule njTarget(R:KoreSort) => SetItem(keptAnySort) requires sortVarsOf(R) =/=K .Set
  rule njTarget(R:KoreSort) => SetItem(R) [owise]
  rule njTargetsSort(Is:Set, S:KoreSort) => keptAnySort in Is orBool S in Is
  rule njInjIntoAll(_, _, .List) => false
  rule njInjIntoAll(Sy, S:KoreSort, ListItem(P:KorePattern) L) => njInjIntoA(Sy, S, P) orBool njInjIntoAll(Sy, S, L)
  rule njInjIntoAll(Sy, S:KoreSort, ListItem(_) L) => njInjIntoAll(Sy, S, L) [owise]
  // one value, either side, of a symbol with no sort arguments
  rule njFormOk(\exists { _:KoreSort } ( `kore'ElemVar`(V:KoreId, S:KoreSort) ,
                  \equals { _:KoreSort , _:KoreSort } ( `kore'ElemVar`(V, S) , `kore'App`(_:KoreSymbolId, .KoreSorts, _:KorePatterns) ) )) => true
  rule njFormOk(\exists { _:KoreSort } ( `kore'ElemVar`(V:KoreId, S:KoreSort) ,
                  \equals { _:KoreSort , _:KoreSort } ( `kore'App`(_:KoreSymbolId, .KoreSorts, _:KorePatterns) , `kore'ElemVar`(V, S) ) )) => true
  // apart
  rule njFormOk(\not { _:KoreSort } ( \and { _:KoreSort } ( `kore'Patterns`(`kore'App`(_:KoreSymbolId, _:KoreSorts, _:KorePatterns),
                  `kore'Patterns`(`kore'App`(_:KoreSymbolId, _:KoreSorts, _:KorePatterns), .KorePatterns)) ) )) => true
  // an equation or an equality, as readAxiom's three forms
  rule njFormOk(\implies { _:KoreSort } ( _:KorePattern , \equals { _:KoreSort , _:KoreSort } ( _:KorePattern , _:KorePattern ) )) => true
  rule njFormOk(\equals { _:KoreSort , _:KoreSort } ( _:KorePattern , _:KorePattern )) => true
  rule njFormOk(\forall { _:KoreSort } ( _:KoreElemVar , \implies { _:KoreSort } ( \equals { _:KoreSort , _:KoreSort } ( _:KorePattern , _:KorePattern ) ,
                  \equals { _:KoreSort , _:KoreSort } ( _:KorePattern , _:KorePattern ) ) )) => true
  rule njFormOk(_) => false [owise]
  // A no-junk sentence that meets the closure (UNSTG1; c99's \or at Exp of .E, the plus terms and
  // x, at the split on whether plus(x, x) is x's element). Where it has a base and no over-count
  // (njBase and njOnlyGens, the two tests above) and its sort S is a sort of the closed set, it
  // decides no fact the split can rest on, whatever symbols of the fact it applies. The fact is
  // about ground terms; every symbol whose result sort is S is a generator of the sentence, no sort
  // lies below S and S has neither a hook nor domain values (njOnlyGens), so every ground term at S
  // denotes elements of C, the elements the generators build from the other sorts' carriers and
  // from C itself, closed under them. Take any model of the other sentences and cut S's carrier to
  // C: C is not empty (njBase: a base has an element in every model, kk:t192-sort-no-constructor
  // (1)'s non-empty carriers kept); every element of C is a generator's value at arguments in C or
  // in another sort's carrier, so the no-junk sentence holds there (t710 (2), (5): it states the
  // one-step property and nothing else); the sentences kore.k reads at S (one-value, equation,
  // equality, apart and rewrite sentences of S's symbols) speak of every element of S at once or
  // name a value a generator builds, so they hold on C; and each ground term keeps its value, so
  // whether one ground term meets another is the same fact in the cut model. So the sentence adds
  // no model's fact beyond the other sentences' and removes no model they have: it cannot decide
  // the fact the split rests on (kk:t423-unstated-fact-conditional-end (6)(ii)), and the gate sets
  // it aside. Any other unread sentence written at S bears by itself, S lying in the closed set, so
  // the cut is never asked of a sentence the gate does not test. Where the base, the count or S's
  // place in the set is not established, the sentence stays in the gate's List (the rule below),
  // where it meets the set and bears, as before. "The sentences kore.k reads at S hold on C" is
  // established only where each is of a covered form and none injects into S (njReadsAt, CONDNF3's
  // measure (b) and CONDNFINJ: an application whose declared result is a sort parameter builds S's
  // elements no generator builds, so njOnlyGens' count misses it), the same test the apart rule above
  // asked for the same cut until P3CUT4 (COLAND3).
  rule [t423-condnf-nojunk-generated]: njKeep(ListItem(unreadSen(_, P:KorePattern, _, I:SenInfo)) Us, As:List, facts(Fu, Di, In, At, Sy), rel(Fs, Ss))
    => njKeep(Us, As, facts(Fu, Di, In, At, Sy), rel(Fs, Ss))
    requires (njAt(P) andBool elemMeets(I, Fs, Ss) andBool intersectSet(njSortOf(P), Ss) =/=K .Set
              andBool njBase(facts(Fu, Di, In, At, Sy), P) andBool njOnlyGens(facts(Fu, Di, In, At, Sy), P)
              andBool njReadsAt(Fu, At, Sy, P, As))
             andThenBool njGrounded(facts(Fu, Di, In, At, Sy), P, As, rel(Fs, Ss))
  // The base above shows that S keeps an element where S's carrier alone is cut: its argument sorts
  // keep M's carriers, non-empty (kk:t192-sort-no-constructor (1)). The gate sets aside every no-junk
  // sentence this rule and the next one pass, so the carriers are cut together (the substructure the
  // uncut carriers generate under the generators), and a base whose argument sort another set-aside
  // cuts may build nothing there (LATENT5B, K178 (1)): with \or{A}(\exists Y:B. f(Y), \bottom) and
  // \or{B}(\exists X:A. g(X), \bottom) each base takes the other's sort, the joint cut empties both,
  // and the two sentences together decide what neither decides alone (t710 (2), (5): each states the
  // one-step property, and together they leave A and B only infinite descending chains;
  // native/controls/c5970-latent5b-nojunk-joint-cut-decides, where d falling by 2 along a chain
  // decides c = k). So S must be grounded (njGround): a sort of a no-junk sentence of the List that
  // meets the closure, has a base, and whose base's argument sorts are each uncut or grounded, the
  // least fixed point from the uncut sorts. A sort is uncut where no unread no-junk sentence of the
  // List that meets the closure is written at it with S plain (finPlainSort, which both set-aside
  // rules ask; a no-junk sentence apart from the closure is set aside by
  // [t423-condnf-nojunk-apart], whose argument keeps that sort's carrier a model's, non-empty). A
  // set-aside of the next rule has a base at hooked sorts alone (njMcFixed), never cut, so its sort
  // is grounded wherever it is cut. A grounded sort has an element in the joint cut: its base's value
  // at elements of uncut or earlier grounded sorts is a generator's value, which the cut keeps. The
  // test over-approximates the cut (every such sentence taken as set aside), so it may keep a sentence
  // that could be set aside, never the converse. Alternative (MUTATIONS.toml
  // latent5b-nojunk-base-grounded-dropped): any base, as before LATENT5B.
  rule [latent5b-nojunk-base-grounded]: njGrounded(facts(Fu, Di, In, At, Sy), P:KorePattern, As:List, rel(Fs, Ss))
    => njSortOf(P) <=Set njGround(facts(Fu, Di, In, At, Sy), As, njCutSorts(As, At, Fs, Ss), .Set)
  rule njGrounded(_, _, _, _) => false [owise]   // not reached: the caller passes facts and a rel
  rule njCutSorts(.List, _, _, _) => .Set
  rule njCutSorts(ListItem(unreadSen(_, P:KorePattern, _, I:SenInfo)) L, At, Fs, Ss)
    => #if njAt(P) andThenBool elemMeets(I, Fs, Ss) #then njCutOf(At, njSortOf(P)) #else .Set #fi |Set njCutSorts(L, At, Fs, Ss)
  rule njCutSorts(ListItem(_) L, At, Fs, Ss) => njCutSorts(L, At, Fs, Ss) [owise]
  rule njCutOf(At, SetItem(S:KoreSort)) => #if finPlainSort(At, S) #then SetItem(S) #else .Set #fi
  rule njCutOf(_, _) => .Set [owise]
  rule njGround(Fa, As, C, G) => njGroundNext(Fa, As, C, G, G |Set njGroundStep(Fa, As, C, G))
  rule njGroundNext(Fa, As, C, G, G2) => #if G2 <=Set G #then G #else njGround(Fa, As, C, G2) #fi
  rule njGroundStep(_, .List, _, _) => .Set
  rule njGroundStep(Fa, ListItem(unreadSen(_, \or { S:KoreSort } ( Ds:KorePatterns ), _, _)) L, C, G)
    => #if S in C andThenBool notBool S in G andThenBool njBaseG(Fa, S, Ds, C, G) #then SetItem(S) #else .Set #fi |Set njGroundStep(Fa, L, C, G)
  rule njGroundStep(Fa, ListItem(_) L, C, G) => njGroundStep(Fa, L, C, G) [owise]
  rule njBaseG(_, _, .KorePatterns, _, _) => false
  rule njBaseG(Fa, S:KoreSort, `kore'Patterns`(D:KorePattern, Ds:KorePatterns), C, G)
    => (njBaseOne(Fa, S, D) andThenBool njArgsG(D, C, G)) orBool njBaseG(Fa, S, Ds, C, G)
  rule njBaseG(_, _, _, _, _) => false [owise]
  rule njArgsG(\exists { _:KoreSort } ( _:KoreElemVar , D:KorePattern ), C, G) => njArgsG(D, C, G)
  rule njArgsG(`kore'App`(_:KoreSymbolId, _:KoreSorts, Xs:KorePatterns), C, G) => njArgsGAll(Xs, C, G)
  rule njArgsG(_, _, _) => false [owise]
  rule njArgsGAll(.KorePatterns, _, _) => true
  rule njArgsGAll(`kore'Patterns`(`kore'ElemVar`(_:KoreId, T:KoreSort), Xs:KorePatterns), C, G) => (notBool T in C orBool T in G) andBool njArgsGAll(Xs, C, G)
  rule njArgsGAll(_, _, _) => false [owise]
  rule njSortOf(\or { S:KoreSort } ( _:KorePatterns )) => SetItem(S)
  rule njSortOf(_) => .Set [owise]
  // A no-junk sentence whose generators' image is closed under every symbol that can give an element
  // of its sort (N3S7, 2026-12-11; native/controls/c5770-n1c-t451-choice-inspected, KItem's no-junk
  // sentence beside SET.choice). The property: \or{S}(D1, .., Dn) cannot decide a fact about ground
  // terms where every way the text has of putting an element in S's carrier puts one of the
  // generators' values there, and the sentences kore.k reads at S hold on those values alone. Then,
  // as at [t423-condnf-nojunk-generated], take any model M of the other sentences and cut S's carrier
  // to C, the generators' values at arguments in the cut carriers, and every collection sort over S
  // to the collections of C's elements: each ground term keeps its value, so the fact the split rests
  // on is the same fact in the cut model, which is a model of every sentence, this one with them. So
  // the sentence adds no model's fact beyond the other sentences' and removes no model they have,
  // and it does not bear (kk:t423-unstated-fact-conditional-end (6)(ii)). The rule above asks that
  // every symbol of result S be a generator and that no sort lie below S; this rule widens both, each
  // widening argued at the cut:
  //   - A symbol hooked SET.choice or MAP.choice at the library's signature (chHookAt: (Set) : KItem,
  //     (Map) : KItem, the element at KItem, (KItem, KItem) for a map) with S its result is no
  //     generator and stays: its value at a collection is one of the collection's members (keys)
  //     under every reading of kk:t451-collection-member-order ((1): a member, the same at every
  //     occurrence; at the empty collection no value), and the members of a collection in the cut
  //     collection sort lie in C. The restriction of a total order on S's carrier to C is one on C,
  //     so the cut model's choice is still the least member under one order, t451's decided default
  //     value-order (4), and least-first and greatest-first hold as before. The collection sort is
  //     closed where it has no symbols but its own unit, element and concatenation
  //     (LISTHOLE's test njCollClosed; not asked since lane NJGUARD and since removed, the argument
  //     at njOnlyGens).
  //   - A sort X below S (subBelow(X, S), the closed written relation of section 18) is admitted where
  //     inj{X, S} is a generator of the sentence for every declared injection symbol (njInst at that
  //     instance, NJINST): an injected element is then a generator's value, in C. Pairs of the
  //     closure are asked as written ones are (kompile lists every sort below KItem in KItem's
  //     sentence), so no triangle of kk:t399-inj-coherence-convention is relied on.
  //   - A read sentence at S applying a generator's instance F{Ss} (the subsort axiom
  //     \exists V:S. V = inj{X, S}(Y) among them) is covered: njInjIntoA's reason (an injection builds
  //     elements of S no generator builds, CONDNFINJ) does not hold of a generator, whose values at
  //     arguments in the cut carriers are C's by C's definition; and its one-value sentence at S,
  //     \exists V:S. V = F{Ss}(X1, .., Xn) at distinct variables, is witnessed in the cut model by the
  //     term itself, one element of C at every valuation into the cut carriers (njMcOneValGen). An
  //     application of an injection that is no generator still fails, as at the rule above.
  // The other conjuncts are the rule above's: S plain (finPlainSort: no hook fixes its carrier, no
  // domain value), every other symbol at S a generator (njNoOther's walk), every other read sentence at S of a covered form and witnessed (njFormOk,
  // njOneWayOk, njOneValInst, njWit, njCollFree). The cut keeps C non-empty by a base whose
  // arguments lie at sorts no set-aside cuts (njMcBase: a stated generator, as njBaseOne asks, applied
  // at sorts each of which carries a hook that is no collection's, or at none): such a sort is no
  // finPlainSort and no collection sort, so neither this rule nor the one above restricts it, and its
  // carrier is M's, non-empty (kk:t192-sort-no-constructor (1)). Where other sentences are set aside
  // beside this one, the carriers are cut together (the substructure the uncut carriers generate
  // under the text's symbols): every element of S there is a generator's value or a member of a
  // collection whose items came before it, so a generator's value, and S's part is not empty
  // whatever else is cut. That every other cut sort keeps an element there is the other rules'
  // bases' to show: the rule above asks its sort to be grounded over the sentences that may be cut
  // together ([latent5b-nojunk-base-grounded]), where this rule's sort counts as grounded by its
  // fixed base. At c5770 S's own no-junk sentence \or{S}(\exists X0. t(X0), u, \bottom) is
  // set aside by the rule above with the nullary base u, and the joint cut keeps it: S's carrier
  // becomes t(C) and u.
  // The rule takes only the sentences the rule above does not (its three tests read again, the
  // second line of the guard), so the two are apart: where both would pass a sentence the rule above
  // takes it, and its own mutant (unstg1-nojunk-generated-dropped) is told apart where it was.
  // Alternative (MUTATIONS.toml t451-nojunk-member-closed-dropped): no such sentence set aside, kore.k
  // before N3S7, which keeps c5770's unsupported:eq-silent.
  rule [t451-nojunk-member-closed]: njKeep(ListItem(unreadSen(_, P:KorePattern, _, I:SenInfo)) Us, As:List, facts(Fu, Di, In, At, Sy), rel(Fs, Ss))
    => njKeep(Us, As, facts(Fu, Di, In, At, Sy), rel(Fs, Ss))
    requires njAt(P) andBool intersectSet(njSortOf(P), Ss) =/=K .Set andBool elemMeets(I, Fs, Ss)
             andBool notBool (njBase(facts(Fu, Di, In, At, Sy), P) andBool njOnlyGens(facts(Fu, Di, In, At, Sy), P) andBool njReadsAt(Fu, At, Sy, P, As))
             andBool njMcClosed(facts(Fu, Di, In, At, Sy), P)
             andBool njMcReads(Fu, At, Sy, P, As)
  rule njMcClosed(facts(Fu, Di, In, At, Sy), \or { S:KoreSort } ( Ds:KorePatterns ))
    => finPlainSort(At, S) andBool njMcBase(facts(Fu, Di, In, At, Sy), S, Ds)
       andBool njMcBelow(Fu, S, njGens(Ds), pairLows(writtenPairs(At), .Set), injSymsIn(At, symIds(At)))
       andBool njMcNoOther(At, Sy, S, njGens(Ds), symIds(At))
       andBool njStepInjFree(At, Sy, S, njGens(Ds))
  rule njMcClosed(_, _) => false [owise]
  rule njMcBase(_, _, .KorePatterns) => false
  rule njMcBase(facts(Fu, Di, In, At, Sy), S:KoreSort, `kore'Patterns`(D:KorePattern, Ds:KorePatterns))
    => (njBaseOne(facts(Fu, Di, In, At, Sy), S, D) andBool njMcFixed(At, D)) orBool njMcBase(facts(Fu, Di, In, At, Sy), S, Ds)
  rule njMcBase(_, _, _) => false [owise]
  rule njMcFixed(At, \exists { _:KoreSort } ( _:KoreElemVar , D:KorePattern )) => njMcFixed(At, D)
  rule njMcFixed(At, `kore'App`(_:KoreSymbolId, _:KoreSorts, Xs:KorePatterns)) => njMcFixedArgs(At, Xs)
  rule njMcFixed(_, _) => false [owise]
  rule njMcFixedArgs(_, .KorePatterns) => true
  rule njMcFixedArgs(At, `kore'Patterns`(`kore'ElemVar`(_:KoreId, T:KoreSort), Xs:KorePatterns)) => njMcFixedSort(At, T) andBool njMcFixedArgs(At, Xs)
  rule njMcFixedArgs(_, _) => false [owise]
  // a declared sort with no sort argument whose hook is no collection's
  rule njMcFixedSort(At, `kore'Sort'App`(N:KoreId, .KoreSorts)) => hookOf(At, N) =/=String "" andBool notBool njCollHook(hookOf(At, N))
    requires N in_keys(At)
  rule njMcFixedSort(_, _) => false [owise]
  rule njMcBelow(Fu, S:KoreSort, Gs:Set, Ls:List, Is:List)
    => subNone(Fu, S) orBool (notBool subOpen(Fu, S) andBool Is =/=K .List andBool njMcLows(Fu, S, Gs, Ls, Is))
  rule njMcLows(_, _, _, .List, _) => true
  rule njMcLows(Fu, S:KoreSort, Gs:Set, ListItem(X:KoreSort) Ls, Is:List)
    => (notBool subBelow(X, S) in Fu orBool njMcLowInjs(X, S, Gs, Is)) andBool njMcLows(Fu, S, Gs, Ls, Is)
  rule njMcLows(Fu, S:KoreSort, Gs:Set, ListItem(_) Ls, Is:List) => njMcLows(Fu, S, Gs, Ls, Is) [owise]
  rule njMcLowInjs(_, _, _, .List) => true
  rule njMcLowInjs(X:KoreSort, S:KoreSort, Gs:Set, ListItem(F:KoreSymbolId) L)
    => njInst(F, `kore'Sorts`(X, `kore'Sorts`(S, .KoreSorts))) in Gs andBool njMcLowInjs(X, S, Gs, L)
  rule njMcLowInjs(X:KoreSort, S:KoreSort, Gs:Set, ListItem(_) L) => njMcLowInjs(X, S, Gs, L) [owise]
  // njNoOther's walk (njNoOtherDecl), a member choice at S passing beside a generator
  rule njMcNoOther(_, _, _, _, .List) => true
  rule njMcNoOther(At, Sy, S:KoreSort, Gs:Set, ListItem(D:KoreSymbolId) L) => njMcNoOtherDecl(At, Sy, S, Gs, D, Sy:Map [ D ] orDefault D, L)
    requires D in_keys(Sy)
  rule njMcNoOther(At, Sy, S:KoreSort, Gs:Set, ListItem(_) L) => njMcNoOther(At, Sy, S, Gs, L) [owise]
  rule njMcNoOtherDecl(At, Sy, S:KoreSort, Gs:Set, D:KoreSymbolId, Sd:SymDecl, L:List)
    => (D in Gs orBool chHookAt(choiceOp(hookOf(At, D)), Sy, At, D)
        orBool notBool (cycResIs(Sy, D, S) orBool (finVarResult(Sd) andBool notBool symHas(At, D, #token("sortInjection", "KoreId")))))
       andBool njMcNoOther(At, Sy, S, Gs, L)
  rule njMcNoOtherDecl(At, Sy, S:KoreSort, Gs:Set, _, _, L:List) => njMcNoOther(At, Sy, S, Gs, L) [owise]
  // njReadsAt's forms (njReadForms, njReadBy), a generator's instance covered
  rule njMcReads(Fu, At, Sy, \or { S:KoreSort } ( Ds:KorePatterns ), As:List) => njMcForms(Fu, At, Sy, S, njGens(Ds), As)
  rule njMcReads(_, _, _, _, _) => false [owise]
  rule njMcForms(_, _, _, _, _, .List) => true
  rule njMcForms(Fu, At, Sy, S:KoreSort, Gs:Set, ListItem(readSen(P:KorePattern, _)) L)
    => njMcReadBy(njAtS(Sy, S, P), Fu, At, Sy, S, Gs, P) andBool njMcForms(Fu, At, Sy, S, Gs, L)
  rule njMcForms(Fu, At, Sy, S:KoreSort, Gs:Set, ListItem(_) L) => njMcForms(Fu, At, Sy, S, Gs, L) [owise]
  rule njMcReadBy(true, Fu, At, Sy, S:KoreSort, Gs:Set, P:KorePattern)
    => (njFormOk(P) orBool njOneWayOk(Fu, P) orBool njOneValInst(Fu, Sy, S, P) orBool njMcOneValGen(S, Gs, P)) andBool notBool njMcInjInto(Sy, S, Gs, P)
       andBool njWitAt(true, At, Sy, S, P) andBool njCollFree(At, Sy, S, P)
  rule njMcReadBy(false, Fu, At, Sy, S:KoreSort, _, P:KorePattern) => njReadBy(false, Fu, At, Sy, S, P)
  rule njMcOneValGen(S:KoreSort, Gs:Set, \exists { _:KoreSort } ( `kore'ElemVar`(V:KoreId, T:KoreSort) ,
                  \equals { _:KoreSort , _:KoreSort } ( `kore'ElemVar`(V, T) , `kore'App`(F:KoreSymbolId, `kore'Sorts`(A:KoreSort, As:KoreSorts), Xs:KorePatterns) ) ))
    => T ==K S andBool njInst(F, `kore'Sorts`(A, As)) in Gs andBool distinctVars(Xs, .Set)
  rule njMcOneValGen(S:KoreSort, Gs:Set, \exists { _:KoreSort } ( `kore'ElemVar`(V:KoreId, T:KoreSort) ,
                  \equals { _:KoreSort , _:KoreSort } ( `kore'App`(F:KoreSymbolId, `kore'Sorts`(A:KoreSort, As:KoreSorts), Xs:KorePatterns) , `kore'ElemVar`(V, T) ) ))
    => T ==K S andBool njInst(F, `kore'Sorts`(A, As)) in Gs andBool distinctVars(Xs, .Set)
  rule njMcOneValGen(_, _, _) => false [owise]
  // njInjIntoA's walk, an application of a generator's instance passed over
  rule njMcInjInto(Sy, S:KoreSort, Gs:Set, `kore'App`(F:KoreSymbolId, Ss:KoreSorts, Ps:KorePatterns))
    => (notBool njInst(F, Ss) in Gs andBool njInjAt(S, Sy:Map [ F ] orDefault F, Ss)) orBool njMcInjAll(Sy, S, Gs, patList(Ps))
    requires F in_keys(Sy)
  rule njMcInjInto(Sy, S:KoreSort, Gs:Set, P:KorePattern) => njMcInjAll(Sy, S, Gs, subPatterns(P)) [owise]
  rule njMcInjAll(_, _, _, .List) => false
  rule njMcInjAll(Sy, S:KoreSort, Gs:Set, ListItem(P:KorePattern) L) => njMcInjInto(Sy, S, Gs, P) orBool njMcInjAll(Sy, S, Gs, L)
  rule njMcInjAll(Sy, S:KoreSort, Gs:Set, ListItem(_) L) => njMcInjAll(Sy, S, Gs, L) [owise]
  rule njKeep(ListItem(U) Us, As:List, Fa, R) => ListItem(U) njKeep(Us, As, Fa, R) [owise]
  // One value of a symbol applied at sort arguments, at a witness sort other than S (NJPARAM;
  // k-rust-a8's ruling of 2026-12-02 00:20 on t423-condnf-nojunk-exists-inst-taken, which asks
  // that njFormOk's .KoreSorts restriction be relaxed as its own change where it can be argued
  // sound): a read sentence \exists{_}(V:T, \equals{T, _}(V, f{Ss}(X1, .., Xn))), either side, the
  // Xi distinct element variables, f declared (its result at Ss is T, instResult), T other than S
  // at every instance (njOtherSort, condition (2) of k-rust-a8's ruling of 2026-12-03 15:40: ground,
  // not S, and no instance of S is T), and f no unit cell or law cell (njOneWayFree; before rule 5,
  // Q23, f heading the left side of no equation).
  // Such is inj{Array, KItem}'s one-value sentence, at S = Array through its argument (c1250, c1263,
  // c2125). By meaning, in the set-aside's terms ([t423-condnf-nojunk-generated], above): take a model
  // of every sentence but the no-junk one and restrict S's carrier to the generators' image. Sorts
  // have their own carriers (a subsort is inj, not inclusion; t192 (1)), so T's carrier is as it
  // was. The sentence states, at every valuation of the Xi, that f's value there is one element of
  // T; the restricted structure keeps f's values at the argument tuples it keeps (the Xi at S range
  // over fewer elements, the others over the same) and drops the rest, so at each valuation into
  // the restricted carriers f's value is the same one element of T, and the sentence still holds:
  // it is positive in S, an existence of an element of another sort, as an equation's inclusion is
  // kept above. Where T is S (or may be, a sort variable) the witness must lie in the generators'
  // image, which a symbol that is no generator (inj{E, S}, c3981) does not give: that stays
  // uncovered, as does a symbol at no declaration. The arguments are variables only, so no pattern
  // whose value the restriction could change (a \not, a quantifier over S) is read here. An equation
  // could deny a model beside the sentence only by making f{Ss}'s application empty or several at
  // some tuple, which needs f at an equation's left side (an overload's inj{A, B}(g(X)) =
  // g'(inj{A, B}(X)), say): that was kept out as ONEWAY kept it, f otherwise free (k-rust-a8's
  // ruling 1 of 2026-12-02 06:25). Since rule 5 (Q23) njOneWayFree keeps out only a unit cell or a
  // law cell (equatedSym, section 3), so an f heading a written equation is read here too; the
  // restriction argument above does not use f's freeness (it keeps each model of the other
  // sentences a model, and where the equation and the one-value sentence leave none there is none
  // to restrict), but this has not been re-argued at a8's level (DEEPREVIEW, DRINTAKE2). Alternative (MUTATIONS.toml njparam-nojunk-onevalue-inst-dropped):
  // the form uncovered, as before NJPARAM.
  rule njOneValInst(Fu, Sy, S:KoreSort, \exists { _:KoreSort } ( `kore'ElemVar`(V:KoreId, T:KoreSort) ,
                  \equals { _:KoreSort , _:KoreSort } ( `kore'ElemVar`(V, T) , `kore'App`(F:KoreSymbolId, `kore'Sorts`(A:KoreSort, As:KoreSorts), Xs:KorePatterns) ) ))
    => njOneValAt(Fu, Sy, S, T, F, `kore'Sorts`(A, As), Xs)
  rule njOneValInst(Fu, Sy, S:KoreSort, \exists { _:KoreSort } ( `kore'ElemVar`(V:KoreId, T:KoreSort) ,
                  \equals { _:KoreSort , _:KoreSort } ( `kore'App`(F:KoreSymbolId, `kore'Sorts`(A:KoreSort, As:KoreSorts), Xs:KorePatterns) , `kore'ElemVar`(V, T) ) ))
    => njOneValAt(Fu, Sy, S, T, F, `kore'Sorts`(A, As), Xs)
  rule njOneValInst(_, _, _, _) => false [owise]
  rule [njparam-nojunk-onevalue-inst]: njOneValAt(Fu, Sy, S:KoreSort, T:KoreSort, F:KoreSymbolId, Ss:KoreSorts, Xs:KorePatterns)
    => njOneValDecl(Fu, S, T, F, Ss, Xs, Sy:Map [ F ] orDefault F)
    requires F in_keys(Sy)
  rule njOneValAt(_, _, _, _, _, _, _) => false [owise]
  rule njOneValDecl(Fu, S:KoreSort, T:KoreSort, F:KoreSymbolId, Ss:KoreSorts, Xs:KorePatterns, Sd:SymDecl)
    => instResult(Sd, Ss) ==K T andBool njOtherSort(S, T) andBool distinctVars(Xs, .Set) andBool njOneWayFree(Fu, F)
  // An entry that is no SymDecl answers as an absent key does (CASTS1B, k-rust-a8's ruling 1 of
  // 2026-12-04; instResult's kitemSort() would otherwise meet a witness of sort SortKItem). No text
  // reaches it: the symbol map's writer invariant beside readSentence.
  rule njOneValDecl(_, _, _, _, _, _, _) => false [owise]
  // One way (ONEWAY; k-rust-a8's ruling of 2026-12-02 on WHOLETEXT's flips): a read sentence
  // \implies{T}(\and{T}(c{}(X1, .., Xn), c{}(Y1, .., Yn)), c{}(\and(X1, Y1), .., \and(Xn, Yn))),
  // factOf's one-way form exactly (section 3: c with no sort parameters, the Xi and Yi distinct
  // element variables, the i-th argument of the conclusion the \and of Xi and Yi), is covered where
  // c is no unit cell or law cell (njOneWayFree: no equatedSym(c) in the facts' first Set,
  // equatedOf's criterion, section 3, which since rule 5, Q23, marks only a symbol a unit-law
  // convention equates and one whose assoc{}(), comm{}() or idem{}() a convention of
  // kk:t406-ctor-algebraic-attribute [ruling.kore] (5) gives its law, and no longer a symbol
  // heading the left side of a written no-claim equation: c(K1, K2) = c(K2, K1) beside
  // c's no confusion with itself leaves no model at two apart arguments, so c is not free there). By meaning: the sentence is the no confusion of c with itself, c(x) and
  // c(y) meeting only in c(x and y) (introduction-to-matching-logic.tex:1011-1024, as
  // kk:t396-ctor-attribute-alone (2) and kk:t710-ctor-terms-finite (2) read it), so c's
  // injectivity: at distinct x and y, c(x) and c(y) share no element. The free term algebra
  // satisfies it, distinct arguments giving distinct terms, so beside a no-junk sentence it is
  // consistent by form wherever c is otherwise free, meaning no equation equates c-terms (k-rust-a8,
  // 2026-12-02). In the set-aside's terms ([t423-condnf-nojunk-generated], above): the sentence states
  // an inclusion, at every valuation, between two patterns built of c, element variables and \and
  // alone, with no \not and no quantifier over S. Restricting S's carrier to the generators' image
  // (every symbol of result S a generator, njOnlyGens; nothing below S) leaves each such pattern's
  // value at a valuation into the restricted carriers what it was (c's values at those arguments
  // are unchanged: in S's generators' image where c's result is S, c being then a generator, and
  // in a carrier left as it was otherwise), and the valuations are fewer, so the inclusion still
  // holds there, as an equation's does. Where a convention's law equates c's terms (c a unit cell
  // or a law cell, rule 5's patterns; njOneWayFree below) the sentence is not covered here, and
  // READS holds as before; a written equation no longer withholds it (DEEPREVIEW K024).
  // Alternative (MUTATIONS.toml oneway-nojunk-reads-uncovered): the one-way form not covered, as
  // before ONEWAY.
  rule [t423-condnf-nojunk-oneway]: njOneWayOk(Fu, \implies { _:KoreSort } ( \and { _:KoreSort } ( `kore'Patterns`(`kore'App`(F:KoreSymbolId, .KoreSorts, Xs:KorePatterns),
                  `kore'Patterns`(`kore'App`(F, .KoreSorts, Ys:KorePatterns), .KorePatterns)) ) ,
                  `kore'App`(F, .KoreSorts, Zs:KorePatterns) ))
    => njOneWayFree(Fu, F)
    requires distinctVars(Xs, .Set) andBool distinctVars(Ys, varNames(Xs)) andBool pairedAnds(Xs, Ys, Zs)
  rule njOneWayOk(_, _) => false [owise]
  // Rule 5 (Q23): equatedSym(c) marks only a unit cell or a law cell (rule 5's patterns (a) and (c)) (equatedOf), where
  // the convention's law equates c-terms at different arguments; a written equation no longer
  // withholds the written one-way sentence, which is a written fact and holds beside it.
  rule njOneWayFree(Fu, F:KoreSymbolId) => notBool equatedSym(F) in Fu
  rule elemClose(Us, Sy, C, R) => elemPass(Us, Sy, C, R, .List, false)
  rule elemPass(.List, Sy, C, R, Ks, true) => elemClose(Ks, Sy, C, R)
  rule elemPass(.List, _, _, R, _, false) => R
  // A read sentence's symbols (symsIn), its elemFactSorts and whether it writes a sort variable
  // (termSortVars) are its senInfo's, computed once (senClass, section 6); the sorts it adds are
  // elemSorts' of it, those with everySort where it writes a sort variable.
  rule elemPass(ListItem(readSen(_:KorePattern, senInfo(Gs, Ts, Es, V:Bool, Ce:Bool))) Us, Sy, C, rel(Fs, Ss), Ks, _)
    => elemPass(Us, Sy, C, rel(Fs |Set Gs, coupleClose(C, Sy, Ss |Set Es |Set #if V #then SetItem(everySort()) #else .Set #fi)), Ks, true)
    requires elemMeets(senInfo(Gs, Ts, Es, V, Ce), Fs, Ss)
  rule elemPass(ListItem(readSen(P:KorePattern, I:SenInfo)) Us, Sy, C, rel(Fs, Ss), Ks, M)
    => elemPass(Us, Sy, C, rel(Fs, Ss), Ks ListItem(readSen(P, I)), M)
    requires notBool elemMeets(I, Fs, Ss)
  rule elemPass(ListItem(_) Us, Sy, C, R, Ks, M) => elemPass(Us, Sy, C, R, Ks, M) [owise]
  rule elemSorts(Sy, P:KorePattern) => elemFactSorts(Sy, P) |Set #if termSortVars(P) =/=K .Set #then SetItem(everySort()) #else .Set #fi
  rule elemMeets(senInfo(Gs, _, Es, V:Bool, _), Fs, Ss)
    => intersectSet(Gs, Fs) =/=K .Set orBool V
       orBool intersectSet(Es, Ss) =/=K .Set
       orBool (everySort() in Ss andBool Es =/=K .Set)
  rule elemMeets(_, _, _) => false [owise]   // not reached: every SenInfo is a senInfo
  rule [t423-condnf-closure-sorts]: elemFactSorts(Sy, P:KorePattern) => noVarSorts(sortsHere(P)) |Set declSorts(Sy, P) |Set elemFactSortsAll(Sy, subPatterns(P))
  rule elemFactSortsAll(_, .List) => .Set
  rule elemFactSortsAll(Sy, ListItem(P:KorePattern) L) => elemFactSorts(Sy, P) |Set elemFactSortsAll(Sy, L)
  rule elemFactSortsAll(Sy, ListItem(_) L) => elemFactSortsAll(Sy, L) [owise]
  rule noVarSorts(.List) => .Set
  rule noVarSorts(ListItem(S:KoreSort) L) => SetItem(S) |Set noVarSorts(L) requires sortVarsOf(S) ==K .Set
  rule noVarSorts(ListItem(_) L) => noVarSorts(L) [owise]
  // Ground congruence closure (UNSTG2; k-rust-a8's ruling G1b of 2026-12-02: a ground congruence
  // closure over the read equalities and constructor equations is in scope, sound in every model;
  // a true \equals(T, L) makes T meet L only with the set non-empty). The gate above counts a
  // constructor equation among the unread (rule [t423-condnf-ctor-combined]) because kore.k derived
  // nothing from it with other sentences. Here kore.k derives what such equations decide where
  // the sentences that meet the fact's closed set are of three kinds only, each read by what it
  // states:
  //   - a ground equation A = B between applications of unhooked, unparameterised symbols, bare,
  //     under \implies(\top, ..) (also with AUDIT4's \and(.., \top)), an operand \and(t, \top)
  //     read as t (andTop, READAND; ctorSide before batch 2), or \forall X. X = C -> A = B with C ground and one element
  //     (valuesIn), which at X = C's element states A = B with C put for X, and at every other X
  //     nothing;
  //   - a one-value axiom \exists V. V = t;
  //   - an apart fact \not(\and(F(..), G(..))), F and G two symbols read apart (apartWhy), and a
  //     rewrite axiom, which constrains \next alone;
  // every symbol there unhooked, unparameterised, and of arity 0 or not one way (oneWayWhy: no
  // injectivity fact, which would add a Horn clause the closure does not read); no other read
  // sentence meets the set (ccScanOf). The set is grown through the constructor equations
  // as through any read sentence (ccCx), so a sentence reached only through one is met too.
  // An unread sentence that meets the set leaves the merged verdict standing and withholds the
  // open one (OWEDFIX, k-rust-a8's ruling A1 on INSIDE403; ccScanU, ccUnreadOff): merged rests on
  // the read equations alone, and every model of the text is a model of them.
  // E, the ground equations, and the universe U, every subterm of E's sides, of L and of T. The
  // closure M is the least congruence on U containing E (union of classes by E, then of
  // f(s1..sn) and f(t1..tn) with si and ti in one class, to a fixpoint); by the congruence
  // closure theorem (Nelson and Oppen) two terms of U are equal in every model of E exactly where
  // M puts them in one class, and the quotient of the ground terms by the congruence E generates
  // is a model of E in which each symbol is a total function, so of every one-value axiom too; an
  // apart fact of heads F and G holds there exactly where no class holds an F-term and a G-term
  // (two terms of different heads meet only through an equation of E at the root, whose sides lie
  // in U), so the check over U's classes (ccClash) decides it. The rewrite axioms hold in it with
  // a transition relation chosen to give each element of a left side a successor in the right
  // side's one value; the sentences meeting nothing of the set share no symbol or sort with these
  // and hold in a model of their own beside it, the gate's own argument. So:
  //   - a class of U holding two apart heads: the text may have no model, and the closure decides
  //     nothing (ccOff, the ticket stands);
  //   - L and T in one class: \equals(L, T) holds in every model, and T meets L wherever the set is
  //     non-empty: T or L one value (valuesIn), t400's default one-value; its at-least-one keeps
  //     the non-empty set too ([t12-ctor-equation-closure-meets], at the match);
  //   - else, with L = T added, a class holding two apart heads: T and L are apart in every model
  //     (ccOff here; the matcher's verdict stands);
  //   - else both quotients, with and without L = T, are models of every sentence that meets the
  //     set, so the theory does not decide whether T meets L: the split's ground
  //     (kk:t423-unstated-fact-conditional-end (6)(ii)), and the gate takes it
  //     ([t423-condnf-cc-open]). Only where no unread sentence meets the set: the quotients need
  //     not be models of one (ccUnreadOff gives ccOff). A no-junk sentence that section 5b sets
  //     aside (njKeep) is read here, as its set-aside reads it (ccVerdictRel): the two quotients,
  //     cut to the generators' image, are models of it (the argument at ccVerdictRel).
  rule ccGround(`kore'App`(_:KoreSymbolId, .KoreSorts, Ps:KorePatterns)) => ccGroundAll(Ps)
  rule ccGround(_) => false [owise]
  rule ccGroundAll(.KorePatterns) => true
  rule ccGroundAll(`kore'Patterns`(P:KorePattern, Ps:KorePatterns)) => ccGround(P) andBool ccGroundAll(Ps)
  rule ccEqnOf(A:KorePattern, B:KorePattern) => ccEqn(andTop(A), andTop(B))
    requires ccGround(andTop(A)) andBool ccGround(andTop(B))
  rule ccEqnOf(_, _) => ccBad [owise]
  rule ccSenOf(_, \equals { _:KoreSort , _:KoreSort } ( A:KorePattern , B:KorePattern )) => ccEqnOf(A, B)
  rule ccSenOf(_, \implies { _:KoreSort } ( \top { _:KoreSort } ( ) , \equals { _:KoreSort , _:KoreSort } ( A:KorePattern , B:KorePattern ) )) => ccEqnOf(A, B)
  // the conclusion \and(\equals(A, B), \top) in either order or nesting (ACREAD, conjNoTop)
  rule [acread-cc-sentence]: ccSenOf(Fa, \implies { R:KoreSort } ( \top { R2:KoreSort } ( ) , \and { S:KoreSort } ( Ps:KorePatterns ) ))
    => ccSenOf(Fa, \implies { R } ( \top { R2 } ( ) , oneConj(\and { S } ( Ps )) ))
    requires oneConjOk(\and { S } ( Ps )) andBool isEquality(oneConj(\and { S } ( Ps )))
  rule ccSenOf(Fa, \forall { _:KoreSort } ( X:KoreElemVar , \implies { _:KoreSort } ( \equals { _:KoreSort , _:KoreSort } ( X , C:KorePattern ) ,
                     \equals { _:KoreSort , _:KoreSort } ( A:KorePattern , B:KorePattern ) ) ))
    => ccEqnOf(subst(ccPut(.Map, X, C), A), subst(ccPut(.Map, X, C), B))
    requires ccGround(C) andBool valuesIn(Fa, C) ==K noWhy
  // EQORD round 2 (ledger (37)): the premise of the \forall form above in either operand order.
  // \equals(C, X) and \equals(X, C) denote one set at every valuation
  // (kk:t746-definedness-equality-membership [ruling] (1)), and a premise is no equation axiom's
  // conclusion of kk:t12's form (a8's ruling of 2026-12-14, corrected the same day), so the two
  // sentences hold in the same models. The rule writes the premise with the sentence's bound
  // variable X first and reads it by the rule above; it keys on the binder, never on the written
  // order. Before, \equals(a, X) was ccBad, the scan failed and the gate kept the ticket where its
  // twin \equals(X, a) puts k(a) and k(b) in one class (native/controls/c11781-cc-premise-variable-first
  // against c11782-cc-premise-variable-second). The alternative, the written order alone (mutation
  // cc-premise-written-order), is kore.k before this rule.
  rule [cc-premise-variable-second]: ccSenOf(Fa, \forall { R:KoreSort } ( X:KoreElemVar , \implies { R2:KoreSort } ( \equals { S1:KoreSort , S2:KoreSort } ( C:KorePattern , X ) , Q:KorePattern ) ))
    => ccSenOf(Fa, \forall { R } ( X , \implies { R2 } ( \equals { S1 , S2 } ( X , C ) , Q ) ))
    requires C =/=K X
  rule ccSenOf(_, \exists { _:KoreSort } ( `kore'ElemVar`(V:KoreId, S:KoreSort) , \equals { _:KoreSort , _:KoreSort } ( `kore'ElemVar`(V, S) , _:KorePattern ) )) => ccFact
  rule ccSenOf(Fa, \not { _:KoreSort } ( \and { _:KoreSort } ( `kore'Patterns`(`kore'App`(F:KoreSymbolId, .KoreSorts, _:KorePatterns), `kore'Patterns`(`kore'App`(G:KoreSymbolId, .KoreSorts, _:KorePatterns), .KorePatterns)) ) )) => ccFact
    requires F =/=K G andBool apartWhy(Fa, F, G) ==K noWhy
  rule ccSenOf(_, \rewrites { _:KoreSort } ( _:KorePattern , _:KorePattern )) => ccFact
  rule ccSenOf(_, _) => ccBad [owise]
  rule ccSymsOk(_, .List) => true
  rule ccSymsOk(Fa, ListItem(F:KoreSymbolId) Fs) => ccSymOk(Fa, F) andBool ccSymsOk(Fa, Fs)
  rule ccSymsOk(_, _) => false [owise]
  rule ccSymOk(facts(Fu, Di, In, At, Sy), F:KoreSymbolId) => ccDeclOk(facts(Fu, Di, In, At, Sy), F, Sy:Map [ F ] orDefault F)
    requires F in_keys(Sy)
  rule ccSymOk(_, _) => false [owise]
  rule ccDeclOk(_, _, sym(.KoreSortVars, .KoreSorts, _:KoreSort, _:Bool)) => true   // either keyword (KEYWORD-UNREAD)
  rule ccDeclOk(Fa, F:KoreSymbolId, sym(.KoreSortVars, As:KoreSorts, _:KoreSort, _:Bool)) => oneWayWhy(Fa, F) =/=K noWhy
    requires As =/=K .KoreSorts
  rule ccDeclOk(_, _, _) => false [owise]
  // The gate's sentences with each constructor equation a read one: an unread sentence whose
  // senInfo says ctorEqAx (computed once, senClass, section 6) is read.
  rule ccSensOf(.List) => .List
  rule ccSensOf(ListItem(unreadSen(_, P:KorePattern, _, senInfo(Gs, Ts, Es, V:Bool, true))) Us) => ListItem(readSen(P, senInfo(Gs, Ts, Es, V, true))) ccSensOf(Us)
  rule ccSensOf(ListItem(U) Us) => ListItem(U) ccSensOf(Us) [owise]
  rule ccCx(ectx(facts(Fu, Di, In, At, Sy), E:Map, Q:Map, U:Set, Us, L)) => ectx(facts(Fu, Di, In, removeAll(At, SetItem(keptMemoKey)), Sy), E, Q, U, ccSensOf(Us), L)   // keptCx's entry dropped defensively (K224G): it is the same at ccSensOf(Us), keptSenPats reading readSen and unreadSen alike (V-K224G S1)
  rule ccCx(Cx) => Cx [owise]
  rule ccScanRel(Fa, Ex, Us, Sy, rel(Fs, Ss)) => ccScanOf(Fa, Ex, Us, Sy, Fs, Ss)
  rule ccScanRel(_, _, _, _, _) => ccScan(false, .List) [owise]
  rule ccScanOf(_, _, .List, _, _, _) => ccScan(true, .List)
  rule ccScanOf(Fa, Ex, ListItem(readSen(P:KorePattern, I:SenInfo)) Us, Sy, Fs, Ss)
    => ccScanAdd(#if ccSymsOk(Fa, symsList(P)) #then ccSenRanked(Ex, P, ccSenOf(Fa, oneValFirst(P))) #else ccBad #fi, ccScanOf(Fa, Ex, Us, Sy, Fs, Ss))
    requires elemMeets(I, Fs, Ss)
  rule ccScanOf(Fa, Ex, ListItem(unreadSen(_, _:KorePattern, _, I:SenInfo)) Us, Sy, Fs, Ss) => ccScanUn(ccScanOf(Fa, Ex, Us, Sy, Fs, Ss))
    requires elemMeets(I, Fs, Ss)
  rule ccScanOf(Fa, Ex, ListItem(_) Us, Sy, Fs, Ss) => ccScanOf(Fa, Ex, Us, Sy, Fs, Ss) [owise]
  // An unread sentence meeting the set (OWEDFIX, k-rust-a8's ruling A1 on INSIDE403): the scan goes
  // on, so the read equations are all collected, and records that one met (ccScanU). A read
  // sentence of no kind (ccBad) still makes the scan fail, before or after it (ccScanAdd's [owise]).
  // The alternative, the scan failing at the unread sentence as before OWEDFIX, is the mutation
  // owedfix-a1-unread-blocks-merged (MUTATIONS.toml).
  rule ccScanUn(ccScan(true, Es)) => ccScanU(Es)
  rule ccScanUn(S:CcScan) => S [owise]
  // An equation axiom read as an equation of the closure carries its whole meaning (EQPRIO,
  // section 9's reader): \implies(\top, \equals(f(T1..Tn), Q)) at f's number p states f(T1..Tn) = Q
  // only where A_p fails. The closure reads ground equations that hold at every valuation, so it
  // reads the sentence as written where no sibling of a smaller number exists (restNone), as
  // stating nothing where a smaller sibling applies wherever it does (restNothing: ccFact), and not
  // at all otherwise (restOpen: ccBad, so the closure decides nothing and the gate's ticket
  // stands). Before EQPRIO the written premise alone was read, and a withdrawn f = b merged b with
  // the f = a of a smaller number (two priority-ranked equations of a nullary f). A sentence of
  // another form (a bare \equals, the \and conclusion of rule [acread-cc-sentence], a left side
  // \and(t, \top)) is no equation axiom (kk:t12-eq-priority-owise [ruling.kore], its 2nd and 3rd
  // bullets) and is read as written.
  rule ccSenRanked(Ex, \implies { _:KoreSort } ( \top { _:KoreSort } ( ) , \equals { _:KoreSort , _:KoreSort } ( `kore'App`(F:KoreSymbolId, .KoreSorts, Ts:KorePatterns) , Q:KorePattern ) ), C)
    => ccRestr(ccRestrOf(eqsAt(Ex, F), eqsAt(Ex, F), Ts, Q, restAbsent), C)
  rule ccSenRanked(_, _, C) => C [owise]
  rule ccRestrOf(.List, _, _, _, R) => R
  rule ccRestrOf(ListItem(eqn(I, F:KoreSymbolId, Ts:KorePatterns, P:KorePattern, Q:KorePattern, As)) L, Es, Ws:KorePatterns, W:KorePattern, R)
    => ccRestrOf(L, Es, Ws, W, joinRestr(R, eqRestrStatic(hbRankBy(eqn(I, F, Ts, P, Q, As), Es))))
    requires Ts ==K Ws andBool Q ==K W andBool ccTopPrem(P)
  rule ccRestrOf(ListItem(_) L, Es, Ws:KorePatterns, W:KorePattern, R) => ccRestrOf(L, Es, Ws, W, R) [owise]
  rule ccTopPrem(\top { _:KoreSort } ( )) => true
  rule ccTopPrem(_) => false [owise]
  rule ccRestr(restNothing, _) => ccFact
  rule ccRestr(restOpen, _) => ccBad
  rule ccRestr(R, C) => C requires R =/=K restNothing andBool R =/=K restOpen
  rule ccScanAdd(ccEqn(A:KorePattern, B:KorePattern), ccScan(Ok:Bool, Es)) => ccScan(Ok, ListItem(ccEqn(A, B)) Es)
  rule ccScanAdd(ccEqn(A:KorePattern, B:KorePattern), ccScanU(Es)) => ccScanU(ListItem(ccEqn(A, B)) Es)
  rule ccScanAdd(ccFact, S:CcScan) => S
  rule ccScanAdd(_, _) => ccScan(false, .List) [owise]
  rule ccSubs(`kore'App`(F:KoreSymbolId, Ss:KoreSorts, Ps:KorePatterns)) => ListItem(`kore'App`(F, Ss, Ps)) ccSubsAll(Ps)
  rule ccSubs(_) => .List [owise]
  rule ccSubsAll(.KorePatterns) => .List
  rule ccSubsAll(`kore'Patterns`(P:KorePattern, Ps:KorePatterns)) => ccSubs(P) ccSubsAll(Ps)
  rule ccEqSubs(.List) => .List
  rule ccEqSubs(ListItem(ccEqn(A:KorePattern, B:KorePattern)) Es) => ccSubs(A) ccSubs(B) ccEqSubs(Es)
  rule ccEqSubs(ListItem(_) Es) => ccEqSubs(Es) [owise]
  rule ccPut(M:Map, K:KorePattern, V:KorePattern) => M:Map [ K <- V ]
  rule ccInit(.List) => .Map
  rule ccInit(ListItem(P:KorePattern) L) => ccPut(ccInit(L), P, P)
  rule ccInit(ListItem(_) L) => ccInit(L) [owise]
  rule ccRep(M:Map, P:KorePattern) => {M:Map [ P ]}:>KorePattern requires P in_keys(M)
  rule ccRep(_, P:KorePattern) => P [owise]
  // A and B's classes made one: every term of B's class takes A's representative.
  rule ccUnion(M:Map, Us, A:KorePattern, B:KorePattern) => ccRen(M, Us, ccRep(M, B), ccRep(M, A))
  rule ccRen(M:Map, .List, _, _) => M
  rule ccRen(M:Map, ListItem(U:KorePattern) Us, Old:KorePattern, New:KorePattern) => ccRen(ccRenAt(M, U, Old, New), Us, Old, New)
  rule ccRen(M:Map, ListItem(_) Us, Old:KorePattern, New:KorePattern) => ccRen(M, Us, Old, New) [owise]
  rule ccRenAt(M:Map, U:KorePattern, Old:KorePattern, New:KorePattern) => ccPut(M, U, New) requires ccRep(M, U) ==K Old
  rule ccRenAt(M:Map, _, _, _) => M [owise]
  rule ccEqs(M:Map, _, .List) => M
  rule ccEqs(M:Map, Us, ListItem(ccEqn(A:KorePattern, B:KorePattern)) Es) => ccEqs(ccUnion(M, Us, A, B), Us, Es)
  rule ccEqs(M:Map, Us, ListItem(_) Es) => ccEqs(M, Us, Es) [owise]
  rule ccClose(M:Map, Us) => ccCloseBy(M, ccCong(M, Us, Us), Us)
  rule ccCloseBy(M:Map, M2:Map, _) => M requires M ==K M2
  rule ccCloseBy(_, M2:Map, Us) => ccClose(M2, Us) [owise]
  rule ccCong(M:Map, .List, _) => M
  rule ccCong(M:Map, ListItem(U:KorePattern) Us, All) => ccCong(ccCongOne(M, U, All, All), Us, All)
  rule ccCong(M:Map, ListItem(_) Us, All) => ccCong(M, Us, All) [owise]
  rule ccCongOne(M:Map, _, .List, _) => M
  rule ccCongOne(M:Map, U:KorePattern, ListItem(V:KorePattern) Ws, All) => ccCongOne(ccCongPair(M, U, V, All), U, Ws, All)
  rule ccCongOne(M:Map, U:KorePattern, ListItem(_) Ws, All) => ccCongOne(M, U, Ws, All) [owise]
  rule ccCongPair(M:Map, `kore'App`(F:KoreSymbolId, Ss:KoreSorts, Ps:KorePatterns), `kore'App`(G:KoreSymbolId, Gs:KoreSorts, Qs:KorePatterns), All)
    => ccUnion(M, All, `kore'App`(F, Ss, Ps), `kore'App`(G, Gs, Qs))
    requires F ==K G andBool Ss ==K Gs andBool ccArgsSame(M, Ps, Qs)
             andBool ccRep(M, `kore'App`(F, Ss, Ps)) =/=K ccRep(M, `kore'App`(G, Gs, Qs))
  rule ccCongPair(M:Map, _, _, _) => M [owise]
  rule ccArgsSame(_, .KorePatterns, .KorePatterns) => true
  rule ccArgsSame(M:Map, `kore'Patterns`(P:KorePattern, Ps:KorePatterns), `kore'Patterns`(Q:KorePattern, Qs:KorePatterns))
    => ccRep(M, P) ==K ccRep(M, Q) andBool ccArgsSame(M, Ps, Qs)
  rule ccArgsSame(_, _, _) => false [owise]
  rule ccClash(_, _, .List, _) => false
  rule ccClash(Fa, M:Map, ListItem(U:KorePattern) Us, All) => ccClashOne(Fa, M, U, All) orElseBool ccClash(Fa, M, Us, All)
  rule ccClash(Fa, M:Map, ListItem(_) Us, All) => ccClash(Fa, M, Us, All) [owise]
  rule ccClashOne(_, _, _, .List) => false
  rule ccClashOne(Fa, M:Map, U:KorePattern, ListItem(V:KorePattern) Vs) => ccClashPair(Fa, M, U, V) orElseBool ccClashOne(Fa, M, U, Vs)
  rule ccClashOne(Fa, M:Map, U:KorePattern, ListItem(_) Vs) => ccClashOne(Fa, M, U, Vs) [owise]
  rule ccClashPair(Fa, M:Map, `kore'App`(F:KoreSymbolId, Ss:KoreSorts, Ps:KorePatterns), `kore'App`(G:KoreSymbolId, Gs:KoreSorts, Qs:KorePatterns))
    => F =/=K G andBool ccRep(M, `kore'App`(F, Ss, Ps)) ==K ccRep(M, `kore'App`(G, Gs, Qs)) andBool apartWhy(Fa, F, G) ==K noWhy
  rule ccClashPair(_, _, _, _) => false [owise]
  rule ccVerdict(Cx, L:KorePattern, T:KorePattern)
    => ccVerdictAt(Cx, ccCx(Cx), L, T)
    requires ccGround(L) andBool ccGround(T) andBool ccSymsOk(cxFa(Cx), symsList(L) symsList(T))
  rule ccVerdict(_, _, _) => ccOff [owise]
  rule ccVerdictAt(Cx, Cc, L:KorePattern, T:KorePattern) => ccVerdictRel(Cx, Cc, factRel(Cc, L, T), L, T)
  // The scan reads the sentences section 5b's set-aside leaves (njKeep at ccCx's sentences and the
  // closed set R, the List and the Rel that [t423-condnf-cc-open]'s own gateBears(ccCx(Cx), ..)
  // reads), so a written no-junk sentence \or{S}(D1, .., Dn) that njKeep sets aside is no unread
  // sentence to the scan (owed-miss ledger (17), k-rust-a8's ruling at KILLERS C7: read the no-junk
  // sentence and check the open pair's models against it). njKeep sets a sentence that meets the set
  // aside by [t423-condnf-nojunk-generated] or [t451-nojunk-member-closed] (one apart from it, by
  // [t423-condnf-nojunk-apart], the scan passes over anyway), and each argues the same cut: in any model M of the other sentences, S's carrier (and the carriers
  // of the collection sorts over S) cut to C, the generators' values, is a model M' of every
  // sentence, the no-junk sentence with them, in which every ground term keeps its value. The open
  // verdict's two quotients, with and without L = T, are models of the other sentences: of the read
  // ones that meet the set by the closure theorem, of the ones that meet nothing in a model of their
  // own, and no other unread sentence meets the set (the scan gives ccScanU there, and ccUnreadOff
  // ccOff). Cut each: both are models of the whole text, S's carrier in each the generators' image
  // (each element a class of a generator's terms, so the no-junk sentence holds), and L and T, ground,
  // keep their values, two elements in one and one in the other. So the theory does not decide
  // whether T meets L, and ccOpen stands beside the sentence. Where a symbol not its own has a
  // collection sort over S for result, the set-aside is not the cut's (njCollClosed is not asked; the
  // argument at njOnlyGens) and the open verdict may be form only, a split whose one branch no model
  // meets: still a for-all claim, as at every set-aside. Any other unread sentence that meets
  // the set still withholds the open verdict, and the merged verdict is the same either way (it
  // stood beside unread sentences already). No `undetermined` rests on the open verdict here
  // (HOOKSENT (b)): it is read through gatePass, whose one `undetermined` reader is heldApart's split
  // disjunct, taken only under heldSplitShown, and heldSplitStated(St) is false at every stated \or,
  // which every sentence njKeep sets aside is (an unreadSen holds a <stated> item's pattern,
  // senClass); the three splits answer for-all claims over the models. Alternative (MUTATIONS.toml
  // cc-open-nojunk-set-aside-scanned): the scan reads every unread sentence, as before.
  rule ccVerdictRel(Cx, Cc, R:Rel, L:KorePattern, T:KorePattern)
    => ccVerdictBy(cxFa(Cx), ccScanRel(cxFa(Cx), cxEx(Cx), njKeep(cxSens(Cc), cxSens(Cc), cxFa(Cc), R), cxSy(Cx), R), L, T)
  rule ccVerdictBy(Fa, ccScan(true, Es), L:KorePattern, T:KorePattern)
    => ccJudge(Fa, ccClose(ccEqs(ccInit(ccSubs(L) ccSubs(T) ccEqSubs(Es)), ccSubs(L) ccSubs(T) ccEqSubs(Es), Es), ccSubs(L) ccSubs(T) ccEqSubs(Es)),
               ccSubs(L) ccSubs(T) ccEqSubs(Es), L, T)
  // An unread sentence met the set (ccScanU): the closure is computed over the read equations, and
  // only its positive verdict stands. Merged is a claim over every model of the read equations,
  // and each model of the text is one (Mod(T) is within Mod(T \ S), S the unread sentences;
  // HOOKSENT's argument), so L and T are one element in every model of the text. The open verdict
  // claims two models of the sentences that meet the set, which an unread sentence may exclude, so
  // it is not given (ccUnreadOff); off stays off. With no equation read, the closure would put L and
  // T in one class only where they are one term; it is not computed there, and ccOff decides nothing.
  rule ccVerdictBy(Fa, ccScanU(Es), L:KorePattern, T:KorePattern) => ccUnreadOff(ccVerdictBy(Fa, ccScan(true, Es), L, T))
    requires Es =/=K .List
  rule ccUnreadOff(ccOpen) => ccOff
  rule ccUnreadOff(V:CcVerdict) => V [owise]
  rule ccVerdictBy(_, _, _, _) => ccOff [owise]
  rule ccJudge(Fa, M:Map, Us, L:KorePattern, T:KorePattern) => ccJudgeBy(ccClash(Fa, M, Us, Us), ccRep(M, L) ==K ccRep(M, T), Fa, M, Us, L, T)
  rule ccJudgeBy(true, _, _, _, _, _, _) => ccOff
  rule ccJudgeBy(false, true, _, _, _, _, _) => ccMerged
  rule ccJudgeBy(false, false, Fa, M:Map, Us, L:KorePattern, T:KorePattern)
    => #if ccClash(Fa, ccClose(ccUnion(M, Us, L, T), Us), Us, Us) #then ccOff #else ccOpen #fi
  // The split gate: the unread sentences as before (rules [t423-condnf-unread], [t423-condnf-closure]);
  // where they bear, the closure above at a fact it leaves open, the constructor equations it reads
  // set aside and the set grown through them, every other unread sentence tested as before.
  // The closure is computed once per test (gateBears), the one Rel njKeep and unreadBearsOn both
  // read (before SENTCLASS each computed it, elemRel being factRel by its one rule); ccCx
  // changes cxSens and drops At's keptMemoKey entry alone (K224G; V-K224G S1), so the facts and the
  // symbols are Cx's at ccCx(Cx) too, but that entry, which no reader here reads.
  rule gatePass(Cx, L:KorePattern, T:KorePattern)
    => gatePassBy(notBool gateBears(Cx, factRel(Cx, L, T), L, T), Cx, L, T)
  rule gatePassBy(true, _, _, _) => true
  rule [t423-condnf-cc-open]: gatePassBy(false, Cx, L:KorePattern, T:KorePattern)
    => ccVerdict(Cx, L, T) ==K ccOpen
       andThenBool notBool gateBears(ccCx(Cx), factRel(ccCx(Cx), L, T), L, T)
  rule gateBears(Cx, R:Rel, L:KorePattern, T:KorePattern)
    => unreadBearsOn(njKeep(cxSens(Cx), cxSens(Cx), cxFa(Cx), R), cxSy(Cx), R) orElseBool hookBears(Cx, R, L, T)
  // The third source kore.k does not read (LATENT5B, K186; made precise by LATENT5C): a hook's
  // equations. At a hooked symbol h the hook convention adds the equations that give h's values
  // (kk:t405-hook-attribute [ruling.kore] (2)): at each tuple of its domain's elements where the
  // hook states a value, h's application is that element. They are sentences of the theory, so the
  // split's argument (no sentence decides the fact) asks them too. They state h's value at
  // elements, so they can equate or tell apart L and T only through an application of h whose
  // value they give as a function of an element no sentence names: an argument that holds a
  // variable or an unnamed value (a hooked or function symbol's application, a constructor at a
  // hooked sort, a \dv that is no literal). Such an application is either held by L or T, or
  // written in a sentence of the fact's closure (rule [t423-condnf-closure]) at its variables.
  // (a) In L or T. At arguments that are values (literals, through constructors, injections and a
  // collection's unit, element and concat) the hook's statement is computed before the match: its
  // value, which replaces the application, or, where it states none or only a class (f2i(NaN),
  // neg(NaN), floor(NaN), floor(0.5) a zero, ch(M) one of M's keys), the application stands for one
  // element of that class, which the matcher reads (rule [t423-unnamed-inspected-which]); no
  // equation of h relates it to another term, since at those arguments they give no value or that
  // class (native/controls/c3482, c3484, c3486, c3488, c2131, c2132, c5770: the split is right
  // there). At an unnamed argument u they give h(.., u, ..) as a function of u, and may relate it
  // to u or to another application at u: INT.add's make plus(u, 2) and plus(2, u) one element at
  // every integer u, so k2(plus(u, 2), plus(2, u)) meets k2(X, X) in every model though no
  // matcher's answer changes (native/controls/c5974-latent5b-hook-commuted-add-decides). A variable
  // under a collection's unit, element or concat is the collection matcher's, no unnamed value.
  // (b) In a read sentence of the closure (unreadBearsOn tests the unread ones). Its equations
  // there hold at every instance, whether or not kore.k evaluates one: under the premise
  // \not(c = k), d(X) = d(X) +Int 1 has no instance INT.add's equations allow, so it decides
  // c = k, and kore.k reads it only where it evaluates d. So a read sentence of the closure that
  // applies h at an argument that is no value bears, unless it is a one-value sentence
  // \exists V. V = h(..), which states that h's application denotes one element, which the
  // evaluation reads (unnTotal), and relates it to no other term. The closure's read sentences
  // apply only symbols of the closure, so one that applies none is not in it.
  // (b') Set aside from (b) (N3ZERO, LATENT5C's closing condition at c2136): the one equation
  // P(X) = c *Int X of t332's narrow case, where section 3b's record reads it whole (rules
  // [t332-overload-preimage], [t332-terms-only]; ovlInvRecord). What INT.mul's laws state through it
  // is P(i) = c * i at every integer i (kk:t237-hook-eq-owed; kk:t405-hook-attribute (A), (D)), and
  // nothing else: it applies P at its variable alone and no other sentence states P's value (the
  // record holds only where P has that one equation and no equality). Those values reach a term of
  // the closure only through an application of P, and where every read sentence that applies P is
  // that equation, the overload axiom the record was made from (or an instance of it), or a one-value
  // sentence, and L and T apply no P, they reach it only as t332 (1)'s restriction with P's value
  // put in: Q(inj(i)) = inj(c * i) at every integer i, Q's image on the injected integers being the
  // injected multiples of c. The record reads exactly that at every injected literal n (c divides n
  // or not, the preimage inj(n / c) or none), where the matcher decides. At an argument a that is no
  // literal, the general rule's fact, whether T is within \exists V. L, is what the record's own
  // sentences make it, and those are counted read (section 3b, ovlInvSens) though the matcher reads
  // them at injected literals only, so no other test of this gate asks them: S2's no-junk sentence
  // and the overload axiom decide facts at non-literals too. Under the decided terms-only every
  // element of S2 is an injected integer, so run(inj(X)) meets run(e()) of an unnamed e() : S2 in
  // every model, a fact the theory decides, where a split is no end (t423 (6)(ii); ../SCHEMA.md 2.3,
  // W1). So the equation is set aside only at the one shape the argument covers (ovlFaced): L holds
  // each of its variables once, and L and T agree everywhere (the same symbols at the same sorts,
  // or the same subterm) but at one position where L holds Q(V), V an element variable, and T
  // holds inj{S1, S2}(a), and at positions where L holds a variable; a is an application with no
  // variable that applies neither Q nor inj{S1, S2}, and T applies neither anywhere else. There
  // the fact is \exists V. Q(V) = inj(a) alone: every other position is an identical subterm, or a
  // variable of L, held once, which every element meets. That reduction uses the no-confusion of each
  // head on the path from L's root to the face: f(.., Q(V), ..) = f(.., inj(a), ..) gives
  // Q(V) = inj(a) only where f is one way. A head of L is a constructor (the rules' forms gate,
  // lhsGate); where one is not one way the fact is c | a or a collision of that head, which only that
  // head's own sentences can decide, and the gate asks them (an equality of a constructor is counted
  // unread, [t423-condnf-ctor-combined], and bears through unreadBearsOn). Under terms-only V is inj(i) at some
  // integer i, and Q(inj(i)) = inj(c * i), so the fact is that c divides a's value. P's laws alone
  // take no side on it, since for |c| >= 2 the integers hold multiples of c (0) and integers that
  // are none (1), and a model of the rest is one at either. The record's sentences state no more of
  // a: they apply Q, inj{S1, S2} and P alone, and a applies none of them. They do state something of
  // each S2-sorted subterm of a (S2's no-junk sentence makes an unnamed e() : S2 in h(e()) an
  // injected integer), but that reaches c | a only through a sentence relating a's value to the
  // subterm's, and none reaches the split: an equation or equality of a symbol of a that gives a's
  // value from the subterm inspects it when T is evaluated, and the evaluation stops at the unnamed
  // value (unsupported:eq-silent; h(inj(X)) = 0 against h(e()), V-N3ZERO2's run N3Z2-C), and any other sentence
  // relating them applies a symbol of a, so it is unread or a constructor equation, which
  // unreadBearsOn asks. A sentence deciding a's
  // value modulo c applies a symbol of a, so it is none of the record's sentences, and it is asked
  // as at every split of the general rule (unread: unreadBearsOn; a hook applied at no value: (a),
  // or (b) at that sentence). So the split's two
  // conditions, \ceil(T and \exists V. L) and its \not, are what the record's sentences leave open,
  // and the finals list drops nothing they state (native/controls/c2136-t332fix-q-at-unnamed-int,
  // g()'s evenness). Off that shape (b) keeps the ticket at P's equation exactly as before N3ZERO:
  // the overload axiom applies P, so wherever the record's sentences are in the fact's closure P's
  // equation is too (rule [t423-condnf-closure]), and route (b) holds the facts they decide, as at
  // native/controls/c6450-n3zero2-inj-against-unnamed-exp (N3Z-A, run(inj(X)) against run(e()),
  // default end {done(0)}) and c6453-n3zero2-divides-beside-value (N3Z-B, run2(dblExp(V), inj(1))
  // against run2(inj(g()), inj(g())): g() even and 1 at once, default end {done(1)}). The other route, counting the record's no-junk sentence and overload
  // axiom unread at a fact the matcher leaves to the general rule, is not taken: an unread sentence
  // that applies a symbol of L or T bears (rule [t423-condnf-unread]), and at c2136 both apply Q and
  // inj{S1, S2}, so it gives the ticket at the fact they leave open too, and setting them aside there
  // needs this very argument at this very shape. Three tests beside the shape keep (b) where the
  // argument fails: |c| = 1, where every integer is a multiple of c and the laws decide the fact
  // (true in every model) though the matcher leaves it open (native/controls/c6452-n3zero2-unit-factor,
  // default end {done(0)}); P in L or T, as at run(inj(dblInt(g()))), where INT.mul's laws equate
  // the argument with 2 *Int g(), a multiple of 2; and a read sentence other than those listed that
  // applies P, or that applies Q but is none of the record's sentences (the overload axiom at Q,
  // inj{S1, S2} and P or an instance of it, S2's no-junk sentence it reads, a one-value sentence) and
  // applies a symbol other than Q, as Q(inj(g())) = inj(4), which with the laws states
  // 2 *Int g() = 4, or Q(w(K)) = w(P(K)) at another symbol w, which with w(0) = inj(g()) states
  // Q(inj(g())) = inj(g()) (native/controls/c6451-n3zero2-overload-form-other-symbol, default end
  // {done(0)}). A sentence that applies Q alone (Q's no-confusion) names no integer, so what it
  // states of Q at inj(u) it states at every u. The record is decided (ovlInvDecides: G true, Q and
  // inj one way), as section 3b reads it.
  // Alternatives (MUTATIONS.toml): n3zero-ovl-equation-bears-taken, no equation set aside (LATENT5C's
  // reading); n3zero2-ovl-shape-unread, the equation set aside at every shape (N3ZERO's reading);
  // n3zero2-ovl-axiom-any-symbol, the overload axiom's form accepted at any symbol and sorts;
  // n3zero2-ovl-unit-factor-taken, |c| = 1 taken with the others; n3zero2-ovl-ns-dropped, P in L or
  // T taken too; n3zero2-ovl-eq-only-taken, any other read sentence applying Q or P taken too.
  // splitRead's supplied facts (rule [t423-condnf-read]) test the one-way and apart facts a hook may
  // hold, not its values, so neither test covers the other. Alternative (MUTATIONS.toml):
  // latent5b-hook-equation-unread, the hook's equations counted as no sentence, as before LATENT5B.
  rule [latent5b-hook-equation-bears]: hookBears(Cx, R:Rel, L:KorePattern, T:KorePattern)
    => hookOpen(cxAt(Cx), cxSy(Cx), L) orElseBool hookOpen(cxAt(Cx), cxSy(Cx), T)
       orElseBool hookReadOpen(cxAt(Cx), cxSy(Cx), cxSens(Cx), R, ovlEqSet(Cx, cxSens(Cx), cxSens(Cx), L, T))
  rule hookReadOpen(_, _, .List, _, _) => false
  rule hookReadOpen(At, Sy, ListItem(readSen(P:KorePattern, senInfo(Gs:Set, _, _, _, _))) Ss, rel(Fs:Set, Ts:Set), Ex:Set)
    => (intersectSet(Gs, Fs) =/=K .Set andBool notBool hookOneValue(oneValFirst(P)) andBool notBool ovlEqOf(P, Ex) andBool hookOpen(At, Sy, P))
       orBool hookReadOpen(At, Sy, Ss, rel(Fs, Ts), Ex)
  rule hookReadOpen(At, Sy, ListItem(_) Ss, R:Rel, Ex:Set) => hookReadOpen(At, Sy, Ss, R, Ex) [owise]
  // (b'): the P of each overload axiom of the read sentences whose record sets P's equation aside.
  rule ovlEqSet(_, .List, _, _, _) => .Set
  rule ovlEqSet(Cx, ListItem(readSen(\equals { _:KoreSort , _:KoreSort } ( `kore'App`(Q:KoreSymbolId, .KoreSorts, As:KorePatterns) , B:KorePattern ), _)) Ls, All, L:KorePattern, T:KorePattern)
    => #if ovlEqFree(Cx, ovlInvAt(cxAt(Cx), Q), `kore'App`(Q, .KoreSorts, As), B, All, L, T) #then SetItem(ovlEqP(B)) #else .Set #fi |Set ovlEqSet(Cx, Ls, All, L, T)
  rule ovlEqSet(Cx, ListItem(_) Ls, All, L:KorePattern, T:KorePattern) => ovlEqSet(Cx, Ls, All, L, T) [owise]
  rule ovlEqP(`kore'App`(_:KoreSymbolId, _:KoreSorts, `kore'Patterns`(`kore'App`(P:KoreSymbolId, .KoreSorts, _:KorePatterns), .KorePatterns))) => P
  rule ovlEqP(B:KorePattern) => B [owise]
  rule [n3zero-ovl-equation-read]: ovlEqFree(Cx, invHit(Q:KoreSymbolId, I:KoreSymbolId, S1:KoreSort, S2:KoreSort, C:Int, true),
             `kore'App`(Q2:KoreSymbolId, .KoreSorts, `kore'Patterns`(`kore'App`(I2:KoreSymbolId, `kore'Sorts`(T1:KoreSort, `kore'Sorts`(T2:KoreSort, .KoreSorts)), `kore'Patterns`(K:KorePattern, .KorePatterns)), .KorePatterns)),
             `kore'App`(I3:KoreSymbolId, `kore'Sorts`(U1:KoreSort, `kore'Sorts`(U2:KoreSort, .KoreSorts)), `kore'Patterns`(`kore'App`(P:KoreSymbolId, .KoreSorts, `kore'Patterns`(K2:KorePattern, .KorePatterns)), .KorePatterns)),
             All:List, L:KorePattern, T:KorePattern)
    => Q ==K Q2 andBool I ==K I2 andBool I ==K I3 andBool S1 ==K T1 andBool S2 ==K T2 andBool S1 ==K U1 andBool S2 ==K U2 andBool sameReadTerm(cxAt(Cx), K, K2)
       andBool ovlInvDecides(cxFa(Cx), invHit(Q, I, S1, S2, C, true)) andBool absInt(C) >=Int 2
       andBool notBool P in (symsList(L) symsList(T)) andBool ovlEqOnly(cxAt(Cx), All, Q, P, I, S1, S2)
       andBool ovlFaced(cxAt(Cx), L, T, Q, I, S1, S2)
  rule ovlEqFree(_, _, _, _, _, _, _) => false [owise]
  // The shape (b') covers (the comment above): one face Q(V) against inj{S1, S2}(a), L and T
  // agreeing elsewhere up to L's variables, and L linear.
  rule [n3zero2-ovl-fact-shape]: ovlFaced(At, L:KorePattern, T:KorePattern, Q:KoreSymbolId, I:KoreSymbolId, S1:KoreSort, S2:KoreSort)
    => ovlFace(At, L, T, Q, I, S1, S2) ==Int 1 andBool size(ovlVarOccs(L)) ==Int size(patVars(L, .List))
  rule ovlFace(_, `kore'App`(Q2:KoreSymbolId, .KoreSorts, `kore'Patterns`(`kore'ElemVar`(_:KoreId, _:KoreSort), .KorePatterns)),
               `kore'App`(I2:KoreSymbolId, `kore'Sorts`(T1:KoreSort, `kore'Sorts`(T2:KoreSort, .KoreSorts)), `kore'Patterns`(A:KorePattern, .KorePatterns)),
               Q:KoreSymbolId, I:KoreSymbolId, S1:KoreSort, S2:KoreSort)
    => #if ovlFaceArg(A, Q, I) #then 1 #else -1 #fi
    requires Q2 ==K Q andBool I2 ==K I andBool T1 ==K S1 andBool T2 ==K S2
  rule ovlFace(At, `kore'App`(F:KoreSymbolId, Fs:KoreSorts, Ps:KorePatterns), `kore'App`(G:KoreSymbolId, Gs:KoreSorts, Rs:KorePatterns),
               Q:KoreSymbolId, I:KoreSymbolId, S1:KoreSort, S2:KoreSort)
    => ovlFaceAll(At, Ps, Rs, Q, I, S1, S2)
    requires F ==K G andBool Fs ==K Gs andBool F =/=K Q andBool F =/=K I
  rule ovlFace(_, `kore'ElemVar`(_:KoreId, _:KoreSort), R:KorePattern, Q:KoreSymbolId, I:KoreSymbolId, _, _)
    => #if ovlNone(R, Q, I) #then 0 #else -1 #fi
  rule ovlFace(At, P:KorePattern, R:KorePattern, Q:KoreSymbolId, I:KoreSymbolId, _, _)
    => #if sameReadTerm(At, P, R) andBool ovlNone(R, Q, I) #then 0 #else -1 #fi [owise]
  rule ovlFaceAll(_, .KorePatterns, .KorePatterns, _, _, _, _) => 0
  rule ovlFaceAll(At, `kore'Patterns`(P:KorePattern, Ps:KorePatterns), `kore'Patterns`(R:KorePattern, Rs:KorePatterns), Q:KoreSymbolId, I:KoreSymbolId, S1:KoreSort, S2:KoreSort)
    => ovlFaceAdd(ovlFace(At, P, R, Q, I, S1, S2), ovlFaceAll(At, Ps, Rs, Q, I, S1, S2))
  rule ovlFaceAll(_, _, _, _, _, _, _) => -1 [owise]
  rule ovlFaceAdd(A:Int, B:Int) => #if A <Int 0 orBool B <Int 0 #then -1 #else A +Int B #fi
  rule ovlFaceArg(`kore'App`(F:KoreSymbolId, Fs:KoreSorts, Ps:KorePatterns), Q:KoreSymbolId, I:KoreSymbolId)
    => ovlNone(`kore'App`(F, Fs, Ps), Q, I) andBool patVars(`kore'App`(F, Fs, Ps), .List) ==K .List
  rule ovlFaceArg(_, _, _) => false [owise]
  rule ovlNone(P:KorePattern, Q:KoreSymbolId, I:KoreSymbolId) => notBool (Q in symsList(P) orBool I in symsList(P))
  rule ovlVarOccs(`kore'ElemVar`(X:KoreId, S:KoreSort)) => ListItem(`kore'ElemVar`(X, S))
  rule ovlVarOccs(`kore'SetVar`(X:KoreSetVarId, S:KoreSort)) => ListItem(`kore'SetVar`(X, S))
  rule ovlVarOccs(P:KorePattern) => ovlVarOccsAll(subPatterns(P)) [owise]
  rule ovlVarOccsAll(.List) => .List
  rule ovlVarOccsAll(ListItem(P:KorePattern) Ps) => ovlVarOccs(P) ovlVarOccsAll(Ps)
  rule ovlVarOccsAll(ListItem(_) Ps) => ovlVarOccsAll(Ps) [owise]
  rule ovlEqOnly(_, .List, _, _, _, _, _) => true
  rule ovlEqOnly(At, ListItem(readSen(S:KorePattern, senInfo(Gs:Set, _, _, _, _))) Ls, Q:KoreSymbolId, P:KoreSymbolId, I:KoreSymbolId, S1:KoreSort, S2:KoreSort)
    => ovlEqKept(At, S, Gs, Q, P, I, S1, S2) andBool ovlEqOnly(At, Ls, Q, P, I, S1, S2)
  rule ovlEqOnly(At, ListItem(_) Ls, Q:KoreSymbolId, P:KoreSymbolId, I:KoreSymbolId, S1:KoreSort, S2:KoreSort) => ovlEqOnly(At, Ls, Q, P, I, S1, S2) [owise]
  rule ovlEqKept(At, S:KorePattern, Gs:Set, Q:KoreSymbolId, P:KoreSymbolId, I:KoreSymbolId, S1:KoreSort, S2:KoreSort)
    => notBool (Q in Gs orBool P in Gs) orBool hookOneValue(oneValFirst(S)) orBool ovlEqAxiom(At, S, Q, P, I, S1, S2) orBool ovlEqOf(S, SetItem(P))
       orBool (notBool P in Gs andBool (Gs <=Set SetItem(Q) orBool ovlGenOne(S, Q, I, S1, S2)))
  // An instance of the overload axiom the record was made from: Q(inj{S1, S2}(K)) = inj{S1, S2}(P(K)),
  // at the record's own injection and sorts. The same form at another symbol w, Q(w(K)) = w(P(K)),
  // is a sentence of its own, through which INT.mul's laws reach facts at w-terms (control
  // c6451-n3zero2-overload-form-other-symbol), so it keeps (b).
  rule [n3zero2-ovl-axiom-instance]: ovlEqAxiom(At, \equals { _:KoreSort , _:KoreSort } ( `kore'App`(Q2:KoreSymbolId, .KoreSorts, `kore'Patterns`(`kore'App`(I2:KoreSymbolId, Is:KoreSorts, `kore'Patterns`(K:KorePattern, .KorePatterns)), .KorePatterns)) ,
                    `kore'App`(I3:KoreSymbolId, Js:KoreSorts, `kore'Patterns`(`kore'App`(P2:KoreSymbolId, .KoreSorts, `kore'Patterns`(K2:KorePattern, .KorePatterns)), .KorePatterns)) ),
                    Q:KoreSymbolId, P:KoreSymbolId, I:KoreSymbolId, S1:KoreSort, S2:KoreSort)
    => Q2 ==K Q andBool P2 ==K P andBool I2 ==K I andBool I3 ==K I
       andBool Is ==K `kore'Sorts`(S1, `kore'Sorts`(S2, .KoreSorts)) andBool Js ==K `kore'Sorts`(S1, `kore'Sorts`(S2, .KoreSorts)) andBool sameReadTerm(At, K, K2)
  rule ovlEqAxiom(_, _, _, _, _, _, _) => false [owise]
  rule ovlEqOf(\implies { _:KoreSort } ( _:KorePattern , \equals { _:KoreSort , _:KoreSort } ( `kore'App`(F:KoreSymbolId, .KoreSorts, _:KorePatterns) , _:KorePattern ) ), Ex:Set) => F in Ex
  rule ovlEqOf(_, _) => false [owise]
  rule hookOneValue(\exists { _:KoreSort } ( `kore'ElemVar`(V:KoreId, S:KoreSort) ,
                      \equals { _:KoreSort , _:KoreSort } ( `kore'ElemVar`(V2:KoreId, S2:KoreSort) , `kore'App`(_:KoreSymbolId, _:KoreSorts, _:KorePatterns) ) ))
    => V ==K V2 andBool S ==K S2
  rule hookOneValue(_) => false [owise]
  // EQORD (review r17 blind1-step5b, S5B-01 and S5B-02): a one-value sentence in either operand order.
  // \equals{S1, S2}(P, Q) denotes the carrier of S2 where [P] and [Q] are the same set, and the empty
  // set elsewhere (kk:t746-definedness-equality-membership [ruling] (1)), so \equals(T, V) and
  // \equals(V, T) denote one set at every valuation, and \exists V. \equals(T, V) states what
  // \exists V. \equals(V, T) does in every model. Its operand order is a same-theory relation (a8's
  // ruling of 2026-12-14 on \equals operand order, corrected the same day: same-theory outside an
  // equation axiom's conclusion of kk:t12's form; a one-value sentence's \equals sits under an
  // \exists and is no such conclusion). oneValFirst writes the sentence with the bound variable first,
  // the form the readers below take, and leaves every other sentence as it is, so a reader that
  // reads oneValFirst(P) reads the one-value sentence's both spellings as one and every other
  // sentence as before. Where T is V itself the two spellings are one pattern. Readers routed through
  // it: ccScanOf's ccSenOf (the closure's one-value form; before EQORD \exists V. \equals(c, V) was
  // ccBad, the scan failed and the gate kept the ticket: controls/c10891-cc-open-beside-nojunk-both
  // against c11750-cc-one-value-variable-second, a conditioned list against unsupported:unstated-fact);
  // hookOneValue at hookReadOpen and ovlEqKept (before EQORD INT.add's one-value sentence written
  // \exists V. \equals(plus(K0, K1), V) was a read sentence applying a hook at no value, which bears:
  // c11751-hook-one-value-variable-first against c11752-hook-one-value-variable-second); and
  // appStated's appSentence, section 5 (c135-kd400-one-value-unselected against
  // c11754-held-app-one-value-variable-second, undetermined against unsupported:unstated-fact). The other
  // one-value readers of section 5b (njFormOk, njWitTop, cbOneVal, heldSplitStated) already take
  // either order with a rule of their own. The alternatives, each reader on the written order alone,
  // are the mutations cc-one-value-written-order, hook-one-value-written-order and
  // held-app-one-value-written-order (MUTATIONS.toml).
  rule [one-value-variable-second]: oneValFirst(\exists { R:KoreSort } ( `kore'ElemVar`(V:KoreId, S:KoreSort) ,
                      \equals { S1:KoreSort , S2:KoreSort } ( T:KorePattern , `kore'ElemVar`(V, S) ) ))
    => \exists { R } ( `kore'ElemVar`(V, S) , \equals { S1 , S2 } ( `kore'ElemVar`(V, S) , T ) )
  rule oneValFirst(P:KorePattern) => P [owise]
  rule hookOpen(At, Sy, `kore'App`(F:KoreSymbolId, _:KoreSorts, Ps:KorePatterns))
    => (hookOf(At, F) =/=String "" andBool notBool hookValArgs(At, Sy, patList(Ps), hookCollOwn(At, Sy, F)))
       orBool hookOpenL(At, Sy, patList(Ps))
  rule hookOpen(At, Sy, P:KorePattern) => hookOpenL(At, Sy, subPatterns(P)) [owise]
  rule hookOpenL(_, _, .List) => false
  rule hookOpenL(At, Sy, ListItem(P:KorePattern) Ps) => hookOpen(At, Sy, P) orBool hookOpenL(At, Sy, Ps)
  rule hookOpenL(At, Sy, ListItem(_) Ps) => hookOpenL(At, Sy, Ps) [owise]
  rule hookValArgs(_, _, .List, _) => true
  rule hookValArgs(At, Sy, ListItem(P:KorePattern) Ps, B) => hookVal(At, Sy, P, B) andBool hookValArgs(At, Sy, Ps, B)
  rule hookValArgs(_, _, ListItem(_) _, _) => false [owise]
  rule hookVal(At, _, \dv { S:KoreSort } ( Lit:KoreString ), _) => litOf(At, S, Lit) =/=K dvLitNone
  rule hookVal(_, _, `kore'ElemVar`(_:KoreId, _:KoreSort), B) => B
  rule hookVal(At, Sy, `kore'App`(F:KoreSymbolId, _:KoreSorts, Ps:KorePatterns), B)
    => (hookCollOwn(At, Sy, F)
        orBool (hookOf(At, F) ==String "" andBool notBool fnAttr(At, F) andBool notBool hookSortAt(At, resultIn(Sy:Map [ F ] orDefault F))))
       andBool hookValArgs(At, Sy, patList(Ps), B)
  rule hookVal(_, _, _, _) => false [owise]
  rule hookCollOwn(At, Sy, F:KoreSymbolId) => njCollOwn(At, F, resultIn(Sy:Map [ F ] orDefault F))
  rule hookSortAt(At, `kore'Sort'App`(N:KoreId, _:KoreSorts)) => hookOf(At, N) =/=String ""
  rule hookSortAt(_, _) => false [owise]
  // At the match: L and T in one class with one of them one value, T is L's element in every model
  // (the closure above), whatever the matcher left undecided for a missing fact.
  rule ccMatch(Cx, L:KorePattern, T:KorePattern, undecided(unsupported(S:String)))
    => ccMatchBy(ccVerdict(Cx, L, T), cxFa(Cx), L, T, undecided(unsupported(S)))
    requires S ==String ticketUnstated()
  rule ccMatch(_, _, _, M:Match) => M [owise]
  rule [t12-ctor-equation-closure-meets]: ccMatchBy(ccMerged, Fa, L:KorePattern, T:KorePattern, _) => matched(.Map)
    requires valuesIn(Fa, T) ==K noWhy orBool valuesIn(Fa, L) ==K noWhy
  rule ccMatchBy(_, _, _, _, M:Match) => M [owise]
  // The no-junk form: an \or at S of \bottom{S}() and generators applied to the variables of their
  // \exists prefix, each variable once bound.
  rule njAt(\or { S:KoreSort } ( Ds:KorePatterns )) => njDisjs(S, Ds)
  rule njAt(_) => false [owise]
  rule njDisjs(_, .KorePatterns) => true
  rule njDisjs(S:KoreSort, `kore'Patterns`(D:KorePattern, Ds:KorePatterns)) => njDisj(S, D, .Set) andBool njDisjs(S, Ds)
  rule njDisj(S:KoreSort, \bottom { S2:KoreSort } ( ), _) => S2 ==K S
  // B is the variables bound so far, joined by |Set: a binder of a variable already bound (an inner
  // \exists of the same variable, which shadows the outer one) leaves it bound, and the outer binder
  // binds nothing the body reads. Set concatenation has no value at an element of both sides
  // (kk:t35-set-concat-overlap), which would leave the total njDisj without one there.
  rule njDisj(S:KoreSort, \exists { S2:KoreSort } ( `kore'ElemVar`(V:KoreId, T:KoreSort) , D:KorePattern ), B) => njDisj(S, D, B |Set SetItem(`kore'ElemVar`(V, T)))
    requires S2 ==K S
  rule njDisj(_, `kore'App`(_:KoreSymbolId, _:KoreSorts, Xs:KorePatterns), B) => njArgs(Xs, B)
  rule njDisj(_, _, _) => false [owise]
  rule njArgs(.KorePatterns, _) => true
  rule njArgs(`kore'Patterns`(`kore'ElemVar`(V:KoreId, T:KoreSort), Xs:KorePatterns), B) => `kore'ElemVar`(V, T) in B andBool njArgs(Xs, B)
  rule njArgs(_, _) => false [owise]
  // A base among the disjuncts, its argument sorts other than S. The base answers only whether S
  // keeps an element, never the count (the ruling's (3)): over-count is njOnlyGens's (a written
  // subsort pair below S, sortHasBelow; a symbol of result S not listed, njNoOther) and njReadsAt's
  // (a read one-value sentence of inj into S, njInjIntoA), each its own conjunct beside njBase at
  // every caller. The tests WTBASE2 removed (njGround, njGroundPass/Step/Of, njSortsIn, njDvSort,
  // njPlainDecl) were read only inside njBase, of argument sorts other than S, so none carried that duty.
  rule njBase(Fa, \or { S:KoreSort } ( Ds:KorePatterns )) => njBaseIn(Fa, S, Ds)
  rule njBase(_, _) => false [owise]
  // No over-count: every symbol of result sort S a generator of the sentence, S plain, none below it.
  // A generator is a head some disjunct lists whole (njGenOf, NJDIAG: at pairwise distinct bound
  // variables), not every head a disjunct applies, and at the instance it is applied at (NJINST: a
  // parametric head lists that instance only, so no parametric symbol counts as listed).
  rule [t423-condnf-nojunk-count]: njOnlyGens(facts(Fu, _, _, At, Sy), \or { S:KoreSort } ( Ds:KorePatterns ))
    => finPlainSort(At, S) andBool subNone(Fu, S) andBool njNoOther(At, Sy, S, njGens(Ds), symIds(At))
       andBool njStepInjFree(At, Sy, S, njGens(Ds))
  rule njOnlyGens(_, _) => false [owise]
  // The collections over S are not asked to stay closed (owed-miss ledger (5), a8's rulings at KILLERS
  // E5 LANDED and KILLERS E3 and E4 LANDED, the SOUND-WEAKER-THEORY class). Until lane NJGUARD both
  // set-asides asked njCollClosed (LISTHOLE's test, since removed; the mutation row
  // nojunk-collection-closed-asked carries its rules to ask it again; here and at njMcClosed):
  // every symbol whose result is a collection sort hooked over S its collection's own unit, element or
  // concatenation, since a constant of such a sort may hold an element the cut drops, and then the cut
  // is no structure. Without the test the set-aside is not always the cut's, but no answer loses its
  // soundness. A set-aside sentence is one the gate no longer holds as bearing, and the set-aside is
  // read only by the split gate (gateBears through gatePass, and ccVerdictRel's scan). What the gate
  // passes is a split ([t423-condnf-var-split], meetSplit, [ng-split-verdict-varies]): a conditioned
  // list, nomodel or a ticket, each a for-all claim over the models of the sentences kore.k reads,
  // so true of the whole text, whose models are among them (Mod(T) is within Mod(T \ S), HOOKSENT);
  // a branch records its meet, so [t423-branch-fact-ticket] tickets any `undetermined` reached in it.
  // gatePass's one `undetermined` reader is heldApart's split disjunct, taken only under
  // heldSplitShown, whose heldSplitStated(St) is false at every stated \or, which every sentence njKeep
  // sets aside is (an unreadSen holds a <stated> item's pattern, senClass); [t411-rhs-undetermined]
  // asks every stated sentence to be a one-value axiom (svOneValues) and paramEnd reads no gate. So no
  // `undetermined` comes to rest on a set-aside sentence, and each `undetermined` rule still checks its
  // model pair against every sentence (HOOKSENT (b)). The set-aside only grows: where
  // [t451-nojunk-member-closed] fired before, njCollClosed held there (njMcClosed asked it too), so
  // njOnlyGens is unchanged at those texts and that rule's negated guard is as it was. What the test
  // bought is form: where the no-junk sentence decides the fact through such a constant, the split's
  // list holds a final under a condition no model meets, where the test kept the ticket
  // (native/controls/c10510-listhole-nojunk-set-constants-decide, Outside, now under a precision
  // waiver); where it does not, the list is the end, which the test withheld at Inside owed texts
  // (native/controls/c10890-set-constants-split-beside-nojunk; c3570 and c5783 reach their argued
  // conditioned ends too, measured on gate5 at main 48854c5). The two other LISTHOLE tests
  // (njCollInj, njCollAt) are SOUND-WEAKER by the same argument but are kept: dropping njCollInj
  // changes only c10510's twin c10511 (form) and dropping njCollAt no answer, and no Inside owed text
  // where either tickets is known. Alternative (MUTATIONS.toml nojunk-collection-closed-asked): the
  // test asked at both set-asides, as before.
  // No injection into S at the steps (LATENT5B, K178 (2)). njNoOther passes every symbol carrying
  // sortInjection{}(): its declared result is a parameter, and an injected element is left to the
  // written subsort relation (sortHasBelow here, njMcBelow at the next rule). That relation is only
  // the written pairs closed (kk:t399-inj-coherence-convention [ruling.kore] (3), (4): the convention
  // adds nothing off the chains), and inj{X, S} applied where X is not below S is a symbol at S all the
  // same, whose value at x need not be a generator's: cut S's carrier to C and its value changes, and
  // with it the value of every term that applies it. The read sentences are walked for such an
  // application already (njInjIntoA, njMcInjInto), and an unread sentence that applies it is written
  // at S, a sort of the closure, so it bears by itself; the start and the rewrite axioms' sides are
  // neither, and they are what the split's terms are built from (native/controls/
  // c5971-latent5b-nojunk-inj-unwritten-decides: the start t(inj{X, S}(x0)) beside \or{S}(a, \bottom),
  // where inj's functional{}() makes inj{X, S}(x0) one element of S, so a, and the end {u}). So the
  // start and every rewrite axiom's two sides (stepTermsIn, kept by stepTermsCx once per run) must
  // apply no symbol whose declared result is a parameter at an instance that is or may be S, unless
  // the sentence lists that instance as a generator (njMcInjInto's walk). Alternative (MUTATIONS.toml
  // latent5b-nojunk-inj-off-relation-dropped): the step terms not walked, as before LATENT5B.
  rule [latent5b-nojunk-inj-off-relation]: njStepInjFree(At, Sy, S:KoreSort, Gs:Set) => notBool njMcInjAll(Sy, S, Gs, stepTermsIn(At))
  rule stepTermsCx(ectx(facts(Fu, Di, In, At, Sy), E:Map, Q:Map, U:Set, Us, L), Hs, P:KorePattern)
    => ectx(facts(Fu, Di, In, At:Map [ stepTermsKey <- ListItem(P) stepTermsOf(Hs) ], Sy), E, Q, U, Us, L)
  rule stepTermsCx(Cx, _, _) => Cx [owise]
  rule stepTermsOf(.List) => .List
  rule stepTermsOf(ListItem(heldRule(_, _, L:KorePattern, R:KorePattern, _)) Hs) => ListItem(L) ListItem(R) stepTermsOf(Hs)
  rule stepTermsOf(ListItem(_) Hs) => stepTermsOf(Hs) [owise]
  rule stepTermsIn(At) => listOr(At:Map [ stepTermsKey ] orDefault .List, .List)   // .List at no entry
  // No caller has asked njCollClosed since lane NJGUARD (owed-miss ledger (5); the argument at
  // njOnlyGens), and its two rules (njCollClosed, njCollClosedDecl) are removed. The mutation row
  // nojunk-collection-closed-asked carries them, to ask the test again at both set-asides. The text
  // below is LISTHOLE's argument for the test as it stood; njCollOwn and njCollOver, which it names,
  // are still read (hookCollOwn; wtResT, njCollInjRes and njCollIn).
  // The collections over S stay closed (LISTHOLE, from WJLIST2's finding, 2026-12-03). The set-aside
  // argument restricts S's carrier to C, the generators' image, and keeps "every sentence not at S"
  // because every other carrier is kept. That holds of a plain sort, whose carrier no other sort's
  // depends on, but not of a collection sort hooked over S: a sort hooked LIST.List, SET.Set or
  // MAP.Map whose unit, element and concatenation are named has as elements exactly the finite
  // sequences, sets or maps of its element symbol's argument sorts' elements (kk:t34-collection-values
  // [ruling.kore] (2), (3), and (4) at a SET or MAP cell collection's sort, settled; at a List cell
  // collection's sort t34 rules nothing, kk:t207-hook-result-sort (6), and reading it as a List here
  // can only withhold a value, since njCollClosed adds tickets, never a value). Where the element symbol
  // takes S, restricting S to C restricts that sort to the collections whose items lie in C, so its
  // carrier changes with S's (and so does a collection's whose element takes such a sort: counted
  // over S too). The restricted structure is then a model of the sentences only where it is a
  // structure at all: every symbol whose result is such a sort must take arguments in the
  // restricted carriers to values in the restricted one. The collection's own unit, element and
  // concatenation do (the empty collection; one item, of the arguments; the items of both
  // operands, t34 (3)); a symbol whose values are the model's to choose need not, and a constant k
  // of List over KItem may denote a sequence holding an element outside C. Then the sentences that
  // fix k are not kept: with KItem's no-junk sentence of one valued generator a, KItem is {a's
  // element}, lists over it commute under concatenation, and p(k1 k2) = b, p(k2 k1) = c with b and
  // c apart leaves the text no model (native/controls/c4503-listhole-nojunk-list-commute-nomodel),
  // as k nonempty and a no item of k does (c4502-listhole-nojunk-list-in-nomodel), while every
  // sentence is read, of a covered form, and the only one at KItem as the element closure takes
  // it is a one-value, equality or no-junk sentence. Counting those sentences as at S would not
  // close it: each is of a covered form, and the step that fails is the carrier's closure, not the
  // form. So the set-aside asks, for every declared symbol whose result is a collection sort over S,
  // that it be that collection's own unit, element or concatenation (hook{}() LIST.unit,
  // LIST.element, LIST.concat at a LIST.List sort, and so of SET and MAP), and that no sort lie
  // below that collection sort (sortHasBelow: no injected element). A parametric-result symbol but
  // inj already fails njNoOther. Every sentence kore.k reads (one-value sentences naming a term,
  // equations, equalities, apart sentences) is then kept at the restricted structure, which is
  // closed under every symbol; a collection sort with no single element symbol is counted over S
  // (no closure shown). Elsewhere the sentence is held as bearing and the ticket stands (section
  // 5b). Without the test, as before LISTHOLE and since NJGUARD, c4503 answers the value d at a text
  // with no model, vacuously sound, and its end accepts it.
  // A sort hooked RANGEMAP.RangeMap is such a sort too (LISTHOLE3): kore.k reads it as a collection
  // (section 12 (d), kk:t405 [ruling.kore] (2), kk:t798 (2)), its elements the finite maps whose values
  // are elements of its element symbol's KItem argument (r|->, hooked RANGEMAP.elementRng at (Range,
  // KItem)), so its carrier follows KItem's as a List's does and a constant of it may hold a value
  // outside C. Its own unit, elementRng and concat keep the restricted maps (no map; one range bound to
  // an argument in C; the bindings of both operands, or none where they overlap), so they are its own
  // symbols here. ARRAY needs no clause: K's library declares Array with no hook (domains.md, module
  // ARRAY-SYNTAX), so it is a plain sort the restriction keeps, and "ARRAY.Array" written on a sort is
  // no library hook (libraryHook), a foreign one whose carrier is the model's (rule t405-foreign-hook);
  // arr at arguments in the restricted carriers stays in Array's kept carrier, and Array's no-junk
  // sentence, quantifying over KItem and List, is at S (njAtS) or at a collection over S (njCollAt).
  rule njCollOver(At, Sy, S:KoreSort, `kore'Sort'App`(N:KoreId, .KoreSorts)) => njCollOverAt(At, Sy, S, At:Map [ N ] orDefault N)
    requires N in_keys(At) andBool njCollHooked(At, N)
  rule njCollOver(_, _, _, _) => false [owise]
  rule njCollOverAt(At, Sy, S:KoreSort, L:List) => njCollElem(At, Sy, S, elemOf(L, noElem))
  // An attribute entry that is no List answers as an absent name does, false (CASTSA; at no
  // attributes njCollElem's [owise] would give true). No text reaches it: the attribute map's
  // writer invariant beside idxIn.
  rule njCollOverAt(_, _, _, _) => false [owise]
  rule njCollElem(At, Sy, S:KoreSort, elemIs(E:KoreSymbolId)) => njCollElemDecl(At, S, Sy:Map [ E ] orDefault E)
    requires E in_keys(Sy)
  rule njCollElem(_, _, _, _) => true [owise]
  rule njCollElemDecl(At, S:KoreSort, Sd:SymDecl) => njCollArgs(At, S, njDeclArgs(Sd))
  // An entry that is no SymDecl answers as an absent key does, true (CASTS1B, k-rust-a8's ruling 1
  // of 2026-12-04; njDeclArgs's .List would otherwise give false). No text reaches it: the symbol
  // map's writer invariant beside readSentence.
  rule njCollElemDecl(_, _, _) => true [owise]
  rule njDeclArgs(sym(_, As:KoreSorts, _, _)) => sortList(As)
  rule njDeclArgs(_) => .List [owise]
  rule njCollArgs(_, _, .List) => false
  rule njCollArgs(At, S:KoreSort, ListItem(T:KoreSort) L) => T ==K S orBool njCollSortHooked(At, T) orBool njCollArgs(At, S, L)
  rule njCollArgs(At, S:KoreSort, ListItem(_) L) => njCollArgs(At, S, L) [owise]
  rule njCollSortHooked(At, `kore'Sort'App`(N:KoreId, .KoreSorts)) => njCollHooked(At, N) requires N in_keys(At)
  rule njCollSortHooked(_, _) => false [owise]
  // Where At has the hook index I = At[attrIdx(hookIdx)] (COSTJSON2, cost only), N's hook string is
  // read once: hookOf(At, N) is then I[N] orDefault "" (hookOf's indexed rule), and each
  // hookIs(At, N, H) is N in_keys(I) andBool (I[N] orDefault "") ==String H (hookIs's indexed rule).
  // For a non-empty literal H the two agree: with N a key both compare I[N] with H, and without it
  // hookIs is false and "" ==String H is false. So njCollHook(hookOf(At, N)), the same four literals
  // compared with that one string, has the value of the four hookIs disjuncts at every At and N; the
  // rule without the index is the disjunction as written.
  rule njCollHooked(At, N:KoreId) => njCollHook(hookOf(At, N)) requires attrIdx(hookIdx) in_keys(At)
  rule njCollHooked(At, N:KoreId) => hookIs(At, N, "LIST.List") orBool hookIs(At, N, "SET.Set") orBool hookIs(At, N, "MAP.Map")
                                     orBool hookIs(At, N, "RANGEMAP.RangeMap") [owise]
  rule njCollHook(H) => H ==String "LIST.List" orBool H ==String "SET.Set" orBool H ==String "MAP.Map" orBool H ==String "RANGEMAP.RangeMap"
  rule njCollOwn(At, D:KoreSymbolId, `kore'Sort'App`(N:KoreId, .KoreSorts))
    => (hookIs(At, N, "LIST.List") andBool (hookIs(At, D, "LIST.unit") orBool hookIs(At, D, "LIST.element") orBool hookIs(At, D, "LIST.concat")))
       orBool (hookIs(At, N, "SET.Set") andBool (hookIs(At, D, "SET.unit") orBool hookIs(At, D, "SET.element") orBool hookIs(At, D, "SET.concat")))
       orBool (hookIs(At, N, "MAP.Map") andBool (hookIs(At, D, "MAP.unit") orBool hookIs(At, D, "MAP.element") orBool hookIs(At, D, "MAP.concat")))
       orBool (hookIs(At, N, "RANGEMAP.RangeMap") andBool (hookIs(At, D, "RANGEMAP.unit") orBool hookIs(At, D, "RANGEMAP.elementRng") orBool hookIs(At, D, "RANGEMAP.concat")))
  rule njCollOwn(_, _, _) => false [owise]
  // No read sentence injects into a collection sort over S (LISTHOLE2, a8's ruling of 2026-12-03 on
  // LISTHOLE's open item (1); CONDNFINJ's hole one sort up). njCollClosed counted the symbols whose
  // DECLARED result is such a sort L (no caller asked it since lane NJGUARD, and it is removed; this
  // test is kept, the argument at njOnlyGens), and so passed inj over: its declared result is the parameter
  // To, and an injected element is left to the written subsort relation (sortHasBelow), which is only
  // what the subsort attributes write (kk:t399-inj-coherence-convention [ruling.kore] (4)). inj{X, L}
  // applied in a read sentence is a symbol at L all the same, whatever pairs are written: a symbol
  // applied to the empty set denotes the empty set (introduction-to-matching-logic.tex:704-715, as t399
  // [ruling.kore] (5) reads it), so an equality g(inj{X, L}(Y)) = Y read makes inj{X, L}(x) a nonempty
  // set of L's elements at every x of X, and nothing keeps those elements among the collections over
  // the restricted S. The restricted structure is closed under every symbol only where no read
  // sentence applies one whose values the restriction does not keep, so the set-aside fails wherever a
  // read sentence, at S or not (a sentence at L alone names no element of S, njAtS), applies a symbol
  // whose declared result is a sort parameter at an instance whose result is a collection sort over S
  // (njCollOver), or a sort variable, which some instance makes L: with KItem's no-junk sentence of
  // one valued generator a, a List over KItem, g(inj{E, List}(Y)) = Y and p's equations at
  // cat(inj(e1), inj(e2)) and cat(inj(e2), inj(e1)) of apart values, the text has no model
  // (native/controls/c4504-listhole2-nojunk-list-inj-nomodel) while every sentence is read and of a
  // covered form. A sort application with a sort variable in it is no instance of L, which takes no
  // sort argument. Alternative (MUTATIONS.toml listhole-nojunk-coll-inj-dropped): no read sentence's
  // injection into L is asked about, as at 94fa53bb8b.
  rule [listhole-nojunk-coll-inj]: njCollInj(At, Sy, S:KoreSort, `kore'App`(F:KoreSymbolId, Ss:KoreSorts, Ps:KorePatterns))
    => (finVarResult(Sy:Map [ F ] orDefault F) andBool njCollInjRes(At, Sy, S, instResult(Sy:Map [ F ] orDefault F, Ss)))
       orBool njCollInjAll(At, Sy, S, patList(Ps))
    requires F in_keys(Sy)
  // inj{S, L} at the only written pair (S, L) into L, L a cell collection's sort whose instance sort is
  // S (KDC2051): under one-cell-collection its value at c is the collection of the one instance c,
  // kept at every c in C, and its value at every argument in M' is its value in M, which section 5b's
  // preservation and SINGLEWIT's witnessing (both callers of njCollInj) rest on (the argument and
  // the guard njCellPair, which reads the reading t260OneCell, at rule [kdc2051-cell-below-kept]), so
  // only its argument is asked. Under any other reading of t260 (3) the ticket stays.
  rule [kdc2051-cell-inj-kept]: njCollInj(At, Sy, S:KoreSort, `kore'App`(F:KoreSymbolId, `kore'Sorts`(A:KoreSort, `kore'Sorts`(L:KoreSort, .KoreSorts)), Ps:KorePatterns))
    => njCollInjAll(At, Sy, S, patList(Ps))
    requires F in_keys(Sy) andBool symHas(At, F, #token("sortInjection", "KoreId")) andBool A ==K S andBool njCellPair(Sy, At, S, L) [priority(40)]
  rule njCollInj(At, Sy, S:KoreSort, P:KorePattern) => njCollInjAll(At, Sy, S, subPatterns(P)) [owise]
  rule njCollInjAll(_, _, _, .List) => false
  rule njCollInjAll(At, Sy, S:KoreSort, ListItem(P:KorePattern) L) => njCollInj(At, Sy, S, P) orBool njCollInjAll(At, Sy, S, L)
  rule njCollInjAll(At, Sy, S:KoreSort, ListItem(_) L) => njCollInjAll(At, Sy, S, L) [owise]
  rule njCollInjRes(_, _, _, _:KoreId) => true
  rule njCollInjRes(At, Sy, S:KoreSort, R:KoreSort) => njCollOver(At, Sy, S, R) [owise]
  // No other unread sentence at a collection sort over S (LISTHOLE2, a8's ruling of 2026-12-03 on
  // LISTHOLE's open item (2)), as the whole-text check (retired by P3CUT2) asked of S itself. Section 5b needs
  // nothing more: an unread sentence at a collection sort over S meets the gate's closure, which holds
  // S (njSortOf, rule [t423-condnf-nojunk-generated]) and is closed under collection coupling (rule
  // [t423-condnf-closure-couple]), so it bears there (rule [t423-condnf-unread]; until P3CUT5 every
  // unread sentence did). The whole-text argument restricts S to the generators' image in a model M of
  // every sentence but P, and keeps a model of each sentence whose carriers the restriction leaves; a
  // collection sort L over S does not stay (rule [listhole-nojunk-coll-closed]), so a sentence at L that
  // kore.k does not read need not survive it: \exists X:L. q(X) = c holds in M at a collection holding
  // an element outside the generators' image and may fail at every collection that remains. With
  // KItem's no-junk sentence of one valued generator a, a List over KItem, q(unit) = b and q(cat(el(a),
  // Y)) = b read, b and c apart, that unread sentence leaves the text no model
  // (native/controls/c4505-listhole2-nojunk-list-exists-nomodel), while it names no element of KItem
  // (njAtS) and applies no hooked symbol (so no hook-sentence form meets it). So a sentence at L counts
  // as at S: a sort it is written at (sortsHere, each subpattern's) or a declared argument or result
  // sort of a symbol it applies is a collection sort over S (njCollOver). A sort variable that may be L
  // is a bare variable, which njAtS takes as at S already (njVarAt). Alternative (MUTATIONS.toml
  // listhole-nojunk-coll-alone-dropped): only the sentences at S block, as at 94fa53bb8b.
  rule [listhole-nojunk-coll-alone]: njCollAt(At, Sy, S:KoreSort, P:KorePattern)
    => njCollIn(At, Sy, S, sortsHere(P) njAppSorts(Sy, P)) orBool njCollAtAll(At, Sy, S, subPatterns(P))
  rule njCollAtAll(_, _, _, .List) => false
  rule njCollAtAll(At, Sy, S:KoreSort, ListItem(P:KorePattern) L) => njCollAt(At, Sy, S, P) orBool njCollAtAll(At, Sy, S, L)
  rule njCollAtAll(At, Sy, S:KoreSort, ListItem(_) L) => njCollAtAll(At, Sy, S, L) [owise]
  rule njCollIn(_, _, _, .List) => false
  rule njCollIn(At, Sy, S:KoreSort, ListItem(T:KoreSort) L) => njCollOver(At, Sy, S, T) orBool njCollIn(At, Sy, S, L)
  rule njCollIn(At, Sy, S:KoreSort, ListItem(_) L) => njCollIn(At, Sy, S, L) [owise]
  rule njAppSorts(Sy, `kore'App`(F:KoreSymbolId, _:KoreSorts, _:KorePatterns)) => njAppDeclSorts(Sy:Map [ F ] orDefault F)
    requires F in_keys(Sy)
  rule njAppSorts(_, _) => .List [owise]
  // The entry read as a KItem (CASTS1, the writer invariant beside readSentence): a SymDecl's argument
  // and result sorts; a List carries no ticket, so any other entry gives the answer at a head with no
  // declaration, .List (k-rust-a8's ruling 1 of 2026-12-04), reached by no text.
  rule njAppDeclSorts(D:SymDecl) => njDeclArgs(D) ListItem(resultOf(D))
  rule njAppDeclSorts(_) => .List [owise]
  rule njGens(.KorePatterns) => .Set
  rule njGens(`kore'Patterns`(D:KorePattern, Ds:KorePatterns)) => njGenOf(D) |Set njGens(Ds)
  // A disjunct lists its head F as a generator, WHOLE, only where it denotes every term of F
  // (NJDIAG). \exists X. P denotes the union over X's carrier of P's denotation
  // (introduction-to-matching-logic.tex:704-715), so \exists X1 .. Xn. F(Y1, .., Yk), each Yi one of
  // the Xj, denotes the union of F's values at the tuples (Y1, .., Yk) the valuations of X1 .. Xn
  // give. Where Y1 .. Yk are pairwise distinct variables each bound by the disjunct's own \exists,
  // every tuple of elements of F's argument carriers is such a tuple (each Yi takes its own element,
  // the binders of variables no argument names add nothing), so the disjunct is F's whole image and
  // the written no-junk sentence states that F's every value lies in S's union. Their sorts are
  // F's argument sorts: an argument of another sort fails condition 1b and the text is refused
  // before any reader (kk:t412-ill-sorted-application). Where some Yi and Yj are one variable the
  // disjunct denotes F's values at the tuples whose i-th and j-th elements are equal only: \exists X.
  // f(X, X) is f's diagonal {f(x, x)}, and f(x, y) at x, y apart need be no element of it
  // (native/controls/c5326-probec3-nojunk-diagonal-generator-nomodel: with f one way and apart
  // from a under t396, f(a, f(a, a)) is in neither disjunct of \or{S}(a, \exists X. f(X, X)), no model).
  // Such a disjunct covers part of F's image, and every reader of the set (the over-count tests
  // njNoOther; njLists at a constructor's term) asks D in it only positively, as a symbol whose whole image lies in the
  // generators' carrier C. So the disjunct lists nothing: its head, at result S, is then another
  // symbol at S and the sentence is held as bearing, and a constructor's term beside it bears (rule [ctorprem4-nojunk-omits-ctor-bears]).
  // The disjunct is still a base (njBaseOne): F(x, .., x) is an element of S, which is all a base
  // claims. Variables are compared by name, so X:A and X:B are one (conservative: not whole).
  // Alternative (MUTATIONS.toml njdiag-nojunk-whole-distinct-dropped): the arguments asked only to
  // be bound variables, as before NJDIAG, which reads f(X, X) as f's whole image and answers {a} at
  // c5326.
  rule njGenOf(D:KorePattern) => njGenIn(D, .Set)
  // B joined by |Set, as njDisj's: a rebound variable stays bound (kk:t35-set-concat-overlap).
  rule njGenIn(\exists { _:KoreSort } ( V:KoreElemVar , D:KorePattern ), B:Set) => njGenIn(D, B |Set SetItem(V))
  // A disjunct lists a symbol INSTANCE, the head together with the sort arguments it is applied at
  // (NJINST). A symbol sentence with sort parameters declares one symbol per instance, each carrying
  // the declaration's attributes (kore-language.md's parametric symbols; for constructor{}(),
  // kk:t396-ctor-attribute-alone (14) "Sort-parametric constructors": one generator per instance),
  // and h{A} and h{B} at A and B apart are two symbols, not one: two constructors of S, which t396's
  // (4) states pairwise distinct. \exists X:A. h{A}(X) is h{A}'s whole image (the argument above) and
  // says nothing of h{B}'s. Every reader of the set asks it of a DECLARED symbol D (njNoOther at
  // each key of result S; dotk; njLists at a constructor's application with no sort argument, ev's
  // only one), as "D's whole image lies in C". D in Gs at the id says that only where D
  // has exactly one instance, the declaration with no sort parameter, which a disjunct applies with no
  // sort argument (a count of sort arguments other than the declaration's parameters is refused
  // before any reader, instOf's paramCount, condition 1a). So the id is listed only there; a disjunct
  // with sort arguments lists the instance njInst(F, Ss), which equals no id, so D in Gs is false at a
  // parametric D whatever instances are listed: a parametric constructor h at result S is then a
  // symbol at S that the sentence does not list whole, the over-count stands (njNoOther: the
  // sentence held as bearing), and the set-aside argument,
  // which needs every symbol of S's image within C, is not taken. A sort variable among Ss (a
  // sentence's own sort parameter) names that exact instance only and, like a sort, equals no id.
  // Reading an instance item at a parametric D (D{S} the only instance at result S of a D whose one
  // parameter is its result) would let more through; no reader does, conservative. njBaseOne already
  // reads the instance: a disjunct with sort arguments is a base only as inj{A, S} (injAt at those
  // sorts). Control native/controls/c5416-parprobe-nojunk-sort-arg-instance-nomodel: a and h{Q}(Q) : S,
  // \or{S}(a, \exists X:A. h{A}(X)), no sentence at h{B}; end nomodel {t396, t836}, kore.k a ticket.
  // Alternative (MUTATIONS.toml njinst-nojunk-lists-instance-dropped): the id listed whatever the sort
  // arguments, as before NJINST, which reads h{A} as listing h{B} too and answers {a} at c5416.
  rule njGenIn(`kore'App`(F:KoreSymbolId, .KoreSorts, Xs:KorePatterns), B:Set) => SetItem(F)
    requires njWhole(Xs, B, .Set)
  rule [njinst-nojunk-lists-instance]: njGenIn(`kore'App`(F:KoreSymbolId, Ss:KoreSorts, Xs:KorePatterns), B:Set) => SetItem(njInst(F, Ss))
    requires Ss =/=K .KoreSorts andBool njWhole(Xs, B, .Set)
  rule njGenIn(_, _) => .Set [owise]
  rule njWhole(.KorePatterns, _, _) => true
  // Ns joined by |Set: at a name already in Ns the conjunct before is false, and andBool takes both
  // arguments evaluated, so the recursive call must have a value there too.
  rule [njdiag-nojunk-whole-distinct]: njWhole(`kore'Patterns`(`kore'ElemVar`(V:KoreId, T:KoreSort), Xs:KorePatterns), B:Set, Ns:Set)
    => `kore'ElemVar`(V, T) in B andBool notBool V in Ns andBool njWhole(Xs, B, Ns |Set SetItem(V))
  rule njWhole(_, _, _) => false [owise]
  rule njNoOther(_, _, _, _, .List) => true
  rule njNoOther(At, Sy, S:KoreSort, Gs:Set, ListItem(D:KoreSymbolId) L) => njNoOtherDecl(At, Sy, S, Gs, D, Sy:Map [ D ] orDefault D, L)
    requires D in_keys(Sy)
  rule njNoOther(At, Sy, S:KoreSort, Gs:Set, ListItem(_) L) => njNoOther(At, Sy, S, Gs, L) [owise]
  rule njNoOtherDecl(At, Sy, S:KoreSort, Gs:Set, D:KoreSymbolId, sym(Vs:KoreSortVars, As:KoreSorts, R:KoreSort, H:Bool), L:List)
    => (D in Gs orBool notBool (cycResIs(Sy, D, S) orBool (finVarResult(sym(Vs, As, R, H)) andBool notBool symHas(At, D, #token("sortInjection", "KoreId")))))
       andBool njNoOther(At, Sy, S, Gs, L)
  // An alias entry, ali(..), is passed over (OWEDFIX, k-rust-a8's ruling B on INSIDE403): an alias
  // builds no element (KK-ALIAS, kore-validate.k's section 15; kk:t224-all-path-alias reason (2),
  // kk:t480-alias-sort-instance (2)). It is no symbol
  // of the signature with an interpretation in a model; each of its applications in a sentence is
  // read as its right side, through the symbols there, and each of those is asked here at its own
  // entry. So the cut of S to the generated elements keeps its applications' values wherever it
  // keeps theirs, and it is no symbol at S the sentence fails to list. Before OWEDFIX its result
  // sort was read (cycResIs through resultOf(ali(..))), and a bare alias declaration at S held the
  // sentence as bearing. The alternative is the mutation owedfix-b-alias-counted (MUTATIONS.toml).
  // An entry that is no SymDecl is passed over as an absent key is (CASTS1B, k-rust-a8's ruling 1 of
  // 2026-12-04), whatever cycResIs answers there. No text reaches it: the symbol map's writer
  // invariant beside readSentence.
  rule njNoOtherDecl(At, Sy, S:KoreSort, Gs:Set, _, _, L:List) => njNoOther(At, Sy, S, Gs, L) [owise]
  rule njBaseIn(_, _, .KorePatterns) => false
  rule njBaseIn(Fa, S:KoreSort, `kore'Patterns`(D:KorePattern, Ds:KorePatterns)) => njBaseOne(Fa, S, D) orBool njBaseIn(Fa, S, Ds)
  rule njBaseOne(Fa, S:KoreSort, \exists { _:KoreSort } ( _:KoreElemVar , D:KorePattern )) => njBaseOne(Fa, S, D)
  rule njBaseOne(facts(Fu, _, _, At, Sy), S:KoreSort, `kore'App`(F:KoreSymbolId, .KoreSorts, Xs:KorePatterns))
    => njStated(Fu, At, Sy, F) andBool njArgsIn(S, Xs)
  rule njBaseOne(facts(Fu, Di, In, At, Sy), S:KoreSort, `kore'App`(F:KoreSymbolId, `kore'Sorts`(A:KoreSort, `kore'Sorts`(B:KoreSort, .KoreSorts)), Xs:KorePatterns))
    => injAt(facts(Fu, Di, In, At, Sy), F, `kore'Sorts`(A, `kore'Sorts`(B, .KoreSorts))) andBool njArgsIn(S, Xs)
  rule njBaseOne(_, _, _) => false [owise]
  // A value at every argument tuple STATED by the text (k-rust-a8's ruling of 2026-12-03 15:40,
  // condition (1); rule [wtbase3-nojunk-base-stated], WTBASE3): a read written one-value sentence
  // (F in the facts' one-value set; an erratum the facts leave out is none), functional{}()
  // written on the symbol (its one value under kk:t397-functional-attribute-alone's default), or
  // total{}() written on it (kk:t464-total-attribute-alone's at least one; with function{}(),
  // kk:t465-total-with-function's exactly one). Not valuedAt: that also counts a symbol
  // kk:t400-ctor-functional's reader's test selects (a constructor{}() with nothing else, or no
  // attribute at all) and injectiveOneValue, neither of which the text writes as a value.
  // Alternative (MUTATIONS.toml wtbase3-nojunk-base-stated-dropped): valuedAt, as WTBASE2 took it.
  rule [wtbase3-nojunk-base-stated]: njStated(Fu:Set, At:Map, Sy:Map, F:KoreSymbolId)
    => F in Fu orBool symHas(At, F, #token("functional", "KoreId")) orBool totalAtLeastOne(At, F) orBool totalFunction(Sy, At, F)
  // every argument at a sort other than S (the base's paragraph above)
  rule njArgsIn(_, .KorePatterns) => true
  rule [t423-condnf-nojunk-base-carrier]: njArgsIn(S:KoreSort, `kore'Patterns`(`kore'ElemVar`(_:KoreId, T:KoreSort), Xs:KorePatterns)) => njOtherSort(S, T) andBool njArgsIn(S, Xs)
  rule njArgsIn(_, _) => false [owise]
  // T other than S at every instance (condition (2) of the ruling above; rule
  // [wtbase3-nojunk-base-instance], WTBASE3): T written ground (an instance such as MInt{8} is
  // the sort it names; T itself the instance listed), different from S, and no instance of S is T
  // (the at-S test of [wtbase2-nojunk-at-sort-var], njSortMayBe, read from S's side: a sort
  // variable of S could otherwise be instantiated to T, and that instance's generator would take
  // S). A T written with a sort variable is no base's (kept out conservatively: whether some
  // instance of it is S is a unification question this test does not decide). Alternative
  // (MUTATIONS.toml wtbase3-nojunk-base-instance-dropped): T =/=K S alone, as WTBASE2 took it.
  rule [wtbase3-nojunk-base-instance]: njOtherSort(S:KoreSort, T:KoreSort)
    => sortVarsOf(T) ==K .Set andBool T =/=K S andBool notBool njSortMayBe(S, T)
  // Not decided by the state's conditions, and T no residual the readings mark defined by its values
  // (resDefined(Ls): residMatch reads that one; a residual marked resUnnamed names no value, and is
  // split on as an unnamed value is): the match rests on the apart fact of two heads alone, or on an unnamed value,
  // at T or below a head T shares with L (c26: g(b) against g(f(c)) asks which element f(c) is),
  // or, at two heads an overload axiom relates (section 3b), on what the family's decided policy
  // leaves unstated (rule [t407-overload-equal-covered-only-uncovered], c640); splitVerdict keeps
  // those answers. The argument above reads neither head, so an overload axiom between them does
  // not bar the split: a verdict that rests on the family's other facts answers another ticket
  // (unsupported:overload-uncovered), which splitVerdict does not split on.
  rule splitTest(Fa, Sg, `kore'App`(G:KoreSymbolId, .KoreSorts, Gp:KorePatterns), `kore'App`(F:KoreSymbolId, Fs:KoreSorts, Ts:KorePatterns), condSortOf(S:KoreSort))
    => splitVerdict(`kore'App`(G, .KoreSorts, Gp), S, match(Fa, `kore'App`(G, .KoreSorts, Gp), `kore'App`(F, Fs, Ts)))
    requires notBool condKnown(condsOf(Sg), S, `kore'App`(G, .KoreSorts, Gp), `kore'App`(F, Fs, Ts))
     andBool ((Sg [ pResid(`kore'App`(F, Fs, Ts)) ] orDefault resUnknown) ==K resUnknown
              orBool (Sg [ pResid(`kore'App`(F, Fs, Ts)) ] orDefault resUnknown) ==K resUnnamed)
  // A left side headed by a symbol at sort arguments, G{S1, .., Sn}(..) with n at least one: an
  // injection inj{S', S}(a) (UNSTG4; c445-c447: against a constant or a constructor term that
  // kk:t401-inj-ctor-distinct's scope test does not select, the cycle's B < A, an overload's argument
  // or idem{}(), no sentence states that the two share no element), or any other parametric head
  // (UNSTG6, k-rust-a8's ruling of 2026-12-02: the split covers any head at sort arguments;
  // native/controls/c4475-unstg6-param-head-splits). The argument above reads neither head: T is at
  // most one element and the gates upstream (splitWhere: splitRead, the unread gate) passed, so T
  // meets L exactly where \ceil(\and(L, T)) holds (kk:t423-unstated-fact-conditional-end (5),
  // (6)(ii)), whatever symbol heads L and whatever its sort arguments: an instance G{S1, .., Sn} is a
  // symbol of the text like any other, and the predicate is a pattern of the text's symbols. Before
  // UNSTG4 only a head at no sort argument was split on; before UNSTG6 only an injection at two.
  rule [t423-condnf-inj-head]: splitTest(Fa, Sg, `kore'App`(G:KoreSymbolId, `kore'Sorts`(A1:KoreSort, As:KoreSorts), Gp:KorePatterns), `kore'App`(F:KoreSymbolId, Fs:KoreSorts, Ts:KorePatterns), condSortOf(S:KoreSort))
    => splitVerdict(`kore'App`(G, `kore'Sorts`(A1, As), Gp), S, match(Fa, `kore'App`(G, `kore'Sorts`(A1, As), Gp), `kore'App`(F, Fs, Ts)))
    requires notBool condKnown(condsOf(Sg), S, `kore'App`(G, `kore'Sorts`(A1, As), Gp), `kore'App`(F, Fs, Ts))
     andBool ((Sg [ pResid(`kore'App`(F, Fs, Ts)) ] orDefault resUnknown) ==K resUnknown
              orBool (Sg [ pResid(`kore'App`(F, Fs, Ts)) ] orDefault resUnknown) ==K resUnnamed)
  rule splitTest(_, _, _, _, _) => noSplit [owise]
  rule [t423-condnf-verdict]: splitVerdict(L:KorePattern, S:KoreSort, undecided(A:Answer)) => split(L, S, A)
    requires A ==K silentAnswer() orBool A ==K unsupported(ticketUnstated())
  rule splitVerdict(_, _, _) => noSplit [owise]
  rule condKnown(conds(_, Ps, Ns, _), S:KoreSort, L:KorePattern, T:KorePattern) => condHas(Ps, condMeet(S, L, T)) orBool condCutHas(S, Ns, L) orBool condHas(Ps, \not { S } ( condMeet(S, L, T) ))
  rule condKnown(_, _, _, _) => false [owise]
  rule splitOne(splitReq(P:KorePattern, S:KoreSort, A:Answer), _) => splitReq(P, S, A)

  // W3's split: the number of the one open verdict (openNum); a rule of that number with a requires
  // whose term part matches T at Th, its requires judged again at Th as judgeReqs judged it (with one
  // open verdict at I, every pend of I was judged: settledBelow names a number below I, which would
  // make I bear on nothing or add a second open verdict), undecided on a value matched against a
  // literal, P (its instantiation) at the end's sort and neither P nor \not{S}(P) a predicate of the
  // state already.
  rule openNum(.List, _) => noLeast
  rule openNum(ListItem(res(I, undecided(_), _)) _, Lo) => least(I) requires relevantAt(I, Lo)
  rule openNum(ListItem(_) Rs, Lo) => openNum(Rs, Lo) [owise]
  rule reqSplitAt(_, _, .List, _, _) => noSplit
  rule reqSplitAt(Cx, Sg, ListItem(rl(J, L:KorePattern, R:KorePattern)) Rs, least(I), T:KorePattern)
    => splitOne(reqSplitWhere(Cx, Sg, lhsReq(L), oneBind(cxFa(Cx), L, R, match(cxFa(Cx), lhsTerm(L), T)), T), reqSplitAt(Cx, Sg, Rs, least(I), T))
    requires J ==Int I andBool lhsReq(L) =/=K noReq
  rule reqSplitAt(Cx, Sg, ListItem(_) Rs, Lo, T:KorePattern) => reqSplitAt(Cx, Sg, Rs, Lo, T) [owise]
  rule reqSplitWhere(Cx, Sg, req(Q:KorePattern), matched(Th), T:KorePattern)
    => reqSplitBy(reqInst(Th, Q), stateSort(cxSy(Cx), T), jdg(rootCx(Cx, Q), Sg, .List, Th, Q), condsOf(Sg))
  rule reqSplitWhere(_, _, _, _, _) => noSplit [owise]
  rule [t14-condreq-verdict]: reqSplitBy(reqEq(S2:KoreSort, P:KorePattern), condSortOf(S:KoreSort), jStop(evStop(A:Answer)), C) => splitReq(P, S, A)
    requires S2 ==K S andBool (A ==K unsupported(ticketDvMatch()) orBool A ==K silentAnswer()) andBool notBool condReqKnown(C, S, P)
  // silentAnswer too (lane UNNAMEDDATA): a hook's unnamed value against the literal answers it since
  // t423-unnamed-inspected-which, the verdict resting on which element the value is, as at t14's.
  // The two branches assume that exact predicate and its complement.
  // condReqBy consumes the assumption only for the same requirement.
  rule reqSplitBy(reqEq(S:KoreSort, \ceil { K:KoreSort , S } ( \dv { K } ( L:KoreString ) )), condSortOf(S), jStop(evStop(A:Answer)), C)
    => splitReq(\ceil { K , S } ( \dv { K } ( L ) ), S, A)
    requires A ==K unsupported(ticketUnstated()) andBool notBool condReqKnown(C, S, \ceil { K , S } ( \dv { K } ( L ) ))
  rule reqSplitBy(_, _, _, _) => noSplit [owise]
  rule condReqKnown(conds(_, Ps, _, _), S:KoreSort, P:KorePattern) => listHas(Ps, P) orBool listHas(Ps, \not { S } ( P ))
  rule condReqKnown(_, _, _) => false [owise]
  // The end's sort: a state's, the result sort of its head's declaration (every state is of the
  // start's sort, section 5).
  rule stateSort(Sy, `kore'App`(F:KoreSymbolId, .KoreSorts, _:KorePatterns)) => condDeclSort(Sy:Map [ F ] orDefault F)
    requires F in_keys(Sy)
  rule stateSort(_, _) => noCondSort [owise]
  rule condDeclSort(sym(.KoreSortVars, _, R:KoreSort, _)) => condSortOf(R)
  rule condDeclSort(_) => noCondSort [owise]

  // The split, or the verdict's ticket. Terms the search holds bare when the first split is made
  // were reached under no condition (condQueue); from then on the states seen are states under
  // conditions alone (condSeen). A split's states are queued and seen as a step's successors are
  // (stepped): those not seen yet, each once (unseen), added to the states seen by |Set. Nothing
  // makes a split's state apart from every state seen (two states under conditions that differ
  // only where condCut, condTake, condUnder and condUnderAll overwrite them are one state after the split),
  // and a Set concatenation of overlapping operands has no value (kk:t35-set-concat-overlap), so
  // the states seen are a union, as the search means them: a state seen is spared a second visit
  // (SETAUDIT).
  // a8's merge of BURN-T423 and BURN-INJ: BURN-INJ's injEnd is a source of the Split (injFinals, below);
  // the noSplit case is BURN-T423's, whose last resort is the ticket (stopEnd).
  rule [t423-condnf-ticket]: <k> undecidedAt(noSplit, A:Answer, Cx, Rs, Sg, T:KorePattern, Q, Seen, Fs, _) => ended(lastMeet(Cx, Rs, Sg, T, Q, Seen, Fs, A)) ... </k>
  // A match that supplies one witness need not determine the frame read
  // by the result. At a ground source, quantify over every such witness
  // (t02 (1), t423 (5), SCHEMA 2.3). No previous branch may be discarded.
  rule lastMeet(Cx, Rs, Sg, T:KorePattern, .List, Seen, .Set, unsupported(A:String))
    => singletonStep(Cx, stateSort(cxSy(Cx), T), Rs, frameStep(Cx, stateSort(cxSy(Cx), T), T, Rs, unsupported(A)))
    requires A ==String ticketUnstated() andBool notBool pCond in_keys(Sg)
       andBool Seen ==K SetItem(T) andBool appTerm(T, false) andBool srcShown(Cx, Sg, T)
  rule lastMeet(Cx, Rs, Sg, T:KorePattern, Q, Seen, Fs, A:Answer)
    => lastImage(Cx, Rs, Sg, T, Q, Seen, Fs, A) [owise]
  // t750 (3). Equality of two distinct free variables at S forces
  // its carrier to be a singleton. A rule with inhabited ground sides
  // then applies everywhere under either t03 reading. No state is final.
  rule singletonStep(Cx, condSortOf(S:KoreSort), ListItem(rl(_, L:KorePattern, R:KorePattern)), _)
    => finalsEnd(.Set, .List)
    requires singletonAxiom(S, theoryBodies(cxSens(Cx))) andBool fixedTerm(Cx, L) andBool fixedTerm(Cx, R)
  rule singletonStep(_, _, _, E) => E [owise]
  rule singletonAxiom(S:KoreSort, ListItem(\equals { S , _:KoreSort } ( `kore'ElemVar`(X:KoreId, S) , `kore'ElemVar`(Y:KoreId, S) )) _) => true
    requires X =/=K Y
  rule singletonAxiom(S:KoreSort, ListItem(_) Ps) => singletonAxiom(S, Ps) [owise]
  rule singletonAxiom(_, .List) => false
  // After removing the evaluated successor, the source must be the only
  // other visited state. Empty and larger sets give no such evidence.
  rule onlySource(At, L:KorePattern, SetItem(T:KorePattern)) => sameReadTerm(At, L, T)
  rule onlySource(_, _, _) => false [owise]
  rule lastImage(Cx, ListItem(rl(I, L:KorePattern, R:KorePattern)), Sg, U:KorePattern, .List, Seen, .Set, A:Answer)
    => injectionEnd(Cx, ListItem(rl(I, L, R)), L, ListItem(U), A)
    requires notBool pCond in_keys(Sg) andBool U in Seen:Set
       andBool notBool sameReadTerm(cxAt(Cx), L, U) andBool onlySource(cxAt(Cx), L, Seen -Set SetItem(U))
  rule lastImage(_, _, _, _, _, _, _, A:Answer) => stopEnd(A) [owise]
  rule frameStep(Cx, condSortOf(S:KoreSort), T:KorePattern, ListItem(rl(_, L:KorePattern, R:KorePattern)) Rs, A:Answer)
    => frameRule(Cx, S, T, L, R, Rs, A)
    requires appTerm(L, true) andBool match(cxFa(Cx), L, T) =/=K apart
  rule frameStep(Cx, condSortOf(S:KoreSort), T:KorePattern, ListItem(rl(I, L:KorePattern, R:KorePattern)) ListItem(rl(_, M:KorePattern, D:KorePattern)), A:Answer)
    => frameRule(Cx, S, T, M, D, ListItem(rl(I, L, R)), A)
    requires appTerm(L, true) andBool match(cxFa(Cx), L, T) ==K apart andBool appTerm(M, true)
  rule frameStep(_, _, _, _, A:Answer) => stopEnd(A) [owise]
  // COLL-01, c8667. lastMeet has just one unconditioned state T and
  // no earlier finals. With only L => T, both constants singletons,
  // a step at T returns to T and can repeat. Exactly T outside L is
  // final in every model (t02, t06, t423 W1), even when an unread
  // membership leaves their overlap undecided. No split fact is assumed.
  rule frameRule(Cx, S:KoreSort, T:KorePattern,
                 `kore'App`(F:KoreSymbolId, .KoreSorts, .KorePatterns),
                 `kore'App`(G:KoreSymbolId, .KoreSorts, .KorePatterns), .List, _)
    => singleFinalEnd(condAnd(noKey, S, ListItem(T) ListItem(\not { S } ( `kore'App`(F, .KoreSorts, .KorePatterns) ))))
    requires T ==K `kore'App`(G, .KoreSorts, .KorePatterns)
       andBool oneValueWhy(cxFa(Cx), F) ==K noWhy andBool oneValueWhy(cxFa(Cx), G) ==K noWhy
  rule frameRule(Cx, S:KoreSort, T:KorePattern, L:KorePattern,
                 `kore'App`(E:KoreSymbolId, .KoreSorts, `kore'Patterns`(`kore'ElemVar`(N:KoreId, B:KoreSort), .KorePatterns)), Rs, A:Answer)
    => frameEnds(Cx, S, T, L, `kore'App`(E, .KoreSorts, `kore'Patterns`(`kore'ElemVar`(N, B), .KorePatterns)),
                 `kore'ElemVar`(N, B), Rs, match(cxFa(Cx), L, T), A)
    requires domainSort(cxAt(Cx), B, "LIST.List") andBool oneValueWhy(cxFa(Cx), E) ==K noWhy
       andBool lhsApart(Cx, L, E) andBool `kore'ElemVar`(N, B) in termVars(L, .List)
  rule frameRule(_, _, _, _, _, _, A:Answer) => stopEnd(A) [owise]
  // e(F) is final for each F. Only F occurs in the state, so the
  // other variables are bound inside the ceil (ENDFIX2).
  rule frameEnds(_, S:KoreSort, T:KorePattern, L:KorePattern, R:KorePattern, V:KorePattern, .List, matched(_), _)
    => singleFinalEnd(condAlpha(.Set, condBind(S, ListItem(V), condAnd(noKey, S, ListItem(R)
        ListItem(\ceil { S , S } ( condBind(S, otherVars(termVars(L, .List), V), condAnd(noKey, S, ListItem(L) ListItem(T))) ))))))
  rule singleFinalEnd(P:KorePattern) => finalsEnd(SetItem(P), ListItem(P))
  rule otherVars(.List, _) => .List
  rule otherVars(ListItem(X) Xs, V:KorePattern) => #if X ==K V #then .List #else ListItem(X) #fi otherVars(Xs, V)
  // t34 (2)(b). When another rule takes all nonempty lists to d, one
  // concrete nonempty witness proves d reached. The empty frame alone
  // remains, under the ordinary W2 condition. Check both terminal heads.
  rule frameEnds(Cx, S:KoreSort, T:KorePattern, L:KorePattern, R:KorePattern, `kore'ElemVar`(N:KoreId, B:KoreSort),
                 ListItem(rl(_, M:KorePattern, D:KorePattern)), matched(Th), A:Answer)
    => emptyFrame(Cx, S, T, L, R, `kore'ElemVar`(N, B), D, listSym(Cx, B, roleUnit), A)
    requires match(cxFa(Cx), M, T) ==K apart andBool nonemptyLists(Cx, R, M)
       andBool `kore'ElemVar`(N, B) in_keys(Th) andBool frameHit(match(cxFa(Cx), M, subst(Th, R)))
       andBool startConstants(cxFa(Cx), `kore'Patterns`(D, .KorePatterns))
       andBool match(cxFa(Cx), L, D) ==K apart andBool match(cxFa(Cx), M, D) ==K apart
  rule frameEnds(_, _, _, _, _, _, _, _, A:Answer) => stopEnd(A) [owise]
  rule frameHit(matched(_)) => true
  rule frameHit(_) => false [owise]
  rule nonemptyLists(Cx, `kore'App`(E:KoreSymbolId, .KoreSorts, `kore'Patterns`(`kore'ElemVar`(_:KoreId, B:KoreSort), .KorePatterns)),
       `kore'App`(E, .KoreSorts, `kore'Patterns`(`kore'App`(C:KoreSymbolId, .KoreSorts,
         `kore'Patterns`(`kore'App`(H:KoreSymbolId, .KoreSorts, `kore'Patterns`(`kore'ElemVar`(_:KoreId, K:KoreSort), .KorePatterns)),
         `kore'Patterns`(`kore'ElemVar`(_:KoreId, B), .KorePatterns))), .KorePatterns)))
    => oneWayWhy(cxFa(Cx), E) ==K noWhy andBool B =/=K K
       andBool listSym(Cx, B, roleElem) ==K elemIs(H) andBool listSym(Cx, B, roleConcat) ==K elemIs(C)
  rule nonemptyLists(_, _, _) => false [owise]
  rule emptyFrame(Cx, S:KoreSort, T:KorePattern, L:KorePattern, R:KorePattern, V:KorePattern, D:KorePattern, elemIs(U:KoreSymbolId), _)
    => framePair(D, condAlpha(.Set, condAnd(noKey, S,
          ListItem(subst(V |-> `kore'App`(U, .KoreSorts, .KorePatterns), R))
          ListItem(canonPred(cxSy(Cx), cxAt(Cx), condMeet(S, subst(V |-> `kore'App`(U, .KoreSorts, .KorePatterns), L), T))))))
  rule emptyFrame(_, _, _, _, _, _, _, _, A:Answer) => stopEnd(A) [owise]
  rule framePair(D:KorePattern, P:KorePattern) => finalsEnd(SetItem(D) |Set SetItem(P), ListItem(D) ListItem(P))
  // t841 (4),(8): no convention picks one of several injection symbols.
  // For a sole ground rewrite L => R with one final result, t423's
  // two branches follow directly, even when the injected state has no
  // monomorphic head (use R's sort), or a held key may denote nothing.
  // Every element of T outside L is final. The meet contributes exactly
  // R if nonempty. No definedness of T or one-way fact is assumed.
  // Use only the bare ground state and the ungated rule with a proved
  // singleton result apart from L. Leave general search to the split above.
  rule injEnd(noSplit, unsupported(W), Cx, ListItem(rl(_, L:KorePattern, R:KorePattern)), Sg, T:KorePattern)
    => injEndAt(stateSort(cxSy(Cx), R), L, R)
    requires (W ==String ticketUnstated() orBool W ==String ticketInj() orBool unsupported(W) ==K silentAnswer())
     andThenBool (notBool pCond in_keys(Sg) andBool injSymIn(cxAt(Cx), symIds(cxAt(Cx))) ==K severalSyms)
     andThenBool (L ==K lhsTerm(L) andBool lhsReq(L) ==K noReq andBool appTerm(L, true)
                  andBool freeVars(L, .Set) ==K .Set andBool freeVars(T, .Set) ==K .Set andBool fcPlain(cxFa(Cx), R))
     andThenBool (valuesIn(cxFa(Cx), R) ==K noWhy andBool someIn(cxFa(Cx), R) ==K noWhy andBool match(cxFa(Cx), L, R) ==K apart)
  rule injEnd(D, _, _, _, _, _) => D [owise]
  rule injEndAt(condSortOf(S:KoreSort), L:KorePattern, R:KorePattern) => injFinals(S, L, R)
  rule injEndAt(_, _, _) => noSplit [owise]
  rule <k> undecidedAt(injFinals(S:KoreSort, L:KorePattern, R:KorePattern), A:Answer, Cx, Rs, Sg, T:KorePattern, Q, Seen, Fs, FL)
        => explore(Cx, Rs, Sg, ListItem(condCut(noConds, S, L, T, A)) ListItem(condUnder(noConds, S, condMeet(S, L, T), R, A)) Q, Seen, Fs, FL) ... </k>
       <searchFronted> _ => frontKeys(Sg, ListItem(condCut(noConds, S, L, T, A)) ListItem(condUnder(noConds, S, condMeet(S, L, T), R, A))) </searchFronted>
  rule [t423-condnf-split]: <k> undecidedAt(split(L:KorePattern, S:KoreSort, A:Answer), _, Cx, Rs, Sg, T:KorePattern, Q, Seen, Fs, FL)
        => explore(Cx, Rs, Sg, unseen(ListItem(condCut(condsOf(Sg), S, L, T, A)) ListItem(condTake(condsOf(Sg), S, L, T, A)), condSeen(Sg, Seen, condQueue(S, A, Q))) condQueue(S, A, Q),
                   condSeen(Sg, Seen, condQueue(S, A, Q)) |Set listSet(ListItem(condCut(condsOf(Sg), S, L, T, A)) ListItem(condTake(condsOf(Sg), S, L, T, A))), Fs, FL) ... </k>
       <searchFronted> _ => frontKeys(Sg, ListItem(condCut(condsOf(Sg), S, L, T, A)) ListItem(condTake(condsOf(Sg), S, L, T, A))) </searchFronted>
  rule condCut(conds(_, Ps, Ns, _), S:KoreSort, L:KorePattern, T:KorePattern, A:Answer) => cst(T, conds(S, Ps, Ns ListItem(L), A))
  rule condCut(_, S:KoreSort, L:KorePattern, T:KorePattern, A:Answer) => cst(T, conds(S, .List, ListItem(L), A)) [owise]
  rule condTake(conds(_, Ps, Ns, B:Answer), S:KoreSort, L:KorePattern, T:KorePattern, _) => cst(T, conds(S, condAdd(condMeet(S, L, T), Ps), Ns, B))
  rule condTake(_, S:KoreSort, L:KorePattern, T:KorePattern, A:Answer) => cst(T, conds(S, ListItem(condMeet(S, L, T)), .List, A)) [owise]
  // W3: T under \not{S}(P), where the requires does not hold, and T under P, where it does.
  rule [t14-condreq-split]: <k> undecidedAt(splitReq(P:KorePattern, S:KoreSort, A:Answer), _, Cx, Rs, Sg, T:KorePattern, Q, Seen, Fs, FL)
        => explore(Cx, Rs, Sg, unseen(ListItem(condUnder(condsOf(Sg), S, \not { S } ( P ), T, A)) ListItem(condUnder(condsOf(Sg), S, P, T, A)), condSeen(Sg, Seen, condQueue(S, A, Q))) condQueue(S, A, Q),
                   condSeen(Sg, Seen, condQueue(S, A, Q)) |Set listSet(ListItem(condUnder(condsOf(Sg), S, \not { S } ( P ), T, A)) ListItem(condUnder(condsOf(Sg), S, P, T, A))), Fs, FL) ... </k>
       <searchFronted> _ => frontKeys(Sg, ListItem(condUnder(condsOf(Sg), S, \not { S } ( P ), T, A)) ListItem(condUnder(condsOf(Sg), S, P, T, A))) </searchFronted>
  rule condUnder(conds(_, Ps, Ns, B:Answer), S:KoreSort, P:KorePattern, T:KorePattern, _) => cst(T, conds(S, condAdd(P, Ps), Ns, B))
  rule condUnder(_, S:KoreSort, P:KorePattern, T:KorePattern, A:Answer) => cst(T, conds(S, ListItem(P), .List, A)) [owise]

  // An equation's premise the theory leaves undecided (rule [t423-eq-premise-split]; lane EQSILENT2,
  // native/controls/c2200-fnargs-string-total, c27-and-silent-first, c28-and-total-first). A step
  // whose right side applies a function symbol f at arguments Vs, where an equation e of f has its
  // argument patterns and its premise's \in conjuncts decided matched at Vs (valuation Th), and its
  // premise's other conjuncts are equalities each of which rests on an unnamed value
  // (silentAnswer: kk:t14-total-no-equation's one value, kk:t465-total-with-function's, a value no
  // sentence names): e states f(Vs)'s value exactly where its premise holds (kk:t11-eq-applies),
  // and the premise instantiated by Th, P (the conjunction of those equalities: \in is the match,
  // decided, and \top holds), is a predicate, in each model holding or not, whichever elements the
  // unnamed values are. So the end is conditioned on P (kk:t423-unstated-fact-conditional-end (5):
  // the condition is the fact the step needs, a pattern of the text's symbols; ../SCHEMA.md 2.3,
  // W3, "the axiom's own predicate, instantiated"): the run goes on from the state T twice, under P
  // and under \not{S}(P), both carried to every successor, as at a rule's requires
  // ([t14-condreq-split]). Under P, each equality is one of the state's predicates and the premise
  // is read as holding at Th; under \not{S}(P), as failing (eqPremBy, the equation judge's reader,
  // section 7), and f(Vs)'s value is then what the other equations, or none (kk:t13-fn-no-equation),
  // give. P's equalities are written at the end's sort S, each with its sides in SCHEMA 2.3's order
  // (E1, reqInst), the several of P added one by one (CONDNF flattens P's \and into the final) and
  // its \not over their \and in SCHEMA 2.3's order (condAnd): one spelling, condPremAt, for writer
  // and reader, so the written order of the conjuncts does not reach the end (c27 and c28 have one
  // end). Where the probe finds no such premise (another answer, or the premise known already),
  // silentAnswer stands. The two branches are queued as [t14-condreq-split]'s, \not{S}(P) first:
  // under \not{S}(P), f(Vs) is t13's residual and a fork marks it (pResid, section 8), but that mark
  // is its branch's alone (branchSg, [presid-branch-scope]), so the branch under P reads f(Vs) by e
  // whichever runs first (PRESID; EQSILENT3 had queued P first because the mark then outlived its
  // branch, writing k(a) cut by d under P at c27).
  rule eqCondOf(Cx, Sg, St:KorePattern, stepStop(evCondOn(Ls))) => eqCondBy(stateSort(cxSy(Cx), St), condsOf(Sg), St, Ls)
  rule eqCondOf(_, _, _, _) => noSplit [owise]
  rule eqCondBy(condSortOf(S:KoreSort), C, St:KorePattern, Ls) => splitEq(condPremAt(S, Ls), S)
    requires Ls =/=K .List andBool freeVars(St, .Set) ==K .Set andBool notBool premHoldsIn(C, condPremAt(S, Ls))
     andBool notBool premFailsIn(C, S, condPremAt(S, Ls))
  rule eqCondBy(_, _, _, _) => noSplit [owise]
  // Avoid a product of premise splits at a final constructor. The only
  // rule has the current singleton as its entire left side. Its right
  // side has one value (see boolCovered), apart from that left side.
  // Thus the application itself is the sole successor and is final in
  // every model (t02, t06). No branch assumption may escape its scope.
  rule productEnd(splitEq(_, _), Cx, ListItem(rl(_, L:KorePattern, R:KorePattern)), Sg, `kore'App`(G:KoreSymbolId, .KoreSorts, .KorePatterns))
    => productFinal(R)
    requires (L ==K `kore'App`(G, .KoreSorts, .KorePatterns) andBool notBool pCond in_keys(Sg))
     andThenBool (ctorSym(cxSy(Cx), cxAt(Cx), G) andBool oneValueWhy(cxFa(Cx), G) ==K noWhy)
     andThenBool boolProduct(Cx, G, R)
  rule productEnd(D, _, _, _, _) => D [owise]
  rule <k> eqCondAt(productFinal(R:KorePattern), Cx, Rs, Sg, _, Q, Seen, Fs, FL)
        => explore(Cx, Rs, Sg, Q, Seen, Fs |Set SetItem(R), FL ListItem(R)) ... </k>
  rule boolProduct(Cx, G:KoreSymbolId, `kore'App`(C:KoreSymbolId, .KoreSorts, `kore'Patterns`(U:KorePattern, `kore'Patterns`(V:KorePattern, .KorePatterns))))
    => G =/=K C andBool ctorSym(cxSy(Cx), cxAt(Cx), C)
       andBool oneValueWhy(cxFa(Cx), C) ==K noWhy andBool apartWhy(cxFa(Cx), G, C) ==K noWhy
       andBool boolCovered(Cx, U) andBool boolCovered(Cx, V)
  rule boolProduct(_, _, _) => false [owise]
  // t11 and t465. Instantiate both variable equations at the actual
  // singleton argument. Opposite literals at the SAME total Boolean
  // application exhaust BOOL.Bool (t405). Each result is one literal.
  // With no siblings or ranks neither branch can be preempted.
  rule boolCovered(Cx, `kore'App`(F:KoreSymbolId, .KoreSorts, `kore'Patterns`(\dv { S:KoreSort } ( D:KoreString ), .KorePatterns)))
    => fnSym(cxSy(Cx), cxAt(Cx), F) andBool dvOneLit(litOf(cxAt(Cx), S, D))
       andBool boolEquations(Cx, \dv { S } ( D ), cxEqs(Cx, F))
  rule boolCovered(_, _) => false [owise]
  rule boolEquations(Cx, V:KorePattern,
      ListItem(eqn(_, F:KoreSymbolId, `kore'Patterns`(`kore'ElemVar`(X:KoreId, S:KoreSort), .KorePatterns), P:KorePattern, \dv { D:KoreSort } ( A:KoreString ), As1:List))
      ListItem(eqn(_, F, `kore'Patterns`(`kore'ElemVar`(Y:KoreId, S), .KorePatterns), Q:KorePattern, \dv { D } ( B:KoreString ), As2:List)))
    => plainSen(As1) andBool plainSen(As2)   // no mark on either (A2RR-02)
       andBool dvOneLit(litOf(cxAt(Cx), D, A)) andBool dvOneLit(litOf(cxAt(Cx), D, B))
       andBool exhaustiveTests(Cx, boolTest(cxAt(Cx), `kore'ElemVar`(X, S) |-> V, P), boolTest(cxAt(Cx), `kore'ElemVar`(Y, S) |-> V, Q))
  rule boolEquations(_, _, _) => false [owise]
  rule boolTest(At, Th, \equals { B:KoreSort , _:KoreSort } ( P:KoreApp , \dv { B } ( L:KoreString ) ))
    => tested(subst(Th, P), litOf(At, B, L))
  rule boolTest(At, Th, \equals { B:KoreSort , _:KoreSort } ( \dv { B } ( L:KoreString ) , P:KoreApp ))
    => tested(subst(Th, P), litOf(At, B, L))
  rule boolTest(_, _, _) => noTest [owise]
  rule exhaustiveTests(Cx, tested(`kore'App`(G:KoreSymbolId, .KoreSorts, Ps:KorePatterns), dvLitBool(A:Bool)),
                            tested(`kore'App`(G, .KoreSorts, Qs:KorePatterns), dvLitBool(B:Bool)))
    => (A =/=Bool B) andBool literalArgs(cxAt(Cx), Ps) andBool literalArgs(cxAt(Cx), Qs)   // bracketed: BOOL's =/=Bool is below andBool
       andBool sameReadArgs(cxAt(Cx), Ps, Qs) andBool totalFunction(cxSy(Cx), cxAt(Cx), G)
       andBool hookOf(cxAt(Cx), G) ==String "" andBool cxEqs(Cx, G) ==K .List andBool cxEqualities(Cx, G) ==K .List
  rule exhaustiveTests(_, _, _) => false [owise]
  rule literalArgs(_, .KorePatterns) => true
  rule literalArgs(At, `kore'Patterns`(\dv { S:KoreSort } ( L:KoreString ), Ps:KorePatterns))
    => dvOneLit(litOf(At, S, L)) andBool literalArgs(At, Ps)
  rule literalArgs(_, _) => false [owise]
  rule [t423-eq-premise-split]: <k> eqCondAt(splitEq(Ps, S:KoreSort), Cx, Rs, Sg, T:KorePattern, Q, Seen, Fs, FL)
        => explore(Cx, Rs, Sg, unseen(ListItem(condUnder(condsOf(Sg), S, \not { S } ( condAnd(noKey, S, Ps) ), T, silentAnswer()))
                                      ListItem(condUnderAll(condsOf(Sg), S, Ps, T, silentAnswer())), condSeen(Sg, Seen, condQueue(S, silentAnswer(), Q))) condQueue(S, silentAnswer(), Q),
                   condSeen(Sg, Seen, condQueue(S, silentAnswer(), Q)) |Set listSet(ListItem(condUnder(condsOf(Sg), S, \not { S } ( condAnd(noKey, S, Ps) ), T, silentAnswer()))
                     ListItem(condUnderAll(condsOf(Sg), S, Ps, T, silentAnswer()))), Fs, FL) ... </k>
       <searchFronted> _ => frontKeys(Sg, ListItem(condUnder(condsOf(Sg), S, \not { S } ( condAnd(noKey, S, Ps) ), T, silentAnswer())) ListItem(condUnderAll(condsOf(Sg), S, Ps, T, silentAnswer()))) </searchFronted>
  rule <k> eqCondAt(noSplit, _, _, _, _, _, _, _, _) => ended(endOfEv(evStop(silentAnswer()))) ... </k>
  rule condUnderAll(conds(_, Ps0, Ns, B:Answer), S:KoreSort, Ps, T:KorePattern, _) => cst(T, conds(S, condAddAll(Ps, Ps0), Ns, B))
  rule condUnderAll(_, S:KoreSort, Ps, T:KorePattern, A:Answer) => cst(T, conds(S, condAddAll(Ps, .List), .List, A)) [owise]
  rule condAddAll(.List, Ps0) => Ps0
  rule condAddAll(ListItem(P:KorePattern) Ps, Ps0) => condAddAll(Ps, condAdd(P, Ps0))
  rule condAddAll(ListItem(_) Ps, Ps0) => condAddAll(Ps, Ps0) [owise]
  // An equality instantiated (reqInst's reqEq) at the end's sort S.
  rule condPremAt(_, .List) => .List
  rule condPremAt(S:KoreSort, ListItem(reqEq(_, \equals { S1:KoreSort , _:KoreSort } ( X:KorePattern , Y:KorePattern ))) Ls)
    => ListItem(\equals { S1 , S } ( X , Y )) condPremAt(S, Ls)
  rule condPremAt(S:KoreSort, ListItem(_) Ls) => condPremAt(S, Ls) [owise]
  rule premHoldsIn(conds(_, Ps, _, _), Es) => Es =/=K .List andBool listHasAll(Ps, Es)
  rule premHoldsIn(_, _) => false [owise]
  rule premFailsIn(conds(_, Ps, _, _), S:KoreSort, Es) => Es =/=K .List andBool listHas(Ps, \not { S } ( condAnd(noKey, S, Es) ))
  rule premFailsIn(_, _, _) => false [owise]
  rule listHasAll(_, .List) => true
  rule listHasAll(Ps, ListItem(E) Es) => listHas(Ps, E) andBool listHasAll(Ps, Es)
  rule listHasAll(_, _) => false [owise]

  // A right side whose value rests on a residual of unknown definedness, under
  // kk:t03-applied-rule-blocks's undefined-rhs-does-not-block (rule [t03-rhs-undefined-split]; lane
  // EQSILENT3, native/controls/c741-resid-dropped-by-step, c742, c790, c791 and c794, each one's
  // kore-k.t03-applied-rule-blocks.undefined-rhs-does-not-block.toml). Take go => c(R), R a
  // residual of unknown definedness ([t13-rest], kk:t13-fn-no-equation's rest; a hook's rest), in
  // each model one element or none. Where R has a value the right side denotes the one successor
  // U (a symbol application is the empty set only where an argument is), so go's rule applies and
  // go steps to U; where R has none the right side denotes nothing, and under this reading the rule
  // has been tried and failed: the rules of go's next number are tried, go final where none applies
  // (stepAt's stepEmpty). \ceil(R) is a predicate of the text's symbols, holding or not in each
  // model (kk:t423-unstated-fact-conditional-end (5)), so the end is conditioned on it: the run goes
  // on from U under \ceil(R) (with the state's own conditions and carried cuts, condCarry), queued
  // at the back like any successor, one level deeper than go (section 5, "Levels"; review r15
  // pre-bound3, PB3-03: at the front it started go's next level while go's own was queued), and from
  // go itself under \not{S}(\ceil(R)), at the rules of the numbers after the one that stepped
  // (dropAt), exactly as at stepEmpty. Several such residuals: their \ceil's (dropCeils, one
  // spelling) under the successor, and the \not of their \and (condAnd) under go, the right side
  // denoting nothing where any one has none. The residuals read are those the successor's value
  // rests on and go does not hold: the residuals a hook or KEQUAL.ite dropped (markDs, the marked
  // evaluation of markStepAt) and those the successor holds (unknownResids); one go holds is go's
  // own (go denotes nothing where it does, nothing turns on it), and one whose \ceil the state's
  // predicates hold is decided there (ceilHeld). Three-way on the predicates, as eqCondBy: where the
  // \not of their \and is held already go goes to its next number (rhsNot); else the split. The
  // successor's own step reads each \ceil as its residual's definedness (stepValuesIn's
  // second rule). Only a step with one successor is split: with several, another rule of the number
  // may apply where R has none, and silentAnswer stands. The successor must pass every other
  // check of a step once the residuals are read as defined (stepValuesWhy at the conditions it gets),
  // and its condition's sorts must be known (residSortedAll, condSortKnown). Where the successor
  // holds R, the \ceil is absorbed at its final (condAbsorbed: c742, c791); where it does not, it
  // stays (c741, c790, c794).
  rule rhsSplitOf(Cx, Sg, T:KorePattern, ListItem(U:KorePattern))
    => rhsSplitAt(stateSort(cxSy(Cx), T), Cx, Sg, T, U, rhsNew(cxAt(Cx), condsOf(Sg), T, markDs(U) unknownResids(Sg, unmark(U)), .List))
    requires (Sg[pBlocks] orDefault blocksDefault()) ==K false andBool freeVars(T, .Set) ==K .Set
  rule rhsSplitOf(_, _, _, _) => noRhsSplit [owise]
  rule rhsSplitAt(condSortOf(S:KoreSort), Cx, Sg, T:KorePattern, U:KorePattern, Ds)
    => rhsSplitBy(condsOf(Sg), S, unmark(U), dropCeils(cxSy(Cx), S, Ds, .List))
    requires Ds =/=K .List andBool residSortedAll(cxSy(Cx), Ds)
     andBool stepValuesWhy(cxFa(Cx), Sg [ pCond <- condsWith(condCarry(condsOf(Sg), T), S, dropCeils(cxSy(Cx), S, Ds, .List)) ], ListItem(T) ListItem(unmark(U))) ==K noWhy
  rule rhsSplitAt(_, _, _, _, _, _) => noRhsSplit [owise]
  rule rhsSplitBy(C, S:KoreSort, _, Cs) => rhsNot requires premFailsIn(C, S, Cs)
  rule rhsSplitBy(_, S:KoreSort, U:KorePattern, Cs) => rhsSplit(Cs, U, S) [owise]
  rule rhsNew(_, _, _, .List, A) => A
  rule rhsNew(At, C, T:KorePattern, ListItem(R:KorePattern) Ds, A)
    => rhsNew(At, C, T, Ds, #if heldIn(At, R, T) orElseBool ceilHeld(At, C, R) orElseBool readMember(At, R, A) #then A #else A ListItem(R) #fi)
  rule rhsNew(At, C, T:KorePattern, ListItem(_) Ds, A) => rhsNew(At, C, T, Ds, A) [owise]
  rule condsWith(conds(S0:KoreSort, Ps0, Ns, B:Answer), _, Ps) => conds(S0, condAddAll(Ps, Ps0), Ns, B)
  rule condsWith(_, S:KoreSort, Ps) => conds(S, condAddAll(Ps, .List), .List, silentAnswer()) [owise]
  rule ceilHeld(At, conds(_, Ps, _, _), R:KorePattern) => ceilIn(At, Ps, R)
  rule ceilHeld(_, _, _) => false [owise]
  rule ceilIn(_, .List, _) => false
  rule ceilIn(At, ListItem(\ceil { _:KoreSort , _:KoreSort } ( P:KorePattern )) Ps, R:KorePattern) => sameReadTerm(At, P, R) orElseBool ceilIn(At, Ps, R)
  rule ceilIn(At, ListItem(_) Ps, R:KorePattern) => ceilIn(At, Ps, R) [owise]
  rule [t03-rhs-undefined-split]: <k> rhsUndefAt(rhsSplit(Cs, U:KorePattern, S:KoreSort), Cx, Rs, Sg, T:KorePattern, Res, I, Q, Seen, Fs, FL)
        => judging(Cx, Rs, Sg [ pCond <- condsWith(condsOf(Sg), S, ListItem(\not { S } ( condAnd(noKey, S, Cs) ))) ], T,
                   judgeReqs(Cx, Sg [ pCond <- condsWith(condsOf(Sg), S, ListItem(\not { S } ( condAnd(noKey, S, Cs) ))) ], dropAt(Res, I)),
                   condQueue(S, silentAnswer(), Q) unseen(ListItem(condUnderAll(condCarry(condsOf(Sg), T), S, Cs, U, silentAnswer())), condSeen(Sg, Seen, condQueue(S, silentAnswer(), Q))),
                   condSeen(Sg, Seen, condQueue(S, silentAnswer(), Q)) |Set SetItem(condUnderAll(condCarry(condsOf(Sg), T), S, Cs, U, silentAnswer())), Fs, FL) ... </k>
  rule <k> rhsUndefAt(rhsNot, Cx, Rs, Sg, T:KorePattern, Res, I, Q, Seen, Fs, FL)
        => judging(Cx, Rs, Sg, T, judgeReqs(Cx, Sg, dropAt(Res, I)), Q, Seen, Fs, FL) ... </k>
  rule <k> rhsUndefAt(noRhsSplit, _, _, _, _, _, _, _, _, _, _) => ended(endOfEv(evStop(silentAnswer()))) ... </k>   // not reached: both callers require a split
  rule condQueue(_, _, .List) => .List
  rule condQueue(S:KoreSort, A:Answer, ListItem(U:KorePattern) Q) => ListItem(cst(U, conds(S, .List, .List, A))) condQueue(S, A, Q)
  rule condQueue(S:KoreSort, A:Answer, ListItem(X) Q) => ListItem(X) condQueue(S, A, Q) [owise]
  // The states seen once a split is made: under conditions the search holds every state seen as a
  // state under conditions (cst), never a bare term beside one (k-rust-a8, 2026-11-30). Telling a
  // cst from a bare term would rest on two injections of different sorts being apart, which no
  // sentence of the text states and is no meaning of the search: a state is its term with its
  // conditions, and is seen once as such. Under conditions already (pCond held), every state seen
  // is a cst (the split's, and condSuccs's), and so is every state queued: Seen stays. At the first
  // split the terms seen are bare, reached under no condition; the queued ones are kept as the
  // states condQueue makes of them, the queue's own. A term seen and already explored is not kept:
  // listing a Set's members would need a rule matching the Set (section 5). Seen only spares a
  // state a second visit, so such a term reached again (as a state under no condition, the only
  // kind a queued state's successors are) is explored once more under no condition, which reaches
  // what it reached before: the finals are the same Set (done reads the Set, endAnswer).
  // The two cases are two rules with complementary requires, not an #if: the Set an #if does not
  // select would still owe its definedness (a Set is a concatenation, defined only where its items
  // are apart), so whether the states seen are defined would rest on whether the branch not taken
  // is evaluated, which is no meaning of the search (SHORTCIRC).
  rule condSeen(Sg, Seen, _) => Seen requires pCond in_keys(Sg)
  rule condSeen(Sg, _, Q) => listSet(Q) requires notBool pCond in_keys(Sg)

  // A fact asked from inside an evaluation (UNSTG4; kk:t423-unstated-fact-conditional-end (5),
  // (6)(ii)). Where a right side's value rests on whether two ground terms X and Y of one sort K
  // denote one element, each one element by the one-value facts (valuesIn), and the matcher leaves
  // that undecided on the apart fact of two heads no sentence states, the theory leaves it
  // undecided: in each model X and Y share their element or share none, so the predicate
  // P = \ceil{K, S}(\and{K}(X, Y)) holds or not, whichever element the state is (S the state's sort,
  // the predicate being at the end's sort as W3's is). Two readers ask it, the only places where
  // such a verdict decides a value rather than a match of a rule:
  //   - KEQUAL.eq and .ne (keqArgs, section 11, H3; kk:t32-keq-ite): true where the two arguments
  //     denote one element, false where they denote two;
  //   - a map's or set's concatenation (crossOne, section 12; kk:t36-map-concat,
  //     kk:t35-set-concat-overlap): no value where two keys (items) are one, the union where they
  //     are two.
  // The pair asked is the smallest one the verdict rests on (meetPairOf): below a head shared by
  // both terms at its sort arguments and one way (oneWayWhy), where every other argument pair
  // matches and exactly one is undecided, that one (where two or more are, each nameable, the two
  // whole terms: rule [t423-meet-pair-whole], UNSTG7); at two heads whose apart fact is the missing
  // one (apartAt), the two terms themselves. There, by the one-way and one-value facts, the two
  // terms are one element exactly where the pair is, so the predicate on the pair is the fact the
  // value needs, written as a pattern of the text's symbols (t423 (5)). Any other shape is no pair,
  // and the ticket stands.
  // The evaluation answers evNeeds(pMeet(K, X, Y), .List): a parameter the run cannot fork on (no
  // reading fixes it), which every combination of answers carries as it carries a fork (worseEv's
  // rank 7). At a step's right side the run splits the state T on P (rule [t423-meet-split]) as W3
  // splits on a requires: T under P and T under \not{S}(P), each predicate carried to every
  // successor ([t14-condreq-split]); the split's ground must be a fact the theory does not decide,
  // so the gates of [t423-condnf-var-split] apply to X and Y (splitRead: no hooked symbol's
  // unread fact; [t423-condnf-unread]: no unread sentence may bear on it), else the ticket. Under
  // each branch the state's predicates are facts of the evaluation (cxUnder: meetIs(M, B) for each
  // \ceil{K, S}(M) and \not{S}(\ceil{K, S}(M)) among them), which condMatch reads where the matcher
  // leaves exactly that pair undecided: matched where the predicate holds (X and Y one element, so
  // the two terms are one element), apart where its \not does. Elsewhere (the start, a requires) a
  // meet asked is the fact's ticket, as before (fork of pMeet).
  rule isMeetAsk(pMeet(_:KoreSort, _:KorePattern, _:KorePattern)) => true
  rule isMeetAsk(_) => false [owise]
  rule meetKey(K:KoreSort, X:KorePattern, Y:KorePattern) => condAnd(noKey, K, ListItem(X) ListItem(Y))
  // The pair a ground verdict rests on.
  rule [t423-meet-pair-below]: meetPairOf(Fa, `kore'App`(F:KoreSymbolId, Fs:KoreSorts, As:KorePatterns), `kore'App`(G:KoreSymbolId, Gs:KoreSorts, Bs:KorePatterns))
    => meetWhole(Fa, `kore'App`(F, Fs, As), `kore'App`(G, Gs, Bs), meetArgs(Fa, As, Bs, pairNone))
    requires F ==K G andBool Fs ==K Gs andBool oneWayWhy(Fa, F) ==K noWhy
  rule [t423-meet-pair-heads]: meetPairOf(facts(Fu, Di, In, At, Sy), `kore'App`(F:KoreSymbolId, Fs:KoreSorts, As:KorePatterns), `kore'App`(G:KoreSymbolId, Gs:KoreSorts, Bs:KorePatterns))
    => meetSorts(stateSort(Sy, `kore'App`(F, Fs, As)), stateSort(Sy, `kore'App`(G, Gs, Bs)), `kore'App`(F, Fs, As), `kore'App`(G, Gs, Bs))
    requires F =/=K G andBool apartAt(facts(Fu, Di, In, At, Sy), G, Gs, F, Fs) ==K why(unsupported(ticketUnstated()))
  rule meetPairOf(_, _, _) => noPair [owise]
  rule meetArgs(_, _, _, noPair) => noPair
  rule meetArgs(_, .KorePatterns, .KorePatterns, mpair(K:KoreSort, X:KorePattern, Y:KorePattern)) => mpair(K, X, Y)
  rule meetArgs(Fa, `kore'Patterns`(A:KorePattern, As:KorePatterns), `kore'Patterns`(B:KorePattern, Bs:KorePatterns), P)
    => meetArgBy(Fa, As, Bs, P, A, B, match(Fa, A, B))
    requires P =/=K noPair
  rule meetArgs(_, _, _, _) => noPair [owise]   // every pair matched (pairNone), or the arities differ
  rule meetArgBy(Fa, As, Bs, P, _, _, matched(_)) => meetArgs(Fa, As, Bs, P)
  rule meetArgBy(Fa, As, Bs, pairNone, A:KorePattern, B:KorePattern, undecided(unsupported(T:String))) => meetArgs(Fa, As, Bs, meetPairOf(Fa, A, B))
    requires T ==String ticketUnstated()
  // A second undecided pair below the shared head (UNSTG7). Below a one-way head F the two terms
  // F(A1, .., An) and F(B1, .., Bn) are one element exactly where every argument pair is (F one way:
  // the terms meet only in the F-term of the arguments' meets; each term and each argument one element
  // by the one-value facts, so F of the meets is the one element both denote), so where two pairs
  // are left undecided no single argument pair is the fact the value rests on: whichever were asked,
  // its predicate would hold in models where the other pair is apart, and there [t423-meet-held]
  // would match two terms that share no element. The two whole terms are: each is one element
  // (valuesIn, checked by the ask), so \ceil(\and(F(As), F(Bs))) holds exactly where they share it,
  // and it denotes the product of the pairs' conditions (each pair meets) in every model, the same
  // set as a split on each pair in turn (k-rust-a8's ruling of 2026-12-02, UNSTG4: several asks split
  // on the product of their conditions, no ticket; kk:t423-unstated-fact-conditional-end (5),
  // (6)(ii)). So such a pair is marked pairMany, and meetWhole names the two whole terms at the head
  // that saw it. Every undecided pair must itself be nameable (an mpair, as the first one is through
  // [t423-meet-pair-below]'s pairNone rule above), so the answer does not rest on the order the
  // arguments are listed in; another verdict, or an unnameable pair, is still no pair, and the
  // ticket stands. Scope, not meaning: meetSorts names a pair only at heads at no sort arguments
  // (stateSort), so a shared head at sort arguments keeps the ticket.
  rule [t423-meet-pair-whole]: meetArgBy(Fa, As, Bs, P:MeetPair, A:KorePattern, B:KorePattern, undecided(unsupported(T:String))) => meetArgs(Fa, As, Bs, pairMany)
    requires P =/=K pairNone andBool T ==String ticketUnstated() andBool isMpair(meetPairOf(Fa, A, B))
  rule meetArgBy(_, _, _, _, _, _, _) => noPair [owise]   // an unnameable second pair, or another verdict
  rule meetArgs(_, .KorePatterns, .KorePatterns, pairMany) => pairMany
  rule isMpair(mpair(_:KoreSort, _:KorePattern, _:KorePattern)) => true
  rule isMpair(_) => false [owise]
  rule meetWhole(facts(_, _, _, _, Sy), X:KorePattern, Y:KorePattern, pairMany) => meetSorts(stateSort(Sy, X), stateSort(Sy, Y), X, Y)
  rule meetWhole(_, _, _, P:MeetPair) => P [owise]
  rule meetSorts(condSortOf(K:KoreSort), condSortOf(K2:KoreSort), X:KorePattern, Y:KorePattern) => mpair(K, X, Y) requires K ==K K2
  rule meetSorts(_, _, _, _) => noPair [owise]
  // The matcher, reading the state's predicates (condMatch): only where it leaves the verdict to the
  // missing apart fact and the facts hold a meet.
  rule condMatch(Fa, A:KorePattern, B:KorePattern) => condMatchBy(Fa, A, B, match(Fa, A, B))
  rule condMatchBy(facts(Fu, Di, In, At, Sy), A:KorePattern, B:KorePattern, undecided(unsupported(T:String)))
    => meetRead(facts(Fu, Di, In, At, Sy), meetPairOf(facts(Fu, Di, In, At, Sy), A, B), undecided(unsupported(T)))
    requires T ==String ticketUnstated() andBool meetsHeld in Fu
  rule condMatchBy(_, _, _, M) => M [owise]
  rule [t423-meet-held]: meetRead(facts(Fu, _, _, _, _), mpair(K:KoreSort, X:KorePattern, Y:KorePattern), _) => matched(.Map)
    requires meetIs(meetKey(K, X, Y), true) in Fu andBool notBool meetIs(meetKey(K, X, Y), false) in Fu
  rule [t423-meet-cut]: meetRead(facts(Fu, _, _, _, _), mpair(K:KoreSort, X:KorePattern, Y:KorePattern), _) => apart
    requires meetIs(meetKey(K, X, Y), false) in Fu andBool notBool meetIs(meetKey(K, X, Y), true) in Fu
  rule meetRead(_, _, M) => M [owise]
  // The ask: two ground terms, each one element, whose verdict the facts leave to the missing apart
  // fact of a nameable pair.
  rule meetAskOf(Fa, A:KorePattern, B:KorePattern) => meetAskBy(Fa, meetPairOf(Fa, A, B))
    requires freeVars(A, .Set) ==K .Set andBool freeVars(B, .Set) ==K .Set
     andBool worse(valuesIn(Fa, A), valuesIn(Fa, B)) ==K noWhy
     andBool condMatch(Fa, A, B) ==K undecided(unsupported(ticketUnstated()))
  rule meetAskOf(_, _, _) => noAsk [owise]
  rule meetAskBy(Fa, mpair(K:KoreSort, X:KorePattern, Y:KorePattern)) => ask(pMeet(K, X, Y))
    requires worse(valuesIn(Fa, X), valuesIn(Fa, Y)) ==K noWhy
  rule meetAskBy(_, _) => noAsk [owise]
  // The state's predicates as facts of its step's evaluation.
  rule cxUnder(Cx, Sg) => cxUnderBy(Cx, meetFacts(condsOf(Sg)))
  rule cxUnderBy(ectx(facts(Fu, Di, In, At, Sy), M1, M2, S1, L1, L), Ms) => ectx(facts(Fu |Set Ms |Set SetItem(meetsHeld), Di, In, At, Sy), M1, M2, S1, L1, L)
    requires Ms =/=K .Set
  rule cxUnderBy(Cx, _) => Cx [owise]
  rule meetFacts(conds(_, Ps, _, _)) => meetFactsIn(Ps)
  rule meetFacts(_) => .Set [owise]
  rule meetFactsIn(.List) => .Set
  rule meetFactsIn(ListItem(\ceil { _:KoreSort , _:KoreSort } ( \and { K:KoreSort } ( Ps:KorePatterns ) )) L) => SetItem(meetIs(\and { K } ( Ps ), true)) |Set meetFactsIn(L)
  rule meetFactsIn(ListItem(\not { _:KoreSort } ( \ceil { _:KoreSort , _:KoreSort } ( \and { K:KoreSort } ( Ps:KorePatterns ) ) )) L) => SetItem(meetIs(\and { K } ( Ps ), false)) |Set meetFactsIn(L)
  rule meetFactsIn(ListItem(_) L) => meetFactsIn(L) [owise]
  // The split: W3's, on P at the end's sort, where the state is ground, the gates pass, and neither P
  // nor its \not is a predicate of the state already; else the fact's ticket ([t423-condnf-ticket]).
  // The gates are the split gate's own (gatePass: the unread sentences, then the ground congruence
  // closure where they bear; UNSTG1/UNSTG2), as at [t423-condnf-var-split] (COLAND3).
  rule meetSplit(Cx, Sg, K:KoreSort, X:KorePattern, Y:KorePattern, T:KorePattern, condSortOf(S:KoreSort))
    => splitReq(\ceil { K , S } ( meetKey(K, X, Y) ), S, unsupported(ticketUnstated()))
    requires (freeVars(T, .Set) ==K .Set
              andBool notBool condReqKnown(condsOf(Sg), S, \ceil { K , S } ( meetKey(K, X, Y) )))
     andThenBool splitRead(Cx, X, Y)
     andThenBool gatePass(Cx, X, Y)
  rule meetSplit(_, _, _, _, _, _, _) => noSplit [owise]

  // W2's predicate, the start meets L: \ceil{S, S}(\and{S}(L, T)), the \and's operands in order.
  rule condMeet(S:KoreSort, L:KorePattern, T:KorePattern) => \ceil { S , S } ( condAnd(noKey, S, ListItem(condBound(S, L)) ListItem(T)) )
  // A left side as the conditions write it ([t423-condnf-bound], ../SCHEMA.md 2.3, W1: "L with its
  // variables bound by \exists inside the \not where it has any"): L itself where it is ground,
  // else \exists{S}(X1, .. \exists{S}(Xn, L)), X1 .. Xn its variables in order of first occurrence
  // (termVars), the first outermost, S the state's sort. Bound, L denotes the union of its
  // instances, so W1's \not{S} of it cuts every instance out of the state, and W2's \ceil of its
  // meet with the state holds exactly where the state is some instance; free, the condition would
  // depend on a valuation of L's variables, where an end states one set in each model
  // (kk:t423-unstated-fact-conditional-end (5): the condition is the fact the step needs, written
  // as a pattern of the text's symbols). SCHEMA 2.3 names the binder, not the order of several; the
  // order of first occurrence is this writer's spelling (CONDEND2).
  rule [t423-condnf-bound]: condBound(S:KoreSort, L:KorePattern) => condBind(S, termVars(L, .List), L)
  rule condBind(_, .List, L:KorePattern) => L
  rule condBind(S:KoreSort, ListItem(`kore'ElemVar`(X:KoreId, V:KoreSort)) Xs, L:KorePattern) => \exists { S } ( `kore'ElemVar`(X, V) , condBind(S, Xs, L) )
  rule condBind(S:KoreSort, ListItem(_) Xs, L:KorePattern) => condBind(S, Xs, L) [owise]
  // The element variables of a term, each once, in order of first occurrence, through applications
  // only (a variable under another construct is not collected, and condTaken then refuses L).
  rule termVars(`kore'ElemVar`(X:KoreId, V:KoreSort), Vs) => Vs requires listHas(Vs, `kore'ElemVar`(X, V))
  rule termVars(`kore'ElemVar`(X:KoreId, V:KoreSort), Vs) => Vs ListItem(`kore'ElemVar`(X, V)) requires notBool listHas(Vs, `kore'ElemVar`(X, V))
  rule termVars(`kore'App`(_:KoreSymbolId, _:KoreSorts, Ps:KorePatterns), Vs) => termVarsAll(Ps, Vs)
  rule termVars(_, Vs) => Vs [owise]
  rule termVarsAll(.KorePatterns, Vs) => Vs
  rule termVarsAll(`kore'Patterns`(P:KorePattern, Ps:KorePatterns), Vs) => termVarsAll(Ps, termVars(P, Vs))
  // A4, A5 and A6: the operands sorted by SCHEMA 2.3's order (a stable insertion sort, section 13),
  // each compared by its key K (ordKey, section 13), none repeated by construction, one alone
  // written as itself. An order the sort does not tell (two operands of a variant patFields has no
  // row for) keeps the written order.
  rule condAnd(K:OrdKey, S:KoreSort, Os) => condAndOf(S, opsSort(K, Os), Os)
  rule condAndOf(_, opsOk(ListItem(P:KorePattern)), _) => P
  rule condAndOf(S:KoreSort, opsOk(Os), _) => \and { S } ( condPats(Os) ) [owise]
  rule condAndOf(S:KoreSort, opsStop(_), Os) => \and { S } ( condPats(Os) )
  rule condPats(.List) => .KorePatterns
  rule condPats(ListItem(P:KorePattern) Os) => `kore'Patterns`(P, condPats(Os))
  rule condPats(ListItem(_) Os) => condPats(Os) [owise]
  // A predicate added once, in order (so that one state under one set of predicates is one item).
  rule condAdd(P:KorePattern, Ps) => Ps requires listHas(Ps, P)
  rule condAdd(P:KorePattern, Ps) => condAddBy(opsInsert(noKey, P, Ps), P, Ps) requires notBool listHas(Ps, P)
  rule condAddBy(opsOk(Os), _, _) => Os
  rule condAddBy(_, P:KorePattern, Ps) => Ps ListItem(P) [owise]
  rule condNots(_, .List) => .List
  rule condNots(S:KoreSort, ListItem(L:KorePattern) Ns) => ListItem(\not { S } ( condBound(S, L) )) condNots(S, Ns)
  rule condNots(S:KoreSort, ListItem(_) Ns) => condNots(S, Ns) [owise]

  // The final of a state under conditions ([t423-condnf-final]): the state in the canonical form
  // (section 13), cut by each left side it is cut by (W1), under its predicates (W2) less those it
  // absorbs (condAbsorbed) (condBody), its local variables renamed (condAlpha). Xs: the names of the
  // start's free variables.
  // The operands are sorted before the final's renaming, each compared by its own key, its bound
  // variables renamed on it alone and the start's free variables kept by name (keyFixing(Xs),
  // section 13), so the order reads no name a binder's writer chose (lane ORDERVAR). Sorting after
  // the renaming instead would not do: condAlpha numbers the binders in the order the operands
  // stand in, so the names would carry the written order into the sort; renaming last, as here,
  // numbers them in the sorted order, a function of the end alone.
  rule condFinal(Xs, Sy, At, C, T:KorePattern) => condAlpha(Xs, condBody(Xs, Sy, At, C, T))
  rule condBody(Xs, Sy, At, conds(S:KoreSort, Ps, Ns, _), T:KorePattern)
    => condAnd(keyFixing(Xs), S, ListItem(canonState(canonP(Sy, At, T), T)) canonPreds(Sy, At, condNots(S, Ns) condAbsorbed(At, T, Ps), .List))
  rule condBody(_, _, _, _, T:KorePattern) => T [owise]
  // The final's predicates in the canonical form too (N3S6). A predicate is written when the split is
  // made (condMeet, condNots), over the state and the left side as they stood then, and the state
  // may be spelled otherwise than its canonical form (the start's operands of a collection in their
  // written order); the final writes the state canonical (canonState), so a predicate over the same
  // state has to be written so too, or the end is no fixed point of CONDNF's normal form (../SCHEMA.md
  // 2.3): one set spelled two ways. Each application in a predicate is written as the state is
  // (canonState of canonP, which keeps the pattern where canonP stops), and each \and's operands are
  // sorted again (condAnd, noKey, as condMeet sorts them), under \ceil, \not and \exists; a predicate
  // the rewriting makes equal to one already written is written once (condAdd's rule). The sets the
  // patterns denote are unchanged: canonP rewrites only by the collection laws and the order of
  // operands of commutative symbols (section 13).
  rule canonPreds(_, _, .List, Acc) => Acc
  rule canonPreds(Sy, At, ListItem(P:KorePattern) Ps, Acc) => canonPredsBy(Sy, At, canonPred(Sy, At, P), Ps, Acc)
  rule canonPreds(Sy, At, ListItem(_) Ps, Acc) => canonPreds(Sy, At, Ps, Acc) [owise]
  rule canonPredsBy(Sy, At, P:KorePattern, Ps, Acc) => canonPreds(Sy, At, Ps, Acc) requires listHas(Acc, P)
  rule canonPredsBy(Sy, At, P:KorePattern, Ps, Acc) => canonPreds(Sy, At, Ps, Acc ListItem(P)) requires notBool listHas(Acc, P)
  rule canonPred(Sy, At, \ceil { S1:KoreSort , S2:KoreSort } ( Q:KorePattern )) => \ceil { S1 , S2 } ( canonPred(Sy, At, Q) )
  rule canonPred(Sy, At, \not { S:KoreSort } ( Q:KorePattern )) => \not { S } ( canonPred(Sy, At, Q) )
  rule canonPred(Sy, At, \exists { S:KoreSort } ( V:KoreElemVar , Q:KorePattern )) => \exists { S } ( V , canonPred(Sy, At, Q) )
  rule canonPred(Sy, At, \and { S:KoreSort } ( Qs:KorePatterns )) => condAnd(noKey, S, canonPredOps(Sy, At, Qs))
  rule canonPred(Sy, At, `kore'App`(F:KoreSymbolId, Ss:KoreSorts, Qs:KorePatterns)) => canonState(canonP(Sy, At, `kore'App`(F, Ss, Qs)), `kore'App`(F, Ss, Qs))
  rule canonPred(_, _, P:KorePattern) => P [owise]
  rule canonPredOps(_, _, .KorePatterns) => .List
  rule canonPredOps(Sy, At, `kore'Patterns`(Q:KorePattern, Qs:KorePatterns)) => ListItem(canonPred(Sy, At, Q)) canonPredOps(Sy, At, Qs)
  // Absorption (../SCHEMA.md 2.3, CONDNF, law 5): a predicate \ceil(R) that a dropped residual left
  // ([t13-rest-dropped]) is not written beside a state that holds R again under applications, where
  // the state already denotes nothing wherever R does; so the written final stays a fixed point of
  // the normal form. No other predicate is a \ceil of a term the state holds (W2's is of an \and).
  rule condAbsorbed(_, _, .List) => .List
  rule condAbsorbed(At, T:KorePattern, ListItem(\ceil { _:KoreSort , _:KoreSort } ( R:KorePattern )) Ps) => condAbsorbed(At, T, Ps)
    requires heldIn(At, R, T)
  rule condAbsorbed(At, T:KorePattern, ListItem(P) Ps) => ListItem(P) condAbsorbed(At, T, Ps) [owise]
  // The variables of a conditioned final, renamed where the renaming keeps what the end denotes
  // (k-rust-a8's ruling of 2026-11-30, NONGROUND/CONDALPHA). An end of a start with free variables
  // is read at each valuation of them (../SCHEMA.md 2.3, the finals row): a free variable of the
  // start is one variable across all of the end's finals, fixed by the one valuation of the start,
  // so renaming it in one final and not in another would change what the list denotes. A variable
  // local to one final, bound in it, may be renamed in that final alone: the renaming is
  // alpha-equivalence there. So only bound variables are renamed, and only inside their binders:
  //   - the binders' variables, each (name, sort) once, in order of first occurrence, the pattern
  //     walked in preorder and a binder before its body (alphaBound), take VarAlpha0, VarAlpha1, ..
  //     one number counted per new name; a number whose VarAlpha<n> is the name of a free variable
  //     of the start is passed over (alphaNames), so no new name is a start variable's;
  //   - a binder's new name is applied at the binder and in its body (alphaApply's scope, the
  //     second Map), never to a free occurrence outside it, so a free start variable that shares a
  //     name and sort with a binder of the final keeps its name.
  // A final has no other free variable: a variable a rule's right side introduces is bound within
  // its final, so a final's free variables are among the start's ([t423-condnf-final-unbound]
  // refuses one that is not). condBound's binders' bodies are left sides, which hold no start
  // variable, so no renamed binder captures one. A final of a ground start, every variable of which
  // condBound binds, is renamed as before the ruling; a final with no binder is left as it is.
  rule condAlpha(Xs, P:KorePattern) => alphaApply(alphaNames(alphaBound(P, .List), 0, .Map, Xs), .Map, P)
  rule alphaNames(.List, _, M, _) => M
  rule alphaNames(ListItem(`kore'ElemVar`(X:KoreId, V:KoreSort)) Vs, N:Int, M, Xs)
    => alphaNames(Vs, N +Int 1, M:Map [ `kore'ElemVar`(X, V) <-`kore'ElemVar`(koreIdOf("VarAlpha" +String Int2String(N)), V) ], Xs)
    requires notBool koreIdOf("VarAlpha" +String Int2String(N)) in Xs
  rule alphaNames(ListItem(`kore'ElemVar`(X:KoreId, V:KoreSort)) Vs, N:Int, M, Xs)
    => alphaNames(ListItem(`kore'ElemVar`(X, V)) Vs, N +Int 1, M, Xs)
    requires koreIdOf("VarAlpha" +String Int2String(N)) in Xs
  rule alphaNames(ListItem(_) Vs, N:Int, M, Xs) => alphaNames(Vs, N, M, Xs) [owise]
  // A binder's variable, collected at the binder; a free occurrence is not.
  rule alphaBound(`kore'App`(_:KoreSymbolId, _:KoreSorts, Ps:KorePatterns), Vs) => alphaBoundAll(Ps, Vs)
  rule alphaBound(\and { _:KoreSort } ( Ps:KorePatterns ), Vs) => alphaBoundAll(Ps, Vs)
  rule alphaBound(\not { _:KoreSort } ( P:KorePattern ), Vs) => alphaBound(P, Vs)
  rule alphaBound(\ceil { _:KoreSort , _:KoreSort } ( P:KorePattern ), Vs) => alphaBound(P, Vs)
  rule alphaBound(\equals { _:KoreSort , _:KoreSort } ( P:KorePattern , Q:KorePattern ), Vs) => alphaBound(Q, alphaBound(P, Vs))
  rule alphaBound(\exists { _:KoreSort } ( `kore'ElemVar`(X:KoreId, V:KoreSort) , P:KorePattern ), Vs) => alphaBound(P, Vs)
    requires listHas(Vs, `kore'ElemVar`(X, V))
  rule alphaBound(\exists { _:KoreSort } ( `kore'ElemVar`(X:KoreId, V:KoreSort) , P:KorePattern ), Vs) => alphaBound(P, Vs ListItem(`kore'ElemVar`(X, V)))
    requires notBool listHas(Vs, `kore'ElemVar`(X, V))
  rule alphaBound(_, Vs) => Vs [owise]
  rule alphaBoundAll(.KorePatterns, Vs) => Vs
  rule alphaBoundAll(`kore'Patterns`(P:KorePattern, Ps:KorePatterns), Vs) => alphaBoundAll(Ps, alphaBound(P, Vs))
  // alphaApply(G, M, P): G the new names of the final's binders' variables, M those of the binders
  // P is under (the scope); a variable takes its new name only in M.
  rule alphaApply(_, M, `kore'ElemVar`(X:KoreId, V:KoreSort)) => `kore'ElemVar`(alphaId(M [ `kore'ElemVar`(X, V) ] orDefault `kore'ElemVar`(X, V), X), V)
  rule alphaApply(G, M, `kore'App`(F:KoreSymbolId, Ss:KoreSorts, Ps:KorePatterns)) => `kore'App`(F, Ss, alphaApplyAll(G, M, Ps))
  rule alphaApply(G, M, \and { S:KoreSort } ( Ps:KorePatterns )) => \and { S } ( alphaApplyAll(G, M, Ps) )
  rule alphaApply(G, M, \not { S:KoreSort } ( P:KorePattern )) => \not { S } ( alphaApply(G, M, P) )
  rule alphaApply(G, M, \ceil { S1:KoreSort , S2:KoreSort } ( P:KorePattern )) => \ceil { S1 , S2 } ( alphaApply(G, M, P) )
  rule alphaApply(G, M, \equals { S1:KoreSort , S2:KoreSort } ( P:KorePattern , Q:KorePattern )) => \equals { S1 , S2 } ( alphaApply(G, M, P) , alphaApply(G, M, Q) )
  rule alphaApply(G, M, \exists { S:KoreSort } ( `kore'ElemVar`(X:KoreId, V:KoreSort) , P:KorePattern ))
    => \exists { S } ( `kore'ElemVar`(alphaId(G [ `kore'ElemVar`(X, V) ] orDefault `kore'ElemVar`(X, V), X), V) ,
                       alphaApply(G, M:Map [ `kore'ElemVar`(X, V) <- G [ `kore'ElemVar`(X, V) ] orDefault `kore'ElemVar`(X, V) ], P) )
  rule alphaApply(_, _, P:KorePattern) => P [owise]
  rule alphaApplyAll(_, _, .KorePatterns) => .KorePatterns
  rule alphaApplyAll(G, M, `kore'Patterns`(P:KorePattern, Ps:KorePatterns)) => `kore'Patterns`(alphaApply(G, M, P), alphaApplyAll(G, M, Ps))
  // The names of a pattern's free variables (freeVars's walk, the names alone).
  rule freeNames(P:KorePattern, B) => freeNamesAt(varAt(P), P, B)
  rule freeNamesAt(isVar(X:KItem, _), _, B) => SetItem(X) requires notBool X in B
  rule freeNamesAt(isVar(X:KItem, _), _, B) => .Set requires X in B
  rule freeNamesAt(bindsVar(X:KItem, _), P:KorePattern, B) => freeNamesAll(subPatterns(P), B |Set SetItem(X))
  rule freeNamesAt(notVar, P:KorePattern, B) => freeNamesAll(subPatterns(P), B)
  rule freeNamesAll(.List, _) => .Set
  rule freeNamesAll(ListItem(P:KorePattern) L, B) => freeNames(P, B) |Set freeNamesAll(L, B)
  // The new name of a variable, the map's value, else its own.
  rule alphaId(`kore'ElemVar`(Y:KoreId, _:KoreSort), _) => Y
  rule alphaId(_, X:KoreId) => X [owise]
  rule canonState(canonOk(P:KorePattern), _) => P
  rule canonState(_, T:KorePattern) => T [owise]
  // The final is added to the finals by |Set: two states seen apart can have one final (condBody
  // reads no answer, canonState writes one form), and a term explored before the first split and
  // explored once more under no condition reaches its final again (condSeen); a Set concatenation
  // of overlapping operands has no value (kk:t35-set-concat-overlap), and the finals are a set
  // (SETAUDIT). The List keeps the order they are reached in, a final reached again listed again.
  rule [t423-condnf-final]: <k> judged(Cx, Rs, Sg, St:KorePattern, Res, noLeast, Q, Seen, Fs, FL)
        => explore(Cx, Rs, Sg, Q, Seen, Fs |Set SetItem(condFinal(freeNames(P0, .Set), Sy, At, condsOf(Sg), St)), FL ListItem(condFinal(freeNames(P0, .Set), Sy, At, condsOf(Sg), St))) ... </k>
       <symbols> Sy </symbols> <attrs> At </attrs> <start> P0:KorePattern </start>
    requires relevantWhy(Res, noLeast) ==K noWhy andBool reqStopsAt(Res,noLeast) ==K vals(.List) andBool pCond in_keys(Sg)
     andBool freeVars(condBody(freeNames(P0, .Set), Sy, At, condsOf(Sg), St), .Set) <=Set freeVars(P0, .Set)
  // A final whose free variables are not among the start's (k-rust-a8's ruling of 2026-11-30,
  // NONGROUND/CONDALPHA): a variable a rule's right side introduces is bound within its final, so
  // a free one outside the start's is an unbound name, of no valuation the end is read at
  // (../SCHEMA.md 2.3, the finals row). No such end is written: the run answers the ticket
  // unsupported:end-unbound-name, which names the guard (TICKETS.toml). No decided input reaches it: a state's
  // free variables are the start's (section 4b, ngSucc) and a right side's variable its left side
  // lacks is the rules gate's (unsupported:unbound-var; before KDRENAME2 -RHS-VAR).
  rule [t423-condnf-final-unbound]: <k> judged(_, _, Sg, St:KorePattern, Res, noLeast, _, _, _, _)
        => ended(stopEnd(unsupported(ticketUnboundName()))) ... </k>
       <symbols> Sy </symbols> <attrs> At </attrs> <start> P0:KorePattern </start>
    requires relevantWhy(Res, noLeast) ==K noWhy andBool reqStopsAt(Res,noLeast) ==K vals(.List) andBool pCond in_keys(Sg)
     andBool notBool freeVars(condBody(freeNames(P0, .Set), Sy, At, condsOf(Sg), St), .Set) <=Set freeVars(P0, .Set)

  // The successors of a state under conditions carry its predicates ([t13-condnf-successors]); a
  // cut state's carry each of its cuts as the predicate \not{S}(\ceil{S, S}(\and{S}(L, T))) beside
  // them ([t13-condnf-cut-steps], condCarry): a successor is no element of T, so W1's \not{S}(L)
  // would not say it, while "T shares no element with L" is a fact of the model, true wherever the
  // successor is reached from the cut T. A cut by a left side with variables is carried the same way,
  // its variables bound ([t423-condnf-var-cut-steps], below). The conds' ticket is the cut verdict's
  // (condTicket), which no rule answers since CUTVAR.
  rule condSuccs(_, .List) => .List
  rule condSuccs(conds(S:KoreSort, Ps, _, A:Answer), ListItem(U:KorePattern) Us) => ListItem(cst(U, conds(S, Ps, .List, A))) condSuccs(conds(S, Ps, .List, A), Us)
  rule condSuccs(C, ListItem(X) Us) => ListItem(X) condSuccs(C, Us) [owise]
  rule condCuts(conds(_, _, Ns, _)) => Ns
  rule condCuts(_) => .List [owise]
  rule condTicket(conds(_, _, _, A:Answer)) => A
  rule condTicket(_) => unsupported(ticketUnbuilt()) [owise]
  rule [t13-condnf-successors]: <k> stepped(Cx, Rs, Sg, St:KorePattern, Us, Q, Seen, Fs, FL)
        => explore(Cx, Rs, Sg, Q unseen(condSuccs(condsOf(Sg), Us), Seen), Seen |Set listSet(condSuccs(condsOf(Sg), Us)), Fs, FL) ... </k>
    requires steppedWhy(cxFa(Cx), Sg, St, Us) ==K noWhy andBool pCond in_keys(Sg) andBool condCuts(condsOf(Sg)) ==K .List
  rule [t13-condnf-cut-steps]: <k> stepped(Cx, Rs, Sg, St:KorePattern, Us, Q, Seen, Fs, FL)
        => explore(Cx, Rs, Sg, Q unseen(condSuccs(condCarry(condsOf(Sg), St), Us), Seen), Seen |Set listSet(condSuccs(condCarry(condsOf(Sg), St), Us)), Fs, FL) ... </k>
    requires steppedWhy(cxFa(Cx), Sg, St, Us) ==K noWhy andBool pCond in_keys(Sg) andBool condCuts(condsOf(Sg)) =/=K .List
     andBool cutsGround(condCuts(condsOf(Sg)))
  // A state cut by a left side with variables that steps by another rule (a rule of a larger number,
  // the cut verdict split on alone or beside others, [t423-condnf-var-several]; kk:t423-unstated-fact-
  // conditional-end, k-rust-a8's ruling of 2026-11-30, CUTVAR): each successor carries the cut as
  // the same predicate, \not{S}(\ceil{S, S}(\and{S}(L, T))) with L's variables bound by \exists as
  // in W2 (condCarry, condMeet, condBound; ../SCHEMA.md 2.3, "W1's cut, carried past a step"). The
  // reason is the ground cut's: T is at most one element and \exists X1 .. Xn. L denotes the union
  // of L's instances, so in each model T is within that union or shares no element with it, the cut
  // branch stands for the second case, and the \not of the \ceil of their meet denotes the whole
  // carrier exactly in those models, whatever element the successor is. Bound, the predicate states
  // one fact of the model; free, it would depend on a valuation of L's variables, which no state
  // fixes (native/controls/c1990-cutvar-var-cut-steps).
  rule [t423-condnf-var-cut-steps]: <k> stepped(Cx, Rs, Sg, St:KorePattern, Us, Q, Seen, Fs, FL)
        => explore(Cx, Rs, Sg, Q unseen(condSuccs(condCarry(condsOf(Sg), St), Us), Seen), Seen |Set listSet(condSuccs(condCarry(condsOf(Sg), St), Us)), Fs, FL) ... </k>
    requires steppedWhy(cxFa(Cx), Sg, St, Us) ==K noWhy andBool pCond in_keys(Sg) andBool condCuts(condsOf(Sg)) =/=K .List
     andBool notBool cutsGround(condCuts(condsOf(Sg)))
  rule cutsGround(.List) => true
  rule cutsGround(ListItem(L:KorePattern) Ns) => freeVars(L, .Set) ==K .Set andBool cutsGround(Ns)
  rule cutsGround(_) => false [owise]
  rule condCarry(conds(S:KoreSort, Ps, Ns, A:Answer), T:KorePattern) => conds(S, condCutPreds(S, Ns, T, Ps), .List, A)
  rule condCarry(C, _) => C [owise]
  rule condCutPreds(_, .List, _, Ps) => Ps
  rule condCutPreds(S:KoreSort, ListItem(L:KorePattern) Ns, T:KorePattern, Ps) => condCutPreds(S, Ns, T, condAdd(\not { S } ( condMeet(S, L, T) ), Ps))
  rule condCutPreds(S:KoreSort, ListItem(_) Ns, T:KorePattern, Ps) => condCutPreds(S, Ns, T, Ps) [owise]

  // A residual a step drops ([t13-rest-dropped]; kk:t13-fn-no-equation's rest, the registry's decided
  // default of function-application-without-equation, and a hook's rest, which reads the same; the
  // conditioned end of kk:t423-unstated-fact-conditional-end (5) and ../SCHEMA.md 2.3, CONDNF).
  // Take d => e(f(c)), e(X) => g, f declared function{}() alone and c uncovered (native/controls/
  // c2080-dropres-residual-dropped). The state T = e(f(c)) holds the residual R = f(c), of unknown
  // definedness: in each interpretation R is one element or none. Where it is none, T denotes
  // nothing (an application whose argument denotes nothing denotes nothing), so no state T is
  // reached. Where it is one element, T is one state, and e(X) => g matches it at X := R without
  // reading which element R is, so T steps to g. g does not hold R, so g alone would denote g's
  // element also in the models where no state T is reached: the successor is g under the predicate
  // \ceil(R), which holds exactly where R has a value (introduction-to-matching-logic.tex:836-845),
  // and the end is \and{S}(g, \ceil{S', S}(R)), the step's result conditioned on the dropped
  // application's definedness, one list in every model while what it denotes varies (t423 (5)).
  // Absorption (CONDNF law 5) does not apply, since g does not hold R; a successor that holds R gets
  // no \ceil of it, which absorption would drop (c182: e(f(c)) final stays the residual alone).
  // What the condition rests on. That T is reached only where R has a value holds whichever
  // reading of kk:t03-applied-rule-blocks the run is under: under undefined-rhs-does-not-block the
  // step that built T from d already answers silentAnswer (residStepBy), so only applied-blocks and
  // a start that holds R reach here. Under kk:t13-fn-no-equation's closure-none R has no value and
  // the run never reaches T; under any-member R is one unnamed element in every model, which kore.k
  // reads as resting on a one-value fact (t13-any-member-taken, unsupported:unstated-fact); both part
  // from this end, so it is the default's end (control c2080's [default_end]).
  // When it is written: every successor's step values pass (stepValuesWhy), some successor drops an
  // unknown residual T holds (residsKeptWhy's silentAnswer), T's sort is a state sort the conditions
  // can be written at, and each dropped residual's head has a declared result sort, the \ceil's
  // operand sort (residSort of R, at an instance its result sort there). Otherwise the ticket unsupported:eq-silent stands (the rule above in
  // section 8). A successor U gets one \ceil per residual of T it does not hold (dropsAt), beside
  // the predicates and carried cuts of T's own conditions (condCarry); the first condition of a run
  // makes its queue states under conditions as the first split does (condQueue, condSeen).
  // This builds the ticket unsupported:residual-dropped-conditioned-end (native/TICKETS.toml, lane DROPRES).

  // dropStated is read at every step (by this rule and by the stopped rule of section 8), so it
  // first asks whether some successor drops an unknown residual T holds at all (residsKeptWhy, the
  // second operand of steppedWhy), and walks the states' values only where one does. The two
  // forms agree: steppedWhy is worse(stepValuesWhy(..), residsKeptWhy(..)), worse(noWhy, W) is W,
  // so where stepValuesWhy is noWhy steppedWhy is residsKeptWhy's Why, and dropStated, which
  // requires both, is false wherever residsKeptWhy is noWhy (dropStatedBy's first rule).
  rule dropStated(Cx, Sg, T:KorePattern, Us) => dropStatedBy(residsKeptWhy(cxAt(Cx), unknownResids(Sg, T), Us), Cx, Sg, T, Us)
  rule dropStatedBy(noWhy, _, _, _, _) => false
  rule dropStatedBy(why(_), Cx, Sg, T:KorePattern, Us)
    => steppedWhy(cxFa(Cx), Sg, T, Us) =/=K noWhy
       andBool stepValuesWhy(cxFa(Cx), Sg, ListItem(T) Us) ==K noWhy
       andBool condSortKnown(stateSort(cxSy(Cx), T))
       andBool dropSorted(Cx, unknownResids(Sg, T), Us)
  rule dropSorted(_, _, .List) => true
  rule dropSorted(Cx, Ds, ListItem(U:KorePattern) Us) => residSortedAll(cxSy(Cx), dropsAt(cxAt(Cx), Ds markDs(U), unmark(U))) andBool dropSorted(Cx, Ds, Us)
  rule dropSorted(Cx, Ds, ListItem(_) Us) => dropSorted(Cx, Ds, Us) [owise]
  rule residSortedAll(_, .List) => true
  rule residSortedAll(Sy, ListItem(R:KorePattern) Rs) => condSortKnown(residSort(Sy, R)) andBool residSortedAll(Sy, Rs)
  rule residSortedAll(_, _) => false [owise]
  rule condSortKnown(condSortOf(_)) => true
  rule condSortKnown(_) => false [owise]
  // The sort of a dropped residual, the \ceil's operand sort (t423 (5)'s conditioned end). A residual
  // headed by a symbol applied at no sort arguments has its declaration's result sort (stateSort). A
  // residual applied at sorts Ss is an application of the symbol's instance at Ss: a declaration with
  // sort parameters is one operation for each assignment of sorts to its parameters, and its instance
  // at Ss is the symbol a declaration without sort parameters at those sorts is
  // (kk:t454-sort-parametric-hook-signature (1)), so its result sort is the declared result sort with
  // each parameter replaced by its sort in Ss. Where the declaration's parameters and Ss differ in
  // number (instOf's paramCount) the application is no instance of it and no sort is read, so the
  // ticket stands as before. Take m2b{W}(M{W}) : B hooked MINT.MInt2bytes, function{}() alone, go =>
  // c(m2b{SixtyFour}(1p64)) and c(X) => d (native/controls/c4263-hoursland5-t468-mint2bytes-instance-
  // function-only): m2b{SixtyFour}(1p64) is t468's rest, a residual of sort B, and the end is
  // \and(d, \ceil{B, S}(m2b{SixtyFour}(1p64))), as c4260's at a symbol without sort parameters.
  // A state's own sort is stateSort's (its readers at sections 6 and 8 are unchanged).
  rule residSort(Sy, `kore'App`(F:KoreSymbolId, .KoreSorts, Ps:KorePatterns)) => stateSort(Sy, `kore'App`(F, .KoreSorts, Ps))
  rule [t423-cond-end-instance-resid-sort]: residSort(Sy, `kore'App`(F:KoreSymbolId, `kore'Sorts`(S:KoreSort, Ss:KoreSorts), _:KorePatterns))
    => residInstSort(Sy:Map [ F ] orDefault F, `kore'Sorts`(S, Ss))
    requires F in_keys(Sy)
  // A dropped \dv of unknown definedness (keptResids, section 12; lane DEFDROP): \dv{S}(L) is a
  // pattern of sort S (kore-syntax), so S is its \ceil's operand sort.
  rule [defdrop-dv-resid-sort]: residSort(_, \dv { S:KoreSort } ( _:KoreString )) => condSortOf(S)
  rule residSort(_, _) => noCondSort [owise]
  rule residInstSort(sym(Vs:KoreSortVars, _, R:KoreSort, _), Ss:KoreSorts) => instCondSort(instOf(Vs, Ss, .Map), R)
  rule residInstSort(_, _) => noCondSort [owise]
  rule instCondSort(theta(Th:Map), R:KoreSort) => condSortOf(substSort(Th, R))
  rule instCondSort(_, _) => noCondSort [owise]
  rule dropsAt(_, .List, _) => .List
  rule dropsAt(At, ListItem(R:KorePattern) Ds, U:KorePattern) => (#if heldIn(At, R, U) #then .List #else ListItem(R) #fi) dropsAt(At, Ds, U)
  rule dropsAt(At, ListItem(_) Ds, U:KorePattern) => dropsAt(At, Ds, U) [owise]
  rule dropSuccs(_, _, _, .List) => .List
  rule dropSuccs(Cx, Ds, conds(S:KoreSort, Ps, Ns, A:Answer), ListItem(U:KorePattern) Us)
    => ListItem(cst(unmark(U), conds(S, dropCeils(cxSy(Cx), S, dropsAt(cxAt(Cx), Ds markDs(U), unmark(U)), Ps), .List, A))) dropSuccs(Cx, Ds, conds(S, Ps, Ns, A), Us)
  rule dropSuccs(Cx, Ds, C, ListItem(X) Us) => ListItem(X) dropSuccs(Cx, Ds, C, Us) [owise]
  rule dropCeils(_, _, .List, Ps) => Ps
  rule dropCeils(Sy, S:KoreSort, ListItem(R:KorePattern) Rs, Ps) => dropCeils(Sy, S, Rs, condAdd(residCeil(residSort(Sy, R), S, R), Ps))
  rule dropCeils(Sy, S:KoreSort, ListItem(_) Rs, Ps) => dropCeils(Sy, S, Rs, Ps) [owise]
  rule residCeil(condSortOf(S2:KoreSort), S:KoreSort, R:KorePattern) => \ceil { S2 , S } ( R )
  // Not reached: dropStated requires each dropped residual's sort (residSortedAll).
  rule residCeil(_, S:KoreSort, _) => \top { S } ( ) [owise]
  rule [t13-rest-dropped]: <k> stepped(Cx, Rs, Sg, St:KorePattern, Us, Q, Seen, Fs, FL)
        => droppedAt(stateSort(cxSy(Cx), St), Cx, Rs, Sg, St, Us, Q, Seen, Fs, FL) ... </k>
    requires dropStated(Cx, Sg, St, Us)
  rule <k> droppedAt(condSortOf(S:KoreSort), Cx, Rs, Sg, St:KorePattern, Us, Q, _, Fs, FL)
        => explore(Cx, Rs, Sg, condQueue(S, silentAnswer(), Q) unseen(dropSuccs(Cx, unknownResids(Sg, St), conds(S, .List, .List, silentAnswer()), Us), listSet(condQueue(S, silentAnswer(), Q))),
                   listSet(condQueue(S, silentAnswer(), Q)) |Set listSet(dropSuccs(Cx, unknownResids(Sg, St), conds(S, .List, .List, silentAnswer()), Us)), Fs, FL) ... </k>
    requires notBool pCond in_keys(Sg)
  rule <k> droppedAt(condSortOf(_), Cx, Rs, Sg, St:KorePattern, Us, Q, Seen, Fs, FL)
        => explore(Cx, Rs, Sg, Q unseen(dropSuccs(Cx, unknownResids(Sg, St), condCarry(condsOf(Sg), St), Us), Seen),
                   Seen |Set listSet(dropSuccs(Cx, unknownResids(Sg, St), condCarry(condsOf(Sg), St), Us)), Fs, FL) ... </k>
    requires pCond in_keys(Sg)

  // A residual a right side's own evaluation drops (kk:t423-unstated-fact-conditional-end (5);
  // kk:t13-fn-no-equation's rest, the decided default; ../SCHEMA.md 2.3, CONDNF). Take
  // go => r(size(el(f(c)))), f declared function{}() alone and c uncovered (native/controls/
  // c790-resid-dropped-by-list-size). f(c) is a residual R of unknown definedness: in each
  // interpretation one element or none. The right side's application size(el(R)) denotes, where R
  // is one element, the list of one item's size 1; where R is none, el(R) denotes nothing (a symbol
  // applied to the empty set gives the empty set), and so do size of it and r of that. So the
  // right side denotes r(1) exactly where R has a value: the pattern \and(r(1), \ceil(R))
  // (introduction-to-matching-logic.tex:836-845), and under kk:t03-applied-rule-blocks's decided
  // applied-blocks go's rule applies in every model and its successors are that set: go steps to
  // r(1) under the predicate \ceil(R), the same conditioned state section 5b writes where a match
  // binding drops R (rule [t13-rest-dropped]). keptOf (section 12) is where a value is chosen that
  // does not hold R: size's Int, a lookup's or choice's other key or value, KEQUAL.ite's chosen
  // branch. The first evaluation answers silentAnswer there; the right side is evaluated again with
  // pDropMark in the readings, under which keptIn gives the value V marked with the residuals it
  // drops, dropMark(V, Ds), a pattern denoting V where each of Ds has a value: an application above
  // it holds it as an argument (a constructor) or reads it as no one-value value (valuesIn, match:
  // silentAnswer, as at the first evaluation), and keptOf's checks see the marked residuals as held
  // (heldIn, unknownResids), so no route drops a mark without a mark. Each successor U is then its
  // unmarked term under the \ceil of each residual marked in it or held by T that the unmarked term
  // does not hold (dropsAt; one that it still holds carries its definedness pointwise), written by
  // section 5b's droppedAt. Under undefined-rhs-does-not-block go is also final where R has none
  // (go under \not(\ceil(R))): markStepGo holds under applied-blocks only (its pBlocks), and the
  // split of rule [t03-rhs-undefined-split] (section 5b) writes both branches there.
  rule succsOf(succs(Us)) => Us
  rule succsOf(_) => .List [owise]
  rule markStepGo(Cx, Sg, T:KorePattern, succs(Us)) => markStated(Cx, Sg, T, Us)
  rule markStepGo(_, _, _, _) => false [owise]
  rule markStated(Cx, Sg, T:KorePattern, Us)
    => (Sg[pBlocks] orDefault blocksDefault()) ==K true
       andBool marksIn(Us)
       andBool stepValuesWhy(cxFa(Cx), Sg, ListItem(T) unmarkList(Us)) ==K noWhy
       andBool condSortKnown(stateSort(cxSy(Cx), T))
       andBool dropSorted(Cx, unknownResids(Sg, T), Us)
  rule [t423-cond-end-hook-dropped]: <k> markStepAt(Cx, Rs, Sg, St:KorePattern, E, _, _, Q, Seen, Fs, FL)
        => droppedAt(stateSort(cxSy(Cx), St), Cx, Rs, Sg, St, succsOf(E), Q, Seen, Fs, FL) ... </k>
    requires markStepGo(Cx, Sg, St, E)
  rule <k> markStepAt(Cx, Rs, Sg, St:KorePattern, E, Res, I, Q, Seen, Fs, FL)
        => rhsUndefAt(rhsSplitOf(Cx, Sg, St, succsOf(E)), Cx, Rs, Sg, St, Res, I, Q, Seen, Fs, FL) ... </k>
    requires notBool markStepGo(Cx, Sg, St, E) andBool rhsSplitOf(Cx, Sg, St, succsOf(E)) =/=K noRhsSplit
  rule <k> markStepAt(Cx, Rs, Sg, St:KorePattern, E, Res, I, Q, Seen, Fs, FL)
        => eqCondAt(productEnd(eqCondOf(Cx, Sg, St, stepEv(Cx, Sg [ pEqProbe <- true ], Res, I)), Cx, Rs, Sg, St), Cx, Rs, Sg, St, Q, Seen, Fs, FL) ... </k>
    requires notBool markStepGo(Cx, Sg, St, E) andBool rhsSplitOf(Cx, Sg, St, succsOf(E)) ==K noRhsSplit

  // A fork (section 8): the state runs to its end under the parameter's reading, and endsOf gives
  // the end. The reading is a mark of the state's branch only (branchSg, [presid-branch-scope]). Every fork is of one reading, a mark (evNeeds is made by residual's pResid and by
  // classesLive's pNarrow, section 7, each with one reading), so branch's readings left and the
  // ends before it are always none (.List), and the state it holds is not read again: the rule that
  // ran a second reading was reached by no run and was deleted (KDRESID4). The end is written with
  // each final in the canonical form (endsInOrder, section 13; INTEG-C, a defect a8 confirmed): a
  // collection value stands as its object term in the order it was built (section 12).
  rule <k> fork(Pm, ListItem(R) Rds, St) => withReading(St, Pm, R) ~> branch(Pm, Rds, St, .List) ... </k>
  // A meet asked where no state is split on it (the start's evaluation, begun; a requires,
  // reqStopped): pMeet has no reading, and the fact's ticket is the answer, as before the ask
  // (section 5b, [t423-meet-split] splits at a step's right side only).
  rule <k> fork(pMeet(_:KoreSort, _:KorePattern, _:KorePattern), .List, _) => ended(stopEnd(unsupported(ticketUnstated()))) ... </k>
  rule <k> ended(E:RunEnd) ~> branch(Pm, .List, _, Es) => ended(endsOf(Pm, endsInOrder(Sy, At, Es ListItem(E)))) ... </k>
       <symbols> Sy </symbols> <attrs> At </attrs>
       <searchRetry> Rt => noRetry </searchRetry> <searchShare> Sh </searchShare> <searchPortion> Pt </searchPortion>
    requires notBool retryable(E, Rt, Sh, Pt)

  // The run's end is the answer, each final written in the canonical form (section 13, D1).
  // a8's merge of ENDKIND4 and COLLWRITE3: ENDKIND4's shownEnd shows an unwritable answer, and
  // COLLWRITE3's wellFormedEnd checks each final against the run's sort.
  rule <k> ended(E:RunEnd) => .K </k> <sorts> So </sorts> <symbols> Sy </symbols> <attrs> At </attrs> <start> St </start>
       <answer> _ => shownEnd(Sy, At, endAnswer(wellFormedEnd(names(So, Sy), runSortOf(names(So, Sy), St), endInOrder(Sy, At, E)))) </answer>
       <searchRetry> Rt </searchRetry> <searchShare> Sh </searchShare> <searchPortion> Pt </searchPortion>
    requires notBool retryable(E, Rt, Sh, Pt)
  // The two checks of an end compose (the merge of COLLWRITE and ENDKIND): a finals end is checked
  // well formed (wellFormedEnd, below), and an unwritable answer is shown (shownEnd, ENDKIND4); each
  // reads an end the other passes unchanged.
  // ENDKIND (Astra UNWR-03): unwritable(S, E) claims that no symbol of the text writes the value
  // (../SCHEMA.md 2.3). The writers (collSym, listSym, roleSym) are found among the symbols whose
  // signature passes the hook's test, and a symbol with sort parameters is none of them; but
  // kk:t454 [ruling.kore] (2) tests each instance of a sort-parametric hooked symbol as a symbol
  // without parameters, so nil{P}() : L with hook{}("LIST.unit") writes the empty list at every P.
  // ENDKIND4 (VENDKIND-05, -10): a collection value's writers are asked where the value is made,
  // with the roles it needs (unwrAt, section 12), so each candidate sort is tested by itself and
  // not only the one the merge keeps. There an instance that may write the value leaves the stop
  // unwritable("", E), and where two stops of different sorts meet the merge keeps that empty sort
  // too (worseEv, section 7): which of two sorts to report is chosen by no renaming-invariant
  // criterion (DECISIONS.md F2, the ruling on VENDKIND-10). Both are the unwritten ticket here.
  // The one value made elsewhere, .K at SortK{} (freeDotkArgs, kk:t778-ffi-hooks-ffitype), is still
  // tested here: where any symbol with sort parameters carries a hook and has S, or a sort variable,
  // as its result, an instance may write the value, the claim is not shown, and the answer is the
  // unwritten ticket.
  rule shownEnd(_, _, unwritable(S, _)) => unsupported(ticketCollUnwritten()) requires S ==String ""
  rule shownEnd(Sy, At, unwritable(S, E)) => writerShown(Sy, At, symIds(At), unwritable(S, E))
    requires S =/=String "" andBool E ==String "kk:t778-ffi-hooks-ffitype"
  rule shownEnd(_, _, A:Answer) => A [owise]
  rule writerShown(_, _, .List, A:Answer) => A
  rule writerShown(Sy, At, ListItem(G:KoreSymbolId) L, unwritable(S, E))
    => #if paramWriter(Sy, At, G, S) #then unsupported(ticketCollUnwritten()) #else writerShown(Sy, At, L, unwritable(S, E)) #fi
  rule writerShown(_, _, _, A:Answer) => A [owise]
  // A hook in hook's form (hookForm; one naming no hook of the library is kept, it may be a writer
  // kore.k does not read): the head in another form names no hook and writes nothing (ATTRFORM-2).
  rule paramWriter(Sy, At, G:KoreSymbolId, S) => hookForm(At, G) andBool paramWriterDecl(Sy:Map [ G ] orDefault G, S)
  rule paramWriterDecl(sym(Vs:KoreSortVars, _:KoreSorts, R:KoreSort, _), S) => Vs =/=K .KoreSortVars andBool (sortText(R) ==String S orBool sortVarsOf(R) =/=K .Set)
  rule paramWriterDecl(_, _) => false [owise]

  // COLLWRITE: every final of a finals end is a pattern of the text (kore-syntax.md:323-330's
  // conditions, kk:t417 and kk:t412), read by the one validity check the text's own sentences and
  // the start are read by (sortOf, section 5, 6), in the scope of the run's declarations. An end
  // is a list of patterns that each denote the final's set (../SCHEMA.md 2.3, the finals row); a
  // written term that fails 1a, 1b, 2, 3 or 4 is no pattern and denotes nothing, so it is no
  // end, whatever the writer that built it meant. Such a final is a defect of a writer of
  // kore.k's (REV5-03: a unary unit applied to none; REV5-04: a concatenation at operands of
  // another sort), never the text's meaning, and the end is the guard ticket unsupported:end-ill-formed-final,
  // which no decided input reaches once every writer picks its symbols by their signature
  // (roleShape, section 12). A part whose sort the check does not read (partial) fails no
  // condition, as at the start (lazyRead), so it passes.
  // COLLWRITE2 (COLLWRITE-04): a final is a state, and a step keeps its state's sort (a rewrite
  // axiom \rewrites{S}(L, R) has both sides of S), so every final of the run is a pattern of the
  // start's sort: a final of another sort, valid in itself, denotes a set of another carrier and is
  // no final of the run. The root is read at the start's sort (checkAt, as an operand is read at
  // its argument sort), and where the start has none sortOf reads (unsorted), at any sort.
  rule ticketIllFormedFinal() => "unsupported:end-ill-formed-final"
  rule runSortOf(Ns, P:KorePattern) => sortOf(Ns, P)
  rule runSortOf(_, _) => unsorted(pass) [owise]
  rule [collwrite-final-formed]: wellFormedEnd(Ns, Rt, finalsEnd(Fs, FL)) => #if finalsFormed(Ns, Rt, FL) #then finalsEnd(Fs, FL) #else stopEnd(unsupported(ticketIllFormedFinal())) #fi
  rule wellFormedEnd(_, _, E:RunEnd) => E [owise]
  rule finalsFormed(_, _, .List) => true
  rule finalsFormed(Ns, Rt, ListItem(P:KorePattern) L) => checkFormed(checkRoot(Ns, Rt, P)) andBool finalsFormed(Ns, Rt, L)
  rule finalsFormed(_, _, _) => false [owise]
  rule [collwrite2-final-root-sort]: checkRoot(Ns, sorted(S:KoreSort, _), P:KorePattern) => checkAt(Ns, P, S)
  rule checkRoot(Ns, unsorted(_), P:KorePattern) => checkAny(Ns, P)
  rule checkFormed(pass) => true
  rule checkFormed(partial(_)) => true
  rule checkFormed(_) => false [owise]
endmodule
