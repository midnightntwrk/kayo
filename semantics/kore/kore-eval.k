requires "kore-decls.k"

module KORE-NATIVE-EVAL
  imports KORE-NATIVE-DECLS

  // ================================================================ equations (KORE-K-EQUATIONS)
  //
  // A rule's right side and the start may apply function symbols. The value of such an application
  // is what the text's equation axioms state of it under kk:t12-eq-priority-owise [ruling.kore]'s
  // priority restriction of equations: section 6 reads the equation axioms, section 7 evaluates.

  // The tickets of the equation slice, each produced in one place.
  //   unsupported:eq-non-ground: a construct slice 1 of the equations does not read that no form ticket names:
  //     an application or a bound variable where a premise is due (jdg); several values where
  //     a term has one (before KDRENAME3 also an equation's unread marks, owise{}() in another
  //     form, anywhere, or a priority string with an escape, unreadNum, section 1: the rule
  //     attribute's construct, which answers unsupported:attr since). Since KDONETICKET a symbol, an application
  //     with sort arguments or an argument pattern answers the gate's ticket (section 10), and
  //     since KDRENAME2 a connective (\forall, \next, \rewrites, \iff, an \exists in a right side,
  //     kk:t121-eq-rhs-exists-ml, among them), a set variable, or a variable nothing binds
  //     answers the form's ticket, unsupported:connective, -SETVAR or -UNBOUND-VAR (formTicket,
  //     section 10), as at a rule's side; before, all unsupported:eq-non-ground. A premise's \exists-bound
  //     variable that no \in conjunct binds is bound, by the \exists: what is missing is a witness
  //     for it, unsupported:exists-witness (KDRENAME3, k-rust-a8's ruling of 2026-11-30; ev's and
  //     jdg's rules at exWit, below).
  //     Also two equation axioms whose numbers are open (kk:t409's form) where both bear in one
  //     run: the entry's readings are stated of one axiom, and it does not rule whether two such
  //     axioms' numbers vary together (as for rules, open point 4). kk:t425's form leaves no
  //     number open since KDEFAULTS (eqDecidedNum, section 6).
  //   unsupported:eq-no-model: the text has no model at the application evaluated, and no entry states it
  //     (noModelAnswer, below).
  //   unsupported:eq-cycle: an application re-entered at the same arguments while it is evaluated, under a
  //     context (f(a) = s(f(a))) or through a premise. A right side that is exactly an
  //     application being evaluated is no cycle of this kind (kk:t13-fn-no-equation, section 7).
  //   unsupported:eq-off-form: an uncovered application of f where the text holds a sentence applying f
  //     that is no equation axiom, no fact and no equality this definition reads (section 6): it
  //     may constrain f there, and open would claim that the readings alone decide the end
  //     (../SCHEMA.md 2.3). Since UNREADEQ also a covered one, where the equations or equalities
  //     give a value and a sentence no reader takes applies f (coveredBy, section 7, rule
  //     [unreadeq-covered-ticket]): the same construct, so the same ticket. Since CTORPREM3 also a
  //     constructor's application whose equalities give a value, where a sentence no reader takes
  //     applies the constructor (ctorUnreadBy, section 7, rule [ctorprem3-unread-ctor-ticket]).
  //   unsupported:eq-silent: an unnamed value inspected. At an uncovered application of f whose one-value
  //     fact is written a value exists and the text names none (kk:t14-total-no-equation); the value
  //     is the application itself (unnamedValue), and where nothing inspects it the end holds it.
  //     Where a match reads which element it is (section 4), the end would be conditioned on it
  //     (kk:t423-unstated-fact-conditional-end's kind), and the ticket waits on the ruling of a
  //     conditioned pattern's normal form (../SCHEMA.md 2.3, "The patterns") (silentAnswer). Since
  //     KD-DECIDE4 also kk:t13-fn-no-equation's point under its decided default rest, whose end is
  //     conditioned on the application's definedness and value (rule [t13-rest]).
  //   (KK-EQ-TOTAL-ATTR, retired by T465: an uncovered application of f carrying total{}() with no
  //     one-value fact written. Such an f is a function symbol, so kk:t465-total-with-function,
  //     settled, gives it exactly one value, unnamed; rule [t465-total-with-function], section 7.)
  //   unsupported:eq-ends-undecided: since RULESITE orderEnds' answer on decided input where a t409 rule
  //     site's classes' finals are not told the same or different, or a class stop is no
  //     unsupported ticket (orderBy's and stopAnswerOf's [owise], section 5). Else a totality guard
  //     since KDRESID3, no fork comparing ends: endsOf's [owise] (section 8), classesAt at no class,
  //     needsOf where anyNeeds held, evOfEnd beside keptEnd of no-model ends. It is also
  //     the strict end of native/controls/c20-ends-undecided (k-rust-a8's ruling on KCore's
  //     ENDCHECK rerun, 2026-12-05): t425's readings part its end only where b and c are two
  //     elements, which no sentence states, and the strict end takes no policy pick. kore.k makes no
  //     strict run that withholds a decided default (section 14, KDEFAULTS): its run there takes
  //     t425's least-candidate pick, priority-attribute, and answers c20's [default_end] {b}, so no
  //     rule here answers the ticket; the strict end is the text column, recorded in end.toml.
  rule ticketEqS1()          => "unsupported:eq-non-ground"
  rule ticketNoModel()       => "unsupported:eq-no-model"
  rule ticketCycle()         => "unsupported:eq-cycle"
  rule ticketOffForm()       => "unsupported:eq-off-form"
  rule ticketSilent()        => "unsupported:eq-silent"
  rule ticketLinkUnwalked()  => "unsupported:eq-link"
  rule ticketEndsUndecided() => "unsupported:eq-ends-undecided"
  // unsupported:invariant-off-sort (CASTS1, k-rust-a8's ruling 1 of 2026-12-04): an entry of the symbol map
  // (<symbols>, readSentences) that is no SymDecl, met by a reader whose result can carry a ticket
  // (declEv, declHArgs; since CASTS3 declSort's [owise], symGateDecl, tokTripDecl). It names a broken invariant of kore.k's own state, not a construct or a
  // missing key: the map's only writers write SymDecls (the argument beside readSentence), so no
  // text reaches it. Since CASTST2 (k-rust-a8's ruling of 2026-12-04) it also names a valuation's
  // value at a variable key that is no KorePattern, met by match, valuesIn or sameAt, which take
  // the value bindBy, mergeSub and merged read uncast: every write of a valuation at such a key is a
  // KorePattern (the argument beside each of their off-sort rules), so no text reaches that either.
  rule ticketOffSort() => "unsupported:invariant-off-sort"

  // The entries the equation slice names.
  rule eqOwiseBeside()   => "kk:t425-eq-owise-beside-another-priority"
  rule appliedBlocks()   => "kk:t03-applied-rule-blocks"
  // The entry that states the no model of written value facts at one application (k-rust-a8's
  // ruling of 2026-12-01, NOMODELSET): an apart tie of applying equations of one number
  // (kk:t836-written-facts-no-denotation, clause (a)), and an applying equation against a written
  // sentence that is no equation axiom, a bare or mirrored \equals (clause (e), e5-entries3).
  // kk:t12-eq-priority-owise gives the
  // priority restriction such a no model rests on; it is not the entry the end names.
  rule writtenFactsNoDen() => "kk:t836-written-facts-no-denotation"

  // The value at a silent point (kk:t14-total-no-equation's shape: no equation states a value,
  // no equality applies, and f's one-value fact is written), produced here alone: the application
  // itself, f at its arguments' values, a term that denotes the one element in every model whatever
  // element that is (NORTH-STAR, the silent point; ../SCHEMA.md 2.3, "A value the text names none
  // of"). It is one element by the fact (valuesIn), so it may stand in a configuration and in a final
  // one. No reading is taken: under every reading of t14 the term denotes that reading's value.
  rule unnamedValue(F:KoreSymbolId, Vs:KorePatterns) => vals(ListItem(`kore'App`(F, .KoreSorts, Vs)))

  // A residual (k-rust-a8, KDROWS3; ../SCHEMA.md 2.3, "A value the text names none of"): an
  // application the decided default leaves unevaluated, because no value is computed for it, held
  // in the run as the application F(Vs) itself. The pattern F(Vs) denotes, in each model, exactly
  // the application's value there, so it may stand in a configuration and in a final one. Unlike
  // the unnamed value it rests on no one-value fact, so it is marked, with its definedness, in the
  // readings the run is under (pResid, section 8): resUnknown where each interpretation gives none
  // or one element (kk:t13-fn-no-equation's rest, rule [t13-rest], section 7), resDefined(Ls) where
  // every class of a decided default's interpretations gives one element, Ls their values (built
  // for no default yet), resUnnamed where the application is defined and its one value is one no
  // sentence names (kk:t13-fn-no-equation's reading any-member; produced under no decided default,
  // only by the mutations t13-any-member-taken and c11-any-member-taken at [t13-rest]). resUnnamed
  // is not resDefined(.List): that would say the value is one of no values, a set with no element,
  // which no defined application has. The mark is set by a fork of one reading, which runs the state
  // again with it (begun, stepAt); apply then gives the residual itself (section 7). Of the marks,
  // resUnnamed is read as defined (no \ceil condition, no split on its definedness: residStepBy,
  // unknownResids) and as naming no value (namesNone; residMatch has no values to compare, so a
  // match against it stays undecided and section 5b splits on which element it is, splitTest, as it
  // does at an unnamed value). The readers that read it:
  //   - stepped (stepValuesWhy): a successor holding a residual of unknown definedness under t03's
  //     applied-blocks denotes nothing exactly where the residual does, and there the rule applies
  //     and gives no successor, so the pattern is the successors in every model and passes; under
  //     undefined-rhs-does-not-block whether the state is final turns on the residual's definedness,
  //     a conditioned end: silentAnswer. A defined residual (resDefined, resUnnamed) passes.
  //   - stepped (residsKeptWhy): a step from a configuration holding a residual of unknown
  //     definedness to a successor that does not hold it (a match binding dropped by the right
  //     side) gives a state reached only where the residual has a value: silentAnswer.
  //   - every other reader reads it as the application of a symbol with no one-value fact, so a
  //     match against a left side whose head is another symbol (unnamedApart), a \ceil and an
  //     \equals of it, and an equation's argument fall to their gap or ticket, never to a value;
  //     at resUnnamed too, whose one-value fact no sentence writes.
  rule residual(F:KoreSymbolId, Vs:KorePatterns, D:ResDef) => evNeeds(pResid(`kore'App`(F, .KoreSorts, Vs)), ListItem(D))

  // The answer where the run inspects such a value (match, section 4), produced here alone: the end
  // there would be conditioned on which element it is, and waits on the normal form of a
  // conditioned pattern. Never open: no unsettled entry's readings part it. It is also the answer
  // at kk:t13-fn-no-equation's point under its decided default rest (rule [t13-rest], section 7),
  // where the end is conditioned on whether the application has a value and which; and, since
  // KDROWS3, at kk:t409-priority-not-numeral's point on an equation under its decided default
  // unstated, where the classes of the equation's number end differently (rule
  // [t409-unstated-ends], section 8), the end conditioned on the number each interpretation fixes.
  rule silentAnswer() => unsupported(ticketSilent())

  // The answer where the text has no model at a point the run reaches: a tie of two apart values
  // (kk:t248-owise-beside-prio200, kk:t210-eq-several-owise), a right side of two apart values
  // (kk:t244-eq-many-valued-no-functional), no value where a one-value fact is written
  // (kk:t190-eq-ens-total), a non-executable equation outside the order beside another value
  // (kk:t214-eq-nonexec-owise's outside-order). Every model of the theory would hold the
  // application's value, and no set is that value, so the theory has none (Q1 of the design note).
  // Where kore.k names no settled entry for these, the answer is the interim ticket, produced here
  // alone. Where it does (NOMODELSET, k-rust-a8's ruling of 2026-12-01), the end is
  // nomodel(SetItem(Id)) instead (noModelEndAt): kk:t836-written-facts-no-denotation at an
  // equality that is no equation axiom against the restricted equations' value (agreed; its
  // clause (e)) and at a
  // tie of applying equations of one number, none non-executable, whose one-element values are
  // apart (rule [t836-apart-tie-no-model]); at both, kk:t396-ctor-attribute-alone beside t836 where
  // the apartness the no model uses is that entry's convention alone (rule
  // [t836-apart-convention-named], t836's naming line); kk:t210-eq-several-owise beside t836 at such a tie of
  // owise equations alone (rule [t210-owise-tie-no-model], SINGLESB3). t836 also rules the other shapes above where
  // their facts are written (its clauses (a'), (b), (c)); kore.k does not name it there yet (those
  // controls carry FLOW expectation waivers).
  rule noModelAnswer() => unsupported(ticketNoModel())

  // ---------------------------------------------------------------- 6. equation axioms
  //
  // An equation axiom has exactly the form kk:t12-eq-priority-owise [ruling.kore] states, read as
  // written (its 2nd bullet), and nothing else counts:
  //   \implies{R}(P, \equals{S, R}(f{}(T1, ..., Tn), Q))
  // the application of f the first operand of \equals, P any pattern (\top{R}() among them), f a
  // symbol that carries function{}() and no sort parameters, and no simplification attribute on
  // the axiom. A bare \equals(f(..), Q), and an \equals whose first operand is no application of
  // f, bare or under \implies, are no equation axioms of f: neither restricted nor ranked, they
  // are sentences of the theory as written (t12, 3rd bullet), read below as equalities. The kompiled shapes (kk:t11-eq-applies, kk:t15-eq-ensures
  // [ruling.kore]) have each Ti a variable Xi, P a conjunction of the requires and the \in
  // conjuncts \in(Xi, Ti'), and Q \and(RHS, Ens) with Ens \top or \equals(e, \dv true); a
  // hand-written text may write a constructor term as Ti' (kk:t425-eq-owise-beside-another-priority,
  // kk:t426-eq-owise-beside-numbered-sibling). P, Ti and Q are read in the forms of section 7.
  // A simplification axiom is a claim and no sentence of the theory (kk:t217-simp-ens,
  // kk:t216-simp-owise; kk:t12-eq-priority-owise [ruling.kore], 6th bullet): it is never evaluated
  // and never competes. Since READORD3 no claim reaches <stated>: theoryIn (kore-theory.k) admits only
  // the axioms senInTheory admits, and <stated> is built from those alone, so the simplification test
  // below holds of every axiom eqsOf reads (its one caller, ctxOf, passes <stated>). It is kept as the
  // equation form's own statement (t12's "no simplification attribute"); dropping it alone changes no
  // answer (MUTATIONS.toml eq-simplification-read, expect = "survive"). Were a claim read here, its
  // marks would be read too: marksOf reads simplification as unreadNum (section 1), so a number taken
  // of a claim would make the function's every application unsupported.
  // The equation axioms stay in <stated>; factsOf reads none of them as a fact (factOf, [owise]).
  // eqn(I, f, T1..Tn, P, Q, As): I the axiom's place among the stated axioms, which names it.
  // The argument patterns are kept in canonPat's form (EQPRIO3, Astra VEQPRIO2-04,
  // VEQPRIO2-06, ENDKIND2-05): each \and that has one conjunct other than \top is that conjunct and
  // each \and of \top alone is \top, at every depth. They denote what the written ones do, so every
  // reader of an equation axiom (the evaluation's match, the hook sentences' readers, the priority
  // restriction's siblings) reads one form for texts that differ only in an \and's nesting.

  rule eqsAt(E, F:KoreSymbolId) => {E:Map [ F ]}:>List requires F in_keys(E)
  rule eqsAt(E, F:KoreSymbolId) => .List requires notBool F in_keys(E)
  rule eqsOf(.List, _, _, E) => E
  rule eqsOf(ListItem(stated(_, \implies { _:KoreSort } ( P:KorePattern ,
                 \equals { _:KoreSort , _:KoreSort } ( `kore'App`(F:KoreSymbolId, .KoreSorts, Ts:KorePatterns) , Q:KorePattern ) ), As)) L, I, At, E)
    => eqsOf(L, I +Int 1, At, E:Map [ F <- eqsAt(E, F) ListItem(eqn(I, F, Ts, P, Q, As)) ])
    requires fnAttr(At, F)
             andBool notBool claimAttr(As)
  rule eqsOf(ListItem(_) L, I, At, E) => eqsOf(L, I +Int 1, At, E) [owise]

  // The mirrored equation where f has no ordering sibling (a8's corrected ruling on \equals operand
  // order, 2026-12-14, from r16/invtriage INV-A2: c9110, c9111). \implies(P, \equals(Q, f(T1..Tn)))
  // and \implies(P, \equals(f(T1..Tn), Q)) have the same models: \equals is symmetric
  // (introduction-to-matching-logic.tex:880-885). By kk:t12-eq-priority-owise [ruling.kore] (2nd
  // bullet) only the second is f's equation axiom, and what the position adds is the restriction
  // its number generates: an equation of f is read only where no equation of a number that orders
  // before it applies, and an owise one only where no other does (t12, 4th and 5th bullets). Where
  // every sentence of f in either form has one and the same stated number, none is owise and none
  // has a number t12 leaves open (two or more numbers, kk:t410-two-priority-attributes; a non-numeral
  // or unread one, kk:t409-priority-not-numeral), no restriction is generated for any of them: each
  // holds exactly where its premise does, as the mirrored sentence does read as an equality. t12's
  // 5th bullet states the two forms differ in theory only "wherever f has another equation axiom
  // whose number orders against the one written", so here they state one theory, and kore.k reads
  // them one way: the mirrored sentence is turned to the written form before eqsOf, iteLive and
  // equalitiesOf read the stated axioms (ctxOf), so it is f's equation and not also f's equality.
  // Q may be no application of a function symbol (read through andTop): with g(..) there the
  // sentence is g's equation axiom too as written, and whose it is decides whose restriction it
  // carries (c1995's shape; t12 reason (b)), so it is left as written. f carries no hook: a hooked
  // f's sentence defines no value (eqDefines; kk:t405-hook-attribute (A)) and is read beside its
  // hook (section 11) in the form written. Where an ordering sibling exists the mirrored sentence
  // stays a fact, unrestricted, as t12 rules (c6910 to c8511's mirrored twins; MUTATIONS
  // t12-mirrored-equation-ordering-sibling-taken). <stated> itself keeps the sentence as written.
  rule eqOriented(.List, _, _) => .List
  rule [t12-mirrored-equation-unordered]: eqOriented(ListItem(stated(Vs:KoreSortVars, \implies { R:KoreSort } ( P:KorePattern ,
                 \equals { S:KoreSort , R2:KoreSort } ( Q:KorePattern , `kore'App`(F:KoreSymbolId, .KoreSorts, Ts:KorePatterns) ) ), As)) L, St, At)
    => ListItem(stated(Vs, \implies { R } ( P , \equals { S , R2 } ( `kore'App`(F, .KoreSorts, Ts) , andTop(Q) ) ), As)) eqOriented(L, St, At)
    requires eqMirrorOk(St, At, F, Q, As)
  // The value turned to the right side is read through andTop (THEORY3, invariance triage r18 M1:
  // c10910's equation written \equals(\and(one, \top), f(X0, X1))). A written left side that is no
  // application, \and(one, \top), reads as one, and writtenKind marks it with a one-operand \and
  // (unrankedBody), so that the sentence is no equation axiom of one's head; turned to the right
  // side it is f's value, where the mark keys nothing and \and{S}(one) denotes [one] (kk:t745 (2)).
  // Kept, the value \and{S}(one) was not taken as one's element, and f(b, a) stayed unevaluated where
  // the written order gives one. The alternative, Q kept as it stands, is the mutation
  // t12-mirrored-value-mark-kept (MUTATIONS.toml).
  rule eqOriented(ListItem(X) L, St, At) => ListItem(X) eqOriented(L, St, At) [owise]
  // Cost only (ANDSC3's first form, kore-decls.k's header): the cheap tests on the left, and
  // eqUnordered, the walk over every stated sentence, last, asked only where they all hold. With
  // andBool the walk ran at every sentence of the mirrored shape, whatever f was: a kompiled K
  // text has many, and none passes the tests, so every LEGACY case paid a walk of its whole text
  // per such sentence (c35-cell-map ran to its poll bound). Each skipped operand is defined at
  // the values it is given: symHasNamed is one rule to symHasNamedIdx, which has a rule and an
  // owise one, both ending in host Set and Map lookups or hasNamed; hasNamed has a rule for .List
  // and for ListItem(A:KoreApp), and an attribute list holds only applications (attrNamed has a
  // rule for the one form of KoreApp); eqMirrorSide has a rule and an owise one, through andTop
  // (one rule and an owise) and fnAttr (one rule, to symHasNamed); eqUnordered has a rule for
  // .List (size and candsOf, which ends in an owise rule), for the two equation forms (eqPlainNum:
  // hasNamed, numOf, candsOf, ==K, =/=K) and an owise one for every other item; numOf is one rule
  // to numOfMarks over marksOf, which ends in an owise rule, and numOfMarks has a rule for each Num
  // marksOf builds (the numbered spans under their guards, badNum, unreadNum). So each operator
  // has the strict one's value and no answer changes. F carries no hook in hook's form (hookForm,
  // kore-theory.k; the head in another form states nothing, a8's ruling ATTRFORM-2 of 2026-12-15),
  // so F's equation is read as its twin without that head reads it (lane HOOKFORM).
  rule eqMirrorOk(St, At, F:KoreSymbolId, Q:KorePattern, As)
    => fnAttr(At, F) andThenBool notBool hookForm(At, F)
       andThenBool notBool claimAttr(As)
       andThenBool eqMirrorSide(At, andTop(Q))
       andThenBool eqUnordered(St, At, F, numOf(As))
  // No application of a function symbol: then the sentence is no equation axiom of Q's head.
  rule eqMirrorSide(At, `kore'App`(G:KoreSymbolId, _:KoreSorts, _:KorePatterns)) => notBool fnAttr(At, G)
  rule eqMirrorSide(_, _) => true [owise]
  // Every sentence of f in the equation form, written or mirrored, has N's one number and no owise.
  rule eqUnordered(.List, _, _, N) => size(candsOf(N)) ==Int 1
  rule eqUnordered(ListItem(stated(_, \implies { _:KoreSort } ( _:KorePattern ,
                 \equals { _:KoreSort , _:KoreSort } ( `kore'App`(G:KoreSymbolId, .KoreSorts, _:KorePatterns) , _:KorePattern ) ), As)) L, At, F:KoreSymbolId, N)
    => eqPlainNum(As, N) andBool eqUnordered(L, At, F, N)
    requires G ==K F
  rule eqUnordered(ListItem(stated(_, \implies { _:KoreSort } ( _:KorePattern ,
                 \equals { _:KoreSort , _:KoreSort } ( Q:KorePattern , `kore'App`(G:KoreSymbolId, .KoreSorts, _:KorePatterns) ) ), As)) L, At, F:KoreSymbolId, N)
    => eqPlainNum(As, N) andBool eqUnordered(L, At, F, N)
    requires G ==K F andBool eqMirrorSide(At, andTop(Q))
  rule eqUnordered(ListItem(_) L, At, F:KoreSymbolId, N) => eqUnordered(L, At, F, N) [owise]
  // owise in its declared form owise{}() alone (a8's ruling of 2026-12-15, B1M; ledger (40)), as marksOf
  // reads it: owise{}("x") states nothing, so the sentence's number is its twin's without it. Alternative
  // (MUTATIONS.toml attr-form-equation-owise-by-name, expect survive: killer owed): by name, as before.
  rule [t12-plain-num-owise-form]: eqPlainNum(As, N) => notBool hasBare(As, #token("owise", "KoreId"))
       andBool numOf(As) =/=K badNum andBool numOf(As) =/=K unreadNum
       andBool candsOf(numOf(As)) ==K candsOf(N)

  // The equalities that are no equation axioms (t12, 3rd bullet): a sentence of the theory as
  // written, read for each function symbol f it equates an application of, where f(T1..Tn) is an
  // operand of the \equals:
  //   \equals{S, R}(f(T1..Tn), Q) or \equals{S, R}(Q, f(T1..Tn)), bare: f(T1..Tn) and Q have one
  //     value set at every valuation (introduction-to-matching-logic.tex:880-885);
  //   \implies{R}(P, \equals{S, R}(Q, f(T1..Tn))), Q no application of a function symbol, the
  //     mirrored form under a premise: so where P holds.
  // An \implies whose \equals has a function symbol's application first, \implies(P, \equals(
  // f(T1..Tn), Q)), is f's equation axiom (eqsOf). Where f carries no hook (eqDefines), it is an
  // equality of no symbol, whatever symbol Q applies (k-rust-a8's ruling of 2026-11-30, KDEQOFF):
  // it is a sentence about f's value, the one the equation defines: f's value at the arguments its
  // patterns and premise admit, under f's restriction (its rank and an owise, t12), is Q's value
  // there, which Q's own symbols give as anywhere a term is evaluated. Read also as an equality of
  // Q's head g, g(..) = f(T1..Tn) under P, it would state of g what the axiom does not: an equality
  // has no number, so f's restriction would be dropped; and g's values are stated by g's own
  // sentences (at a hook, by the hook, kk:t405-hook-attribute (A)), of which this is none. What f's
  // equations and g's sentences state together, two values meeting at an application of f, is a
  // fact of f's equations, and kore.k judges it at f's application (two equations' values met, an
  // equality against the equations: no model, section 7).
  // Where f carries a hook, the axiom defines no value: f's are the hook's (kk:t405-hook-attribute
  // (A)), and the sentence is true or false of them and of Q's (kk:t340-hook-eq-values). It stays
  // also an equality of Q's head g where Q applies a function symbol, as before KDEQOFF. At a hook g
  // the sentence blocks no value: g's application answers its hook's value whether the sentence is
  // read or not (HOOKSENT (a), section 9's hookBy), or nomodel where hbKeep (section 9) decides the
  // sentence false, the axiom read there under f's number as f's equation is (hbRankOf, KDRANKBOOL).
  // A value answered beside an unread sentence S is a claim over the models of the text without S,
  // and Mod(T) is a subset of Mod(T\S), so it holds of T's models too; only an undetermined answer,
  // which claims two models exist, must check its pair against S (HOOKSENT (b)). Where hbKeep decides
  // the sentence false the text has no model whatever the run applies; that is P3's, which kore.k
  // does not decide since P3CUT2 (the whole-text check hbFalseText is retired), and a run answers
  // nomodel only where it applies f or g. Such a sentence over hooks hbKeep does not decide (a
  // variable of a sort other than Bool's, Int's among them) is judged at no place: f's and g's
  // applications answer their hooks' values, and the run's end, a claim over the models of the text
  // without the sentence, holds of every model of the text.
  // The application f(T1..Tn) may be written \and{S}(f(T1..Tn), \top{S}()), as kompile writes an
  // equation's right side: it denotes what f(T1..Tn) does, and is read so (addEquality through
  // andTop, READAND); a body \and{R}(\equals{S, R}(A, B), \top{R}()) is the bare form (canonAxioms,
  // NORMREAD). The left side of the \implies form is read as written, t12's key (eqDefines); a
  // left side \and(t, \top) is no equation axiom's and is held as AUDIT4's form (rule
  // [unreadeq2-left-and-top-equality], UNREADEQ2), as is a sentence behind a top-level \forall
  // prefix or an \and with \top (closedSen, rules [unreadeq2-closure-equality-forall] and
  // [unreadeq2-closure-equality-and]).
  // Each is held as an eqn too, P \and{R}() (which holds) where bare: what it states at an
  // application is read as an equation's premise and right side are, and it has no number. No
  // simplification axiom is one.
  // The overload axiom of a constructor Q overloading a function (section 3b, ovlFnAxiom), under
  // t330's overload-equal (ovlFnEqual): an equality of Q alone, Q(A1..An) = B (rule
  // [t330-overload-equal-read]); it is not also read as one of P where B is P's application. Q's
  // side is first in either written order, bare and behind closedSen's forms alike (rule
  // [unreadeq2-closure-equality-forall] reads it through ovlFnAxiom too): theoryHeld holds the
  // axiom oriented by its attribute's roles (section 3b, ovlOriented; a8's ruling of 2026-12-14).
  rule equalitiesOf(.List, _, _, _, E) => E
  rule equalitiesOf(ListItem(stated(_, \equals { S:KoreSort , R:KoreSort } ( A:KorePattern , B:KorePattern ), As)) L, I, Sy, At, E)
    => equalitiesOf(L, I +Int 1, Sy, At, ctorEquality(bareEquality(ovlFnAxiom(Sy, At, \equals { S , R } ( A , B ), As), At, I, A, B, As, R, E),
                                                      Sy, At, I, \and { R } ( .KorePatterns ), A, B, As))
    requires notBool claimAttr(As)
  rule equalitiesOf(ListItem(stated(_, \implies { R:KoreSort } ( P:KorePattern , \equals { _:KoreSort , _:KoreSort } ( A:KorePattern , B:KorePattern ) ), As)) L, I, Sy, At, E)
    => equalitiesOf(L, I +Int 1, Sy, At, ctorEquality(#if eqDefines(A, At) #then E #else addEquality(E, At, I, P, B, A, As, R) #fi, Sy, At, I, P, A, B, As))
    requires notBool claimAttr(As) andBool notBool leftAndTop(A)
  // UNREADEQ2 (k-rust-a8's ruling (ii) of 2026-12-02, with AUDIT4): a left side written
  // \and{S}(t, \top{S}()) under \implies is t (andTop, section "axiom kinds", READAND: \top{S} is the
  // whole carrier, so the conjunction denotes what t does), so the sentence states what
  // \implies(P, \equals(t, B)) states and is read wherever t is read there. It is no equation axiom:
  // kk:t12-eq-priority-owise [ruling.kore] keys one on its written form, the application f(T1..Tn)
  // the first operand of \equals ("No other axiom is one, whatever it states"), so eqsOf takes none
  // of these and eqDefines does not reach it; by t12's 3rd bullet it is a sentence of the theory as
  // written, with no number. So it is held as AUDIT4's form is (impEquality): an equality of each
  // operand's function symbol where the operand applies one, under P, t's included, and a
  // constructor equation of t's head (ctorEquality reads andTop(A) already). Before UNREADEQ2 the
  // rule above held B's side only, and readAxiom counted the sentence read only where B applies a
  // function symbol (then t's side was dropped with no ticket). The alternative, the form unread
  // (mutation unreadeq2-left-and-top-unread, an edit of rule [unreadeq2-left-and-top]), is kore.k
  // before it; native/controls/c4146-unreadeq2-left-and-top-premise kills it by value.
  rule [unreadeq2-left-and-top-equality]: equalitiesOf(ListItem(stated(_, \implies { R:KoreSort } ( P:KorePattern , \equals { S1:KoreSort , S2:KoreSort } ( A:KorePattern , B:KorePattern ) ), As)) L, I, Sy, At, E)
    => equalitiesOf(L, I +Int 1, Sy, At, impEquality(\equals { S1 , S2 } ( A , B ), Sy, At, I, P, As, R, E))
    requires notBool claimAttr(As) andBool leftAndTop(A)
  rule [unreadeq2-left-and-top]: leftAndTop(\and { S:KoreSort } ( Ps:KorePatterns )) => andTop(\and { S } ( Ps )) =/=K \and { S } ( Ps )
  rule leftAndTop(_) => false [owise]
  // UNREADEQ2 (k-rust-a8's rulings (i) and (iii) of 2026-12-02, with AUDIT4): a sentence written
  // behind a top-level \forall prefix, or as \and{S}(φ, \top{S}()) (\top first, or nested), is the
  // sentence φ (closedSen).
  //   - (i) An axiom holds in a model exactly where its pattern denotes the whole carrier at every
  //     valuation, and \forall X. φ denotes the whole carrier exactly where φ does at every value of
  //     X (\forall is the meet over X's values; introduction-to-matching-logic.tex:767-786): the
  //     prefix writes out the universal closure every axiom carries, so \forall X. φ states what φ
  //     states (rule [unreadeq2-forall-closure]; nested prefixes alike).
  //   - (iii) \top{S} is the whole carrier, so \and{S}(φ, \top{S}()) holds exactly where φ does
  //     (introduction-to-matching-logic.tex:732-736; andTop, READAND), and a body so written states
  //     what φ states (rule [unreadeq2-and-top-body]). A body \and(\equals(..), \top) is held bare at
  //     canonAxioms already (canonPat drops the \top); this reaches the others, \and(\implies(P, φ), \top) among them.
  // So equalitiesOf, readAxiom and ctorEqShape read such a sentence wherever they read φ, with one
  // difference that is t12's: no such sentence is an equation axiom (kk:t12-eq-priority-owise
  // [ruling.kore] keys one on its written form \implies{R}(P, \equals{S,R}(f(T1..Tn), Q)): "No other
  // axiom is one, whatever it states"), so eqsOf takes none, and where φ is \implies(P, \equals(A,
  // B)) (or AUDIT4's \implies(P, \and(\equals(A, B), \top))) it is held as AUDIT4's form is
  // (impEquality: an equality of each operand's function symbol under P, f's left side included,
  // and a constructor equation of A's head), never dropped as eqDefines drops an equation axiom's
  // left side. Where φ is a bare \equals it is held as the bare form (bareEquality, ctorEquality).
  // Every other φ stays unread, as written (GP-7: \not, \in, \or and \ceil over f stay on the
  // ticket, k-rust-a8's ruling (3) of 2026-12-02). The written constructor equation under
  // \forall X. \implies(\equals(X, C), \equals(A, B)) (READCTOR, c1754) is one instance: held as
  // before (ctorEquality under the premise \equals(X, C); addEquality holds nothing of constructor
  // operands). The alternatives, each form unread (mutations unreadeq2-forall-closure-unread and
  // unreadeq2-and-top-body-unread, edits of the two labelled rules), are killed by value at
  // native/controls/c4145-unreadeq2-forall-closure-premise and c4147-unreadeq2-and-top-body-premise.
  rule [unreadeq2-forall-closure]: closedSen(\forall { _:KoreSort } ( _:KoreElemVar , P:KorePattern )) => closedSen(P)
  rule [unreadeq2-and-top-body]: closedSen(\and { S:KoreSort } ( Ps:KorePatterns )) => closedSen(andTop(\and { S } ( Ps )))
    requires andTop(\and { S } ( Ps )) =/=K \and { S } ( Ps )
  rule closedSen(P:KorePattern) => P [owise]
  rule [unreadeq2-closure-equality-forall]: equalitiesOf(ListItem(stated(_, \forall { T:KoreSort } ( X:KoreElemVar , Q:KorePattern ), As)) L, I, Sy, At, E)
    => equalitiesOf(L, I +Int 1, Sy, At, closedEquality(closedSen(\forall { T } ( X , Q )), Sy, At, I, As, E))
    requires notBool claimAttr(As)
  rule [unreadeq2-closure-equality-and]: equalitiesOf(ListItem(stated(_, \and { S:KoreSort } ( Ps:KorePatterns ), As)) L, I, Sy, At, E)
    => equalitiesOf(L, I +Int 1, Sy, At, closedEquality(closedSen(\and { S } ( Ps )), Sy, At, I, As, E))
    requires notBool claimAttr(As)
  rule closedEquality(\equals { S:KoreSort , R:KoreSort } ( A:KorePattern , B:KorePattern ), Sy, At, I, As, E)
    => ctorEquality(bareEquality(ovlFnAxiom(Sy, At, \equals { S , R } ( A , B ), As), At, I, A, B, As, R, E), Sy, At, I, \and { R } ( .KorePatterns ), A, B, As)
  rule closedEquality(\implies { R:KoreSort } ( P:KorePattern , Q:KorePattern ), Sy, At, I, As, E)
    => impEquality(impBody(Q), Sy, At, I, P, As, R, E)
    requires notBool impSplit(R, P, Q)
  // CONJREAD (below, rule [conclusion-parts-equality]): the same forms behind a \forall prefix or an
  // \and with \top, and a bare \and of closed equality forms (rule [bare-conjunction-sentences]).
  rule closedEquality(\implies { R:KoreSort } ( P:KorePattern , Q:KorePattern ), Sy, At, I, As, E)
    => partsEquality(impPartsOf(R, P, Q), Sy, At, I, As, R, E)
    requires impSplit(R, P, Q)
  rule closedEquality(\and { S:KoreSort } ( Ps:KorePatterns ), Sy, At, I, As, E)
    => conjEquality(conjNoTop(\and { S } ( Ps )), Sy, At, I, As, E)
    requires conjSens(conjNoTop(\and { S } ( Ps )), At, Sy)
  rule closedEquality(_, _, _, _, _, E) => E [owise]
  // AUDIT4 (k-rust-a8's ruling of 2026-12-02): a conclusion written \and{R}(\equals{S, R}(A, B),
  // \top{R}()) (or with \top first, or nested) is the equality \equals{S, R}(A, B) it denotes
  // (andTop, section "axiom kinds", READAND: \top{R} is the whole carrier, so the conjunction holds
  // exactly where the \equals does). These readers read what a sentence says, so they read
  // \implies{R}(P, \and{R}(\equals(A, B), \top{R}())) wherever they read \implies{R}(P, \equals(A,
  // B)), and so behind a top-level \forall prefix or an \and with \top (closedEquality above,
  // UNREADEQ2; readAxiom and ctorEqShape below read the same forms). Such an \implies is no equation axiom: kk:t12-eq-priority-owise
  // [ruling.kore] keys an equation axiom on its written form \implies{R}(P, \equals{S, R}(f(..),
  // Q)) ("No other axiom is one, whatever it states"), so eqsOf takes none of them, and t12's
  // 3rd bullet makes it a sentence of the theory as written, with no number. So it is held as the
  // bare equality is, under its premise: an equality of each operand's function symbol where the
  // operand applies one (addEquality, both ways, f's left side included, which no equation axiom
  // holds here), and a constructor equation of A's head (ctorEquality), as the \implies form
  // above holds one (native/controls/c4142-readand-audit4-implies-and-top: beside f's equation
  // axiom f(a) = b, the sentence \implies(.., \and(\equals(f(X0), c), \top)) at X0 = a states
  // f(a) = c, b and c apart, no model). The exact written form stays the key only where a site
  // identifies one written sentence (eqsOf by t12; the errata at kk:t100-ctor-unit (4)(a);
  // T400CHECK's kompile functional axiom). The alternative, these forms unread (mutation
  // audit4-implies-and-top-unread, an edit of rule [audit4-implies-and-top]), is kore.k before
  // AUDIT4. It is killed by value where a constructor equation's premise evaluates an application
  // at which the form's sentence and an equation state apart values, so that the premise meets a
  // no model (native/controls/c4148-unreadeq2-audit4-premise-no-model: read, no model; unread, the
  // premise's ticket is a verdict with no value and the constructor's term stands and is final,
  // rule [t12-ctor-equation-undecided]).
  rule [audit4-equality-implies-and-top]: equalitiesOf(ListItem(stated(_, \implies { R:KoreSort } ( P:KorePattern , \and { S:KoreSort } ( Ps:KorePatterns ) ), As)) L, I, Sy, At, E)
    => equalitiesOf(L, I +Int 1, Sy, At, impEquality(impBody(\and { S } ( Ps )), Sy, At, I, P, As, R, E))
    requires notBool claimAttr(As) andBool isEquality(impBody(\and { S } ( Ps )))
  // CONJREAD (k-rust-a8's ruling on OWEDDIAG (10), 2026-12-14): a conclusion that is an \and of two
  // or more conjuncts other than \top, or an \implies, is read as the equalities it states, each
  // under its premise (impPartsOf):
  //   - \implies{R}(P, \and{R}(E1, .., En)) states each Ei under P: \and is the intersection at every
  //     valuation (introduction-to-matching-logic.tex:732-736), and \implies{R}(P, Q) is \or(\not(P),
  //     Q) (tex:680), so the sentence denotes the whole carrier exactly where each \implies(P, Ei)
  //     does. The conjuncts are read up to \and's laws, as ACREAD reads a conjunction (conjNoTop:
  //     flattened, \top dropped, in the order written);
  //   - \implies{R}(P, \implies{R}(Q, C)) states C under \and{R}(P, Q): \or(\not(P), \or(\not(Q), C))
  //     is \or(\not(\and(P, Q)), C), the same set at every valuation, so the conclusion C is read
  //     again under the conjoined premise.
  // Every conjunct must be an \equals or decompose into \equals parts: an \implies conjunct is
  // accepted (k-rust-a8's ruling of 2026-12-15 on the CONJREAD review), \and(E1, \implies(Q, E2))
  // under P stating E1 under P and E2 under \and(P, Q), since \and distributes over the premise:
  // \or(\not(P), \and(E1, \or(\not(Q), E2))) is \and(\or(\not(P), E1), \or(\not(\and(P, Q)), E2))
  // at every valuation (the review's probes q25 and q26). A conjunct that is no equality (\ceil,
  // \in, \not, ..) leaves the whole sentence unread (impNoParts), so its symbols stay in offSyms and
  // the evaluation keeps the ticket (OWEDDIAG's g5-conj-ceil).
  // Each part is held as AUDIT4's form is (impEquality: an equality of each operand's function
  // symbol under its premise, f's left side included, and a constructor equation of A's head),
  // never as an equation axiom. kk:t12-eq-priority-owise [ruling.kore] keys an equation axiom on its
  // written form \implies{R}(P, \equals{S,R}(f(T1..Tn), Q)) ("No other axiom is one, whatever it
  // states"), and the parts of a sentence are not written sentences: so a part has no number, is in
  // no A_p and restricts nothing (t12's 3rd bullet: a sentence of the theory as written). Read as
  // numbered equation axioms, the parts would state a different theory wherever f has a sibling
  // whose number orders against them: an [owise] equation of f would be restricted by the part and
  // give no value where the part applies, while as written the part is no competitor, the owise
  // equation applies there too, and where their values are apart the text has no model
  // (controls/c10852-conjread-conjunct-beside-owise). eqsOf takes none of these forms. The
  // alternatives, each form unread as before CONJREAD, are the mutations
  // conjread-conjunction-unread and conjread-nested-unread (MUTATIONS.toml).
  rule [conclusion-parts-equality]: equalitiesOf(ListItem(stated(_, \implies { R:KoreSort } ( P:KorePattern , Q:KorePattern ), As)) L, I, Sy, At, E)
    => equalitiesOf(L, I +Int 1, Sy, At, partsEquality(impPartsOf(R, P, Q), Sy, At, I, As, R, E))
    requires notBool claimAttr(As) andBool impSplit(R, P, Q)
  rule impSplit(R:KoreSort, P:KorePattern, Q:KorePattern) => impSplitForm(Q) andThenBool impPartsOk(impPartsOf(R, P, Q))
  rule impSplitForm(\implies { _:KoreSort } ( _:KorePattern , _:KorePattern )) => true
  // A conclusion \and with exactly one conjunct other than \top denotes that conjunct (oneConjOk):
  // where it is an \equals, AUDIT4's and READAND's readers read the sentence as its one equation
  // (impBody, andTop), and the parts reading stays off it, so each written form keeps one reader and
  // their mutations keep their killers; where it is an \implies, it is read as the nested form.
  rule impSplitForm(\and { S:KoreSort } ( Ps:KorePatterns ))
    => notBool oneConjOk(\and { S } ( Ps )) orElseBool impSplitForm(oneConj(\and { S } ( Ps )))
  rule impSplitForm(_) => false [owise]
  rule impPartsOf(_, P:KorePattern, \equals { S1:KoreSort , S2:KoreSort } ( A:KorePattern , B:KorePattern ))
    => impParts(ListItem(impPart(P, \equals { S1 , S2 } ( A , B ))))
  rule [conclusion-parts-conjunction]: impPartsOf(R:KoreSort, P:KorePattern, \and { S:KoreSort } ( Ps:KorePatterns ))
    => impPartsAll(R, P, conjNoTop(\and { S } ( Ps )))
  rule [conclusion-parts-nested]: impPartsOf(R:KoreSort, P:KorePattern, \implies { _:KoreSort } ( Q:KorePattern , C:KorePattern ))
    => impPartsOf(R, \and { R } ( `kore'Patterns`(P, `kore'Patterns`(Q, .KorePatterns)) ), C)
  rule [conclusion-parts-other-conjunct]: impPartsOf(_, _, _) => impNoParts [owise]
  rule impPartsAll(_, _, .List) => impParts(.List)
  rule impPartsAll(R:KoreSort, P:KorePattern, ListItem(C:KorePattern) L) => impPartsJoin(impPartsOf(R, P, C), impPartsAll(R, P, L))
  rule impPartsAll(_, _, _) => impNoParts [owise]   // not reached: conjNoTop lists patterns
  rule impPartsJoin(impParts(L1), impParts(L2)) => impParts(L1 L2)
  rule impPartsJoin(_, _) => impNoParts [owise]
  // At least one part: an \and of \top alone states nothing and is left to the readers before CONJREAD.
  rule impPartsOk(impParts(L)) => `sizeList`(L) >Int 0
  rule impPartsOk(_) => false [owise]
  // Each part has a place of its own (partPlace), never the sentence's: a place names one equality
  // (or one sentence's pair of directions) to the evaluation, which marks the place it is judging
  // (rankMark) and sets aside every equality at a marked place while that one's premise is judged
  // (offStack), as the equality under judgement. Parts sharing the sentence's place would set a
  // sibling part aside as if it were the one judged, though it is another equality of the theory:
  // the review of CONJREAD's probe q20 (controls/c10859-conjread-part-beside-premise-part) then
  // judged g(a) = c's premise with g(a) = b set aside and answered {b} at a text with no model.
  rule partsEquality(impParts(.List), _, _, _, _, _, E) => E
  rule partsEquality(impParts(ListItem(impPart(P:KorePattern, Q:KorePattern)) L), Sy, At, I, As, R:KoreSort, E)
    => partsEquality(impParts(L), Sy, At, I, As, R, impEquality(Q, Sy, At, partPlace(I, `sizeList`(L)), P, As, R, E))
  rule partsEquality(_, _, _, _, _, _, E) => E [owise]   // not reached: impSplit asks impPartsOk
  // CONJREAD, composed with UNITS (k-rust-a8's ruling A2 on INSIDE403): \implies(\top, \and(E1, ..,
  // En)) is \and(E1, .., En), the axiom's pattern a bare conjunction, which holds in a model exactly
  // where each conjunct does (the intersection is the whole carrier exactly where each operand is).
  // So a bare \and of two or more conjuncts, each a sentence a closed reader takes (conjSen: an
  // \equals, an \implies whose conclusion is an equality or is read by its parts), is read as those
  // sentences, each as it would be read alone: the bare \equals as the bare form (no equation axiom,
  // t12's 2nd bullet), an \implies as AUDIT4's or CONJREAD's form (no equation axiom either: it is
  // no written sentence, t12's key). The alternative, the form unread as before CONJREAD, is the
  // mutation conjread-bare-conjunction-unread (MUTATIONS.toml). A bare \equals that section 3's
  // facts reader takes when written alone (factOf: a written comm law, a projection, a singleton
  // sort) is no such conjunct: factsOf reads a stated sentence's own pattern, never a conjunct, so
  // the conjunction would be read with the fact unheld; it stays unread as before. No \implies form
  // these readers take is one factOf reads (its one \implies form has an application as conclusion).
  rule [bare-conjunction-sentences]: conjSens(L:List, At, Sy) => `sizeList`(L) >Int 1 andThenBool conjSensAll(L, At, Sy)
  rule conjSensAll(.List, _, _) => true
  rule conjSensAll(ListItem(C:KorePattern) L, At, Sy) => conjSen(C, At, Sy) andThenBool conjSensAll(L, At, Sy)
  rule conjSensAll(_, _, _) => false [owise]   // not reached: conjNoTop lists patterns
  rule conjSen(\equals { S1:KoreSort , S2:KoreSort } ( A:KorePattern , B:KorePattern ), At, Sy)
    => factOf(facts(.Set, .Set, .Set, At, Sy), \equals { S1 , S2 } ( A , B )) ==K facts(.Set, .Set, .Set, At, Sy)
  rule conjSen(\implies { R:KoreSort } ( P:KorePattern , Q:KorePattern ), _, _) => isEquality(impBody(Q)) orElseBool impSplit(R, P, Q)
  rule conjSen(_, _, _) => false [owise]
  rule conjEquality(.List, _, _, _, _, E) => E
  rule conjEquality(ListItem(C:KorePattern) L, Sy, At, I, As, E)
    => conjEquality(L, Sy, At, I, As, closedEquality(C, Sy, At, partPlace(I, `sizeList`(L)), As, E))
  // partPlace(I, K): the place of the part (or conjunct) K of the sentence or part at place I, K the
  // number of parts listed after it, so the parts of one list have distinct K. Sentences have the
  // places 0, 1, .. (equalitiesOf); a part's place is negative, -1 - placePair(placeCode(I), K),
  // where placeCode maps the integers one-to-one onto the naturals and placePair (Cantor's pairing)
  // maps pairs of naturals one-to-one onto the naturals. So a part's place is no sentence's, and two
  // parts have one place only where they are one part of one sentence: a conjunct of a bare \and
  // read by its own parts gets places from its own place, distinct from every other conjunct's.
  rule partPlace(I:Int, K:Int) => -1 -Int placePair(placeCode(I), K)
  rule placeCode(I:Int) => 2 *Int I requires I >=Int 0
  rule placeCode(I:Int) => -1 -Int 2 *Int I [owise]
  rule placePair(A:Int, B:Int) => ((A +Int B) *Int (A +Int B +Int 1)) /Int 2 +Int B
  rule conjEquality(_, _, _, _, _, E) => E [owise]   // not reached: conjNoTop lists patterns
  rule equalitiesOf(ListItem(_) L, I, Sy, At, E) => equalitiesOf(L, I +Int 1, Sy, At, E) [owise]
  rule [audit4-implies-and-top]: impBody(\and { S:KoreSort } ( Ps:KorePatterns )) => andTop(\and { S } ( Ps ))
    requires isEquality(andTop(\and { S } ( Ps )))
  rule impBody(P:KorePattern) => P [owise]
  rule impEquality(\equals { _:KoreSort , _:KoreSort } ( A:KorePattern , B:KorePattern ), Sy, At, I, P:KorePattern, As, R:KoreSort, E)
    => ctorEquality(addEquality(addEquality(E, At, I, P, A, B, As, R), At, I, P, B, A, As, R), Sy, At, I, P, A, B, As)
  rule impEquality(_, _, _, _, _, _, _, E) => E [owise]   // not reached: the rules above ask isEquality
  // A written equation between two constructor terms (READCTOR, k-rust-a8's goal of 2026-11-30): a
  // sentence of the theory as written (kk:t12-eq-priority-owise [ruling.kore], 3rd bullet), whose
  // operands A and B are applications of constructor-like symbols (ctorSym: no function{}(), no
  // hook, no sort parameter) to terms of such symbols and variables (ctorTerms). \equals{S, R}(A, B)
  // states that A and B have one value set at every valuation (introduction-to-matching-logic.tex:
  // 880-885). It is read in three forms, each by what it states and nothing more:
  //   - bare, \equals{S, R}(A, B): at every valuation;
  //   - \implies{R}(\top{R}(), \equals{S, R}(A, B)): \top holds everywhere, so \implies(\top, Q) is
  //     Q, the bare form (c1750);
  //   - \forall{R}(X, \implies{R}(\equals{S, R}(X, C), \equals(A, B))), X an argument of A or of B
  //     and C not naming X: at every X that is C's one element, A = B. It is held with the premise
  //     \equals(X, C) as written, judged at the valuation the match of the held side's arguments
  //     gives (section 7, jdgEq), so it binds X to C where C is one element and states nothing
  //     where C is not (c1754: at X = c, k(c) = a).
  // An operand \and{S}(t, \top{S}()) is t: \top{S} denotes the whole carrier, so the conjunction
  // denotes what t does (c1751; andTop, section "axiom kinds", READAND, \top first and nested
  // alike). Neither operand is an application of a function symbol, so no
  // form is also read above (addEquality, a function's equality) or as an equation axiom (eqsOf).
  // It is held as an equality of one head at most, the head of the side that repSide does not
  // choose as the representative (rule [representative-canonical], below: variable cover, then
  // criteria (1) to (3)), with the representative as its value: A's head (repWritten), B's
  // (repMirror), or none (repNone: a tie, or neither side covered), never both, since the two
  // directions would each evaluate to the other. A sentence under a premise is held at the side
  // whose arguments the premise binds (premSide, below; a8's ruling READCTOR-ORDER of 2026-12-15).
  // At an application of the held head it is
  // judged as section 7 judges a constructor's equalities (evApp's ctorKind rule, ctorEqs).
  // The alternative, the sentence not read (mutation t12-ctor-equation-unread-taken, an edit of
  // rule [t12-ctor-equation-read]: false), is kore.k before READCTOR: no equality held, and the
  // sentence among those no reader takes (readAxiom, cxUnread). Read, it is still counted among
  // the unread by section 5b's split gate, which keeps the ticket where it applies a symbol or is
  // written at a sort of the gate's closed set (rule [t423-condnf-ctor-combined], READCTOR3 and
  // READCTOR4): that changes the gate only, not the evaluation.
  rule [t12-ctor-equation-read]: ctorEqRead() => true
  rule ctorEqForm(Sy, At, P:KorePattern, A:KorePattern, B:KorePattern)
    => ctorEqRead() andBool ctorEqSide(Sy, At, andTop(A)) andBool ctorEqSide(Sy, At, B)
       andBool premSide(Sy, At, P, andTop(A), B) =/=K premNeither
  // Which sides' arguments the premise binds (a8's ruling READCTOR-ORDER of 2026-12-15, with ANYKEY
  // for the anywhere premise). A sentence \forall X. \implies(\equals(X, C), \equals(A, B)), or
  // kompile's anywhere form \implies(\and(\in(X, T), ..), \equals(A, B)), is no equation axiom's
  // conclusion of kk:t12's form: neither side is a function symbol's application (ctorEqSide), so
  // no ordering sibling restricts it (t12 entry.toml:57-59), and \equals is symmetric
  // (kk:t746-definedness-equality-membership [ruling] (1); introduction-to-matching-logic.tex:
  // 880-885). The sentence written \equals(B, A) states what \equals(A, B) does, so the reader may
  // not ask which operand is written first. What it may ask is which side the premise binds: the
  // sentence is applied by matching a side's arguments, which gives a valuation of the premise's
  // variable exactly where that variable is one of the side's arguments (ctorPremise's test, and
  // anyPremise's), and the premise is then judged at that valuation (section 7). A side whose
  // arguments do not hold X leaves X unvalued, and the premise cannot be judged there. So:
  //   - exactly one side binds: the sentence is held at that side, whichever operand it is written
  //     (premLeft, premRight; repSide);
  //   - both bind: either side may be matched, and the canonical representative's criteria choose
  //     (premBoth; repSide's repCover, DECISIONS 2275-2281: variable cover, then (1) built only
  //     from constructors, then (2) smaller, and on (3) a tie no orientation is held);
  //   - neither binds: the sentence is off the form (premNeither), as it was.
  // A bare sentence (\and{R}() or \top as premise, ctorPremise's first rules) binds at every side
  // and is premBoth. The test is of each side alike and reads no operand position. Before, only A
  // was asked: \forall X. \implies(\equals(X, b), \equals(k(a), k(X))) was off the form
  // (unsupported:eq-off-form) where its mirror \equals(k(X), k(a)) is read, and a sentence both of whose
  // sides bind X kept its written orientation, so the operand order chose the head
  // (native/controls/c11811-ctor-premise-bound-side-first against c11812, and c11813 against
  // c11814). The alternatives, the right side never bound (mutation ctor-premise-bound-side-left-only,
  // an edit of rule [ctor-premise-bound-side-second]) and the written orientation where both bind
  // (mutation ctor-premise-both-bound-written, an edit of rule [ctor-premise-both-bound]), are
  // kore.k before READCTOR-ORDER.
  rule premSide(Sy, At, P:KorePattern, A:KorePattern, B:KorePattern) => premSideBy(premBinds(Sy, At, P, A), premBinds(Sy, At, P, B))
  rule premBinds(Sy, At, P:KorePattern, S:KorePattern) => ctorPremise(premVarFirst(P, S), S) orBool anyPremise(Sy, At, P, S)
  rule premSideBy(true, true) => premBoth
  rule premSideBy(true, false) => premLeft
  rule [ctor-premise-bound-side-second]: premSideBy(false, true) => premRight
  rule premSideBy(false, false) => premNeither
  // The premise kompile writes for an anywhere rule (ANYWHERE2; t491's kore.txt:462-479): an \and
  // of \top and \in(X, T) conjuncts, each X a variable of the left side's arguments and each T a
  // term of constructor-like symbols and variables, where the left side's head carries anywhere{}()
  // and no function{}() (ctorEqSide: no hook either). \in(X, T) at a valuation holds exactly where
  // X's element is in T's, so the premise is the matching of the left side's arguments against the
  // T's, as at a function's equation in this form, and jdgEq judges it as there (writtenVal). The
  // sentence holds in every model as written: reading it applies it where its premise holds and
  // lets the term stand where it does not (rule [t12-ctor-equation-undecided]'s grounds).
  // A limit of this slice, not a reading (DEEPREVIEW K131, K07-02): the form is recognised at a head
  // whose declaration carries anywhere{}(), as kompile writes it beside the axiom attribute; t818's
  // convention keys on the axiom attribute, and the declaration's states nothing (t818 (4)), but
  // ctorEqForm and the gate's readers (readAxiom, ctorEqShape) are not given the axiom's
  // attributes. Where the declaration lacks it the equation stays unread and the gate keeps the
  // unstated fact's ticket, which is sound; reading it needs the axiom's attributes carried there.
  rule [t818-anywhere-equation-read]: anyPremise(Sy, At, P:KorePattern, `kore'App`(F:KoreSymbolId, .KoreSorts, Ts:KorePatterns))
    => anyConjuncts(Sy, At, P, varNames(Ts))
    requires symHas(At, F, #token("anywhere", "KoreId")) andBool notBool fnAttr(At, F)
  rule anyPremise(_, _, _, _) => false [owise]
  rule anyConjuncts(_, _, \top { _:KoreSort } ( ), _) => true
  rule anyConjuncts(Sy, At, \and { _:KoreSort } ( Ps:KorePatterns ), Xs) => anyConjunctsAll(Sy, At, Ps, Xs)
  // EQORD round 2 (ledger (37)): the conjunct \in(X, T) in either operand order. \in(P, Q) is
  // \ceil(\and(P, Q)) (kk:t746-definedness-equality-membership [ruling] (1)) and \and is
  // commutative, so \in(T, X) and \in(X, T) denote one set at every valuation and the sentences hold
  // in the same models; a premise is no equation axiom's conclusion of kk:t12's form, where alone
  // a8's ruling of 2026-12-14 (corrected the same day) makes operand order positional. The test
  // asks of either operand what it asked of the first (anyInVar), never which is written first; the
  // premise is judged by bindIns, which binds \in in either order (rule
  // [premise-in-element-second]). Before, \in(a, X0) was off the form, the anywhere equation unread
  // and the answer unsupported:eq-off-form where its twin is read
  // (native/controls/c5787-anywhere2-t818-root-class-apart against
  // c11786-anywhere-premise-variable-second). The alternative, the written order alone (mutation
  // anywhere-premise-written-order), is kore.k before this rule.
  rule [anywhere-premise-either-order]: anyConjuncts(Sy, At, \in { _:KoreSort , _:KoreSort } ( A:KorePattern , B:KorePattern ), Xs)
    => anyInVar(Sy, At, A, B, Xs) orBool anyInVar(Sy, At, B, A, Xs)
  rule anyConjuncts(_, _, _, _) => false [owise]
  rule anyInVar(Sy, At, `kore'ElemVar`(X:KoreId, S:KoreSort), T:KorePattern, Xs)
    => X in Xs andBool ctorTerm(Sy, At, T, true) andBool notBool `kore'ElemVar`(X, S) in freeVars(T, .Set)
  rule anyInVar(_, _, _, _, _) => false [owise]
  rule anyConjunctsAll(_, _, .KorePatterns, _) => true
  rule anyConjunctsAll(Sy, At, `kore'Patterns`(P:KorePattern, Ps:KorePatterns), Xs) => anyConjuncts(Sy, At, P, Xs) andBool anyConjunctsAll(Sy, At, Ps, Xs)
  rule ctorEqSide(Sy, At, `kore'App`(F:KoreSymbolId, .KoreSorts, Ts:KorePatterns)) => ctorSym(Sy, At, F) andBool ctorTerms(Sy, At, Ts, true)
  // A side headed by an injection whose argument is a term of constructor-like symbols and
  // variables (a8's ruling on c5183, REP6, consistent with ruling (ii): injections count as
  // constructors). The test on the argument is ctorTerm's, the one this rule's neighbour applies to
  // an application's arguments, where an injection is read where its argument is (ctorOther). A
  // written equation is a sentence of the theory whatever its operands' class, so reading it as an
  // equality is sound; the widening only lets the readers see it: readAxiom and ctorEqShape count
  // it read (so the gates' readers, ctorEqAx's senInfo, ccSensOf and freePrem, see a constructor
  // equation), and ctorEquality holds it by repSide's choice. A held side headed by the injection
  // itself is held by no head (ctorHold applies at an application with no sort argument only), as at
  // repSide's tie, so the term as written stands. Before, such a side was no constructor term for
  // this reader, so k() = inj{B,T}(b()) was unread and k() kept no value (the ticket unsupported:eq-off-form).
  // The alternative, the injection side unread (mutation
  // representative-injection-side-unread, an edit of this rule), survives as a precision loss: it
  // turns the value into the gate's ticket, never another value
  // (native/controls/c9854-representative-injection-side-read and c9855, its commuted form).
  rule [representative-injection-side]: ctorEqSide(Sy, At, P:KorePattern) => ctorTerm(Sy, At, injArg(P), true)
    requires injApp(Sy, At, P)
  rule ctorEqSide(_, _, _) => false [owise]
  rule ctorPremise(\and { _:KoreSort } ( .KorePatterns ), _) => true   // the bare form's: holds
  rule ctorPremise(\top { _:KoreSort } ( ), _) => true
  rule ctorPremise(\equals { _:KoreSort , _:KoreSort } ( `kore'ElemVar`(X:KoreId, S:KoreSort) , C:KorePattern ), `kore'App`(_:KoreSymbolId, _:KoreSorts, Ts:KorePatterns))
    => X in varNames(Ts) andBool notBool `kore'ElemVar`(X, S) in freeVars(C, .Set)
  rule ctorPremise(_, _) => false [owise]
  // EQORD round 2 (ledger (37)): the premise \equals(X, C) of the \forall form above in either operand
  // order. \equals{S1, S2}(P, Q) denotes the carrier of S2 where [P] and [Q] are the same set and the
  // empty set elsewhere (kk:t746-definedness-equality-membership [ruling] (1)), so \equals(C, X) and
  // \equals(X, C) denote one set at every valuation, and the two sentences hold in the same models.
  // A premise is no equation axiom's conclusion of kk:t12's form, where alone a8's ruling of
  // 2026-12-14 (corrected the same day) makes operand order positional; elsewhere it is a
  // same-theory relation. premVarFirst writes the premise with an operand that is the side's argument
  // variable, not free in the other operand, first, the form ctorPremise takes: where the operand
  // written first is one the premise is left as written, and otherwise its operands are swapped. So
  // ctorPremise holds of either spelling exactly where one of its operands is such a variable; the
  // test reads which operand is the side's argument variable (asked of each side by premBinds),
  // never which is written first. Only the form
  // test reads the normalized premise: the equality is held with the premise as written, and the
  // premise is judged at the match's valuation as a predicate (section 7), which reads \equals's
  // operands alike (measured: c1754's pair, and the two spellings of X = Y at h(X, Y), give one
  // answer). Before, \forall X. \implies(\equals(c, X), \equals(k(X), a)) was off the form and
  // answered unsupported:eq-off-form where its twin with \equals(X, c) is read
  // (native/controls/c1754-kdt396-t493-forall-equated against c11780-ctor-premise-variable-second).
  // The alternative, the written order alone (mutation ctor-premise-written-order), is kore.k
  // before this rule.
  rule [ctor-premise-variable-second]: premVarFirst(\equals { S1:KoreSort , S2:KoreSort } ( C:KorePattern , `kore'ElemVar`(X:KoreId, S:KoreSort) ), A:KorePattern)
    => \equals { S1 , S2 } ( `kore'ElemVar`(X, S) , C )
    requires notBool ctorPremise(\equals { S1 , S2 } ( C , `kore'ElemVar`(X, S) ), A)
  rule premVarFirst(P:KorePattern, _) => P [owise]
  rule ctorEquality(E, Sy, At, I, P:KorePattern, A:KorePattern, B:KorePattern, As) => ctorHoldRep(repSide(At, P, premSide(Sy, At, P, andTop(A), B), andTop(A), B), E, I, P, andTop(A), B, As)
    requires ctorEqForm(Sy, At, P, A, B) andBool notBool ovlAttrIn(As)
  // The canonical representative (a8's ruling of 2026-12-14). A written equation between two
  // constructor terms names one element twice; it is held as an equation of one side's head whose
  // value is the other side, so the side held as the value is the representative the evaluation
  // writes. Which side that is must not read the operand order (\equals is symmetric,
  // introduction-to-matching-logic.tex:880-885; a8's corrected ruling on operand order, 2026-12-14)
  // nor any symbol's name (a renaming is a same-theory change, DECISIONS F2). Among the terms written
  // equal to one element the representative is:
  //   (1) a term built only from constructors and domain values (ctorOnly: every head carries
  //       constructor{}(), the attribute t396's apartness reads, or is a \dv), over any other;
  //   (2) then the smaller by node count (patNodes);
  //   (3) on a tie, the term as written stays, and nothing is rewritten (repNone: the sentence is
  //       held by no head; it is still read, readAxiom and the gates are unchanged, and a term met
  //       as written denotes its own element in every model, rule [t12-ctor-equation-undecided]'s
  //       grounds).
  // Distinct constructor terms are apart by default (t396), so two can both equal one element only
  // in a text with no model: (1) and (2) pick one representative whenever the text has a value.
  // repSide is the one helper for this choice. It decides at a bare sentence between ground terms,
  // where the ranks are those of the elements' terms themselves; a bare sentence with variables is
  // decided by variable cover first (below). A sentence under a premise (READCTOR's \forall form,
  // ANYWHERE2's) keeps its written orientation: the premise binds the written left side's
  // arguments. Before, every form was held as an equation of its left head (R15TL-03, R15TL-04;
  // r16/invtriage INV-C: c1339, c5040, c5183, c5203 answered by operand order). The alternative, the
  // written left head always (mutation representative-left-head-taken, an edit of rule
  // [representative-canonical]), is killed by native/controls/c9813-representative-ground-mirrored.
  rule [representative-canonical]: repCanon() => true
  // Sides with variables: variable cover first (a8's ruling (i) of 2026-12-14, from c5183). The
  // sentence held toward one side writes that side for every match of the other, so the held side's
  // match must bind every variable of the side written: a side may stand as the representative of
  // the other only if its variables are among the other's. \forall X Y. g(inj(X), Y) = inj(X) lets
  // inj(X) stand for g(inj(X), Y) at every Y, never the reverse, where Y would be bound by no match.
  // The test reads the two sides' free variables only, never a name and never which operand is
  // written first, so both orientations of one \equals are held alike (\equals is symmetric,
  // introduction-to-matching-logic.tex:880-885). Exactly one side covered: it is the value (repMirror
  // where A's variables are among B's and not the reverse, so the ground d() of c5203's
  // d() = c(X) is d's value at every c(X), and c9824's b at every g(X)). Cover is a filter, and the
  // criteria choose among the sides that pass it (a8's ruling on mutual cover, 2026-12-14, REP6):
  //   - Both covered, the one set of variables on each side: either side held as the value binds
  //     every variable it writes, so either orientation is a sentence of the theory read soundly,
  //     and (1) and (2) choose, (3)'s tie holding no orientation (rule
  //     [representative-mutual-cover]). Under (1) a variable passes (ctorOnly's third argument): the
  //     side's instance at a value built only from constructors and domain values is built only
  //     from them exactly where the side's own symbols are, so k(X) is the representative of g(X)
  //     at every such instance (native/controls/c9853-representative-mutual-cover-constructor).
  //     Under (2) the written node counts decide: c(s(X), Y) = c(X, Y) is held as c's equation
  //     whose value is c(X, Y), so c(s(a), a) is written c(a, a)
  //     (native/controls/c9849-representative-mutual-cover-smaller, and c9850, its commuted form),
  //     and f(X) = h(X), as c(X, Y) = c(Y, X), ties and is held by no head
  //     (native/controls/c9851-representative-mutual-cover-tie). A ground sentence is the case with
  //     no variable on either side, decided by (1) and (2) as written (the rule before it).
  //   - Neither covered (f(X) = h(Y)): neither side may stand for the other, since the value written
  //     would carry a variable no match binds, and nothing is rewritten (rule
  //     [representative-neither-cover]; native/controls/c9852-representative-neither-cover).
  // A sentence under a premise is held at the side the premise binds where one side alone binds
  // (premSide, above; a8's ruling READCTOR-ORDER of 2026-12-15, which withdraws the written
  // orientation kept under a premise before), and chosen as here where both bind. Before, a ground side won
  // only where it beat the other's least instance in (1) and (2) (repStable), and every other case
  // with variables kept the written orientation, so the value written could carry a variable no match
  // binds, and the operand order chose the head (c9846 against c9848); and lane REP6 held no
  // orientation wherever both sides were covered (c9849 answered c(s(a), a)). The alternative, the
  // written orientation kept wherever a side has variables (mutation
  // representative-variable-cover-dropped, an edit of rule [representative-variable-cover]), is
  // killed by native/controls/c9846-representative-cover-pattern-pair.
  rule [ctor-premise-both-bound]: repSide(At, _:KorePattern, premBoth, A:KorePattern, B:KorePattern)
    => #if repCanon()
       #then repCover(At, A, B, freeVars(A, .Set), freeVars(B, .Set))
       #else repWritten #fi
  rule repSide(_, _, premLeft, _, _) => repWritten
  rule repSide(_, _, premRight, _, _) => repMirror
  rule repSide(_, _, premNeither, _, _) => repNone   // not reached: ctorEquality asks ctorEqForm
  rule repCover(At, A:KorePattern, B:KorePattern, .Set, .Set) => repBy(ctorOnly(At, A, false), ctorOnly(At, B, false), patNodes(A), patNodes(B))
  rule [representative-variable-cover]: repCover(At, A:KorePattern, B:KorePattern, Va:Set, Vb:Set) => repCoverBy(At, A, B, Vb <=Set Va, Va <=Set Vb) [owise]
  rule repCoverBy(_, _, _, true, false) => repWritten
  rule repCoverBy(_, _, _, false, true) => repMirror
  // The alternative, no orientation held where both sides are covered (mutation
  // representative-mutual-cover-none, an edit of this rule: lane REP6's repNone), is killed by
  // native/controls/c9849-representative-mutual-cover-smaller.
  rule [representative-mutual-cover]: repCoverBy(At, A:KorePattern, B:KorePattern, true, true) => repBy(ctorOnly(At, A, true), ctorOnly(At, B, true), patNodes(A), patNodes(B))
  // The alternative, the written orientation held where neither side is covered (mutation
  // representative-neither-cover-written, an edit of this rule), survives as a precision loss: the
  // held right side reads a variable no match binds, which the unbound-variable gate answers with a
  // ticket, never another value (native/controls/c9852-representative-neither-cover).
  rule [representative-neither-cover]: repCoverBy(_, _, _, false, false) => repNone
  rule repBy(false, true, _, _) => repWritten
  rule repBy(true, false, _, _) => repMirror
  rule repBy(C, C, M:Int, N:Int) => #if N <Int M #then repWritten #else #if M <Int N #then repMirror #else repNone #fi #fi
  // A variable passes (1) only where the caller reads instances (V true, rule
  // [representative-mutual-cover]); a written value is ground (V false). The alternative, a
  // variable never passing (mutation representative-mutual-cover-variable-fails, an edit of this
  // rule), is killed by native/controls/c9853-representative-mutual-cover-constructor.
  rule [representative-variable-passes]: ctorOnly(_, `kore'ElemVar`(_:KoreId, _:KoreSort), V:Bool) => V
  rule ctorOnly(At, `kore'App`(F:KoreSymbolId, .KoreSorts, Ps:KorePatterns), V:Bool) => symHas(At, F, #token("constructor", "KoreId")) andBool ctorOnlyAll(At, Ps, V)
  rule ctorOnly(_, \dv { _:KoreSort } ( _:KoreString ), _) => true
  // Injections count as constructors for criterion (1) (a8's ruling (ii) of 2026-12-14, from c5183):
  // an application of a symbol carrying sortInjection{}() to a term built only from constructors and
  // domain values is built only from them. Criterion (1) chooses a spelling in normal form and claims
  // no apartness, so kk:t400-ctor-functional (3)'s leaving sortInjection{}() out of no-confusion, a
  // statement about apartness, does not bear on it. The attribute is read, never the symbol's name.
  // The alternative, an injection read as no constructor (mutation
  // representative-injection-not-constructor, an edit of rule [representative-injection-constructor]),
  // is killed by native/controls/c9847-representative-injected-constructor.
  rule [representative-injection-constructor]: ctorOnly(At, `kore'App`(F:KoreSymbolId, `kore'Sorts`(_:KoreSort, `kore'Sorts`(_:KoreSort, .KoreSorts)), `kore'Patterns`(P:KorePattern, .KorePatterns)), V:Bool)
    => ctorOnly(At, P, V)
    requires injAttr(At, F)
  rule ctorOnly(_, _, _) => false [owise]
  rule ctorOnlyAll(_, .KorePatterns, _) => true
  rule ctorOnlyAll(At, `kore'Patterns`(P:KorePattern, Ps:KorePatterns), V:Bool) => ctorOnly(At, P, V) andBool ctorOnlyAll(At, Ps, V)
  rule patNodes(`kore'App`(_:KoreSymbolId, _:KoreSorts, Ps:KorePatterns)) => 1 +Int patNodesAll(Ps)
  rule patNodes(_) => 1 [owise]
  rule patNodesAll(.KorePatterns) => 0
  rule patNodesAll(`kore'Patterns`(P:KorePattern, Ps:KorePatterns)) => patNodes(P) +Int patNodesAll(Ps)
  rule ctorHoldRep(repWritten, E, I, P:KorePattern, A:KorePattern, B:KorePattern, As) => ctorHold(E, I, P, A, B, As)
  rule ctorHoldRep(repMirror, E, I, P:KorePattern, A:KorePattern, B:KorePattern, As) => ctorHold(E, I, P, B, A, As)
  rule ctorHoldRep(repNone, E, _, _, _, _, _) => E
  // An axiom carrying symbol-overload{}() is an overload axiom, which section 3b reads (ovlAxiom,
  // the matcher's rules); it is not held again as an equality here.
  // The last conjunct below restates the first: dvNamedEq holds only where dvEqPair is not empty,
  // which A = \dv{S}(L) alone gives, and there andTop(A) is A (no \and), so ctorEqSide of it is
  // false, and ctorEqForm with it. It is the rule above's guard negated, so the pair with that
  // rule is refuted as written.
  rule [gateread-dv-ctor-hold]: ctorEquality(E, Sy, At, I, \and { R:KoreSort } ( .KorePatterns ), A:KorePattern, `kore'App`(C:KoreSymbolId, .KoreSorts, .KorePatterns), As)
    => E:Map [ C <- eqsAt(E, C) ListItem(written(eqn(I, C, .KorePatterns, \and { R } ( .KorePatterns ), A, As))) ]
    requires dvNamedEq(At, Sy, A, `kore'App`(C, .KoreSorts, .KorePatterns)) andBool notBool ovlAttrIn(As)
             andBool notBool ctorEqForm(Sy, At, \and { R } ( .KorePatterns ), A, `kore'App`(C, .KoreSorts, .KorePatterns))
  rule ctorEquality(E, _, _, _, _, _, _, _) => E [owise]
  // A written \dv equation naming a constant's value (GATEREAD, the support FLOW.toml names at
  // native/controls/c3634-kdhours3-t405-int-ctor-rhs-named). The bare sentence \equals{S, R}(\dv{S}(L),
  // c()), c a constructor-like symbol (ctorSym) of no argument and of result sort S, at a sort whose
  // literals kore.k reads (dvRead: INT.Int, BOOL.Bool, MINT.MInt) and L one of them (dvOneLit: the
  // literal denotes exactly one element of S, as valuesIn reads it). By the matching-logic equality
  // (introduction-to-matching-logic.tex:880-885) the sentence holds exactly where c() and the literal
  // denote one set, so in every model of the text c() denotes the literal's one element, whatever
  // c's count would be without it (kk:t400-ctor-functional's two readings alike), and no carrier
  // fact is needed beyond the literal being one element. It is held as a written equation of c with
  // the literal for its right side (ctorEquality above; written(E), judged at c()'s application by
  // section 7's writtenVal as any written constructor equation is), and is read by readAxiom and
  // ctorEqShape through the one test dvNamedEq, so wherever kore.k counts it read it holds it.
  //   The reading is sound alone only where nothing else of the text speaks of c: a second sentence
  // naming c otherwise (7 = c(), c() = d() beside 7 = d(), f(a) = c() beside f(a) = 7, an attribute's
  // convention that sets c apart from the literals) leaves the text no model, and writtenVal takes
  // the first written equation that applies, so the value would hide that no model. So dvNamedEq
  // holds only of a c (dvNamedOf, computed once over <stated> into the attribute map under
  // dvNamedKey, a key no KORE name is, as mintLitsKey) that exactly one stated axiom mentions, that
  // axiom being such an equation with neither simplification{}() nor symbol-overload{}(), and that
  // no attribute's convention mentions (attrMentionedOf: unit, constructor, injective). "Mentions"
  // is [t405-int-ctor-mentioned]'s: c's own one-value sentence is set aside (it states only that c()
  // is one element, which the literal is), and a rewrite axiom is no sentence that names a value
  // (kk:t02-step-successors [ruling.kore] (2): a rule constrains \next alone). A no-junk sentence at
  // S that omits c mentions no c and is not set aside: section 7's gate answers it at c()'s
  // application (rule [ctorprem4-nojunk-omits-ctor-bears]). Every other c, and every other form
  // (c() = \dv, the form under a premise or a \forall, c(args)), stays unread: the gate's ticket.
  //   For the gates it is a constructor equation (ctorEqShape, so ctorEqAx): kore.k uses it for the
  // value of c() where the evaluation builds c(), never to decide a match, so the split gate counts
  // it among the unread (rule [t423-condnf-ctor-combined]; with c() => x at the start 5 the matcher
  // would not derive that 5 is c()), and the constructor gate's offSyms leaves it out, as it leaves
  // out every constructor equation it holds.
  //   The alternative, the form unread (mutation gateread-dv-ctor-unread, an edit of rule
  // [gateread-dv-ctor-read]), is kore.k before GATEREAD.
  rule [gateread-dv-ctor-read]: dvCtorRead() => true
  rule dvNamedEq(At, Sy, A:KorePattern, B:KorePattern) => dvCtorRead() andBool dvEqPair(At, Sy, A, B) =/=K .Set andBool dvEqPair(At, Sy, A, B) <=Set dvNamed(At)
  rule dvNamed(At) => setOr(At:Map [ dvNamedKey ] orDefault .Set, .Set)   // .Set at no entry, and at an entry of no Set (CASTSA; no text reaches it: the writer invariant beside idxIn)
  rule dvEqPair(At, Sy, \dv { S:KoreSort } ( L:KoreString ), `kore'App`(C:KoreSymbolId, .KoreSorts, .KorePatterns))
    => #if dvEqHead(At, Sy, S, L, C) #then SetItem(C) #else .Set #fi
  rule dvEqPair(_, _, _, _) => .Set [owise]
  rule dvEqHead(At, Sy, S:KoreSort, L:KoreString, C:KoreSymbolId)
    => ctorSym(Sy, At, C) andBool resultIn(Sy:Map [ C ] orDefault C) ==K S andBool dvRead(At, S) andBool dvOneLit(litOf(At, S, L))
    requires C in_keys(Sy)
  // resultIn's kitemSort() decides nothing here (CASTS2): ctorSym, conjoined first, is false at an
  // entry that is no SymDecl (isPlainSym's [owise]), the answer at an absent key.
  rule dvEqHead(_, _, _, _, _) => false [owise]
  rule dvOneLit(dvLitInt(_)) => true
  rule dvOneLit(dvLitBool(_)) => true
  rule dvOneLit(dvLitMInt(_, _)) => true
  rule dvOneLit(_) => false [owise]
  rule dvEqOf(At, Sy, \equals { _:KoreSort , _:KoreSort } ( A:KorePattern , B:KorePattern )) => dvEqPair(At, Sy, A, B)
  rule dvEqOf(_, _, _) => .Set [owise]
  rule dvEqSyms(.List, _, _) => .Set
  rule dvEqSyms(ListItem(stated(_, P:KorePattern, _)) L, At, Sy) => dvEqOf(At, Sy, P) |Set dvEqSyms(L, At, Sy)
  rule dvEqSyms(ListItem(_) L, At, Sy) => dvEqSyms(L, At, Sy) [owise]
  // The candidates first (one pass), and the counts only at a candidate, visited in the text's
  // order of declaration (symIds), so the Set is the same whatever order a fold could take.
  rule dvNamedOf(St, At, Sy) => dvNamedIn(symIds(At), dvEqSyms(St, At, Sy), St, At, Sy, .Set)
  rule dvNamedIn(.List, _, _, _, _, _) => .Set
  rule dvNamedIn(ListItem(C:KoreSymbolId) L, Cs, St, At, Sy, M) => dvNamedOne(C in Cs, C, St, At, Sy, M) |Set dvNamedIn(L, Cs, St, At, Sy, M)
  rule dvNamedIn(ListItem(_) L, Cs, St, At, Sy, M) => dvNamedIn(L, Cs, St, At, Sy, M) [owise]
  rule dvNamedOne(false, _, _, _, _, _) => .Set
  rule dvNamedOne(true, C:KoreSymbolId, St, At, Sy, _)
    => #if dvMentions(St, At, Sy, C) ==Int 1 andBool dvGoodEqs(St, At, Sy, C) ==Int 1 andBool notBool C in attrMentionedOf(Sy, At, symIds(At)) #then SetItem(C) #else .Set #fi
  // every stated axiom that mentions c, or is a \dv equation of c (which mentions c whatever factOf reads of it)
  rule dvMentions(.List, _, _, _) => 0
  rule dvMentions(ListItem(stated(_, P:KorePattern, _)) L, At, Sy, C:KoreSymbolId)
    => #if C in mentionedBy(P) orBool C in dvEqOf(At, Sy, P) #then 1 #else 0 #fi +Int dvMentions(L, At, Sy, C)
  rule dvMentions(ListItem(_) L, At, Sy, C:KoreSymbolId) => dvMentions(L, At, Sy, C) [owise]
  // those of them that are \dv equations of c carrying neither simplification{}() nor symbol-overload{}()
  rule dvGoodEqs(.List, _, _, _) => 0
  rule dvGoodEqs(ListItem(stated(_, P:KorePattern, As)) L, At, Sy, C:KoreSymbolId)
    => #if C in dvEqOf(At, Sy, P) andBool notBool claimAttr(As) andBool notBool ovlAttrIn(As) #then 1 #else 0 #fi
       +Int dvGoodEqs(L, At, Sy, C)
  rule dvGoodEqs(ListItem(_) L, At, Sy, C:KoreSymbolId) => dvGoodEqs(L, At, Sy, C) [owise]
  // GATEREAD2 (k-rust-a8's GATEREAD rulings of 2026-12-04; the principle: every written axiom holds
  // at every valuation, so a value on a text with no model is a wrong value). Two sentence forms
  // kore.k reads as stating nothing it needs: every model of the rest of the text is, or becomes by
  // a change no other sentence reads, a model of the sentence too. kore.k uses nothing of them, and
  // loses nothing by it. Each is set beside the sentences section 3b's
  // ovlInvRecord reads (ctxRead's Rd), out of the unread part of the evaluation's sentences (cxSens),
  // so that neither the constructor gate (rule [ctorprem3-unread-ctor-ticket]) nor the covered test
  // (rule [unreadeq-covered-ticket]) counts it. The candidates are found by form once, over the
  // stated axioms and the rewrite axioms (gr2Cands, at theoryHeld, kept in the attribute map under
  // gr2Key, a key no KORE name is, as dvNamedKey), and each is kept or left where the facts are built
  // (gr2Sens, ctxRead), by the one fact its argument asks: a value of a term in every model (someIn,
  // section 3: a written one-value sentence, functional{}(), function{}() with total{}(), total{}(),
  // or kk:t400-ctor-functional's reader's test under its default one-value; a value that rests on a
  // reading is that reading's, and the control's end cites it). someIn is asked only of a ground
  // application or \dv (gr2Term), the terms it reads (it answers noWhy at every other form).
  //
  // (1) An injection at a pair no subsort sentence writes (kk:t413-inj-no-subsort-pair). The
  // sentence \equals{B, R}(inj{A, B}(T), U), or with the two sides the other way, where:
  //   - inj is a symbol of an injection's shape declared with sortInjection{}() and no other
  //     attribute (gr2InjOnly), so no convention keyed on an attribute speaks of it at any instance
  //     (functional{}() would give each instance one value, kk:t397-functional-attribute-alone);
  //   - A and B are ground and (A, B) is no pair of the closed subsort relation of the text's written
  //     subsort{A, B}() attributes (subClosure, section 18; a pair of one sort only where written), so
  //     neither kk:t399-inj-coherence-convention nor kk:t401-inj-ctor-distinct adds a sentence of
  //     inj{A, B} (t413 [ruling] (3));
  //   - T and U are ground terms (gr2Term) in which inj{A, B} does not occur, and no other stated axiom
  //     (whatever its attributes) and no rewrite axiom applies inj at (A, B) or at a sort argument
  //     that is no ground sort (gr2InstIn), so the sentence is the only one that speaks of the instance;
  //     the other side is no injection's application (gr2EqBy), so one instance is in question.
  // By t413 [ruling] (2) a model interprets inj{A, B} as any function from A's elements to sets of
  // B's, and the sentence states that inj{A, B}(T) and U denote one set (introduction-to-matching-
  // logic.tex:880-885). Take any model M of the other sentences. Where T denotes a non-empty set in
  // M, let inj{A, B} give each element of T's set U's set (and anything elsewhere): inj{A, B}(T) is
  // then U's set, empty or not, and nothing else of the text reads the instance, so M so changed is a
  // model of the whole text, with every other symbol's value unchanged. Where T denotes the empty
  // set, inj{A, B}(T) is empty whatever inj{A, B} is, so the sentence asks U to be empty too: the
  // remainder "U non-empty implies T non-empty", which can bear (a written a() = \bottom beside b's
  // one-value sentence leaves the text no model). So:
  //   - injEqSame: T and U are one term and A is B (inj{A, A}(a()) = a()): where T's set is empty both
  //     sides are, and where it is not, inj{A, A} giving each element itself makes both sides one set;
  //     no remainder, and the sentence is read (rule [gateread2-inj-eq-same]);
  //   - injEqAt: otherwise the remainder is discharged by T's value in every model (someIn), and the
  //     sentence is read there (rule [gateread2-inj-eq-basis]). Elsewhere it stays unread and the
  //     gates answer unsupported:eq-off-form: kore.k has no whole-text check that decides the remainder.
  // No count through inj remains: inj{A, B} is no function there, so no count of T's elements is
  // carried to U's.
  //
  // (2) A \next sentence a rule implies (kk:t421-next-control). The sentence \implies{S}(P,
  // \next{S}(Q)) of no sort variable, S ground and P, Q ground terms, beside a rewrite axiom of no
  // sort variable \rewrites{S}(L, R) with L and R the terms P and Q (as written, through andTop),
  // whose number is stated (a decided number, gr2Num) and no greater than that of any other rewrite
  // axiom that can stand at S (one of sort S, or of a sort that is no ground sort): its guard A_p is
  // \bottom{S}() (kk:t02-step-successors [ruling.kore] (1)). By t02 [ruling.kore] (1)-(3) that rule
  // enters the theory as (L and \ceil(R)) -> \next(R) at every valuation, and \next(R) is the set of
  // states with some successor in R (introduction-to-matching-logic.tex:1954-1962, one path: the
  // closure (2) reads it so). With Q non-empty in every model (someIn) \ceil(Q) is the whole carrier,
  // so P -> \next(Q) holds in every model of the rule, whatever else the text states: the sentence
  // states nothing more, and is read (rule [gateread2-next-implied]). Where no rule from P has a
  // successor in Q by the closure, the text has no model ((3) below, a whole-text check), and where
  // Q is written empty beside P's written element, too ((4) below, a whole-text check). Elsewhere
  // (no such rule, Q's value not known in every model, a rule the check cannot judge) the sentence
  // stays unread and the gates answer unsupported:eq-off-form, no value.
  //
  // The alternatives: mutation gateread2-inj-basis-dropped (rule [gateread2-inj-eq-basis] keeps the
  // sentence whatever T's value) and gateread2-next-q-unvalued (rule [gateread2-next-implied] keeps
  // it whatever Q's value), each a value where the text has no model (the latter only where (4)
  // does not decide it first: Q empty by no written equality, or P's element resting on a
  // reading); gateread2-next-no-step-unread at (3) and gateread2-next-into-empty-unread at (4).
  rule gr2Cands(St, Hs, At, Sy) => gr2CandsIn(St, St, Hs, At, Sy)
  rule gr2CandsIn(.List, _, _, _, _) => .List
  rule gr2CandsIn(ListItem(stated(Vs:KoreSortVars, P:KorePattern, As)) L, St, Hs, At, Sy) => gr2Cand(Vs, P, As, St, Hs, At, Sy) gr2CandsIn(L, St, Hs, At, Sy)
  rule gr2CandsIn(ListItem(_) L, St, Hs, At, Sy) => gr2CandsIn(L, St, Hs, At, Sy) [owise]
  rule gr2Claim(As) => claimAttr(As) orBool ovlAttrIn(As)
  rule gr2Cand(_, \equals { S:KoreSort , R:KoreSort } ( X:KorePattern , Y:KorePattern ), As, St, Hs, At, Sy)
    => gr2EqBy(gr2IsInj(At, X), gr2IsInj(At, Y), \equals { S , R } ( X , Y ), X, Y, St, Hs, At, Sy)
    requires notBool gr2Claim(As)
  rule gr2Cand(.KoreSortVars, \implies { S:KoreSort } ( P:KorePattern , \next { S2:KoreSort } ( Q:KorePattern ) ), As, _, Hs, At, _)
    => gr2NextBy(gr2Implied(At, Hs, Hs, S, P, Q), \implies { S } ( P , \next { S2 } ( Q ) ), Q)
    requires notBool gr2Claim(As) andBool S ==K S2 andBool gr2Ground(S) andBool gr2Term(P) andBool gr2Term(Q)
  rule gr2Cand(_, _, _, _, _, _, _) => .List [owise]
  rule gr2EqBy(true, false, P:KorePattern, X:KorePattern, Y:KorePattern, St, Hs, At, Sy) => gr2InjEq(P, X, Y, St, Hs, At, Sy)
  rule gr2EqBy(false, true, P:KorePattern, X:KorePattern, Y:KorePattern, St, Hs, At, Sy) => gr2InjEq(P, Y, X, St, Hs, At, Sy)
  rule gr2EqBy(_, _, _, _, _, _, _, _, _) => .List [owise]
  rule gr2InjEq(P:KorePattern, `kore'App`(F:KoreSymbolId, `kore'Sorts`(A:KoreSort, `kore'Sorts`(B:KoreSort, .KoreSorts)), `kore'Patterns`(T:KorePattern, .KorePatterns)), U:KorePattern, St, Hs, At, Sy)
    => gr2InjItem(sameReadTerm(At, T, U) andBool A ==K B, P, T)
    requires gr2InjOnly(Sy, At, F) andBool gr2Ground(A) andBool gr2Ground(B) andBool gr2Term(T) andBool gr2Term(U)
             andBool notBool gr2InstIn(T, F, `kore'Sorts`(A, `kore'Sorts`(B, .KoreSorts)))
             andBool notBool gr2InstIn(U, F, `kore'Sorts`(A, `kore'Sorts`(B, .KoreSorts)))
             andBool gr2StatedMention(St, F, `kore'Sorts`(A, `kore'Sorts`(B, .KoreSorts))) ==Int 1
             andBool notBool gr2RulesMention(Hs, F, `kore'Sorts`(A, `kore'Sorts`(B, .KoreSorts)))
             andBool notBool subBelow(A, B) in theoryClosure(At)
  rule gr2InjEq(_, _, _, _, _, _, _) => .List [owise]
  rule gr2InjItem(true, P:KorePattern, _) => ListItem(injEqSame(P))
  rule gr2InjItem(false, P:KorePattern, T:KorePattern) => ListItem(injEqAt(P, T))
  rule gr2NextBy(true, P:KorePattern, Q:KorePattern) => ListItem(nextImp(P, Q))
  rule gr2NextBy(false, _, _) => .List
  rule gr2IsInj(At, `kore'App`(F:KoreSymbolId, _:KoreSorts, _:KorePatterns)) => injAttr(At, F)
  rule gr2IsInj(_, _) => false [owise]
  rule gr2InjOnly(Sy, At, F:KoreSymbolId) => injSym(Sy, At, F) andBool attrNames(attrsAt(At, F)) ==K SetItem(#token("sortInjection", "KoreId"))
    requires F in_keys(Sy)
  rule gr2InjOnly(_, _, _) => false [owise]
  rule gr2Ground(`kore'Sort'App`(_:KoreId, Ss:KoreSorts)) => gr2GroundAll(Ss)
  rule gr2Ground(_) => false [owise]   // a sort variable
  rule gr2GroundAll(.KoreSorts) => true
  rule gr2GroundAll(`kore'Sorts`(S:KoreSort, Ss:KoreSorts)) => gr2Ground(S) andBool gr2GroundAll(Ss)
  rule gr2Term(`kore'App`(_:KoreSymbolId, Ss:KoreSorts, Ps:KorePatterns)) => gr2GroundAll(Ss) andBool gr2Terms(Ps)
  rule gr2Term(\dv { S:KoreSort } ( _:KoreString )) => gr2Ground(S)
  rule gr2Term(_) => false [owise]
  rule gr2Terms(.KorePatterns) => true
  rule gr2Terms(`kore'Patterns`(P:KorePattern, Ps:KorePatterns)) => gr2Term(P) andBool gr2Terms(Ps)
  rule gr2InstIn(`kore'App`(G:KoreSymbolId, Ss:KoreSorts, Ps:KorePatterns), F:KoreSymbolId, Is:KoreSorts)
    => (G ==K F andBool (Ss ==K Is orBool notBool gr2GroundAll(Ss))) orBool gr2InstInAll(patList(Ps), F, Is)
  rule gr2InstIn(P:KorePattern, F:KoreSymbolId, Is:KoreSorts) => gr2InstInAll(subPatterns(P), F, Is) [owise]
  rule gr2InstInAll(.List, _, _) => false
  rule gr2InstInAll(ListItem(P:KorePattern) L, F:KoreSymbolId, Is:KoreSorts) => gr2InstIn(P, F, Is) orBool gr2InstInAll(L, F, Is)
  rule gr2InstInAll(ListItem(_) L, F:KoreSymbolId, Is:KoreSorts) => gr2InstInAll(L, F, Is) [owise]
  rule gr2StatedMention(.List, _, _) => 0
  rule gr2StatedMention(ListItem(stated(_, P:KorePattern, _)) L, F:KoreSymbolId, Is:KoreSorts)
    => #if gr2InstIn(P, F, Is) #then 1 #else 0 #fi +Int gr2StatedMention(L, F, Is)
  rule gr2StatedMention(ListItem(_) L, F:KoreSymbolId, Is:KoreSorts) => gr2StatedMention(L, F, Is) [owise]
  rule gr2RulesMention(.List, _, _) => false
  rule gr2RulesMention(ListItem(heldRule(_, _, L:KorePattern, R:KorePattern, _)) Hs, F:KoreSymbolId, Is:KoreSorts)
    => gr2InstIn(L, F, Is) orBool gr2InstIn(R, F, Is) orBool gr2RulesMention(Hs, F, Is)
  rule gr2RulesMention(ListItem(_) Hs, F:KoreSymbolId, Is:KoreSorts) => gr2RulesMention(Hs, F, Is) [owise]
  // The rule P => Q of sort S whose guard is \bottom{S}(): its number stated, and no other rule that
  // can stand at S of a smaller or unstated one.
  rule gr2Implied(_, .List, _, _, _, _) => false
  rule gr2Implied(At, ListItem(heldRule(.KoreSortVars, S2:KoreSort, L:KorePattern, R:KorePattern, As)) Rs, Hs, S:KoreSort, P:KorePattern, Q:KorePattern)
    => (S2 ==K S andBool sameReadTerm(At, L, P) andBool sameReadTerm(At, R, Q) andBool gr2Num(numOf(As)) >=Int 0
        andBool gr2Least(Hs, heldRule(.KoreSortVars, S2, L, R, As), S, gr2Num(numOf(As))))
       orBool gr2Implied(At, Rs, Hs, S, P, Q)
  rule gr2Implied(At, ListItem(_) Rs, Hs, S:KoreSort, P:KorePattern, Q:KorePattern) => gr2Implied(At, Rs, Hs, S, P, Q) [owise]
  rule gr2Least(.List, _, _, _) => true
  rule gr2Least(ListItem(heldRule(Vs:KoreSortVars, S2:KoreSort, L:KorePattern, R:KorePattern, As)) Rs, H:Held, S:KoreSort, N:Int)
    => (heldRule(Vs, S2, L, R, As) ==K H orBool notBool (S2 ==K S orBool notBool gr2Ground(S2)) orBool gr2Num(numOf(As)) >=Int N)
       andBool gr2Least(Rs, H, S, N)
  rule gr2Least(ListItem(_) Rs, H:Held, S:KoreSort, N:Int) => gr2Least(Rs, H, S, N) [owise]
  // A decided number: one number stated (or the 50 or 200 of no mark or owise{}() alone); -1 where
  // the number is open (several, badNum, unreadNum).
  rule gr2Num(nums(Ns:Set, _, span(Lo:Int, Hi:Int))) => Lo requires size(Ns) ==Int 1 andBool Lo ==Int Hi
  rule gr2Num(_) => -1 [owise]
  // The candidates kept where the facts are built (ctxRead).
  rule gr2Of(At) => listOr(At:Map [ gr2Key ] orDefault .List, .List)   // .List at no entry, and at an entry of no List (CASTSA; no text reaches it: the writer invariant beside idxIn)
  rule gr2Sens(.List, _) => .Set
  rule gr2Sens(ListItem(I:KItem) L, Fa) => gr2Keep(Fa, I) |Set gr2Sens(L, Fa)
  rule [gateread2-inj-eq-basis]: gr2Keep(Fa, injEqAt(P:KorePattern, T:KorePattern)) => #if someIn(Fa, T) ==K noWhy #then SetItem(P) #else .Set #fi
  rule [gateread2-inj-eq-same]: gr2Keep(_, injEqSame(P:KorePattern)) => SetItem(P)
  rule [gateread2-next-implied]: gr2Keep(Fa, nextImp(P:KorePattern, Q:KorePattern)) => #if someIn(Fa, Q) ==K noWhy #then SetItem(P) #else .Set #fi
  rule gr2Keep(_, _) => .Set [owise]
  rule ctorHold(E, I, P:KorePattern, `kore'App`(F:KoreSymbolId, .KoreSorts, Ts:KorePatterns), B:KorePattern, As)
    => E:Map [ F <- eqsAt(E, F) ListItem(written(eqn(I, F, Ts, P, B, As))) ]
  rule ctorHold(E, _, _, _, _, _) => E [owise]   // a held side headed by an injection (rule [representative-injection-side]): held by no head, the term as written stands
  // A bare \equals(A, B): where it is such an overload axiom, A = Q(T1..Tn), under overload-equal
  // an equality of Q alone, and under distinct (ovlFnEqual false) no sentence of the theory: the
  // restriction does not hold, so it states nothing; else an equality of each operand's function
  // symbol.
  rule [t330-overload-equal-read]: bareEquality(true, _, I, `kore'App`(Q:KoreSymbolId, .KoreSorts, Ts:KorePatterns), B:KorePattern, As, R:KoreSort, E)
    => #if ovlFnEqual() #then E:Map [ Q <- eqsAt(E, Q) ListItem(eqn(I, Q, Ts, \and { R } ( .KorePatterns ), B, As)) ] #else E #fi
  rule bareEquality(false, At, I, A:KorePattern, B:KorePattern, As, R:KoreSort, E)
    => addEquality(addEquality(E, At, I, \and { R } ( .KorePatterns ), A, B, As, R), At, I, \and { R } ( .KorePatterns ), B, A, As, R)
  rule bareEquality(true, _, _, _, _, _, _, E) => E [owise]   // not reached: ovlFnAxiom holds only of an application of Q
  // addEquality(E, At, I, P, X, Q, As, R): X = Q under P, held for f where X applies f. X is read
  // through andTop (section "axiom kinds", READAND): \and{S}(f(T1..Tn), \top{S}()) denotes what
  // f(T1..Tn) does, so the sentence equates f's application as the bare one would; kompile writes
  // an equation's right side so, which the \implies form above passes here as X where the left
  // side's function carries a hook (native/controls/c1841-hookeqb-t193-bool-eq-true's). Q is held
  // as written: the evaluation reads its \top operand (ev, section 7).
  rule addEquality(E, At, I, P:KorePattern, `kore'App`(F:KoreSymbolId, .KoreSorts, Ts:KorePatterns), Q:KorePattern, As, _)
    => E:Map [ F <- eqsAt(E, F) ListItem(eqn(I, F, Ts, P, Q, As)) ]
    requires fnAttr(At, F)
  rule [readand-equality-side]: addEquality(E, At, I, P:KorePattern, \and { S:KoreSort } ( Ps:KorePatterns ), Q:KorePattern, As, R:KoreSort)
    => addEquality(E, At, I, P, andTop(\and { S } ( Ps )), Q, As, R)
    requires andTop(\and { S } ( Ps )) =/=K \and { S } ( Ps )
  rule addEquality(E, _, _, _, _, _, _, _) => E [owise]

  // The sentences this definition does not read that apply a symbol: each stated axiom that is
  // no equation axiom, no equality above, no fact factOf reads (section 3) and no simplification
  // axiom (a claim, kk:t217-simp-ens); the symbols each applies (cxUnread, the first Set senClass
  // gives, below). An uncovered application of such a symbol is unsupported(unsupported:eq-off-form): the
  // sentence may state something of it. readAxiom is the test.

  // A written equation between constructor terms (equalitiesOf, ctorEqForm) is read in each of its
  // three forms; ctorEqForm is the one test of both places. An operand addEquality holds through
  // andTop (READAND) is read through it here too, so a sentence is read exactly where a reader
  // holds it: both operands of a bare equality, and the right one under \implies. The left one
  // under \implies is read as written, as eqsOf and eqDefines read it (t12's key), and through
  // andTop where it is written \and(t, \top) (UNREADEQ2 (ii), leftAndTop).
  // UNREADEQ2 (ii): a left side \and(t, \top) is read where t is (leftAndTop; equalitiesOf holds
  // t's side through impEquality, rule [unreadeq2-left-and-top-equality]).
  rule readAxiom(\implies { _:KoreSort } ( P:KorePattern , \equals { _:KoreSort , _:KoreSort } ( A:KorePattern , B:KorePattern ) ), At, Sy)
    => (fnApp(A, At) orBool (leftAndTop(A) andBool fnApp(andTop(A), At)) orBool fnApp(B, At) orBool ctorEqForm(Sy, At, P, A, B)
        orBool iteTrueEq(Sy, At, A, B) orBool iteTrueEq(Sy, At, B, A)) orElseBool iteTrue(At, Sy, P, A, B)
  // ITEINST2: a sentence of KEQUAL.ite at a ground instance, in this form alone, decided true of the
  // conditional (iteTrue, section 9) adds no value and is read: no reader holds it, and none needs to.
  // One not decided true stays unread, so the symbols it applies stay in U as before.
  // SINGLESA3's iteTrueEq (rule t336-ite-sentence-true) is a second test of the same claim, a
  // sentence true of the hook's value at every valuation: its conclusion so is true whatever the
  // premise, so the \implies holds too. Each test is sound alone, so a sentence either decides true
  // is read; neither test is narrowed by the other (RESTACK5 merge of kdbatch4 with ITEINST2).
  rule readAxiom(\equals { _:KoreSort , R:KoreSort } ( A:KorePattern , B:KorePattern ), At, Sy)
    => fnApp(A, At) orBool fnApp(B, At) orBool ctorEqForm(Sy, At, \and { R } ( .KorePatterns ), A, B)
       orBool iteTrueEq(Sy, At, A, B) orBool iteTrueEq(Sy, At, B, A)
       orBool dvNamedEq(At, Sy, A, B)   // GATEREAD: a \dv equation naming a constant, held by ctorEquality (rule [gateread-dv-ctor-hold])
  // AUDIT4: the conclusion \and(\equals(A, B), \top) read as the equality (impBody), exactly where
  // equalitiesOf holds it: under \implies as the bare form is held, both operands through andTop
  // and the constructor equation under the premise P (no equation axiom holds f's left side here,
  // so it is read where addEquality holds it).
  rule readAxiom(\implies { _:KoreSort } ( P:KorePattern , \and { S:KoreSort } ( Ps:KorePatterns ) ), At, Sy)
    => impRead(impBody(\and { S } ( Ps )), P, At, Sy)
    requires isEquality(impBody(\and { S } ( Ps )))
  rule impRead(\equals { _:KoreSort , _:KoreSort } ( A:KorePattern , B:KorePattern ), P:KorePattern, At, Sy)
    => fnApp(A, At) orBool fnApp(B, At) orBool ctorEqForm(Sy, At, P, A, B)
  rule impRead(_, _, _, _) => false [owise]   // not reached: the rules above ask isEquality
  // CONJREAD: a conclusion read by its parts (rule [conclusion-parts-equality]) is read where every
  // part is, each as AUDIT4's form is (impRead under the part's premise), exactly where
  // equalitiesOf holds it. A part no reader takes (no function symbol's application and no
  // constructor equation) leaves the sentence unread, as one written alone would be.
  rule [conclusion-parts-read]: readAxiom(\implies { R:KoreSort } ( P:KorePattern , Q:KorePattern ), At, Sy)
    => partsRead(impPartsOf(R, P, Q), At, Sy)
    requires impSplit(R, P, Q)
  rule partsRead(impParts(.List), _, _) => true
  rule partsRead(impParts(ListItem(impPart(P:KorePattern, Q:KorePattern)) L), At, Sy)
    => impRead(Q, P, At, Sy) andBool partsRead(impParts(L), At, Sy)
  rule partsRead(_, _, _) => false [owise]   // not reached: impSplit asks impPartsOk
  // A bare \and of closed equality forms (rule [bare-conjunction-sentences]): read where each
  // conjunct is, as closedRead reads it alone.
  rule conjRead(.List, _, _) => true
  rule conjRead(ListItem(C:KorePattern) L, At, Sy) => closedRead(C, C, At, Sy) andBool conjRead(L, At, Sy)
  rule conjRead(_, _, _) => false [owise]   // not reached: conjNoTop lists patterns
  // UNREADEQ2 (i) and (iii): a sentence behind a top-level \forall prefix or an \and with \top is
  // read where its φ (closedSen) is, exactly as equalitiesOf holds it (closedEquality): a bare
  // \equals as the bare form, an \implies as AUDIT4's form (impRead, both operands through andTop).
  // Any other φ is read only where the sentence as written is a fact (factOf reads no \forall).
  rule readAxiom(\forall { T:KoreSort } ( X:KoreElemVar , Q:KorePattern ), At, Sy)
    => closedRead(closedSen(\forall { T } ( X , Q )), \forall { T } ( X , Q ), At, Sy)
  rule readAxiom(\and { S:KoreSort } ( Ps:KorePatterns ), At, Sy)
    => closedRead(closedSen(\and { S } ( Ps )), \and { S } ( Ps ), At, Sy)
  rule closedRead(\equals { S:KoreSort , R:KoreSort } ( A:KorePattern , B:KorePattern ), _, At, Sy)
    => readAxiom(\equals { S , R } ( A , B ), At, Sy)
  rule closedRead(\implies { _:KoreSort } ( P:KorePattern , Q:KorePattern ), _, At, Sy)
    => impRead(impBody(Q), P, At, Sy)
    requires isEquality(impBody(Q))
  rule closedRead(\implies { R:KoreSort } ( P:KorePattern , Q:KorePattern ), _, At, Sy)
    => partsRead(impPartsOf(R, P, Q), At, Sy)
    requires impSplit(R, P, Q)
  rule closedRead(\and { S:KoreSort } ( Ps:KorePatterns ), _, At, Sy)
    => conjRead(conjNoTop(\and { S } ( Ps )), At, Sy)
    requires conjSens(conjNoTop(\and { S } ( Ps )), At, Sy)
  rule closedRead(_, P:KorePattern, _, _) => factOf(noFacts(), P) =/=K noFacts() [owise]
  // C446: an axiom whose pattern is \top{R}() is read, whatever attributes it carries. \top{R}()
  // denotes the whole carrier of R at every valuation of every model (introduction-to-matching-
  // logic.tex:679-681), so every structure satisfies the sentence: the theory with it has exactly
  // the models of the theory without it. It states no fact, constrains no symbol's value and no
  // carrier, and cannot leave the text no model, so nothing of it is left for a reader to take, and
  // kore.k knows all it says. Its attributes are read where they are read on any axiom (section 18:
  // symbol-overload{}() names t401's out-of-scope symbols from every axiom's attributes, c446).
  // Counted unread, it was a sentence that "may leave the text no model" for the split gate, which
  // from the 2026-12-01 ruling on CONDNF3's measure (a) until P3CUT5 held every unread sentence as
  // bearing (rule [t423-condnf-unread]), and c446's split at inj{S,T}(a) answered the fact's ticket; UNSTG4
  // reached c446's end under the per-sentence test, which \top{R}() met nothing of.
  rule [c446-top-axiom-read]: readAxiom(\top { _:KoreSort } ( ), _, _) => true
  rule readAxiom(P:KorePattern, _, _) => factOf(noFacts(), P) =/=K noFacts() [owise]
  rule fnApp(`kore'App`(F:KoreSymbolId, .KoreSorts, _:KorePatterns), At) => fnAttr(At, F)
  rule fnApp(_, _) => false [owise]
  // An application of a function symbol that carries no hook: an equation axiom of it defines its
  // value (section 6, equalitiesOf). No hook in hook's form (hookForm, kore-theory.k): the head in
  // another form states nothing (a8's ruling ATTRFORM-2 of 2026-12-15), and hookHead below reads the
  // same predicate, so a function symbol is exactly one of the two.
  rule eqDefines(`kore'App`(F:KoreSymbolId, .KoreSorts, _:KorePatterns), At)
    => fnAttr(At, F) andBool notBool hookForm(At, F)
  rule eqDefines(_, _) => false [owise]
  rule noFacts() => facts(.Set, .Set, .Set, .Map, .Map)
  rule symsIn(`kore'App`(F:KoreSymbolId, _:KoreSorts, Ps:KorePatterns)) => SetItem(F) |Set symsInAll(patList(Ps))
  rule symsIn(P:KorePattern) => symsInAll(subPatterns(P)) [owise]
  rule symsInAll(.List) => .Set
  rule symsInAll(ListItem(P:KorePattern) L) => symsIn(P) |Set symsInAll(L)

  // SENTCLASS: each stated sentence of the scope is classified once, here, by the readers that hold
  // it, and carries what the gates ask of it (senClass, one walk of the stated List). A
  // simplification axiom (a claim, kk:t217-simp-ens) is in neither of the gate's Lists and applies
  // no symbol of cxUnread. Every other sentence is tested once by readAxiom (the evaluation's
  // readers: an equation axiom, an equality, a fact factOf reads; not read, its symbols are
  // cxUnread's), and once by gateRead (rule [t423-condnf-ctor-combined], below) or P in Rd, which
  // divide the gate's Lists:
  //   - the sentences no reader takes in the gate's sense, each as unreadSen(Vs, P, As, I) (section
  //     5b's split reads them, rule [t423-condnf-unread]): those readAxiom does not take, less the
  //     overload axioms section 3b reads (ovlAxiom, recorded by factsOf through ovlRecord: the
  //     matcher reads them, rules [t197-overload-equal] and
  //     [t407-overload-equal-covered-only-uncovered]) and the sentences section 3b's ovlInvRecord
  //     reads (Rd, ovlInvSens: t332's overload axiom and no-junk sentence, which the matcher reads,
  //     rules [t332-overload-preimage] and [t332-terms-only]); cxUnread keeps their symbols (its
  //     readers ask whether a sentence other than an equation applies a symbol). One exception, in
  //     the gate's Lists only (rule [t423-condnf-ctor-combined]): every read constructor equation,
  //     and every equation at a hooked function's application (READHOOK), is among the unread ones.
  //     A sentence ovlInvRecord reads (Rd) is no constructor equation (an overload axiom carries
  //     symbol-overload{}(), a no-junk sentence is no equality), so it is a read one whatever
  //     gateRead says;
  //   - the others, those a reader takes, each as readSen(P, I) (section 5b's closure reads them,
  //     rule [t423-condnf-closure]).
  // The cxSens List is the unread ones, then the read ones, each in the stated List's order.
  // I (senInfo) is what the gates read of P, each computed once here rather than at every split and
  // every evaluation that asks: the symbols P applies (symsIn), its sorts as rule [t423-condnf-unread]
  // reads them (factSorts) and as the element closure reads them (elemFactSorts, rule
  // [t423-condnf-closure-sorts]), whether it writes a sort variable (termSortVars), and whether it
  // is a constructor equation (ctorEqAx, which ccCx and offSyms read). Each is a function of P, its
  // attributes, the attribute map and the symbols alone. The symbol map is the signature's and no
  // later rule writes it; the attribute map the facts hold (cxAt) has the keys sections 3b, 5b and
  // 16 add after this point (ovlNjKey, attrIdx(ovlInvIdx), schemaKey(..), subPairsKey, cplKey),
  // which ctorEqAx reads none of (it reads KORE names, the bare, named and hook indexes and
  // dvNamedKey), so ctorEqAx has one value at both maps.
  rule senInfoOf(P:KorePattern, As, At, Sy)
    => senInfo(symsIn(P), factSorts(Sy, P), elemFactSorts(Sy, P), termSortVars(P) =/=K .Set, ctorEqAx(P, As, At, Sy))
  rule senClass(.List, _, _, _) => senCls(.Set, .List, .List)
  rule senClass(ListItem(stated(_, _:KorePattern, As:List)) L:List, At:Map, Sy:Map, Rd:Set) => senClass(L, At, Sy, Rd)
    requires claimAttr(As)
  rule senClass(ListItem(stated(Vs:KoreSortVars, P:KorePattern, As:List)) L:List, At:Map, Sy:Map, Rd:Set)
    => senRead(Vs, P, As, readAxiom(P, At, Sy), senInfoOf(P, As, At, Sy), At, Sy, Rd, senClass(L, At, Sy, Rd))
    requires notBool claimAttr(As)
  rule senClass(ListItem(_) L, At, Sy, Rd) => senClass(L, At, Sy, Rd) [owise]
  rule senRead(Vs:KoreSortVars, P:KorePattern, As, R:Bool, senInfo(Fs, Ts, Es, V:Bool, C:Bool), At, Sy, Rd, Cl)
    => senPut(Vs, P, As, R, gateRead(R, C, P, As, At, Sy) orBool (P in Rd), senInfo(Fs, Ts, Es, V, C), Cl)
  rule senRead(_, _, _, _, _, _, _, _, Cl) => Cl [owise]   // not reached: senInfoOf gives a senInfo
  rule senPut(_, P:KorePattern, _, true, true, I:SenInfo, senCls(U, Us, Ks)) => senCls(U, Us, ListItem(readSen(P, I)) Ks)
  rule senPut(_, P:KorePattern, _, false, true, senInfo(Fs, Ts, Es, V:Bool, C:Bool), senCls(U, Us, Ks))
    => senCls(Fs |Set U, Us, ListItem(readSen(P, senInfo(Fs, Ts, Es, V, C))) Ks)
  rule senPut(Vs:KoreSortVars, P:KorePattern, As, true, false, I:SenInfo, senCls(U, Us, Ks)) => senCls(U, ListItem(unreadSen(Vs, P, As, I)) Us, Ks)
  rule senPut(Vs:KoreSortVars, P:KorePattern, As, false, false, senInfo(Fs, Ts, Es, V:Bool, C:Bool), senCls(U, Us, Ks))
    => senCls(Fs |Set U, ListItem(unreadSen(Vs, P, As, senInfo(Fs, Ts, Es, V, C))) Us, Ks)
  rule senPut(_, _, _, _, _, _, Cl) => Cl [owise]   // not reached: senClass gives a cls
  // A read constructor equation in the gate (k-rust-a8's rulings (b) of 2026-11-30, READCTOR3, and
  // its widening, READCTOR4). The gate's promise (section 5b, rules [t423-condnf-unread] and
  // [t423-condnf-closure]) is about what kore.k uses to decide the split's fact, not about what it
  // parses. kore.k holds a written equation between constructor terms (section 6, ctorEquality) as
  // an equality of its left head and uses it for one thing: the value of an application of that
  // head at a term the evaluation builds (section 7, writtenVal). It derives nothing from it at a
  // term the step does not evaluate, nor together with another sentence. Two ways it decides the
  // fact a split rests on while kore.k does not use it there: with another read sentence, as
  // p(d1) = k(a), p(d2) = k(b) and d1 = d2 give k(a) = k(b), and the matcher, asked whether k(b)
  // meets k(a), never evaluates p or d1 (c1222); and alone, through the split's own terms, as
  // k(a) = e the only sentence, k(a) => c at the start e: e is k(a)'s element in every model, and
  // kore.k evaluates the state e, never the left side k(a) (c1287; k(a) = k(b) at the start k(b) is
  // the same, c1286). Both are one condition: the equation applies a symbol, or is written at a
  // sort, in the gate's closed set, which starts from L's and T's symbols and sorts and grows by the
  // read sentences (factRel, elemClose). So the equation is counted in the gate as a sentence kore.k
  // does not read: it is an unreadSen item, and rule [t423-condnf-unread] tests it against the closed
  // set as any other sentence there, (i) and (ii). Being no readSen item, it no longer grows the
  // set, and that changes no verdict: on a chain of read sentences from L and T, the first
  // constructor equation the chain reaches meets the set the sentences before it built, which lies
  // within the set built without it, and so it already bears there. Where it meets nothing of the
  // set, no symbol or sort it constrains is one the fact reads, through any chain of read
  // sentences, and it decides nothing of the fact. It stays in use for evaluating terms:
  // ctorEquality, readAxiom and cxUnread (the evaluation's test) are unchanged. The test
  // reads the sentence's form only, through readAxiom's value R and ctorEqAx's C, each computed
  // once for the sentence (senClass, above). An overload axiom (symbol-overload{}()) is no such equation
  // (ctorEquality holds none).
  rule [t423-condnf-ctor-combined]: gateRead(R:Bool, C:Bool, P:KorePattern, As, At, Sy)
    => (R orBool ovlAxiom(facts(.Set, .Set, .Set, At, Sy), P, As)) andBool notBool C
       andBool notBool hookEqAx(P, As, At, Sy)
  // READHOOK: an equation at a hooked function's application is counted among the unread too. A
  // sentence is read in the gate's sense where what it states is what kore.k decides with it: an
  // equation f(..) = t at a function f that carries no hook defines f's value at those arguments
  // (eqDefines), and every model's f is whatever the equations make it, so all it states is f's
  // value, which kore.k computes where a step needs it. A hooked function's value is not the text's
  // to define: the hook fixes it (kk:t405-hook-attribute), so an equation at its application defines
  // nothing and states a relation between that fixed value and the other side, which can constrain
  // the carriers and the other symbols. el(a) = el(b) at L = LIST.List over E holds exactly where
  // a = b, since one-element sequences are the same exactly where their elements are
  // (native/controls/c5784-readhook-element-equal-decides), and \forall X Y:L. cat(X, Y) =
  // cat(Y, X) holds exactly where E has at most one element (c5782-p3cut5-list-commute-decides). So
  // such an equation is held as a sentence that may bear, and rule [t423-condnf-unread] tests it as
  // any other unread one. Where one side's head is an unhooked function the equation defines that
  // function's value and stays read; where it is true of the hook's value at every valuation (an
  // ite sentence decided true: iteTrueEq, iteTrue, section 9) it states nothing and stays read. The
  // other readers of the equation (equalitiesOf, the hook evaluation's check of a written equation,
  // hbFalseIn) are unchanged.
  rule [readhook-hook-eq-unread]: hookEqAx(P:KorePattern, As, At, Sy)
    => notBool ovlAttrIn(As) andBool hookEqShape(P, At, Sy)
  rule hookEqShape(\implies { _:KoreSort } ( P:KorePattern , \equals { _:KoreSort , _:KoreSort } ( A:KorePattern , B:KorePattern ) ), At, Sy)
    => hookEqForm(At, Sy, A, B) andBool notBool iteTrue(At, Sy, P, A, B)
  rule hookEqShape(\equals { _:KoreSort , _:KoreSort } ( A:KorePattern , B:KorePattern ), At, Sy)
    => hookEqForm(At, Sy, A, B)
  rule hookEqShape(\implies { R:KoreSort } ( P:KorePattern , \and { S:KoreSort } ( Ps:KorePatterns ) ), At, Sy)
    => hookEqShape(\implies { R } ( P , impBody(\and { S } ( Ps )) ), At, Sy)
    requires isEquality(impBody(\and { S } ( Ps )))
  rule hookEqShape(\forall { T:KoreSort } ( X:KoreElemVar , Q:KorePattern ), At, Sy)
    => hookEqShape(closedSen(\forall { T } ( X , Q )), At, Sy)
    requires closedSen(\forall { T } ( X , Q )) =/=K \forall { T } ( X , Q )
  rule hookEqShape(\and { S:KoreSort } ( Ps:KorePatterns ), At, Sy)
    => hookEqShape(closedSen(\and { S } ( Ps )), At, Sy)
    requires closedSen(\and { S } ( Ps )) =/=K \and { S } ( Ps )
  // CONJREAD: a sentence read by its parts, or a bare \and of closed equality forms, is an
  // equation at a hooked function's application where any part is one, as READHOOK counts a
  // written one alone. The alternative is the mutation conjread-hook-part-unasked.
  rule [conclusion-parts-hook]: hookEqShape(\implies { R:KoreSort } ( P:KorePattern , Q:KorePattern ), At, Sy)
    => partsHook(R, impPartsOf(R, P, Q), At, Sy)
    requires impSplit(R, P, Q)
  rule hookEqShape(\and { S:KoreSort } ( Ps:KorePatterns ), At, Sy)
    => conjHook(conjNoTop(\and { S } ( Ps )), At, Sy)
    requires closedSen(\and { S } ( Ps )) ==K \and { S } ( Ps ) andBool conjSens(conjNoTop(\and { S } ( Ps )), At, Sy)
  rule hookEqShape(_, _, _) => false [owise]
  rule partsHook(_, impParts(.List), _, _) => false
  rule partsHook(R:KoreSort, impParts(ListItem(impPart(P:KorePattern, Q:KorePattern)) L), At, Sy)
    => hookEqShape(\implies { R } ( P , Q ), At, Sy) orBool partsHook(R, impParts(L), At, Sy)
  rule partsHook(_, _, _, _) => false [owise]   // not reached: impSplit asks impPartsOk
  rule conjHook(.List, _, _) => false
  rule conjHook(ListItem(C:KorePattern) L, At, Sy) => hookEqShape(C, At, Sy) orBool conjHook(L, At, Sy)
  rule conjHook(_, _, _) => false [owise]   // not reached: conjNoTop lists patterns
  rule hookEqForm(At, Sy, A:KorePattern, B:KorePattern)
    => (hookHead(andTop(A), At) orBool hookHead(andTop(B), At))
       andBool notBool (eqDefines(andTop(A), At) orBool eqDefines(andTop(B), At))
       andBool notBool (iteTrueEq(Sy, At, A, B) orBool iteTrueEq(Sy, At, B, A))
  rule hookHead(`kore'App`(F:KoreSymbolId, .KoreSorts, _:KorePatterns), At) => fnAttr(At, F) andBool hookForm(At, F)   // eqDefines's complement
  rule hookHead(_, _) => false [owise]
  rule ctorEqAx(P:KorePattern, As, At, Sy) => notBool ovlAttrIn(As) andBool ctorEqShape(P, At, Sy)
  // readAxiom's three forms, each by ctorEqForm alone (a function's equality is not one).
  rule ctorEqShape(\implies { _:KoreSort } ( P:KorePattern , \equals { _:KoreSort , _:KoreSort } ( A:KorePattern , B:KorePattern ) ), At, Sy)
    => ctorEqForm(Sy, At, P, A, B)
  rule ctorEqShape(\equals { _:KoreSort , R:KoreSort } ( A:KorePattern , B:KorePattern ), At, Sy)
    => ctorEqForm(Sy, At, \and { R } ( .KorePatterns ), A, B) orBool dvNamedEq(At, Sy, A, B)   // GATEREAD's \dv equation, a constructor equation for the gates
  // AUDIT4: the conclusion \and(\equals(A, B), \top) read as the equality (impBody), as
  // equalitiesOf's ctorEquality reads it: the same form with the \equals for the conjunction.
  rule ctorEqShape(\implies { R:KoreSort } ( P:KorePattern , \and { S:KoreSort } ( Ps:KorePatterns ) ), At, Sy)
    => ctorEqShape(\implies { R } ( P , impBody(\and { S } ( Ps )) ), At, Sy)
    requires isEquality(impBody(\and { S } ( Ps )))
  // UNREADEQ2 (i) and (iii): behind a top-level \forall prefix or an \and with \top, the shape of φ
  // (closedSen), as equalitiesOf's closedEquality reads it; READCTOR's \forall X. \implies(\equals(X,
  // C), \equals(A, B)) is the \implies shape above with the premise \equals(X, C).
  rule ctorEqShape(\forall { T:KoreSort } ( X:KoreElemVar , Q:KorePattern ), At, Sy)
    => ctorEqShape(closedSen(\forall { T } ( X , Q )), At, Sy)
    requires closedSen(\forall { T } ( X , Q )) =/=K \forall { T } ( X , Q )
  rule ctorEqShape(\and { S:KoreSort } ( Ps:KorePatterns ), At, Sy)
    => ctorEqShape(closedSen(\and { S } ( Ps )), At, Sy)
    requires closedSen(\and { S } ( Ps )) =/=K \and { S } ( Ps )
  // CONJREAD: a sentence read by its parts, or a bare \and of closed equality forms, is a
  // constructor equation for the gates where any part is one (each part's shape under its
  // premise, as equalitiesOf's impEquality holds it through ctorEquality), so that section 5b
  // counts it among the unread as a written one alone is ([t423-condnf-ctor-combined]). The
  // alternative, only the whole sentence's shape asked, is the mutation conjread-ctor-part-unasked.
  // Kept on by k-rust-a8's ruling of 2026-12-14 on CONJREAD (1): dropping it would decide
  // controls/c10858 (its [default_end] in place of unsupported:unstated-fact, a ticket that is no debt
  // at that Unjudged text, as at c10201) and costs a form-only branch at c10855 (\and(e,
  // \not(k(a))), empty in every model); it would also widen how constructor-equation conjuncts are
  // read, which no argument yet supports.
  rule [conclusion-parts-ctor]: ctorEqShape(\implies { R:KoreSort } ( P:KorePattern , Q:KorePattern ), At, Sy)
    => partsCtor(R, impPartsOf(R, P, Q), At, Sy)
    requires impSplit(R, P, Q)
  rule ctorEqShape(\and { S:KoreSort } ( Ps:KorePatterns ), At, Sy)
    => conjCtor(conjNoTop(\and { S } ( Ps )), At, Sy)
    requires closedSen(\and { S } ( Ps )) ==K \and { S } ( Ps ) andBool conjSens(conjNoTop(\and { S } ( Ps )), At, Sy)
  rule ctorEqShape(_, _, _) => false [owise]
  rule partsCtor(_, impParts(.List), _, _) => false
  rule partsCtor(R:KoreSort, impParts(ListItem(impPart(P:KorePattern, Q:KorePattern)) L), At, Sy)
    => ctorEqShape(\implies { R } ( P , Q ), At, Sy) orBool partsCtor(R, impParts(L), At, Sy)
  rule partsCtor(_, _, _, _) => false [owise]   // not reached: impSplit asks impPartsOk
  rule conjCtor(.List, _, _) => false
  rule conjCtor(ListItem(C:KorePattern) L, At, Sy) => ctorEqShape(C, At, Sy) orBool conjCtor(L, At, Sy)
  rule conjCtor(_, _, _) => false [owise]   // not reached: conjNoTop lists patterns
  // A constructor equation whose premise asks a free function symbol (k-rust-a8's ruling of
  // 2026-12-02, UNSTG4 (4): SPLITGATE2 loosened to the denotation test). The sentence
  // \forall X. \implies(\equals(X, F(..)), \equals(A, B)), read as above, where F carries
  // function{}() and neither functional{}(), total{}() nor a hook (fnSym), states no one value
  // (oneValueWhy), is applied by no other axiom of the scope, stated or rewrite, nor by the
  // start, and occurs in neither A nor B. Then:
  //   (b) it denies no model the other sentences leave: F at most one element (function{}()) and
  //       no other sentence constraining it, any model of the others becomes one of the whole text
  //       by taking F's value empty (the decided default rest, kk:t13-fn-no-equation: whether F's
  //       application is none or one element is each interpretation's), where \equals(X, F(..))
  //       fails at every X and the implication holds. The same models show it decides no fact
  //       that applies no F: the fact keeps its truth in that model.
  //   (a) no step of a branch applies it to a definite value: F occurs in no state (not in the
  //       start, in no rewrite axiom, in no other equation, and not in A or B, the values the
  //       sentence gives), so every split's terms apply no F, and where a step evaluates an
  //       application of A's head the premise asks F's value, t13's rest, a request, and the
  //       term stands (rule [t12-ctor-equation-undecided]), denoting its own element in every model.
  // So it bears at most on which branch's condition holds, and the gate reads it as a read
  // sentence (readSen, rule [t423-condnf-free-premise]); it still grows the closure. Every other
  // constructor equation stays in the gate (c1286, c1287, c2066, c2067: a premise the theory
  // decides or one kore.k does not evaluate). native/controls/c2068-kreadctor6-t12-premise-reading-bears.
  rule freePremCx(ectx(Fa, E, Q, U, Us, L), Hs, P:KorePattern) => ectx(Fa, E, Q, U, freePremSens(Us, Fa, Hs, P), L)
  rule freePremCx(Cx, _, _) => Cx [owise]
  rule freePremSens(.List, _, _, _) => .List
  rule [t423-condnf-free-premise]: freePremSens(ListItem(unreadSen(_, P:KorePattern, As, I:SenInfo)) Us, Fa, Hs, T:KorePattern) => ListItem(readSen(P, I)) freePremSens(Us, Fa, Hs, T)
    requires freePrem(Fa, P, As, Hs, T)
  rule freePremSens(ListItem(U) Us, Fa, Hs, T:KorePattern) => ListItem(U) freePremSens(Us, Fa, Hs, T) [owise]
  rule freePrem(facts(Fu, Di, In, At, Sy), P:KorePattern, As, Hs, T:KorePattern)
    => ctorEqAx(P, As, At, Sy) andBool freePremOf(facts(Fu, Di, In, At, Sy), P, Hs, T)
  rule freePrem(_, _, _, _, _) => false [owise]
  rule freePremOf(Fa, \forall { _:KoreSort } ( X:KoreElemVar , \implies { _:KoreSort } ( \equals { _:KoreSort , _:KoreSort } ( X , `kore'App`(F:KoreSymbolId, .KoreSorts, _:KorePatterns) ) ,
                     \equals { _:KoreSort , _:KoreSort } ( A:KorePattern , B:KorePattern ) ) ), Hs, T:KorePattern)
    => freePremBy(Fa, F, A, B, Hs, T)
  // EQORD round 2 (ledger (37)): the premise \equals(F(..), X), the bound variable second.
  // \equals(C, X) and \equals(X, C) denote one set at every valuation
  // (kk:t746-definedness-equality-membership [ruling] (1)), and a premise is no equation axiom's
  // conclusion of kk:t12's form (a8's ruling of 2026-12-14, corrected the same day), so the two
  // sentences hold in the same models and the argument above, (a) and (b), is the same of both. The
  // rule writes the binder X first and reads it by the rule above, keyed on the binder, never on the
  // written order. Before, the mirror was kept among the gate's unread sentences and the split kept
  // its ticket where its twin is set aside (c11793-free-premise-variable-first against
  // c11794-free-premise-variable-second). The alternative, the written order alone (mutation
  // free-premise-written-order), is kore.k before this rule.
  rule [free-premise-variable-second]: freePremOf(Fa, \forall { R:KoreSort } ( X:KoreElemVar , \implies { R2:KoreSort } ( \equals { S1:KoreSort , S2:KoreSort } ( C:KorePattern , X ) , Q:KorePattern ) ), Hs, T:KorePattern)
    => freePremOf(Fa, \forall { R } ( X , \implies { R2 } ( \equals { S1 , S2 } ( X , C ) , Q ) ), Hs, T)
    requires C =/=K X
  rule freePremOf(_, _, _, _) => false [owise]
  rule freePremBy(facts(Fu, Di, In, At, Sy), F:KoreSymbolId, A:KorePattern, B:KorePattern, Hs, T:KorePattern)
    => fnSym(Sy, At, F)
       andBool notBool symHas(At, F, #token("functional", "KoreId"))
       andBool notBool symHas(At, F, #token("total", "KoreId"))
       andBool oneValueWhy(facts(Fu, Di, In, At, Sy), F) =/=K noWhy
       andBool notBool (F in (symsIn(A) |Set symsIn(B) |Set symsIn(T)))
       andBool heldApplying(Hs, F) ==Int 1
  rule heldApplying(.List, _) => 0
  rule heldApplying(ListItem(stated(_, P:KorePattern, _)) L, F:KoreSymbolId) => #if F in symsIn(P) #then 1 #else 0 #fi +Int heldApplying(L, F)
  rule heldApplying(ListItem(heldRule(_, _, P:KorePattern, Q:KorePattern, _)) L, F:KoreSymbolId) => #if F in (symsIn(P) |Set symsIn(Q)) #then 1 #else 0 #fi +Int heldApplying(L, F)
  rule heldApplying(ListItem(_) L, F:KoreSymbolId) => 1 +Int heldApplying(L, F) [owise]   // an item of no known kind counts as applying F

  // The evaluation's context: the facts (section 3, which hold the attributes and the symbols),
  // each function symbol's equation axioms, its equalities, the symbols sentences not read
  // apply, those sentences followed by the read ones (readSen items), and the names (symString) of
  // the symbols linkReach reaches (section 7, linkCx; .Set until linkCx computes them).

  // The facts' first Set starts with t493's criterion's items (equatedOf, section 3, "the decided
  // defaults"), which only injectiveOneWay reads. A BOOL hook's own equations and equalities are
  // decided against the hook here, once (hbKeep, section 9, "a BOOL hook's own sentences"), and so
  // are a collection concatenation's own order sentences (ccKeep, section 9, HOOKEQC), and then a
  // List concatenation's other sentences by witness (hlKeep, section 9, HOOKEQ4); first of all the
  // library's own lemmas over its hooks are dropped, by the table of their forms (plKeep, section 9,
  // HOOKKEPT).
  // hbKeep reads each sentence under its equation axiom's number (KDRANKBOOL), so both lists are
  // read beside the equation axioms as written (ctxBy, Ex).
  // It holds too the items of the function's bound at an equated term (fnBoundOf, section 12, lane
  // T244STEP), read from the equation axioms as kept here (ctxWith, E), so from the one reading the
  // evaluation takes, and the symbols no stated axiom and no sentence an attribute's convention adds
  // mentions (unmentionedOf, attrMentionedOf, KDHOURS3 and KDHOURS4, beside rule
  // [t405-int-ctor-unnamed], whose test it is). The equations and the equalities as written are
  // computed once (ctxBy, Ex and Eq), and so are the facts, which section 3b's ovlInvRecord
  // completes (ctxRead) and whose record ovlInvSens reads back (ctxSens, Rd); both read the
  // sentences as written, as before T244STEP.
  // t12 restricts an equation at a ground KEQUAL.ite instance even though eqsOf
  // has no index for that instance. A smaller unconditional equation with the
  // identical application witnesses A_p in every model when every argument is
  // a singleton. Each membership then holds by reflexivity (t746). Compare the
  // entire application, including sort arguments (t454), and only decoded Bool
  // or Int literals. A partial argument need not belong even to itself.
  // The restricted implication is vacuous for every valuation, whatever its
  // right side. Omit it from both the equality and unread-sentence readers.
  // Keep its place for eqOffOf and the written list for mentions and conventions.
  rule iteLive(.List, _, _, _) => .List
  rule iteLive(ListItem(H) L, St, At, Sy)
    => ListItem(#if iteWithdrawn(H, St, At, Sy) #then withdrawnIte #else H #fi) iteLive(L, St, At, Sy)
  rule iteWithdrawn(stated(_, \implies { R:KoreSort } ( _:KorePattern , \equals { _:KoreSort , R } ( A:KorePattern , _:KorePattern ) ), As), St, At, Sy)
    => iteHead(At, Sy, A) andThenBool notBool claimAttr(As)
       andThenBool iteLiteralArgs(At, iteArgs(A))
       andThenBool (numOf(As) =/=K badNum andBool numOf(As) =/=K unreadNum)
       andThenBool iteEarlier(St, A, numOf(As))
  rule iteWithdrawn(_, _, _, _) => false [owise]
  rule iteLiteralArgs(_, .KorePatterns) => true
  rule iteLiteralArgs(At, `kore'Patterns`(\dv { S:KoreSort } ( L:KoreString ), Ts:KorePatterns))
    => (domainSort(At, S, "BOOL.Bool") orBool domainSort(At, S, "INT.Int"))
       andThenBool dvOneLit(litOf(At, S, L)) andThenBool iteLiteralArgs(At, Ts)
  rule iteLiteralArgs(_, _) => false [owise]
  rule iteEarlier(ListItem(stated(_, \implies { R:KoreSort } ( \top { R } ( ) , \equals { _:KoreSort , R } ( A:KorePattern , _:KorePattern ) ), As)) L, A:KorePattern, N)
    => (notBool claimAttr(As)
        andThenBool (numOf(As) =/=K badNum andBool numOf(As) =/=K unreadNum)
        andThenBool eqDecidedNum(numOf(As)) <Int eqDecidedNum(N)) orElseBool iteEarlier(L, A, N)
  rule iteEarlier(ListItem(_) L, A:KorePattern, N) => iteEarlier(L, A, N) [owise]
  rule iteEarlier(.List, _, _) => false
  // The equation readers take the stated axioms with each mirrored equation of an unordered f in
  // the written form (eqOriented, section 6); ctxBy keeps <stated> as written.
  rule ctxOf(St, At, Sy, S:KoreSort) => ctxOfBy(St, eqOriented(St, St, At), At, Sy, S)
  rule ctxOfBy(St, Eo, At, Sy, S:KoreSort) => ctxBy(St, At, Sy, eqsOf(Eo, 0, At, .Map), equalitiesOf(bareInstances(iteLive(Eo, Eo, At, Sy), S, At), 0, Sy, At, .Map))
  // t746 (1), Q71. A bare equality of a monomorphic function constant with a
  // closed family states equality of the entire value sets at EVERY instance.
  // For evaluation take the instance at the start sort for each parameter.
  // This works even for empty sets. It needs the fixed operand and unconditional
  // equality. Neither a premise, membership nor a rewrite implies this identity.
  // Only the evaluation index uses this representative. St retains the schema.
  rule bareInstances(.List, _, _) => .List
  // t12 gives a bare equality no rank. Preserve its attributes for
  // the equality readers and specialize only sentences of the theory.
  rule bareInstances(ListItem(stated(Vs:KoreSortVars, \equals { D:KoreSort , R:KoreSort } ( A:KorePattern , B:KorePattern ), As)) L, S:KoreSort, At)
    => ListItem(stated(Vs, \equals { D , R } ( bareOperand(At, Vs, S, B, A) , bareOperand(At, Vs, S, A, B) ), As)) bareInstances(L, S, At)
    requires Vs =/=K .KoreSortVars andThenBool sortVarsOf(S) ==K .Set andThenBool senInTheory(As)
  rule bareInstances(ListItem(H) L, S:KoreSort, At) => ListItem(H) bareInstances(L, S, At) [owise]
  rule bareOperand(At, Vs:KoreSortVars, S:KoreSort, `kore'App`(F:KoreSymbolId, .KoreSorts, .KorePatterns), Q:KorePattern)
    => bareBuilt(canonPat(At, bareSorts(Vs, S), Q), Q)
    requires fnAttr(At, F) andThenBool patSortVars(Q) =/=K .Set andThenBool freeVars(Q, .Set) ==K .Set
  rule bareOperand(_, _, _, _, Q:KorePattern) => Q [owise]
  rule bareBuilt(expd(Q:KorePattern), _) => Q
  rule bareBuilt(_, Q:KorePattern) => Q [owise]
  rule bareSorts(.KoreSortVars, _) => .Map
  rule bareSorts(`kore'SortVars`(V:KoreId, Vs:KoreSortVars), S:KoreSort) => bareSorts(Vs, S) [ V <- S ]
  rule ctxBy(St, At, Sy, Ex, Eq) => ctxWith(St, At, Sy, Ex, Eq, hlKeep(ccKeep(hbKeep(plKeep(Ex, Ex, At, Sy), Ex, At, Sy), At, Sy), Ex, At, Sy))
  rule ctxWith(St, At, Sy, Ex, Eq, E)
    => ctxRead(St, At, Sy, Ex, Eq, E, t818Record(St, ovlInvRecord(St, St, ovlLinvRecordAll(St, factsOf(St, facts(equatedOf(St, Sy, At) |Set unmentionedOf(symIds(At), mentionedOf(St) |Set attrMentionedOf(Sy, At, symIds(At))) |Set fnBoundOf(E, Sy, At, keysAmong(symIds(At), E)), .Set, .Set, At, Sy))), Ex, Eq)))
  // The forced equalities (FORCEDEQ, section 5, "forced equalities") are recorded in the facts the context holds, once
  // the facts are complete; ovlInvSens reads the facts as before.
  // GATEREAD2's sentences (gr2Sens, section 6) are read beside them, out of the unread part of cxSens.
  rule ctxRead(St, At, Sy, Ex, Eq, E, Fa) => ctxSens(St, At, Sy, Ex, Eq, E, forcedRecord(Fa, St), ovlInvSens(St, St, Fa, Ex, Eq) |Set gr2Sens(gr2Of(At), Fa))
  // A KEQUAL hook's own ground sentences are decided last, once the facts are complete (keqKeep,
  // section 9, KEQREAD): their judgement is the matcher's, which reads the facts. Complete means
  // after convCtx (section 18) has added the conventions' items, overloadNamed among them, so the
  // sift runs there (keqCx), not here (ENDKIND2, Astra NOMODEL-04: sifted here, t396's apartness was
  // read at an overload member, which rule [t396-members-left-out] excludes, and a true sentence was
  // judged false, nomodel(kk:t340-hook-eq-values) on a text with a model). The stated
  // sentences are classified once (senClass, section 6): cxUnread's symbols, then cxSens, the
  // gate's unread sentences followed by its read ones.
  rule ctxSens(St, At, Sy, Ex, Eq, E, Fa, Rd)
    => ctxCls(exFa(Fa, Ex, eqOffOf(St, 0, At, .Set)), E, hlKeep(ccKeep(hbKeep(plKeep(Eq, Ex, At, Sy), Ex, At, Sy), At, Sy), Ex, At, Sy), senClass(iteLive(St, St, At, Sy), At, Sy, Rd))
  rule ctxCls(Fa, E:Map, Q:Map, senCls(U, Us, Ks)) => ectx(Fa, E, Q, U, Us Ks, .Set)
  rule ctxCls(Fa, E:Map, Q:Map, _) => ectx(Fa, E, Q, .Set, .List, .Set) [owise]   // not reached: senClass gives a cls
  rule cxFa(ectx(Fa, _, _, _, _, _)) => Fa
  rule cxAt(ectx(facts(_, _, _, At, _), _, _, _, _, _)) => At
  rule cxSy(ectx(facts(_, _, _, _, Sy), _, _, _, _, _)) => Sy
  rule cxEx(ectx(facts(_, _, _, At, _), _, _, _, _, _)) => mapOr(At:Map [ eqAxKey ] orDefault .Map, .Map)
  rule cxEx(_) => .Map [owise]   // not reached: every ectx holds facts
  // The equation axioms as written (eqsOf, section 6), kept in the context's attribute map under
  // eqAxKey (EQPRIO). The evaluation's map E is the sifted one (hbKeep, hlKeep, keqKeep drop a
  // hooked function's axioms true of the hook), but an axiom dropped there still restricts its
  // siblings: A_p reads every smaller sibling's written premise (kk:t12-eq-priority-owise
  // [ruling.kore]), so the priority restriction's reader (section 9) reads this map.
  rule exFa(facts(Fu, Di, In, At, Sy), Ex, Off:Set) => facts(Fu, Di, In, At:Map [ eqAxKey <- Ex ] [ eqOffKey <- Off ], Sy)
  rule exFa(Fa, _, _) => Fa [owise]   // not reached: ctxRead's facts are facts(..)
  // EQPRIO2 (Astra EQPRIO-01): the places of the equation axioms eqsOf does not index. An axiom
  // \implies(P, \equals(f{S1..Sk}(T1..Tn), Q)), f a function symbol at an instance of its sort
  // parameters, is an equation axiom of that instance, one symbol per instance
  // (kk:t454-sort-parametric-hook-signature (1), [ruling.kore] (2)), so it carries the priority
  // restriction of kk:t12-eq-priority-owise [ruling.kore] among the instance's equation axioms.
  // eqsOf keys equation axioms by symbol name alone and takes none of these, so its index holds no
  // rank for them. A place missing from the index is no proof that the sentence there has no
  // smaller sibling; for these places the restriction is unread (hbRankOpen), never "restricted by
  // nothing", which only a sentence that is no equation axiom gets (t12, its 3rd bullet).
  rule eqOffOf(.List, _, _, S) => S
  rule eqOffOf(ListItem(stated(_, \implies { _:KoreSort } ( _:KorePattern ,
                 \equals { _:KoreSort , _:KoreSort } ( `kore'App`(F:KoreSymbolId, Ss:KoreSorts, _:KorePatterns) , _:KorePattern ) ), As)) L, I, At, S)
    => eqOffOf(L, I +Int 1, At, S SetItem(I))
    requires Ss =/=K .KoreSorts andBool fnAttr(At, F)
             andBool notBool claimAttr(As)
  rule eqOffOf(ListItem(_) L, I, At, S) => eqOffOf(L, I +Int 1, At, S) [owise]
  rule cxEqOff(ectx(facts(_, _, _, At, _), _, _, _, _, _)) => eqOffSet(At:Map [ eqOffKey ] orDefault .Set)
  rule cxEqOff(_) => .Set [owise]   // not reached: every ectx holds facts
  rule eqOffSet(S:Set) => S
  rule eqOffSet(_) => .Set [owise]
  rule cxEqs(ectx(_, E, _, _, _, _), F:KoreSymbolId) => eqsAt(E, F)
  rule cxEqualities(ectx(_, _, Q, _, _, _), F:KoreSymbolId) => eqsAt(Q, F)
  rule cxUnread(ectx(_, _, _, U, _, _), F:KoreSymbolId) => F in U
  rule cxSens(ectx(_, _, _, _, Us, _)) => Us

  // A function symbol the evaluation reads: declared with no sort parameters, by a symbol or a
  // hooked-symbol sentence, carrying function and no hook attribute. A term the step and the start
  // read applies these and the symbols ctorSym reads (section 2).
  // "No hook attribute" is no hook in hook's form hook{}("NAME") (hookForm, kore-theory.k): the head
  // in another form names no hook and states nothing (a8's ruling ATTRFORM-2 of 2026-12-15), so the
  // symbol is read as its twin without it (lane HOOKFORM). The keyword states nothing either
  // (kk:t405-hook-attribute [ruling.kore] (2), "kore-syntax.md gives neither keyword a meaning";
  // a8's ruling KEYWORD-UNREAD), so isPlainSym reads either keyword (kore-validate.k "signature by
  // name"). With no hook in its form the symbol is named no hook and no sentence of t405 is added;
  // what constrains the application is what constrains any function symbol's: the text's sentences,
  // read by its equations, and its attributes, among them kk:t465-total-with-function's one value at
  // a total one (t405 reason (14): "Declared total, it has exactly one value, which no sentence
  // names"). So a hooked-symbol with function{}() and hook{}() is one (N3ZERO, DEEPREVIEW K212:
  // controls c34-h0b-hook-no-name, c2422-oneticket-hook-in-premise-unread), and so is one with no
  // hook head at all, or the head in any other form (c12800, c12801), total or not (c12822 ~ c12823).
  // Before KEYWORD-UNREAD this rule read only symbol sentences, and a second disjunct
  // (stringlessTotal, N3ZERO's, widened by HOOKFORM) took a hooked-symbol that was total; a partial
  // one, a hooked-symbol constructor and a hooked-symbol function in a left side kept the gate's
  // ticket (the HOOKFORM review's HF-01). Since KEYWORD-UNREAD the first disjunct holds of every
  // symbol the second held of (totalFunction asks no sort parameters and function{}()), so the second
  // is gone. Still the gate's ticket: a function{}() symbol with a hook in hook's form that kore.k
  // does not read (hookForm; a hook K's text states no value of at a partial symbol is
  // kk:t468-rand-uuid-results's point), hook{}("") (a string, foreignHook's), and two hook attributes
  // that differ: each is hook's form.
  // Alternatives (MUTATIONS.toml): n3zero-stringless-hook-unread, hook{}() read as a hook at fnSym,
  // as before N3ZERO; hook-form-function-by-name, the hook read by name at fnSym and the equation
  // readers; hook-keyword-read, the keyword read at isPlainSym and declGate.
  rule [n3zero-stringless-hook-total]: fnSym(Sy, At, F:KoreSymbolId)
    => isPlainSym(Sy:Map [ F ] orDefault F)
       andBool fnAttr(At, F)
       andBool notBool hookForm(At, F)
    requires F in_keys(Sy)
  rule fnSym(Sy, _, F:KoreSymbolId) => false requires notBool F in_keys(Sy)
  rule fnTerm(_, _, `kore'ElemVar`(_:KoreId, _:KoreSort), B) => B
  // An application is read where its head is one the gate reads, a non-function head (ctorSym), a
  // function symbol (fnSym) or an H1 hook at a passing signature (h1Sym, kk:t405-hook-attribute; rule
  // t405-hook-anywhere: a hook read wherever it stands, its arguments read as any term here), and its
  // arguments are read
  // too. READCOST: this was written (ctorSym or fnSym) and fnTerms(Ps), or h1Sym and fnTerms(Ps)
  // (the second disjunct a function hookTerm of its own). andBool and orBool read both operands, so
  // fnTerms(Ps) was read twice at every application, and a term written n deep cost 2^n readings:
  // s^11(a), as a start or a rule's right side, ran out of polls (r14 review A, OBS-1). The two forms
  // are one value: (A and X) or (H and X) = (A or H) and X, every operand a total Bool (ctorSym,
  // fnSym and h1Sym by their in_keys pairs, fnTerms by its two rules), so no answer changes and the
  // arguments are read once, at a cost linear in the term's size.
  rule fnTerm(Sy, At, `kore'App`(F:KoreSymbolId, .KoreSorts, Ps:KorePatterns), B)
    => (ctorSym(Sy, At, F) orBool fnSym(Sy, At, F) orBool h1Sym(Sy, At, F)) andBool fnTerms(Sy, At, Ps, B)
  // \bottom in a rule's right side, at its top or under applications (KDSIDE): it denotes nothing
  // (kk:t127-rule-rhs-bottom [ruling] (1); kk:t308-rule-rhs-bottom-inside [ruling] (1), an
  // application to an argument that denotes nothing denoting nothing, kk:t10-fn-innermost (2)). ev
  // gives it no value (section 7), and an application holding it none either, whatever its other
  // arguments answer; so the rule matches and gives the configuration no successor, which
  // still exists (t127 (2), t308 (2) and (3): the result restriction, kk:t02-step-successors
  // [ruling.kore] (3)). Whether such a rule blocks a larger one, and, with no larger one matching,
  // whether the configuration is final (kk:t06-final-configuration leaves it to t03), is
  // kk:t03-applied-rule-blocks's point, which the step reads at stepEmpty (section 5, rule
  // [t06-applied-empty-not-final]) by its decided default. Read on a rule's
  // side alone (B true): a start holding \bottom is no rule's right side, and stays on its ticket.
  rule [t127-rhs-bottom-read]: fnTerm(_, _, \bottom { _:KoreSort } ( ), B) => B
  rule fnTerm(Sy, At, P:KorePattern, B) => fnOther(Sy, At, P, B) [owise]   // an injection (section 16), a \dv of a domain the hooks read (section 11)
  rule fnTerms(_, _, .KorePatterns, _) => true
  rule fnTerms(Sy, At, `kore'Patterns`(P:KorePattern, Ps:KorePatterns), B)
    => fnTerm(Sy, At, P, B) andBool fnTerms(Sy, At, Ps, B)

  // An equation's number is read from its marks exactly as a rule's is (kk:t12-eq-priority-owise
  // [ruling.kore], 5th bullet: "as kk:t02-step-successors [ruling.kore] (1) reads a rule's"):
  // owise{}() 200, priority{}("N") N, neither 50. numOf, marksOf and numOfMarks are shared with the
  // rules (section 1), so a mutation of those reaches the equations too.
  rule eqNum(eqn(_, _, _, _, _, As)) => numOf(As)
  rule anyEqNum(.List, _) => false
  rule anyEqNum(ListItem(E:EqAx) Es, M) => eqNum(E) ==K M orBool anyEqNum(Es, M)
  // Marks that state two or more numbers: the number is open among the candidates (t12, 5th
  // bullet; kk:t410-two-priority-attributes, kk:t425-eq-owise-beside-another-priority).
  rule anyEqOpen(.List) => false
  rule anyEqOpen(ListItem(E:EqAx) Es) => size(candsOf(eqNum(E))) >=Int 2 orBool anyEqOpen(Es)
  rule isNonExec(eqn(_, _, _, _, _, As)) => hasNamed(As, #token("non-executable", "KoreId"))

  // The number an equation has in the run: the reading Sg gives it where its number is open
  // (pNum, section 8), else its one candidate, or the decided default's candidate (eqDecidedNum).
  rule eqNumber(eqn(I, _, _, _, _, As), Sg)
    => {Sg[pNum(I, numEntryOf(As))] orDefault eqDecidedNum(numOf(As))}:>Int
  // The decided defaults (KDEFAULTS, k-rust-a8's ruling (A), 2026-11-27). Marks that state two or
  // more numbers leave an equation's number open among them (t12, 5th bullet); two entries rule
  // the two forms, one each, and the registry decides both, so no number of either form is open
  // and the run forks on none (numOpen). Section 1 builds the two forms apart (numOfMarks), so
  // the three rules below hold disjoint Nums: withOwise; nums of two or more numbers; any other.
  //
  // kk:t410-two-priority-attributes, parameter rule-with-two-priorities, default priority-smaller,
  // whose form is a rewrite or equation axiom whose priority attributes state two or more numbers
  // (KCore's extension of the form to equation axioms, approved by k-rust-a8, 2026-11-27): "The
  // smaller of the stated numbers holds, whatever the order of the attributes". An equation's
  // number restricts its premise as a rule's restricts its left side (kk:t12-eq-priority-owise
  // [ruling.kore]), so the one default serves both; the span's least is the least stated number
  // whatever the order of the attributes (section 1, joinSpan). owise{}() beside two or more
  // numbers is of this form with 200 among the candidates (numOfMarks adds it to the Set, as for
  // rules, kk:t424-rewrite-owise-beside-another-priority (6)). The rule [t410-priority-default-
  // equation] is ruleNum's [t410-priority-default] for equations. The alternative priority-larger
  // (mutation t410-priority-larger-taken-equation: the span's largest).
  //
  // kk:t425-eq-owise-beside-another-priority, parameter equation-owise-beside-priority, policy
  // least-candidate, picks priority-attribute (N < 200) and priority-owise (N > 200): owise{}()
  // beside priority attributes that state one number N (withOwise), whose candidates are N and
  // owise's 200. The least is N, priority-attribute's ("the priority attribute's number holds"),
  // where N < 200, and 200, priority-owise's ("owise's number holds"), where N > 200; at N = 200
  // the two agree (and numOfMarks builds no withOwise). The alternatives, each at the instances
  // where it is not the policy's pick: priority-attribute at N > 200 (mutation
  // t425-priority-attribute-taken: N) and priority-owise at N < 200 (mutation
  // t425-priority-owise-taken: 200).
  //
  // A number of one candidate is that candidate, the least of its span, with no choice to make
  // (the [owise] rule, unlabelled as ruleNum's is); t409's form (badNum) is set by class before it is
  // read here (numOpen, numNeedBy's classVals). No hypothesis of t410 or t425 is read (section 14).
  rule [t425-least-candidate-owise-pair]: eqDecidedNum(withOwise(_, Sp)) => leastOf(joinSpan(Sp, span(200, 200)))
  rule [t410-priority-default-equation]: eqDecidedNum(nums(N, _, Sp)) => leastOf(Sp) requires size(N) >=Int 2
  rule eqDecidedNum(M) => leastOf(spanOf(M)) [owise]
  // An equation whose number is open: a priority attribute of kk:t409-priority-not-numeral's form
  // (widened to equation axioms, its reason (6)). Marks stating two or more numbers
  // (kk:t410-two-priority-attributes's form, kk:t425-eq-owise-beside-another-priority's) leave none
  // open (eqDecidedNum).
  rule numOpen(E:EqAx) => eqNum(E) ==K badNum
  // An equation whose rank the priority restriction cannot read (EQPRIO): its number open
  // (numOpen) or its marks unread (unreadNum, section 1), so that which of its siblings carry a
  // smaller number is not known. The restriction's reader (hbRankBy, section 9) gives hbRankOpen
  // there, and no reader of the equation as a fact uses it then.
  rule rankUnread(E:EqAx) => numOpen(E) orBool eqNum(E) ==K unreadNum
  rule numEntryOf(As) => #if numOf(As) ==K badNum #then priorityNotNumeral() #else eqOwiseBeside() #fi
  rule numParam(eqn(I, _, _, _, _, As)) => pNum(I, numEntryOf(As))

  // ---- the forced equalities' closure (THEORYLOAD)
  // kore-step.k section 5's forced equalities (FORCEDEQ) record the closure of their seeds when the
  // context is built (ctxRead, above): G1b (a8, 2026-12-02; recorded in DECISIONS 2026-12-14), the
  // ground congruence closure, in scope and sound in every model; only its positive use is licensed
  // (a recorded pair is an equality of every model; no reader takes an absent pair as apartness).
  // Their seeds and the record are read there; the closure is computed here (fcClosure).
  // The terms U: each seed's two sides and their subterms, once each. Every seed side is an
  // application (fcWritten's fcPlain holds only at one, fcNullPair builds one), and a term is added
  // with all its application subterms, so U is closed under subterms. A term is added at its first
  // sight only (its subterms were added with it), tested by the class Map's keys rather than by a
  // scan of U; the test only saves work, a term added twice being one key of each Map.
  // The closure is kept as classes (fcCls): U, each term's class representative (Cl), each
  // representative's members (Mb), each representative's holders (Ho: the terms of U with a member
  // of the class as an argument), and the readings (Sg, below). A term starts as its own class, its
  // holders the terms that have it as an argument.
  rule fcTerms(.List, C:FcCls) => C
  rule fcTerms(ListItem(fcPair(A:KorePattern, B:KorePattern)) L, C:FcCls) => fcTerms(L, fcAddSub(B, fcAddSub(A, C)))
  rule fcTerms(ListItem(_) L, C:FcCls) => fcTerms(L, C) [owise]
  rule fcAddSub(`kore'App`(F:KoreSymbolId, Ss:KoreSorts, Ps:KorePatterns), fcCls(U:List, Cl:Map, Mb:Map, Ho:Map, Sg:Map))
    => fcAddSubs(Ps, fcCls(U ListItem(`kore'App`(F, Ss, Ps)), Cl [ `kore'App`(F, Ss, Ps) <- `kore'App`(F, Ss, Ps) ],
                            Mb [ `kore'App`(F, Ss, Ps) <- ListItem(`kore'App`(F, Ss, Ps)) ],
                            fcHolders(Ho, Ps, `kore'App`(F, Ss, Ps)), Sg))
    requires notBool (`kore'App`(F, Ss, Ps) in_keys(Cl))
  rule fcAddSub(_, C:FcCls) => C [owise]
  rule fcAddSubs(.KorePatterns, C:FcCls) => C
  rule fcAddSubs(`kore'Patterns`(P:KorePattern, Ps:KorePatterns), C:FcCls) => fcAddSubs(Ps, fcAddSub(P, C))
  rule fcHolders(Ho:Map, .KorePatterns, _) => Ho
  rule fcHolders(Ho:Map, `kore'Patterns`(P:KorePattern, Ps:KorePatterns), T:KItem) => fcHolders(Ho [ P <- fcMembers(Ho, P) ListItem(T) ], Ps, T)
  // The closure. What is recorded is { forcedEq(A, B) | A, B in U, A =/=K B, A ~ B }, ~ the least
  // congruence on U holding the seeds: the least relation on U that is an equivalence, holds each
  // seed, and holds f(s1, .., sn) ~ f(t1, .., tn) at one sort arguments wherever si ~ ti for each i
  // (U is closed under subterms, so each si and ti is in U). That relation is unique (an
  // intersection of such relations is one), so any way of computing it records the same Set; THEORYLOAD
  // changed only the way. A term's reading (fcSig) is its head, its sort arguments and its
  // arguments' representatives; two terms read alike are congruent under the classes of the moment.
  //   1. Every term of U is read once and stored under its reading (Sg). Two distinct terms of U
  //      are not read alike while every class is one term, so this merges nothing.
  //   2. The merges are made one at a time (fcRun), from the head of one List that starts as the
  //      seeds: a merge found while terms are read again is put at its head (forcedeq-congruence),
  //      so it is made before the seeds still waiting. The result does not depend on that order: the
  //      argument below reads no order of the merges, and ~ is one relation whatever order computes
  //      it (R15TL2-01). A merge joins the two terms' representatives; if they are one, nothing;
  //      else the smaller class's members
  //      move into the larger (union by size), the larger's holders gain the smaller's, and the
  //      smaller's holders are read again against the new classes (fcRead). A term read again is
  //      stored under its new reading, or, where a term is stored under it already, the two are
  //      queued to merge (rule forcedeq-congruence).
  //   3. Each class gives its pairs of distinct members, both ways (fcClose).
  // Every merge is a seed or two terms read alike, whose arguments are one class each: within ~, by
  // induction on the merges. Whenever no merge is queued, each term's reading under the classes of
  // the moment is a key of Sg whose term is in the term's class. After step 1 it holds. A merge
  // changes the reading only of a term with an argument among the moved members, that is a holder
  // of the moved class, and each of those is read again: stored under its new reading, or queued
  // with the term stored there and then merged with it. A term not read again keeps its reading, and
  // the term stored under it stays in its class, since classes only grow. So when the queue is
  // empty, two terms read alike share a key whose term is in both their classes: the classes are
  // closed under congruence, are an equivalence, and hold the seeds, so they hold all of ~. A key
  // read before a merge names a representative that has since moved; that one is no one's
  // representative again, so no later reading equals the key and it gives no merge.
  // Cost: a term is read again only when the class of one of its arguments' members moves, and a
  // member moves only into a class at least as large as its own, so at most log |U| times. The bound
  // is per argument position, not per term: fcHolders lists a term in a class's holders once per
  // argument it has there (p(a, a) stands twice in a's holders, and after a = c p(a, c) stands twice
  // in the joined class's, fcInto concatenating the two Lists), so a move reads it once per such
  // entry; the second reading finds the key the first stored and queues a merge of the term with
  // itself, which fcJoin's first rule drops. That gives at most (the sum of the arities over U) times
  // log |U| readings in all, whatever the depth of the terms; the entries are moved, never copied, so
  // nothing compounds (review r15 pre-theoryload2, R15TL2-02). (R15TL-01: the rounds this replaced
  // read all of U once per level of congruence, so c = d, f^n(c) = e, k(f^n(d)) = b reached the poll
  // bound at n = 288. Reading U with subterms first does not cure that by itself: a merge that moves
  // the class of a term read earlier leaves its holders' readings stale until a further round, and a
  // text in which the class read later is the larger at every level needs a round per level.) What
  // is left is the output: a class of k terms gives k(k - 1) pairs, which a text writing k terms
  // equal in one class states. The size test of a merge (fcInto) only chooses which class moves; the
  // classes made are the same either way.
  // The classes are kept (fcClassesOf) for the derived one-value facts (kore-step.k, "derived
  // one-value facts"); the pairs are fcClose's, as before.
  rule fcClassesOf(Seeds:List) => fcStart(Seeds, fcTerms(Seeds, fcCls(.List, .Map, .Map, .Map, .Map)))
  rule fcStart(Seeds:List, C:FcCls) => fcRead(Seeds, C, fcTermsOf(C))
  rule fcClose(fcCls(U:List, _, Mb:Map, _, _)) => fcPairsOf(U, Mb, .Set)
  rule fcClose(_) => .Set [owise]   // not reached: fcRead gives an fcCls
  rule fcTermsOf(fcCls(U:List, _, _, _, _)) => U
  rule fcTermsOf(_) => .List [owise]   // not reached: every FcCls is an fcCls
  // reading terms: the merges queued, the classes, the terms left to read
  rule fcRead(W:List, C:FcCls, .List) => fcRun(W, C)
  rule fcRead(W:List, fcCls(U:List, Cl:Map, Mb:Map, Ho:Map, Sg:Map), ListItem(`kore'App`(F:KoreSymbolId, Ss:KoreSorts, Ps:KorePatterns)) L:List)
    => fcReadBy(W, fcCls(U, Cl, Mb, Ho, Sg), L, `kore'App`(F, Ss, Ps), fcSig(F, Ss, fcReps(Ps, Cl)))
  rule fcRead(W:List, C:FcCls, ListItem(_) L:List) => fcRead(W, C, L) [owise]   // not reached: U holds applications only
  rule [forcedeq-congruence]: fcReadBy(W:List, fcCls(U:List, Cl:Map, Mb:Map, Ho:Map, Sg:Map), L:List, T:KorePattern, K:FcSig)
    => fcRead(ListItem(fcMerge(T, Sg [ K ] orDefault T)) W, fcCls(U, Cl, Mb, Ho, Sg), L)
    requires K in_keys(Sg)
  rule fcReadBy(W:List, fcCls(U:List, Cl:Map, Mb:Map, Ho:Map, Sg:Map), L:List, T:KorePattern, K:FcSig)
    => fcRead(W, fcCls(U, Cl, Mb, Ho, Sg [ K <- T ]), L) [owise]
  // merging: the merges queued (a seed's sides, or two terms read alike), the classes
  rule fcRun(.List, C:FcCls) => C
  rule fcRun(ListItem(fcPair(A:KorePattern, B:KorePattern)) W:List, fcCls(U:List, Cl:Map, Mb:Map, Ho:Map, Sg:Map))
    => fcJoin(W, fcCls(U, Cl, Mb, Ho, Sg), Cl [ A ] orDefault A, Cl [ B ] orDefault B)
  rule fcRun(ListItem(fcMerge(A:KItem, B:KItem)) W:List, fcCls(U:List, Cl:Map, Mb:Map, Ho:Map, Sg:Map))
    => fcJoin(W, fcCls(U, Cl, Mb, Ho, Sg), Cl [ A ] orDefault A, Cl [ B ] orDefault B)
  rule fcRun(ListItem(_) W:List, C:FcCls) => fcRun(W, C) [owise]   // not reached: the seeds are pairs
  rule fcJoin(W:List, C:FcCls, R:KItem, R) => fcRun(W, C)
  rule fcJoin(W:List, fcCls(U:List, Cl:Map, Mb:Map, Ho:Map, Sg:Map), R:KItem, Q:KItem)
    => fcInto(W, fcCls(U, Cl, Mb, Ho, Sg), R, Q, fcMembers(Mb, R), fcMembers(Mb, Q)) [owise]
  rule fcInto(W:List, fcCls(U:List, Cl:Map, Mb:Map, Ho:Map, Sg:Map), R:KItem, Q:KItem, Lr:List, Lq:List)
    => fcRead(W, fcCls(U, fcRelabel(Cl, Lr, Q), Mb [ Q <- Lq Lr ] [ R <- undef ],
                       Ho [ Q <- fcMembers(Ho, Q) fcMembers(Ho, R) ] [ R <- undef ], Sg), fcMembers(Ho, R))
    requires size(Lr) <=Int size(Lq)
  rule fcInto(W:List, fcCls(U:List, Cl:Map, Mb:Map, Ho:Map, Sg:Map), R:KItem, Q:KItem, Lr:List, Lq:List)
    => fcRead(W, fcCls(U, fcRelabel(Cl, Lq, R), Mb [ R <- Lr Lq ] [ Q <- undef ],
                       Ho [ R <- fcMembers(Ho, R) fcMembers(Ho, Q) ] [ Q <- undef ], Sg), fcMembers(Ho, Q)) [owise]
  rule fcRelabel(Cl:Map, .List, _) => Cl
  rule fcRelabel(Cl:Map, ListItem(T) L:List, R:KItem) => fcRelabel(Cl [ T <- R ], L, R)
  // a representative's List (members or holders); none where it has none
  rule fcMembers(Mb:Map, R:KItem) => fcList(Mb [ R ] orDefault .List)
  rule fcList(L:List) => L
  rule fcList(_) => .List [owise]
  // an argument's class representative; an argument outside U (none: U is closed under subterms)
  // is read as itself, so it is alike only with itself
  rule fcReps(.KorePatterns, _) => .List
  rule fcReps(`kore'Patterns`(P:KorePattern, Ps:KorePatterns), Cl:Map) => ListItem(Cl [ P ] orDefault P) fcReps(Ps, Cl)
  // The pairs: each class's members, at its representative (a term that is none has no members).
  // A class's pairs are its halves' pairs and the pairs across the halves, both ways, and so on
  // down to one member against one: the members are distinct terms, so every pair is of two
  // distinct ones, and each is built once. A Set's union copies and orders both operands, so the
  // pairs are joined by halves, never one at a time into a growing Set (a class of 161 terms,
  // 25,760 pairs, took 110 s that way though its polls were few).
  rule fcPairsOf(.List, _, Acc:Set) => Acc
  rule fcPairsOf(ListItem(T) L:List, Mb:Map, Acc:Set) => fcPairsOf(L, Mb, Acc |Set fcClassPairs(fcMembers(Mb, T)))
  rule fcClassPairs(L:List) => fcHalves(fcLeft(L), fcRight(L)) requires size(L) >=Int 2
  rule fcClassPairs(_) => .Set [owise]   // one member or none: no pair
  rule fcHalves(X:List, Y:List) => fcClassPairs(X) |Set fcClassPairs(Y) |Set fcCross(X, Y)
  // the pairs across two disjoint parts, both ways
  rule fcCross(ListItem(A:KorePattern), Y:List) => fcRow(A, Y)
  rule fcCross(X:List, Y:List) => fcCrossBy(fcLeft(X), fcRight(X), Y) requires size(X) >=Int 2
  rule fcCross(_, _) => .Set [owise]   // no member, or one that is no term (not reached: members are terms)
  rule fcCrossBy(X1:List, X2:List, Y:List) => fcCross(X1, Y) |Set fcCross(X2, Y)
  rule fcRow(A:KorePattern, ListItem(B:KorePattern)) => SetItem(forcedEq(A, B)) |Set SetItem(forcedEq(B, A))
  rule fcRow(A:KorePattern, Y:List) => fcRowBy(A, fcLeft(Y), fcRight(Y)) requires size(Y) >=Int 2
  rule fcRow(_, _) => .Set [owise]   // no member, or one that is no term (not reached: members are terms)
  rule fcRowBy(A:KorePattern, Y1:List, Y2:List) => fcRow(A, Y1) |Set fcRow(A, Y2)
  rule fcLeft(L:List) => range(L, 0, size(L) /Int 2)                    // the first ceil(n/2)
  rule fcRight(L:List) => range(L, size(L) -Int size(L) /Int 2, 0)      // the last floor(n/2)

  // ---------------------------------------------------------------- 7. evaluation
  //
  // ev(Cx, Sg, Stk, Th, P): the value of the pattern P at the valuation Th (a Map from element
  // variables to values), under the readings Sg (section 8), with Stk the applications being
  // evaluated around it. A value is a ground term the step reads, built by constructor-like
  // symbols (ctorSym) and unnamed values, applications of function symbols whose one element no
  // equation names (unnamedValue, uncovered below). The result:
  //   vals(Vs): the elements P denotes are those of the terms of Vs: none for .List, or those of
  //     one term. Whether a term denotes exactly one element is read from the one-value facts
  //     (termsValuesWhy), where a verdict needs it: a value is never assumed defined;
  //   evStop(A): the value is not known, for the answer A (an open point, or unsupported);
  //   evNoModel: the theory has no model at this application (noModelAnswer).
  // An application one of whose arguments denotes nothing denotes nothing (kk:t10-fn-innermost
  // (2), kk:t07-undefined-initial-term (2)): an argument that is empty decides the application,
  // whatever another argument answers, as a failing conjunct decides an \and.
  // The right sides read: a term over bound variables, constructor-like or function symbols;
  // \bottom, which is empty (kk:t128-eq-rhs-bottom); \and of a term and a predicate (the ensures,
  // kk:t15-eq-ensures [ruling.kore]: the term's value where the predicate holds, empty where it
  // fails); \or, the union (kk:t244-eq-many-valued-no-functional (1)). Anything else is
  // unsupported of its form's ticket (formTicket, section 10: a connective, a set variable, an
  // unbound variable; unsupported:eq-non-ground before KDRENAME2).

  //   evNoModelAt(Ids): the same, ruled by the settled entries Ids, a Set of full ids (one where a
  //     producer names its entry; several where t409's classes reach no model under different ids,
  //     keptEnd, section 8);
  //   evNeeds(Pm, Rds): the value rests on the parameter Pm, which no reading of Sg fixes yet; Rds
  //     are its readings (section 8), and the run forks there;
  //   evNoMember: within apply only, no equation states a value (section 7, the walk).
  rule isValue(vals(_)) => true
  rule isValue(_) => false [owise]
  rule isNeeds(evNeeds(_, _)) => true
  rule isNeeds(_) => false [owise]
  rule sizeOfVals(vals(L)) => size(L)::Int
  rule sizeOfVals(_) => 0 [owise]

  // The combination of two answers that are no value, as commuting operands give them. Case by case:
  //   - a parameter with a reading comes first: the run forks there and evaluates both operands
  //     again. A meet with no reading can only split at a step's right side. At the start or in a
  //     requires it would end the run before a reading could settle the judgement (section 8).
  //   - an unsupported answer beside anything else but a settled no model (below) is unsupported:
  //     the other operand's answer (the interim no model, evNoModel, among them) may not stand where
  //     a construct is not read;
  //     two unsupported give one ticket, either being true, by worse's order (section 4,
  //     ticketBefore: a construct's ticket before a missing fact's, then the lesser String;
  //     CTORPREM2), so the result is one whatever the order;
  //   - a settled no model (evNoModelAt(Ids)) beside any answer but a fork is that no model, and
  //     two settled no models give the union of their ids, whatever entries they name
  //     (WORSEUNION2, k-rust-a8's ruling of 2026-12-04): each no-model derivation met is a reason
  //     the text has no model under the readings Sg the run is under, and a ticket beside it says
  //     only that a construct is not read, which gives the theory no model it lacks. So a ticket
  //     never takes ids away, and the end is the no model with every id met, under Sg as recorded
  //     (endOfEv, the fork's ends). Before WORSEUNION2 a settled no model ranked 4 unless one of
  //     its ids rested on the text alone (noModelByText, 6; WORSEEV, k-rust-a8's principle of
  //     2026-11-30), so a ticket (5) between two no models of rank 4 and 6 took the first one's
  //     ids or kept them by the order of the walk: rank 4, a ticket, then 6 gave the 6 alone, and
  //     rank 4 with 6, then a ticket, gave both (OLDBR on kdworseunion; the AUDIT13 rank drop);
  //   - a settled no-model (nomodel(Ids)) before the interim one (evNoModel, no id, which ends as a
  //     ticket, noModelEnd; NOMODELSET: an end's no model is the Set of the settled entries that rule
  //     it, and both operands' entries rule a no model the run reaches).
  // Why the order of the walk cannot change the end. Read the answers met as a pair (Ids, t): Ids
  // the Set of settled no-model ids met, t the worst of the other answers (a fork 8, a meet 7, a ticket 5,
  // the interim no model 4, an unwritable value 1), and the end nomodel(Ids) where Ids is
  // not empty, else t. The union is a join, the worst ticket is a max of ranks with each rank's ties
  // joined (ticketBefore's least, unwritableBefore's least), and a product of
  // joins is a join; the end ignores t once Ids is not empty, and the union of a non-empty Set is
  // not empty, so evNoModelAt(Ids) stands for every (Ids, t) with Ids non-empty and worseEv computes
  // the product's join on these representatives. A fork is above all of it (the run forks and meets
  // the rest again under each reading). Not a join, and outside the pair: two requests of one rank, two answers of
  // rank 1 that are not both unwritable, and two of rank 0, which keep the first (the owise rule).
  // The stops of t409's live classes combine by the same cases (stopsOfClasses, below). Every
  // caller of worseEv (the conjuncts of a premise, jAnd; the disjuncts of a right side, unionEv; an
  // application's arguments, consArg; the members at a number, meetEv; the equalities, against;
  // the stops of a step, stepAdd, reqStopsAt; a fork's classes, stopsOf, stopsOfClasses) takes a
  // settled no model first: it holds of the whole theory under Sg, so it holds whichever operand,
  // branch or class met it, and whatever the others answer.

  // EQPRIO4 (R8A-03/04): keep a request at its rank throughout the fold. In particular, a
  // residual mark lets the run reconsider a disjunction or a sibling set before asking a meet.
  // Turning a pair into a ticket here would let a third request outrank that pair.
  rule evRank(evNeeds(_, Rds)) => #if Rds ==K .List #then 7 #else 8 #fi
  rule evRank(evStop(A:Answer)) => #if isUnsupported(A) #then 5 #else 1 +Int whyRank(why(A)) #fi
  rule evRank(evNoModel) => 4
  // Every settled no model ranks 6, above every ticket and below a fork (WORSEUNION2, above), so two
  // of them always meet at one rank and [nomodel-same-rank-union] takes the union of their ids.
  rule [worseev-text-nomodel-rank]: evRank(evNoModelAt(_:Set)) => 6
  rule evRank(_) => 0 [owise]
  // Read by no rule since WORSEUNION2 (evRank no longer asks it; every settled no model ranks 6).
  // It stays as the record of which ids rest on the text alone, and so that the mutations
  // worseunion2-text-rank-first and worseev-t12-text-alone-taken (native/MUTATIONS.toml) still apply.
  // Whether the no model a settled entry Id rules, as kore.k produces it, rests on the text alone
  // (WORSEEV): decided under every reading of every point, from the written sentences and settled
  // entries only. The entry being settled is not enough: the producer must read no decided default
  // and no fact whose source may be one. Before WORSEUNION2 a no model not on the text alone ranked
  // 4 and the ticket beside it stood ("the ticket stood" below); since WORSEUNION2 each ranks 6 and
  // stands beside a ticket, and the cases below are the record alone. kore.k's producers of
  // evNoModelAt, by case:
  //   - kk:t340-hook-eq-values (rule [t340-hook-eq-false-no-model], section 11): a written sentence
  //     about a BOOL hook or (HOOKEQ1) a total INT hook at its library signature, false of the hook's
  //     values at one valuation of its Bool variables, Int literals read by t405 [ruling.kore] (3)
  //     from the written text alone. It is decided once where the context is built (hbKeep), from the
  //     sentence, the hook and sort-hook attributes written on the declarations (h1Sym's signature
  //     test, domainSort) and the hook's values over Bool's two elements (kk:t405-hook-attribute
  //     [ruling.kore] (D)); it reads no fact, no reading Sg and no valuation of the run. On the text
  //     alone: it dominates (rule [worseev-t340-text-alone]).
  //   - kk:t836-written-facts-no-denotation (agreed, section 6): an equality's value against the restricted
  //     equations' value, judged apart by sameSets over the facts. A fact holds where the text
  //     writes it or where a decided default states it (section 3: kk:t493-injective-attribute-alone's
  //     injectivity-unless-equated, kk:t400-ctor-functional's one-value, among others), and the
  //     facts do not carry their source; the equations' value rests too on the walk's order
  //     (kk:t214-eq-nonexec-owise's decided default in-order, nonExecInOrder) and on numbers a
  //     decided default may give (kk:t409-priority-not-numeral). kore.k cannot tell: not on the
  //     text alone (rule [worseev-other-id-not-text]; the ticket stood).
  //     The same id at a tie (rule [t836-apart-tie-no-model], section 6): the members' values
  //     judged apart over the facts, as above: not on the text alone.
  //     The same id at an empty value (rules [t836-empty-tie-no-model] and
  //     [t836-empty-beside-written-one-value], section 6, emptyAt): read from the written one-value
  //     sentences and the right sides' forms, but on the walk's order and numbers as above: not on
  //     the text alone (rank 4 before WORSEUNION2).
  //   - kk:t210-eq-several-owise (rule [t210-owise-tie-no-model], section 6): two owise equations'
  //     values judged apart over the facts, as t836's are: not on the text alone. These equation
  //     forms are found only where the run applies the symbol: no whole-text check read them
  //     (WORSEUNION3; native/controls/c4820-worseunion2-ticket-then-nomodels meets them beside a
  //     ticket in the run).
  //   - evOfEnd(noModelEndAt(Ids)) (classesAt, section 7): a fork whose every class ended in a
  //     settled no model, Ids the union of the classes' ids; each id is its own case.
  // A Set of ids rests on the text alone where one of its ids does (textAloneIds): that id's no
  // model holds of the whole theory, whatever the others' rest on. The ids that do are listed in
  // textAloneIds, so that no rule takes an element out of the Set.
  // evNoModel, a no model by no settled id (noModelAnswer: twoValues, meetJd, agreed's unruled
  // case, settled), reads the facts as t836's does and has no id: it ends as a ticket (noModelEnd),
  // and an unsupported answer beside it stands (its rank, 4, below 5).
  rule [worseev-t340-text-alone]: textAloneIds() => SetItem(hookEqValues())
  rule [worseev-other-id-not-text]: noModelByText(Ids:Set) => intersectSet(Ids, textAloneIds()) =/=K .Set
  rule isUnsupported(unsupported(_)) => true
  rule isUnsupported(_) => false [owise]
  rule worseEv(E1, E2) => E1 requires evRank(E1) >Int evRank(E2)
  rule worseEv(E1, E2) => E2 requires evRank(E1) <Int evRank(E2)
  // The rules below that meet two operands of one rank state that rank by the two rank rules'
  // guards negated, `notBool (evRank(E1) >Int evRank(E2)) andBool notBool (evRank(E1) <Int
  // evRank(E2))`, at their own operands. Over Int that is evRank(E1) ==Int evRank(E2), their
  // former guard (CRITPAIR5, EVGUARD), so no result moves; written so, each overlap with a rank
  // rule meets the rank rule's literal and its negation, refuted as written, without an Int
  // comparison of the two (CRITPAIR8).
  // The two ticket rules: both operands are evStop(unsupported(_)), ranked 5 by isUnsupported
  // alone, so the guard is true wherever they match and changes no result.
  rule worseEv(evStop(unsupported(T1)), evStop(unsupported(T2))) => evStop(unsupported(T1))
    requires notBool (evRank(evStop(unsupported(T1))) >Int evRank(evStop(unsupported(T2))))
     andBool notBool (evRank(evStop(unsupported(T1))) <Int evRank(evStop(unsupported(T2))))
     andBool ticketBefore(T1, T2)
  rule worseEv(evStop(unsupported(T1)), evStop(unsupported(T2))) => evStop(unsupported(T2))
    requires notBool (evRank(evStop(unsupported(T1))) >Int evRank(evStop(unsupported(T2))))
     andBool notBool (evRank(evStop(unsupported(T1))) <Int evRank(evStop(unsupported(T2))))
     andBool notBool ticketBefore(T1, T2)
  // The unwritable rule below requires one rank in that form, the
  // rank rules' complement written in the rule itself, as the no-model union rule below does.
  // The guard is true wherever the rule matches: its left side fixes both operands to one
  // constructor, and evRank(evStop(A)) reads only A's constructor (isUnsupported is false at
  // unwritable(_, _) by its owise rule; whyRank is 0 at why(unwritable(_, _)) by its owise rule),
  // so both operands rank 1. It changes no result; it states the disjointness from the rank rules
  // in the text.
  // Two unwritable values (rank 1, below every other stop): both are reached, and the end names one
  // sort. Two sorts' names are no criterion between them: a renaming of one sort changes their
  // order and nothing the text means (DECISIONS.md F2, a8's ruling on VENDKIND-10: unwritable(S, E)
  // is compared up to the renaming, and the reported sort is never the least by name). So of one
  // sort the merge keeps that sort, and of two it keeps the empty sort, which no text's sort is
  // (sortText is never "") and which the answer reads as the unwritten ticket (shownEnd, section
  // 13); the entry kept is the lesser, an entry id being the registry's, not the text's. Per
  // component this is the meet of a flat order and a minimum, so the result is one whatever the
  // order and the grouping of the operands (KEYSORDER).
  rule worseEv(evStop(unwritable(S1, E1)), evStop(unwritable(S2, E2)))
    => evStop(unwritable(#if S1 ==String S2 #then S1 #else "" #fi, #if E2 <String E1 #then E2 #else E1 #fi))
    requires notBool (evRank(evStop(unwritable(S1, E1))) >Int evRank(evStop(unwritable(S2, E2))))
     andBool notBool (evRank(evStop(unwritable(S1, E1))) <Int evRank(evStop(unwritable(S2, E2))))
  // Two no models of one rank (worseev-text-nomodel-rank): of two settled ones the union of their
  // ids (NOMODELSET: an end's no model is the Set of the settled entries that rule it, and both
  // operands' entries rule a no model the run reaches), which since WORSEUNION2 is every pair of
  // settled ones (all rank 6); and a settled one beside the interim one (evNoModel), the settled
  // one, named over unnamed: since WORSEUNION2 by the rank rules (6 over 4), so the two
  // named-over-unnamed rules below apply nowhere; they state the same result at one rank, and keep
  // the mutation worseunion2-text-rank-first faithful to main before WORSEUNION2, where a settled
  // no model could rank 4 beside evNoModel. The guards compare the ranks
  // themselves, so each is the rank rules' complement: evRank(E1) ==Int evRank(E2) where they
  // require >Int or <Int, the union rule's written as both negated (CRITPAIR8, above). (==Bool
  // binds looser than andBool: a test of one rank written
  // `noModelByText(T1) ==Bool noModelByText(T2) andBool ..` reads as `.. ==Bool (.. andBool ..)`.)
  rule [nomodel-same-rank-union]: worseEv(evNoModelAt(T1:Set), evNoModelAt(T2:Set)) => evNoModelAt(T1 |Set T2)
    requires notBool (evRank(evNoModelAt(T1)) >Int evRank(evNoModelAt(T2)))
     andBool notBool (evRank(evNoModelAt(T1)) <Int evRank(evNoModelAt(T2)))
  rule [nomodel-named-over-unnamed-l]: worseEv(evNoModelAt(T:Set), evNoModel) => evNoModelAt(T)
    requires evRank(evNoModelAt(T)) ==Int evRank(evNoModel)
  rule [nomodel-named-over-unnamed-r]: worseEv(evNoModel, evNoModelAt(T:Set)) => evNoModelAt(T)
    requires evRank(evNoModel) ==Int evRank(evNoModelAt(T))
  // The rule below keeps the first operand of two others of one rank. It is not reached from the
  // matcher's merge merged (bindBy's, KEYSORDER5, k-rust-a8's ruling of 2026-12-01): merged adds,
  // through jAnd, the stops evStop(A) of a match's undecided(A), A an unsupported(..)
  // (worse's note, section 3), which evRank alone puts at 5. J's own stop at that rank
  // is then of the same form (rank 5 is evStop(unsupported(..)) only), so an equal-rank meet there
  // takes the least ticket above, which is commutative, never this rule.
  // Two premises left undecided at one application (evCondOn, under pEqProbe): two equations of one
  // number whose premises each rest on an unnamed value (c6400: f(X) = 1 where gt(X, 0) = true,
  // f(X) = 0 where gt(X, 0) = false, at f(2)). The step splits on the one kept here first and meets
  // the other inside its \not branch ([t423-eq-premise-split]). Either first gives an exact split of
  // the same models: each branch is one of P and \not P, and inside \not P one of Q and \not Q (or
  // Q is read failing under P, [t423-premise-held-literal-apart]), so the finals' conditions cover
  // every model once and each final is the value the equations give there (kk:t423-unstated-fact-
  // conditional-end (5)). Which is first is a spelling of that one split. A text's theory is its set
  // of sentences, and priority is an attribute, never a position (a8, 2026-12-14, "sentence order is
  // a same-theory relation"), so the choice must not read the order in which jAnd met the two: it is
  // the lesser of the two instantiated premises in SCHEMA 2.3's pattern order (E1, patOrder, the
  // order the end already writes a conjunction's operands in), first differing equality first.
  // Before, worseEv's owise kept the first operand, so the nesting followed sentence order. That
  // order reads symbol names as E1 does; it is free of sentence order, not of a renaming. The name
  // read is accepted (a8, 2026-12-14, REPRESENTATIVE round 2: a name-ordered canonical spelling is
  // allowed where the alternatives are spellings of one exact meaning, as the split's nesting and
  // the end's conjunct order are; the "no names" rule binds the choice of representative term,
  // repSide). Measured (r16/representative/r4b/rn): c6400's shape with B a plain sort whose values
  // are the constructors tt and ff, and its renaming to aa and zz, which reverses their name order.
  // Each answer holds its own canonical end and fails the other's end renamed, first at the
  // operand order of an \equals under a \not; the two ends differ only in that order and in the
  // order of one \and's conjuncts, so the answers mean the same split (\equals is symmetric, \and
  // commutative). At c6400 itself the premises differ by a literal, so no renaming moves the nesting.
  // The alternative, the first operand kept (mutation split-premise-first-written, an edit of rule
  // [split-premise-order-free]), is killed by c6400, whose P-first nesting is not its end (its
  // reordered twin c9810 keeps the order-free end either way).
  rule [split-premise-order-free]: worseEv(evCondOn(L1), evCondOn(L2)) => evCondOn(#if condPremFirst(L1, L2) #then L1 #else L2 #fi)
    requires notBool (evRank(evCondOn(L1)) >Int evRank(evCondOn(L2)))
     andBool notBool (evRank(evCondOn(L1)) <Int evRank(evCondOn(L2)))
  rule condPremFirst(ListItem(reqEq(_, P:KorePattern)) L1, ListItem(reqEq(_, Q:KorePattern)) L2)
    => condPremFirstBy(patOrder(P, Q), L1, L2)
  rule condPremFirst(.List, _) => true
  rule condPremFirst(_, _) => false [owise]
  rule condPremFirstBy(ordLt, _, _) => true
  rule condPremFirstBy(ordEq, L1, L2) => condPremFirst(L1, L2)
  rule condPremFirstBy(_, _, _) => false [owise]
  rule worseEv(E1, _) => E1 [owise]
  rule ev(_, _, _, Th, `kore'ElemVar`(X:KoreId, S:KoreSort)) => vals(ListItem(Th:Map [ `kore'ElemVar`(X, S) ]))
    requires `kore'ElemVar`(X, S) in_keys(Th)
  // A variable a premise's \exists binds (exWit, jdg's \exists rule) that no \in conjunct bound:
  // it is bound, and what kore.k lacks is a witness for the existential, an element at which the
  // body holds (the \exists denotes the union over every element of the variable's sort; kore.k
  // does not range over a carrier). unsupported:exists-witness, never unsupported:unbound-var
  // (KDRENAME3, k-rust-a8's ruling of 2026-11-30, point 4).
  rule [exists-witness]: ev(_, _, _, Th, `kore'ElemVar`(X:KoreId, S:KoreSort)) => evStop(unsupported(ticketExistsWitness()))
    requires notBool `kore'ElemVar`(X, S) in_keys(Th) andBool exWit(`kore'ElemVar`(X, S)) in_keys(Th)
  // The mark: a key of the valuation of its own sort, so that no rule reading an element variable's
  // binding (ev above, bindIns, merged) reads it.

  // EQWIT2 (astra EQWIT-05): the binder is a variable of its own, so an outer binding's looseness
  // mark (loose(V), EQONEWAY) goes with the outer value: kept, it read the binder loose where nothing
  // bound it loosely.
  rule exBind(Th:Map, V:KorePattern) => exMark(removeAll(Th, SetItem(V) SetItem(exShut(V)) SetItem(loose(V))), V)
  // EQWIT2 (astra EQWIT-01, -02, -03): a premise's free element variables are bound once, for the
  // whole premise, by its own conjunction (argsPrem's conj). A conjunction or an \exists judged as a
  // subpattern (jdg's \and and \exists rules: under \or, \not, \implies, \iff, \floor, \forall, an
  // \exists, or a predicate guarding a term) answers a verdict only; jdOf drops its valuation. A value
  // it gave such a variable would be judged apart from every other conjunct, and in the guard of
  // \equals(\and(T, G), \bottom) its truth turns without passing through jNotAt. So each variable
  // free in the subpattern and unvalued where it stands is shut (exShut, as wFreeze closes a scope's
  // binders): no match binds it (wClosedIn), and its reading names it (unsupported:unbound-var, or
  // [exists-witness] for an \exists-bound one), a ticket. A binder of the subpattern itself (exBind)
  // is open in its own scope.
  rule wShut(Th, P:KorePattern) => wFreeze(Th, unvaluedOf(Th, freeVarList(P, .Set)))
  rule unvaluedOf(_, .List) => .List
  rule unvaluedOf(Th, ListItem(`kore'ElemVar`(X:KoreId, S:KoreSort)) L)
    => #if `kore'ElemVar`(X, S) in_keys(Th) #then .List #else ListItem(`kore'ElemVar`(X, S)) #fi unvaluedOf(Th, L)
  rule unvaluedOf(Th, ListItem(_) L) => unvaluedOf(Th, L) [owise]
  rule exMark(Th:Map, V:KorePattern) => Th:Map [ exWit(V) <- true ]
  // EQWIT (REV4-03, REV4-04, ZOOM-02, ZOOM-03): the mark is open (exWit alone) while the
  // conjunction that is the binder's whole scope is bound (jdg's \exists rule, section 7), and
  // closed (exShut beside it) once its binding passes end (passes, wFreeze). \exists Y. P denotes the union, over each element y
  // of Y's sort, of P's set at Y = y (introduction-to-matching-logic.tex:737-741): one value of Y
  // for all of P at once. A value a binding pass gives Y is such a y only where the conjunct that
  // gives it is a conjunct of P itself, so that the rest of P is judged at that same y. A conjunct
  // judged after the passes (a \not, an \or, an \exists not merged, an \and inside those) is a
  // subpattern whose own truth at some y is not P's at that y: under \not, a y where the inner
  // pattern holds is one where the negation fails, not a witness for the outer \exists (REV4-03,
  // ZOOM-02); an \or or a conjunct's own \exists that picks y for itself picks it apart from every
  // other conjunct (REV4-04, ZOOM-03). So a closed mark is never bound: the variable is read where
  // it stands, and with no value it names the missing witness ([exists-witness]), a ticket.
  rule wLive(Th, V:KorePattern) => exWit(V) in_keys(Th) andBool notBool exShut(V) in_keys(Th)
  rule wClosedIn(_, .List) => false
  rule wClosedIn(Th, ListItem(V:KorePattern) L)
    => (exShut(V) in_keys(Th) andBool notBool V in_keys(Th)) orBool wClosedIn(Th, L)
  rule wClosedIn(Th, ListItem(_) L) => wClosedIn(Th, L) [owise]
  // The binders are the scope's own (exScope lists them, each name once; exBind took any exShut of
  // the name off), so each adds a key Th lacks; no fold over Th's keys (kk:t451's open order).
  rule wFreeze(Th, .List) => Th
  rule wFreeze(Th, ListItem(V:KorePattern) L) => wFreeze(Th:Map [ exShut(V) <- true ], L)
  rule wFreeze(Th, ListItem(_) L) => wFreeze(Th, L) [owise]
  // kk:t405-hook-attribute (A): a symbol declared hook{}("H") at a passing signature is H's
  // operation, a sentence of the theory that names no place, so it is applied wherever the
  // application stands: the start, a rule's right side or requires, an equation's premise or right
  // side (INTB2; before, only where Stk was empty, else unsupported:eq-non-ground).
  rule [t405-hook-anywhere]: ev(Cx, Sg, Stk, Th, `kore'App`(F:KoreSymbolId, .KoreSorts, Ps:KorePatterns))
    => evAppAt(h1Sym(cxSy(Cx), cxAt(Cx), F), symKind(cxSy(Cx), cxAt(Cx), F), Cx, Sg, Stk, Th, F, Ps)
  rule ev(_, _, _, _, \bottom { _:KoreSort } ( )) => vals(.List)
  // A conjunction whose conjuncts, nested conjunctions flattened (conjOf), are at most one term T
  // and one or more predicates (READORD). \and is the meet of sets, associative and commutative, so
  // the grouping and the order of the conjuncts change nothing it denotes; and a predicate denotes
  // the whole carrier or nothing (kk:t745-propositional-connectives-quantifiers (2)), so the meet of the predicates,
  // \and(E1, .., Ek), is itself a predicate, judged once by jdg (whose conjunction reading takes
  // its conjuncts as a set), and the conjunction is T's set where it holds and empty where it
  // fails (evAnd). With no term, T is \top{S}(): the conjunction is the whole carrier where every
  // predicate holds. Before, a binary \and of two predicates judged only the second and read the
  // first as a term, so swapping them changed the answer, and three conjuncts were not read.
  rule ev(Cx, Sg, Stk, Th, \and { S:KoreSort } ( Ps:KorePatterns ))
    => evAndSplit(Cx, Sg, Stk, Th, S, andTerms(conjAll(Ps)), andPreds(conjAll(Ps)))
    requires size(andTerms(conjAll(Ps))) <=Int 1 andBool andPreds(conjAll(Ps)) =/=K .List
  rule ev(Cx, Sg, Stk, Th, \or { _:KoreSort } ( Ps:KorePatterns )) => evOr(Cx, Sg, Stk, Th, Ps)
  // kk:t312-eq-exists-unconfined [ruling] (3) (settled): a binder over an element variable that the
  // body does not hold adds no condition. \exists Z. P denotes the union over every element z of Z's
  // sort of P's set at Z = z; P's set does not depend on Z's value where Z is not free in P, and every
  // sort has an element in every model, so the union is P's set itself. ev reads P in its place, at the
  // same valuation: since Z is not free in P, no binding of Z in Th can reach P. A binder whose variable the body holds stays unread here (evParam's owise, formTicket's
  // unsupported:connective), and a premise's \exists keeps jdg's own reading (exBind, section 7).
  rule [t312-exists-unconfined]: ev(Cx, Sg, Stk, Th, \exists { _:KoreSort } ( `kore'ElemVar`(Z:KoreId, T:KoreSort) , P:KorePattern ))
    => ev(Cx, Sg, Stk, Th, P)
    requires notBool `kore'ElemVar`(Z, T) in freeVars(P, .Set)
  // Dropping meet units can leave a predicate alone. Its set is empty on
  // failure (t745, t746), just as for evAndSplit with no term. A holding
  // predicate denotes the whole carrier, which need not be a singleton.
  // Keep the form's ticket in that case and when judgment is undecided.
  rule evPredicate(jFails) => vals(.List)
  rule evPredicate(_) => evStop(unsupported(ticketConnective())) [owise]
  rule ev(Cx, Sg, Stk, Th, P:KorePattern)
    => #if isPred(P) #then evPredicate(jdg(Cx, Sg, Stk, Th, P)) #else evParam(Cx, Sg, Stk, Th, P) #fi [owise]

  // The term T where the predicate E holds, empty where it fails (kk:t15-eq-ensures [ruling.kore]).
  // The predicate is judged first: where it fails the value is empty whatever T answers. Where it
  // answers no verdict, an empty T still decides.
  rule evAnd(Cx, Sg, Stk, Th, T:KorePattern, E:KorePattern) => andJd(jdg(Cx, Sg, Stk, Th, E), ev(Cx, Sg, Stk, Th, T))
  // READORD: the conjuncts split into terms and predicates, each in the order written (the order
  // decides nothing: jdg reads a conjunction as a set); one predicate is judged as written.
  rule andTerms(.List) => .List
  rule andTerms(ListItem(P:KorePattern) L) => #if isPred(P) #then .List #else ListItem(P) #fi andTerms(L)
  rule andTerms(ListItem(_) L) => andTerms(L) [owise]
  rule andPreds(.List) => .List
  rule andPreds(ListItem(P:KorePattern) L) => #if isPred(P) #then ListItem(P) #else .List #fi andPreds(L)
  rule andPreds(ListItem(_) L) => andPreds(L) [owise]
  rule evAndSplit(Cx, Sg, Stk, Th, _, ListItem(T:KorePattern), ListItem(E:KorePattern)) => evAnd(Cx, Sg, Stk, Th, T, E)
  rule evAndSplit(Cx, Sg, Stk, Th, S:KoreSort, .List, Es) => evAnd(Cx, Sg, Stk, Th, \top { S } ( ), \and { S } ( toPats(Es) ))
  rule evAndSplit(Cx, Sg, Stk, Th, S:KoreSort, ListItem(T:KorePattern), Es) => evAnd(Cx, Sg, Stk, Th, T, \and { S } ( toPats(Es) )) [owise]
  rule andJd(jFails, _) => vals(.List)
  rule andJd(jHolds, V) => V
  rule andJd(jStop(_), vals(.List)) => vals(.List)
  rule andJd(jStop(X), V) => worseEv(X, V) requires notBool isValue(V)
  rule andJd(jStop(X), V) => X requires isValue(V) andBool V =/=K vals(.List)

  // The union of the operands' values.
  rule evOr(_, _, _, _, .KorePatterns) => vals(.List)
  rule evOr(Cx, Sg, Stk, Th, `kore'Patterns`(P:KorePattern, Ps:KorePatterns))
    => unionEv(ev(Cx, Sg, Stk, Th, P), evOr(Cx, Sg, Stk, Th, Ps))
  // evNoMember (a member that fixes no value, section 7) adds nothing to a union.
  rule unionEv(vals(L1), vals(L2)) => vals(L1 L2)
  rule unionEv(evNoMember, E) => E
  rule unionEv(E, evNoMember) => E requires E =/=K evNoMember
  rule unionEv(E1, E2) => worseEv(E1, E2)
    requires notBool isValue(E1) andBool notBool isValue(E2) andBool E1 =/=K evNoMember andBool E2 =/=K evNoMember
  rule unionEv(E1, E2) => E1 requires notBool isValue(E1) andBool isValue(E2) andBool E1 =/=K evNoMember
  rule unionEv(E1, E2) => E2 requires isValue(E1) andBool notBool isValue(E2) andBool E2 =/=K evNoMember

  // The arguments of an application, each evaluated: argVals(Vs) where each has one term,
  // argNone where one is empty, argStop(E) otherwise.

  // K224: an unwritable end where its value leaves its own position. unwritable(S, E) claims that the
  // run's end holds, in every model, a value of S that the entry E states and the text cannot write
  // (../SCHEMA.md 2.3; OBLIGATIONS.md T3's unwritable clause). The claim is true where the writer's
  // value stands in the end: at the start or a right side, and at an argument there of a head whose
  // application is one element holding its arguments' values in every model (keepsStop, below; not
  // every constructor is one, K224B). An application of any
  // other symbol computes its own value from its arguments' (a function's equation, a hook), and that
  // value need not hold them: r(size(mk(0, k(0)))) is r(0) (kk:t356-list-off-range (1),
  // kk:t34-collection-values (3)) and r(f(mk(0, k(0)))) with f(X) = 0 is r(0), neither holding a
  // value of L. So where an argument's value is unwritable, the application's answer is the writer's
  // unwritten ticket (readStop), which claims nothing; a value is due there, which kore.k does not
  // compute (controls c6261 to c6265). Every argument list ev evaluates for a symbol that is no
  // constructor is read so (evArgs, argRead); a constructor's are kept only where its application
  // holds them in every model (evArgsAt, keptArgs and keepsStop, K224B below); dec,
  // which evaluates a collection hook's collection argument apart from evArgs, reads it too (decVal).
  // The ticket is the one the writer answered before its unwritable end was ruled (k-rust-a8, 2026-11-30):
  // unsupported:list-unwritten at a List writer (t356, t564), unsupported:ffi-free-signature at FFI.free (t778),
  // unsupported:coll-unwritten at a Map or Set writer (t501 to t504).
  // K224B (DEEPREVIEW V-K224, K224R-B, K224R-B2, K224R-C): which applications hold an argument's
  // unwritable value. F(V1, .., Vn) with Vi = ε, the writer's unwritten value, is the element F's
  // interpretation gives at those arguments. It is one element holding ε in every model only where
  // (a) each sibling Vj denotes one element in every model, for an application to the empty set is
  // empty (a symbol's interpretation is extended to sets pointwise), and to two elements is two;
  // (b) F has its one-value fact (oneValueWhy), so F's interpretation gives one element at one-element
  // arguments: a symbol with none (an anywhere{}() head that t400's test leaves out, c135's d) may
  // give none, and then the end holds no value of the sort; and (c) no sentence of the text equates
  // F's application with another term: no equality (cxEqualities: an overload axiom or a written
  // constructor equation c(X) = a, where the end is a's element, holding no ε), no equation
  // (cxEqs), no unit law (unitOf: c(V, e()) is V), and no sentence, read or not, that applies F or
  // holds a sort of the sort graph's component of F's sorts, other than a fact or a no-junk sentence
  // listing every symbol of its sort (keptBears, K224D's keptNjWhole; K224C below: K224B's proxies missed c(X) = a written as a = c(X), and
  // X = a at c's sort; K224C's first version missed X = q at h's sort Q), since kore.k does not
  // tell what such a sentence states of F(..).
  // Then F(V1, .., ε, .., Vn) is one element whose argument is
  // ε in every model, and the claim stands one level up; by induction it stands at the top of the
  // state, where stateStop asks the same test of the top's head (finalTops). Anywhere else the
  // application's answer is the writer's unwritten ticket (readStop), as at a function's. The test
  // is read only where an argument's answer is unwritable (keptArgs), so a constructor's application
  // with every argument a value is evaluated as before. The siblings are evaluated again there
  // (consArg keeps no sibling's value beside a stop), the stopped one included. So a chain of d kept
  // heads over the writer evaluates its arguments about 2^d times. That cost is met at an
  // unwritable end alone.
  rule evArgs(Cx, Sg, Stk, Th, Ps:KorePatterns) => argRead(evArgsKept(Cx, Sg, Stk, Th, Ps))
  rule evArgsAt(true, Cx, Sg, Stk, Th, F:KoreSymbolId, Ps:KorePatterns) => keptArgs(evArgsKept(Cx, Sg, Stk, Th, Ps), Cx, Sg, Stk, Th, F, Ps)
  rule evArgsAt(false, Cx, Sg, Stk, Th, _:KoreSymbolId, Ps:KorePatterns) => evArgs(Cx, Sg, Stk, Th, Ps)
  rule keptArgs(argStop(evStop(unwritable(S, E))), Cx, Sg, Stk, Th, F:KoreSymbolId, Ps:KorePatterns)
    => argStop(keptBy(keepsStop(Cx, F), sibsHold(Cx, Sg, Stk, Th, Ps), Cx, F, evStop(unwritable(S, E))))
  rule keptArgs(A, _, _, _, _, _, _) => A [owise]
  rule keptBy(true, true, _, _, X) => X
  // R9INJ-01. Every argument has an element (sibsHold). If the result
  // carrier is a singleton by a written equality of independent variables
  // (t750), a one-valued F gives its sole element. A one-valued constant
  // of that sort writes it without naming the argument. Require a unique
  // such name so declaration order never picks the final. Here argStop
  // delivers the result of the entire application to evCtor.
  rule keptBy(false, true, Cx, F:KoreSymbolId, X)
    => keptNamed(keptNames(cxFa(Cx), resultIn(cxSy(Cx):Map [ F ] orDefault F), symIds(cxAt(Cx))), X)
    requires keptSingleton(cxFa(Cx), cxSy(Cx):Map [ F ] orDefault F)
     andThenBool (oneValueWhy(cxFa(Cx), F) ==K noWhy andBool plainUnit(unitOf(cxSy(Cx), cxAt(Cx), F))
                  andBool cxEqs(Cx, F) ==K .List andBool cxEqualities(Cx, F) ==K .List)
  rule keptBy(_, _, _, _, X) => readStop(X) [owise]
  rule keptSingleton(facts(_, Di, _, _, _), sym(.KoreSortVars, _, S:KoreSort, _)) => singletonSort(S) in Di
  rule keptSingleton(_, _) => false [owise]
  rule keptNullary(sym(.KoreSortVars, .KoreSorts, S:KoreSort, _), S) => true
  rule keptNullary(_, _) => false [owise]
  rule keptNames(_, _, .List) => .List
  rule keptNames(facts(Fu, Di, In, At, Sy), S:KoreSort, ListItem(G:KoreSymbolId) L)
    => ListItem(G) keptNames(facts(Fu, Di, In, At, Sy), S, L)
    requires keptNullary(Sy:Map [ G ] orDefault G, S)
     andThenBool (ctorSym(Sy, At, G) andBool notBool hookForm(At, G)   // hook's form (ATTRFORM-2)
                  andBool oneValueWhy(facts(Fu, Di, In, At, Sy), G) ==K noWhy)
  rule keptNames(Fa, S:KoreSort, ListItem(_) L) => keptNames(Fa, S, L) [owise]
  rule keptNamed(ListItem(G:KoreSymbolId), _) => vals(ListItem(`kore'App`(G, .KoreSorts, .KorePatterns)))
  rule keptNamed(_, X) => readStop(X) [owise]
  rule [k224b-kept-head]: keepsStop(Cx, F:KoreSymbolId)
    => symKind(cxSy(Cx), cxAt(Cx), F) ==K ctorKind andBool oneValueWhy(cxFa(Cx), F) ==K noWhy andBool plainUnit(unitOf(cxSy(Cx), cxAt(Cx), F))
       andBool keptDeclared(cxSy(Cx), F)
       andBool keptScan(Cx, F, keptMemoOf(Cx), keptSorts(cxAt(Cx), cxSy(Cx), cxSens(Cx), F))
       andBool cxEqs(Cx, F) ==K .List andBool cxEqualities(Cx, F) ==K .List
  // K224F: the scan, once the keptFree symbols (Fs) are found. F itself must be keptFree: the claim is
  // that F(.., ε, ..) is a tree of M no other term equals.
  // K224G (DEEPREVIEW V-K224F, its finding T2; k-rust-a8's ruling of 2026-12-12): the scan's part that
  // does not depend on F, keptMemo(Fs, Ws, Ks) (keptFree's Set, keptWhole, keptCtorWhole), is computed
  // once per run where the context is built (keptCx, after linkCx), and read back by keptMemoOf. It
  // reads only cxAt (its stepTermsKey entry included), cxSy and cxSens, and no Ctx rule applied after
  // keptCx changes them but ccCx, which rewraps cxSens' unreadSen items as readSen and drops the entry
  // (keptMemoOf then computes the part again, as before K224G). The drop is defensive only: keptSenPats
  // reads the pattern of a readSen and an unreadSen alike, and keptCtorWhole reads no sentence, so the
  // part is the same before and after ccCx (V-K224G S1). Each keepsStop call computed it anew before (1.5 to 2.1 times main's
  // polls at an unwritable end).
  rule [k224f-kept-scan]: keptScan(Cx, F:KoreSymbolId, keptMemo(Fs:Set, Ws:List, Ks:Set), Ts:Set) => keptScanBy(F in Fs, Cx, F, keptMemo(Fs, Ws, Ks), Ts)
  rule keptScan(_, _, _, _) => false [owise]   // not reached: keptMemoOf gives a keptMemo
  rule keptScanBy(false, _, _, _, _) => false
  rule keptScanBy(true, Cx, F:KoreSymbolId, keptMemo(Fs:Set, Ws:List, Ks:Set), Ts:Set)
    => notBool keptBears(cxSy(Cx), Ws, cxSens(Cx), F, Ts)
       andBool notBool keptAttrs(cxAt(Cx), cxSy(Cx), Fs, Ks, symIds(cxAt(Cx)), Ts)
  rule keptScanBy(_, _, _, _, _) => false [owise]   // not reached
  rule keptMemoOf(Cx) => keptMemoAt(cxAt(Cx):Map [ keptMemoKey ] orDefault keptMemoKey, Cx)
  rule keptMemoAt(keptMemo(Fs:Set, Ws:List, Ks:Set), _) => keptMemo(Fs, Ws, Ks)
  rule keptMemoAt(_, Cx) => keptMemoBuild(Cx) [owise]
  // Both keptFrees and keptWholeIn ask njMcInjAll with no exempt generator instances.
  // Walk the sentences and step terms once. For each S, njTargetsSort distributes over
  // union and is false on .Set, so the union answers the disjunction of njInjAt at all
  // applications. A missing key gives F itself, no SymDecl, and the children still count.
  rule keptMemoBuild(Cx) => keptMemoFor(cxAt(Cx), cxSy(Cx), keptSenPats(cxSens(Cx)))
  rule keptMemoFor(At, Sy, Ps) => keptMemoTargets(At, Sy, Ps, keptTargets(Sy, Ps stepTermsIn(At)))
  rule keptMemoTargets(At, Sy, Ps, Is) => keptMemoWith(At, Sy, Ps, Is, keptFrees(At, Sy, Is, symIds(At)))
  rule keptMemoWith(At, Sy, Ps, Is, Fs) => keptMemo(Fs, keptWholeIn(At, Sy, Is, Ps, Fs), keptCtorWhole(At, Sy, Fs, symIds(At)))
  rule keptTargets(_, .List) => .Set
  rule keptTargets(Sy, ListItem(P:KorePattern) L)
    => keptTarget(Sy, P) |Set keptTargets(Sy, subPatterns(P)) |Set keptTargets(Sy, L)
  rule keptTargets(Sy, ListItem(_) L) => keptTargets(Sy, L) [owise]
  rule keptTarget(Sy, `kore'App`(F:KoreSymbolId, Ss:KoreSorts, _:KorePatterns)) => njInjTargets(Sy:Map [ F ] orDefault F, Ss)
  rule keptTarget(_, _) => .Set [owise]
  rule keptCx(ectx(facts(Fu, Di, In, At, Sy), E:Map, Q:Map, U:Set, Us, L))
    => keptCxBy(ectx(facts(Fu, Di, In, At, Sy), E, Q, U, Us, L), keptMemoBuild(ectx(facts(Fu, Di, In, At, Sy), E, Q, U, Us, L)))
  rule keptCx(Cx) => Cx [owise]
  rule keptCxBy(ectx(facts(Fu, Di, In, At, Sy), E:Map, Q:Map, U:Set, Us, L), keptMemo(Fs:Set, Ws:List, Ks:Set))
    => ectx(facts(Fu, Di, In, At:Map [ keptMemoKey <- keptMemo(Fs, Ws, Ks) ], Sy), E, Q, U, Us, L)
    requires size(Fs) >=Int 0 andBool size(Ks) >=Int 0
  rule keptCxBy(Cx, _) => Cx [owise]
  // K224C (DEEPREVIEW V-K224B, V-K224C; k-rust-a8's ruling of 2026-12-12): the sentences that may
  // make F(V1, .., ε, .., Vn) another term's element. The end holds ε only where no model makes
  // F(.., ε, ..) the element of a term the text writes. A written finals pattern then denotes it, and
  // the end is no longer unwritable. Examples:
  //   - c(X) = a, written either way round, gives {a};
  //   - X = a at c's sort gives {a};
  //   - X = q at Q, beside h : T -> Q one-valued and one-way, gives h(c(ε)) = h(a), so c(ε) = a
  //     (K224C-A).
  // A per-sentence reading does not suffice: sentences that each state no equation can force one
  // together. So the test is a model construction over the sort graph.
  //   - The set-aside class (K224F, k-rust-a8's ruling of 2026-12-12 after V-K224E: one predicate,
  //     keptFree, for the sentence path and the attribute path; a closed matrix; an unargued cell bears).
  //     Set aside are \top{R}() and the sentences in keptWhole: a fact form of factOf (one value, also
  //     at sort arguments; apartness \not(\and(G(..), H(..))); one way) or a complete no-junk sentence
  //     (keptNjWhole, K224D below) whose every applied symbol is keptFree, or a one-value sentence whose
  //     applied symbols are keptFree or a keptHookOne row (keptFreeAll). An attribute fact is set aside
  //     only at a keptFree symbol, or, for a one-value attribute, at a keptHookOne row (keptAttrs).
  //     Everything else whose sorts meet C bears.
  //     The model M (one construction, every cell below is argued in it):
  //       - A hooked sort is its hook's carrier (over M's other sorts, for a collection). A sort no hook
  //         fixes but that has domain values (hasDomainValues{}()) holds its literals, distinct, and nothing
  //         else: both readings of kk:t766-token-sort-only-tokens (inhabited-includes-dvs, the decided
  //         default, and only-dvs) admit that carrier, and an R2 constant into the sort is mapped onto one
  //         fixed literal (V-K224G J2).
  //       - A plain sort S (finPlainSort: no sort argument, no hook, no hasDomainValues; no written subsort
  //         pair below S; no injection into S applied in the scope's sentences or step terms) whose no junk
  //         is stated (a complete no-junk sentence set aside, keptNjWhole, or constructor{}() set aside at
  //         every symbol of S, keptCtorWhole) is the trees of S's own keptFree symbols over the elements of
  //         M's other sorts, finite in S's own generators, as kk:t710-ctor-terms-finite's default generated
  //         reads that no junk. A plain sort whose no junk is not stated holds the trees, finite or
  //         infinite, headed by its keptFree symbols, and one fresh element that is no tree (V-K224G J1):
  //         only symbol facts are set aside at such a sort, and a fresh non-tree element falsifies none, so
  //         every such sort is not empty and a stated sort recursing through it has a base. A plain sort
  //         with no keptFree symbol is one fresh element. So every sort of M is not empty but where a family
  //         of sorts every one of which has a stated no junk has only generators taking a sort of the family:
  //         there generated leaves the text no model, every value answer is vacuously sound (OBLIGATIONS.md
  //         T3's Consequence; the P3 comment's NOBASE), and M is needed only where the text has a model.
  //       - Every other unhooked sort is a fresh base element with the elements of the sorts below it, inj
  //         their inclusion. An injection inj{A, H} into a hooked sort H (a written subsort pair or an
  //         applied injection below H) is no inclusion, A's elements being no elements of H's carrier: M
  //         interprets it as the empty relation there. The clause is not reached today: a declared
  //         injection symbol refuses the scan (row R8 bears in every cell; c3661), so it matters only if
  //         R8 is narrowed (V-K224G J3).
  //       - A keptFree symbol is the tree constructor: total, one-valued, one-to-one, distinct heads apart.
  //       - A hooked symbol is its hook's operation where kk:t405-hook-attribute (2) gives one at its library
  //         signature (its values lie in the carriers above, or are elements of M's other sorts, as
  //         LIST.get's are; a multi-hooked symbol is so wherever t405 gives one of its hooks; inj is
  //         the inclusion); an R2 symbol is the constant function onto one fixed element of its result
  //         carrier (not empty); every other symbol (hooked off its signature, unhooked but not keptFree, a
  //         parametric one t405 gives nothing) is the empty relation, \bottom at every argument. Each of
  //         these is whatever the entries make it: M needs no fact of it, since every cell of its row
  //         bears (but R4's one value, which its hook gives, and R2's, which the constant gives).
  //       M interprets the symbols outside keptFree freely because no fact about them is set aside (every
  //       cell of their rows bears, but keptHookOne's one value, which holds by the hook). Sentences wholly
  //       outside F's component C have a model of their own beside M (no symbol joins the two), so only the
  //       sentences and attributes whose sorts meet C are judged. keepsStop holds only if F is keptFree and
  //       every sentence and attribute fact meeting C is set aside by a cell marked "aside"; then in M,
  //       F(.., eps, ..) is a tree no other term equals.
  //
  //     keptFree(G): no hook attribute at all (symHasNamed(At, G, hook), by presence); declared with no sort
  //     parameter; none of the attributes that state an equation or a rewriting of G (assoc, comm, idem, unit,
  //     sortInjection, overload, symbol-overload, macro, macro-rec, alias, alias'Kywd', alias-rec); and its result sort
  //     plain as above. Argument sorts are not tested: a tree constructor is one-valued, one-to-one and apart
  //     from every other head over any non-empty argument sets, finite (Bool) or not. Every collapse K224C
  //     to K224E measured came from the result side: a symbol into a finite carrier (q1: u, v into Bool)
  //     cannot be one-to-one with images apart, and a hooked operation (p3: LIST.make) is no constructor.
  //
  //     Columns: 1v = one-value sentence; 1w = one-way sentence; ap = apartness sentence; nj = no-junk
  //     sentence; fn/tot/dflt = functional{}(), total{}(), a non-function symbol's default one value;
  //     inj = injective{}(); ctor = constructor{}(). A sentence is aside only where every symbol it applies
  //     is aside in its column; a cell that says "bears" makes any sentence or attribute there bear where its
  //     sorts meet C.
  //
  //     Row R1, keptFree (unhooked, plain result, not parametric, no equation attribute):
  //       1v   aside: G is a tree constructor, one tree at every argument tuple.
  //       1w   aside: distinct argument tuples give distinct trees.
  //       ap   aside: trees with distinct heads are distinct (the other head is R1 too, or the sentence bears
  //            by its row).
  //       nj   aside only where complete (K224D, keptNjWhole): it lists every declared symbol of S, at least
  //            one; S is plain; every symbol it applies is R1. Then every element of S in M is a tree headed
  //            by a listed symbol. An incomplete no-junk sentence bears.
  //       fn, tot, dflt  aside: as 1v.
  //       inj  aside: as 1w.
  //       ctor aside only where every declared symbol of result S carries the attribute and is R1
  //            (keptCtorWhole, K224G). Then its no confusion holds (as 1w and ap) and its no junk, which
  //            kk:t396-ctor-attribute-alone's default states, holds too (S is the finite trees of exactly
  //            those symbols). Otherwise it bears (c6299: c lacks it beside a carrying it).
  //     Row R2, unhooked, hooked or \dv result sort (not parametric, no equation attribute; a8's ruling on K224F):
  //       1v, fn, tot, dflt  aside: M interprets G as the constant function onto one fixed element of its
  //            result carrier, which is not empty, so G has one value at every argument tuple.
  //       1w, ap, nj, inj, ctor  bears. (Into a finite carrier these bound the argument sorts: q1.)
  //     Row R3, unhooked, result sort with a written subsort pair or an applied injection below: bears in every
  //       column. (An injected element is no tree of a symbol of the sort; t399's coherence identifies terms.)
  //     Row R3e, unhooked, plain result, with an equation attribute (assoc, comm, idem, unit, sortInjection,
  //       overload, symbol-overload, macro, macro-rec, alias, alias'Kywd', alias-rec): bears in every column.
  //       (comm with one-way makes the argument sort one element.)
  //     Row R4, hooked, a keptHookOne row (LIST.element, LIST.size, SET.element, SET.difference; all its hook
  //       attributes name that one operation, written once or more, hookOf; at the library signature, c1Sig):
  //       1v, fn, tot, dflt  aside: the hook gives exactly one value at every argument tuple of its carrier
  //            (t405 (2), kk:t503), so the fact states nothing M's hook operation lacks.
  //       1w, ap, nj, inj, ctor  bears.
  //     Row R5, hooked, all hook attributes naming any other one operation (or a keptHookOne hook off its
  //       library signature): bears in every column.
  //     Row R6, differing hooks: hook attributes naming two different operations of the library, or one
  //       hookOf reads no name from (hookOf = ""): bears in every column (presence, not hookOf, decides
  //       that G is hooked; K224E-B). Two hook attributes naming one operation are that operation's row
  //       (R4 or R5): the same hook's graph twice is that graph. So is one library hook beside strings
  //       that name no hook of the library (hookOf names it, hookBeside, section 11): an unknown hook
  //       adds nothing (K224E-B).
  //     Row R7, parametric (sort parameters, other than inj): bears in every column. A sentence applying an
  //       instance meets C where any sort of the instance, argument or result, lies in C (the sort test
  //       reads the instance's substituted sorts, KEEPS2; c7120: p{O}(Y:O) with p{X}(X) : T bears at T).
  //     Row R8, inj (sortInjection, parametric): bears in every column.
  //     Row R9, alias: an alias sentence's applications are expanded before the scan (cxSens holds the
  //       expanded sentences; V-K224E finding 4), so the scan meets the symbols the alias stands for, in their
  //       rows. A symbol carrying alias{}(), alias'Kywd'{}() (kompile's spelling of alias{}(), kk:t166-macro;
  //       texts/t166-macro/kore.txt) or alias-rec{}() is R3e (or its hook's row): bears.
  //   - K224D (k-rust-a8's rulings of 2026-12-12 on K224C's caveat): a no-junk sentence holds in that
  //     model only where every element of S there is a listed generator's term. Where it is, the
  //     sentence holds there jointly with the facts, whether or not it lists F or S is F's sort, so
  //     it is set aside at any sort (njLists is not asked). Where some symbol
  //     of S is not listed, its terms are elements of S the sentence must identify with listed
  //     ones, and that identification, beside one-way facts and finite sorts, can force F(.., ε, ..)
  //     to be a written term's element. So the sentence is set aside only where (keptNjWhole):
  //       - every declared symbol with result S is listed (njNoOther over symIds: the ruling's
  //         test). njNoOther also asks it of a parametric symbol whose result is a sort variable
  //         other than inj, whose instance at S is a symbol at S; a parametric symbol is never
  //         listed whole (NJINST), so such a declaration makes the sentence bear;
  //       - no hook fixes S's carrier (finPlainSort): a hooked sort's domain values are elements no
  //         symbol lists;
  //       - no written subsort pair is below S (sortHasBelow): an injected element is one no
  //         symbol of result S lists;
  //       - no sentence of the scope and no step term applies an injection into S at all
  //         (njMcInjAll with no generator passed over): inj{X, S} applied off the written pairs is
  //         a symbol at S all the same (the reading of rule [latent5b-nojunk-inj-off-relation]).
  //     The last three are a8's ruling's conditions beside the declared symbols; each refuses more only, and each is a source of S's elements in the free model
  //     that no listed symbol writes. Otherwise the sentence bears like any non-fact sentence at a
  //     sort of C (control native/controls/c6288: an unlisted b at T, apart from c and a, beside a
  //     no-junk sentence listing c and a, leaves no model; its twin c6289 lists b and keeps
  //     unwritable; c6290: \or{Q}(q, \bottom) beside h : T -> Q one-valued and one-way, h unlisted,
  //     makes Q = {q} and so c(ε) = a).
  //   - The component (keptSorts). Take the undirected sort graph whose edges join:
  //       - the argument sorts and result sort of every declared symbol of no sort parameter;
  //       - every written subsort pair;
  //       - the sorts every sentence of the scope holds among its factSorts. This takes in the
  //         injections and parametric instances the text writes, and is more than the ruling's
  //         edges, so it only refuses more. An instance G{S1, .., Sn} applied in a sentence holds
  //         its declaration's argument and result sorts with each sort parameter replaced by Si
  //         (keptPatSorts' rule [keeps2-kept-instance-sorts], KEEPS2): a parametric declaration
  //         gives no edge of its own (its sorts hold variables), and each instance a sentence states
  //         something of joins the sorts it is at.
  //     C is the connected component of F's argument and result sorts. A sentence holds sorts of one
  //     component only. One wholly outside C is about other sorts: a model of it beside the free
  //     model on C is a model of both, and no symbol joins the two, so it leaves C's terms apart.
  //     This subsumes the cone of written supersorts (kk:t399-inj-coherence-convention (1), (3)) and
  //     every one-to-one symbol out of a kept sort (K224C-A).
  //   - A sentence bears (keptOne) unless it is set aside by form, where any of these holds:
  //       - it applies F (Gs; implied by the sort test, since factSorts holds F's declared sorts);
  //       - it writes a sort variable (V: it is stated at every sort);
  //       - it holds a sort of C among its factSorts.
  // The scope is cxSens: every stated sentence but a claim, read or unread. A sentence holds in every
  // model whether kore.k reads it or not. The gate-read forms (GATEREAD2, ovlInvRecord's) are tested
  // like the rest.
  // This replaces K224B's two proxies, cxEqualities' left-head key (K224B-D) and ctorOffApplies'
  // sentences applying F (K224B-E). cxEqs and cxEqualities are still read, as the facts kore.k holds.
  // F must be declared with no sort parameter (keptDeclared). ev reaches an application with no sort
  // argument only, so any other F is refused, not passed.
  // K224D: the no-junk sentences that are set aside (keptWhole) are found once, before the scan,
  // and the scan carries their List, not the Ctx: the facts' first Set is a concatenation whose
  // definedness k-rust leaves undecided, and the scan's orElseBool would carry it in the operand it
  // skips.
  rule keptBears(_, _, .List, _, _) => false
  // K224D: the scan is a dispatch on each sentence's verdict (keptBearsBy), not an orElseBool. The
  // sentences left hold their senInfo Sets, concatenations whose definedness k-rust leaves
  // undecided, and an orElseBool would carry them in the operand it skips (kink-flow refused every
  // unwritable control's run as a short-circuit reading).
  rule keptBears(Sy, Ws, ListItem(unreadSen(_, P:KorePattern, _, I:SenInfo)) L, F:KoreSymbolId, Ts)
    => keptBearsBy(keptOne(keptForm(Ws, P, F), I, keptPatSorts(Sy, P), F, Ts), Sy, Ws, L, F, Ts)
  rule [k224c-kept-read-bears]: keptBears(Sy, Ws, ListItem(readSen(P:KorePattern, I:SenInfo)) L, F:KoreSymbolId, Ts)
    => keptBearsBy(keptOne(keptForm(Ws, P, F), I, keptPatSorts(Sy, P), F, Ts), Sy, Ws, L, F, Ts)
  rule keptBears(Sy, Ws, ListItem(_) L, F:KoreSymbolId, Ts) => keptBears(Sy, Ws, L, F, Ts) [owise]
  rule keptBearsBy(true, _, _, _, _, _) => true
  rule keptBearsBy(false, Sy, Ws, L, F:KoreSymbolId, Ts) => keptBears(Sy, Ws, L, F, Ts)
  rule [k224c-kept-fact-aside]: keptForm(Ws, P:KorePattern, _:KoreSymbolId)
    => isTopSen(P) orBool P in Ws
  // K224D: the no-junk sentences of the scope, at any sort, that list every source of their sort's
  // elements (keptNjWhole, k-rust-a8's ruling of 2026-12-12 that listing F is not required).
  rule keptWholeIn(_, _, _, .List, _) => .List
  rule keptWholeIn(At, Sy, Is, ListItem(P:KorePattern) L, Fs:Set)
    => keptWholeAdd(keptAsideBy(keptTreeFact(P), keptWholeOne(njAt(P), At, Sy, Is, P), At, Sy, Fs, P), P, keptWholeIn(At, Sy, Is, L, Fs))
  rule keptWholeIn(At, Sy, Is, ListItem(_) L, Fs:Set) => keptWholeIn(At, Sy, Is, L, Fs) [owise]
  // Only the one-value, disjoint-head and one-way facts of section 3
  // hold of free trees. In particular X:S = Y:S has no applied symbols
  // for keptFreeAll to check, but bounds the carrier itself. Leave it
  // in the component scan even when factInst has read it.
  rule keptTreeFact(P:KorePattern) => factOf(noFacts(), P) =/=K noFacts()
    requires keptOneValSen(P) orBool keptSeparation(P)
  rule keptTreeFact(_) => false [owise]
  rule keptSeparation(\not { _:KoreSort } ( \and { _:KoreSort } ( _:KorePatterns ) )) => true
  rule keptSeparation(\implies { _:KoreSort } ( \and { _:KoreSort } ( _:KorePatterns ) , _:KorePattern )) => true
  rule keptSeparation(_) => false [owise]
  rule keptWholeOne(false, _, _, _, _) => false
  rule keptWholeOne(true, At, Sy, Is, P:KorePattern) => keptNjWhole(At, Sy, Is, P)
  rule keptWholeAdd(true, P:KorePattern, Ws) => ListItem(P) Ws
  rule keptWholeAdd(false, _, Ws) => Ws
  // K224F (k-rust-a8's ruling of 2026-12-12 after V-K224E, its blocks K224E-A and K224E-B): a fact form
  // or a complete no-junk sentence is set aside only where every symbol it applies is keptFree, or the
  // sentence is a one-value sentence and each other symbol it applies is a keptHookOne row (keptFreeAll,
  // the matrix's rows R1 and R4 above). K224E kept a fact at any unhooked symbol, and an unhooked u into
  // Bool's two-element carrier is no tree constructor: one-way and apart facts of u and v there bound T
  // to one element (V-K224E-probes q1; control native/controls/c6294-k224f-bool-oneway-collapse-over-make).
  // The two Bools are computed before they are joined (keptAsideBy), as in the scan.
  rule keptAsideBy(false, false, _, _, _, _) => false
  rule keptAsideBy(_, _, At, Sy, Fs:Set, P:KorePattern) => keptFreeAll(At, Sy, Fs, symsList(P), keptOneValSen(P)) [owise]
  rule keptFreeAll(_, _, _, .List, _) => true
  rule keptFreeAll(At, Sy, Fs:Set, ListItem(G:KoreSymbolId) L, O:Bool) => keptFreeAllBy(keptFreeAt(At, Sy, Fs, G, O), At, Sy, Fs, L, O)
  rule keptFreeAll(At, Sy, Fs:Set, ListItem(_) L, O:Bool) => keptFreeAll(At, Sy, Fs, L, O) [owise]
  rule keptFreeAllBy(false, _, _, _, _, _) => false
  rule keptFreeAllBy(true, At, Sy, Fs:Set, L, O:Bool) => keptFreeAll(At, Sy, Fs, L, O)
  rule [k224f-kept-free-at]: keptFreeAt(At, Sy, Fs:Set, G:KoreSymbolId, O:Bool) => G in Fs orBool (O andBool keptOneVal(At, Sy, G))
  // keptFree, the one predicate (row R1): G is freely interpreted in M, a tree constructor. G carries no
  // hook attribute in hook's form (presence, hookForm: a symbol with two hook attributes that differ,
  // or one naming no hook of the library, is hooked all the same, though hookOf may answer "";
  // K224E-B; the head in another form, hook{}() or hook{}(inert{}()), names no hook and states
  // nothing, a8's ruling ATTRFORM-2 of 2026-12-15, so G is read as its twin without it), no
  // equation attribute (keptFreeAttrs), and is declared with no sort parameter; its result sort is
  // plain (keptPlain). Argument sorts are not tested: a tree constructor is one-valued, one-to-one and
  // apart from other heads over any non-empty argument sets (the matrix's note). keptFrees collects
  // the Set once per scan, over symIds.
  rule keptFrees(_, _, _, .List) => .Set
  rule keptFrees(At, Sy, Is, ListItem(G:KoreSymbolId) L) => keptFreeAdd(keptFree(At, Sy, Is, G), G, keptFrees(At, Sy, Is, L))
  rule keptFrees(At, Sy, Is, ListItem(_) L) => keptFrees(At, Sy, Is, L) [owise]
  rule keptFreeAdd(true, G:KoreSymbolId, Fs:Set) => SetItem(G) |Set Fs
  rule keptFreeAdd(false, _, Fs:Set) => Fs
  rule [k224f-kept-free]: keptFree(At, Sy, Is, G:KoreSymbolId)
    => keptFreeBy(notBool hookForm(At, G) andBool keptFreeAttrs(At, G), At, Is, Sy:Map [ G ] orDefault G)
  rule keptFreeBy(true, At, Is, sym(.KoreSortVars, _:KoreSorts, R:KoreSort, _)) => keptPlain(At, Is, R)
  rule keptFreeBy(_, _, _, _) => false [owise]
  // K224F (k-rust-a8's ruling of 2026-12-12 on K224F): a one-value fact (1v, fn, tot, dflt) is aside at
  // a keptHookOne row (R4) and at an R2 symbol: unhooked, no sort parameter, no equation attribute, its
  // result sort hooked or with domain values (cycUnhooked false). M interprets an R2 symbol as the
  // constant function onto one fixed element of its result carrier, which is not empty, so its one
  // value holds there; every other R2 cell bears, so no set-aside fact says more of it.
  rule [k224f-kept-one-val]: keptOneVal(At, Sy, G:KoreSymbolId)
    => keptHookOne(Sy, At, G) orBool keptConstBy(notBool hookForm(At, G) andBool keptFreeAttrs(At, G), At, Sy:Map [ G ] orDefault G)   // unhooked: keptFree's hookForm
  rule keptConstBy(true, At, sym(.KoreSortVars, _:KoreSorts, R:KoreSort, _)) => notBool cycUnhooked(At, R)
  rule keptConstBy(_, _, _) => false [owise]
  // The attributes that state an equation or a rewriting of G's applications, so that G is no tree
  // constructor (row R3e): assoc, comm, idem and unit (kk:t406's conventions), sortInjection (t399's
  // coherence), overload and symbol-overload (t407; symbol-overload in its declared form, ovlForm,
  // overload by name: no entry writes it, so it has no declared form to read; ovlAttrIn reads attrsAt
  // over attrsFor(At, G), which holds G's List as At does (attrsForName), so it gives At's value). K's
  // macro and alias attributes are not read here in any form: kk:t166-macro is a frontend entry (K
  // applies macro rules during compilation) and no entry gives them a reading in a KORE text, so by
  // ATTR-UNREAD they state no equation or rewriting of G (a8's ruling MACRO-UNREAD, 2026-12-15, which
  // retires K224G's reading of them).
  // keptFreeAttrs reads its seven facts over attrsFor(At, G) (section 3 of kore-theory.k), on which
  // symHas and symHasNamed at G, so lawAttr and injAttr at G, give At's values; it is asked of every
  // declared symbol, and over At each fact cost two lookups charged by At's size.
  rule keptFreeAttrs(At, G:KoreSymbolId) => keptFreeAttrsIn(attrsFor(At, G), G)
  rule keptFreeAttrsIn(At, G:KoreSymbolId)
    => notBool (lawAttr(At, G, #token("assoc", "KoreId")) orBool lawAttr(At, G, #token("comm", "KoreId"))
                orBool lawAttr(At, G, #token("idem", "KoreId")) orBool unitAttr(At, G)
                orBool injAttr(At, G)
                orBool symHasNamed(At, G, #token("overload", "KoreId")) orBool ovlAttrIn(attrsAt(At, G)))
  // A plain result sort (rows R2 and R3 fail it): no sort argument, no hook, no hasDomainValues{}()
  // (finPlainSort), no written subsort pair below it, and no injection into it applied in the scope's
  // sentences or step terms (njMcInjAll, as keptNjWhole asks it).
  rule [k224f-kept-plain]: keptPlain(At, Is, R:KoreSort)
    => finPlainSort(At, R) andBool notBool keptHasBelow(writtenPairs(At), R) andBool notBool njTargetsSort(Is, R)
  // The hooks whose symbol has exactly one value at every argument tuple of its carrier, at the library's
  // signature (c1Sig over cSigOf, kk:t405-hook-attribute [ruling.kore] (2)'s test): K's text states the
  // hook's value at every tuple there, and t405 (2) holds G(v1, .., vn) = w, one element, at each, so a
  // one-value sentence or functional{}() / total{}() at G states nothing the hook does not. LIST.element:
  // ListItem(v), one list at every v; LIST.size: the length of every list, one Int (domains.md:1039, as
  // hbList reads it); SET.element: SetItem(v), one set at every v; SET.difference: the items of the
  // first set not in the second, one set at every two sets (kk:t503-set-difference-intersection, settled;
  // cSigOf's KKCOLLQ rows, the total SET operations). Any other hook is not listed and its one-value fact
  // bears (floor loss, accepted). hookOf answers "" at a symbol whose hook attributes name two library
  // operations, which no row names, so such a symbol is no row (R6); beside foreign strings only, the
  // library hook's row (hookBeside, section 11).
  rule keptHookOne(Sy, At, G:KoreSymbolId) => keptHookOneRow(hookOf(At, G)) andBool c1Sig(Sy, At, Sy:Map [ G ] orDefault G, cSigOf(hookOf(At, G)))
  rule keptHookOneRow("LIST.element") => true
  rule keptHookOneRow("LIST.size") => true
  rule keptHookOneRow("SET.element") => true
  rule keptHookOneRow("SET.difference") => true
  rule keptHookOneRow(_) => false [owise]
  rule keptOneValSen(\exists { _:KoreSort } ( `kore'ElemVar`(V:KoreId, S:KoreSort) ,
                       \equals { _:KoreSort , _:KoreSort } ( `kore'ElemVar`(V, S) , `kore'App`(_:KoreSymbolId, .KoreSorts, _:KorePatterns) ) )) => true
  rule keptOneValSen(\exists { _:KoreSort } ( `kore'ElemVar`(V:KoreId, S:KoreSort) ,
                       \equals { _:KoreSort , _:KoreSort } ( `kore'App`(_:KoreSymbolId, .KoreSorts, _:KorePatterns) , `kore'ElemVar`(V, S) ) )) => true
  rule keptOneValSen(_) => false [owise]
  // The attribute path (the matrix's attribute columns): at a symbol G whose declared sorts meet the
  // component (or that is parametric, whose instances may be at any sort), an attribute fact bears
  // unless G is keptFree. injective{}() (kk:t493), constructor{}() (one way, apartness and, under
  // kk:t396-ctor-attribute-alone's default, no junk) and the equation attributes (keptFreeAttrs) bear
  // at every other G; functional{}(), total{}() and a non-function symbol's default one value
  // (kk:t400-ctor-functional) bear unless the hook gives the one value itself (keptHookOne). At a
  // keptFree G, constructor{}() bears unless G is in keptCtorWhole (K224G, below).
  rule keptAttrs(_, _, _, _, .List, _) => false
  // keptHookMeets, the cheap test, is read first, and keptAttrStates (G's attribute facts, a dozen
  // attribute reads) only where it holds (keptAttrsMeet): keptAttrBy(A, false) is A andBool false,
  // false at every A keptAttrStates gives, a Bool of attribute lookups, Set tests and keptOneVal, each
  // total over values, so defined (ANDSC3; the costly test reached by one rule per value of the cheap
  // one, ANDSC4). So a symbol whose sorts meet no target costs the scan one test (review r18
  // inv-triage, insert-unused-declarations). Cost only; no value changes.
  rule keptAttrs(At, Sy, Fs:Set, Ks:Set, ListItem(G:KoreSymbolId) L, Ts) => keptAttrsMeet(keptHookMeets(Sy:Map [ G ] orDefault G, Ts), At, Sy, Fs, Ks, G, L, Ts)
  rule keptAttrsMeet(false, At, Sy, Fs:Set, Ks:Set, _, L, Ts) => keptAttrs(At, Sy, Fs, Ks, L, Ts)
  rule keptAttrsMeet(true, At, Sy, Fs:Set, Ks:Set, G:KoreSymbolId, L, Ts) => keptAttrsBy(keptAttrBy(keptAttrStates(At, Sy, Fs, Ks, G), true), At, Sy, Fs, Ks, L, Ts)
  rule keptAttrs(At, Sy, Fs:Set, Ks:Set, ListItem(_) L, Ts) => keptAttrs(At, Sy, Fs, Ks, L, Ts) [owise]
  rule keptAttrsBy(true, _, _, _, _, _, _) => true
  rule keptAttrsBy(false, At, Sy, Fs:Set, Ks:Set, L, Ts) => keptAttrs(At, Sy, Fs, Ks, L, Ts)
  rule keptAttrBy(A:Bool, B:Bool) => A andBool B
  rule [k224f-kept-attr]: keptAttrStates(At, Sy, Fs:Set, Ks:Set, G:KoreSymbolId)
    => keptAttrStatesBy(G in Fs,
                        ctorAttr(At, G, #token("injective", "KoreId")) orBool ctorAttr(At, G, #token("constructor", "KoreId")) orBool notBool keptFreeAttrs(At, G),
                        notBool keptOneVal(At, Sy, G) andBool (ctorAttr(At, G, #token("functional", "KoreId")) orBool ctorAttr(At, G, #token("total", "KoreId")) orBool notBool fnAttr(At, G)),
                        ctorAttr(At, G, #token("constructor", "KoreId")) andBool notBool G in Ks)
  rule [k224g-kept-ctor-whole]: keptAttrStatesBy(true, _, _, C:Bool) => C
  rule keptAttrStatesBy(false, M:Bool, O:Bool, _) => M orBool O
  // K224G (DEEPREVIEW V-K224F, K224F-A; k-rust-a8's ruling of 2026-12-12): the keptFree symbols whose
  // constructor{}() is set aside, the matrix's cell R1 x ctor. Under kk:t396-ctor-attribute-alone's
  // decided default (constructors-unless-equated) the attribute states no junk at G's result sort S as
  // well as no confusion: every element of S is built by a generator of S (t396 [ruling.kore] (14)). M's
  // S is the trees of every keptFree symbol of result S, so that no junk holds in M only where every
  // keptFree symbol of S is a generator. The test asks more: every declared symbol of result S is
  // keptFree and carries constructor{}() (Cs, keptCtors). Then S's trees are exactly the generators'
  // terms (S is plain, so no injection and no domain value is an element), and the attribute's no
  // confusion holds as at 1w and ap. Where some symbol of S lacks the attribute, or is not keptFree, G's
  // constructor{}() bears (control native/controls/c6299-k224g-ctor-nojunk-partial-collapse-over-make:
  // c lacks it beside a carrying it, and T = {a} under the default; its twin c6319 keeps unwritable).
  // The test is njNoOther(At, Sy, S, Cs, symIds(At)), keptNjWhole's test of a written no-junk sentence's
  // generators, made at every S at once: keptCtorOff gathers, over the declared symbols D not in Cs, the
  // result sort of each, and keptAnySort where D's declared result is a sort variable and D carries no
  // sortInjection{}() (njNoOtherDecl's two cases), so G is kept where neither keptAnySort nor its result
  // sort is gathered.
  rule keptCtorWhole(At, Sy, Fs:Set, L:List) => keptCtorPick(Sy, keptCtors(At, Fs, L), keptCtorOff(At, Sy, listSet(keptCtors(At, Fs, L)), L))
  rule keptCtors(_, _, .List) => .List
  rule keptCtors(At, Fs:Set, ListItem(G:KoreSymbolId) L) => ListItem(G) keptCtors(At, Fs, L)
    requires G in Fs andBool ctorAttr(At, G, #token("constructor", "KoreId"))
  rule keptCtors(At, Fs:Set, ListItem(_) L) => keptCtors(At, Fs, L) [owise]
  rule keptCtorOff(_, _, _, .List) => .Set
  rule keptCtorOff(At, Sy, Cs:Set, ListItem(D:KoreSymbolId) L) => keptCtorOffDecl(At, D, Sy:Map [ D ] orDefault D) |Set keptCtorOff(At, Sy, Cs, L)
    requires D in_keys(Sy) andBool notBool D in Cs
  rule keptCtorOff(At, Sy, Cs:Set, ListItem(_) L) => keptCtorOff(At, Sy, Cs, L) [owise]
  rule keptCtorOffDecl(At, D:KoreSymbolId, Sd:SymDecl)
    => SetItem(resultOf(Sd)) |Set #if finVarResult(Sd) andBool notBool symHas(At, D, #token("sortInjection", "KoreId")) #then SetItem(keptAnySort) #else .Set #fi
  rule keptCtorOffDecl(_, _, _) => .Set [owise]   // an entry that is no SymDecl, passed over as njNoOtherDecl passes it
  rule keptCtorPick(_, .List, _) => .Set
  rule keptCtorPick(Sy, ListItem(G:KoreSymbolId) L, Off:Set) => SetItem(G) |Set keptCtorPick(Sy, L, Off)
    requires notBool keptAnySort in Off andBool notBool resultIn(Sy:Map [ G ] orDefault G) in Off
  rule keptCtorPick(Sy, ListItem(_) L, Off:Set) => keptCtorPick(Sy, L, Off) [owise]
  rule keptHookMeets(sym(.KoreSortVars, As:KoreSorts, R:KoreSort, _), Ts) => keptMeets(keptGroundIn(sortList(As) ListItem(R)), Ts)
  rule keptHookMeets(_, _) => true [owise]
  // K224F: at least one generator is listed (njGens not empty). With none, the sentence states S empty,
  // which no model has (every sort is not empty), and M's S is not empty; so it bears.
  rule [k224d-kept-nojunk-whole]: keptNjWhole(At, Sy, Is, \or { S:KoreSort } ( Ds:KorePatterns ))
    => njNoOther(At, Sy, S, njGens(Ds), symIds(At)) andBool njGens(Ds) =/=K .Set
       andBool keptPlain(At, Is, S)
  rule keptNjWhole(_, _, _, _) => false [owise]
  // A written pair A < S (the facts' sortHasBelow(S), read from the written pairs themselves).
  rule keptHasBelow(.List, _) => false
  rule keptHasBelow(ListItem(subPair(_, B:KoreSort)) L, S:KoreSort) => B ==K S orBool keptHasBelow(L, S)
  rule keptHasBelow(ListItem(_) L, S:KoreSort) => keptHasBelow(L, S) [owise]
  rule keptSenPats(.List) => .List
  rule keptSenPats(ListItem(unreadSen(_, P:KorePattern, _, _)) L) => ListItem(P) keptSenPats(L)
  rule keptSenPats(ListItem(readSen(P:KorePattern, _)) L) => ListItem(P) keptSenPats(L)
  rule keptSenPats(ListItem(_) L) => keptSenPats(L) [owise]
  rule isTopSen(\top { _:KoreSort } ( )) => true
  rule isTopSen(_) => false [owise]
  rule keptOne(true, _, _, _, _) => false
  rule [k224c-kept-sort-bears]: keptOne(false, senInfo(Gs:Set, _, _, V:Bool, _), Ks:List, F:KoreSymbolId, Ts:Set)
    => keptOneBy(intersectSet(SetItem(F), Gs) =/=K .Set, V, keptMeets(Ks, Ts))
  // The three tests are computed before they are joined, so no skipped operand holds a Set.
  rule keptOneBy(A:Bool, B:Bool, C:Bool) => A orBool B orBool C
  rule keptOne(_, _, _, _, _) => true [owise]   // not reached: senInfoOf gives a senInfo
  rule keptDeclared(Sy, F:KoreSymbolId) => keptDeclOf(Sy:Map [ F ] orDefault F)
  rule keptDeclOf(sym(.KoreSortVars, _:KoreSorts, _:KoreSort, _)) => true
  rule keptDeclOf(_) => false [owise]
  rule [k224c-kept-component]: keptSorts(At, Sy, Us, F:KoreSymbolId)
    => keptGrow(symEdges(Sy, symIds(At)) pairEdges(writtenPairs(At)) senEdges(Sy, Us), keptSeed(Sy:Map [ F ] orDefault F))
  rule keptSeed(sym(.KoreSortVars, As:KoreSorts, R:KoreSort, _)) => listSet(sortList(As)) |Set SetItem(R)
  rule keptSeed(_) => .Set [owise]   // keptDeclared refuses such an F
  rule keptGrow(Es, S) => keptGrowTo(Es, S, keptPass(Es, S))
  rule keptGrowTo(_, S, S2) => S2 requires size(S2) ==Int size(S)
  rule keptGrowTo(Es, _, S2) => keptGrow(Es, S2) [owise]
  rule keptPass(.List, S) => S
  rule keptPass(ListItem(E:Set) L, S) => keptPass(L, keptJoin(E, S))
  rule keptPass(ListItem(_) L, S) => keptPass(L, S) [owise]
  rule keptJoin(E, S) => S |Set E requires intersectSet(E, S) =/=K .Set
  rule keptJoin(_, S) => S [owise]
  rule symEdges(_, .List) => .List
  rule symEdges(Sy, ListItem(G:KoreSymbolId) L) => ListItem(listSet(keptDeclListOf(Sy:Map [ G ] orDefault G))) symEdges(Sy, L)
  rule symEdges(Sy, ListItem(_) L) => symEdges(Sy, L) [owise]
  rule pairEdges(.List) => .List
  rule pairEdges(ListItem(subPair(A:KoreSort, B:KoreSort)) L) => ListItem(SetItem(A) SetItem(B)) pairEdges(L)
  rule pairEdges(ListItem(_) L) => pairEdges(L) [owise]
  rule senEdges(_, .List) => .List
  rule senEdges(Sy, ListItem(unreadSen(_, P:KorePattern, _, _)) L) => ListItem(listSet(keptPatSorts(Sy, P))) senEdges(Sy, L)
  rule senEdges(Sy, ListItem(readSen(P:KorePattern, _)) L) => ListItem(listSet(keptPatSorts(Sy, P))) senEdges(Sy, L)
  rule senEdges(Sy, ListItem(_) L) => senEdges(Sy, L) [owise]
  // K224D: a sentence's sorts for the component and the sort test, as factSorts (sortsHere and
  // declSorts, over every subpattern) but with no sort variable: a sort variable is a sentence's own
  // parameter, not a sort of the signature, and a sentence whose terms hold one bears by V
  // (termSortVars). factSorts' Set mixes sort variables (KoreId) with sorts (Sort'App), a
  // concatenation whose definedness k-rust leaves undecided, so the scan reads this List instead.
  rule keptPatSorts(Sy, P:KorePattern) => keptGroundIn(sortsHere(P)) keptDeclList(Sy, P) keptPatSortsAll(Sy, subPatterns(P))
  rule keptPatSortsAll(_, .List) => .List
  rule keptPatSortsAll(Sy, ListItem(P:KorePattern) L) => keptPatSorts(Sy, P) keptPatSortsAll(Sy, L)
  rule keptPatSortsAll(Sy, ListItem(_) L) => keptPatSortsAll(Sy, L) [owise]
  rule keptGroundIn(.List) => .List
  rule keptGroundIn(ListItem(S:KoreSort) L) => ListItem(S) keptGroundIn(L) requires keptGround(S)
  rule keptGroundIn(ListItem(_) L) => keptGroundIn(L) [owise]
  rule keptGround(`kore'Sort'App`(_:KoreId, Ss:KoreSorts)) => keptGroundAll(Ss)
  rule keptGround(_) => false [owise]
  rule keptGroundAll(.KoreSorts) => true
  rule keptGroundAll(`kore'Sorts`(S:KoreSort, Ss:KoreSorts)) => keptGroundBoth(keptGround(S), Ss)
  rule keptDeclList(Sy, `kore'App`(F:KoreSymbolId, .KoreSorts, _:KorePatterns)) => keptDeclListOf(Sy:Map [ F ] orDefault F)
    requires F in_keys(Sy)
  // KEEPS2 (ASTRAVERIFY3 REV2-01): an application of an instance G{S1, .., Sn} of a parametric
  // declaration G{V1, .., Vn}(A1, .., Am) : R. A sentence is stated about the instance, which is the
  // symbol at the sorts the declaration's sorts become with each Vi replaced by Si (instOf, substSorts),
  // so the sentence holds those sorts, argument and result, as it holds a plain symbol's declared sorts.
  // Before, only the written sort arguments were read (sortsHere), and p{O}(Y:O), p{X}(X) : T, held O
  // alone: neither the component (senEdges) nor the sort test (keptOne) saw T, though the sentence states
  // p{O}(y) = T's whole carrier at each y, and with p's function{}() T is one element (control
  // native/controls/c7120-keeps2-parametric-instance-result-collapse-over-make). The instance's sorts that
  // still hold a sort variable (the sentence's own parameter) are dropped as keptGroundIn drops them; such
  // a sentence bears by its sort variable (termSortVars) all the same.
  rule [keeps2-kept-instance-sorts]: keptDeclList(Sy, `kore'App`(F:KoreSymbolId, `kore'Sorts`(S:KoreSort, Ss:KoreSorts), _:KorePatterns))
    => keptInstList(Sy:Map [ F ] orDefault F, `kore'Sorts`(S, Ss))
    requires F in_keys(Sy)
  rule keptDeclList(_, _) => .List [owise]
  rule keptDeclListOf(sym(.KoreSortVars, As:KoreSorts, R:KoreSort, _)) => keptGroundIn(sortList(As) ListItem(R))
  rule keptDeclListOf(_) => .List [owise]
  rule keptInstList(sym(Vs:KoreSortVars, As:KoreSorts, R:KoreSort, _), Ss:KoreSorts) => keptInstBy(instOf(Vs, Ss, .Map), As, R)
  rule keptInstList(_, _) => .List [owise]
  rule keptInstBy(theta(Th:Map), As:KoreSorts, R:KoreSort) => keptGroundIn(sortList(substSorts(Th, As)) ListItem(substSort(Th, R)))
  rule keptInstBy(_, _, _) => .List [owise]   // another number of sort arguments: an invalid text, refused before
  rule keptMeets(.List, _) => false
  rule keptMeets(ListItem(X:KoreSort) L, Ts) => keptMeetsBy(X in Ts, L, Ts)
  rule keptMeets(ListItem(_) L, Ts) => keptMeets(L, Ts) [owise]
  rule keptMeetsBy(true, _, _) => true
  rule keptMeetsBy(false, L, Ts) => keptMeets(L, Ts)
  rule keptGroundBoth(true, Rs:KoreSorts) => keptGroundAll(Rs)
  rule keptGroundBoth(false, _) => false
  rule plainUnit(U) => U ==K noUnit orBool U ==K unitVoid
  rule sibsHold(_, _, _, _, .KorePatterns) => true
  rule sibsHold(Cx, Sg, Stk, Th, `kore'Patterns`(P:KorePattern, Ps:KorePatterns)) => sibHolds(Cx, Sg, ev(Cx, Sg, Stk, Th, P)) andBool sibsHold(Cx, Sg, Stk, Th, Ps)
  // A sibling one element in every model: its value's walk finds no missing fact and it holds no
  // residual of unknown definedness (as makeArgsHold, section 12, reads an argument). An unwritable
  // sibling is the writer's own position, kept by this test one level down.
  rule [k224b-kept-siblings]: sibHolds(Cx, Sg, vals(ListItem(V:KorePattern))) => stepValuesIn(cxFa(Cx), Sg, V) ==K noWhy andBool unknownResids(Sg, V) ==K .List
  rule sibHolds(_, _, evStop(unwritable(_, _))) => true
  rule sibHolds(_, _, _) => false [owise]
  rule argRead(argStop(E)) => argStop(readStop(E))
  rule argRead(A) => A [owise]
  rule [k224-read-unwritable-ticket]: readStop(evStop(unwritable(_, E))) => evStop(unsupported(unwrittenOf(E)))
  rule readStop(X) => X [owise]
  rule unwrittenOf(E) => ticketListUnwritten() requires E ==String "kk:t356-list-off-range (1)" orBool E ==String "kk:t564-list-push"
  rule unwrittenOf(E) => ticketFreeSig() requires E ==String "kk:t778-ffi-hooks-ffitype"
  rule unwrittenOf(_) => ticketCollUnwritten() [owise]
  rule evArgsKept(_, _, _, _, .KorePatterns) => argVals(.KorePatterns)
  rule evArgsKept(Cx, Sg, Stk, Th, `kore'Patterns`(P:KorePattern, .KorePatterns))
    => consArg(ev(Cx, Sg, Stk, Th, P), argVals(.KorePatterns))
  // Two arguments or more: each argument pattern is valued once (argsValued), and an argument written
  // again in the same list takes the value read at its first place (argsFrom). Every argument of the
  // list is read at one context, readings, stack and valuation, and ev is a function of those and the
  // pattern, so a second reading of an equal pattern gives the same answer, and consArg folds the same
  // answers as before. Before, fst(d(N), d(N)) read d(N) twice at each level of a recursion through
  // it, 2^n readings at depth n (review r19 blind round 3, EVAL-T2-1's second series).
  rule [args-equal-once]: evArgsKept(Cx, Sg, Stk, Th, `kore'Patterns`(P:KorePattern, `kore'Patterns`(Q:KorePattern, Ps:KorePatterns)))
    => argsFrom(`kore'Patterns`(P, `kore'Patterns`(Q, Ps)), argsValued(Cx, Sg, Stk, Th, `kore'Patterns`(P, `kore'Patterns`(Q, Ps)), .Map))
  rule argsValued(_, _, _, _, .KorePatterns, M:Map) => M
  rule argsValued(Cx, Sg, Stk, Th, `kore'Patterns`(P:KorePattern, Ps:KorePatterns), M:Map)
    => argsValued(Cx, Sg, Stk, Th, Ps, M)
    requires P in_keys(M)
  rule argsValued(Cx, Sg, Stk, Th, `kore'Patterns`(P:KorePattern, Ps:KorePatterns), M:Map)
    => argsValued(Cx, Sg, Stk, Th, Ps, M [ P <- ev(Cx, Sg, Stk, Th, P) ])
    requires notBool P in_keys(M)
  rule argsFrom(.KorePatterns, _) => argVals(.KorePatterns)
  rule argsFrom(`kore'Patterns`(P:KorePattern, Ps:KorePatterns), M:Map) => consArg(argValIn(M [ P ] orDefault noApp), argsFrom(Ps, M))
  rule argValIn(E:EvRes) => E
  rule argValIn(_) => evStop(unsupported(ticketUnbuilt())) [owise]   // argsValued holds every pattern of the list: no run reaches it
  // An empty argument makes the application empty, whatever a sibling answers, but a sibling's no
  // model: that is a fact of the whole text and dominates (CTORPREM2, k-rust-a8's ruling (3)(b) of
  // 2026-12-02; jAnd's ground, section 7's premises). A sibling's ticket beside an empty argument
  // is dropped: the application is empty whatever the construct means. Before CTORPREM2 the no model
  // was dropped too (mutation ctorprem2-argnone-nomodel-dropped;
  // native/controls/c4344-ctorprem2-empty-arg-beside-no-model).
  rule argNoModel(argStop(E)) => isNoModelEnd(endOfEv(E))
  rule argNoModel(_) => false [owise]
  rule consArg(vals(.List), A) => argNone requires notBool argNoModel(A)
  rule [ctorprem2-empty-arg-no-model-l]: consArg(vals(.List), argStop(E)) => argStop(E) requires argNoModel(argStop(E))
  rule consArg(vals(ListItem(V:KorePattern)), argVals(Vs)) => argVals(`kore'Patterns`(V, Vs))
  rule consArg(vals(ListItem(_:KorePattern)), argNone) => argNone
  rule consArg(vals(ListItem(_:KorePattern)), argStop(E)) => argStop(E)
  rule consArg(vals(ListItem(_) ListItem(_) _), A) => consArg(evStop(unsupported(ticketEqS1())), A)
  rule consArg(E, argNone) => argNone requires notBool isValue(E) andBool notBool isNoModelEnd(endOfEv(E))
  rule [ctorprem2-empty-arg-no-model-r]: consArg(E, argNone) => argStop(E) requires notBool isValue(E) andBool isNoModelEnd(endOfEv(E))
  rule consArg(E, argVals(_)) => argStop(E) requires notBool isValue(E)
  rule consArg(E1, argStop(E2)) => argStop(worseEv(E1, E2)) requires notBool isValue(E1)

  // An application: of a non-function head (ctorSym), the term of its arguments' values; of
  // a function symbol (fnSym), its value (apply); of any other symbol, unsupported. ctorSym and
  // fnSym exclude each other (function), and one test chooses.
  rule symKind(Sy, At, F:KoreSymbolId)
    => #if ctorSym(Sy, At, F) #then ctorKind #else #if fnSym(Sy, At, F) #then fnKind #else otherKind #fi #fi
  rule evApp(ctorKind, Cx, Sg, Stk, F:KoreSymbolId, A) => ctorUnreadBy(Cx, F, cxUnread(Cx, F), ctorEqs(Cx, Sg, Stk, F, cxEqualities(Cx, F), evUnit(unitOf(cxSy(Cx), cxAt(Cx), F), cxFa(Cx), F, A)))
  // A constructor's application beside a sentence no reader takes that applies the constructor
  // (CTORPREM3, k-rust-a8's ruling (1) of 2026-12-02, binding; the constructor's counterpart of
  // UNREADEQ's covered application, rule [unreadeq-covered-ticket], section 7). kk:t12-eq-priority-
  // owise [ruling.kore] (3rd bullet) makes such a sentence, no equation axiom, a sentence of the
  // theory as written. Its form is one no reader holds, so kore.k cannot tell what it states of
  // Q(Vs): it may equate Q(Vs) with another term (and so join what a later match takes apart), or
  // leave the text no model (kk:t836-written-facts-no-denotation's kind, as at
  // native/controls/c2069-kreadctor7-t12-premise-no-model, whose constructor equation, left unread,
  // is the only route by which the run reaches the clash). Q(Vs) denotes its own element in every
  // model of the text, but a text with no model has no final configuration in any model
  // (kk:t340-hook-eq-values [ruling] (6)), so the value the constructor's equalities give (Q(Vs),
  // a right side's value, or the empty value of an empty argument) is not the end: the answer is
  // the ticket of the construct, the sentence kore.k does not read, unsupported:eq-off-form, one construct
  // one ticket (k-rust-a8's ruling of 2026-11-30, KDONETICKET). The empty value tickets too: an
  // empty application denotes the empty set in every model, but the unread sentence may still
  // leave the text no model. A no model stands (a sentence added to a theory with no model leaves
  // it none); a fork is evaluated again under each reading and meets this test there; any other
  // stop is already no value. Before CTORPREM3 the sentence was asked about at a function's
  // application only (cxUnread at coveredBy and uncoveredBy), and a constructor's term stood beside
  // it (mutation ctorprem3-unread-ctor-ignored; native/controls/c4380-ctorprem3-unread-ctor-
  // equation-no-model).
  //   - The gate (a8's: could the unread form constrain what this end rests on). Bool-dispatched
  //     over each sentence no reader takes (the unread part of cxSens: no simplification, no
  //     readAxiom or ovlAxiom sentence, none ovlInvRecord reads): a no-junk sentence (njAt) is
  //     judged as below; any other counts where cxUnread holds and it applies F (UNREADEQ's offSyms,
  //     less the constructor equations and the overload axioms their readers hold). Then whether
  //     the result is a value (coveredVal).
  //   - Set aside: a no-junk sentence \or{S}(D1, .., Dn) (njAt, the form section 5b's no-junk
  //     readers recognise) that lists F as a disjunct's generator (njLists), k-rust-a8's ruling of
  //     2026-12-02 (CTORPREM3 gate, binding: an unread sentence applying constructor k answers the
  //     ticket, other than a no-junk sentence that lists k as a disjunct). By meaning: the sentence
  //     states only that every element of S is some generator's value (t710 (2), (5)); it equates
  //     no two terms, and Q(Vs), F one of its generators, is such a value in every model, so it
  //     neither touches Q(Vs)'s value nor F's apartness (no term is equated with Q(Vs), and every
  //     element Q(Vs) denotes is already in the sentence's union). Its only effect is on the whole
  //     text, whether S's carrier can be what the read sentences need (no base: S left empty; an
  //     over-count: S's carrier too small for the read apartness), and that is P3, whether the
  //     text has a model, which kore.k does not compute, not this application's. So a function or a
  //     subsort at S (njNoOther, sortHasBelow) does not bring the sentence into F's gate either.
  //     A no-junk disjunct applies its head to bound variables only (njArgs), and lists it only where
  //     those are pairwise distinct (njGenOf, NJDIAG): there the disjunct is F's whole image and Q(Vs)
  //     lies in it. A disjunct that applies F at a repeated variable, \exists X. F(X, X), covers F's
  //     diagonal only, so Q(Vs) need not lie in the union, and the sentence does not list F: it
  //     applies F without listing it and is held as bearing at F's result sort (rule
  //     [ctorprem4-nojunk-omits-ctor-bears] below), the ticket. Before CTORPREM4 the sentence was set aside
  //     only with a base and no over-count (CTORPREM3's own extension, a8 unruled),
  //     so at a sort with a hook (Bool's no-junk sentence, finPlainSort) every constructor of the
  //     sort answered unsupported:eq-off-form, as did every generator of a sentence at a sort holding a
  //     symbol it does not list (njNoOther).
  //   - Held, the same ruling's other side: a no-junk sentence at F's result sort S that does not
  //     list F (rule [ctorprem4-nojunk-omits-ctor-bears]). It applies no F (or applies F at a repeated
  //     variable only, NJDIAG above), so cxUnread and offSyms are not asked of it, yet it bears on Q(Vs): every element of S is a listed generator's value, so
  //     Q(Vs)'s element, where it has one, is one of theirs, and a read apartness of F from the
  //     listed generators (written, or a reading's) then leaves the text no model
  //     (native/controls/c4382-ctorprem4-nojunk-omits-ctor-nomodel: k(b) one element, apart from a
  //     and from b, beside \or{S}(a, b, \bottom)). kore.k does not decide here whether Q(Vs) can be
  //     a listed generator's value, so the application answers the ticket. Only the sort S itself
  //     is asked: a no-junk sentence at a sort above S (through inj) is the whole-text gates'
  //     question, as above. So the scan runs at every constructor application, cxUnread no longer
  //     a guard of the whole gate: it guards the offSyms test of the sentences of other forms, as
  //     before.
  //   - A parametric constructor's application (an injection) is not on this path (ev reads an
  //     application with no sort argument only), so the gate needs no sort test.
  rule ctorUnreadBy(Cx, F:KoreSymbolId, U:Bool, E) => ctorOffBy(ctorOffApplies(cxSens(Cx), cxFa(Cx), F, U), coveredVal(E), E)
  rule [ctorprem3-unread-ctor-ticket]: ctorOffBy(true, true, _) => evStop(unsupported(ticketOffForm()))
  rule ctorOffBy(true, false, E) => E
  rule ctorOffBy(false, _, E) => E
  rule ctorOffApplies(.List, _, _, _) => false
  rule ctorOffApplies(ListItem(unreadSen(Vs:KoreSortVars, P:KorePattern, As, I:SenInfo)) L, facts(Fu, Di, In, At, Sy), F:KoreSymbolId, U:Bool)
    => ctorOffOne(U, njAt(P), P, F, ListItem(unreadSen(Vs, P, As, I)), At, Sy) orElseBool ctorOffApplies(L, facts(Fu, Di, In, At, Sy), F, U)
  rule ctorOffApplies(ListItem(_) L, Fa, F:KoreSymbolId, U:Bool) => ctorOffApplies(L, Fa, F, U) [owise]
  rule ctorOffOne(_, true, P:KorePattern, F:KoreSymbolId, _, _, Sy) => ctorNjOne(njLists(P, F), P, F, Sy)
  // At the one unread sentence ctorOffApplies passes, offSyms gives its symbols Gs where neither C
  // nor ovlFnAxiom holds, else .Set; so F is in it exactly where F is in Gs and neither holds. The
  // membership is tested first and ovlFnAxiom is read only where it holds (offSyms read it at every
  // sentence, twice where it was false). The skipped operand is defined (ANDSC3's condition):
  // ovlFnAxiom and every reader below it (ovlFnRight, sameResult, ovlFnPair, ovlAttr, ctorSym,
  // fnSym, totalFunction, ovlSorts, distinctVars, ovlArgs, ovlArg, ovlResult) are
  // total functions of values, reading maps only through in_keys and orDefault and sets through in
  // and |Set, so false at F not in Gs is the strict form's value (cost only; no value changes).
  rule ctorOffOne(true, false, _, F:KoreSymbolId, ListItem(unreadSen(_, P:KorePattern, As, senInfo(Gs, _, _, _, C:Bool))), At, Sy)
    => F in Gs andThenBool notBool (C orBool ovlFnAxiom(Sy, At, P, As))
  rule ctorOffOne(true, false, _, F:KoreSymbolId, Us, At, Sy) => F in offSyms(Us, At, Sy) [owise]   // not reached: ctorOffApplies passes one unreadSen
  rule ctorOffOne(false, false, _, _, _, _, _) => false
  rule [ctorprem4-nojunk-lists-ctor-aside]: ctorNjOne(true, _, _, _) => false
  rule [ctorprem4-nojunk-omits-ctor-bears]: ctorNjOne(false, \or { S:KoreSort } ( _:KorePatterns ), F:KoreSymbolId, Sy) => cycResIs(Sy, F, S)
  rule ctorNjOne(false, _, _, _) => false [owise]
  rule njLists(\or { _:KoreSort } ( Ds:KorePatterns ), F:KoreSymbolId) => F in njGens(Ds)
  rule njLists(_, _) => false [owise]
  // The equalities of a constructor-like symbol: the overload axiom of a constructor overloading a
  // function (section 3b, rule [t330-overload-equal-read]) and, judged after it, a written
  // equation between constructor terms (written(E), below; section 6, ctorEquality). At the
  // constructor's term Q(Vs) each is judged as an equation is (jdgEq; section 6's equalities,
  // withEqualities, with no equation's value beside them): where one applies, the value is its
  // right side's at the matching's valuation; where none does (the arguments the overload does not
  // cover), the term Q(Vs) itself; where the match or the right side has no verdict, its reason.
  // Q(Vs) is on the stack while its right side is evaluated, so a right side that reaches Q(Vs)
  // again is the cycle's ticket, as at a function (applyBy).
  rule ctorEqs(_, _, _, _, .List, R) => R
  rule ctorEqs(Cx, Sg, Stk, F:KoreSymbolId, ListItem(E:EqAx) Es, vals(ListItem(`kore'App`(F, .KoreSorts, Vs:KorePatterns))))
    => ctorEqsBy(`kore'App`(F, .KoreSorts, Vs) in Stk, Cx, Sg, Stk, F, Vs, ListItem(E) Es)
  // K224B: an argument's stop at an equated head is read (readStop, section 7, at evArgs): the
  // equation may give the application another value than one holding the argument (c(X) = a), so an
  // unwritable end does not pass it. keepsStop leaves no such stop here; this states it again where
  // the value is chosen.
  rule ctorEqs(_, _, _, _, _, R) => readStop(R) [owise]
  rule ctorEqsBy(true, _, _, _, _, _, _) => evStop(unsupported(ticketCycle()))
  // Q(Vs) is pushed as a frame of the bounded search (kore-step.k section 5, "the bounded search",
  // framed): past its share the application has no verdict, unsupported:search-bound, which claims nothing
  // (OBLIGATIONS T3); within it the equalities are judged at the stack that holds the frame.
  rule ctorEqsBy(false, Cx, Sg, Stk, F:KoreSymbolId, Vs:KorePatterns, Qs)
    => ctorFramed(framed(Cx, Stk, `kore'App`(F, .KoreSorts, Vs), Qs), Cx, Sg, F, Vs, Qs)
  rule ctorFramed(framedCut, _, _, _, _, _) => evStop(unsupported(ticketSearchBound()))
  rule ctorFramed(framedOk(Stk), Cx, Sg, F:KoreSymbolId, Vs:KorePatterns, Qs)
    => ctorEqsVal(withEqualities(Cx, Sg, Stk, Vs, ovlEqsOnly(Qs), evNoMember), Cx, Sg, Stk, F, Vs, writtenOnly(Qs))
  rule ctorEqsVal(evNoMember, Cx, Sg, Stk, F:KoreSymbolId, Vs:KorePatterns, Ws) => heldWalk(writtenOrderFree(), Cx, Sg, Stk, F, Vs, Ws)
  // Dispatched by rule, not by #if, so that the walk not taken is never evaluated.
  rule heldWalk(true, Cx, Sg, Stk, F:KoreSymbolId, Vs:KorePatterns, Ws) => heldClasses(Cx, Sg, Stk, F, Vs, heldKeyed(cxAt(Cx), Ws), .List)
  rule heldWalk(false, Cx, Sg, Stk, F:KoreSymbolId, Vs:KorePatterns, Ws) => writtenVal(Cx, Sg, Stk, F, Vs, Ws)
  // The written equations held at Q are judged each on its own, in a canonical order, and their
  // answers met (rule [written-values-order-free]). Every held equation is a sentence of the text,
  // and a text's theory is its set of sentences (a8, 2026-12-14, "sentence order is a same-theory
  // relation"), so neither which equation gives Q(Vs)'s value nor how much is evaluated to find it
  // may read their order. Before lane REPRESENTATIVE round 3 the walk returned the first that
  // applied (R15TL-03's shape at one head: g(c) = e and g(c) = m held at g answered {e} or {m} by
  // sentence order). Each equation's own answer is writtenVal at that equation alone, the rules
  // below unchanged: the term Q(Vs) where it says nothing (it fails, or the term stands), a value
  // where it applies, a stop or a no model where that stands.
  // The order (a8's ruling on PRE-REP-01, r16/pre-rep, "the meet: a value stands over a stop"). Each held
  // equation has a key read from its own right side (heldKeyOf): first whether the right side's
  // variables are among its left side's (variable cover, the filter of repSide's criteria), then
  // whether it is built only from constructors and domain values (criterion (1), a variable passing
  // as at [representative-mutual-cover]: every right side is read at its instances), then the fewer
  // nodes (criterion (2)). The key reads no name and no sentence order, and each equation has it
  // alone: a cover test between two equations' sides would compare variables of two sentences by
  // name, which an alpha-renaming changes. Equations of one key form a class; the classes are
  // judged best first, every equation of a class is judged, and the walk ends after the first class
  // that gives a value (rule [written-values-first-class-valued]). Judging a whole class keeps the
  // answer free of the order within it: stopped at its first value, one value, two values that tie
  // and an apart pair would answer V, Q(Vs) or no model by which was written first. The answers of
  // the classes judged meet so:
  //   - a value stands over a stop (rule [written-value-over-stop]). A value V from an applying held
  //     equation is Q(Vs) = V in every model of the text. A stop (evStop: a ticket, an unwritable
  //     value) from another equation claims nothing and cannot refute it: were the stopped
  //     equation's value apart from V, the text would have no model and V would stand vacuously
  //     (OBLIGATIONS T3, "Consequence"). So a stop absorbs only other stops (worseEv, below). An
  //     empty value (a right side \bottom that applies, Q(Vs) empty in every model) is such a value.
  //     An answer that is neither a value nor a stop still stands over the values, as before: a no
  //     model holds of the whole text whichever equation reached it ([t12-ctor-equation-no-model]'s
  //     grounds), and a parameter to fork on (evNeeds) or a conditioned premise (evCondOn) is judged
  //     again under each reading or condition, where the value is met again. Before (lanes
  //     REPRESENTATIVE round 3 to REP8) every stop stood over every value, so every held equation
  //     was judged at every frame of the bounded search (PRE-REP-01, r16/pre-rep: with N terminating
  //     equations c(X, Y) = h_i(X) written before a growing c(X, Y) = c(s(X), b), N x frames, the
  //     poll bound at N = 16, and whether the run ended read the sentence order);
  //   - the values: each applying equation names Q(Vs)'s element, so in every model they are one
  //     element. Where two of them each denote one element and are apart (anyApart, read from the
  //     apart facts, never from spelling; t396's no confusion sets two distinct constructor terms
  //     apart), no model has that element, and the answer is the unnamed no model (writtenTerms:
  //     anyApart reads the decided defaults' apartness, t396 among them, as meetEv's jFails does,
  //     so the no model may rest on a default and is not named; it ends as the interim ticket
  //     unsupported:eq-no-model). Only the classes judged are read for an apart pair: a value of a class
  //     never judged is not sought, which costs precision only (the value judged stands, vacuously
  //     where the text has no model). Otherwise the representative among the values is chosen by
  //     repSide's criteria (section 6, repBy: built only from constructors and domain values first,
  //     then the fewer nodes); where two tie at the top, no name-free criterion parts them and the
  //     term as written, Q(Vs), stays (a8's criterion 3). No criterion reads a name or an order;
  //   - an empty value beside a value is met as two members' are (meetEv).
  // The bounded search's cut (unsupported:search-bound: an equation's right side passed its share,
  // kore-step.k section 5) ends the walk after its class where that class gives no value (rule
  // [written-values-search-bound-stands]); the answers judged meet as above, so the ticket is
  // answered unless a no model or a fork judged beside it stands over it (worseEv's ranks). A value
  // in the cut's own class stands over it, as over any stop; the classes after it are not judged.
  // That is order-free because the classes are: whatever the sentence order, the walk judges the
  // same classes and meets the same answers. It gives up a value of a later class (the ticket,
  // which claims nothing, stands instead) and bounds the cost: past a cut every later class would
  // be judged at every frame the cut's chain unwinds through. Dropped, only whether a run ends or
  // which value of a later class is reached can change.
  // The alternative, the first written equation that applies (mutation written-values-first-taken,
  // an edit of rule [written-values-order-free]), is killed by the reorder pair
  // native/controls/c9815-written-values-ctor-and-other-a and c9816 (g(c) = b and g(c) = m held at
  // g, written in two orders). The alternative, every class judged and their values met (mutation
  // written-values-later-classes-judged, an edit of rule [written-values-first-class-valued]), is
  // killed by native/controls/c9861-held-class-later-outranks (c(X, a) = s(X) before c(X, a) = g(X)
  // in the order, g(h) = s(a): {s(a)} against the argued end {s(h)}, one element spelled by a class
  // the ruling does not evaluate).
  rule [written-values-order-free]: writtenOrderFree() => true
  rule heldKeyed(_, .List) => .List
  rule heldKeyed(At, ListItem(E:EqAx) Ws) => ListItem(keyedEq(heldKeyOf(At, E), E)) heldKeyed(At, Ws)
  rule heldKeyed(At, ListItem(_) Ws) => heldKeyed(At, Ws) [owise]   // not reached: writtenOnly gives equations only
  rule heldKeyOf(At, eqn(_, G:KoreSymbolId, Ts:KorePatterns, _, R:KorePattern, _))
    => heldKey(freeVars(R, .Set) <=Set freeVars(`kore'App`(G, .KoreSorts, Ts), .Set), ctorOnly(At, R, true), patNodes(R))
  rule heldKeyOf(_, _) => heldKey(false, false, 0) [owise]   // not reached: ctorHold holds eqn only
  rule heldKeyBefore(heldKey(C1:Bool, K1:Bool, N1:Int), heldKey(C2:Bool, K2:Bool, N2:Int))
    => #if C1 =/=Bool C2 #then C1 #else #if K1 =/=Bool K2 #then K1 #else N1 <Int N2 #fi #fi
  rule heldKeyBefore(_, _) => false [owise]
  rule heldBest(K, .List) => K
  rule heldBest(K, ListItem(keyedEq(L, _)) Ks) => heldBest(#if heldKeyBefore(L, K) #then L #else K #fi, Ks)
  rule heldBest(K, ListItem(_) Ks) => heldBest(K, Ks) [owise]
  rule heldClasses(Cx, Sg, Stk, F:KoreSymbolId, Vs:KorePatterns, ListItem(keyedEq(K, E)) Ks, Rs)
    => heldClass(Cx, Sg, Stk, F, Vs, heldBest(K, Ks), ListItem(keyedEq(K, E)) Ks, .List, .List, Rs)
  rule heldClasses(Cx, _, _, F:KoreSymbolId, Vs:KorePatterns, _, Rs) => writtenMeet(Cx, `kore'App`(F, .KoreSorts, Vs), Rs, .List, .List) [owise]
  // heldClass parts the keyed equations into the class of key K, each judged, and the rest.
  rule heldClass(Cx, Sg, Stk, F:KoreSymbolId, Vs:KorePatterns, K, ListItem(keyedEq(L, E)) Ks, Cs, Os, Rs)
    => heldClassAt(L ==K K, Cx, Sg, Stk, F, Vs, K, keyedEq(L, E), Ks, Cs, Os, Rs)
  rule heldClass(Cx, Sg, Stk, F:KoreSymbolId, Vs:KorePatterns, _, .List, Cs, Os, Rs)
    => heldNext(heldValued(`kore'App`(F, .KoreSorts, Vs), Cs), heldCut(Cs), Cx, Sg, Stk, F, Vs, Os, Rs Cs)
  rule heldClass(Cx, Sg, Stk, F:KoreSymbolId, Vs:KorePatterns, K, ListItem(_) Ks, Cs, Os, Rs) => heldClass(Cx, Sg, Stk, F, Vs, K, Ks, Cs, Os, Rs) [owise]   // not reached
  rule heldClassAt(true, Cx, Sg, Stk, F:KoreSymbolId, Vs:KorePatterns, K, keyedEq(_, E), Ks, Cs, Os, Rs)
    => heldClass(Cx, Sg, Stk, F, Vs, K, Ks, Cs ListItem(writtenVal(Cx, Sg, Stk, F, Vs, ListItem(E))), Os, Rs)
  rule heldClassAt(false, Cx, Sg, Stk, F:KoreSymbolId, Vs:KorePatterns, K, X, Ks, Cs, Os, Rs)
    => heldClass(Cx, Sg, Stk, F, Vs, K, Ks, Cs, Os ListItem(X), Rs)
  rule heldClassAt(true, Cx, Sg, Stk, F:KoreSymbolId, Vs:KorePatterns, K, _, Ks, Cs, Os, Rs) => heldClass(Cx, Sg, Stk, F, Vs, K, Ks, Cs, Os, Rs) [owise]   // not reached
  rule [written-values-first-class-valued]: heldNext(true, _, Cx, _, _, F:KoreSymbolId, Vs:KorePatterns, _, Rs) => writtenMeet(Cx, `kore'App`(F, .KoreSorts, Vs), Rs, .List, .List)
  rule [written-values-search-bound-stands]: heldNext(false, true, Cx, _, _, F:KoreSymbolId, Vs:KorePatterns, _, Rs) => writtenMeet(Cx, `kore'App`(F, .KoreSorts, Vs), Rs, .List, .List)
  rule heldNext(false, false, Cx, Sg, Stk, F:KoreSymbolId, Vs:KorePatterns, Os, Rs) => heldClasses(Cx, Sg, Stk, F, Vs, Os, Rs)
  // a value: an applying equation's, the term Q(Vs) itself aside; an empty value counts
  rule heldValued(_, .List) => false
  rule heldValued(Q:KorePattern, ListItem(vals(ListItem(V:KorePattern))) Cs) => V =/=K Q orBool heldValued(Q, Cs)
  rule heldValued(_, ListItem(vals(.List)) _) => true
  rule heldValued(Q:KorePattern, ListItem(_) Cs) => heldValued(Q, Cs) [owise]
  rule heldCut(.List) => false
  rule heldCut(ListItem(evStop(unsupported(T:String))) Cs) => T ==String ticketSearchBound() orBool heldCut(Cs)
  rule heldCut(ListItem(_) Cs) => heldCut(Cs) [owise]
  // writtenMeet(Cx, Q, answers, stops, terms): sorts each answer.
  rule writtenMeet(Cx, Q:KorePattern, ListItem(vals(ListItem(V:KorePattern))) Rs, Xs, Ts)
    => writtenMeet(Cx, Q, Rs, Xs, #if V ==K Q #then Ts #else Ts ListItem(V) #fi)
  rule writtenMeet(Cx, Q:KorePattern, ListItem(vals(.List)) Rs, Xs, Ts) => writtenMeet(Cx, Q, Rs, Xs ListItem(vals(.List)), Ts)
  rule writtenMeet(Cx, Q:KorePattern, ListItem(R:EvRes) Rs, Xs, Ts) => writtenMeet(Cx, Q, Rs, Xs ListItem(R), Ts) [owise]
  rule writtenMeet(Cx, Q:KorePattern, .List, Xs, Ts)
    => writtenStops(Cx, heldStopsKept(Ts =/=K .List orBool heldEmpty(Xs), Xs), writtenTerms(Cx, Q, distinct(cxAt(Cx), Ts, .List)))
  // Where a value was met the stops are set aside (above). The alternative, a stop standing over a
  // value (mutation written-stop-over-value, an edit of this rule: lanes REPRESENTATIVE round 3 to
  // REP8), is killed by native/controls/c9858-held-value-over-premise-stop-a and c9859, its reorder
  // (k(w) = b beside a premised k(X) = a whose premise has no verdict: {k(w)} against {b}).
  rule [written-value-over-stop]: heldStopsKept(true, Xs) => heldDropStops(Xs)
  rule heldStopsKept(false, Xs) => Xs
  rule heldDropStops(.List) => .List
  rule heldDropStops(ListItem(evStop(_:Answer)) Xs) => heldDropStops(Xs)
  rule heldDropStops(ListItem(X) Xs) => ListItem(X) heldDropStops(Xs) [owise]
  rule heldEmpty(.List) => false
  rule heldEmpty(ListItem(vals(.List)) _) => true
  rule heldEmpty(ListItem(_) Xs) => heldEmpty(Xs) [owise]
  rule writtenTerms(_, Q:KorePattern, .List) => vals(ListItem(Q))
  rule writtenTerms(_, _, ListItem(V:KorePattern)) => vals(ListItem(V))
  // The class budget (a8's ruling on REP9's residual T2, rule [written-values-class-budget]). The
  // test for an apart pair reads every pair of the values (anyApart), so a class of N values costs
  // quadratically in N (measured, lane REP10, polls of the whole run at N values: 160k at 8, 450k at
  // 16, 1,566k at 32, the poll bound 2,007,000 at 64). Past heldClassBudget() distinct values the
  // test is not asked, and the values' representative is chosen as where it finds no pair apart:
  //   - exact on answers wherever the test would find no pair apart: the test's false branch is
  //     repPick at the same values, so the rule is that branch taken without asking. In particular,
  //     where the values tie at the top under the representative's criteria (a class of tying right
  //     sides whose values tie, n32's h_i(a)), the answer is the term as written, Q(Vs), by the tie
  //     ruling (a8's criterion 3, rule [representative-tie-stays]);
  //   - otherwise it loses precision only: the test seeks a no model and nothing else. Where it
  //     would find two of the values apart, no model of the text has Q(Vs)'s one element, so the
  //     text has no model and the value answered stands vacuously (OBLIGATIONS T3, "Consequence";
  //     as for a class never judged, above): it is true in every model, there being none. The
  //     no model is not named, only not found.
  // The count is the distinct values' (a list's size), so the rule reads neither names nor
  // sentence order, as the classes do not. heldClassBudget() is 16 (the ruling's number; it assumed
  // 1.3k polls per pair, and the measurement above gives about 2.3k, so a class of 16 runs 450k, 22%
  // of the bound; past the budget 17 values run 200k and 64 run 859k). Dropped, a class past the
  // budget may end at the poll bound, or, where the test finds an apart pair, answer the unnamed no
  // model instead of the vacuous value: no false answer either way, so no mutation row (a
  // termination and precision rule); native/controls/c9860-held-class-past-budget (64 tying values)
  // is the control past it.
  rule writtenTerms(Cx, Q:KorePattern, ListItem(V:KorePattern) ListItem(W:KorePattern) Ts)
    => writtenTermsBy(size(Ts) +Int 2 >Int heldClassBudget(), Cx, Q, ListItem(V) ListItem(W) Ts)
  rule [written-values-class-budget]: writtenTermsBy(true, Cx, Q:KorePattern, ListItem(V:KorePattern) Ts)
    => repPick(cxAt(Cx), Q, V, false, Ts)
  rule writtenTermsBy(false, Cx, Q:KorePattern, ListItem(V:KorePattern) ListItem(W:KorePattern) Ts)
    => #if anyApart(cxFa(Cx), ListItem(V) ListItem(W) Ts) #then evNoModel #else repPick(cxAt(Cx), Q, V, false, ListItem(W) Ts) #fi
  rule writtenTermsBy(_, _, Q:KorePattern, _) => vals(ListItem(Q)) [owise]   // not reached: writtenTerms passes two values or more
  rule heldClassBudget() => 16
  // The empty values and the answers kept, met with the terms' answer (meetEv: an empty value
  // beside a term that denotes an element is no model; a no model or a fork kept stands over a
  // value; two such by worseEv). A stop reaches here only where no value was met.
  rule writtenStops(_, .List, R) => R
  rule writtenStops(Cx, ListItem(vals(.List)) Xs, R) => writtenStops(Cx, Xs, meetEv(Cx, vals(.List), R))
  rule writtenStops(Cx, ListItem(X:EvRes) Xs, R) => writtenStops(Cx, Xs, #if isValue(R) #then X #else worseEv(X, R) #fi) [owise]
  // The best term by repBy (B the best so far, Tie whether another term ranks with it).
  rule repPick(_, Q:KorePattern, B:KorePattern, Tie:Bool, .List) => vals(ListItem(#if Tie #then Q #else B #fi))
  rule repPick(At, Q:KorePattern, B:KorePattern, Tie:Bool, ListItem(U:KorePattern) Us)
    => repPickBy(repBy(ctorOnly(At, B, false), ctorOnly(At, U, false), patNodes(B), patNodes(U)), At, Q, B, U, Tie, Us)
  rule repPickBy(repWritten, At, Q:KorePattern, _, U:KorePattern, _, Us) => repPick(At, Q, U, false, Us)
  rule repPickBy(repMirror, At, Q:KorePattern, B:KorePattern, _, Tie:Bool, Us) => repPick(At, Q, B, Tie, Us)
  rule [representative-tie-stays]: repPickBy(repNone, At, Q:KorePattern, B:KorePattern, _, _, Us) => repPick(At, Q, B, true, Us)
  // The overload equality gives Q(Vs) a value, or a stop or a no model: that is the answer, whether
  // or not Q has a written no-confusion sentence too (T330FIX, section 3b beside ovlFnHead: both hold
  // at Vs, and whether they leave the text a model is P3; P3CUT5).
  rule ctorEqsVal(R, _, _, _, _, _, _) => R [owise]
  // A written equation between constructor terms (section 6, ctorEquality), held as written(E):
  // judged after the overload equalities, where none gives a value. Q(Vs) names its own element in
  // every model, and the equation names that element again where it applies, so:
  //   - where its argument patterns match and its premise holds, the value is its right side's at
  //     the matching's valuation (k(c) is a);
  //   - where they are apart or the premise fails, it says nothing of Q(Vs);
  //   - where the match has no verdict for a missing fact of the values (k(b) against k(c) = a, b
  //     and c stated apart by no sentence), whether it applies is not known, and the term stands
  //     as written: the remaining written equations are judged, and where none applies the value
  //     is Q(Vs) itself (rule [t12-ctor-equation-undecided]; k-rust-a8's ruling of 2026-11-30,
  //     READCTOR5); where it has none for a construct kore.k does not read, that construct's
  //     ticket is the answer, never the term (rule [t12-ctor-match-fact-stands], k-rust-a8's ruling
  //     (3)(a) of 2026-12-02, CTORPREM2; below);
  //   - where the premise has no verdict, its answer stands, never the term (rule
  //     [t12-ctor-premise-undecided], k-rust-a8's ruling of 2026-12-02, CTORPREM; below);
  //   - where the premise's evaluation finds that the theory has no model (an application in it
  //     whose sentences state two values no model makes one, as f(a) = b beside f(a) = c), the
  //     answer is that no model, and nothing stands (rule [t12-ctor-equation-no-model]; k-rust-a8's
  //     ruling (b) of 2026-11-30, READCTOR7). The sentences that clash are sentences of the whole
  //     text, and evaluation reaches them at values that denote elements of every model: no model
  //     satisfies them, whether or not the equation applies at Q(Vs), so the text has no model and
  //     no end holding Q(Vs) is the text's (kk:t340-hook-eq-values [ruling] (6): a theory with
  //     no model has no final configuration in any model, whatever route reached it). Standing there, as from READCTOR5 to
  //     READCTOR6, answers a value where the text has none (mutation
  //     t12-ctor-equation-no-model-stands-taken; native/controls/c2069-kreadctor7-t12-premise-no-model).
  // Why the term may stand. Q(Vs), an application of a constructor-like symbol to values, denotes
  // its own element in every model, whatever the equation says of it: where the equation applies,
  // its right side names that same element again (where b is c's element, k(b) and a are one), and
  // where it does not, it says nothing of Q(Vs). So a state or a final holding Q(Vs) denotes the
  // right set in every model either way, for the reason an unnamed application left in an end does
  // (../SCHEMA.md 2.3, "A value the text names none of"); the value Q(Vs) denotes never depends on
  // whether the equation applies. It does not hold where the premise's evaluation finds no model:
  // then there is no model in which Q(Vs) denotes anything (above). Nor is it the answer where the
  // premise's evaluation has no verdict (CTORPREM, a8 2026-12-02): that evaluation met a ticket, a
  // missing fact or a reading, whose answer may be that no model, so kore.k answers it (rule
  // [t12-ctor-premise-undecided]); from READCTOR5 to CTORPREM the term stood there too. Nor where
  // the match's own reason is a construct's ticket (CTORPREM2, a8 2026-12-02 (3)(a)): the
  // construct's meaning may leave the text no model, so the ticket is the answer; from READCTOR5 to
  // CTORPREM2 the term stood there too.
  // What standing does not settle is a fact a later step rests on that the equation, alone or with
  // other sentences, may decide: with k(a) = k(b) and k(a) => c at the start k(b), k(b) is k(a)'s
  // element in every model, while the matcher, which does not derive it, finds k(a)'s left side
  // undecided at k(b). A verdict the matcher decides holds in every model of the theory, the
  // equation's included, so only an undecided one can rest on such a fact; where kore.k does not
  // split on it, the ticket stands, and where it does (section 5b), the split
  // gate counts every read constructor equation among the unread and keeps the ticket where the
  // equation applies a symbol or is written at a sort of its closed set (rules
  // [t423-condnf-ctor-combined], [t423-condnf-unread]); a standing Q(Vs) lies within the state of
  // every split it reaches, so Q is among the split's terms and the equation, which applies Q,
  // meets the set: the gate keeps the ticket there (c1286, c1287, c1660). Stopping on the verdict's
  // reason here (mutation t12-ctor-equation-undecided-stops-taken, kore.k from READCTOR2 to
  // READCTOR4) adds nothing where a split is reached, and where none is, it refuses an end the text
  // settles: k(c) = a alone, at the start k(b) with no rewrite axiom, the end is {k(b)}
  // (native/controls/c1993-kreadctor5-t12-ctor-equation-stands-final).
  rule ovlEqsOnly(.List) => .List
  rule ovlEqsOnly(ListItem(written(_)) Es) => ovlEqsOnly(Es)
  rule ovlEqsOnly(ListItem(E) Es) => ListItem(E) ovlEqsOnly(Es) [owise]
  rule writtenOnly(.List) => .List
  rule writtenOnly(ListItem(written(E:EqAx)) Es) => ListItem(E) writtenOnly(Es)
  rule writtenOnly(ListItem(_) Es) => writtenOnly(Es) [owise]
  rule writtenVal(_, _, _, F:KoreSymbolId, Vs:KorePatterns, .List) => vals(ListItem(`kore'App`(F, .KoreSorts, Vs)))
  // An unconditional reversal names the same element again at these
  // ground arguments. The matcher uses the fact. Skip this orientation
  // at any position, still judging every other written equation before
  // keeping the representative. Following both orientations cycles.
  // Leave evaluation against function equations to their own reader.
  // Their argument matches may need both valuations (c5170).
  rule writtenVal(Cx, Sg, Stk, F:KoreSymbolId, `kore'Patterns`(A:KorePattern, `kore'Patterns`(B:KorePattern, .KorePatterns)),
        ListItem(eqn(_, F, Ts:KorePatterns, \and { _:KoreSort } ( .KorePatterns ), R:KorePattern, _)) Ws)
    => writtenVal(Cx, Sg, Stk, F, `kore'Patterns`(A, `kore'Patterns`(B, .KorePatterns)), Ws)
    requires reversal(F, Ts, R) andThenBool (cxEx(Cx) ==K .Map andBool lawCommDecl(cxSy(Cx):Map [ F ] orDefault F))
     andThenBool lawGround(cxFa(Cx), F, A, B) [priority(45)]
  rule writtenVal(Cx, Sg, Stk, F:KoreSymbolId, Vs:KorePatterns, ListItem(E:EqAx) Ws) => writtenBy(jdgEq(Cx, Sg, Stk, E, Vs), Cx, Sg, Stk, F, Vs, E, Ws)
  rule writtenVal(Cx, Sg, Stk, F:KoreSymbolId, Vs:KorePatterns, ListItem(_) Ws) => writtenVal(Cx, Sg, Stk, F, Vs, Ws) [owise]
  // A written equation applies at Q(Vs): its value is the answer, whatever Q's written
  // no-confusion sentences (its injectivity, factOf's one-way form, or a written apart pair naming
  // Q). Every written axiom holds at every valuation, so where the text has a model the equation's
  // value is Q(Vs)'s in every model. The equation, the no-confusion and the text's other written
  // sentences may together leave the text no model (with k's injectivity, k(a) = c and k(b) = c
  // beside a apart from b, k(a) /\ k(b) is c's element, so by the injectivity a /\ b is not empty,
  // against the apartness: native/controls/c4512-injguard-ctor-eqs-injective-nomodel,
  // kk:t836-written-facts-no-denotation (g)); there the value holds vacuously (OBLIGATIONS.md T3,
  // "Consequence"), and whether the text has a model is P3, which kore.k does not compute. So no
  // value the written sentences entail is withheld where Q's no-confusion is written: c4530
  // (native/controls/c4530-injguard-ctor-eqs-injective-consistent, a text with a model) answers its
  // value and c4512 answers {c} beside its [[p3]] record. A stop or a no model from the right side
  // stands.
  rule writtenBy(eqHolds(Th), Cx, Sg, Stk, _:KoreSymbolId, _, E:EqAx, _)
    => oneOf(Cx, eqValue(Cx, Sg, Stk, E, eqHolds(Th)))
  rule writtenBy(eqFails, Cx, Sg, Stk, F:KoreSymbolId, Vs:KorePatterns, _, Ws) => writtenVal(Cx, Sg, Stk, F, Vs, Ws)
  rule writtenBy(eqStop(X), Cx, Sg, Stk, F:KoreSymbolId, Vs:KorePatterns, E:EqAx, Ws)
    => ctorPremBy(notBool ctorMatchStands(Cx, E, Vs) andBool notBool isNoModelEnd(endOfEv(X)), X, Cx, Sg, Stk, F, Vs, Ws)
  // An undecided premise is never "does not apply" (CTORPREM, k-rust-a8's ruling of 2026-12-02,
  // binding). Where the arguments match Vs (no argument apart, no fact missing) and the premise,
  // judged at the matching's valuation, has no verdict and finds no model, the verdict
  // is the premise's evaluation's own answer, and that answer stands (rule
  // [t12-ctor-premise-undecided]):
  //   - a ticket (a sentence no reader takes applies a symbol the premise evaluates, unsupported:eq-off-form;
  //     a construct kore.k does not read): the premise's evaluation met a sentence or a construct
  //     whose meaning kore.k does not know, and that meaning may leave the text no model
  //     (kk:t836-written-facts-no-denotation (e): f(a) = b beside an unread sentence stating
  //     f(a) = c); the term standing would answer a value where the text may have none
  //     (native/controls/c4340-ctorprem-unread-not-premise-no-model, UNREADEQ2's c4148 at its
  //     mutants). A ticket is the answer, as everywhere a construct is not read (KDONETICKET);
  //   - a fact no sentence states (unsupported:unstated-fact, an unnamed value inspected): whether the
  //     equation applies is that fact. Where no later step rests on it, Q(Vs) denotes the finals
  //     in every model (k-rust-a8's ruling (1) of 2026-12-02: native/controls/c4341-ctorprem-
  //     unstated-premise-conditioned's strict end {k(b)}, t423 (5)'s conditioned form applying only
  //     where no unconditioned list denotes the finals in every model); where one does, the end is
  //     t423 (5)'s, conditioned on the premise. kore.k neither tells the two apart from inside an
  //     evaluation nor writes a conditioned end there (section 5b splits a step's verdict, not an
  //     equation's), so the fact's ticket is the answer (c4341 under a FLOW waiver). A premise's
  //     answer may also be a construct's ticket met beside the fact: worseEv keeps it over the
  //     fact's (section 4, ticketBefore, since CTORPREM2), and before CTORPREM2 the lesser String
  //     could hide it; no premise answer that is no value is safe to set aside for the term as
  //     written. Another held equation's value does set a stop aside (rule
  //     [written-value-over-stop], a8's ruling on PRE-REP-01): that value holds in every model,
  //     and the term standing does not;
  //   - a parameter to fork on (evNeeds) or an open point: the run forks or the readings part it,
  //     and each reading evaluates the premise again (section 8);
  //   - a no model: the rule below it, [t12-ctor-equation-no-model], as before.
  // The match path (CTORPREM2, k-rust-a8's ruling (3)(a) of 2026-12-02, binding: a construct's
  // ticket on the match path gives the ticket and never lets the term stand). The term stands only
  // where the argument match itself has no verdict and its reason is a missing fact of the values
  // (ctorMatchStands, rule [t12-ctor-match-fact-stands]): unsupported:unstated-fact (k(b) against k(c),
  // b and c stated apart by no sentence) or unsupported:eq-silent (which element an unnamed value is). There
  // nothing was evaluated whose answer is set aside: the
  // values Vs are already the term's, the match reads only their facts, and Q(Vs) denotes its own
  // element in every model whether or not the equation applies, so the term stands (rule
  // [t12-ctor-equation-undecided]; c1993's strict end {k(b)}, which a8 confirmed on 2026-12-02).
  // Every other verdict with no value answers it (rule [t12-ctor-premise-undecided]):
  //   - a construct's ticket from the matcher (a \dv kore.k does not compute, unsupported:dv-match;
  //     an injection, unsupported:inj; an overload family, unsupported:overload-uncovered; a variable of the
  //     state, unsupported:nonground; a collection or buffer argument; a width, a float range): the
  //     match rests on a construct whose meaning kore.k does not know, and that meaning may decide
  //     the match, or leave the text no model, as an unread premise's may (above);
  //   - the tickets jdgEq gives where its matcher is not reached ([one-ticket-arg], an argument
  //     pattern ctorTerms does not read; its owise, an EqAx other than eqn; argsJd's accs,
  //     several valuations): ctorEquality holds only an eqn whose argument patterns ctorTerms
  //     reads, so none of the three is met on this path today, and each would be a construct's
  //     ticket (ctorMatchStands is false there);
  //   - a ticket that meets a missing fact's in the match is not hidden by it: worse keeps a
  //     construct's ticket over a missing fact's (section 4, ticketBefore). Before CTORPREM2 the
  //     lesser String was kept, so unsupported:unstated-fact hid every construct ticket after it, and
  //     the term stood on it.
  // From READCTOR5 to CTORPREM2 every match with no verdict let the term stand (mutation
  // ctorprem2-match-ticket-stands).
  rule [t12-ctor-premise-undecided]: ctorPremBy(true, X, _, _, _, _:KoreSymbolId, _:KorePatterns, _) => X
  rule ctorPremBy(false, X, Cx, Sg, Stk, F:KoreSymbolId, Vs:KorePatterns, Ws) => ctorStandBy(isNoModelEnd(endOfEv(X)), X, Cx, Sg, Stk, F, Vs, Ws)
  rule ctorMatchStands(Cx, eqn(_, _, Ts:KorePatterns, _, _, _), Vs:KorePatterns)
    => ctorMatchWhy(matchArgs(cxFa(Cx), Ts, Vs, acc(.Map, false, false, noWhy)))
    requires ctorTerms(cxSy(Cx), cxAt(Cx), Ts, true)
  rule ctorMatchStands(_, _, _) => false [owise]
  rule [t12-ctor-match-fact-stands]: ctorMatchWhy(acc(_, false, false, why(A:Answer))) => matchFactAnswer(A)
  rule ctorMatchWhy(_) => false [owise]
  rule matchFactAnswer(unsupported(T:String)) => factTicket(T)
  rule matchFactAnswer(_) => false [owise]
  rule [t12-ctor-equation-undecided]: ctorStandBy(false, _, Cx, Sg, Stk, F:KoreSymbolId, Vs:KorePatterns, Ws) => writtenVal(Cx, Sg, Stk, F, Vs, Ws)
  rule [t12-ctor-equation-no-model]: ctorStandBy(true, X, _, _, _, _:KoreSymbolId, _:KorePatterns, _) => X
  rule evApp(fnKind, Cx, Sg, Stk, F:KoreSymbolId, A) => evFnUnit(unitOf(cxSy(Cx), cxAt(Cx), F), Cx, Sg, Stk, F, A)
  // The unit law (kk:t100-ctor-unit [ruling.kore] (2); "the unit law", section "axiom kinds"). At a
  // constructor c with unitLaw(e), c(V, e()) is V and c(e(), V) is V; where neither argument is
  // e() and one is an unnamed value (an application of a function symbol, section 7), which
  // element it is decides whether the law applies, and the end would be conditioned on it
  // (silentAnswer, as a match that inspects one).
  rule evUnit(noUnit, _, F:KoreSymbolId, A) => evCtor(F, A)
  // The law through a common lower sort (kk:t100-ctor-unit [ruling.kore] (2) (ii), the two-law shape;
  // a8's ruling on common-subsort, r16, its RULINGFIX round 1 statement, and its extent ruled at
  // RULINGFIX round 2, RF2-07). At c : A, A -> R with one unit attribute unit{}(e()), e of result sort
  // A, and a sort D below both A and R in the closed subsort relation, both forms
  // c(inj{D, A}(K:D), e()) = inj{D, R}(K:D) and c(e(), inj{D, A}(K:D)) = inj{D, R}(K:D) are
  // well-sorted sentences of the law's form (t100 (2), read by (i)'s own criterion; rule
  // t100-unit-operand-common-lower places the shape in (ii)), and the entry states the law through D
  // a sentence of the theory there: the two c-terms of probe cs-b are one element in every model. So
  // the application's value is the operand's image at R, inj{D, R}(V), with the operand at either
  // place. Pointwise extension gives it at a V that denotes a set, as unitGenerated's right law does.
  // The one-law shape, c : A, U -> R or c : U, A -> R with e of sort U (A1 =/= A2), where only one
  // form through D is well sorted, is (ii)'s first example (controls/c1343-t100-unit-shape-one-law-sorted's
  // image through D), which the entry holds open: in some model of such a text c(inj{D, A}(k), e()) is
  // an element apart from inj{D, R}(k) and every written sentence holds (r16/pre-rulingfix2 RF2-07), so
  // A1 ==K A2 keeps it to the rules below (controls/c9725-unit-common-lower-one-law-open; mutation
  // t100-unit-common-lower-two-law-only-dropped). With A1 = A2 the two disjuncts below each ask e's
  // sort to be A, so both forms are well sorted.
  // The premises, each read by lowUnitHolds and lowOperand, and where one fails the rules below value
  // the application as before: c has no sort parameters, two argument places of one sort and exactly
  // one unit attribute, naming a declared e whose result sort is that sort; the other argument is
  // inj{D, A}(V) at the operand's place A, with D below both A and R; the written relation holds no
  // schema (schemaAny, where an instance could relate A and R); and A and R are different and neither
  // is below the other. That last premise keeps the step to the shape that (ii) holds only by the
  // common lower sort: where R is below A the law through D is an instance of the law through R, and
  // where A is below R of the law through A, each a form whose point t100 (2) (ii) leaves open
  // (unsupported:unit-shape), which a8's ruling does not decide. Mutation t100-unit-common-lower-value-dropped.
  rule [t100-unit-common-lower-value]: evUnit(unitOther, facts(_, _, _, At, Sy), F:KoreSymbolId,
                                              argVals(`kore'Patterns`(X:KorePattern, `kore'Patterns`(Y:KorePattern, .KorePatterns))))
    => vals(ListItem(lowUnitSide(Sy, At, Sy:Map [ F ] orDefault F, unitAttrs(attrsAt(At, F)), X, Y)))
    requires lowUnitHolds(Sy, At, Sy:Map [ F ] orDefault F, unitAttrs(attrsAt(At, F)), X, Y) [priority(40)]
  rule lowUnitHolds(Sy, At, sym(.KoreSortVars, `kore'Sorts`(A1:KoreSort, `kore'Sorts`(A2:KoreSort, .KoreSorts)), R:KoreSort, _),
                    ListItem(`kore'App`(_:KoreSymbolId, .KoreSorts, `kore'Patterns`(`kore'App`(E:KoreSymbolId, .KoreSorts, .KorePatterns), .KorePatterns))),
                    X:KorePattern, Y:KorePattern)
    => (A1 ==K A2 andBool notBool schemaAny in theoryClosure(At) andBool E in_keys(Sy)) andThenBool
       ((Y ==K `kore'App`(E, .KoreSorts, .KorePatterns) andBool unitSortOf(Sy:Map [ E ] orDefault E) ==K someSort(A2) andBool lowOperand(Sy, At, A1, R, X))
        orBool (X ==K `kore'App`(E, .KoreSorts, .KorePatterns) andBool unitSortOf(Sy:Map [ E ] orDefault E) ==K someSort(A1) andBool lowOperand(Sy, At, A2, R, Y)))
  rule lowUnitHolds(_, _, _, _, _, _) => false [owise]
  // The operand side: the first argument where the unit is the second and the first is an operand
  // through D, else the second (lowUnitHolds holds of one of the two).
  rule lowUnitSide(Sy, At, sym(.KoreSortVars, `kore'Sorts`(A1:KoreSort, `kore'Sorts`(_:KoreSort, .KoreSorts)), R:KoreSort, _),
                   ListItem(`kore'App`(_:KoreSymbolId, .KoreSorts, `kore'Patterns`(`kore'App`(E:KoreSymbolId, .KoreSorts, .KorePatterns), .KorePatterns))),
                   X:KorePattern, Y:KorePattern)
    => #if Y ==K `kore'App`(E, .KoreSorts, .KorePatterns) andBool lowOperand(Sy, At, A1, R, X) #then lowImage(X, R) #else lowImage(Y, R) #fi
  rule lowUnitSide(_, _, _, _, X:KorePattern, _) => X [owise]
  rule lowOperand(Sy, At, A:KoreSort, R:KoreSort, `kore'App`(I:KoreSymbolId, `kore'Sorts`(D:KoreSort, `kore'Sorts`(B:KoreSort, .KoreSorts)), `kore'Patterns`(_:KorePattern, .KorePatterns)))
    => injSym(Sy, At, I) andBool B ==K A andBool lowSorts(theoryClosure(At), D, A, R)
  rule lowOperand(_, _, _, _, _) => false [owise]
  rule lowSorts(Cl, D, A, R)
    => subBelow(D, A) in Cl andBool subBelow(D, R) in Cl
       andBool A =/=K R andBool notBool subBelow(A, R) in Cl andBool notBool subBelow(R, A) in Cl
  rule lowImage(`kore'App`(I:KoreSymbolId, `kore'Sorts`(D:KoreSort, `kore'Sorts`(_:KoreSort, .KoreSorts)), Ps:KorePatterns), R:KoreSort)
    => `kore'App`(I, `kore'Sorts`(D, `kore'Sorts`(R, .KoreSorts)), Ps)
  rule lowImage(P, _) => P [owise]
  // t100 (2)(ii) leaves the law open. For plain ground arguments of one value
  // and a one-valued head the application itself names that element in every
  // model. Keep it for the ordinary meet (t423), with no cancellation or
  // apartness from the mark (unitEquates withholds t396's no confusion).
  rule evUnit(unitOther, Fa, F:KoreSymbolId, argVals(`kore'Patterns`(X:KorePattern, `kore'Patterns`(Y:KorePattern, .KorePatterns))))
    => evCtor(F, argVals(`kore'Patterns`(X, `kore'Patterns`(Y, .KorePatterns))))
    requires lawGround(Fa, F, X, Y)
  rule evUnit(unitOther, _, _, _) => evStop(unsupported(ticketUnitShape())) [owise]
  // t100 (2) (i): the attribute states nothing, so c's application is valued as at no unit attribute.
  rule evUnit(unitVoid, _, F:KoreSymbolId, A) => evCtor(F, A)
  rule evUnit(unitUndeclared, _, _, _) => evStop(unsupported(ticketUnitUndeclared()))
  rule evUnit(unitLaw(E:KoreSymbolId), Fa, F:KoreSymbolId, argVals(Vs)) => unitGenerated(Fa, E, F, Vs)
  rule evUnit(unitLaw(_), _, _, argNone) => vals(.List)
  rule evUnit(unitLaw(_), _, _, argStop(X)) => X
  // By t396 (14) and t710 generated, with only E and F as generators
  // every element is built by a finite term. E has one value and t100
  // gives F(E,E) = E, so induction makes that the whole carrier.
  // An element variable or a one-valued constant then denotes E exactly.
  // The right unit law extends pointwise even if X denotes a set.
  rule unitGenerated(facts(Fu, _, _, At, Sy), E:KoreSymbolId, F:KoreSymbolId, `kore'Patterns`(X:KorePattern, `kore'Patterns`(Y:KorePattern, .KorePatterns)))
    => vals(ListItem(X))
    requires (X =/=K `kore'App`(E, .KoreSorts, .KorePatterns) andBool unitElement(Fu, Sy, At, Y))
     andThenBool (E in Fu andBool F in Fu andBool symHas(At, E, #token("constructor", "KoreId"))
       andBool symHas(At, F, #token("constructor", "KoreId")) andBool theoryClosure(At) ==K .Set)
     andThenBool (cycUnhooked(At, resultIn(Sy:Map [ F ] orDefault F))
       andBool unitFamily(Sy, At, E, F, resultIn(Sy:Map [ F ] orDefault F), symIds(At)))
  rule unitGenerated(facts(_, _, _, At, Sy), E:KoreSymbolId, F:KoreSymbolId, Vs:KorePatterns) => unitVal(Sy, At, E, F, Vs) [owise]
  rule unitElement(_, _, _, `kore'ElemVar`(_:KoreId, _:KoreSort)) => true
  rule unitElement(Fu, Sy, At, `kore'App`(G:KoreSymbolId, .KoreSorts, .KorePatterns)) => G in Fu orBool totalFunction(Sy, At, G)
  rule unitElement(_, _, _, _) => false [owise]
  // Exclude every parametric declaration, hence every possible instance.
  // At this sort even an unmarked overload member could generate, so
  // allow only non-constructor functions beside the two constructors.
  // The empty subsort relation and cycUnhooked exclude injections and DVs.
  rule unitFamily(_, _, _, _, _, .List) => true
  rule unitFamily(Sy, At, E:KoreSymbolId, F:KoreSymbolId, S:KoreSort, ListItem(G:KoreSymbolId) L)
    => unparamSym(Sy:Map [ G ] orDefault G)
       andBool (G ==K E orBool G ==K F orBool notBool cycResIs(Sy, G, S)
                orBool (symHas(At, G, #token("function", "KoreId")) andBool notBool ctorAttr(At, G, #token("constructor", "KoreId"))))
       andBool unitFamily(Sy, At, E, F, S, L)
  rule unitFamily(_, _, _, _, _, _) => false [owise]
  rule unitVal(_, _, E:KoreSymbolId, _, `kore'Patterns`(V1:KorePattern, `kore'Patterns`(V2:KorePattern, .KorePatterns)))
    => vals(ListItem(V1)) requires V2 ==K `kore'App`(E, .KoreSorts, .KorePatterns)
  rule unitVal(_, _, E:KoreSymbolId, _, `kore'Patterns`(V1:KorePattern, `kore'Patterns`(V2:KorePattern, .KorePatterns)))
    => vals(ListItem(V2)) requires V2 =/=K `kore'App`(E, .KoreSorts, .KorePatterns) andBool V1 ==K `kore'App`(E, .KoreSorts, .KorePatterns)
  rule unitVal(Sy, At, E:KoreSymbolId, _, `kore'Patterns`(V1:KorePattern, `kore'Patterns`(V2:KorePattern, .KorePatterns)))
    => evStop(silentAnswer())
    requires V1 =/=K `kore'App`(E, .KoreSorts, .KorePatterns) andBool V2 =/=K `kore'App`(E, .KoreSorts, .KorePatterns)
             andBool (unnamedVal(Sy, At, V1) orBool unnamedVal(Sy, At, V2))
  rule unitVal(_, _, _, F:KoreSymbolId, Vs:KorePatterns) => vals(ListItem(`kore'App`(F, .KoreSorts, Vs))) [owise]
  rule unnamedVal(Sy, At, `kore'App`(G:KoreSymbolId, _:KoreSorts, _:KorePatterns)) => fnSym(Sy, At, G)
  rule unnamedVal(_, _, _) => false [owise]
  rule evFnUnit(noUnit, Cx, Sg, Stk, F:KoreSymbolId, A) => evApply(Cx, Sg, Stk, F, A)
  rule evFnUnit(unitLaw(_), _, _, _, _, _) => evStop(unsupported(ticketUnitFn()))
  rule evFnUnit(unitOther, _, _, _, _, _) => evStop(unsupported(ticketUnitShape()))
  rule evFnUnit(unitVoid, Cx, Sg, Stk, F:KoreSymbolId, A) => evApply(Cx, Sg, Stk, F, A)
  rule evFnUnit(unitUndeclared, _, _, _, _, _) => evStop(unsupported(ticketUnitUndeclared()))
  // A symbol ev does not read (no constructor, no function, no hook h1Sym passes: a hook kore.k
  // reads nowhere, or one at a signature its table does not pass, kk:t207-hook-result-sort's
  // point): the construct the gate names at a rule's right side or the start (appGate, section
  // 10), wherever it stands. One construct answers one ticket wherever it stands (k-rust-a8's
  // ruling, 2026-11-30: a ticket names what is missing, not where it was met); before KDONETICKET,
  // unsupported:eq-non-ground in an equation's premise or right side.
  rule [one-ticket-app]: evApp(otherKind, Cx, _, _, F:KoreSymbolId, _) => evStop(unsupported(gateTicket(appGate(cxSy(Cx), cxAt(Cx), F))))
  rule evCtor(F:KoreSymbolId, argVals(Vs)) => vals(ListItem(`kore'App`(F, .KoreSorts, Vs)))
  rule evCtor(_, argNone) => vals(.List)
  rule evCtor(_, argStop(E)) => E
  rule evApply(Cx, Sg, Stk, F:KoreSymbolId, argVals(Vs)) => apply(Cx, Sg, Stk, F, Vs)
  rule evApply(_, _, _, _, argNone) => vals(.List)
  rule evApply(_, _, _, _, argStop(E)) => E

  // A predicate, as a right side's \and reads its operands: a pattern whose value is the whole
  // carrier or empty at every valuation.
  rule isPred(\top { _:KoreSort } ( )) => true
  rule isPred(\bottom { _:KoreSort } ( )) => true
  rule isPred(\equals { _:KoreSort , _:KoreSort } ( _:KorePattern , _:KorePattern )) => true
  rule isPred(\in { _:KoreSort , _:KoreSort } ( _:KorePattern , _:KorePattern )) => true
  rule isPred(\ceil { _:KoreSort , _:KoreSort } ( _:KorePattern )) => true
  rule isPred(\floor { _:KoreSort , _:KoreSort } ( _:KorePattern )) => true
  rule isPred(\not { _:KoreSort } ( P:KorePattern )) => isPred(P)
  rule isPred(\and { _:KoreSort } ( Ps:KorePatterns )) => allPred(Ps)
  rule isPred(\or { _:KoreSort } ( Ps:KorePatterns )) => allPred(Ps)
  rule isPred(\implies { _:KoreSort } ( P:KorePattern , Q:KorePattern )) => isPred(P) andBool isPred(Q)
  rule isPred(\iff { _:KoreSort } ( P:KorePattern , Q:KorePattern )) => isPred(P) andBool isPred(Q)   // t745 (2): a Boolean combination of whole-or-empty sets is whole or empty
  rule isPred(\exists { _:KoreSort } ( _:KoreElemVar , P:KorePattern )) => isPred(P)
  rule isPred(\forall { _:KoreSort } ( _:KoreElemVar , P:KorePattern )) => isPred(P)   // t745 (2): an intersection of whole-or-empty sets is whole or empty
  rule isPred(_) => false [owise]
  rule allPred(.KorePatterns) => true
  rule allPred(`kore'Patterns`(P:KorePattern, Ps:KorePatterns)) => isPred(P) andBool allPred(Ps)

  // ---- applying a function symbol
  //
  // apply(Cx, Sg, Stk, f, Vs): the value of f at the values Vs, each of which must denote one
  // element (termsValuesWhy, as the step asks of a term it steps). M(Vs) is the set of f's
  // equation axioms whose written premise holds at Vs under some matching (kk:t12-eq-priority-owise
  // [ruling.kore], bullets 2 to 4: A_p reads written premises, never restricted ones). An equation
  // states its value at Vs exactly when it is in M(Vs) and no member of M(Vs) has a smaller number;
  // the value at Vs is the union of the right-side values of the least-numbered members.
  // Laziness, by number: the equations are judged in increasing number, and the walk stops at the
  // first number that has a member. Past it an equation states nothing at Vs under every reading,
  // whatever its premise denotes, because its conjunct \not(A_p) is empty there; so its premise
  // bears on no consequence and is not judged (as kk:c46-prio-nonterm-requires settles for rules).
  // All the equations of one number are judged: each member of the least number states its value.
  // A premise with no verdict at a number at or below the stopping one leaves the value unknown.
  rule apply(Cx, Sg, Stk, F:KoreSymbolId, Vs:KorePatterns)
    => applyBy(`kore'App`(F, .KoreSorts, Vs) in Stk, termsValuesWhy(cxFa(Cx), patList(Vs)), Cx, Sg, Stk, F, Vs)
    requires notBool pResid(`kore'App`(F, .KoreSorts, Vs)) in_keys(Sg)
  // A residual the readings mark (residual, beside unnamedValue; [t13-rest]) is the application
  // itself: its value was decided once, at the fork that set the mark.
  rule apply(_, Sg, _, F:KoreSymbolId, Vs:KorePatterns) => vals(ListItem(`kore'App`(F, .KoreSorts, Vs)))
    requires pResid(`kore'App`(F, .KoreSorts, Vs)) in_keys(Sg)
  // Dispatch by rule: no test that reads the context stands where a backend may skip it.
  rule applyBy(true, _, _, _, _, _, _) => evStop(unsupported(ticketCycle()))
  rule applyBy(false, why(A:Answer), _, _, _, _, _) => evStop(A)
  rule applyBy(false, noWhy, Cx, Sg, Stk, F:KoreSymbolId, Vs:KorePatterns)
    => applyEqs(Cx, Sg, Stk, F, Vs, cxEqs(Cx, F))

  // The equations' marks first: an unread number (an escape, owise of another form, anywhere) is
  // the construct of a mark kore.k does not read, the rule attribute's ticket as at a rewrite axiom
  // (unreadNum, section 1; ticketAttr, section 10; KDRENAME3, k-rust-a8's ruling of 2026-11-30: one
  // construct, one ticket; unsupported:eq-non-ground before). Then the parameter the value rests on, forked on where
  // no reading of Sg fixes it yet (section 8): an equation whose number is open (numOpen: t409's
  // form; two such at once are unsupported, unsupported:eq-non-ground). Fork whenever f has such an equation: the end
  // comparison of section 8 removes the forks that do not bear, and none that bears is missed. A
  // non-executable equation (kk:t214-eq-nonexec-owise) is no fork since KD-DECIDE4: the registry
  // decides its point, and valued takes the default (nonExecInOrder, below).
  rule applyEqs(_, _, _, _, _, Es) => evStop(unsupported(ticketAttr()))
    requires anyEqNum(Es, unreadNum)
  // F(Vs) is pushed as a frame of the bounded search (kore-step.k section 5, "the bounded search",
  // framed), with the sentences whose right sides and premises may push its children: its equations
  // Es and its equalities (settledAt judges both, section 7). Past the frame's share the application
  // has no verdict, unsupported:search-bound, which claims nothing (OBLIGATIONS T3).
  rule applyEqs(Cx, Sg, Stk, F:KoreSymbolId, Vs:KorePatterns, Es)
    => applyFramed(framed(Cx, Stk, `kore'App`(F, .KoreSorts, Vs), Es cxEqualities(Cx, F)), Cx, Sg, F, Vs, Es)
    requires notBool anyEqNum(Es, unreadNum)
  rule applyFramed(framedCut, _, _, _, _, _) => evStop(unsupported(ticketSearchBound()))
  rule applyFramed(framedOk(Stk), Cx, Sg, F:KoreSymbolId, Vs:KorePatterns, Es)
    => lawApply(lawSymsOf(Cx, F, Es, false), lawSymsOf(Cx, F, Es, true), Cx, Sg, Stk, F, Vs, Es)

  // ---- the conventions' laws at an equation's left side (ACFIX)
  //
  // kk:t406-ctor-algebraic-attribute [ruling.kore] (5): assoc{}(), comm{}() and idem{}() on a symbol c
  // each add a law as a sentence of the theory, whatever axioms the text writes (ruled, no reading:
  // READINGS.toml has no t406 hypothesis; DEFAULTS.toml names the law only as the label
  // KORE-NATIVE.t406-conv-law-equated of kk:t396-ctor-attribute-alone#constructors-unless-equated and
  // kk:t493-injective-attribute-alone#injectivity-unless-equated, what the law withholds of c). At
  // c : S, S -> S comm's law is c(K1, K2) = c(K2, K1). It holds at every valuation, and application is
  // extended pointwise (introduction-to-matching-logic.tex:728-730), so two ground terms that differ
  // only by the order of c's two arguments at some of c's applications, anywhere in them, denote one
  // set in every model: they are law-equal. An equation states its value at the elements its
  // patterns and premise admit, whichever term denotes them. The matcher (section 4) reads the term
  // written: matching f(c(a, b)) against a left side f(c(X, Y)) binds X = a, Y = b alone, though
  // f(c(b, a)) denotes the same element and binds X = b, Y = a. So where an equation's left side
  // applies such a c the value at one term is not known to be the value at the element: the
  // equation may state another value at a law-equal term, or apply there where the written term
  // fails it (native/controls/c5160-acprobe-comm-ctor-function-eq-apart-nomodel: first(X0) = X with
  // X0 in c(X, Y), start first(c(a, b)), a and b apart: the value {a} at c(a, b), {b} at c(b, a),
  // and no model; kore.k answered done({a}) before ACFIX).
  // The test is structural and counts an equation as law-sensitive unless it applies no law symbol:
  // lawSymsOf takes every symbol that f's equation axioms and equalities apply in their left side,
  // f itself, the argument patterns Ts and the whole premise P (its \in conjuncts are the left side's
  // patterns in kompile's form, any depth: f(g(c(X, Y))) is read as f(c(X, Y)) is), never their right
  // side (a law symbol there names a value and is matched against nothing). A law symbol (lawSym) is
  // one convLawAt marks (section 3, rule [t406-conv-law-equated]; never one of t406 (5) (i)'s shape,
  // which heads no law, Q29) that carries no hook: a hooked
  // symbol's values are the hook's (kk:t405-hook-attribute (A)), and the matcher reads its terms in a
  // left side either as a collection pattern at every split of the value (section 12) or not at all
  // (ctorTerms' ticket, the gate's HOOK-LHS). Where f's equations apply no law symbol the application
  // is as before.
  // Where they apply one, the application is judged at every law-equal term of its arguments that
  // comm's law gives (lawVariants: each c-node of the arguments in both orders, and at f's own top
  // where f is a law symbol), each judged as the application itself is (numNeed, under the same
  // readings, every variant's application on the stack so that a re-entry at a law-equal term is the
  // cycle it is). Every such term denotes the arguments' element, so:
  //   - where every variant gives the same answer, it is the answer (each variant's least applying
  //     number gives that answer, the element's among them);
  //   - where two variants state values that are apart, both stated by equations of the one number
  //     f's equations all have (lawOneNumOf: no restriction between them, every member applies at the
  //     element), each value a term with a written one-value sentence at every argument and the
  //     arguments so too (writtenSome: an element exists, by written sentences under every reading of
  //     kk:t400-ctor-functional), f's application at that element denotes two apart sets and the text
  //     has no model: kk:t836-written-facts-no-denotation's construct (two values an applying equation
  //     states at one argument, the text making them apart), with t406's law the sentence that makes
  //     the two terms one argument (KCore's ruling of 2026-12-04 on ACPROBE). The apartness is read
  //     from the written facts (written apart heads, written injectivity, lawApart: level 1; ids
  //     {t406, t836}) or from kk:t396-ctor-attribute-alone's decided default constructors-unless-equated
  //     where a written fact does not give it (ctorApartAt, ctorOneWayAt: level 2; ids {t396, t406,
  //     t836}); a and b, constructors heading no equation, are apart under each reading of t396
  //     (native/controls/c5161-acprobe-comm-ctor-function-eq-attr-apart-nomodel). Rule
  //     [acfix-law-variants-apart-no-model];
  //   - otherwise, where some variant gives a value, that value (lawValued, below; CONVLAW): each
  //     variant's value is f(Vs)'s set in every model;
  //   - otherwise the ticket unsupported:eq-convention-law-lhs; a fork a variant meets stands as worseEv ranks it,
  //     and a settled no model one does where f's equations have one number (lawStopsBy, below).
  // Not read, and the ticket (lawBy): a law symbol carrying assoc{}() or idem{}(), or of another
  // declaration than c : S, S -> S, applied in the arguments' values or being f (their law-equal
  // terms are not enumerated here: assoc's rebracketings, idem's c(t, t) = t under its premise); a
  // value whose law symbols stand below a pattern other than an application or a \dv; more than three
  // law nodes (eight variants). An assoc or idem symbol of the left side that no argument value
  // applies leaves the arguments without law-equal terms of its own (assoc and comm relate c-terms
  // only), and idem's c(t, t) = t is read by the matcher's head verdicts, which take c apart from no
  // symbol by the default (c heads its law) and from a written-apart one soundly (c(t, t) then has no
  // element). Not covered by ACFIX: a comm law written as an axiom at a symbol without the
  // attribute, the unit law (kk:t100-ctor-unit) at an equation's left side, and a rewrite axiom's
  // left side applying a law symbol (the step's matcher, section 5). The alternative, no equation
  // law-sensitive (mutation acfix-law-at-lhs-unread, rule [acfix-law-at-lhs] giving .Set): c5160
  // answers done({a}).
  rule ticketEqConvLaw() => "unsupported:eq-convention-law-lhs"
  rule [acfix-law-at-lhs]: lawSymsOf(Cx, F:KoreSymbolId, Es, H:Bool)
    => lawSymsEqs(cxSy(Cx), cxAt(Cx), H, Es cxEqualities(Cx, F))
  rule lawSymsEqs(_, _, _, .List) => .Set
  rule lawSymsEqs(Sy, At, H, ListItem(eqn(_, F:KoreSymbolId, Ts:KorePatterns, P:KorePattern, _, _)) Es)
    => lawSymsIn(Sy, At, H, `kore'App`(F, .KoreSorts, Ts)) |Set lawSymsIn(Sy, At, H, P) |Set lawSymsEqs(Sy, At, H, Es)
  rule lawSymsEqs(Sy, At, H, ListItem(_) Es) => lawSymsEqs(Sy, At, H, Es) [owise]
  // symsIn's walk (section 6), each symbol kept where it is a law symbol (hard only: one whose law
  // lawVariants does not enumerate).
  rule lawSymsIn(Sy, At, H, `kore'App`(G:KoreSymbolId, _:KoreSorts, Ps:KorePatterns))
    => #if lawKeep(Sy, At, H, G) #then SetItem(G) #else .Set #fi |Set lawSymsInAll(Sy, At, H, patList(Ps))
  rule lawSymsIn(Sy, At, H, P:KorePattern) => lawSymsInAll(Sy, At, H, subPatterns(P)) [owise]
  rule lawSymsInAll(_, _, _, .List) => .Set
  rule lawSymsInAll(Sy, At, H, ListItem(P:KorePattern) L) => lawSymsIn(Sy, At, H, P) |Set lawSymsInAll(Sy, At, H, L)
  rule lawSymsInAll(Sy, At, H, ListItem(_) L) => lawSymsInAll(Sy, At, H, L) [owise]
  rule lawKeep(Sy, At, H, G:KoreSymbolId) => lawSym(Sy, At, G) andBool (notBool H orBool notBool lawComm(Sy, At, G))
  rule lawSym(Sy, At, G:KoreSymbolId) => convLawAt(Sy, At, G) andBool notBool hookForm(At, G)   // no hook in hook's form (ATTRFORM-2)
  rule lawComm(Sy, At, G:KoreSymbolId)
    => lawAttr(At, G, #token("comm", "KoreId")) andBool notBool lawAttr(At, G, #token("assoc", "KoreId"))
       andBool notBool lawAttr(At, G, #token("idem", "KoreId")) andBool lawCommDecl(Sy:Map [ G ] orDefault G)
  rule lawCommDecl(sym(.KoreSortVars, `kore'Sorts`(S:KoreSort, `kore'Sorts`(S, .KoreSorts)), S, _)) => true
  rule lawCommDecl(_) => false [owise]
  // No law symbol: the application as before.
  rule lawApply(Ls, _, Cx, Sg, Stk, F:KoreSymbolId, Vs:KorePatterns, Es) => numNeed(Cx, Sg, Stk, F, Vs, Es, openOf(Es, .List))
    requires Ls ==K .Set
  rule lawApply(Ls, Hs, Cx, Sg, Stk, F:KoreSymbolId, Vs:KorePatterns, Es)
    => lawBy(F in Hs orBool intersectSet(Hs, symsInAll(patList(Vs))) =/=K .Set
             orBool notBool lawLeafOkAll(Ls, Vs)
             orBool lawNodesAll(Ls, Vs) +Int #if F in Ls #then 1 #else 0 #fi >Int 3,
             Ls, Cx, Sg, Stk, F, Vs, Es)
    requires Ls =/=K .Set
  rule lawBy(true, _, _, _, _, _, _, _) => evStop(unsupported(ticketEqConvLaw()))
  rule lawBy(false, Ls, Cx, Sg, Stk, F:KoreSymbolId, Vs:KorePatterns, Es)
    => lawValued(cxAt(Cx), lawRun(Cx, Sg, Stk, F, lawVariants(cxAt(Cx), Ls, F, Vs), Es), lawOneNumOf(Es, Sg), cxFa(Cx), Vs)
  // A value one variant gives is the application's (CONVLAW; k-rust-a8's ruling of 2026-12-14 on owed-miss
  // ledger item (6), and KILLERS D5's: a residual is not accepted at an owed end). Each variant Ws is judged
  // as the application f(Ws) itself is (numNeed, under the same readings): a value vals(V) there is f(Ws)'s
  // set in every model of the text under those readings, since every verdict that walk reads is a claim
  // about the sets the terms denote (the matcher's, section 4, whose apart at a law cell's arguments is
  // withheld, c not being one way: so a smaller-numbered equation that applies at a law-equal term is never
  // decided not to apply at Ws, and the walk stops there instead; KILLERS E7's measure, controls c10912-c10914).
  // Every variant denotes the arguments' set, so f(Ws) and f(Vs) are one set (comm's law, pointwise), and V
  // is f(Vs)'s value. This holds whatever kk:t12-eq-priority-owise restricts: where c stands below f the
  // variants are one argument tuple and Ws's least applying number is the tuple's; where f itself is the law
  // symbol the variants are two tuples, each with its own least number (A_p reads the arguments' elements),
  // and comm's law makes their values one set (c10911: f(a, b) = one by e1, f(b, a) = g() by the owise e2,
  // so one = g() in every model).
  //   - Which value is written (lawBest): the representative criteria of rule [representative-canonical]
  //     over the variants' values, each a term written equal to f(Vs)'s element: (1) built from
  //     constructors and domain values only, (2) then fewer nodes, (3) on a tie none, and the join below
  //     stands (mutation law-variant-value-representative-unread, control c10916). A variant whose
  //     value is not one term (vals(.List), or several) is passed over: its claim
  //     is true of f(Vs)'s set too, so a one-term value beside it still is (beside an empty one no model
  //     holds the text, and every answer there is true; NOMODEL-ONLY, its end is not owed).
  //   - A no model the join decides stands over the value (lawPrefer): it is the more decided claim, and
  //     a value is true in a text with no model only vacuously (mutation law-variant-value-over-no-model,
  //     BEYOND-BAR: no owed end is a no model). A fork or a ticket of another variant does
  //     not: the value is computed under the readings the run is under without the fork's mark, so it holds
  //     under each extension of them, and a ticket claims nothing.
  // The alternative, the join alone (mutation law-variant-value-unread), answers the ticket
  // unsupported:eq-convention-law-lhs at c10911 and c10912-c10914 and the residual at c10910, where each end is a value.
  rule lawValued(At, Rs, B:Bool, Fa, Vs:KorePatterns) => lawPrefer(lawBest(At, Rs), lawJoinOf(B, Fa, Vs, Rs))
  rule lawPrefer(lawNoVal, J) => J
  rule lawPrefer(lawVal(V:KorePattern), J) => lawPreferBy(isNoModelEnd(endOfEv(J)), V, J)
  rule lawPreferBy(true, _, J) => J
  rule [law-variant-value]: lawPreferBy(false, V:KorePattern, _) => vals(ListItem(V))
  rule lawBest(At, Rs) => lawBestBy(At, lawValList(Rs))
  rule lawBestBy(_, .List) => lawNoVal
  rule lawBestBy(At, ListItem(V:KorePattern) L) => lawTop(At, V, L)
  rule lawBestBy(_, _) => lawNoVal [owise]   // lawValList gives patterns only
  rule lawTop(_, V:KorePattern, .List) => lawVal(V)
  rule lawTop(At, V:KorePattern, ListItem(W:KorePattern) L)
    => #if sameReadTerm(At, V, W) #then lawTop(At, V, L)
       #else lawTopBy(repBy(ctorOnly(At, V, false), ctorOnly(At, W, false), patNodes(V), patNodes(W)), At, V, W, L) #fi
  rule lawTop(_, _, _) => lawNoVal [owise]   // lawValList gives patterns only
  rule lawTopBy(repWritten, At, _, W:KorePattern, L) => lawTop(At, W, L)
  rule lawTopBy(repMirror, At, V:KorePattern, _, L) => lawTop(At, V, L)
  rule lawTopBy(repNone, _, _, _, _) => lawNoVal
  rule lawValList(.List) => .List
  rule lawValList(ListItem(vals(ListItem(V:KorePattern))) Rs) => ListItem(V) lawValList(Rs)
  rule lawValList(ListItem(_) Rs) => lawValList(Rs) [owise]
  rule lawRun(Cx, Sg, Stk, F:KoreSymbolId, Wss, Es) => lawEvs(Cx, Sg, Stk lawApps(F, Wss), F, Wss, Es)
  rule lawJoinOf(B:Bool, Fa, Vs:KorePatterns, Rs) => lawJoin(Rs, lawLevel(B, Fa, Vs, Rs), lawStopsBy(B, Rs, evNoMember))
  // The variants: every argument tuple law-equal to Vs by comm's law at the law symbols Ls, Vs first.
  rule lawVariants(At, Ls, F:KoreSymbolId, Vs:KorePatterns) => lawTops(At, F in Ls, lawVarsAll(At, Ls, Vs))
  rule lawVars(At, Ls, `kore'App`(G:KoreSymbolId, Ss:KoreSorts, Ps:KorePatterns)) => lawAppVars(At, Ls, G, Ss, lawVarsAll(At, Ls, Ps))
  rule lawVars(_, _, P:KorePattern) => ListItem(P) [owise]
  rule lawVarsAll(_, _, .KorePatterns) => ListItem(.KorePatterns)
  rule lawVarsAll(At, Ls, `kore'Patterns`(P:KorePattern, Ps:KorePatterns)) => lawCross(lawVars(At, Ls, P), lawVarsAll(At, Ls, Ps))
  rule lawCross(.List, _) => .List
  rule lawCross(ListItem(P:KorePattern) L, Ts) => lawCrossOne(P, Ts) lawCross(L, Ts)
  rule lawCross(ListItem(_) L, Ts) => lawCross(L, Ts) [owise]
  rule lawCrossOne(_, .List) => .List
  rule lawCrossOne(P:KorePattern, ListItem(Ps:KorePatterns) L) => ListItem(`kore'Patterns`(P, Ps)) lawCrossOne(P, L)
  rule lawCrossOne(P:KorePattern, ListItem(_) L) => lawCrossOne(P, L) [owise]
  rule lawAppVars(_, _, _, _, .List) => .List
  rule lawAppVars(At, Ls, G:KoreSymbolId, Ss:KoreSorts, ListItem(Ps:KorePatterns) L)
    => ListItem(`kore'App`(G, Ss, Ps)) lawAppsOf(G, Ss, lawSwapIf(At, G in Ls, Ps)) lawAppVars(At, Ls, G, Ss, L)
  rule lawAppVars(At, Ls, G:KoreSymbolId, Ss:KoreSorts, ListItem(_) L) => lawAppVars(At, Ls, G, Ss, L) [owise]
  rule lawAppsOf(_, _, .List) => .List
  rule lawAppsOf(G:KoreSymbolId, Ss:KoreSorts, ListItem(Ps:KorePatterns) L) => ListItem(`kore'App`(G, Ss, Ps)) lawAppsOf(G, Ss, L)
  rule lawAppsOf(G:KoreSymbolId, Ss:KoreSorts, ListItem(_) L) => lawAppsOf(G, Ss, L) [owise]
  // c's two arguments the other way, where they differ.
  rule lawSwapIf(At, true, `kore'Patterns`(A:KorePattern, `kore'Patterns`(B:KorePattern, .KorePatterns)))
    => ListItem(`kore'Patterns`(B, `kore'Patterns`(A, .KorePatterns)))
    requires notBool sameReadTerm(At, A, B)
  rule lawSwapIf(_, _, _) => .List [owise]
  rule lawTops(_, false, L) => L
  rule lawTops(_, true, .List) => .List
  rule lawTops(At, true, ListItem(Ps:KorePatterns) L) => ListItem(Ps) lawSwapIf(At, true, Ps) lawTops(At, true, L)
  rule lawTops(At, true, ListItem(_) L) => lawTops(At, true, L) [owise]
  rule lawApps(_, .List) => .List
  rule lawApps(F:KoreSymbolId, ListItem(Ps:KorePatterns) L) => ListItem(`kore'App`(F, .KoreSorts, Ps)) lawApps(F, L)
  rule lawApps(F:KoreSymbolId, ListItem(_) L) => lawApps(F, L) [owise]
  rule lawEvs(_, _, _, _, .List, _) => .List
  rule lawEvs(Cx, Sg, Stk, F:KoreSymbolId, ListItem(Ws:KorePatterns) L, Es)
    => ListItem(numNeed(Cx, Sg, Stk, F, Ws, Es, openOf(Es, .List))) lawEvs(Cx, Sg, Stk, F, L, Es)
  rule lawEvs(Cx, Sg, Stk, F:KoreSymbolId, ListItem(_) L, Es) => lawEvs(Cx, Sg, Stk, F, L, Es) [owise]
  // The law nodes of the values, and whether every law symbol stands below applications and \dv's only.
  rule lawNodes(Ls, `kore'App`(G:KoreSymbolId, _:KoreSorts, Ps:KorePatterns)) => #if G in Ls #then 1 #else 0 #fi +Int lawNodesAll(Ls, Ps)
  rule lawNodes(_, _) => 0 [owise]
  rule lawNodesAll(_, .KorePatterns) => 0
  rule lawNodesAll(Ls, `kore'Patterns`(P:KorePattern, Ps:KorePatterns)) => lawNodes(Ls, P) +Int lawNodesAll(Ls, Ps)
  rule lawLeafOk(Ls, `kore'App`(_:KoreSymbolId, _:KoreSorts, Ps:KorePatterns)) => lawLeafOkAll(Ls, Ps)
  rule lawLeafOk(_, \dv { _:KoreSort } ( _:KoreString )) => true
  rule lawLeafOk(Ls, P:KorePattern) => intersectSet(symsIn(P), Ls) ==K .Set [owise]
  rule lawLeafOkAll(_, .KorePatterns) => true
  rule lawLeafOkAll(Ls, `kore'Patterns`(P:KorePattern, Ps:KorePatterns)) => lawLeafOk(Ls, P) andBool lawLeafOkAll(Ls, Ps)
  // The answers combined: a fork first; then two apart values (the no model); then one answer of
  // every variant; else the ticket, beside the stops met (worseEv: a settled no model stands).
  // Which stops stand (DEEPREVIEW K135, K28-01). With one number (lawOneNumOf) every variant's
  // least applying member is the element's, unrestricted by kk:t12-eq-priority-owise's A_p (no
  // sibling has a smaller number), so a settled no model one variant meets holds at the element.
  // With several numbers only a fork stands (a request for a reading, whatever number is the
  // element's); every other variant answer falls under the ticket unsupported:eq-convention-law-lhs (lawJoin's
  // owise rule). That is a precision loss, not a soundness need (mutation
  // t12-law-variant-no-model-kept, CONVLAW): as lawValued argues above, a variant never applies a
  // number above the element's where c stands below f, since the walk decides a smaller-numbered
  // equation does not apply at Ws only by an apart verdict about the set Ws denotes, which is Vs's,
  // and the matcher withholds apart at a law cell, so it stops instead; where f is the law symbol
  // each variant's least number is its own tuple's (A_p reads the arguments' elements). A variant's
  // settled no model is then f(Vs)'s; folding it in would change answers only at texts with no
  // model, whose ends are P3's, and it is not done here.
  rule lawStopsBy(true, Rs, A) => lawStops(Rs, A)
  rule lawStopsBy(false, .List, A) => A
  rule [t12-law-variant-stops-forks-only]: lawStopsBy(false, ListItem(R:EvRes) Rs, A) => lawStopsBy(false, Rs, #if isNeeds(R) #then worseEv(A, R) #else A #fi)
  rule lawStopsBy(false, ListItem(_) Rs, A) => lawStopsBy(false, Rs, A) [owise]
  rule lawStops(.List, A) => A
  rule lawStops(ListItem(R:EvRes) Rs, A) => lawStops(Rs, #if isValue(R) #then A #else worseEv(A, R) #fi)
  rule lawStops(ListItem(_) Rs, A) => lawStops(Rs, A) [owise]
  rule lawJoin(_, _, E) => E requires isNeeds(E)
  rule [acfix-law-variants-apart-no-model]: lawJoin(_, Lv:Int, E) => worseEv(evNoModelAt(lawIds(Lv)), E)
    requires notBool isNeeds(E) andBool Lv >Int 0
  rule lawJoin(ListItem(R:EvRes) Rs, 0, E) => R
    requires notBool isNeeds(E) andBool lawSame(R, Rs)
  rule lawJoin(_, _, E) => worseEv(evStop(unsupported(ticketEqConvLaw())), E) [owise]
  rule lawSame(_, .List) => true
  rule lawSame(R, ListItem(R2) Rs) => R ==K R2 andBool lawSame(R, Rs)
  rule lawIds(Lv) => SetItem(convLawEntry()) |Set SetItem(writtenFactsNoDen()) |Set #if Lv >=Int 2 #then SetItem(ctorAlone()) #else .Set #fi
  // One number: every equation of f of one decided number (none open), so none restricts another.
  rule lawOneNumOf(.List, _) => true
  rule lawOneNumOf(ListItem(E:EqAx) Es, Sg) => lawOneNum(ListItem(E) Es, Sg, eqNumber(E, Sg)) requires notBool numOpen(E)
  rule lawOneNumOf(_, _) => false [owise]
  rule lawOneNum(.List, _, _) => true
  rule lawOneNum(ListItem(E:EqAx) Es, Sg, N) => notBool numOpen(E) andThenBool eqNumber(E, Sg) ==Int N andThenBool lawOneNum(Es, Sg, N)
  rule lawOneNum(_, _, _) => false [owise]
  // The apart level of two stated values: 0 not known apart, 1 apart by written facts, 2 apart with
  // t396's decided default (section 3: apartStated, oneWayWhy read the same facts).
  rule lawLevel(false, _, _, _) => 0
  rule lawLevel(true, Fa, Vs:KorePatterns, Rs) => #if writtenSomeAll(Fa, Vs) #then lawPairs(Fa, lawVals(Fa, Rs)) #else 0 #fi
  rule lawVals(_, .List) => .List
  rule lawVals(Fa, ListItem(vals(ListItem(V:KorePattern))) Rs) => #if writtenSome(Fa, V) #then ListItem(V) #else .List #fi lawVals(Fa, Rs)
  rule lawVals(Fa, ListItem(_) Rs) => lawVals(Fa, Rs) [owise]
  rule lawPairs(_, .List) => 0
  rule lawPairs(Fa, ListItem(V:KorePattern) L) => lawMin(lawPairsWith(Fa, V, L), lawPairs(Fa, L))
  rule lawPairs(Fa, ListItem(_) L) => lawPairs(Fa, L) [owise]
  rule lawPairsWith(_, _, .List) => 0
  rule lawPairsWith(Fa, V:KorePattern, ListItem(W:KorePattern) L) => lawMin(lawApart(Fa, V, W), lawPairsWith(Fa, V, L))
  rule lawPairsWith(Fa, V:KorePattern, ListItem(_) L) => lawPairsWith(Fa, V, L) [owise]
  rule lawApart(Fa, `kore'App`(F:KoreSymbolId, .KoreSorts, _:KorePatterns), `kore'App`(G:KoreSymbolId, .KoreSorts, _:KorePatterns))
    => lawHeads(Fa, F, G)
    requires F =/=K G
  rule lawApart(Fa, `kore'App`(F:KoreSymbolId, .KoreSorts, As:KorePatterns), `kore'App`(F, .KoreSorts, Bs:KorePatterns))
    => lawBelow(lawOneWay(Fa, F), lawApartArgs(Fa, As, Bs))
  rule lawApart(_, _, _) => 0 [owise]
  rule lawApartArgs(Fa, `kore'Patterns`(A:KorePattern, As:KorePatterns), `kore'Patterns`(B:KorePattern, Bs:KorePatterns))
    => lawMin(lawApart(Fa, A, B), lawApartArgs(Fa, As, Bs))
  rule lawApartArgs(_, _, _) => 0 [owise]
  // No tie guard is needed here (TIEP3), by the sources of the facts read here. lawHeads reads
  // (level 1) dpair(F, G) in Di and lawOneWay F in In: factOf (section 3) records them from a stated
  // apart sentence \not(\and(F(..), G(..))) and a stated one-way sentence, which hold at every
  // valuation, so no equation withdraws them; a tie beside them leaves the text no model, and the
  // no model decided here is right. They read (level 2) ctorApartAt and ctorOneWayAt, the facts of
  // kk:t396-ctor-attribute-alone's decided default constructors-unless-equated (rules [t396-apart],
  // [t396-one-way]), whose unless-equated clause is the one that a tie could withdraw: by the
  // reading's own words (rule 5) a fact is withdrawn only at a unit cell or a law cell (the unit
  // law's and t406 (5)'s conventions), which is equatedSym (equatedOf), and both rules already
  // require notBool equatedSym. Any other tie (a written equation at either side, a third term of
  // the closure, a variable or connective side) is no pattern the reading names, so the default still states the fact and the no model is the default's
  // (as at native/controls/c5184, default end nomodel{t396}). No other reading's fact is read here:
  // lawOneWay reads no injective{}() one way (t493's injectivity-unless-equated, injectiveOneWay)
  // and no t801 one way, and stated-laws-only is a mutant reading (t396-stated-laws-only-taken), not
  // a decided one. Were a reading with a wider clause decided, its ties would have to guard here.
  rule lawHeads(facts(Fu, Di, _, At, _), F:KoreSymbolId, G:KoreSymbolId)
    => #if ovlBoth(Di, F, G) orBool ovlFnHead(F) in Di orBool ovlFnHead(G) in Di #then 0
       #else #if dpair(F, G) in Di orBool dpair(G, F) in Di #then 1
       #else #if ctorApartAt(Fu, At, F, G) #then 2 #else 0 #fi #fi #fi
  rule lawHeads(_, _, _) => 0 [owise]
  rule lawOneWay(facts(Fu, _, In, At, _), F:KoreSymbolId)
    => #if F in In #then 1 #else #if ctorOneWayAt(Fu, At, F) #then 2 #else 0 #fi #fi
  rule lawOneWay(_, _) => 0 [owise]
  rule lawMin(X, Y) => #if X ==Int 0 #then Y #else #if Y ==Int 0 #then X #else minInt(X, Y) #fi #fi
  rule lawBelow(X, Y) => #if X ==Int 0 orBool Y ==Int 0 #then 0 #else maxInt(X, Y) #fi

  // The equations of Es whose number is open.
  rule openOf(.List, A) => A
  rule openOf(ListItem(E:EqAx) Es, A) => openOf(Es, #if numOpen(E) #then A ListItem(E) #else A #fi)
  rule numNeed(Cx, Sg, Stk, F:KoreSymbolId, Vs:KorePatterns, Es, .List) => valued(Cx, Sg, Stk, F, Vs, Es)
  rule numNeed(Cx, Sg, Stk, F:KoreSymbolId, Vs:KorePatterns, Es, ListItem(E:EqAx))
    => numNeedBy(numParam(E) in_keys(Sg), (Sg[pAnyNum] orDefault placeOf(E)) =/=K placeOf(E), Cx, Sg, Stk, F, Vs, Es, E)
  rule numNeed(_, _, _, _, _, _, ListItem(_) ListItem(_) _) => evStop(unsupported(ticketEqS1()))
  // Dispatch by rule (memberValBy): read already, another open number read, or each class valued (classesAt).
  rule numNeedBy(true, _, Cx, Sg, Stk, F:KoreSymbolId, Vs:KorePatterns, Es, _) => valued(Cx, Sg, Stk, F, Vs, Es)
  rule numNeedBy(false, true, _, _, _, _, _, _, _) => evStop(unsupported(ticketEqS1()))
  rule numNeedBy(false, false, Cx, Sg, Stk, F:KoreSymbolId, Vs:KorePatterns, Es, E:EqAx)
    => classesAt(Cx, F, Vs, E, liveParam(E) in_keys(Sg), liveOf(E, Es, Sg),
                 classVals(Cx, Sg, Stk, F, Vs, Es, numParam(E), liveOf(E, Es, Sg)))
  rule placeOf(eqn(I, _, _, _, _, _)) => I

  // kk:t409-priority-not-numeral's decided default at the application (KDROWS3; k-rust-a8's
  // ruling for t409 at an equation; numReadings's rule [t409-unstated], section 8): the classes of
  // e's number are interpretations of one reading, so the value of f at Vs is the one theory's.
  // Each class N is evaluated once, valued under the readings with e's number N (the walk reads
  // it, eqNumber, and an application of f inside reads it again, numNeedBy's first rule, so one
  // class fixes e's number for the whole evaluation; a second open number is unsupported:eq-non-ground, pAnyNum).
  // The classes the run is under are the live ones (pLive, section 8): every class at the first
  // application of f, and after it those under which every application of f so far has a model.
  // The combination, in this order:
  //   - a class whose evaluation forks (evNeeds: a mark it sets, as [t13-rest]'s residual) gives
  //     the fork, and the state runs again under the mark;
  //   - a class under which the value is no model holds no model of the text, and is left out
  //     (it is out of every later application too: the narrowing, below); where every class is no
  //     model, the value is no model, its id kept by NOMODEL's rule (keptEnd, section 8): the one
  //     settled id where every class reaches no model under it, else none;
  //   - a live class that stops (an unsupported construct, a named silence) gives its stop, two
  //     combined as worseEv combines;
  //   - the live classes are marked in the readings (pLive) by a fork of one reading wherever they
  //     are not yet marked or fewer than the marked ones, so that no later application of f, nor
  //     a second open number (pAnyNum), runs under a class this one left out; the state runs again
  //     under the mark, and this combination is made again with the classes marked;
  //   - where every live class gives the same value, that value: in every model of the text, f(Vs)
  //     denotes it;
  //   - where two differ, f(Vs) stays unevaluated (residual, section 7): the application itself,
  //     which denotes in each model exactly the value there, so the end holds it as a pattern,
  //     exact in every model of the union of the classes (../SCHEMA.md 2.3, "A value the text names
  //     none of"). It is resDefined(Ls), Ls the live classes' values, where every live class gives
  //     one element; where some live class gives none, it is not known to be defined (each
  //     interpretation gives none or one), resUnknown, as [t13-rest]'s.
  // Values are told the same by being one term (==K); two terms that are not one may still denote
  // one element, and then the residual stands where a common value exists, still exact. Before the
  // residual value (KDROWS3b) the run forked on the classes and combined their ends (endsOf),
  // answering unsupported:eq-silent where two ended differently.
  rule liveParam(eqn(I, _, _, _, _, As)) => pLive(I, numEntryOf(As))
  rule liveOf(E:EqAx, _, Sg) => {Sg[liveParam(E)] orDefault .List}:>List requires liveParam(E) in_keys(Sg)
  rule liveOf(E:EqAx, Es, Sg) => numReadings(E, Es, Sg) [owise]
  rule classVals(_, _, _, _, _, _, _, .List) => .List
  rule classVals(Cx, Sg, Stk, F:KoreSymbolId, Vs:KorePatterns, Es, Pm, ListItem(N) Ns)
    => ListItem(cls(N, valued(Cx, withParam(Sg, Pm, N), Stk, F, Vs, Es))) classVals(Cx, Sg, Stk, F, Vs, Es, Pm, Ns)
  rule classesAt(_, _, _, _, _, _, Rs) => needsOf(Rs) requires anyNeeds(Rs)
  // Every class no model: the value is no model, its id NOMODEL's (keptEnd).
  rule classesAt(_, _, _, _, _, _, ListItem(cls(N, R1:EvRes)) Rs) => evOfEnd(keptEnd(endOfEv(R1), classEnds(Rs)))
    requires notBool anyNeeds(ListItem(cls(N, R1)) Rs) andBool liveClasses(ListItem(cls(N, R1)) Rs) ==K .List
  rule classesAt(Cx, F:KoreSymbolId, Vs:KorePatterns, E:EqAx, Marked, L, Rs) => classesLive(cxAt(Cx), F, Vs, E, Marked, L, Rs, liveClasses(Rs))
    requires notBool anyNeeds(Rs) andBool liveClasses(Rs) =/=K .List
  rule classesAt(_, _, _, _, _, _, .List) => evStop(unsupported(ticketEndsUndecided()))   // no class: numReadings gives 0 always
  rule classesLive(_, _, _, _, _, _, _, Ls) => stopsOfClasses(Ls) requires anyStopClass(Ls)
  // The mark carries the left-out classes' no-model ends, so that where the run under the live
  // classes ends in no model too, the end's id is NOMODEL's over every class (pNarrow, section 8).
  rule classesLive(_, _, _, E:EqAx, Marked, L, Rs, Ls) => evNeeds(narrowParam(E, classEnds(deadClasses(Rs))), ListItem(classNums(Ls)))
    requires notBool anyStopClass(Ls) andBool (notBool Marked orBool classNums(Ls) =/=K L)
  rule [t409-unstated-ends]: classesLive(At, F:KoreSymbolId, Vs:KorePatterns, _, true, L, _, Ls) => classesBy(At, F, Vs, Ls)
    requires notBool anyStopClass(Ls) andBool classNums(Ls) ==K L
  rule classesBy(At, _, _, ListItem(cls(N, V:EvRes)) Ls) => V requires sameVals(At, ListItem(cls(N, V)) Ls)
  // allOneVal gives atMostOneVal (one value is at most one); the first rule states it, so the
  // three rules are told apart by their literals.
  rule classesBy(At, F:KoreSymbolId, Vs:KorePatterns, Ls) => residual(F, Vs, resDefined(distinct(At, classValues(Ls), .List)))
    requires notBool sameVals(At, Ls) andBool allOneVal(Ls) andBool atMostOneVal(Ls)
  rule classesBy(At, F:KoreSymbolId, Vs:KorePatterns, Ls) => residual(F, Vs, resUnknown)
    requires notBool sameVals(At, Ls) andBool notBool allOneVal(Ls) andBool atMostOneVal(Ls)
  rule classesBy(At, _, _, Ls) => evStop(unsupported(ticketEqS1()))   // several values where one is due
    requires notBool sameVals(At, Ls) andBool notBool atMostOneVal(Ls)
  rule anyNeeds(.List) => false
  rule anyNeeds(ListItem(cls(_, R:EvRes)) Rs) => isNeeds(R) orBool anyNeeds(Rs)
  rule anyNeeds(ListItem(_) Rs) => anyNeeds(Rs) [owise]
  rule needsOf(ListItem(cls(_, R:EvRes)) _) => R requires isNeeds(R)
  rule needsOf(ListItem(_) Rs) => needsOf(Rs) [owise]
  rule needsOf(.List) => evStop(unsupported(ticketEndsUndecided()))   // reached only where anyNeeds holds: never
  rule liveClasses(.List) => .List
  rule liveClasses(ListItem(cls(N, R:EvRes)) Rs) => #if isNoModelEnd(endOfEv(R)) #then liveClasses(Rs) #else ListItem(cls(N, R)) liveClasses(Rs) #fi
  rule liveClasses(ListItem(_) Rs) => liveClasses(Rs) [owise]
  rule deadClasses(.List) => .List
  rule deadClasses(ListItem(cls(N, R:EvRes)) Rs) => #if isNoModelEnd(endOfEv(R)) #then ListItem(cls(N, R)) deadClasses(Rs) #else deadClasses(Rs) #fi
  rule deadClasses(ListItem(_) Rs) => deadClasses(Rs) [owise]
  rule narrowParam(eqn(I, _, _, _, _, As), Ds) => pNarrow(I, numEntryOf(As), Ds)
  rule classEnds(.List) => .List
  rule classEnds(ListItem(cls(_, R:EvRes)) Rs) => ListItem(endOfEv(R)) classEnds(Rs)
  rule classEnds(ListItem(_) Rs) => classEnds(Rs) [owise]
  rule evOfEnd(noModelEnd) => evNoModel
  rule evOfEnd(noModelEndAt(Ids:Set)) => evNoModelAt(Ids)
  rule evOfEnd(_) => evStop(unsupported(ticketEndsUndecided())) [owise]   // keptEnd of no-model ends is one
  rule anyStopClass(.List) => false
  rule anyStopClass(ListItem(cls(_, R:EvRes)) Rs) => notBool isValue(R) orBool anyStopClass(Rs)
  rule anyStopClass(ListItem(_) Rs) => anyStopClass(Rs) [owise]
  rule stopsOfClasses(.List) => vals(.List)
  rule stopsOfClasses(ListItem(cls(_, R:EvRes)) Rs) => #if isValue(R) #then stopsOfClasses(Rs) #else worseEv(R, stopsOfClasses(Rs)) #fi
  rule stopsOfClasses(ListItem(_) Rs) => stopsOfClasses(Rs) [owise]
  rule classNums(.List) => .List
  rule classNums(ListItem(cls(N, _)) Rs) => ListItem(N) classNums(Rs)
  rule classNums(ListItem(_) Rs) => classNums(Rs) [owise]
  rule classValues(.List) => .List
  rule classValues(ListItem(cls(_, vals(ListItem(V:KorePattern)))) Rs) => ListItem(V) classValues(Rs)
  rule classValues(ListItem(_) Rs) => classValues(Rs) [owise]
  rule sameVals(_, .List) => true
  rule sameVals(_, ListItem(cls(_, _)) .List) => true
  rule sameVals(At, ListItem(cls(N, V:EvRes)) ListItem(cls(_, W:EvRes)) Rs) => sameClassValue(At, V, W) andThenBool sameVals(At, ListItem(cls(N, V)) Rs)
  rule sameVals(_, _) => false [owise]
  rule sameClassValue(At, vals(ListItem(P:KorePattern)), vals(ListItem(Q:KorePattern))) => sameReadTerm(At, P, Q)
  rule sameClassValue(_, V:EvRes, W:EvRes) => V ==K W [owise]
  rule allOneVal(.List) => true
  rule allOneVal(ListItem(cls(_, V:EvRes)) Rs) => sizeOfVals(V) ==Int 1 andBool isValue(V) andBool allOneVal(Rs)
  rule allOneVal(ListItem(_) Rs) => allOneVal(Rs) [owise]
  rule atMostOneVal(.List) => true
  rule atMostOneVal(ListItem(cls(_, V:EvRes)) Rs) => sizeOfVals(V) <=Int 1 andBool atMostOneVal(Rs)
  rule atMostOneVal(ListItem(_) Rs) => atMostOneVal(Rs) [owise]

  // The value of f at Vs under the readings of Sg.
  //   - In order (kk:t214-eq-nonexec-owise's decided default in-order, nonExecInOrder): the walk
  //     over every equation, a non-executable one numbered as any. Outside the order (t214's
  //     outside-order, which only the mutation t214-outside-order-taken reaches): the walk over the
  //     executable ones, and each non-executable equation whose premise holds states its right
  //     side's value beside the walk's, neither restricted nor restricting; an axiom like any, it
  //     is taken together with them as the members of one number are (meetEv, below). Without a non-executable equation the
  //     two are one walk.
  //   - The terms once each, one at most (oneOf).
  //   - The equalities of f that apply at Vs, each a sentence as written: the value they state
  //     is the value (equalities).
  //   - No member and no equality: the uncovered point (uncovered). No value where f's one-value
  //     fact is written: no model (kk:t190-eq-ens-total).

  // kk:t214-eq-nonexec-owise's decided default (KDEFAULTS, KD-DECIDE4; k-rust-a8's ruling (A) of
  // 2026-11-27: the no-hypothesis run is the decision): parameter
  // equation-nonexecutable-beside-owise, default in-order. non-executable{}() is an attribute about
  // a backend's use, and no sentence gives it meaning in the theory, so kk:t12-eq-priority-owise
  // [ruling.kore]'s restriction reaches a non-executable equation by its number as it reaches any
  // other; under outside-order the owise equation's premise would skip it, and t214's text has no
  // model at choose(b, a) (t214 reason (3)). Computed in every run, the strict run included; no
  // hypothesis of t214 is read. The alternative is one edit of this rule (t214-outside-order-taken).
  rule [t214-in-order]: nonExecInOrder() => true
  rule execOnly(.List) => .List
  rule execOnly(ListItem(E:EqAx) Es) => #if isNonExec(E) #then execOnly(Es) #else ListItem(E) execOnly(Es) #fi
  rule nonExecOnly(.List) => .List
  rule nonExecOnly(ListItem(E:EqAx) Es) => #if isNonExec(E) #then ListItem(E) nonExecOnly(Es) #else nonExecOnly(Es) #fi
  rule valued(Cx, Sg, Stk, F:KoreSymbolId, Vs:KorePatterns, Es)
    => settledAt(covLink(`kore'App`(F, .KoreSorts, Vs)) in Stk, Cx, F, Vs, withEqualities(Cx, Sg, Stk, Vs, cxEqualities(Cx, F), oneOf(Cx, ordered(nonExecInOrder(), Cx, Sg, Stk, F, Vs, Es))))
  rule ordered(true, Cx, Sg, Stk, F:KoreSymbolId, Vs:KorePatterns, Es) => walk(Cx, Sg, Stk, F, Vs, Es, noLeast)
  rule ordered(false, Cx, Sg, Stk, F:KoreSymbolId, Vs:KorePatterns, Es)
    => outside(Cx, Sg, Stk, Vs, nonExecOnly(Es), walk(Cx, Sg, Stk, F, Vs, execOnly(Es), noLeast))
  rule outside(_, _, _, _, .List, R) => R
  rule outside(Cx, Sg, Stk, Vs:KorePatterns, ListItem(E:EqAx) Es, R)
    => outside(Cx, Sg, Stk, Vs, Es, meetEv(Cx, R, eqValue(Cx, Sg, Stk, E, jdgEq(Cx, Sg, Stk, E, Vs))))
  rule eqValue(Cx, Sg, Stk, eqn(_, _, _, _, Q:KorePattern, _), eqHolds(Th)) => memberVals(Cx, Sg, Stk, ListItem(mem(Th, Q)))
  rule eqValue(_, _, _, _, eqFails) => evNoMember
  rule eqValue(_, _, _, _, eqStop(X)) => X
  rule oneOf(Cx, vals(L)) => onlyValue(Cx, distinct(cxAt(Cx), L, .List))
  rule oneOf(_, E) => E requires notBool isValue(E)
  rule settled(Cx, F:KoreSymbolId, Vs:KorePatterns, evNoMember) => uncovered(Cx, F, Vs)
  // A walked link (covLink on Stk, memberVal below): where the equations fix no value, the linked
  // member's one value no sentence names (DEEPREVIEW Q42 (b)); a sentence kore.k does not read keeps its
  // ticket, and the member's own one-value fact gives the unnamed application as before.
  rule settledAt(false, Cx, F:KoreSymbolId, Vs:KorePatterns, E) => settled(Cx, F, Vs, E)
  rule settledAt(true, Cx, F:KoreSymbolId, Vs:KorePatterns, evNoMember)
    => linkedBy(cxUnread(Cx, F), oneValueWhy(cxFa(Cx), F) ==K noWhy, F, Vs)
  rule settledAt(true, Cx, F:KoreSymbolId, Vs:KorePatterns, E) => settled(Cx, F, Vs, E) requires E =/=K evNoMember
  rule linkedBy(true, _, _, _) => evStop(unsupported(ticketOffForm()))
  rule linkedBy(false, true, F:KoreSymbolId, Vs:KorePatterns) => unnamedValue(F, Vs)
  rule [t13-link-walked-one-value]: linkedBy(false, false, F:KoreSymbolId, Vs:KorePatterns) => residual(F, Vs, resUnnamed)
  // No value by the equations: no model where F's one value is stated; else no value, at a symbol
  // of kk:t801-injective-function-symbol's point too, whose default injectivity-unless-equated
  // states no value at any argument (section 3, "the decided defaults"; unique-output, an
  // alternative, would give no model there).
  rule settled(Cx, F:KoreSymbolId, _, vals(.List))
    => coveredBy(Cx, F, cxUnread(Cx, F), #if oneValueWhy(cxFa(Cx), F) ==K noWhy #then evNoModel #else vals(.List) #fi)
  rule settled(Cx, F:KoreSymbolId, _, E) => coveredBy(Cx, F, cxUnread(Cx, F), E) [owise]

  // A covered application beside a sentence no reader takes (UNREADEQ, k-rust-a8's order of
  // 2026-12-02). An equation axiom or an equality states f's value at Vs, and a stated sentence
  // that no reader of kore.k takes applies f. kk:t12-eq-priority-owise [ruling.kore] (3rd bullet)
  // makes such a sentence, no equation axiom, "a sentence of the theory as written", neither
  // restricted nor a competitor, and where it and a restricted equation axiom state values of one
  // application that no model makes equal the text has no model there;
  // kk:t836-written-facts-no-denotation (e) is that no model's entry. The sentence's form is one
  // no reader holds, so kore.k cannot tell what it states at f(Vs): it may agree with the value,
  // state another, apart one (no model, t836 (e)), or state nothing there. The equations' value is
  // therefore not the end, and open would claim that the readings alone decide it (../SCHEMA.md
  // 2.3): the answer is the ticket of the construct, the sentence kore.k does not read,
  // unsupported:eq-off-form, as at an uncovered application (uncoveredBy's first rule; one construct, one
  // ticket wherever it stands, k-rust-a8's ruling of 2026-11-30, KDONETICKET). Before UNREADEQ the
  // sentence was consulted only where no equation covers f(Vs) (cxUnread at uncovered), so beside
  // a covering equation it was ignored and kore.k gave the equation's value where the text may
  // have no model (READAND3's finding at c4142 and c4143, mutation
  // unreadeq-unread-beside-equation-ignored). Where a sentence's form is read (the equation axioms,
  // the equalities in each form section 6 holds, AUDIT4's \implies(P, \and(\equals, \top)) among
  // them, the facts, the overload axioms and the sentences ovlInvRecord reads), its reader
  // decides the value or the no model, and this test does not count it.
  //   - The test is Bool-dispatched: cxUnread (the symbols of the sentences readAxiom does not take)
  //     first, then, only where it holds, the sentences no reader takes (offSyms over the unread
  //     part of cxSens: no simplification axiom, no readAxiom or ovlAxiom sentence, none ovlInvRecord
  //     reads), less the constructor equations, which ctorEquality reads (gateRead counts them
  //     unread for the split gate only, rule [t423-condnf-ctor-combined]), and less the overload
  //     axioms of a constructor overloading a function (ovlFnAxiom), which equalitiesOf reads under
  //     t330's reading (bareEquality, rule [t330-overload-equal-read]: an equality of Q under
  //     overload-equal, no sentence under distinct) though readAxiom does not take them
  //     (native/controls/c1616-kdt493ctl-t330-plusexp-overload: plusExp's overload axiom applies
  //     plusInt, whose equation covers plusInt(1, 2)).
  //   - It fires only at a value the equations and equalities give, the empty value included
  //     (coveredVal: vals, or the residual pResid of t409's classes). A no model stands: a
  //     sentence added to a theory with no model leaves it none (every model of the larger theory
  //     is one of the smaller). A fork is evaluated again under each reading and meets this test
  //     there; any other stop is already no value of kore.k's.
  rule coveredBy(_, _, false, E) => E
  rule coveredBy(Cx, F:KoreSymbolId, true, E) => offCovered(F in offSyms(cxSens(Cx), cxAt(Cx), cxSy(Cx)), coveredVal(E), E)
  rule [unreadeq-covered-ticket]: offCovered(true, true, _) => evStop(unsupported(ticketOffForm()))
  rule offCovered(true, false, E) => E
  rule offCovered(false, _, E) => E
  rule coveredVal(vals(_)) => true
  rule coveredVal(evNeeds(pResid(_), _)) => true
  rule coveredVal(_) => false [owise]
  rule offSyms(.List, _, _) => .Set
  // The sentence's symbols (symsIn) and ctorEqAx are its senInfo's, computed once (senClass,
  // section 6).
  rule offSyms(ListItem(unreadSen(_, P:KorePattern, As, senInfo(_, _, _, _, C:Bool))) L, At, Sy) => offSyms(L, At, Sy)
    requires C orBool ovlFnAxiom(Sy, At, P, As)
  rule offSyms(ListItem(unreadSen(_, P:KorePattern, As, senInfo(Gs, _, _, _, C:Bool))) L, At, Sy) => Gs |Set offSyms(L, At, Sy)
    requires notBool (C orBool ovlFnAxiom(Sy, At, P, As))
  rule offSyms(ListItem(_) L, At, Sy) => offSyms(L, At, Sy) [owise]

  // The equalities of f at Vs (section 6), each judged as an equation is (jdgEq), against the
  // value R the equations give. An equality that applies states that its right side's value set
  // is f's at Vs. Beside a value the restricted equations state, a different one is no model:
  // written value facts at one application that no set satisfies, the no model
  // kk:t836-written-facts-no-denotation states (clause (e), an equation axiom that applies against
  // a written sentence that is no equation axiom, on e5-entries3; k-rust-a8's ruling of 2026-12-01, NOMODELSET: the end names
  // the entry that states the no model, and kk:t12-eq-priority-owise [ruling.kore] (3rd bullet)
  // gives the restriction it rests on): nomodel(kk:t836-written-facts-no-denotation). Before
  // NOMODELSET, nomodel(kk:t12-eq-priority-owise). Where no equation states a value, the
  // first equality that applies does, and another that differs from it is no model by no entry
  // (noModelAnswer).

  // A_p can ask for g at a larger argument while checking an equality held at g.
  // If g's own restricted equations already gave its entire value set at this application,
  // that set holds in every model, including every model of the equality being checked.
  // Use it in the nested premise without re-entering that equality. The enclosing judgement
  // still checks the equality. An uncovered application has no such proof, even if the
  // enclosing call was covered. Keep rankMark's cycle stop there.
  // The equalities met free of their sentence order (rule [equalities-order-free]). Every equality
  // is a sentence of the text, and a text's theory is its set of sentences (a8, 2026-12-14, "sentence
  // order is a same-theory relation"), so the answer must not read the order they are written in.
  // Before, they were folded against the running result (equalities, against, below): each value
  // was compared only with the result so far, so where one comparison had no verdict (a jStop: h(c)
  // against b, h(c) an element no sentence names) its stop became the result and hid a later
  // equality's value apart from b; written the other way round, the apart pair was met first and
  // its no model stood over the stop. One order gave the ticket and the other the no model
  // (native/controls/c9841-equalities-stop-then-apart and c9842). Now each equality's own answer
  // is taken alone (eqlsAnswers: its value where it applies, a stop where that stands, nothing
  // where it fails) and the answers are met as a set:
  //   - a no model where some two applying values are apart (sameSets' jFails, judged over the
  //     apart facts, never from spelling). Why the text has no model there: an equality that
  //     applies at f(Vs) is a sentence of the text whose premise holds there, so in every model it
  //     makes f(Vs) denote its right side's set (kk:t746-definedness-equality-membership: \equals
  //     holds where its operands denote one set); the equations' value R, where it is one, is f's
  //     set at Vs in every model too (the restricted equations, kk:t12-eq-priority-owise
  //     [ruling.kore]). Two such values are forced equal, each being f(Vs)'s set, and sameSets
  //     judged them apart: no model satisfies the sentences that force them, so none satisfies the
  //     text, whatever a third sentence's answer is (a model of the whole text is a model of each of
  //     its sentences). The no model is named as before: kk:t836-written-facts-no-denotation where
  //     one of the pair is the equations' value (clause (e), an equation axiom that applies against
  //     a written sentence that is no equation axiom; rule [t836-equality-against-equations]),
  //     unnamed (evNoModel, noModelAnswer) where both are equalities'. A comparison that had no
  //     verdict is then dropped: the no model holds whatever it would have decided. An equality's
  //     own stop still meets the no model by worseEv, as it met it before;
  //   - else every stop, an equality's own and a comparison's without verdict, met by worseEv
  //     (a stop may hide a no model, so it is never set aside for a value);
  //   - else the values agree pairwise: the equations' value where there is one, else the first
  //     equality's that applies, as before (they are one set by sameSets' jHolds; which of their
  //     spellings is written is not decided here).
  // Every pair is judged, so no pair's verdict depends on which was met first; worseEv is the
  // meet the other order-free walks use (writtenStops, meetEv).
  // The alternative, the running fold (mutation equalities-running-result-taken, an edit of this
  // rule), is killed by the reorder pair c9841/c9842 (same_kind), by determinacy.
  rule [equalities-order-free]: eqlsOrderFree() => true
  // No equality at f (the common case: every function application asks, cxEqualities(Cx, F) is
  // mostly empty): the answer is R, by either walk. offStack(.List, _) is .List, and then the fold
  // gives R (equalities' first rule), and the meet gives R too: eqlsAnswers of .List is .List,
  // and eqlsMeet of no answers is R (its rule below). This rule only skips those steps.
  rule withEqualities(_, _, _, _:KorePatterns, .List, R) => R
  rule withEqualities(Cx, Sg, Stk, Vs:KorePatterns, Qs, R)
    => #if eqlsOrderFree()
       #then eqlsMeet(Cx, R, eqlsAnswers(Cx, Sg, Stk, Vs, #if isValue(R) #then offStack(Qs, Stk) #else Qs #fi))
       #else equalities(Cx, Sg, Stk, Vs, #if isValue(R) #then offStack(Qs, Stk) #else Qs #fi, R, R =/=K evNoMember) #fi
    [owise]
  rule eqlsAnswers(_, _, _, _, .List) => .List
  rule eqlsAnswers(Cx, Sg, Stk, Vs:KorePatterns, ListItem(E:EqAx) Es)
    => eqlsKeep(oneOf(Cx, eqValue(Cx, Sg, Stk, E, rankedJd(Cx, Sg, Stk, E, Vs)))) eqlsAnswers(Cx, Sg, Stk, Vs, Es)
  rule eqlsAnswers(Cx, Sg, Stk, Vs:KorePatterns, ListItem(_) Es) => eqlsAnswers(Cx, Sg, Stk, Vs, Es) [owise]
  rule eqlsKeep(evNoMember) => .List
  rule eqlsKeep(E) => ListItem(E) [owise]
  // No equality applies (every one answered evNoMember, which eqlsKeep drops): the answer is R.
  // The general rule gives R here too: with no values neither apartness test holds, so it settles
  // eqlsStops(ListItem(R)) against eqlsFirst(R, .List), which is R; that list is empty where R is a
  // value or evNoMember (then R), else it is R alone, whose worst is R. This rule only skips those
  // steps.
  rule eqlsMeet(_, R, .List) => R
  rule eqlsMeet(Cx, R, Us)
    => #if isValue(R) andBool eqlsApartFrom(Cx, R, eqlsValues(Us))
       #then eqlsWorst(evNoModelAt(SetItem(writtenFactsNoDen()) |Set levelIds(eqlsLevel(Cx, R, eqlsValues(Us)))), eqlsStops(ListItem(R) Us))
       #else #if eqlsAnyApart(Cx, eqlsValues(Us))
       #then eqlsWorst(evNoModel, eqlsStops(ListItem(R) Us))
       #else eqlsSettle(eqlsStops(ListItem(R) Us) eqlsStopsAgainst(Cx, R, eqlsValues(Us)) eqlsPairStops(Cx, eqlsValues(Us)),
                        eqlsFirst(R, eqlsValues(Us)))
       #fi #fi
    [owise]
  rule eqlsValues(.List) => .List
  rule eqlsValues(ListItem(E:EvRes) L) => #if isValue(E) #then ListItem(E) #else .List #fi eqlsValues(L)
  rule eqlsValues(ListItem(_) L) => eqlsValues(L) [owise]
  rule eqlsStops(.List) => .List
  rule eqlsStops(ListItem(E:EvRes) L) => #if isValue(E) orBool E ==K evNoMember #then .List #else ListItem(E) #fi eqlsStops(L)
  rule eqlsStops(ListItem(_) L) => eqlsStops(L) [owise]
  rule eqlsApartFrom(_, _, .List) => false
  rule eqlsApartFrom(Cx, R, ListItem(U:EvRes) L) => sameSets(cxFa(Cx), R, U) ==K jFails orElseBool eqlsApartFrom(Cx, R, L)
  rule eqlsApartFrom(Cx, R, ListItem(_) L) => eqlsApartFrom(Cx, R, L) [owise]
  rule eqlsAnyApart(_, .List) => false
  rule eqlsAnyApart(Cx, ListItem(U:EvRes) L) => eqlsApartFrom(Cx, U, L) orElseBool eqlsAnyApart(Cx, L)
  rule eqlsAnyApart(Cx, ListItem(_) L) => eqlsAnyApart(Cx, L) [owise]
  // The comparisons without verdict: R's against each value where R is one, then every pair.
  rule eqlsStopsAgainst(_, _, .List) => .List
  rule eqlsStopsAgainst(Cx, R, ListItem(U:EvRes) L)
    => #if isValue(R) #then eqlsJdStop(sameSets(cxFa(Cx), R, U)) #else .List #fi eqlsStopsAgainst(Cx, R, L)
  rule eqlsStopsAgainst(Cx, R, ListItem(_) L) => eqlsStopsAgainst(Cx, R, L) [owise]
  rule eqlsPairStops(_, .List) => .List
  rule eqlsPairStops(Cx, ListItem(U:EvRes) L) => eqlsStopsAgainst(Cx, U, L) eqlsPairStops(Cx, L)
  rule eqlsPairStops(Cx, ListItem(_) L) => eqlsPairStops(Cx, L) [owise]
  rule eqlsJdStop(jStop(X)) => ListItem(X)
  rule eqlsJdStop(_) => .List [owise]
  rule eqlsFirst(R, _) => R requires isValue(R)
  rule eqlsFirst(R, .List) => R requires notBool isValue(R)
  rule eqlsFirst(R, ListItem(U:EvRes) _) => U requires notBool isValue(R)
  rule eqlsFirst(R, _) => R [owise]
  rule eqlsSettle(.List, V) => V
  rule eqlsSettle(ListItem(X:EvRes) Xs, _) => eqlsWorst(X, Xs)
  rule eqlsSettle(ListItem(_) Xs, V) => eqlsSettle(Xs, V) [owise]
  rule eqlsWorst(E, .List) => E
  rule eqlsWorst(E, ListItem(X:EvRes) L) => eqlsWorst(worseEv(E, X), L)
  rule eqlsWorst(E, ListItem(_) L) => eqlsWorst(E, L) [owise]
  rule offStack(.List, _) => .List
  rule offStack(ListItem(eqn(I, F:KoreSymbolId, Ts:KorePatterns, P:KorePattern, Q:KorePattern, As)) L, Stk)
    => #if rankMark(I) in Stk #then .List #else ListItem(eqn(I, F, Ts, P, Q, As)) #fi offStack(L, Stk)
  rule offStack(ListItem(E) L, Stk) => ListItem(E) offStack(L, Stk) [owise]
  rule equalities(_, _, _, _, .List, R, _) => R
  rule equalities(Cx, Sg, Stk, Vs:KorePatterns, ListItem(E:EqAx) Es, R, B)
    => equalities(Cx, Sg, Stk, Vs, Es, against(Cx, R, oneOf(Cx, eqValue(Cx, Sg, Stk, E, rankedJd(Cx, Sg, Stk, E, Vs))), B), B)
  rule against(_, R, evNoMember, _) => R
  rule against(_, evNoMember, U, _) => U requires U =/=K evNoMember
  rule against(Cx, vals(W), vals(U), Ruled) => agreed(sameSets(cxFa(Cx), vals(W), vals(U)), vals(W), Ruled, cxFa(Cx), vals(U))
  rule against(_, R, U, _) => worseEv(R, U)
    requires R =/=K evNoMember andBool U =/=K evNoMember andBool (notBool isValue(R) orBool notBool isValue(U))
  rule agreed(jHolds, R, _, _, _) => R
  rule [t836-equality-against-equations]: agreed(jFails, R, true, Fa, U) => evNoModelAt(SetItem(writtenFactsNoDen()) |Set levelIds(setsLevel(Fa, R, U)))
  rule agreed(jFails, _, false, _, _) => evNoModel
  rule agreed(jStop(X), _, _, _, _) => X

  // The walk by number. Lo is the number last judged (noLeast before the first).
  rule above(_, noLeast) => true
  rule above(N, least(L)) => numLess(L, N)
  rule nextAbove(.List, _, _, B) => B
  rule nextAbove(ListItem(E:EqAx) Es, Sg, Lo, noLeast) => nextAbove(Es, Sg, Lo, least(eqNumber(E, Sg)))
    requires above(eqNumber(E, Sg), Lo)
  rule nextAbove(ListItem(E:EqAx) Es, Sg, Lo, least(B)) => nextAbove(Es, Sg, Lo, least(eqNumber(E, Sg)))
    requires above(eqNumber(E, Sg), Lo) andBool numLess(eqNumber(E, Sg), B)
  rule nextAbove(ListItem(_) Es, Sg, Lo, B) => nextAbove(Es, Sg, Lo, B) [owise]
  rule eqsNumbered(.List, _, _) => .List
  rule eqsNumbered(ListItem(E:EqAx) Es, Sg, N) => ListItem(E) eqsNumbered(Es, Sg, N) requires eqNumber(E, Sg) ==Int N
  rule eqsNumbered(ListItem(_) Es, Sg, N) => eqsNumbered(Es, Sg, N) [owise]

  // The members found at a number (mem(Th, Q): the valuation under which the premise holds, the
  // right side), and the verdict on the others: jHolds where every other failed, jStop where one
  // has no verdict.
  rule walk(Cx, Sg, Stk, F:KoreSymbolId, Vs:KorePatterns, Es, Lo) => walkAt(Cx, Sg, Stk, F, Vs, Es, nextAbove(Es, Sg, Lo, noLeast))
  rule walkAt(_, _, _, _, _, _, noLeast) => evNoMember
  rule walkAt(Cx, Sg, Stk, F:KoreSymbolId, Vs:KorePatterns, Es, least(N))
    => readLevel(Cx, Sg, Stk, F, Vs, Es, N, eqsNumbered(Es, Sg, N))
  // The unconditional unary equation f(\top) = Q fixes a union. An empty
  // union forces each member empty. Keep the other equations of this rank as
  // independent evidence for f(V), including a tie that states f(V) empty.
  // With no such evidence, evNoMember lets bare equalities or the residual f(V)
  // stand. Never descend to a larger number. The written premise and \in(T, \top)
  // block every later point equation at a nonempty T, even when this equation
  // itself is withdrawn (t12 reads written sibling premises in A_p).
  rule readLevel(Cx, Sg, Stk, F:KoreSymbolId, Vs:KorePatterns, Es, N, L)
    => #if topLevel(L)
       #then unionLevel(Cx, Sg, Stk, F, Vs, Es, N, L, unionLiterals(L, cxAt(Cx)))
       #else levelDone(Cx, Sg, Stk, F, Vs, Es, N, judgeLevel(Cx, Sg, Stk, Vs, L, lv(.List, jHolds))) #fi
  // t124, t465. Each point of a total function contributes a value
  // to the union. If the union is one literal, it fixes every point.
  // No smaller rank may withdraw the equation at its written argument.
  // Inspect the whole rank before evaluating any recursive point member.
  rule unionLiterals(ListItem(eqn(_, _, `kore'Patterns`(\top { _:KoreSort } ( ), .KorePatterns), \top { _:KoreSort } ( ),
                                \dv { D:KoreSort } ( A:KoreString ), _)) L, At)
    => ListItem(\dv { D } ( A )) unionLiterals(L, At)
    requires dvOneLit(litOf(At, D, A))
  rule unionLiterals(ListItem(_) L, At) => unionLiterals(L, At) [owise]
  rule unionLiterals(.List, _) => .List
  rule unionLevel(Cx, Sg, _, F:KoreSymbolId, _, Es, N, _, ListItem(V:KorePattern))
    => vals(ListItem(V))
    requires totalFunction(cxSy(Cx), cxAt(Cx), F) andBool notBool someBelow(Es, Sg, N)
  rule unionLevel(Cx, Sg, Stk, F:KoreSymbolId, Vs:KorePatterns, Es, N, L, _)
    => pointDone(Cx, Sg, Stk, F, Vs, Es, N,
          judgeLevel(Cx, Sg, Stk, Vs, pointEqs(L, coversTop(Es, Sg, N, cxSy(Cx), cxAt(Cx))), lv(.List, jHolds))) [owise]
  rule unionEq(eqn(_, _, `kore'Patterns`(\top { _:KoreSort } ( ), .KorePatterns), \top { _:KoreSort } ( ), _, _)) => true
  rule unionEq(_) => false [owise]
  // At the written argument \top, any unconditional smaller sibling f(c) with
  // a t400 singleton c witnesses A_N. Then even f(\top) = bottom states nothing.
  rule coversTop(ListItem(eqn(I, F:KoreSymbolId, `kore'Patterns`(`kore'App`(C:KoreSymbolId, .KoreSorts, .KorePatterns), .KorePatterns),
                  \top { R:KoreSort } ( ), Q:KorePattern, As)) L, Sg, N, Sy, At)
    => (numLess(eqNumber(eqn(I, F, `kore'Patterns`(`kore'App`(C, .KoreSorts, .KorePatterns), .KorePatterns),
                  \top { R } ( ), Q, As), Sg), N) andBool oneValueStated(false, Sy, At, C))
         orBool coversTop(L, Sg, N, Sy, At)
  rule coversTop(ListItem(_) L, Sg, N, Sy, At) => coversTop(L, Sg, N, Sy, At) [owise]
  rule coversTop(.List, _, _, _, _) => false
  rule pointEqs(.List, _) => .List
  rule pointEqs(ListItem(eqn(I, F:KoreSymbolId, Ts:KorePatterns, P:KorePattern, Q:KorePattern, As)) L, B)
    => #if unionEq(eqn(I, F, Ts, P, Q, As)) andBool (B orBool notBool rhsNothing(Q))
       #then .List #else ListItem(eqn(I, F, Ts, P, Q, As)) #fi pointEqs(L, B)
  rule pointEqs(ListItem(E) L, B) => ListItem(E) pointEqs(L, B) [owise]
  // Only the unconditional union blocks the rest of the walk here. A nested
  // \top or a conditional member that failed leaves the next rank to be tried.
  rule pointDone(Cx, Sg, Stk, F:KoreSymbolId, Vs:KorePatterns, Es, N, lv(.List, jHolds))
    => #if pointEqs(eqsNumbered(Es, Sg, N), true) =/=K eqsNumbered(Es, Sg, N)
       #then evNoMember #else walk(Cx, Sg, Stk, F, Vs, Es, least(N)) #fi
  rule pointDone(Cx, Sg, Stk, F:KoreSymbolId, Vs:KorePatterns, Es, N, J)
    => levelDone(Cx, Sg, Stk, F, Vs, Es, N, J) [owise]
  rule levelDone(_, _, _, _, _, _, _, lv(_, jStop(E))) => E
  rule levelDone(Cx, Sg, Stk, F:KoreSymbolId, Vs:KorePatterns, Es, N, lv(Ms, jHolds))
    => topBelowBy(topLevel(eqsNumbered(Es, Sg, N)) andBool someBelow(Es, Sg, N),
         levelValue(Cx, Sg, Stk, F, Vs, Es, N, apartTie(tieMembersRead(eqsNumbered(Es, Sg, N)), Cx, Sg, Stk, Ms, owiseTie(allOwiseOnly(eqsNumbered(Es, Sg, N)), Cx, Sg, Stk, Ms,
         emptyAt(tieMembersRead(eqsNumbered(Es, Sg, N)), Cx, Sg, Stk, F, Ms, memberVals(Cx, Sg, Stk, Ms))))))
    requires Ms =/=K .List
  // A member of the number N with a \top argument beside a sibling of a smaller number (ENDKIND2,
  // Astra NOMODEL-02; jdgEq's note above). kk:t12-eq-priority-owise [ruling.kore] restricts the
  // equation by A_N, the smaller siblings' premises with \in(T, T') at its written arguments T. At
  // T = \top, \in(\top, T') holds wherever T' has an element, so A_N does not depend on the element V
  // the walk asks at: a sibling that fails at V may still make A_N hold, and the equation then states
  // nothing anywhere (NOMODEL-02: f(a) = a at 40 beside f(\top) = \bottom, so f(\top) = \bottom states
  // nothing and f(b) = b stands). The walk reads A_N at V, which is not what the sentence states, so
  // a level holding such a member, applied at V beside a smaller sibling, answers the connective's
  // ticket (topBelowBy). Without a smaller sibling A_N is \bottom and the member is read as jdgEq reads
  // it. As a smaller sibling itself, a \top argument restricts at V exactly as \in(T, \top) does
  // wherever T has an element, so nothing changes there.
  // The alternative, topBelowBy's first argument false, is kore.k before ENDKIND2; no mutation is
  // written. Measured: nomodel at native/controls/c7671 and {c} at c7675, against the ticket.
  rule [endkind2-eq-top-below]: topBelowBy(true, _) => evStop(unsupported(ticketConnective()))
  rule topBelowBy(false, E) => E
  rule topLevel(.List) => false
  rule topLevel(ListItem(eqn(_, _, Ts:KorePatterns, _, _, _)) L) => topInAll(Ts) orBool topLevel(L)
  rule topLevel(ListItem(_) L) => topLevel(L) [owise]
  rule someBelow(.List, _, _) => false
  rule someBelow(ListItem(E:EqAx) L, Sg, N:Int) => numLess(eqNumber(E, Sg), N) orBool someBelow(L, Sg, N)
  rule someBelow(ListItem(_) L, Sg, N:Int) => someBelow(L, Sg, N) [owise]
  // An empty value at the least number (SINGLESB, for k-rust-a8's NOMODELSET ruling of 2026-12-01 at
  // c3990's classes): kk:t836-written-facts-no-denotation [ruling], settled, states two no models of
  // this shape, each from the definition of a model alone (introduction-to-matching-logic.tex:704-713):
  //   - clause (a') (its reason (4a')): two equations of one number that both apply at the argument,
  //     one stating the application to denote nothing because its right side denotes nothing by its
  //     own form (\bottom, or its \and with \top: kk:t128-eq-rhs-bottom; rhsNothing), the other
  //     stating it to be a set that a written one-value sentence gives an element. No set is both
  //     empty and non-empty. Read where the members' values met as no model (memberVals, meetJd's
  //     jFails), some member's right side is empty by its form, and some member's value is one term
  //     every application of which has a written one-value sentence at every argument (writtenSome:
  //     F in Fu, factOf's first two rules; its at-least part stands under each reading of
  //     kk:t400-ctor-functional, so the clause rests on no reading). Rule t836-empty-tie-no-model.
  //   - clause (c) (its reason (6)): the members of the least number all state the application to
  //     denote nothing by their right sides' form (allRhsNothing; the value is the empty set), and the
  //     application's symbol has a written one-value sentence at every argument (F in Fu). Rule
  //     t836-empty-beside-written-one-value.
  // Both are narrowed as the reason narrows them: the members are of one number after t12's
  // restriction (the walk's least number); a non-executable member among them is read as any other
  // (tieMembersRead, as at the apart tie below: COLAND3 replaced SINGLESB's guard noneNonExec, which
  // NOMODELSET2/RULINGS2 removed on main, since non-executable{}() has no meaning in the theory and
  // under t214's outside-order the walk holds no non-executable equation, so no tie read here is
  // formed by t214's other reading). Not read here (the run keeps evNoModel, the interim unsupported:eq-no-model, or
  // the empty value as before): an empty value by any other producer (an ensures, an inner
  // application with no value), and a one value or an element from any basis but a written
  // sentence (kk:t400-ctor-functional's default; total{}(), kk:t465-total-with-function, is read
  // below, rule [t465-empty-beside-total-function], the no model t465's since t836 (6)
  // leaves a no value beside t465's one value to t465; and an entry that supplies only a count of
  // values, as t400, is never named, at most recorded where its readings differ on the count the
  // route uses); since SINGLESB2 clause (c) also reads
  // functional{}() alone under t397's decided default (attrOne, below; a8's ruling (4)).
  rule emptyAt(true, Cx, Sg, Stk, _, Ms:List, evNoModel) => emptyTieBy(anyRhsNothing(Ms) andThenBool anyWrittenSome(Cx, Sg, Stk, Ms))
  // Clause (a') beside a stop. The clause's two members are in Ms, which holds every member of the
  // number whose premise held (levelDone's lv(Ms, jHolds)), and its test reads Ms as a set
  // (anyRhsNothing, anyWrittenSome): the empty member and the written one-value member apply at the
  // argument, so the application is empty and an element at once, and no model satisfies those two
  // sentences, whatever a third member denotes. The members' fold (memberVals, folded from the right)
  // gives evNoModel or a stop for one such Ms by the order the members are written in: a member whose
  // value is a stop (u with no one-value sentence, unsupported:unstated-fact) met after the empty one and
  // the one value had met gives evNoModel, the stop then dropped beside it (meetEv's value-against-stop
  // rules keep the non-value); met before, or judged against the empty value, its ticket (rank 5)
  // outranks the interim no model (rank 4, worseEv). A text's theory is its set of sentences (a8,
  // 2026-12-14, "sentence order is a same-theory relation"), so the clause is read at a stop as at
  // evNoModel, and where its test fails the stop stands. Only evStop: a fork (evNeeds) is met first
  // and the clause is read again under each reading. Measured at r16/representative/r4b's u1-u6, the
  // members \bottom, b and u in their six orders: before, nomodel in two and the ticket in four. The
  // alternative, the stop kept (mutation t836-empty-tie-stop-kept, an edit of rule
  // [t836-empty-tie-beside-stop]), is killed by the pair native/controls/c9821 and c9822.
  rule [t836-empty-tie-beside-stop]: emptyAt(true, Cx, Sg, Stk, _, Ms:List, evStop(A:Answer))
    => emptyStopBy(anyRhsNothing(Ms) andThenBool anyWrittenSome(Cx, Sg, Stk, Ms), evStop(A))
  rule emptyStopBy(true, _) => evNoModelAt(SetItem(writtenFactsNoDen()))
  rule emptyStopBy(false, E) => E
  rule emptyAt(true, Cx, _, _, F:KoreSymbolId, Ms:List, vals(.List)) => emptyOneBy(allRhsNothing(Ms) andBool (writtenOne(cxFa(Cx), F) orBool attrOne(cxFa(Cx), F)))
    requires notBool emptyTotalAt(Cx, F)
  // Clause (c)'s shape where the one value is total{}() beside function{}() and no written sentence
  // (DEEPREVIEW K135, K28-03): kk:t465-total-with-function states exactly one value at every
  // argument, under every reading of kk:t397-functional-attribute-alone, whether or not functional{}()
  // is also written, and kk:t836-written-facts-no-denotation (6) leaves a no value beside that one
  // value to t465. The members of the least number state the application empty by their right
  // sides' form (an applying equation is a sentence, kk:t128-eq-rhs-bottom), so no model has it, and
  // the no model is t465's alone, as the hook path names it ([hooknv-total-unwritten]). Otherwise
  // the value stays empty, as below.
  rule [t465-empty-beside-total-function]: emptyAt(true, Cx, _, _, F:KoreSymbolId, Ms:List, vals(.List))
    => #if allRhsNothing(Ms) #then evNoModelAt(SetItem(totalWithFnEntry())) #else vals(.List) #fi
    requires emptyTotalAt(Cx, F)
  rule emptyTotalAt(Cx, F:KoreSymbolId) => notBool writtenOne(cxFa(Cx), F) andBool totalFunction(cxSy(Cx), cxAt(Cx), F)
  rule emptyAt(_, _, _, _, _, _, E) => E [owise]
  rule [t836-empty-tie-no-model]: emptyTieBy(true) => evNoModelAt(SetItem(writtenFactsNoDen()))
  rule emptyTieBy(false) => evNoModel
  rule [t836-empty-beside-written-one-value]: emptyOneBy(true) => evNoModelAt(SetItem(writtenFactsNoDen()))
  rule emptyOneBy(false) => vals(.List)
  rule rhsNothing(\bottom { _:KoreSort } ( )) => true
  // \and(\bottom, \top) in either order or nesting (ACREAD, conjNoTop)
  rule [acread-rhs-nothing]: rhsNothing(\and { S:KoreSort } ( Ps:KorePatterns )) => rhsNothing(oneConj(\and { S } ( Ps )))
    requires oneConjOk(\and { S } ( Ps ))
  rule rhsNothing(_) => false [owise]
  rule anyRhsNothing(.List) => false
  rule anyRhsNothing(ListItem(mem(_, Q:KorePattern)) Ms) => rhsNothing(Q) orBool anyRhsNothing(Ms)
  rule anyRhsNothing(_) => false [owise]
  rule allRhsNothing(.List) => true
  rule allRhsNothing(ListItem(mem(_, Q:KorePattern)) Ms) => rhsNothing(Q) andBool allRhsNothing(Ms)
  rule allRhsNothing(_) => false [owise]
  rule anyWrittenSome(_, _, _, .List) => false
  rule anyWrittenSome(Cx, Sg, Stk, ListItem(mem(Th, Q:KorePattern)) Ms)
    => writtenSomeVal(cxFa(Cx), oneOf(Cx, memberVal(Cx, Sg, Stk, Th, Q))) orElseBool anyWrittenSome(Cx, Sg, Stk, Ms)
  rule anyWrittenSome(_, _, _, _) => false [owise]
  rule writtenSomeVal(Fa, vals(ListItem(V:KorePattern))) => writtenSome(Fa, V)
  rule writtenSomeVal(_, _) => false [owise]
  rule writtenSome(Fa, `kore'App`(G:KoreSymbolId, .KoreSorts, Ps:KorePatterns)) => writtenOne(Fa, G) andBool writtenSomeAll(Fa, Ps)
  rule writtenSome(_, _) => false [owise]
  rule writtenSomeAll(_, .KorePatterns) => true
  rule writtenSomeAll(Fa, `kore'Patterns`(P:KorePattern, Ps:KorePatterns)) => writtenSome(Fa, P) andBool writtenSomeAll(Fa, Ps)
  rule writtenOne(facts(Fu, _, _, _, _), F:KoreSymbolId) => F in Fu
  // Clause (c) where the application's one value rests on functional{}() alone (SINGLESB2, k-rust-a8's
  // ruling (4) of 2026-12-02: basis (d)): under kk:t397-functional-attribute-alone's decided default
  // functional-axiom the attribute states exactly one value at every argument, as the written
  // sentence does (rule [t397-functional-attribute-meaning]), and the members of the least number
  // state the application empty by their right sides' form: no set is both, and the no model is
  // t836 (c)'s, named, the reading recorded in the end's defaults and its strict end open on t397.
  // Only clause (c) reads it (emptyOneBy); clause (a')'s writtenSome reads written sentences alone.
  // The alternative (mutation t836-empty-beside-functional-one-value-unnamed): false here, the
  // empty value kept (vals(.List)) where only the attribute states the one value.
  rule [t836-empty-beside-functional-attribute]: attrOne(facts(_, _, _, At, _), F:KoreSymbolId) => symHas(At, F, #token("functional", "KoreId"))
  // A tie of apart values (NOMODELSET, k-rust-a8's ruling of 2026-12-01 at c129's class at 50):
  // kk:t836-written-facts-no-denotation [ruling], clause (a): "two equations of one priority that
  // both apply at an argument and state two values the text makes apart" leave the application no
  // denotation, and the text has no model there; the end names t836, the entry that states the no
  // model, not kk:t12-eq-priority-owise, which gives the order the tie is read in. Where the
  // members of the least number are two or more (a non-executable member among them: tieMembersRead,
  // below), each member states exactly
  // one element (eachOneElement: a member's own right side of two values is t836's (b) form, which
  // kore.k does not name yet; one of none is its (a') form, named by emptyAt, above, where the empty
  // value is the right side's form and the other's element is written), and oneOf gives evNoModel (the elements apart,  // twoValues), the no model is t836's: evNoModelAt(SetItem(kk:t836-written-facts-no-denotation)).
  // It reads the result of the owise tie below, so a tie of owise equations alone is t210's
  // (owiseTie names it first, and the result is then no value set); every other tie keeps its
  // value, and oneOf reads it after the walk as before. Where every apart pair is apart by
  // kk:t396-ctor-attribute-alone's facts alone, t396 is named beside t836 (rule
  // [t836-apart-convention-named], below; EVAL-J-1).
  // A non-executable member (NOMODELSET2, k-rust-a8's ruling of 2026-12-01, late batch: "an apart tie
  // with a non-executable member: an axiom => still nomodel(t836)"; control
  // native/controls/c4180-nomodelset2-t836-tie-nonexec-axiom). non-executable{}() is an attribute
  // about a backend's use and no sentence gives it meaning in the theory (kk:t214-eq-nonexec-owise's
  // registry reason; kore-syntax.md:223-228), so an equation axiom that carries it is a sentence of
  // the theory as written, and a member of the tie at its number as any other. kk:t214's point bears
  // only on whether an owise equation's premise waits on a non-executable one. Under its decided
  // in-order (nonExecInOrder) a non-executable equation restricts and is restricted by its number
  // as any other (t12 [ruling.kore]), so two members that both apply at one number are a tie under
  // that reading; under outside-order (ordered(false, ..)) the walk holds no non-executable
  // equation at all. So no tie this rule reads is formed by t214's other reading. (Before NOMODELSET2 the guard noneNonExec kept every
  // tie with a non-executable equation at its number out of this rule, and the tie's evNoModel
  // answered the interim unsupported:eq-no-model.) A simplification axiom is a claim (kk:t217-simp-ens) and
  // never an equation axiom, so it is no member and makes no tie (c4181). The alternative, a
  // non-executable equation read as no sentence of the theory, is t836-tie-nonexec-not-axiom-taken
  // (an edit of walkAt's judgeLevel, which then judges execOnly's members alone), killed by value at
  // c4180 ({b} against nomodel({kk:t836-written-facts-no-denotation})). kk:t836's [ruling] "Narrowed"
  // paragraph still says neither member is non-executable (reported to e5, RULINGS2).
  rule apartTie(true, Cx, Sg, Stk, Ms:List, vals(L:List)) => apartTieBy(eachOneElement(Cx, Sg, Stk, Ms), oneOf(Cx, vals(L)), vals(L), cxFa(Cx))
    requires size(L:List) >=Int 2
  rule apartTie(_, _, _, _, _, E) => E [owise]
  rule [t836-apart-tie-no-model]: apartTieBy(true, evNoModel, vals(L:List), Fa) => evNoModelAt(SetItem(writtenFactsNoDen()) |Set levelIds(tieLevel(Fa, oneElemTerms(Fa, L))))
  rule apartTieBy(_, _, E, _) => E [owise]
  // The entry beside t836 where the apartness the no model uses is a convention's (review r19 blind
  // round 3, EVAL-J-1). kk:t836-written-facts-no-denotation's statement names beside itself "an entry
  // whose convention or reading supplies an apartness ... that the no model uses, as
  // kk:t396-ctor-attribute-alone (its no confusion)", in the end where every reading of the entry states
  // that fact (its naming line; KCore with k-rust-a8, 2026-12-05), and t396 (4) states under every
  // reading that two constructors whose terms no sentence equates are apart. An end's ids are the union
  // over the inclusion-minimal reading sets of the routes to it (KCore's RANK rule, c5300's argument):
  // where some pair the no model may use is apart with no convention, that route needs no reading and
  // t396 is not named; where every such pair is apart by t396's facts alone, every route needs it and
  // it is named. The level of a pair is lawApart's (section 7's law variants read it so, lawIds): 1 apart
  // by written facts (an apart sentence, a one-way sentence), 2 by t396's decided default
  // (ctorApartAt, ctorOneWayAt). A pair apart by a fact lawApart does not read (a literal's, an
  // overload's) is taken as needing no convention (factLevel); a pair lawApart reads as apart only
  // through such a fact at an argument under t396's one way is then not named t396, the gap lawIds has too.
  // At a tie (rule [t836-apart-tie-no-model]) the pairs are the one-element terms' pairs that match
  // finds apart (anyApart's); at an equality against the equations' value (eqlsMeet's no model, and
  // rule [t836-equality-against-equations] on the running fold) the equations' value against each
  // equality value sameSets judges apart from it (setsLevel: one term each, else no convention:
  // an empty set against an element is apart by its form). The alternative, t836 alone at every such
  // no model, is mutation t836-apart-convention-unnamed; t396 named at every tie whatever the
  // apartness is t836-apart-convention-always-named.
  rule [t836-apart-convention-named]: levelIds(L:Int) => #if L ==Int 2 #then SetItem(ctorAlone()) #else .Set #fi
  rule tieLevel(_, .List) => 0
  rule tieLevel(Fa, ListItem(V:KorePattern) L) => lawMin(tieLevelWith(Fa, V, L), tieLevel(Fa, L))
  rule tieLevel(Fa, ListItem(_) L) => tieLevel(Fa, L) [owise]
  rule tieLevelWith(_, _, .List) => 0
  rule tieLevelWith(Fa, V:KorePattern, ListItem(W:KorePattern) L)
    => lawMin(#if match(Fa, V, W) ==K apart #then factLevel(lawApart(Fa, V, W)) #else 0 #fi, tieLevelWith(Fa, V, L))
  rule tieLevelWith(Fa, V:KorePattern, ListItem(_) L) => tieLevelWith(Fa, V, L) [owise]
  rule factLevel(0) => 1
  rule factLevel(N:Int) => N [owise]
  rule eqlsLevel(_, _, .List) => 0
  rule eqlsLevel(Cx, R, ListItem(U:EvRes) L)
    => lawMin(#if sameSets(cxFa(Cx), R, U) ==K jFails #then setsLevel(cxFa(Cx), R, U) #else 0 #fi, eqlsLevel(Cx, R, L))
  rule eqlsLevel(Cx, R, ListItem(_) L) => eqlsLevel(Cx, R, L) [owise]
  rule setsLevel(Fa, vals(ListItem(V:KorePattern)), vals(ListItem(W:KorePattern))) => factLevel(lawApart(Fa, V, W))
  rule setsLevel(_, _, _) => 1 [owise]
  rule [t836-tie-nonexec-axiom]: tieMembersRead(_) => true
  // An owise tie that disagrees (NOMODELSET, for k-rust-a8's ruling of 2026-12-01 at c129):
  // kk:t210-eq-several-owise [ruling] (settled): "Two [owise] equations that both apply at an
  // argument state both their right sides there, so a text whose [owise] equations disagree where
  // both apply has no model there." Where every equation of f at the number is marked owise{}()
  // and nothing else (allOwiseOnly: owise's 200, no priority attribute; a written priority 200
  // beside an owise is kk:t248-owise-beside-prio200's form, not this one), two or more members
  // apply, each states exactly one element (eachOneElement: no member's own right side is two
  // values, kk:t244-eq-many-valued-no-functional's form, or none, kk:t128-eq-rhs-bottom's), and
  // those elements are apart (oneOf gives evNoModel, as at any tie of apart values: twoValues),
  // the no model is t210's: evNoModelAt(SetItem(kk:t210-eq-several-owise)). Every other tie keeps
  // its value, and oneOf reads it after the walk as before; so does this one where its values
  // agree or oneOf gives anything but evNoModel (a missing fact's answer), so no other answer moves.
  // The same tie is also kk:t836-written-facts-no-denotation's clause (a) (SINGLESB3, k-rust-a8's
  // ruling of 2026-12-02, superseding its ruling of 2026-12-01 that named t210 alone at c129's class
  // above 50): owise{}() gives each member the one number 200 (kk:t12-eq-priority-owise), so two
  // owise equations that both apply are "two equations of one priority that both apply at an
  // argument and state two values the text makes apart", and t836 (a) counts no mark but the
  // number. Both entries' statements deny the text a model there, so the id set is their union
  // (NOMODELSET; AUDIT13: every entry whose statement denies the model): {t210, t836}. The
  // apartness is oneOf's twoValues over the facts, as at [t836-apart-tie-no-model]; where it rests
  // on a decided default rather than a written or settled sentence, the end records that reading
  // (end.toml data; kore.k computes no strict answer). Control native/controls/c4466-singlesb3-
  // owise-tie-apart-union. The alternatives (MUTATIONS.toml): t210-owise-tie-named-t836 (t836
  // alone) and t210-owise-tie-drops-t836 (t210 alone, the 2026-12-01 reading).
  rule severalOwise() => "kk:t210-eq-several-owise"
  rule owiseTie(true, Cx, Sg, Stk, Ms:List, vals(L:List)) => owiseTieBy(eachOneElement(Cx, Sg, Stk, Ms), oneOf(Cx, vals(L)), vals(L))
    requires size(L:List) >=Int 2
  // An owise tie of an empty member and a member of a written element (SINGLESB2, k-rust-a8's ruling
  // (5) of 2026-12-02): emptyAt named it t836's clause (a') (rule [t836-empty-tie-no-model]: some
  // member's right side denotes nothing by its form, some member's a written one-value term, so not
  // every member is empty). Where every member at the number is owise{}() only, the same pair is two
  // [owise] equations that both apply and state two different sets, one empty and one with an
  // element: they disagree where both apply, which t210's statement says leaves the text no model.
  // Its words exclude no right side by form (eachOneElement's one element is kore.k's guard for the
  // apart-values case, not the entry's), so both entries' statements deny the model, and the set is
  // their union (NOMODELSET; AUDIT13). The alternative (mutation t210-owise-empty-tie-unnamed): the
  // rule removed, {t836} alone.
  rule [t210-owise-empty-tie-no-model]: owiseTie(true, _, _, _, Ms:List, evNoModelAt(Ids:Set)) => evNoModelAt(Ids |Set SetItem(severalOwise()))
    requires writtenFactsNoDen() in Ids andBool anyRhsNothing(Ms) andBool notBool allRhsNothing(Ms)
  rule owiseTie(_, _, _, _, _, E) => E [owise]
  rule [t210-owise-tie-no-model]: owiseTieBy(true, evNoModel, _) => evNoModelAt(SetItem(severalOwise()) SetItem(writtenFactsNoDen()))
  rule owiseTieBy(_, _, E) => E [owise]
  rule allOwiseOnly(.List) => true
  rule allOwiseOnly(ListItem(E:EqAx) L) => owiseOnly(E) andBool allOwiseOnly(L)
  rule allOwiseOnly(_) => false [owise]
  rule owiseOnly(eqn(_, _, _, _, _, As)) => marksOf(As, marks(nums(.Set, 0, noSpan), false)) ==K marks(nums(.Set, 0, noSpan), true)
  rule owiseOnly(_) => false [owise]
  rule eachOneElement(_, _, _, .List) => true
  rule eachOneElement(Cx, Sg, Stk, ListItem(mem(Th, Q:KorePattern)) Ms)
    => oneElement(oneOf(Cx, memberVal(Cx, Sg, Stk, Th, Q))) andThenBool eachOneElement(Cx, Sg, Stk, Ms)
  rule eachOneElement(_, _, _, _) => false [owise]
  rule oneElement(vals(ListItem(_:KorePattern))) => true
  rule oneElement(_) => false [owise]
  // The value the members of the least number state. A member applied, so the walk stops at its
  // number whatever its value, an empty one included: an equation whose ensures is false still
  // applies and blocks its larger siblings (kk:t15-eq-ensures (3)).
  rule levelValue(_, _, _, _, _, _, _, vals(.List)) => vals(.List)
  rule levelValue(_, _, _, _, _, _, _, E) => E [owise]
  rule levelDone(Cx, Sg, Stk, F:KoreSymbolId, Vs:KorePatterns, Es, N, lv(.List, jHolds)) => walk(Cx, Sg, Stk, F, Vs, Es, least(N))
  rule levelDone(_, _, _, _, _, _, _, _) => evStop(unsupported(ticketEqS1())) [owise]   // no Lv is built with jFails

  rule judgeLevel(_, _, _, _, .List, A) => A
  rule judgeLevel(Cx, Sg, Stk, Vs:KorePatterns, ListItem(E:EqAx) Es, A)
    => judgeLevel(Cx, Sg, Stk, Vs, Es, addLv(A, E, jdgEq(Cx, Sg, Stk, E, Vs)))
  rule addLv(lv(Ms, J), eqn(_, _, _, _, Q:KorePattern, _), eqHolds(Th)) => lv(Ms ListItem(mem(Th, Q)), J)
  rule addLv(A, _, eqFails) => A
  rule addLv(lv(Ms, J), _, eqStop(X)) => lv(Ms, jAnd(J, jStop(X)))

  // One equation at Vs: its argument patterns matched against Vs (each Ti a term of
  // constructor-like symbols and variables; a function symbol there is unsupported), then its
  // premise judged with the valuation matching gives. An argument apart from its pattern makes the
  // premise fail, whatever another argument answers; so does a variable matched twice at two apart
  // values where both bindings are one way, and where one is loose the conflict is the missing
  // fact's answer (twiceArgs, EQTWICE below). The matcher is the step's (section 4), with its
  // fact-based verdicts.
  // The valuation's looseness marks (EQONEWAY, below: loose) are read inside the premise only and
  // taken off the valuation the verdict carries (eqUnmark), so the right side is evaluated at the
  // valuation alone.
  rule jdgEq(Cx, Sg, Stk, eqn(_, _, Ts:KorePatterns, P:KorePattern, Q:KorePattern, _), Vs:KorePatterns)
    => topJd(topInAll(Ts) andBool notBool rhsNothing(Q),
         someJd(cxFa(Cx), droppedVars(varsOfAll(Ts, .List), freeVars(Q, .Set)),
           eqUnmark(patVars(P, varsOfAll(Ts, .List)), rhsOneJd(cxFa(Cx), droppedVars(freeVarList(Q, .Set), listSet(varsOfAll(Ts, .List))), wholePrem(Cx, Sg, Stk, Ts, P, Q,
             manyAcc(cxFa(Cx), varsOfAll(Ts, .List), P, Q, twiceArgs(cxFa(Cx), Ts, Vs, matchArgs(cxFa(Cx), Ts, Vs, acc(.Map, false, false, noWhy)))))))))
    requires eqArgsRead(Cx, Ts)
  // A function application in an equation's argument pattern (a8's FORCEDEQ ruling R1, owed-miss
  // ledger (15)): FNLHS's reading of a rewrite axiom's left side (kore-theory.k, "a function
  // application in a rewrite axiom's left side") at an equation's argument patterns, with its two
  // guards. A ground application f(Ts) of a head lhsFnHead reads (no sort parameters, function{}(),
  // no hook) whose one-value fact is given (oneValueWhy noWhy: written, by default, or derived,
  // kore-step.k "derived one-value facts") denotes one element in every model, so the pattern with
  // f(Ts) read as that element denotes the same instance set. The fact is FNLHS's by-facts reading
  // (lhsFnByFacts): no equation, equality or unread sentence applies f, so f(Ts) is the unnamed
  // value the matcher's silent verdicts assume (kore-hooks.k, dvMatch's application against a
  // literal: such an application stands in a pattern only where no sentence names its element);
  // FNLHS's by-value reading, which evaluates f(Ts) first, is not taken here. The matcher reads it as it reads an
  // unnamed value (kore-match.k: unnamedSym, sameHead, headsAt, [forcedeq-meet]): a match is an
  // inclusion in every model (the same term, or a pair the forced equalities' closure holds), a no
  // match a separation in every model (apartAt at a function head is a written sentence only), and
  // anything else is undecided and keeps its ticket. So eqArgsRead asks ctorTerms of the patterns
  // with each such application hidden (\top, read only for that test, as lhsHide's), and jdgEq
  // matches the patterns as written. With a variable under f, or no one-value fact, the application
  // is left and [one-ticket-arg] names it.
  // kk:t12-eq-priority-owise is unchanged: the reading changes which instances an argument pattern
  // denotes, not any equation's number or owise mark. At an owise sibling e2 of an equation e1 whose
  // argument pattern holds g(a), e2 is taken at a value V only where e1 gives eqFails at V, which is
  // the matcher's no match: V and e1's pattern are separated in every model, so e1 applies at V in
  // none, which is what e2's owise restriction asks; where the match is undecided the level stops
  // with its ticket, as at any other pattern.
  // The patterns as written are tried first, so an equation whose patterns ctorTerms reads (every one
  // before this reading) pays nothing more at each judgement.
  rule eqArgsRead(Cx, Ts:KorePatterns)
    => ctorTerms(cxSy(Cx), cxAt(Cx), Ts, true) orElseBool ctorTerms(cxSy(Cx), cxAt(Cx), eqArgHideAll(Cx, Ts), true)
  rule eqArgHideAll(_, .KorePatterns) => .KorePatterns
  rule eqArgHideAll(Cx, `kore'Patterns`(P:KorePattern, Ps:KorePatterns)) => `kore'Patterns`(eqArgHide(Cx, P), eqArgHideAll(Cx, Ps))
  rule eqArgHide(Cx, `kore'App`(F:KoreSymbolId, .KoreSorts, Ps:KorePatterns))
    => eqArgHideBy(eqArgFn(Cx, F) andBool freeVars(`kore'App`(F, .KoreSorts, Ps), .Set) ==K .Set
                   andBool ctorTerms(cxSy(Cx), cxAt(Cx), eqArgHideAll(Cx, Ps), true), Cx, F, Ps)
  rule [forcedeq-equation-argument-read]: eqArgHideBy(true, _, _, _) => \top { kitemSort() } ( )
  rule eqArgHideBy(false, Cx, F:KoreSymbolId, Ps:KorePatterns) => `kore'App`(F, .KoreSorts, eqArgHideAll(Cx, Ps))
  rule eqArgHide(Cx, \and { S:KoreSort } ( Ps:KorePatterns )) => \and { S } ( eqArgHideAll(Cx, Ps) )
  rule eqArgHide(_, P:KorePattern) => P [owise]
  rule eqArgFn(Cx, F:KoreSymbolId) => lhsFnHead(cxSy(Cx), cxAt(Cx), F) andBool lhsFnByFacts(Cx, F)
  // A variable the premise binds, read by the right side (lane MATCH). The premise's \in conjunct
  // X0 in T takes T's variable X to a pattern Th[X] (bindIns, merged), and matched says only that X0's
  // element is in T at some element x of Th[X]. The equation states f(V) = Q at each valuation where
  // the premise holds (kk:t11-eq-applies), X there one element (kk:t750-element-variable (2)), so f(V)
  // is Q at x, which one not said. Q at X = Th[X] is the union of Q over every element of Th[X]
  // (introduction-to-matching-logic.tex:704-715), which holds Q at x and, where Th[X] has two
  // elements, Q at the others too: f(V) = keep(x) is one element where keep(Th[X]) may be two
  // (controls/c9606). An argument variable differs: f at the argument value is the union over its
  // elements, each one a valuation of the variable, which manyAcc reads (ENDKIND3). So each variable
  // Q reads that no argument pattern binds is asked for one element by the facts (guardValsAt,
  // kore-match.k section 4: valuesIn), at each valuation where the premise holds; elsewhere the
  // verdict is the one-value fact's undecided answer, never Q's value. A variable Q reads that the
  // premise leaves unbound is not in Th and is not read here (tryWitness's, unboundOf's). Exactly
  // one, not a requires' at most one (guardMost): the values are the premise's bindings, which
  // premOneJd's note (below) shows are never of at most one element without one.
  rule rhsOneJd(Fa, Vs, eqHolds(Th)) => rhsOneBy(guardValsAt(Fa, Vs, Th), eqHolds(Th))
  rule rhsOneJd(Fa, Vs, eqAll(L)) => rhsOneBy(guardValsEach(Fa, Vs, L), eqAll(L))
  rule rhsOneJd(_, _, J) => J [owise]
  rule [eq-rhs-premise-value-one-element]: rhsOneBy(why(A:Answer), _) => eqStop(evStop(A))
  rule rhsOneBy(noWhy, J) => J
  // ENDKIND3 (Astra ENDKIND2-01, ENDKIND2-02): the equation states f(x) = Q at each element x, and at
  // an argument value V, f(V) is the union over V's elements. The matcher binds X to V whole. Where V
  // is one element (valuesIn: its heads' one-value facts) the instance is exact. Where it may hold
  // several, Q[V] is that union only where Q reads X once, under applications alone (appTerm), each
  // strict: d(X, X) at V = z() is d(z, z), which holds d(0, 1) beside the diagonal the equation states
  // (ENDKIND2-01), and a premise read at V judges V against itself, not each element (X = z() holds of
  // z() as a set where no element of z() is all of it, ENDKIND2-02). There the binding's missing fact
  // is the answer (its Why), never Q's value or the premise's verdict. A variable Q does not read is
  // someJd's (below).
  rule manyAcc(Fa, Xs, P:KorePattern, Q:KorePattern, acc(Th, false, false, noWhy)) => acc(Th, false, false, manyWhy(Fa, Th, Xs, P, Q))
  rule manyAcc(_, _, _, _, A) => A [owise]
  rule manyWhy(_, _, .List, _, _) => noWhy
  rule manyWhy(Fa, Th, ListItem(X:KorePattern) Xs, P:KorePattern, Q:KorePattern)
    => worse(manyOne(Fa, X, Th [ X ] orDefault noValuation(), P, Q), manyWhy(Fa, Th, Xs, P, Q))
  rule manyWhy(Fa, Th, ListItem(_) Xs, P:KorePattern, Q:KorePattern) => manyWhy(Fa, Th, Xs, P, Q) [owise]
  // R8A-08: only free occurrences read the argument binding (kk:t418 (3)).
  // Count occurrences only in an application term, where no binder can shadow X.
  rule manyOne(Fa, X:KorePattern, V:KorePattern, P:KorePattern, Q:KorePattern)
    => #if X in freeVars(P, .Set) orElseBool (X in freeVars(Q, .Set) andThenBool (notBool appTerm(Q, true) orElseBool occCount(X, Q) >=Int 2))
       #then valuesIn(Fa, V) #else noWhy #fi
  rule manyOne(_, _, _, _, _) => noWhy [owise]
  rule occCount(X:KorePattern, P:KorePattern) => #if X ==K P #then 1 #else occCountList(X, subPatterns(P)) #fi
  rule occCountList(_, .List) => 0
  rule occCountList(X:KorePattern, ListItem(P:KorePattern) L) => occCount(X, P) +Int occCountList(X, L)
  rule occCountList(X:KorePattern, ListItem(_) L) => occCountList(X, L) [owise]
  // An argument pattern holding \top (ENDKIND2, Astra NOMODEL-01 and NOMODEL-02). \top denotes the
  // whole carrier of its sort (kk:t124-rule-lhs-top (2)), and an application to a set is the union
  // of its applications at the set's elements (introduction-to-matching-logic.tex:704-715). So
  // \implies(P, \equals(f(\top), Q)) states that the union of f(x) over every x is Q's set, not that
  // f(x) is Q's set at each x: at one element V the matcher's verdict (\top holds every value, rule
  // [t124-lhs-top-match]) says that the sentence applies, which it does not state. The two readings
  // agree where Q denotes nothing by its own form (rhsNothing: the union is empty exactly where each
  // f(x) is), so the guard reads every other right side. A conjunction \and(P1, P2) is \top-free
  // where one operand is (topIn): it holds at most the elements of that operand, \and(t, \top) being
  // t. Where such an equation applies at V the answer is the connective's ticket, never its value
  // (topJd); where it fails at V (another argument apart) it states nothing of f(V) either way.
  // kk:t12-eq-priority-owise's restriction reads A_p at the written arguments, \in(T, T'), so an
  // equation with a \top argument beside a smaller sibling is restricted by the sibling's premise at
  // the whole carrier, not at V: that is read at the walk (topBelowBy, below).
  // The alternative, topJd's first argument false (the equation applied at each element), is kore.k
  // before ENDKIND2; no mutation is written. Measured: nomodel at native/controls/c7670 and {b} at c7674,
  // against the ticket.
  // An argument variable the right side does not read (ENDKIND2, Astra NOMODEL-03). The equation
  // states f(x) = Q at each element x of X's sort. At a value V of the argument, f(V) is the union of
  // f(x) over V's elements, so Q's set where V has an element and the empty set where it has none.
  // Where Q reads X (under applications) the instance Q[V] is empty with V, so the two agree; where Q
  // does not read X, they agree only where V has an element. So that existence is asked of V
  // (someIn, section 3: the head's one value, or total{}()'s at least one, and the arguments'), and
  // where no sentence states it the answer is its Why (someJd), the missing fact's, never Q's value.
  // The alternative, someJd's list empty, is kore.k before ENDKIND2; no mutation is written.
  // Measured: nomodel at native/controls/c7672 and {b} at c7676, against the ticket.
  rule [endkind2-eq-top-union]: topJd(true, eqHolds(_)) => eqStop(evStop(unsupported(ticketConnective())))
  rule topJd(true, eqAll(_)) => eqStop(evStop(unsupported(ticketConnective())))
  rule topJd(_, J) => J [owise]
  rule topIn(\top { _:KoreSort } ( )) => true
  rule topIn(`kore'App`(_:KoreSymbolId, _:KoreSorts, Ps:KorePatterns)) => topInAll(Ps)
  rule topIn(\and { _:KoreSort } ( `kore'Patterns`(P1:KorePattern, `kore'Patterns`(P2:KorePattern, .KorePatterns)) )) => topIn(P1) andBool topIn(P2)
  rule topIn(_) => false [owise]
  rule topInAll(.KorePatterns) => false
  rule topInAll(`kore'Patterns`(P:KorePattern, Ps:KorePatterns)) => topIn(P) orBool topInAll(Ps)
  rule droppedVars(.List, _) => .List
  rule droppedVars(ListItem(V:KorePattern) Vs, Fs) => #if V in Fs #then .List #else ListItem(V) #fi droppedVars(Vs, Fs)
  rule droppedVars(ListItem(_) Vs, Fs) => droppedVars(Vs, Fs) [owise]
  rule someJd(Fa, Xs, eqHolds(Th)) => someJdBy(boundSome(Fa, Th, Xs), eqHolds(Th))
  rule someJd(_, _, J) => J [owise]
  rule [endkind2-dropped-var-existence]: someJdBy(why(A:Answer), _) => eqStop(evStop(A))
  rule someJdBy(noWhy, J) => J
  rule boundSome(_, _, .List) => noWhy
  rule boundSome(Fa, Th, ListItem(X) Xs) => worse(boundSomeOf(Fa, Th [ X ] orDefault noWhy), boundSome(Fa, Th, Xs))
  rule boundSomeOf(Fa, T:KorePattern) => someIn(Fa, T)
  rule boundSomeOf(_, _) => noWhy [owise]
  rule eqUnmark(Vs:List, eqHolds(Th)) => eqHolds(unmarkLoose(Th, Vs))
  rule eqUnmark(_, J) => J [owise]
  // An argument pattern ctorTerms does not read: the construct the gate names in a rule's left side
  // (lhsGates, the walk of ctorTerm's forms), wherever it stands (k-rust-a8's ruling, 2026-11-30):
  // a function symbol unsupported:fn-lhs, a hooked one -HOOK-LHS, a \dv of no domain read -DV-LHS,
  // a sort-parametric one -PARAM, a connective -CONNECTIVE and a set variable -SETVAR (formTicket;
  // -SIDE before KDRENAME2). Before KDONETICKET, unsupported:eq-non-ground.
  rule [one-ticket-arg]: jdgEq(Cx, _, _, eqn(_, _, Ts:KorePatterns, _, _, _), _)
    => eqStop(evStop(unsupported(gateTicket(lhsGates(cxSy(Cx), cxAt(Cx), Ts)))))
    requires notBool eqArgsRead(Cx, Ts)
  rule jdgEq(_, _, _, _, _) => eqStop(evStop(unsupported(ticketEqS1()))) [owise]   // an EqAx other than eqn (hookEqFalse)
  rule argsJd(_, _, _, _, _, acc(_, B, C, _)) => eqFails requires B orBool C
  rule argsJd(_, _, _, _, _, acc(_, false, false, why(A:Answer))) => eqStop(evStop(A))
  // The premise is judged at the matching's valuation, each variable marked with the Why of its
  // binding below the argument patterns' symbols (markArgs, EQONEWAY below).
  rule argsJd(Cx, Sg, Stk, Ts:KorePatterns, P:KorePattern, acc(Th, false, false, noWhy)) => argsPrem(Cx, Sg, Stk, P, markArgs(cxFa(Cx), Th, Ts, varsOfAll(Ts, .List)))
  rule argsPrem(Cx, Sg, Stk, P:KorePattern, Th) => eqPremBy(Cx, Sg, Stk, Th, P, eqOf(conj(Cx, Sg, Stk, Th, conjOf(P))))
  // t11 and t750 (3). Retry an unbound variable only for a closed
  // result. Then the fact needed is existence of ONE valuation
  // satisfying the entire premise. manyAcc has already checked each
  // binding read by the premise.
  // The retry judges the premise at the valuation argsPrem judges it at: the match's, each variable
  // marked with the Why of its binding below the argument patterns' symbols (markArgs, EQONEWAY
  // below), whatever the patterns' form (lane RETRYPREM, owed-miss ledger (22): f(b) = a under
  // \not(\in(X0, a)), X0 in no argument pattern, controls/c10965). A witness's held
  // verdict is the premise's at that valuation, the match's bindings and the witness, in every
  // model, so the equation applies there (kk:t11-eq-applies: one valuation suffices), its
  // argument being in the patterns' set at the match's bindings whether or not another valuation
  // also matches; a loose binding changes nothing for a held verdict (EQONEWAY's "held: sound").
  // A failed verdict the retry's judgment gives (tryWitness's owise keeps it) is read at the
  // marked valuation, so a failure that reads a loose binding is that binding's undecided answer,
  // never "does not apply" (EQONEWAY's "failed: one model's verdict"). The retry's judgment is
  // its own, not argsPrem's: conj over sharedConjs(conjOf(P)) re-reads the premise, and can fail
  // where argsPrem answered the ticket (the pre-land review's probe fr4, a premise under a
  // one-disjunct \or), so a failure it gives is only as sound as conj's reading of that premise
  // (at fr4 it rests on a frame variable read fixed below a loose element). Before, the retry ran only where every argument pattern is a
  // variable (variableArgs), where markArgs marks nothing, and at the unmarked valuation; an
  // argument pattern with a symbol kept the ticket. The alternatives: the retry at the unmarked
  // valuation (mutation eq-premise-retry-unmarked-valuation, a failure at a loose binding taken as
  // definitive: {b} at controls/c10966), and the old guard restored (mutation
  // eq-premise-retry-variable-args-only: the ticket at controls/c10965, c10967 and c10969).
  rule wholePrem(Cx, Sg, Stk, Ts:KorePatterns, P:KorePattern, Q:KorePattern, A)
    => retryPrem(Cx, Sg, Stk, Ts, P, Q, A, argsJd(Cx, Sg, Stk, Ts, P, A))
  rule retryPrem(Cx, Sg, Stk, Ts:KorePatterns, P:KorePattern, Q:KorePattern, acc(Th, false, false, noWhy), eqStop(evStop(unsupported(U:String))))
    => retryMarked(Cx, Sg, Stk, P, markArgs(cxFa(Cx), Th, Ts, varsOfAll(Ts, .List)))
    requires U ==String ticketUnboundVar() andBool appTerm(Q, false)
  rule retryPrem(_, _, _, _, _, _, _, J) => J [owise]
  rule retryMarked(Cx, Sg, Stk, P:KorePattern, Th)
    => tryWitness(Cx, Sg, Stk, Th, P, unvaluedOf(Th, freeVarList(P, .Set)), eqOf(conj(Cx, Sg, Stk, Th, sharedConjs(conjOf(P)))))
  // t745. Union with bottom is identity. Only a single remaining
  // disjunct puts its conjuncts in the enclosing binding scope. Keep
  // genuine choices and negative or quantified subpatterns intact.
  rule sharedConjs(.List) => .List
  rule sharedConjs(ListItem(\or { S:KoreSort } ( Ps:KorePatterns )) Cs)
    => sharedDisj(\or { S } ( Ps ), dropBottoms(disjAll(Ps))) sharedConjs(Cs)
  rule sharedConjs(ListItem(P) Cs) => ListItem(P) sharedConjs(Cs) [owise]
  rule sharedDisj(_, ListItem(P:KorePattern)) => sharedConjs(conjOf(P))
  rule sharedDisj(P:KorePattern, _) => ListItem(P) [owise]
  // A counterexample to a negated membership can also be a witness
  // under a guard. Try declared singleton constants and unary images of
  // such constants of exactly the missing sort. The search proves only
  // success. No cover or exhaustiveness is assumed. The result is closed
  // so no witness is exported, and symbol enumeration order is immaterial.
  rule tryWitness(Cx, Sg, Stk, Th, P:KorePattern, ListItem(`kore'ElemVar`(X:KoreId, S:KoreSort)) Vs, eqStop(evStop(unsupported(U:String))))
    => #if hasWitness(Cx, Sg, Stk, Th, P, `kore'ElemVar`(X, S), witnessTerms(cxFa(Cx), symIds(cxAt(Cx)), S, true))
       #then eqHolds(Th) #else eqStop(evStop(unsupported(U))) #fi
    requires U ==String ticketUnboundVar() andBool listSet(Vs) <=Set SetItem(`kore'ElemVar`(X, S))
  rule tryWitness(_, _, _, _, _, _, J) => J [owise]
  rule hasWitness(Cx, Sg, Stk, Th, P:KorePattern, X:KorePattern, ListItem(V:KorePattern) Vs)
    => jdg(Cx, Sg, Stk, Th:Map [ X <- V ], P) ==K jHolds orElseBool hasWitness(Cx, Sg, Stk, Th, P, X, Vs)
  rule hasWitness(_, _, _, _, _, _, _) => false [owise]
  rule witnessTerms(facts(Fu, Di, In, At, Sy), ListItem(F:KoreSymbolId) Fs, S:KoreSort, B)
    => witnessHead(facts(Fu, Di, In, At, Sy), F, S, B, Sy:Map [ F ] orDefault F)
       witnessTerms(facts(Fu, Di, In, At, Sy), Fs, S, B)
  rule witnessTerms(Fa, ListItem(_) Fs, S:KoreSort, B) => witnessTerms(Fa, Fs, S, B) [owise]
  rule witnessTerms(_, .List, _, _) => .List
  rule witnessHead(facts(Fu, Di, In, At, Sy), F:KoreSymbolId, S:KoreSort, _, sym(.KoreSortVars, .KoreSorts, S, _))
    => ListItem(`kore'App`(F, .KoreSorts, .KorePatterns))
    requires symHas(At, F, #token("constructor", "KoreId")) andBool notBool fnAttr(At, F)
     andBool oneValueWhy(facts(Fu, Di, In, At, Sy), F) ==K noWhy
  rule witnessHead(facts(Fu, Di, In, At, Sy), F:KoreSymbolId, S:KoreSort, true, sym(.KoreSortVars, `kore'Sorts`(K:KoreSort, .KoreSorts), S, _))
    => witnessImages(F, witnessTerms(facts(Fu, Di, In, At, Sy), symIds(At), K, false))
    requires symHas(At, F, #token("constructor", "KoreId")) andBool notBool fnAttr(At, F)
     andBool oneValueWhy(facts(Fu, Di, In, At, Sy), F) ==K noWhy
  rule witnessHead(_, _, _, _, _) => .List [owise]
  rule witnessImages(F:KoreSymbolId, ListItem(V:KorePattern) Vs)
    => ListItem(`kore'App`(F, .KoreSorts, `kore'Patterns`(V, .KorePatterns))) witnessImages(F, Vs)
  rule witnessImages(_, _) => .List [owise]
  // Several valuations come only from a collection pattern, which ctorTerms does not read in an
  // equation's arguments (section 12, "matching a collection pattern"): none reaches here.
  rule argsJd(_, _, _, _, _, accs(_)) => eqStop(evStop(unsupported(ticketHookLhs())))
  // The premise's reader (rule [t423-eq-premise-split], section 5b). Where the premise's judgment
  // rests on an unnamed value (silentAnswer) and it is of eqPrem's form (its \in conjuncts matched
  // at Th2, \top's held, the rest equalities): under a state whose predicates hold every equality
  // instantiated (condPremAt at the end's sort), the premise holds at Th2; where they hold the
  // \not of their \and, it fails; else, under pEqProbe, where each equality on its own rests on an
  // unnamed value and is ground once instantiated, the premise is named (evCondOn) for the step to
  // split on; else the judgment stands.
  rule eqPremBy(Cx, Sg, Stk, Th, P:KorePattern, eqStop(evStop(A:Answer)))
    => eqPremAt(premOf(Cx, Sg, Stk, Th, premSplit(conjOf(P), .List, .List)), eqStop(evStop(A)))
    requires A ==K silentAnswer()
  rule eqPremBy(_, _, _, _, _, J) => J [owise]
  rule premSplit(.List, Is, Es) => premParts(Is, Es)
  rule premSplit(ListItem(\top { _:KoreSort } ( )) Cs, Is, Es) => premSplit(Cs, Is, Es)
  rule premSplit(ListItem(\in { S1:KoreSort , S2:KoreSort } ( A:KorePattern , B:KorePattern )) Cs, Is, Es)
    => premSplit(Cs, Is ListItem(\in { S1 , S2 } ( A , B )), Es)
  rule premSplit(ListItem(\equals { S1:KoreSort , S2:KoreSort } ( A:KorePattern , B:KorePattern )) Cs, Is, Es)
    => premSplit(Cs, Is, Es ListItem(\equals { S1 , S2 } ( A , B )))
  rule premSplit(_, _, _) => noPremParts [owise]
  rule premOf(Cx, Sg, Stk, Th, premParts(Is, Es)) => premCondOf(Cx, Sg, Stk, conj(Cx, Sg, Stk, Th, Is), Es) requires Es =/=K .List
  rule premOf(_, _, _, _, _) => premNone [owise]
  rule premCondOf(Cx, Sg, Stk, pj(Th2, jHolds), Es) => premCondAt(Cx, Sg, Stk, Th2, Es, condsOf(Sg))
  rule premCondOf(_, _, _, _, _) => premNone [owise]
  rule premCondAt(_, _, _, Th2, Es, conds(S:KoreSort, Ps, Ns, B:Answer)) => premKnown(eqHolds(Th2))
    requires premHoldsIn(conds(S, Ps, Ns, B), condPremAt(S, premReqs(Th2, Es)))
  rule premCondAt(_, _, _, Th2, Es, conds(S:KoreSort, Ps, Ns, B:Answer)) => premKnown(eqOf(pj(Th2, looseJd(looseIn(Th2, varsOfL(Es, .List)), jFails))))   // false at a loose binding: EQONEWAY
    requires notBool premHoldsIn(conds(S, Ps, Ns, B), condPremAt(S, premReqs(Th2, Es)))
     andBool premFailsIn(conds(S, Ps, Ns, B), S, condPremAt(S, premReqs(Th2, Es)))
  // A premise equality against a literal where the state's predicates equate its other side with
  // an apart literal (lane RESIDFIX): under a predicate \equals(A, L1), A denotes L1's one element,
  // so \equals(A, L2) holds only where L2 denotes that element too, and two literals dvMatch reads
  // apart are two elements (kk:t405-hook-attribute (D)). So the premise fails in every model of the
  // branch, and the equation does not apply there; the branch is not split on it again, which would
  // assume both literals at A (a branch with no model). A side is compared as a term (==K), each
  // literal's sort being the equality's own. The alternative, the premise left to the split
  // (mutation t423-premise-held-literal-apart-unread), splits on it under the predicate.
  rule [t423-premise-held-literal-apart]: premCondAt(Cx, _, _, Th2, Es, conds(S:KoreSort, Ps, Ns, B:Answer)) => premKnown(eqOf(pj(Th2, looseJd(looseIn(Th2, varsOfL(Es, .List)), jFails))))
    requires notBool premHoldsIn(conds(S, Ps, Ns, B), condPremAt(S, premReqs(Th2, Es)))
     andBool notBool premFailsIn(conds(S, Ps, Ns, B), S, condPremAt(S, premReqs(Th2, Es)))
     andBool premApartIn(cxFa(Cx), Ps, condPremAt(S, premReqs(Th2, Es)))
  rule premApartIn(Fa, Ps, ListItem(E:KorePattern) Es) => eqApartIn(Fa, Ps, E) orBool premApartIn(Fa, Ps, Es)
  rule premApartIn(_, _, _) => false [owise]
  rule eqApartIn(Fa, ListItem(P:KorePattern) Ps, E:KorePattern) => eqsApart(Fa, P, E) orBool eqApartIn(Fa, Ps, E)
  rule eqApartIn(_, _, _) => false [owise]
  rule eqsApart(Fa, \equals { S1:KoreSort , S:KoreSort } ( A:KorePattern , B:KorePattern ), \equals { S1 , S } ( C:KorePattern , D:KorePattern ))
    => (sameReadTerm(cxAtOf(Fa), A, C) andBool litsApart(Fa, B, D)) orBool (sameReadTerm(cxAtOf(Fa), B, D) andBool litsApart(Fa, A, C))
       orBool (sameReadTerm(cxAtOf(Fa), A, D) andBool litsApart(Fa, B, C)) orBool (sameReadTerm(cxAtOf(Fa), B, C) andBool litsApart(Fa, A, D))
  rule eqsApart(_, _, _) => false [owise]
  rule litsApart(Fa, \dv { S1:KoreSort } ( L1:KoreString ), \dv { S2:KoreSort } ( L2:KoreString )) => dvMatch(Fa, \dv { S1 } ( L1 ), \dv { S2 } ( L2 )) ==K apart
  rule litsApart(_, _, _) => false [owise]
  rule premCondAt(Cx, Sg, Stk, Th2, Es, _)
    => premProbe(((Sg [ pEqProbe ] orDefault false) ==K true andBool premGround(premReqs(Th2, Es))) andThenBool eachSilent(Cx, Sg, Stk, Th2, Es), Th2, Es) [owise]
  rule premProbe(true, Th2, Es) => premOpen(premReqs(Th2, Es))
  rule premProbe(false, _, _) => premNone
  rule eachSilent(_, _, _, _, .List) => true
  rule eachSilent(Cx, Sg, Stk, Th2, ListItem(E:KorePattern) Es)
    => jdg(Cx, Sg, Stk, Th2, E) ==K jStop(evStop(silentAnswer())) andThenBool eachSilent(Cx, Sg, Stk, Th2, Es)
  rule eachSilent(_, _, _, _, _) => false [owise]
  rule premReqs(_, .List) => .List
  rule premReqs(Th2, ListItem(E:KorePattern) Es) => ListItem(reqInst(Th2, E)) premReqs(Th2, Es)
  rule premReqs(Th2, ListItem(_) Es) => premReqs(Th2, Es) [owise]
  rule premGround(.List) => true
  rule premGround(ListItem(reqEq(_, P:KorePattern)) Ls) => freeVars(P, .Set) ==K .Set andBool premGround(Ls)
  rule premGround(_) => false [owise]
  rule eqPremAt(premKnown(J), _) => J
  rule eqPremAt(premOpen(Ls), _) => eqStop(evCondOn(Ls))
  rule eqPremAt(premNone, J) => J
  rule eqPremAt(_, J) => J [owise]
  rule eqOf(pj(Th, jHolds)) => eqHolds(Th)
  rule eqOf(pj(_, jFails)) => eqFails
  rule eqOf(pj(_, jStop(E))) => eqStop(E)
  // Several splits (pjs, N3S2): the equation applies at each split where its premise holds, each a
  // sentence about the same application (kk:t11-eq-applies), so the members are those splits'
  // valuations, as two equations of one level are two members (memberVals meets their values). A
  // split where it fails adds nothing; one with no verdict leaves the whole without one (eqStop,
  // the worse of the stops), since the equation may apply there too.
  rule eqOf(pjs(L)) => eqJoin(eqOfEach(L), .List)
  rule eqOfEach(.List) => .List
  rule eqOfEach(ListItem(P:PJ) L) => ListItem(eqOf(P)) eqOfEach(L)
  rule eqOfEach(_) => ListItem(eqStop(evStop(unsupported(ticketHookLhs())))) [owise]   // an item that is no PJ: none reaches it
  rule eqJoin(.List, .List) => eqFails
  rule eqJoin(.List, ListItem(Th:Map)) => eqHolds(Th)
  rule eqJoin(.List, Hs) => eqAll(Hs) requires size(Hs) >Int 1
  rule eqJoin(ListItem(eqFails) L, Hs) => eqJoin(L, Hs)
  rule eqJoin(ListItem(eqHolds(Th)) L, Hs) => eqJoin(L, Hs ListItem(Th))
  rule eqJoin(ListItem(eqAll(Ts)) L, Hs) => eqJoin(L, Hs Ts)
  rule eqJoin(ListItem(eqStop(X)) L, _) => eqJoinStop(L, X)
  rule eqJoin(_, _) => eqStop(evStop(unsupported(ticketHookLhs()))) [owise]   // an EqJd conj does not build: none reaches it
  rule eqJoinStop(.List, X) => eqStop(X)
  rule eqJoinStop(ListItem(eqStop(Y)) L, X) => eqJoinStop(L, worseEv(X, Y))
  rule eqJoinStop(ListItem(_) L, X) => eqJoinStop(L, X) [owise]
  rule unmarkEach(.List, _) => .List
  rule unmarkEach(ListItem(Th:Map) L, Vs) => ListItem(unmarkLoose(Th, Vs)) unmarkEach(L, Vs)
  rule unmarkEach(ListItem(_) L, Vs) => unmarkEach(L, Vs) [owise]
  rule memsOf(.List, _) => .List
  rule memsOf(ListItem(Th:Map) L, Q:KorePattern) => ListItem(mem(Th, Q)) memsOf(L, Q)
  rule memsOf(ListItem(_) L, Q:KorePattern) => memsOf(L, Q) [owise]
  rule eqUnmark(Vs:List, eqAll(L)) => eqAll(unmarkEach(L, Vs))
  rule addLv(lv(Ms, J), eqn(_, _, _, _, Q:KorePattern, _), eqAll(L)) => lv(Ms memsOf(L, Q), J)
  rule eqValue(Cx, Sg, Stk, eqn(_, _, _, _, Q:KorePattern, _), eqAll(L)) => memberVals(Cx, Sg, Stk, memsOf(L, Q))
  // As at eqHolds (section 7, P3CUT4): the members' equations and Q's written no-confusion are all
  // sentences of Th_R, so the value they give is entailed wherever the text has a model; no guard.
  rule writtenBy(eqAll(L), Cx, Sg, Stk, _:KoreSymbolId, _, E:EqAx, _)
    => oneOf(Cx, eqValue(Cx, Sg, Stk, E, eqAll(L)))

  // The value at Vs: the members' right-side values at their valuations, taken together (meetEv).
  // Each member is an axiom of its own, f(Vs) = Qi under its premise, and the axioms of a theory
  // conjoin: where the premises of members Qi and Qj hold at Vs, every model has f(Vs) denote Qi's
  // value set and Qj's, so the two sets are one set in it (k-rust-a8's ruling, KDROWS3). Two
  // empty sets are one; an empty set beside a term that denotes an element is no model, as
  // twoValues answers two apart elements (sameSets reads that term's existence, someIn); two
  // non-empty sets are put together and read once each by oneOf below, where the bound of
  // function{}() and the conjunction ask the same: one element, the same in both. Before KDROWS3
  // memberVals took the union, under which an empty member beside a valued one gave the valued
  // one's value.
  // A member whose right side is exactly an application being evaluated (Stk), as f(a) = f(a) or
  // the cycle f(a) = g(a), g(a) = f(a), applies (kk:t11-eq-applies) and restricts its siblings, as
  // every member does, but fixes no value: it states an equality of the application with one
  // whose value is the one sought. It adds nothing (evNoMember); where every member is such, no
  // value is named, and the point is the uncovered one (kk:t13-fn-no-equation,
  // kk:t14-total-no-equation: an application whose applying equations fix no value is the same
  // point, an unnamed value where its one-value fact is written). A re-entry under a context (f(a) = s(f(a))) or through a premise is
  // unsupported(unsupported:eq-cycle) (apply).
  // The terms, once each, are one element at most, by the bound function{}() carries
  // (kk:t244-eq-many-valued-no-functional [ruling.kore] (5)) (oneOf): two terms must each denote
  // one element (termsValuesWhy), and where they are apart the bound is broken and the theory has
  // no model there (kk:t248-owise-beside-prio200, kk:t210-eq-several-owise,
  // kk:t244-eq-many-valued-no-functional). Whether two terms are apart is read from the apart
  // facts, never from their spelling; a missing fact gives its answer, as matching does
  // (section 4).

  // some two of the terms each one element and apart. Whether a term denotes one element is asked
  // once per term (oneElemTerms), not once per pair: termsValuesWhy of a pair is worse of the two
  // terms' valuesIn, and worse is noWhy exactly where both are, so the pairs kept are the pairs the
  // per-pair test passed. The tests are joined by orElseBool: each operand is a total function's
  // Bool, so the value is the strict join's. Both are cost only (lane REP9: a class of N values at
  // one held head, section 7's heldClasses, reads every pair; asked per pair, the one-element test
  // made the class's meet quadratic, PollLimit at N = 32).
  rule anyApart(Fa, Vs) => apartPairs(Fa, oneElemTerms(Fa, Vs))
  rule oneElemTerms(_, .List) => .List
  rule oneElemTerms(Fa, ListItem(V:KorePattern) Vs) => #if valuesIn(Fa, V) ==K noWhy #then ListItem(V) #else .List #fi oneElemTerms(Fa, Vs)
  rule oneElemTerms(Fa, ListItem(_) Vs) => oneElemTerms(Fa, Vs) [owise]
  rule apartPairs(_, .List) => false
  rule apartPairs(Fa, ListItem(V:KorePattern) Vs) => apartWithAny(Fa, V, Vs) orElseBool apartPairs(Fa, Vs)
  rule apartPairs(Fa, ListItem(_) Vs) => apartPairs(Fa, Vs) [owise]
  rule apartWithAny(_, _, .List) => false
  rule apartWithAny(Fa, V:KorePattern, ListItem(W:KorePattern) Ws)
    => match(Fa, V, W) ==K apart orElseBool apartWithAny(Fa, V, Ws)
  rule apartWithAny(Fa, V:KorePattern, ListItem(_) Ws) => apartWithAny(Fa, V, Ws) [owise]
  rule twoValuesAll(_, why(A:Answer), _) => evStop(A)
  rule twoValuesAll(Fa, noWhy, Vs) => pairsEv(Fa, Vs)
  // every pair's twoValues, met by worseEv (no pair is apart here, so each is a stop)
  rule pairsEv(Fa, ListItem(V:KorePattern) ListItem(W:KorePattern)) => twoValues(noWhy, match(Fa, V, W))
  rule pairsEv(Fa, ListItem(V:KorePattern) Vs) => worseEv(pairsWith(Fa, V, Vs), pairsEv(Fa, Vs)) requires size(Vs) >=Int 2
  rule pairsEv(_, _) => evStop(unsupported(ticketEqS1())) [owise]   // fewer than two terms: not reached from onlyValue
  rule pairsWith(Fa, V:KorePattern, ListItem(W:KorePattern)) => twoValues(noWhy, match(Fa, V, W))
  rule pairsWith(Fa, V:KorePattern, ListItem(W:KorePattern) Ws) => worseEv(twoValues(noWhy, match(Fa, V, W)), pairsWith(Fa, V, Ws)) requires Ws =/=K .List
  rule pairsWith(_, _, _) => evStop(unsupported(ticketEqS1())) [owise]   // no term left: not reached
  rule memberVals(_, _, _, .List) => evNoMember
  rule memberVals(Cx, Sg, Stk, ListItem(mem(Th, Q:KorePattern)) Ms) => meetEv(Cx, memberVal(Cx, Sg, Stk, Th, Q), memberVals(Cx, Sg, Stk, Ms))
  // Two members' values together. evNoMember (a member that fixes no value) adds nothing; an
  // answer that is no value stands as in a union (unionEv), the operands' order changing nothing.
  rule meetEv(_, evNoMember, E) => E
  rule meetEv(_, E, evNoMember) => E requires E =/=K evNoMember
  rule meetEv(_, vals(.List), vals(.List)) => vals(.List)
  rule meetEv(_, vals(L1), vals(L2)) => vals(L1 L2) requires L1 =/=K .List andBool L2 =/=K .List
  rule meetEv(Cx, vals(.List), vals(ListItem(V:KorePattern))) => meetJd(sameSets(cxFa(Cx), vals(.List), vals(ListItem(V))))
  rule meetEv(Cx, vals(ListItem(V:KorePattern)), vals(.List)) => meetJd(sameSets(cxFa(Cx), vals(.List), vals(ListItem(V))))
  // The empty set against several values (two members met already, vals(L1 L2) above, or one
  // member's several, the disjuncts of an \or, unionEv): every term of the list denotes a subset of
  // a set that an applying member equates with f(Vs) (a met member's set is f(Vs) itself; a
  // disjunct's is part of its member's union), and the empty member makes f(Vs) empty, so the meet
  // holds exactly where each term is empty, and is no model where one is not (an empty set has no
  // subset with an element). So each is judged against the empty set alone and the verdicts met,
  // which is what the fold gives when the empty member is met first with one value and then with
  // the rest. A verdict jFails rests on someIn, which reads the decided defaults (t400's one value
  // among them), so this no model is the interim one (evNoModel); only clause (a')'s written-sentence
  // test names it t836 (emptyAt, rules [t836-empty-tie-no-model], [t836-empty-tie-beside-stop]).
  // Measured (r16/representative/r4b): \bottom, b and a in all six orders give t836's no model, and
  // this rule decides the answer of no corpus case but c9811 (its edit to the whole-list judgement,
  // and to a fixed ticket, move no other answer of FLOW or LEGACY-FLOW). Before, sameSets had no rule
  // for several values and answered unsupported:eq-non-ground, so the members' sentence order decided between that
  // ticket and the no model (r16 backlog R2C-03: f(a) = \bottom, b and a at one number, b and a
  // each one element; a8, 2026-12-14, "sentence order is a same-theory relation"): written \bottom
  // first, the empty value met the two values b a; written last, it met a alone (no model) and the
  // no model stood beside b. The alternative, the several values judged whole again (mutation
  // meet-empty-several-whole, an edit of rule [meet-empty-each-value]), is killed by
  // native/controls/c9811-three-equations-empty-first.
  rule [meet-empty-each-value]: meetEv(Cx, vals(.List), vals(ListItem(V:KorePattern) ListItem(W:KorePattern) L))
    => meetEv(Cx, meetJd(sameSets(cxFa(Cx), vals(.List), vals(ListItem(V)))), meetEv(Cx, vals(.List), vals(ListItem(W) L)))
  rule meetEv(Cx, vals(ListItem(V:KorePattern) ListItem(W:KorePattern) L), vals(.List))
    => meetEv(Cx, vals(.List), vals(ListItem(V) ListItem(W) L))
  rule meetEv(_, E1, E2) => worseEv(E1, E2)
    requires notBool isValue(E1) andBool notBool isValue(E2) andBool E1 =/=K evNoMember andBool E2 =/=K evNoMember
  rule meetEv(_, E1, E2) => E1 requires notBool isValue(E1) andBool isValue(E2) andBool E1 =/=K evNoMember
  rule meetEv(_, E1, E2) => E2 requires isValue(E1) andBool notBool isValue(E2) andBool E2 =/=K evNoMember
  // The empty set against the other member's: equal, the value is empty; apart, no model; not
  // told, the missing fact's answer.
  rule meetJd(jHolds) => vals(.List)
  rule meetJd(jFails) => evNoModel
  rule meetJd(jStop(E)) => E
  rule meetJd(_) => evStop(unsupported(ticketEqS1())) [owise]
  rule memberVal(Cx, Sg, Stk, Th, Q:KorePattern)
    => memberValAt(Cx, Sg, Stk, Th, Q, evArgsOf(Cx, Sg, Stk, Th, bareRhs(Q)))
  // The one value passed down a link (kk:t13-fn-no-equation [ruling.kore] :113; k-rust-a8, 2026-12-11,
  // DEEPREVIEW Q42 (b), K29-02). Where a one-value fact covers a member f(Vs) of t13's C (oneValueWhy),
  // every member linked to it has exactly one value: an equation of the least number that applies at a
  // member states its equality with the member its bare right side applies, so the linked members are
  // one set, and the covered one is one element. Linked here means along the walk, the members the
  // evaluation reaches through bare right sides:
  //   - walked: a member whose application is covered (its own fact, or a link mark) and whose bare
  //     right side applies a function symbol g at argument values Ws marks g(Ws) as linked
  //     (covLink, pushed on Stk beside the applications being evaluated; linkPush). Where g(Ws)'s own
  //     equations then fix no value (settledAt), g(Ws) is the linked member's one value no sentence
  //     names: the residual marked resUnnamed (residual, section 7; read as defined and as naming no
  //     value), never [t13-rest]'s residual of unknown definedness (rule [t13-link-walked-one-value]).
  //     Where g has its own one-value fact the point is t14's as before (unnamedValue).
  //   - the cut: a member whose bare right side applies a covered application already being evaluated
  //     (selfRef, a cycle back to it), at a member X(Vs) not covered and not marked, states X(Vs) equal
  //     to that covered application: X(Vs) is one element no sentence names, the residual marked
  //     resUnnamed (rule [t13-link-cut-one-value]). A cut at an uncovered target, or at a member that is
  //     covered or marked (its own settle decides), adds nothing as before (memberValBy).
  // Only a member's bare right side links (bareRhs: no context, an ensures of \top at most), never an
  // argument, a premise or a right side under a context, which t13 puts outside its point.
  // The limit (Q42 (b)): a link the walk does not go along, g(Ws) evaluated on its own beside a covered
  // symbol's equation whose bare right side applies g, is not found by matching the equations backwards;
  // [t13-rest] answers a ticket there instead of the residual (linkRest, below).
  rule topOf(_ ListItem(P:KorePattern)) => P
  rule topOf(_) => noApp [owise]
  rule appAt(`kore'App`(G:KoreSymbolId, .KoreSorts, _:KorePatterns), argVals(Ws)) => `kore'App`(G, .KoreSorts, Ws)
  rule appAt(_, _) => noApp [owise]
  rule linkCov(Cx, Stk, `kore'App`(F:KoreSymbolId, .KoreSorts, Vs:KorePatterns))
    => oneValueWhy(cxFa(Cx), F) ==K noWhy orBool covLink(`kore'App`(F, .KoreSorts, Vs)) in Stk
  rule linkCov(_, _, _) => false [owise]
  rule linkPush(Cx, Stk, `kore'App`(G:KoreSymbolId, .KoreSorts, _:KorePatterns), argVals(Ws))
    => Stk ListItem(covLink(`kore'App`(G, .KoreSorts, Ws)))
    requires fnSym(cxSy(Cx), cxAt(Cx), G) andBool linkCov(Cx, Stk, topOf(Stk))
  rule linkPush(_, Stk, _, _) => Stk [owise]
  rule memberValAt(Cx, Sg, Stk, Th, Q:KorePattern, A:EvArgs)
    => memberValCut(linkCov(Cx, Stk, appAt(bareRhs(Q), A)) andBool notBool linkCov(Cx, Stk, topOf(Stk)), Cx, Sg, Stk, Th, Q)
    requires selfRef(Cx, Stk, bareRhs(Q), A)
  rule memberValAt(Cx, Sg, Stk, Th, Q:KorePattern, A:EvArgs)
    => memberValOf(plainFnApp(Cx, Q), Cx, Sg, linkPush(Cx, Stk, bareRhs(Q), A), Th, Q, A)
    requires notBool selfRef(Cx, Stk, bareRhs(Q), A)
  // A right side that is itself an application g(P1, .., Pn) of a function symbol that is no hook
  // (plainFnApp: what ev's [t405-hook-anywhere] sends to evApp(fnKind, ..) with its arguments read by
  // evArgs) is valued by applying g to the arguments' values A that memberVal read already, for the
  // cycle test and the link (evArgsOf, selfRef, linkPush): evArgs is a function of the context, the
  // readings, the stack and the valuation, and A is its value at those of this member. ev would read
  // the same arguments again, under the stack linkPush gives, and that second reading, nested at each
  // level, made a recursion whose recursive call is under an application cost 2^n readings at depth n
  // (review r19 blind round 3, EVAL-T2-1: d(s(N)) = g(d(N))). The two stacks differ at most by the
  // mark covLink(g(Ws)), made from A = argVals(Ws) (linkPush): it states that g(Ws) is linked to the
  // covered member (kk:t13-fn-no-equation [ruling.kore] :113, the walk above), a fact that rests on
  // the arguments' values and adds none to them; it is read (settledAt, linkCov) where g(Ws) itself is
  // valued, which is the application below, under that stack as before. No frame moves: the bounded
  // search reads frameMark items alone (lastFrame), and each argument's frames are pushed once now
  // where they were pushed twice. A right side of any other form, a hook's application among them
  // (hookAt reads its arguments in its own way), or a ensures of \top beside it, is read by ev as
  // before.
  rule [member-args-once]: memberValOf(true, Cx, Sg, Stk, _, `kore'App`(G:KoreSymbolId, .KoreSorts, _:KorePatterns), A:EvArgs)
    => evApp(fnKind, Cx, Sg, Stk, G, A)
  rule memberValOf(_, Cx, Sg, Stk, Th, Q:KorePattern, _) => memberValBy(false, Cx, Sg, Stk, Th, Q) [owise]
  rule plainFnApp(Cx, `kore'App`(G:KoreSymbolId, .KoreSorts, _:KorePatterns))
    => notBool h1Sym(cxSy(Cx), cxAt(Cx), G) andBool symKind(cxSy(Cx), cxAt(Cx), G) ==K fnKind
  rule plainFnApp(_, _) => false [owise]
  rule memberValCut(false, Cx, Sg, Stk, Th, Q:KorePattern) => memberValBy(true, Cx, Sg, Stk, Th, Q)
  rule [t13-link-cut-one-value]: memberValCut(true, _, _, Stk, _, _) => cutLinked(topOf(Stk))
  rule cutLinked(`kore'App`(X:KoreSymbolId, .KoreSorts, Vs:KorePatterns)) => residual(X, Vs, resUnnamed)
  rule cutLinked(_) => evStop(unsupported(ticketUnbuilt())) [owise]   // the top of Stk is an application wherever a member is valued: no run reaches it
  // Dispatch by rule, not #if: a branch holding the context is never left for a backend to skip.
  rule memberValBy(true, _, _, _, _, _) => evNoMember
  rule memberValBy(false, Cx, Sg, Stk, Th, Q:KorePattern) => ev(Cx, Sg, Stk, Th, Q)
  // The right side without an ensures of \top, and whether it is exactly an application of a
  // function symbol whose arguments' values make an application on the stack.
  rule [acread-bare-rhs]: bareRhs(P:KorePattern) => topless(P)   // ACREAD: a \top in either order or nesting
  rule evArgsOf(Cx, Sg, Stk, Th, `kore'App`(G:KoreSymbolId, .KoreSorts, Ps:KorePatterns)) => evArgs(Cx, Sg, Stk, Th, Ps)
    requires fnSym(cxSy(Cx), cxAt(Cx), G)
  rule evArgsOf(_, _, _, _, _) => argNone [owise]
  rule selfRef(_, Stk, `kore'App`(G:KoreSymbolId, .KoreSorts, _:KorePatterns), argVals(Ws)) => `kore'App`(G, .KoreSorts, Ws) in Stk
  rule selfRef(_, _, _, _) => false [owise]
  rule onlyValue(_, .List) => vals(.List)
  rule onlyValue(_, ListItem(V:KorePattern)) => vals(ListItem(V))
  // Two terms or more (READORD). The bound of function{}() is broken, and the theory has no model
  // there, exactly where some two of the terms each denote one element and are apart (anyApart):
  // each term's element is in f(Vs)'s set (the terms are what the members, or the disjuncts of one
  // right side, put in it), and a set holding two apart elements has more than one. That is a property
  // of the set of terms, so every pair is read, not the first two written. Where no pair is shown
  // apart, a term without its one value gives its answer over all the terms (termsValuesWhy, the
  // worst by its order), and else each pair's answer (twoValues) is met by worseEv over every
  // pair. Before, only the first two distinct terms were read, so reordering a disjunction (or the
  // members) changed the answer.
  rule onlyValue(Cx, ListItem(V1:KorePattern) ListItem(V2:KorePattern) Vs)
    => #if anyApart(cxFa(Cx), ListItem(V1) ListItem(V2) Vs) #then evNoModel
       #else twoValuesAll(cxFa(Cx), termsValuesWhy(cxFa(Cx), ListItem(V1) ListItem(V2) Vs), ListItem(V1) ListItem(V2) Vs) #fi
  rule twoValues(why(A:Answer), _) => evStop(A)
  rule twoValues(noWhy, apart) => evNoModel
  rule twoValues(noWhy, undecided(A:Answer)) => evStop(A)
  // A match beyond read equality need not identify the two whole denotations.
  rule twoValues(noWhy, matched(_)) => evStop(unsupported(ticketEqS1()))
  rule twoValues(noWhy, matchedAll(_)) => evStop(unsupported(ticketEqS1()))

  // Equation members form a union. Keep the first spelling of each value
  // before checking the function's bound, including at a tie (t11, t12).
  rule distinct(_, .List, Acc) => Acc
  rule distinct(At, ListItem(V:KorePattern) L, Acc)
    => distinct(At, L, #if readMember(At, V, Acc) #then Acc #else Acc ListItem(V) #fi)
  rule distinct(At, ListItem(V) L, Acc) => distinct(At, L, Acc ListItem(V)) [owise]
  rule readMember(_, _, .List) => false
  rule readMember(At, P:KorePattern, ListItem(Q) L) => sameBinding(At, P, Q) orElseBool readMember(At, P, L)

  // An application at which no equation states a value and no equality applies, in this order:
  //   - a sentence this definition does not read applies f (cxUnread): it may state something
  //     here, and open would claim that the readings alone decide the end, so unsupported
  //     (unsupported:eq-off-form; at a covered application the same, coveredBy above, since UNREADEQ);
  //   - f's one-value fact is written: a value exists and the text names none
  //     (kk:t14-total-no-equation). The value is the unnamed application itself (unnamedValue),
  //     which the run carries; a match that reads which element it is answers silentAnswer
  //     (section 4);
  //   - f carries functional{}() and oneValueWhy gives no one-value fact: the attribute adds nothing
  //     more here, and the tests below decide (rule [t397-functional-uncovered]). Under
  //     kk:t397-functional-attribute-alone's default functional-axiom, which kore.k computes
  //     (section 3, "the decided defaults"), oneValueWhy gives the fact wherever f carries the
  //     attribute, so the second test holds first and this rule is not reached; under the
  //     alternative stated-laws-only (mutation t397-stated-laws-only-taken) the attribute states
  //     nothing, and f is read as if it did not carry it;
  //   - f carries total{}() and no fact is written: f carries the function attribute too (fnAttr,
  //     every symbol uncovered is entered at being fnSym's), so it is kk:t465-total-with-function's
  //     case, settled: f(Vs) is exactly one element and no sentence names it (t465 [ruling], the
  //     pattern equation of a total function). So the value is the unnamed application, as at
  //     t14's silent point (rule [t465-total-with-function]; KK-EQ-TOTAL-ATTR until T465). Since
  //     T465 oneValueWhy states that one value (rule [t465-total-function-one-value]), so the
  //     second test holds first and this rule is reached only where a mutation takes the fact
  //     away (t397-stated-laws-only-taken at a symbol carrying functional{}() too). fnSym excludes
  //     a hooked symbol, so a hook's result is never decided here: the hook readers decide it,
  //     reading the same one-value fact (rule [t465-bridge-attributes-signature]). The
  //     alternative (mutation t465-no-value-taken: no fact and no value) is the reading that
  //     total{}() beside function{}() adds nothing and f(Vs) denotes nothing;
  //   - otherwise f(Vs) denotes at most one element (function{}()), and whether none or which is
  //     kk:t13-fn-no-equation's point, which the registry decides (rule [t13-rest], below).
  // kk:t13-fn-no-equation's decided default (KDEFAULTS, KD-DECIDE4; k-rust-a8's ruling (A) of
  // 2026-11-27): parameter function-application-without-equation, default rest. No sentence closes
  // f's graph to its equations and none gives the application a value, so in each interpretation
  // f(Vs) is none or one element, as that interpretation gives, and the text holds only what holds
  // under every choice. Rest computes nothing there (k-rust-a8, KDROWS3): the application stays
  // unevaluated, a residual of unknown definedness (residual, beside unnamedValue), which denotes in each
  // model exactly the value that model gives. Where the run inspects it (a left side matched
  // against it), the end is conditioned on a term fact, and the answer there is silentAnswer's
  // (unnamedApart, section 4) until kore.k's end writer writes the conditioned normal form
  // (../SCHEMA.md 2.3). Computed in every run, the strict run included; no hypothesis of t13 is
  // read. The alternatives are edits of the rule: closure-none (no value, t13-closure-none-taken)
  // and any-member (the one unnamed element, t13-any-member-taken).
  rule uncovered(Cx, F:KoreSymbolId, Vs:KorePatterns)
    => linkRest(Cx, F, uncoveredBy(F, Vs, cxUnread(Cx, F), oneValueWhy(cxFa(Cx), F) ==K noWhy,
                   symHas(cxAt(Cx), F, #token("functional", "KoreId")), symHas(cxAt(Cx), F, #token("total", "KoreId"))))
  // [t13-rest]'s residual of unknown definedness where a link the walk did not go along may cover f
  // (k-rust-a8, 2026-12-11, DEEPREVIEW Q42 (b), K29-02): f is reached from a symbol whose one-value fact
  // is written (oneValueWhy) through the heads of its equations' bare right sides (the symbol-level
  // test the ruling names, no matching; taken transitively, since a member linked to a covered one
  // covers the members linked to it), so f's application may be a member of t13's C linked to a covered
  // one, which has exactly one value, and the residual of unknown definedness would be a wrong end. It
  // answers the ticket unsupported:eq-link instead, giving up a plain final the residual got right (Q42's
  // price). A walked link never reaches here (settledAt above). Only the equations' bare right sides
  // are read: a covered symbol's written \equals that is no equation axiom is not (a limit).

  // t13, covered members of C. At a singleton constant A the valuation
  // X := its element satisfies X in A. A sole equation with exactly
  // that premise, F(X) = G(X), equates the two value sets in every
  // model. Starting at a covered F therefore proves one value all
  // the way to the requested application. The symbol closure alone
  // never proves this. Read only normalized theory equations, with
  // no priority competitor, extra conjunct, ensures or change of
  // argument. All heads are monomorphic. Stop on revisiting a head,
  // since every edge preserves this same argument.
  rule linkRest(Cx, F:KoreSymbolId, evNeeds(pResid(`kore'App`(F, .KoreSorts,
          `kore'Patterns`(`kore'App`(A:KoreSymbolId, .KoreSorts, .KorePatterns), .KorePatterns))), ListItem(resUnknown)))
    => residual(F, `kore'Patterns`(`kore'App`(A, .KoreSorts, .KorePatterns), .KorePatterns), resUnnamed)
    requires linkReach(Cx, F) andBool ctorSym(cxSy(Cx), cxAt(Cx), A) andBool oneValueWhy(cxFa(Cx), A) ==K noWhy
      andBool linkRootsAt(Cx, F, A, symIds(cxAt(Cx))) [priority(40)]
  rule linkRootsAt(_, _, _, .List) => false
  rule linkRootsAt(Cx, F:KoreSymbolId, A:KoreSymbolId, ListItem(H:KoreSymbolId) L)
    => (fnSym(cxSy(Cx), cxAt(Cx), H) andBool oneValueWhy(cxFa(Cx), H) ==K noWhy
        andBool linkPathAt(Cx, F, A, cxEqs(Cx, H), SetItem(symString(H))))
       orBool linkRootsAt(Cx, F, A, L)
  rule linkRootsAt(_, _, _, _) => false [owise]
  rule linkPathAt(Cx, F:KoreSymbolId, A:KoreSymbolId,
         ListItem(eqn(_, _, `kore'Patterns`(`kore'ElemVar`(X:KoreId, S:KoreSort), .KorePatterns),
           \in { S , _:KoreSort } ( `kore'ElemVar`(X, S) , `kore'App`(A, .KoreSorts, .KorePatterns) ),
           `kore'App`(G:KoreSymbolId, .KoreSorts, `kore'Patterns`(`kore'ElemVar`(X, S), .KorePatterns)), _)), Seen)
    => F ==K G orBool linkPathAt(Cx, F, A, cxEqs(Cx, G), Seen SetItem(symString(G)))
    requires fnSym(cxSy(Cx), cxAt(Cx), G) andBool notBool symString(G) in Seen
  // EQORD round 2 (ledger (37)): the premise \in(A, X), the argument variable second. \in(P, Q) is
  // \ceil(\and(P, Q)) (kk:t746-definedness-equality-membership [ruling] (1)) and \and is
  // commutative, so the premise holds exactly where X's element is A's in either order, as the edge
  // asks, and the evaluation binds it so (bindIns, rule [premise-in-element-second]); a premise is
  // no equation axiom's conclusion of kk:t12's form, where alone a8's ruling of 2026-12-14
  // (corrected the same day) makes operand order positional. The rule is the one above with the
  // premise's operands commuted; the two match disjoint premises (an application first, or a
  // variable first). Before, the mirror was no edge and the answer unsupported:eq-link where its twin is
  // walked (native/controls/c6500-c11land-t13-unwalked-link-two-keys against
  // c11788-link-premise-variable-second). The alternative, the written order alone (mutation
  // link-premise-written-order), is kore.k before this rule.
  rule [link-premise-variable-second]: linkPathAt(Cx, F:KoreSymbolId, A:KoreSymbolId,
         ListItem(eqn(_, _, `kore'Patterns`(`kore'ElemVar`(X:KoreId, S:KoreSort), .KorePatterns),
           \in { S , _:KoreSort } ( `kore'App`(A, .KoreSorts, .KorePatterns) , `kore'ElemVar`(X, S) ),
           `kore'App`(G:KoreSymbolId, .KoreSorts, `kore'Patterns`(`kore'ElemVar`(X, S), .KorePatterns)), _)), Seen)
    => F ==K G orBool linkPathAt(Cx, F, A, cxEqs(Cx, G), Seen SetItem(symString(G)))
    requires fnSym(cxSy(Cx), cxAt(Cx), G) andBool notBool symString(G) in Seen
  rule linkPathAt(_, _, _, _, _) => false [owise]
  rule linkRest(Cx, F:KoreSymbolId, evNeeds(pResid(P:KorePattern), ListItem(resUnknown)))
    => linkRestBy(linkReach(Cx, F), evNeeds(pResid(P), ListItem(resUnknown)))
  rule linkRest(_, _, E) => E [owise]
  rule [t13-link-unwalked-ticket]: linkRestBy(true, _) => evStop(unsupported(ticketLinkUnwalked()))
  rule linkRestBy(false, E) => E
  // The closure reads the definition alone, never the arguments or the stack, so it is computed once
  // per run and held as ectx's last argument (linkCx, C11FIX); linkReach tests membership. The held set
  // is the closure computed at the call, since the closure reads only E (cxEqs and its keys), Sy and At
  // (fnSym, oneValueWhy's guards) and Fu only as S in Fu for a symbol S (oneValueStated). linkCx
  // computes it of the context groundChecked hands modelOf (after convCtx, freePremCx, cplCx and
  // stepTermsCx, whose stepTermsKey entry of At is no symbol id, so fnSym and the guards read the same
  // At; keptCx, applied after it, adds keptMemoKey's entry, no symbol id either, and ccCx drops it),
  // and the only Ctx rules applied to that context afterwards are cxUnderBy, which adds to Fu
  // meetIs items and meetsHeld (no symbol, so no S in Fu changes), and ccCx, which changes the
  // sentences (Us) only; no rule changes E, Sy or At after it. Every other context holds .Set:
  // rmFactsCx's has no equation axioms, so its closure is empty, and ctxOf's one use is under linkCx.
  // The roots are visited as keysAmong(symIds(At), E), every key of E once (KEYSORDER2), never through
  // keys_list(E): the order of a map's keys_list at two keys or more is kk:t451's open point, which the
  // backend leaves unevaluated, so the closure stayed an unevaluated term (C11WHICH: seen at
  // c11-fn-no-equation's first linkRest call; the case ran to its poll bound).
  // The closure is the same set whatever order its roots are visited in.
  // keysAmong(symIds(At), E) holds every key of E (C11LAND), so no root is missed and the closure is
  // not narrower than the one over all of E's keys (a narrower one would miss the ticket where a link
  // stands). E's keys are among eqsOf's (ctxBy): plKeep, hbKeep, ccKeep, hlKeep and keqKeep each set
  // or remove the entry of a key they visit, and add none. eqsOf keys an equation axiom by the head F
  // of its \equals's first operand, an application in an axiom of the scope; validity's
  // kk:t417-undeclared-use, decided before any step, requires a symbol or alias declaration of F in
  // that scope (an alias's own right side is checked in its module's scope, which $MODULE's holds), and
  // symIdsOf lists every symbol, hooked-symbol and alias name the scope's sentences declare. That List
  // is the one withSymOrder keeps under symOrderKey at the read, and no other rule writes that key (the
  // later writes of At, cplCx's, stepTermsCx's, the verdict's and theoryHeld's, are to other keys), so
  // cxAt(Cx) here holds it. A symbol in symIds(At) that is no key of E is skipped, and as a root it
  // would add nothing: its equations, cxEqs, are .List.
  // The closure is held as the names of its symbols, Strings (symString, C11MAP), and linkReach asks
  // whether symString(F) is one of them. The answer is the one F in C gave for the closure C of
  // symbols: the closure is a set of names, and both it and linkClose's guard pair (G in Sn, notBool
  // G in Sn) read membership as identity of names, two symbol ids being one element exactly when they
  // are one token. symString is one-to-one on symbol names (token2string gives a token's text; a
  // KoreId has no backslash and a KoreSlashId begins with one, as roleLeast's order reads), so
  // symString(F) = symString(G) exactly when F and G are one name. Hence each linkClose step
  // visits and adds the same symbols as before, the held set is the image of the old closure under
  // symString, and symString(F) is in it exactly when F was in the old one. (Why a String: a symbol id
  // is a token of a hookless sort, whose apartness from another token the backend reads pair by pair,
  // so a membership test that fails compares F with every member; two Strings are apart by their
  // texts, and a failing test is a search.)
  rule linkCx(ectx(Fa, E, Q, U, Us, _))
    => linkCxBy(ectx(Fa, E, Q, U, Us, .Set), linkClose(ectx(Fa, E, Q, U, Us, .Set), linkRoots(ectx(Fa, E, Q, U, Us, .Set), keysAmong(symIds(cxAt(ectx(Fa, E, Q, U, Us, .Set))), E)), .Set))
  rule linkCxBy(ectx(Fa, E, Q, U, Us, _), L:Set) => ectx(Fa, E, Q, U, Us, L) requires size(L) >=Int 0
  rule linkCxBy(Cx, _) => Cx [owise]
  rule cxLinked(ectx(_, _, _, _, _, L)) => L
  rule linkReach(Cx, F:KoreSymbolId) => symString(F) in cxLinked(Cx)
  rule linkRoots(_, .List) => .List
  rule linkRoots(Cx, ListItem(S:KoreSymbolId) L)
    => #if fnSym(cxSy(Cx), cxAt(Cx), S) andBool oneValueWhy(cxFa(Cx), S) ==K noWhy #then bareHeads(Cx, cxEqs(Cx, S)) #else .List #fi linkRoots(Cx, L)
  rule linkRoots(Cx, ListItem(_) L) => linkRoots(Cx, L) [owise]
  rule linkClose(_, .List, Sn) => Sn
  rule linkClose(Cx, ListItem(G:KoreSymbolId) W, Sn) => linkClose(Cx, W, Sn) requires symString(G) in Sn
  rule linkClose(Cx, ListItem(G:KoreSymbolId) W, Sn) => linkClose(Cx, W bareHeads(Cx, cxEqs(Cx, G)), Sn SetItem(symString(G))) requires notBool symString(G) in Sn
  rule linkClose(Cx, ListItem(_) W, Sn) => linkClose(Cx, W, Sn) [owise]
  rule bareHeads(_, .List) => .List
  rule bareHeads(Cx, ListItem(eqn(_, _, _, _, Q:KorePattern, _)) L) => bareHeadOf(Cx, bareRhs(Q)) bareHeads(Cx, L)
  rule bareHeads(Cx, ListItem(_) L) => bareHeads(Cx, L) [owise]
  rule bareHeadOf(Cx, `kore'App`(G:KoreSymbolId, .KoreSorts, _:KorePatterns)) => ListItem(G) requires fnSym(cxSy(Cx), cxAt(Cx), G)
  rule bareHeadOf(_, _) => .List [owise]
  // Each test is made, and the first that holds decides (dispatch by rule, not #if).
  rule uncoveredBy(_, _, true, _, _, _) => evStop(unsupported(ticketOffForm()))
  rule uncoveredBy(F:KoreSymbolId, Vs:KorePatterns, false, true, _, _) => unnamedValue(F, Vs)
  rule [t397-functional-uncovered]: uncoveredBy(F:KoreSymbolId, Vs:KorePatterns, false, false, true, T:Bool)
    => uncoveredBy(F, Vs, false, false, false, T)
  rule [t465-total-with-function]: uncoveredBy(F:KoreSymbolId, Vs:KorePatterns, false, false, false, true) => unnamedValue(F, Vs)
  rule [t13-rest]: uncoveredBy(F:KoreSymbolId, Vs:KorePatterns, false, false, false, false) => residual(F, Vs, resUnknown)

  // ---- premises
  //
  // A premise is judged by evaluation, to jHolds (the full carrier), jFails (empty) or jStop(E),
  // no verdict. A function application inside it is evaluated as above. The connectives read:
  // \top, \bottom, \and, \or, \not, \implies; \equals, which holds iff its two sides' value sets
  // are equal (introduction-to-matching-logic.tex:880-885, quoted in kk:t11-eq-applies
  // [ruling.kore]), so two empty sets are equal, and \equals(e, true) with e empty fails: an
  // undefined requires means the equation does not apply (kk:c14-fn-undef-requires); \in(X, T),
  // X's value matched against T, which binds T's variables where it stands as a conjunct, and
  // otherwise holds iff the two sides share the one element; \ceil, which holds iff its operand's
  // set is not empty (tex:840-845); \floor of a predicate, which is the predicate; \exists x. B,
  // only where x is bound by an \in conjunct of B (the kompiled owise premise). \and and \or
  // commute (NORTH-STAR, canonical forms): a failing conjunct decides an \and and a holding
  // disjunct an \or, whatever the other operands answer; otherwise the worse no-value answer.

  // A no model met by one operand dominates the other's verdict (CTORPREM2, k-rust-a8's ruling
  // (3)(b) of 2026-12-02): it is a fact of the whole text, reached by evaluating sentences of the
  // theory at values that denote elements of every model (rule [t12-ctor-equation-no-model]'s
  // ground), so no model satisfies the text whatever the premise's value is, and a failing
  // conjunct or a holding disjunct beside it cannot give the text one. A ticket beside a failing
  // conjunct or a holding disjunct is dropped (false and anything is false, true or anything is
  // true): the construct's meaning decides only the operand it stands in, whose value is then
  // not needed. Before CTORPREM2 the no model was dropped too (mutations
  // ctorprem2-and-nomodel-dropped and ctorprem2-or-nomodel-dropped; native/controls/
  // c4342-ctorprem2-and-fails-beside-no-model and c4343-ctorprem2-or-holds-beside-no-model). Two
  // stops combine by worseEv, as before.
  rule jNoModel(jStop(E)) => isNoModelEnd(endOfEv(E))
  rule jNoModel(_) => false [owise]
  rule jAnd(jFails, J) => jFails requires notBool jNoModel(J)
  rule jAnd(J, jFails) => jFails requires J =/=K jFails andBool notBool jNoModel(J)
  rule [ctorprem2-and-fails-no-model-l]: jAnd(jFails, jStop(E)) => jStop(E) requires jNoModel(jStop(E))
  rule [ctorprem2-and-fails-no-model-r]: jAnd(jStop(E), jFails) => jStop(E) requires jNoModel(jStop(E))
  rule jAnd(jHolds, J) => J requires J =/=K jFails
  rule jAnd(jStop(E), jHolds) => jStop(E)
  rule jAnd(jStop(E1), jStop(E2)) => jStop(worseEv(E1, E2))
  rule jOr(jHolds, J) => jHolds requires notBool jNoModel(J)
  rule jOr(J, jHolds) => jHolds requires J =/=K jHolds andBool notBool jNoModel(J)
  rule [ctorprem2-or-holds-no-model-l]: jOr(jHolds, jStop(E)) => jStop(E) requires jNoModel(jStop(E))
  rule [ctorprem2-or-holds-no-model-r]: jOr(jStop(E), jHolds) => jStop(E) requires jNoModel(jStop(E))
  rule jOr(jFails, J) => J requires J =/=K jHolds
  rule jOr(jStop(E), jFails) => jStop(E)
  rule jOr(jStop(E1), jStop(E2)) => jStop(worseEv(E1, E2))
  rule jNot(jHolds) => jFails
  rule jNot(jFails) => jHolds
  rule jNot(jStop(E)) => jStop(E)

  // A conjunction, with its \in conjuncts binding: pj(Th, J), the valuation the \in conjuncts
  // extend Th to, and the verdict. Each \in(X, T) whose X is bound and whose T is a term of
  // constructor-like symbols and variables binds T's variables by matching T against X's value
  // (apart: it fails; a variable already bound at an apart value: it fails); every other conjunct
  // is judged after, at the valuation the bindings give.
  rule conjOf(\and { _:KoreSort } ( Ps:KorePatterns )) => conjAll(Ps)
  rule conjOf(P:KorePattern) => ListItem(P) [owise]
  rule conjAll(.KorePatterns) => .List
  rule conjAll(`kore'Patterns`(P:KorePattern, Ps:KorePatterns)) => conjOf(P) conjAll(Ps)

  // EQWIT (REV4-07, ZOOM-04): the binding pass is repeated over the conjuncts it left (bound) while
  // a pass binds a new variable (Th gains a key: a binding adds the variable and at most its loose
  // mark, and removes none). A conjunct is judged at the valuation every binding conjunct of the
  // conjunction gives, and \and is commutative (its operands' sets meet,
  // introduction-to-matching-logic.tex:732-736), so a conjunct that becomes a binding one once
  // another binds its variable (an \equals of an \exists-bound variable with one now valued, an \in
  // whose element variable is now valued) binds whatever its place in the list. Without the
  // repeat, X = Y, Y = Z bound Y then Z, and Y = Z, X = Y bound Y only and stopped at Z. Each pass
  // binds at least one more of the conjunction's finitely many variables or ends the repeat. Only
  // after the last pass are the scope's own exists-marks closed (wFreeze, section 4: Bs, the
  // binders exScope lists; none for a conjunction no \exists scopes, whose enclosing scope's marks
  // were closed before it is judged) and the conjuncts judged.

  // EQWIT2 (astra EQWIT-05): the repeat reads the pass's progress itself, Th changed, not Th's size: a
  // pass changes Th only by binding a variable it lacks (with at most that variable's loose mark) or
  // by taking a loose mark off (eqwit2-exact-fixes-loose, below), so the repeat still ends (each
  // pass binds one of the conjunction's finitely many variables or takes off one of its finitely
  // many marks).
  rule conj(Cx, Sg, Stk, Th, Cs) => conjIn(Cx, Sg, Stk, Th, Cs, .List)
  rule conjIn(Cx, Sg, Stk, Th, Cs, Bs) => conjRedo(Cx, Sg, Stk, Th, Cs, Bs, passes(Cx, Sg, Stk, Bs, Th, bindIns(Cx, Sg, Stk, Th, Cs, .List, jHolds)))
    requires notBool hasBook(Th)
  rule conjIn(Cx, Sg, Stk, Th, Cs, Bs) => conjIn(Cx, Sg, Stk, removeAll(Th, bookKeys()), Cs, Bs) [owise]   // a Th with the passes' keys (an enclosing conjunction's live Th): its own passes start without them
  rule bookKeys() => SetItem(refixed()) SetItem(touched()) SetItem(looseHeld()) SetItem(looseNow())
  rule hasBook(Th) => refixed() in_keys(Th) orBool touched() in_keys(Th) orBool looseHeld() in_keys(Th) orBool looseNow() in_keys(Th)
  rule bindIns(_, _, _, Th, .List, Rest, J) => bound(Th, Rest, J)
  rule [eqwit-bind-again]: passes(Cx, Sg, Stk, Bs, Th0, bound(Th, Rest, J)) => passes(Cx, Sg, Stk, Bs, Th, bindIns(Cx, Sg, Stk, Th, Rest, .List, J))
    requires Th =/=K Th0 andBool Rest =/=K .List
  // PREMBIND2 (review r17 prembind2-review r2, t5, t6, h4): a binding read from a loose entry is
  // made last. An \in(X, T) whose X carries a loose mark (bindBy and its mirror) is put off while
  // the passes bind anything else (looseHeldIn, [premise-loose-held]); once a pass binds nothing
  // more, the passes go on with every such binding made ([premise-loose-now], looseNow()). A
  // binding read from a loose entry is itself loose (varWhy, below: a loose element gives no
  // one-way variable), so it never fixes a variable; what fixes one (a one-way \in, an \equals with
  // a literal or a one-way variable) is read first, and a loose entry is replaced or fixed before
  // anything is derived from it. Read in the written order instead, a split of a loose map was a
  // split of the value a later one-way binding replaces (each split then compared the two maps and
  // the conjunction was bound again: the work grew with the splits), and a chain of loose bindings
  // fixed from its far end was bound again once per link. Sound and order-free as any binding order
  // is: a conjunct put off is in Rest, read by a later pass or judged after (judgeRest), as every
  // deferred conjunct is, and when made it binds what it binds in any order. Ends: a pass that puts
  // a binding off and binds nothing else ends the repeat or adds looseNow(), after which none is
  // put off. A binding derived from a loose entry that a later pass still fixes (the passes after
  // looseNow(), where a loose derivation first values a variable an \equals then fixes) is bound
  // again ([premise-rederive-after-fix], below).
  rule [premise-loose-now]: passes(Cx, Sg, Stk, Bs, Th0, bound(Th, Rest, J))
    => passes(Cx, Sg, Stk, Bs, Th, bindIns(Cx, Sg, Stk, removeAll(Th, SetItem(looseHeld())):Map [ looseNow() <- true ], Rest, .List, J))
    requires notBool (Th =/=K Th0 andBool Rest =/=K .List) andBool looseHeld() in_keys(Th)
  rule passes(Cx, Sg, Stk, Bs, Th0, bound(Th, Rest, J)) => judgeRest(Cx, Sg, Stk, Rest, pj(wFreeze(removeAll(Th, bookKeys()), Bs), J))
    requires notBool (Th =/=K Th0 andBool Rest =/=K .List) andBool notBool looseHeld() in_keys(Th) andBool notBool (refixed() in_keys(Th) andBool J =/=K jFails)
  // PREMBIND2 (ledger (36)): a binding derived from an entry that a later pass fixed. A loose mark
  // says the conjunction may hold at another value of the variable; no mark says every valuation at
  // which the conjunction holds takes the variable to its entry (EQONEWAY; merged's note, below).
  // A pass takes a mark off a bound variable V in three places: a one-way binding replaces a loose
  // one (rebound), \equals(V, d) with d a literal at V's value (fixLiteral), \equals(V, W) with W one
  // way at V's value (fixLoose). A conjunct consumed before that (an \in(V, s(W)) matched against
  // V's old entry, a witness copied from it) left its variables with the old entry's value and mark,
  // where read after it would have taken the fixed one: in one order of the conjuncts W is loose and
  // a failure reading it a stop, in another W is one way and the failure definitive (review r17
  // PREMBIND hand-back, probes dv1/dv2: a ticket against {two}; canonPat's order reads variable
  // names, and a renaming states one theory, DECISIONS PB2-02). So such a pass records V in Th
  // (refixed(), the set of variables whose mark was taken off; fixedOff), where an entry was derived
  // from V's loose one before (touched(), touchLoose: an \in matched against V's entry, an \in(V, B)
  // binding B, a witness copied from V). Where none was, the mark comes off with nothing read from
  // it: the conjuncts compared with V's old entry put their stops in the first run's verdict, which
  // the run again keeps (withFirst, below), and no entry is stale, so the run again could change
  // nothing (review r17 prembind2-review r2: t3 to t6 ran again for a mark no entry was derived from).
  // Once the passes end,
  // the conjunction is bound and judged again from its own start Th with each recorded variable bound
  // at its one-way entry (seedFixed); no conjunct is dropped, each is read again at that valuation,
  // and every binding derived from a recorded variable is derived again from its fixed entry. Only
  // the recorded variables are seeded: a variable bound one way in the first run is bound one way at
  // the same entry again (its binding conjunct is read again), and a loose one stays loose, so
  // seeding either would add nothing the run again does not find, and seeding a split's own
  // variables would make every split's run again different (review r17 prembind2-review, t3, t4).
  // Sound: the conjunction holds only at valuations taking each one-way variable to its entry, so
  // restricting the valuation to those entries keeps every valuation at which it holds, and the
  // verdict judged there is the conjunction's. A pass that fails (jFails) is not run again: a
  // failure is read only where every operand it reads is one way (looseJd), and a one-way entry is
  // never changed after, so the failure stands. The first run's verdict is kept beside the second's
  // (withFirst, jAnd): a variable the start Th held loose (an argument pattern's binding, markArgs; an
  // enclosing conjunction's) is seeded at its one-way entry, and its comparison with the start's
  // value, a stop where the two may differ, is read in the first run only, as no conjunct restates
  // the start's binding. Each verdict is the conjunction's (the first at the whole valuation, the
  // second at a restriction keeping every valuation at which it holds), so their jAnd is too: a
  // failure of either stands, and a value is read only where both hold.
  // Ends: fixedOff records V only where V carries a loose mark (and was touched), so a variable the run again records
  // was loose at its start and none seeded before (a seeded variable is one way from the start, and
  // a one-way entry stays so: merged keeps it, markLoose marks only a variable Th lacks). Each run
  // again so starts with more of the conjunction's finitely many variables seeded (a pass takes a
  // mark off only at a variable of a conjunct it reads, which patVarsAll lists).
  // Order: the last run takes no mark off, so no variable's mark or value changes after a conjunct
  // reads it, and every derived entry carries the mark of the entry it was derived from as the
  // conjunction's fixed variables leave it, whichever conjunct was read first. A failure the last
  // run reads definitively absorbs the first run's stops (jAnd), so the verdict is then the same in
  // every order (controls c11740 to c11747, c11736, c11737, c11764 to c11769). Where the last run holds, a first run's
  // stop read at a stale entry still stands: a value may be lost there, never a wrong one given.
  rule [premise-rederive-after-fix]: passes(_, _, _, _, Th0, bound(Th, Rest, J)) => rederive(Th, J)
    requires notBool (Th =/=K Th0 andBool Rest =/=K .List) andBool notBool looseHeld() in_keys(Th) andBool refixed() in_keys(Th) andBool J =/=K jFails
  rule conjRedo(Cx, Sg, Stk, Th, Cs, Bs, rederive(Th1, J1)) => withFirst(J1, conjIn(Cx, Sg, Stk, seedFixed(Th, Th1, patVarsAll(Cs, .List)), Cs, Bs))
  rule conjRedo(Cx, Sg, Stk, Th, Cs, Bs, pjs(L)) => redoPjs(dropRedo(L), redoRuns(Cx, Sg, Stk, Cs, Bs, redoSeeds(Th, patVarsAll(Cs, .List), L, .List)))
  rule redoPjs(L1:List, L2:List) => pjs(L1 L2)
  rule conjRedo(_, _, _, _, _, _, P) => P [owise]
  // Splits of a collection pattern (pjs, nested where two collection conjuncts split): each split
  // whose pass recorded a variable is replaced by a run again from the conjunction's start Th, once
  // per distinct seeded valuation and first-run verdict (redoSeeds, addSeed), not once per split:
  // splits that record the same variable at the same entry share a run again from the start, which
  // splits the collection itself. A split i's run again covers every valuation of split i at which
  // the conjunction holds (those take each recorded variable to its entry, the soundness above), so
  // one run again per seed covers every split that recorded it. Splits share one only where their
  // first-run verdicts are the same, which the run again's items then carry: a stop of one split is
  // never put beside another split's run again, where under a disjunctive reader (jdAny, below an
  // \exists or a \not) it made a split that holds a stop (review r17 prembind2-review r2, k1
  // against k1b, a ticket against the residual). The splits that recorded nothing are not run again,
  // as nothing would be derived from another entry (dropRedo keeps them as judged). pjs is the
  // disjunction of its items (eqJoin, jdAny): a split the run again covers too is read twice, each
  // reading a judgement of the conjunction at its valuations, and an inner pjs left with no item is
  // the empty disjunction, which adds no valuation (the run again covers its splits).
  // The work is the first run plus one run per distinct seed and verdict (the verdicts a pass
  // reaches are few: holds, or a stop or failure by its reason), not a run per split per split.
  rule dropRedo(.List) => .List
  rule dropRedo(ListItem(rederive(_, _)) L) => dropRedo(L)
  rule dropRedo(ListItem(pjs(L1)) L) => ListItem(pjs(dropRedo(L1))) dropRedo(L)
  rule dropRedo(ListItem(P) L) => ListItem(P) dropRedo(L) [owise]
  rule redoSeeds(_, _, .List, Acc) => Acc
  rule redoSeeds(Th, Vs, ListItem(rederive(Th1, J1)) L, Acc) => redoSeeds(Th, Vs, L, addSeed(Acc, seedFixed(Th, Th1, Vs), J1))
  rule redoSeeds(Th, Vs, ListItem(pjs(L1)) L, Acc) => redoSeeds(Th, Vs, L, redoSeeds(Th, Vs, L1, Acc))
  rule redoSeeds(Th, Vs, ListItem(_) L, Acc) => redoSeeds(Th, Vs, L, Acc) [owise]
  rule addSeed(.List, Th, J) => ListItem(seedJ(Th, J))
  rule addSeed(ListItem(seedJ(Th0, J0)) L, Th, J) => ListItem(seedJ(Th0, J0)) L requires Th0 ==K Th andBool J0 ==K J
  rule addSeed(ListItem(X) L, Th, J) => ListItem(X) addSeed(L, Th, J) [owise]
  rule redoRuns(_, _, _, _, _, .List) => .List
  rule redoRuns(Cx, Sg, Stk, Cs, Bs, ListItem(seedJ(Th, J1)) L) => pjItems(withFirst(J1, conjIn(Cx, Sg, Stk, Th, Cs, Bs))) redoRuns(Cx, Sg, Stk, Cs, Bs, L)
  rule redoRuns(Cx, Sg, Stk, Cs, Bs, ListItem(_) L) => redoRuns(Cx, Sg, Stk, Cs, Bs, L) [owise]   // an entry of no other form: none reaches it
  rule pjItems(pjs(L)) => L
  rule pjItems(P) => ListItem(P) [owise]
  rule withFirst(J1, pj(Th, J)) => pj(Th, jAnd(J1, J))
  rule withFirst(J1, pjs(L)) => pjs(withFirstEach(J1, L))
  rule withFirst(_, P) => P [owise]   // a result of no other form: none reaches it
  rule withFirstEach(_, .List) => .List
  rule withFirstEach(J1, ListItem(P:PJ) L) => ListItem(withFirst(J1, P)) withFirstEach(J1, L)
  rule withFirstEach(_, L) => L [owise]   // an item that is no PJ: none reaches it
  // The start Th with each element variable of the conjunction (patVarsAll, in its conjuncts' order;
  // each variable's step writes its own key only, so the result is the same in any order) that the
  // pass recorded (refixedOf), bound at the pass's entry without a mark. A recorded variable is a
  // key of the pass's Th (fixedOff records only a variable it keeps bound), and a variable of the
  // conjunction no pass bound or recorded (a nested binder's, a free one never bound) is left as the
  // start has it: its entry is never read (review r17 prembind2-review, u1 to u4: read unguarded,
  // the run stopped with no answer).
  rule seedFixed(Th, _, .List) => Th
  rule seedFixed(Th, Th1, ListItem(`kore'ElemVar`(X:KoreId, S:KoreSort)) L)
    => seedFixed(removeAll(Th:Map [ `kore'ElemVar`(X, S) <- Th1:Map [ `kore'ElemVar`(X, S) ] ], SetItem(loose(`kore'ElemVar`(X, S)))), Th1, L)
    requires `kore'ElemVar`(X, S) in refixedOf(Th1) andBool `kore'ElemVar`(X, S) in_keys(Th1)
  rule seedFixed(Th, Th1, ListItem(_) L) => seedFixed(Th, Th1, L) [owise]
  rule fixedOff(Th, V:KItem) => removeAll(Th:Map [ refixed() <- (refixedOf(Th) |Set SetItem(V)) ], SetItem(loose(V))) requires loose(V) in_keys(Th) andBool V in touchedOf(Th)
  rule fixedOff(Th, V:KItem) => removeAll(Th, SetItem(loose(V))) requires loose(V) in_keys(Th) andBool notBool V in touchedOf(Th)
  rule fixedOff(Th, _) => Th [owise]
  rule touchLoose(Th, V:KItem) => Th:Map [ touched() <- (touchedOf(Th) |Set SetItem(V)) ] requires loose(V) in_keys(Th)
  rule touchLoose(Th, _) => Th [owise]
  rule touchedOf(Th) => {Th:Map [ touched() ]}:>Set requires touched() in_keys(Th) andThenBool isSet(Th:Map [ touched() ])
  rule touchedOf(_) => .Set [owise]
  rule looseHeldIn(Cx, Th, \in { _:KoreSort , _:KoreSort } ( `kore'ElemVar`(X:KoreId, S:KoreSort) , T:KorePattern ))
    => loose(`kore'ElemVar`(X, S)) in_keys(Th) andBool notBool looseNow() in_keys(Th)
  rule looseHeldIn(_, _, _) => false [owise]
  rule refixedOf(Th) => {Th:Map [ refixed() ]}:>Set requires refixed() in_keys(Th) andThenBool isSet(Th:Map [ refixed() ])
  rule refixedOf(_) => .Set [owise]
  rule passes(Cx, Sg, Stk, Bs, N, pjs(L)) => pjs(passesEach(Cx, Sg, Stk, Bs, N, L))
  rule passes(_, _, _, _, _, P:PJ) => P [owise]   // a pj a split's error gives (boundEach's, bindToEach's owise): kept as it was
  rule passesEach(_, _, _, _, _, .List) => .List
  rule passesEach(Cx, Sg, Stk, Bs, N, ListItem(P:PJ) L) => ListItem(passes(Cx, Sg, Stk, Bs, N, P)) passesEach(Cx, Sg, Stk, Bs, N, L)
  rule passesEach(_, _, _, _, _, _) => ListItem(pj(.Map, jStop(evStop(unsupported(ticketHookLhs()))))) [owise]   // an item that is no PJ: none reaches it
  rule bindIns(Cx, Sg, Stk, Th, ListItem(\in { S1:KoreSort , S2:KoreSort } ( `kore'ElemVar`(X:KoreId, S:KoreSort) , T:KorePattern )) Cs, Rest, J)
    => bindBy(`kore'ElemVar`(X, S) in_keys(Th), (ctorTerm(cxSy(Cx), cxAt(Cx), T, true) orBool collPat(cxFa(Cx), T)) andBool notBool wClosedIn(Th, patVars(T, .List)), Cx, Sg, Stk, Th,
              \in { S1 , S2 } ( `kore'ElemVar`(X, S) , T ), Cs, Rest, J)
    requires notBool (isElemVar(T) andBool T in_keys(Th))   // PREMBIND: a valued element variable second is the rule below's
  // (EQWIT, ZOOM-03) A match binds T's unvalued variables; one bound by an \exists whose own
  // conjunction this is not (its mark closed, wClosedIn) must not be: it is judged after, where its
  // reading names the missing witness ([exists-witness]).
  // PREMBIND (R17E-01): either operand order binds. \in(P, Q) is \ceil(\and(P, Q))
  // (kk:t746-definedness-equality-membership (1)) and \and is commutative (its operands' sets meet,
  // introduction-to-matching-logic.tex:732-736), so \in(T, X) and \in(X, T) denote one set at every
  // valuation: the operand order states one theory (DECISIONS 2026-12-14, R15TL-04's ruling: \in
  // operand order is in F2's list). With the element variable second and T no element variable,
  // the conjunct is the membership the rule above binds, and binds the same way: the same guards,
  // T matched against X's value, the binding consumed. Deferred, the conjunct is kept as written
  // (bindMirror's owise), so a later pass and judgeRest read the written text.
  // Both operands element variables, \in(A, B): each denotes one element at a valuation, so their
  // meet is non-empty exactly where they denote the same one, and the conjunct is \equals(A, B)
  // there (exFactors reads it so). Neither operand is the element: the one valued binds the other,
  // whichever is written first, so a valuation of either decides the conjunct in both orders.
  //   - A valued, B not: the rule above (B matched against A's value, B taking A's mark).
  //   - B valued, A not: [premise-in-variables-second-valued] (A matched against B's value, A taking
  //     B's mark), the rule above with the operands swapped. A's \exists mark is tested as the rule
  //     above tests T's (wClosedIn).
  //   - Both valued: each is merged with the other's value (twoWay). The rule above alone merges
  //     B only, so a loose A beside a one-way B stayed loose where \in(B, A) fixed it; merging both
  //     ends both bindings as merged ends them (one-way over loose, PREMBIND below), whichever
  //     operand is first. A merge of A is skipped where A is one way after the first, where it
  //     would only compare the two values again (merged keeps a one-way binding).
  //   - Neither valued: deferred by the rule above (bindBy's owise), as before.
  // The rules are disjoint: the rule above takes a first operand that is an element variable
  // unless the second is a valued one; [premise-in-element-second] a first operand that is none.
  rule [premise-in-element-second]: bindIns(Cx, Sg, Stk, Th, ListItem(\in { S1:KoreSort , S2:KoreSort } ( T:KorePattern , `kore'ElemVar`(X:KoreId, S:KoreSort) )) Cs, Rest, J)
    => bindMirror(`kore'ElemVar`(X, S) in_keys(Th), (ctorTerm(cxSy(Cx), cxAt(Cx), T, true) orBool collPat(cxFa(Cx), T)) andBool notBool wClosedIn(Th, patVars(T, .List)), Cx, Sg, Stk, Th,
                  \in { S1 , S2 } ( `kore'ElemVar`(X, S) , T ), \in { S1 , S2 } ( T , `kore'ElemVar`(X, S) ), Cs, Rest, J)
    requires notBool isElemVar(T)
  rule [premise-in-variables-second-valued]: bindIns(Cx, Sg, Stk, Th, ListItem(\in { S1:KoreSort , S2:KoreSort } ( `kore'ElemVar`(A:KoreId, SA:KoreSort) , `kore'ElemVar`(B:KoreId, SB:KoreSort) )) Cs, Rest, J)
    => bindVars(`kore'ElemVar`(A, SA) in_keys(Th), Cx, Sg, Stk, Th, \in { S1 , S2 } ( `kore'ElemVar`(A, SA) , `kore'ElemVar`(B, SB) ), Cs, Rest, J)
    requires `kore'ElemVar`(B, SB) in_keys(Th)
  rule [premise-in-variables-first-bound]: bindVars(false, Cx, Sg, Stk, Th, \in { S1:KoreSort , S2:KoreSort } ( `kore'ElemVar`(A:KoreId, SA:KoreSort) , `kore'ElemVar`(B:KoreId, SB:KoreSort) ), Cs, Rest, J)
    => bindMirror(true, notBool wClosedIn(Th, ListItem(`kore'ElemVar`(A, SA))), Cx, Sg, Stk, Th,
                  \in { S1 , S2 } ( `kore'ElemVar`(B, SB) , `kore'ElemVar`(A, SA) ), \in { S1 , S2 } ( `kore'ElemVar`(A, SA) , `kore'ElemVar`(B, SB) ), Cs, Rest, J)
  rule bindVars(true, Cx, Sg, Stk, Th, \in { _:KoreSort , _:KoreSort } ( `kore'ElemVar`(A:KoreId, SA:KoreSort) , `kore'ElemVar`(B:KoreId, SB:KoreSort) ), Cs, Rest, J)
    => bindTo(Cx, Sg, Stk, Cs, Rest, twoWay(cxFa(Cx), boundBy(cxFa(Cx), touchLoose(Th, `kore'ElemVar`(A, SA)), match(cxFa(Cx), `kore'ElemVar`(B, SB), Th:Map [ `kore'ElemVar`(A, SA) ] orDefault noValuation()), J,
                                                             `kore'ElemVar`(B, SB), looseOf(Th, `kore'ElemVar`(A, SA))),
                                           `kore'ElemVar`(A, SA), `kore'ElemVar`(B, SB)))
  rule bindVars(_, Cx, Sg, Stk, Th, C:KorePattern, Cs, Rest, J) => bindIns(Cx, Sg, Stk, Th, Cs, Rest ListItem(C), J) [owise]   // a conjunct of no other form: none reaches it
  rule [premise-in-variables-two-way]: twoWay(Fa, pj(Th, J), A:KorePattern, B:KorePattern)
    => boundBy(Fa, Th, match(Fa, A, Th:Map [ B ] orDefault noValuation()), J, A, looseOf(Th, B))
    requires looseOf(Th, A) =/=K noWhy
  rule twoWay(_, P:PJ, _, _) => P [owise]
  rule bindMirror(true, true, Cx, Sg, Stk, Th, C:KorePattern, _, Cs, Rest, J) => bindBy(true, true, Cx, Sg, Stk, Th, C, Cs, Rest, J)
    requires notBool looseHeldIn(Cx, Th, C)
  rule [premise-loose-held-mirror]: bindMirror(true, true, Cx, Sg, Stk, Th, C:KorePattern, C0:KorePattern, Cs, Rest, J) => bindIns(Cx, Sg, Stk, Th:Map [ looseHeld() <- true ], Cs, Rest ListItem(C0), J)
    requires looseHeldIn(Cx, Th, C)
  rule bindMirror(_, _, Cx, Sg, Stk, Th, _, C0:KorePattern, Cs, Rest, J) => bindIns(Cx, Sg, Stk, Th, Cs, Rest ListItem(C0), J) [owise]
  // kk:t750-element-variable (2), (3): an \exists-bound variable Y (exWit) that no \in conjunct
  // bound, equated with an element variable X the valuation binds. X denotes the one element
  // Th[X] denotes at this valuation, so \equals(Y, X) holds at exactly one value of Y, X's, and the
  // \exists over Y of the conjunction is the conjunction at Y = X: the witness is X's value. Y is
  // bound to it, and the conjunct itself, true there, is judged after with the rest (judgeRest).
  // Either operand order; the two guards are disjoint (one operand in Th, the other not).
  // Y's mark must be open (wLive): Y's binder's own conjunction is being bound (EQWIT, below).
  rule [t750-exists-witness-equals]: bindIns(Cx, Sg, Stk, Th, ListItem(\equals { S1:KoreSort , S2:KoreSort } ( `kore'ElemVar`(Y:KoreId, S:KoreSort) , `kore'ElemVar`(X:KoreId, S) )) Cs, Rest, J)
    => bindIns(Cx, Sg, Stk, markLoose(touchLoose(Th, `kore'ElemVar`(X, S)):Map [ `kore'ElemVar`(Y, S) <- Th:Map [ `kore'ElemVar`(X, S) ] ], `kore'ElemVar`(Y, S), looseOf(Th, `kore'ElemVar`(X, S))), Cs,
               Rest ListItem(\equals { S1 , S2 } ( `kore'ElemVar`(Y, S) , `kore'ElemVar`(X, S) )), J)
    requires wLive(Th, `kore'ElemVar`(Y, S)) andBool notBool `kore'ElemVar`(Y, S) in_keys(Th) andBool `kore'ElemVar`(X, S) in_keys(Th)
  rule [t750-exists-witness-equals-r]: bindIns(Cx, Sg, Stk, Th, ListItem(\equals { S1:KoreSort , S2:KoreSort } ( `kore'ElemVar`(X:KoreId, S:KoreSort) , `kore'ElemVar`(Y:KoreId, S) )) Cs, Rest, J)
    => bindIns(Cx, Sg, Stk, markLoose(touchLoose(Th, `kore'ElemVar`(X, S)):Map [ `kore'ElemVar`(Y, S) <- Th:Map [ `kore'ElemVar`(X, S) ] ], `kore'ElemVar`(Y, S), looseOf(Th, `kore'ElemVar`(X, S))), Cs,
               Rest ListItem(\equals { S1 , S2 } ( `kore'ElemVar`(X, S) , `kore'ElemVar`(Y, S) )), J)
    requires wLive(Th, `kore'ElemVar`(Y, S)) andBool notBool `kore'ElemVar`(Y, S) in_keys(Th) andBool `kore'ElemVar`(X, S) in_keys(Th)
  // A decoded Bool or Int literal is one element (t405). As with X above,
  // Y must take that value throughout its scope. Leave the equality to
  // judgeRest, including where a second conjunct also fixes Y. If an
  // earlier membership suggested that very value below a head with no
  // one-way fact, this equality now fixes it (R9INJ-02). Never replace
  // a different binding: earlier judgments were made at that binding.
  rule fixLiteral(At, Th, V:KorePattern, D:KorePattern) => fixedOff(Th:Map [ V <- D ], V)
    requires sameBinding(At, Th:Map [ V ] orDefault D, D)
  rule fixLiteral(_, Th, _, _) => Th [owise]
  rule bindIns(Cx, Sg, Stk, Th, ListItem(\equals { S:KoreSort , R:KoreSort } ( `kore'ElemVar`(Y:KoreId, S) , \dv { S } ( L:KoreString ) )) Cs, Rest, J)
    => bindIns(Cx, Sg, Stk, fixLiteral(cxAt(Cx), Th, `kore'ElemVar`(Y, S), \dv { S } ( L )), Cs,
               Rest ListItem(\equals { S , R } ( `kore'ElemVar`(Y, S) , \dv { S } ( L ) )), J)
    requires wLive(Th, `kore'ElemVar`(Y, S)) andBool hbHasVal(hbLit(litOf(cxAt(Cx), S, L)))
  rule bindIns(Cx, Sg, Stk, Th, ListItem(\equals { S:KoreSort , R:KoreSort } ( \dv { S } ( L:KoreString ) , `kore'ElemVar`(Y:KoreId, S) )) Cs, Rest, J)
    => bindIns(Cx, Sg, Stk, fixLiteral(cxAt(Cx), Th, `kore'ElemVar`(Y, S), \dv { S } ( L )), Cs,
               Rest ListItem(\equals { S , R } ( \dv { S } ( L ) , `kore'ElemVar`(Y, S) )), J)
    requires wLive(Th, `kore'ElemVar`(Y, S)) andBool hbHasVal(hbLit(litOf(cxAt(Cx), S, L)))
  // The literal form of EQWIT2's rule below: \equals(V, d) with V valued loosely (any variable the
  // pass binds, not only an open witness) and d a decoded literal, one element. At every valuation
  // where the conjunction holds this conjunct holds, so V denotes d's one element there: V is fixed
  // at d and its loose mark is taken off (fixLiteral, only where V's value reads as d; a different
  // value is left as it is and the conjunct fails where judgeRest judges it). Its record (fixedOff)
  // lets the run again re-derive what was copied from V's loose value. Judged after as written. It
  // fires in a nested conjunction too (under \exists, \not: jdg hands the enclosing valuation inward,
  // marks included): there the fix is the inner conjunction's, whose verdict is its own at every
  // valuation, and the enclosing conjunction's looseJd still reads V's outer mark (c11839, c11840).
  rule [premise-literal-fixes-loose]: bindIns(Cx, Sg, Stk, Th, ListItem(\equals { S:KoreSort , R:KoreSort } ( `kore'ElemVar`(Y:KoreId, S) , \dv { S } ( L:KoreString ) )) Cs, Rest, J)
    => bindIns(Cx, Sg, Stk, fixLiteral(cxAt(Cx), Th, `kore'ElemVar`(Y, S), \dv { S } ( L )), Cs,
               Rest ListItem(\equals { S , R } ( `kore'ElemVar`(Y, S) , \dv { S } ( L ) )), J)
    requires notBool wLive(Th, `kore'ElemVar`(Y, S)) andBool loose(`kore'ElemVar`(Y, S)) in_keys(Th) andBool hbHasVal(hbLit(litOf(cxAt(Cx), S, L)))
  rule [premise-literal-fixes-loose-r]: bindIns(Cx, Sg, Stk, Th, ListItem(\equals { S:KoreSort , R:KoreSort } ( \dv { S } ( L:KoreString ) , `kore'ElemVar`(Y:KoreId, S) )) Cs, Rest, J)
    => bindIns(Cx, Sg, Stk, fixLiteral(cxAt(Cx), Th, `kore'ElemVar`(Y, S), \dv { S } ( L )), Cs,
               Rest ListItem(\equals { S , R } ( \dv { S } ( L ) , `kore'ElemVar`(Y, S) )), J)
    requires notBool wLive(Th, `kore'ElemVar`(Y, S)) andBool loose(`kore'ElemVar`(Y, S)) in_keys(Th) andBool hbHasVal(hbLit(litOf(cxAt(Cx), S, L)))
  // EQWIT2 (astra EQWIT-06): \equals(A, B) of two element variables valued at one term, one bound
  // loosely (loose, EQONEWAY: the premise may hold at another value of it) and the other one way. At
  // every valuation where the conjunction holds, this conjunct holds, so A's element is B's, and B's
  // is the same at every such valuation: the loose one is fixed too, and its mark is taken off. The
  // conjunct is judged after with the rest, as the witness rules leave it. Without this, which of a
  // loose match and an exact equality came first decided whether a later failure was definitive.
  // JOINFIX: the rule asks only that both operands be valued, and fixEq asks the rest (one value,
  // one mark). Where fixEq's guard fails it leaves Th as it is, and the rule's result is then
  // bindIns(.., Th, Cs, Rest ListItem(C), J), the result the owise rule below gives the same term,
  // so no run's result changes. Its guard is then the complement, conjunct for conjunct, of the
  // witness rules' notBool Y in_keys(Th) (Y their unvalued operand), and the overlap of the rules
  // is refuted as written: with the value and mark tests in the requires the check left the two
  // pairs open (KINK-BASELINE-FINDINGS), and every mutation was unknown (baseline-findings).
  rule [eqwit2-exact-fixes-loose]: bindIns(Cx, Sg, Stk, Th, ListItem(\equals { S1:KoreSort , S2:KoreSort } ( `kore'ElemVar`(A:KoreId, S:KoreSort) , `kore'ElemVar`(B:KoreId, S) )) Cs, Rest, J)
    => bindIns(Cx, Sg, Stk, fixEq(cxAt(Cx), Th, `kore'ElemVar`(A, S), `kore'ElemVar`(B, S)), Cs,
               Rest ListItem(\equals { S1 , S2 } ( `kore'ElemVar`(A, S) , `kore'ElemVar`(B, S) )), J)
    requires `kore'ElemVar`(A, S) in_keys(Th) andBool `kore'ElemVar`(B, S) in_keys(Th)
  rule fixEq(At, Th, V:KItem, W:KItem) => fixLoose(fixLoose(Th, V, W), W, V)
    requires sameBinding(At, Th:Map [ V ] orDefault noValuation(), Th:Map [ W ] orDefault noValuation())
     andBool ((looseOf(Th, V) ==K noWhy) =/=Bool (looseOf(Th, W) ==K noWhy))   // bracketed: BOOL's =/=Bool is below andBool
  rule fixEq(_, Th, _, _) => Th [owise]
  rule fixLoose(Th, V:KItem, W:KItem) => fixedOff(Th, V) requires looseOf(Th, W) ==K noWhy
  rule fixLoose(Th, _, _) => Th [owise]
  rule bindIns(Cx, Sg, Stk, Th, ListItem(C) Cs, Rest, J) => bindIns(Cx, Sg, Stk, Th, Cs, Rest ListItem(C), J) [owise]
  // Dispatch by rule (applyBy): an \in conjunct that binds, or one judged after.
  rule bindBy(true, true, Cx, Sg, Stk, Th, \in { S1:KoreSort , S2:KoreSort } ( `kore'ElemVar`(X:KoreId, S:KoreSort) , T:KorePattern ), Cs, Rest, J)
    => bindTo(Cx, Sg, Stk, Cs, Rest, boundBy(cxFa(Cx), touchLoose(Th, `kore'ElemVar`(X, S)), match(cxFa(Cx), T, Th:Map [ `kore'ElemVar`(X, S) ] orDefault noValuation()), J, T,
                                             looseOf(Th, `kore'ElemVar`(X, S))))   // the key is in Th (bindIns's first Bool); an absent one would ticket (noValuation, section 4)
    requires notBool looseHeldIn(Cx, Th, \in { S1 , S2 } ( `kore'ElemVar`(X, S) , T ))
  rule [premise-loose-held]: bindBy(true, true, Cx, Sg, Stk, Th, C:KorePattern, Cs, Rest, J) => bindIns(Cx, Sg, Stk, Th:Map [ looseHeld() <- true ], Cs, Rest ListItem(C), J)
    requires looseHeldIn(Cx, Th, C)
  // An \in conjunct whose element variable no binding has valued, against a closed term of one
  // element (lane RETRYPREM, owed-miss ledger (22): the CONJREAD review's q06, q16 and q19). The
  // premise's free variables range over every element of their sorts (kk:t750-element-variable
  // (3)), and the equation applies at an argument exactly where the premise holds at some valuation
  // of them (kk:t11-eq-applies). \in(X, T) holds at a valuation exactly where the element it gives X
  // is in T's set (kk:t746-definedness-equality-membership (1)); where T is closed and its value V
  // one element in every model (valuesIn's facts: each head's one value, section 3), that is exactly
  // the valuation X = V. So the conjunction, of which this is a conjunct, holds at no valuation
  // with another value of X, and its verdict at X = V is its verdict at every valuation: held, the
  // premise holds there (one valuation suffices, t11); failed, it fails at every one. X is bound to
  // V exactly (no loose mark): no other value of X puts it in T. A variable shut where it stands
  // (exShut: under \not, \or, an inner \and or a closed \exists scope, EQWIT2's wShut) is not
  // bound: a value there would be judged apart from the conjunction the variable is free in, and
  // under \not one valuation's verdict would be read as every one's (mutation
  // t746-in-unvalued-one-element-shut-bound: {c} at controls/c10979, X0 free in the guard of a
  // term). An
  // \exists's own variable, its mark open, is bound as at [t750-exists-witness-equals]: \exists
  // X.(\in(X, T) and R) is R at X = V. T with a free variable is not read: its set varies with that
  // variable's value, and where that value is a loose binding (EQONEWAY) X = T's value at it is one
  // valuation among those that may hold (mutation t746-in-unvalued-one-element-open-term: {b} at
  // controls/c10972). Nor is a T whose value no fact makes one element: X in T's set is then not X
  // = V (mutation t746-in-unvalued-one-element-any-value: finals at controls/c10974). There the
  // conjunct is judged after, where X's reading names it unbound, as before. The conjunct itself
  // stays, judged after at X = V (true there). Before, X was left unvalued and its reading was
  // unsupported:unbound-var, whose
  // only retry (retryPrem) proves success and never failure, and leaves a right side that reads X
  // unread. The alternative, the rule removed in both operand orders (mutation
  // t746-in-unvalued-one-element-unbound, inOneBindable false): the ticket at controls/c10962,
  // c10963, c10964 and c10968.
  rule [t746-in-unvalued-one-element]: bindBy(false, _, Cx, Sg, Stk, Th, \in { S1:KoreSort , S2:KoreSort } ( `kore'ElemVar`(X:KoreId, S:KoreSort) , T:KorePattern ), Cs, Rest, J)
    => bindOneIn(Cx, Sg, Stk, Th, \in { S1 , S2 } ( `kore'ElemVar`(X, S) , T ), \in { S1 , S2 } ( `kore'ElemVar`(X, S) , T ), Cs, Rest, J, readStop(ev(Cx, Sg, Stk, Th, T)))
    requires inOneBindable(Th, `kore'ElemVar`(X, S), T)
  // After PREMBIND: the same binding at \in(T, X), the element variable second. \in(T, X) and
  // \in(X, T) denote one set at every valuation (both are \ceil(\and(X, T)), kk:t746 (1), and \and
  // is commutative), so the operand order states one theory (DECISIONS 2026-12-14's \in operand
  // order, F2), and the binding above holds of it as written. [premise-in-element-second] hands an
  // unvalued X here (bindMirror's first Bool false) with the conjunct read \in(X, T) and the conjunct
  // as written; the conjunct kept is the one written, as bindMirror's owise keeps it. Without this
  // rule the written order decides between a value and the ticket (mutation
  // t746-in-unvalued-one-element-mirror-unread: the ticket at controls/c10980).
  rule [t746-in-unvalued-one-element-mirror]: bindMirror(false, _, Cx, Sg, Stk, Th, \in { S1:KoreSort , S2:KoreSort } ( `kore'ElemVar`(X:KoreId, S:KoreSort) , T:KorePattern ), C0:KorePattern, Cs, Rest, J)
    => bindOneIn(Cx, Sg, Stk, Th, \in { S1 , S2 } ( `kore'ElemVar`(X, S) , T ), C0, Cs, Rest, J, readStop(ev(Cx, Sg, Stk, Th, T)))
    requires inOneBindable(Th, `kore'ElemVar`(X, S), T)
  // The guard of both rules, X's being unvalued included: the binding is X's first, and a valued X
  // is the merge's (bindBy's first rule, merged), never overwritten here. Both callers' first Bool is
  // already X in_keys(Th) or true (bindIns's \in rule and [premise-in-element-second] pass
  // X in_keys(Th); bindMirror(true, true, ..) and [premise-in-variables-first-bound] pass true), so
  // on kore.k as written the test changes no answer; it keeps the rules sound whatever their caller
  // passes (the RETRYPREM re-review: a mutant passing bindMirror(false, false, ..) at a valued X had
  // the mirror overwrite it). Its removal is mutation t746-in-unvalued-one-element-valued-overwritten,
  // EQUIVALENT on the written callers.
  rule inOneBindable(Th, X:KorePattern, T:KorePattern) => notBool X in_keys(Th) andBool notBool exShut(X) in_keys(Th) andBool freeVars(T, .Set) ==K .Set
  rule bindOneIn(Cx, Sg, Stk, Th, \in { _:KoreSort , _:KoreSort } ( `kore'ElemVar`(X:KoreId, S:KoreSort) , _:KorePattern ), C0:KorePattern, Cs, Rest, J, vals(ListItem(V:KorePattern)))
    => bindIns(Cx, Sg, Stk, markLoose(Th:Map [ `kore'ElemVar`(X, S) <- V ], `kore'ElemVar`(X, S), noWhy), Cs, Rest ListItem(C0), J)
    requires valuesIn(cxFa(Cx), V) ==K noWhy
  rule bindOneIn(Cx, Sg, Stk, Th, _, C0:KorePattern, Cs, Rest, J, _) => bindIns(Cx, Sg, Stk, Th, Cs, Rest ListItem(C0), J) [owise]
  rule bindBy(_, _, Cx, Sg, Stk, Th, C:KorePattern, Cs, Rest, J) => bindIns(Cx, Sg, Stk, Th, Cs, Rest ListItem(C), J) [owise]
  rule bindTo(Cx, Sg, Stk, Cs, Rest, pj(Th, J)) => bindIns(Cx, Sg, Stk, Th, Cs, Rest, J)

  // The last argument of boundBy and merged is the Why of the bound element's own binding (looseOf;
  // EQONEWAY, below): a term matched against an element bound loosely is matched loosely throughout,
  // and an apart verdict there holds at the one valuation only.
  rule boundBy(Fa, Th, matched(Th2), J, T:KorePattern, W0) => mergedBy(size(keysAmong(patVars(T, .List), Th2)) ==Int size(Th2:Map), Fa, Th, Th2, T, W0, keysAmong(patVars(T, .List), Th2), J)
  rule boundBy(_, Th, apart, J, _, W0) => pj(Th, jAnd(J, looseFails(W0)))
  rule boundBy(_, Th, undecided(A:Answer), J, _, _) => pj(Th, jAnd(J, jStop(evStop(A))))
  // N3S2: a collection pattern T (collPat) in an \in(X0, T) conjunct, as kompile writes an equation's
  // argument pattern K |-> V M (t(X0) = Q with X0 in concat(elem(G0, G2), G1)). T denotes X0's value
  // exactly at the valuations of its variables that split that value into T's element patterns and
  // frames (kk:t38-collection-patterns [ruling]), which collMatch lists, the same matcher a rule's
  // left side uses (rule t38-collection-pattern-match): one split is matched(Th2), bound as a term's
  // match is (above); several are matchedAll(Ths). The axiom holds at every valuation of its
  // variables (kk:t11-eq-applies), so at each split the premise holds or fails at that split's
  // valuation, and the conjunction is judged at each one apart (pjs, one pj per split, the conjuncts
  // after it read at each). Before N3S2 the conjunct was judged as a predicate at a valuation that
  // left T's variables unbound, and the run answered unsupported:unbound-var
  // (native/controls/c5721-feed1-map-entry-eq-arg).
  rule [t38-eq-premise-each-split]: boundBy(Fa, Th, matchedAll(Ths), J, T:KorePattern, W0) => pjs(boundEach(Fa, Th, Ths, J, T, W0))
  rule boundEach(_, _, .List, _, _, _) => .List
  rule boundEach(Fa, Th, ListItem(Th2:Map) Ths, J, T:KorePattern, W0) => ListItem(boundBy(Fa, Th, matched(Th2), J, T, W0)) boundEach(Fa, Th, Ths, J, T, W0)
  rule boundEach(_, Th, _, J, _, _) => ListItem(pj(Th, jAnd(J, jStop(evStop(unsupported(ticketHookLhs())))))) [owise]   // a split that is no valuation: none reaches it
  rule bindTo(Cx, Sg, Stk, Cs, Rest, pjs(L)) => pjs(bindToEach(Cx, Sg, Stk, Cs, Rest, L))
  rule bindToEach(_, _, _, _, _, .List) => .List
  rule bindToEach(Cx, Sg, Stk, Cs, Rest, ListItem(P:PJ) L) => ListItem(bindTo(Cx, Sg, Stk, Cs, Rest, P)) bindToEach(Cx, Sg, Stk, Cs, Rest, L)
  rule bindToEach(_, _, _, _, _, _) => ListItem(pj(.Map, jStop(evStop(unsupported(ticketHookLhs()))))) [owise]   // an item that is no PJ: none reaches it
  rule judgeRest(Cx, Sg, Stk, ListItem(C:KorePattern) Cs, pjs(L)) => pjs(judgeEach(Cx, Sg, Stk, ListItem(C) Cs, L))
  rule judgeEach(_, _, _, _, .List) => .List
  rule judgeEach(Cx, Sg, Stk, Cs, ListItem(P:PJ) L) => ListItem(judgeRest(Cx, Sg, Stk, Cs, P)) judgeEach(Cx, Sg, Stk, Cs, L)
  rule judgeEach(_, _, _, _, _) => ListItem(pj(.Map, jStop(evStop(unsupported(ticketHookLhs()))))) [owise]   // an item that is no PJ: none reaches it
  rule mergedBy(true, Fa, Th, Th2, T, W0, Vs, J) => merged(Fa, Th, Th2, T, W0, Vs, J)
  rule mergedBy(false, _, Th, _, _, _, _, J) => pj(Th, jAnd(J, jStop(evStop(unsupported(ticketUnbuilt())))))   // a binding of no variable of T: none reaches it
  // The bindings added; a variable bound before at another value compared with it. The verdict
  // is the same for every visit order (KEYSORDER4): a visit reads only Th's entry at its own
  // variable, which no other visit writes (each adds only a variable Th lacks, and the visited
  // variables are different keys of Th2), and J folds by jAnd, on which jFails absorbs, jHolds is
  // the unit and two stops combine by worseEv. The stops met here are evStop(A) of a match's
  // undecided(A), A an unsupported(..) (worse's note, section 3), and worseEv on
  // those, beside J's own stop, keeps the higher rank and at one rank takes the least ticket: a
  // join, commutative and associative. So Th2's keys are visited in the
  // order of their first occurrence in the term T matched (patVars, section 4), never in the open
  // order of keys_list (kk:t451-collection-member-order); T is a term of constructor-like symbols
  // and variables (ctorTerm), and the matcher binds only its variables.
  // A variable added is marked with its binding's Why in T (varWhy, EQONEWAY); one bound before at
  // another value, where either binding is loose, is compared at the one valuation only.
  rule merged(_, Th, _, _, _, .List, J) => pj(Th, J)
  // Total lookups, as mergeSub's (noValuation, section 4): V in_keys(Th2) by keysAmong, the reads
  // of Th under V in_keys(Th); an absent key would answer the off-sort ticket through match.
  rule merged(Fa, Th, Th2, T, W0, ListItem(V) Vs, J)
    => merged(Fa, markLoose(Th:Map [ V <- Th2:Map [ V ] orDefault noValuation() ], V, varWhy(Fa, T, V, W0)), Th2, T, W0, Vs, J)
    requires notBool V in_keys(Th)
  // PREMBIND (R17E-02): a variable bound again. The two bindings are merged into Th's entry by their
  // marks alone, so the entry is the same whichever was visited first. That order is canonPat's
  // sorted order of the conjuncts, whose key reads variable names (kore-validate.k, canonJoin's
  // opsSort), so a renaming of an axiom's free variable moves it, and such a renaming states one
  // theory (an axiom's free variables are universally quantified; DECISIONS PB2-02, axAlpha).
  //   - The entry one way (no mark): kept. Every valuation at which the conjunction holds takes V
  //     to it.
  //   - The entry loose and the new binding one way (varWhy noWhy): the new binding replaces it,
  //     value and mark (rebound). varWhy is noWhy only where T reaches V along one-way symbols and
  //     T's own element is fixed (W0, varWhy's start), so every valuation at which this conjunct
  //     holds, and so every one at which the conjunction holds, takes V to Th2[V], as occJoin rules
  //     within one term. A verdict read later at V is then every satisfying valuation's, and a
  //     failure there is definitive. The replaced binding's conjunct, consumed at the old value, is
  //     not judged again at the new one; where the two values differ the comparison below is a stop
  //     or a failure (looseJd, twiceHeld, sameBound), held only where sameBound finds them one
  //     element, so no held verdict of the conjunction rests on the replaced valuation.
  //   - Both loose: the entry kept, value and mark. V is loose in either order, so a later failure
  //     that reads V is a stop in either; only the ticket's name may differ, and ticket names need
  //     not agree across presentations (DECISIONS F3).
  // Before PREMBIND the entry was always kept: a variable bound loose and then one way stayed loose,
  // so a third binding at another value read the loose mark and stopped where, visited in another
  // order, the two one-way bindings were compared and failed (R17E-02: a ticket against {two},
  // controls c11720 to c11725). Marks only leave Th here and a value moves only with its mark, so
  // the binding passes still end (EQWIT2's count). This makes the twice-bound variable's own entry
  // order-free; a binding derived from V while V was loose (an \in(V, s(W)) conjunct consumed before
  // V was replaced) is made so by binding the conjunction again ([premise-rederive-after-fix], above:
  // the replacement marks Th, fixedOff).
  rule rebound(_, Th, _, _, noWhy, _, _) => Th
  rule [premise-one-way-over-loose]: rebound(Fa, Th, V, P, why(_:Answer), T, W0) => reboundBy(Th, V, P, varWhy(Fa, T, V, W0))
  rule reboundBy(Th, V, P, noWhy) => fixedOff(Th:Map [ V <- P ], V)
  rule reboundBy(Th, _, _, why(_:Answer)) => Th
  rule merged(Fa, Th, Th2, T, W0, ListItem(V) Vs, J)
    => merged(Fa, rebound(Fa, Th, V, Th2:Map [ V ] orDefault noValuation(), looseOf(Th, V), T, W0), Th2, T, W0, Vs,
              jAnd(J, twiceHeld(worse(valuesIn(Fa, Th:Map [ V ] orDefault noValuation()), valuesIn(Fa, Th2:Map [ V ] orDefault noValuation())), jHolds)))
    requires V in_keys(Th) andBool sameBinding(cxAtOf(Fa), Th:Map [ V ] orDefault noValuation(), Th2:Map [ V ] orDefault noValuation())
  rule merged(Fa, Th, Th2, T, W0, ListItem(V) Vs, J)
    => merged(Fa, rebound(Fa, Th, V, Th2:Map [ V ] orDefault noValuation(), looseOf(Th, V), T, W0), Th2, T, W0, Vs, jAnd(J, looseJd(worse(looseOf(Th, V), varWhy(Fa, T, V, W0)),
                                                     twiceHeld(worse(valuesIn(Fa, Th:Map [ V ] orDefault noValuation()), valuesIn(Fa, Th2:Map [ V ] orDefault noValuation())),
                                                       sameBound(Fa, Th:Map [ V ] orDefault noValuation(), Th2:Map [ V ] orDefault noValuation())))))
    requires V in_keys(Th) andBool notBool sameBinding(cxAtOf(Fa), Th:Map [ V ] orDefault noValuation(), Th2:Map [ V ] orDefault noValuation())
  // A variable bound again, its two values found to agree (lane MATCH). Each \in conjunct's match
  // says its element is in its term at some element of the value it takes X to, which one not said
  // (premOneJd's note, below). Two conjuncts X0 in c(X) and X1 in d(X) that take X to one pattern P,
  // or to P and a pattern whose elements P holds, hold at some x and at some x' of P; the conjunction
  // holds at a valuation only where one X serves both (kk:t750-element-variable (2): X is one
  // element), and where P may have two elements x and x' may differ: in a model where c(p) holds X0's
  // element, d(q) X1's and c(q) and d(p) neither, no X serves both (controls/c9607). So the agreement
  // holds the conjunction only where each value has one element by the facts (valuesIn, as mergeSub
  // asks at an argument variable matched twice, kore-match.k section 4); elsewhere it is the one-value
  // fact's undecided answer. Two values found apart fail at every valuation, whatever their counts:
  // no element is in both. Exactly one, not a requires' at most one (guardMost): the values are
  // arguments' subterms and the premise's bindings, which premOneJd's note (below) shows are never
  // of at most one element without one.
  rule [premise-twice-value-one-element]: twiceHeld(why(A:Answer), jHolds) => jStop(evStop(A))
  rule twiceHeld(_, J) => J [owise]
  // R9INJ-03. Two values of the same element variable must agree.
  // At two ground singleton terms either direction proves that equality
  // or their apartness. In particular t406 can read the diagonal as the
  // state whichever membership was visited first. Both operands are
  // values at the current valuation, including a start variable (t750).
  rule sameBound(Fa, P:KorePattern, Q:KorePattern) => jHolds requires sameReadTerm(cxAtOf(Fa), P, Q)
  rule sameBound(Fa, P, Q) => sameReverse(match(Fa, P, Q), Fa, P, Q) [owise]
  rule sameReverse(undecided(_), Fa, P:KorePattern, Q:KorePattern) => sameOne(match(Fa, Q, P))
    requires fcPlain(Fa, P) andThenBool fcPlain(Fa, Q)
     andThenBool (valuesIn(Fa, P) ==K noWhy andBool valuesIn(Fa, Q) ==K noWhy
                  andBool someIn(Fa, P) ==K noWhy andBool someIn(Fa, Q) ==K noWhy)
  rule sameReverse(M, _, _, _) => sameOne(M) [owise]
  rule sameOne(apart) => jFails
  rule sameOne(undecided(A:Answer)) => jStop(evStop(A))
  // Matching an axiom may choose X = Y. Once instantiated, a premise
  // Y = c must hold without choosing a value for Y (t746, t750).
  // Only a match needing no bindings witnesses equality here.
  rule sameOne(matched(.Map)) => jHolds
  rule sameOne(matched(_)) => jStop(evStop(unsupported(ticketNonGround()))) [owise]
  rule sameOne(matchedAll(Ms)) => #if .Map in Ms #then jHolds #else jStop(evStop(unsupported(ticketNonGround()))) #fi

  // A premise judged at one valuation where others may hold (EQONEWAY). An equation axiom holds at
  // every valuation of its variables, so it applies at an argument wherever its premise holds at
  // some valuation (kk:t11-eq-applies); and the priority restriction's A_p is \exists x' over every
  // valuation of a smaller-numbered sibling's variables (kk:t12-eq-priority-owise [ruling.kore], its
  // A_p bullets), as is the \exists of a written [owise] premise. kore.k names one valuation: the
  // argument patterns matched against the arguments (argsJd) and each \in(X0, T) conjunct's T matched
  // against X0's value (bindBy). Where a variable X sits in T below a symbol c that no fact makes one
  // way, c(a) and c(b) may share an element for some b other than the subterm a the match bound, so
  // the premise may hold at X = b too. A verdict at X = a is then:
  //   - held: sound. The premise holds at that valuation in every model (the valuation's \in
  //     conjuncts hold there whatever c's other values), so the equation applies with right side
  //     Q[a/X] in every model, and A_p and an \exists are witnessed there. A model where the premise
  //     holds at b too gives f the value Q[b/X] as well, which only narrows the models; in each
  //     model left f's value is still Q[a/X]. Nothing changes here.
  //   - failed: one model's verdict. native/controls/c5551-eqoneway-owise-exists-below-not-one-way:
  //     c with no one-way fact, f(c(X)) = 1 requires X >Int 0, f(X0) = 0 [owise] whose premise is
  //     \not\exists X. (X >Int 0 and X0 in c(X)), at f(c(0)). Where c is one to one the value is 0;
  //     where c(0) = c(5), every sentence still holds, the first equation applies at X = 5 and the
  //     owise is guarded off, so the value is 1. The end varies across models; {e(0)} is one model's.
  //     c5550 is the same point with the second equation f(Y) = 0 at priority 60, whose restriction
  //     is the same \not\exists by t12's A_60.
  // So a failure that reads such a variable is the missing fact's undecided answer: the Why oneWayAt
  // gives on the path from T's root to X (unsupported:unstated-fact at a plain symbol; a tied symbol's or
  // an unread injection's own ticket), as INJSTEP's oneBind answers it at a rule's left side (that
  // lane's rule [kdinjstep-bind-not-one-way]; the two path walks may be one after both land). The
  // reads: a conjunct judged after the bindings (judgeRest) whose variables hold such an X; a
  // variable bound again at another value (merged), where either binding is loose; a term matched
  // apart from an element that was itself bound loosely (boundBy); and the requires a state's
  // predicates decide false (premCondAt). A conjunct that fails without reading one still fails the
  // conjunction (jAnd: jFails absorbs a stop), and an \in conjunct whose term is apart from a value
  // bound one way fails at every valuation. A variable with an occurrence in T on a path of one-way
  // symbols is fixed by it: every valuation at which X0 is in T binds X there to the same subterm,
  // so it is not loose (occJoin). The mark is a key of the valuation of its own sort, loose(X) |->
  // its Why, as exWit's (section 7): no rule reading an element variable's binding reads it, and
  // eqUnmark takes the marks off before the right side is evaluated. A variable matched twice in
  // the argument patterns at two apart values is EQTWICE's (twiceArgs, below). Not read: a
  // premise's \floor or \forall bodies beyond what judgeRest sees. The alternative, a failed
  // premise taken as failing at every valuation (kore.k before EQONEWAY), is mutation
  // eqoneway-loose-fails-dropped.
  rule looseJd(W, jFails) => looseFails(W)
  rule looseJd(_, J) => J [owise]
  rule [eqoneway-loose-fails]: looseFails(why(A:Answer)) => jStop(evStop(A))
  rule looseFails(noWhy) => jFails
  rule looseOf(Th, V:KItem) => looseAs(Th:Map [ loose(V) ] orDefault noWhy)
  rule looseAs(W:Why) => W
  rule looseAs(_) => noWhy [owise]
  rule looseIn(_, .List) => noWhy
  rule looseIn(Th, ListItem(V:KorePattern) Vs) => worse(looseOf(Th, V), looseIn(Th, Vs))
  rule looseIn(Th, ListItem(_) Vs) => looseIn(Th, Vs) [owise]
  rule markLoose(Th, V:KItem, noWhy) => removeAll(Th, SetItem(loose(V)))
  rule markLoose(Th, V:KItem, why(A:Answer)) => Th:Map [ loose(V) <- why(A) ]
  rule markArgs(_, Th, _, .List) => Th
  rule markArgs(Fa, Th, Ts:KorePatterns, ListItem(V:KorePattern) Vs) => markArgs(Fa, markLoose(Th, V, occWhy(occInAll(Fa, Ts, V, noWhy))), Ts, Vs)
  rule markArgs(Fa, Th, Ts:KorePatterns, ListItem(_) Vs) => markArgs(Fa, Th, Ts, Vs) [owise]
  rule unmarkLoose(Th, .List) => Th
  rule unmarkLoose(Th, ListItem(V:KorePattern) Vs) => unmarkLoose(removeAll(Th, SetItem(loose(V))), Vs)
  rule unmarkLoose(Th, ListItem(_) Vs) => unmarkLoose(Th, Vs) [owise]
  rule varsOfAll(.KorePatterns, Vs) => Vs
  rule varsOfAll(`kore'Patterns`(P:KorePattern, Ps:KorePatterns), Vs) => varsOfAll(Ps, patVars(P, Vs))
  rule varsOfL(.List, Vs) => Vs
  rule varsOfL(ListItem(P:KorePattern) Ps, Vs) => varsOfL(Ps, patVars(P, Vs))
  rule varsOfL(ListItem(_) Ps, Vs) => varsOfL(Ps, Vs) [owise]
  rule varWhy(Fa, T:KorePattern, V:KItem, W0) => occWhy(occIn(Fa, T, V, W0))
  rule occWhy(occAt(W)) => W
  rule occWhy(_) => noWhy [owise]
  // The term's forms are ctorTerm's (section 2): an application (an injection at its sorts, read by
  // oneWayAt's injLink), a conjunction, a variable, \top and a \dv (no variable below them).
  rule occIn(_, `kore'ElemVar`(X:KoreId, S:KoreSort), V:KItem, W) => occAt(W) requires `kore'ElemVar`(X, S) ==K V
  rule occIn(Fa, `kore'App`(F:KoreSymbolId, Ss:KoreSorts, Ps:KorePatterns), V:KItem, W) => occInAll(Fa, Ps, V, worse(W, oneWayAt(Fa, F, Ss)))
    requires notBool collPat(Fa, `kore'App`(F, Ss, Ps))
  // A collection pattern T (collPat; N3S2, rule [t38-eq-premise-each-split]): the matcher lists every
  // split of X0's value into T's element patterns and frames (collMatch), and t38 [ruling] makes
  // those splits all the valuations at which X0 is in T, so the collection's own symbols (unit,
  // element, concatenation) fix the variables they hold, as at a rule's left side (bindAt's and
  // owVars's collection rules, section 4): only the symbols inside an element pattern's operands are
  // walked.
  // PREMBIND2 (review r17 prembind-review, probes e1, e2): a frame is fixed by the collection's own
  // symbols only relative to the collection's value, never better than the path to it. At each split
  // the frame denotes what is left of the collection's element once the element patterns are taken
  // out (kk:t38-collection-patterns [ruling]), so it is a function of that element: where the path
  // down to the collection, X0's own binding included (W, from W0), is one way, the collection's
  // element is fixed at every valuation at which X0 is in T, and so is the frame; where it is loose
  // (Y in k(Y') with k not one way: k may take other maps to X0's element, k constant in some
  // model), the collection may be another map at another valuation, and the frame another rest. So a
  // frame occurrence is occAt(W), exactly the Why an element pattern's operand directly below the
  // element symbol gets (occInEls: the collection's symbols add nothing, and take nothing away).
  // Before, a frame was not walked, so a variable met only in a frame had occNone, which occWhy reads
  // as noWhy: one way even below a loose element. merged's first binding then marked it one way, and
  // a conjunct failing at it (G1 = unit) failed definitively (e1, a false {two} on main), and
  // [premise-one-way-over-loose] let it replace a loose binding (e2). The alternative, the frame
  // unwalked, is mutation premise-collection-frame-why-dropped.
  rule occIn(Fa, `kore'App`(F:KoreSymbolId, Ss:KoreSorts, Ps:KorePatterns), V:KItem, W)
    => occJoin(occInEls(Fa, ppEls(patParts(cxSyOf(Fa), cxAtOf(Fa), `kore'App`(F, Ss, Ps))), V, W),
               occInFrames(ppFrames(patParts(cxSyOf(Fa), cxAtOf(Fa), `kore'App`(F, Ss, Ps))), V, W))
    requires collPat(Fa, `kore'App`(F, Ss, Ps))
  rule [premise-collection-frame-why]: occInFrames(ListItem(P:KorePattern) L, V:KItem, W) => occJoin(occAt(W), occInFrames(L, V, W))
    requires P ==K V
  rule occInFrames(ListItem(_) L, V:KItem, W) => occInFrames(L, V, W) [owise]
  rule occInFrames(.List, _, _) => occNone
  rule occInEls(_, .List, _, _) => occNone
  rule occInEls(Fa, ListItem(`kore'App`(_:KoreSymbolId, _:KoreSorts, Ps:KorePatterns)) L, V:KItem, W) => occJoin(occInAll(Fa, Ps, V, W), occInEls(Fa, L, V, W))
  rule occInEls(Fa, ListItem(_) L, V:KItem, W) => occInEls(Fa, L, V, W) [owise]
  rule occIn(Fa, \and { _:KoreSort } ( Ps:KorePatterns ), V:KItem, W) => occInAll(Fa, Ps, V, W)
  rule occIn(_, _, _, _) => occNone [owise]
  rule occInAll(_, .KorePatterns, _, _) => occNone
  rule occInAll(Fa, `kore'Patterns`(P:KorePattern, Ps:KorePatterns), V:KItem, W) => occJoin(occIn(Fa, P, V, W), occInAll(Fa, Ps, V, W))
  rule occJoin(occNone, O) => O
  rule occJoin(occAt(W), occNone) => occAt(W)
  rule occJoin(occAt(noWhy), occAt(_)) => occAt(noWhy)
  rule occJoin(occAt(why(_:Answer)), occAt(noWhy)) => occAt(noWhy)
  rule occJoin(occAt(why(A1:Answer)), occAt(why(A2:Answer))) => occAt(worse(why(A1), why(A2)))
  rule occJoin(_, _) => occAt(why(unsupported(ticketUnbuilt()))) [owise]   // a VOcc of no other form: none is built

  // A variable met in two argument patterns at two apart values (EQTWICE). matchArgs merges each
  // argument's valuation into one (mergeSub), and two bindings of X whose values sameAt finds
  // apart set the accumulator's conflict flag, which argsJd reads as the premise failing. That
  // holds at every valuation only where each binding is one way. Where X sits in an argument
  // pattern Ti below a symbol c that no fact makes one way, Vi is in Ti at X = b, not only at the
  // subterm a the match bound, wherever c(a) and c(b) share an element; so a valuation may put
  // both arguments in their patterns at one X, and the equation applies there in such a model
  // (kk:t11-eq-applies: an equation axiom holds at every valuation), while A_p's \exists over the
  // equation's variables (kk:t12-eq-priority-owise [ruling.kore]) holds there too.
  // native/controls/c5590-eqtwice-args-twice-below-not-one-way: c with no one-way fact, g(c(X),
  // c(X)) = 1, g(Y, Z) = 0 [owise], at g(c(0), c(5)): 0 where c is one to one, 1 where c(0) = c(5),
  // a model of every sentence; {e(0)} is one model's (kore.k before EQTWICE). So, where the
  // conflict flag is set and no argument is apart, the arguments are merged again one at a time
  // as an \in conjunct's term is (boundBy and merged, above), each binding marked with its own
  // argument pattern's Why (varWhy; the argument's value is the equation's argument, itself
  // bound one way, noWhy): a second binding at another value, where either binding is loose,
  // is the loose Why's undecided answer, and where both are one way it fails. Each binding's Why
  // is its own pattern's, never the join over every argument (markArgs's occJoin): g(c(X), d(X))
  // with c one way and d not fixes X at c's subterm, and d(a) may still share d(b)'s element. A
  // definite conflict beside a loose one fails (jAnd: jFails absorbs a stop), and an argument
  // apart still fails (argsJd). A variable bound loose and then one way takes the one-way binding
  // (merged, PREMBIND), so a third binding at another value is compared with the one-way one, in
  // any order of the arguments' bindings.
  // native/controls/c5591-eqtwice-args-twice-below-ctor, the same text with go, c and e
  // constructors, keeps the value {e(0)}. The alternative, the conflict failing whatever the
  // bindings' Why (kore.k before EQTWICE), is mutation eqtwice-args-loose-dropped.
  rule twiceArgs(Fa, Ts:KorePatterns, Vs:KorePatterns, acc(Th, false, true, W)) => twiceBy(Th, W, argsMerged(Fa, pj(.Map, jHolds), Ts, Vs))
  rule twiceArgs(_, _, _, A) => A [owise]
  rule [eqtwice-args-loose]: twiceBy(Th, W, pj(_, jStop(evStop(A:Answer)))) => acc(Th, false, false, worse(W, why(A)))
  rule twiceBy(Th, W, pj(_, jFails)) => acc(Th, false, true, W)
  rule twiceBy(Th, W, _) => acc(Th, false, false, worse(W, why(unsupported(ticketUnbuilt())))) [owise]   // jHolds, or a stop of another form: none is built (mergeSub found a conflict)
  rule argsMerged(Fa, pj(Th, J), `kore'Patterns`(P:KorePattern, Ps:KorePatterns), `kore'Patterns`(V:KorePattern, Vs:KorePatterns))
    => argsMerged(Fa, boundBy(Fa, Th, match(Fa, P, V), J, P, noWhy), Ps, Vs)
  rule argsMerged(_, R, _, _) => R [owise]   // the numbers agree: the patterns are valid

  rule judgeRest(_, _, _, .List, R) => R
  // NAMING (R4-NAME-03; DECISIONS F2, alpha-renaming): a loose mark is a fact of the valuation of a
  // free variable, and a conjunct reads the valuation at its free variables only: a bound occurrence
  // ranges over every element whatever the valuation holds (kk:t745-propositional-connectives-quantifiers
  // (2)). So the marks read are those of C's free variables (freeIn), in patVars' order. Before NAMING
  // every variable C writes was read, a bound one included, so a closed \forall X. φ whose binder
  // shared its name with a loose free X took that mark, while the same premise with its binder
  // renamed Y did not: one theory, a ticket in one spelling and a value in the other.
  rule judgeRest(Cx, Sg, Stk, ListItem(C:KorePattern) Cs, pj(Th, J))
    => judgeRest(Cx, Sg, Stk, Cs, pj(Th, jAnd(J, premOneJd(guardValsAt(cxFa(Cx), freeIn(patVars(C, .List), freeVars(C, .Set)), Th),
                                                         Cx, Sg, Stk, Th, C, freeIn(patVars(C, .List), freeVars(C, .Set))))))
  // A conjunct read at the premise's valuation (lane MATCH). An \in conjunct's match (bindIns,
  // merged) takes each variable of its term T to a pattern, which need not denote one element: a
  // subterm of the argument with no one-value fact, or a pattern the match builds (inj{D,A}(V)
  // through the injection triangle, matchOther, section 2). matched(Th2) says X0's element is in T at
  // Th2, so the conjunct holds at a valuation taking X to some element of Th2[X], which one is not
  // said. An element variable is one element at each valuation (kk:t750-element-variable (2)), and an
  // equation applies at its argument where its premise holds at some valuation of its variables
  // (kk:t11-eq-applies), so a conjunct C read at X = Th[X] where Th[X] may denote two elements is C at
  // no valuation: \equals(X, P) with Th[X] the pattern P holds there as the equality of P with
  // itself, although X = P holds at no valuation where P has two elements, and its \not fails,
  // although it holds at every valuation there (controls/c9604, c9605). So C is judged only where each
  // value it reads, at its free variables (freeIn, as the loose marks are read), has one element by
  // the facts (guardValsAt, kore-match.k section 4: valuesIn's one-value facts); elsewhere the verdict
  // is the one-value fact's undecided answer. An argument variable's value is tested before (manyAcc,
  // ENDKIND3), so the test reads the premise's own bindings. A conjunct that fails without reading
  // such a value still fails the conjunction (jAnd: jFails absorbs a stop).
  // Exactly one is asked here, where a rule's requires asks at most one (guardMost, kore-match.k
  // section 4; r16 pre-match PM-2), and the two tests answer alike on every value that reaches this
  // point. apply asks each argument for one element, every subterm included (termsValuesWhy,
  // valuesIn), and a binding (bindIns) is a subterm of such a value, a literal (fixLiteral), another
  // variable's value, or a pattern the match builds: an injection through section 2's triangle,
  // whose head carries no function{}(), or a collection's frame, whose head guardMost reads by
  // valuesIn's guarded fact as valuesIn does. On a subterm of a one-element value both answer noWhy;
  // on the built patterns both read the same head Why over such subterms. So the stricter test loses
  // nothing here.
  rule [premise-value-one-element]: premOneJd(why(A:Answer), _, _, _, _, _, _) => jStop(evStop(A))
  rule premOneJd(noWhy, Cx, Sg, Stk, Th, C:KorePattern, Vs) => looseJd(looseIn(Th, Vs), jdg(Cx, Sg, Stk, Th, C))
  rule freeIn(.List, _) => .List
  rule freeIn(ListItem(V) L, F) => ListItem(V) freeIn(L, F) requires V in F
  rule freeIn(ListItem(_) L, F) => freeIn(L, F) [owise]
  rule jdOf(pj(_, J)) => J
  // Several splits (pjs, N3S2): as at one valuation, the conjunction holds where it holds at some
  // valuation, here some split's.
  rule jdOf(pjs(L)) => jdAny(L)
  rule jdAny(.List) => jFails
  rule jdAny(ListItem(P:PJ) L) => jOr(jdOf(P), jdAny(L))
  rule jdAny(_) => jStop(evStop(unsupported(ticketHookLhs()))) [owise]   // an item that is no PJ: none reaches it
  // A negated premise with a free variable the valuation leaves unbound (DEEPREVIEW K137, K29-03).
  // An equation applies where its premise holds at some valuation of its variables
  // (kk:t11-eq-applies; kk:t750-element-variable (3): a free element variable ranges over every
  // element of its sort). Judging P binds such a variable Y at the one element an \in conjunct's
  // match gives (bindIns), which is sound where P's verdict is the premise's: P holds at that
  // valuation, or fails at every one. Under \not (an \implies antecedent, an \iff operand) the
  // polarity turns: P holding at Y = a makes \not P fail at a alone, and at another element b,
  // where \in(X0, c(b)) is empty, \not P holds, so the premise holds at some valuation. Where P has
  // such a variable the negation is not judged: the variable's ticket, as at a variable nothing
  // binds (formTicket, unsupported:unbound-var). An \exists-bound variable (exWit) is in scope and
  // is read as before: P is judged after its scope's binding passes, its mark closed (wFreeze), so
  // nothing inside P binds it (EQWIT, REV4-03), and with no value its reading is [exists-witness]'s
  // ticket, which jNot keeps.
  rule jNotAt(Th, P:KorePattern, J) => jNotBy(unboundOf(Th, freeVarList(P, .Set)), J)
  // P's free variables as freeVars gives them, listed (each occurrence once per place).
  rule freeVarList(P:KorePattern, B) => freeVarListAt(varAt(P), P, B)
  rule freeVarListAt(isVar(X:KItem, _), P:KorePattern, B) => ListItem(P) requires notBool X in B
  rule freeVarListAt(isVar(X:KItem, _), _, B) => .List requires X in B
  rule freeVarListAt(bindsVar(X:KItem, _), P:KorePattern, B) => freeVarListAll(subPatterns(P), B |Set SetItem(X))
  rule freeVarListAt(notVar, P:KorePattern, B) => freeVarListAll(subPatterns(P), B)
  rule freeVarListAll(.List, _) => .List
  rule freeVarListAll(ListItem(P:KorePattern) L, B) => freeVarList(P, B) freeVarListAll(L, B)
  rule freeVarListAll(ListItem(_) L, B) => freeVarListAll(L, B) [owise]
  rule jNotBy(.List, J) => jNot(J)
  rule [t11-negated-free-variable-unbound]: jNotBy(ListItem(V:KorePattern) _, _) => jStop(evStop(unsupported(formTicket(V, ticketEqS1()))))
  rule jNotBy(_, J) => jNot(J) [owise]
  rule unboundOf(_, .List) => .List
  rule unboundOf(Th, ListItem(`kore'ElemVar`(X:KoreId, S:KoreSort)) L)
    => #if `kore'ElemVar`(X, S) in_keys(Th) orBool exWit(`kore'ElemVar`(X, S)) in_keys(Th) #then .List #else ListItem(`kore'ElemVar`(X, S)) #fi unboundOf(Th, L)
  rule unboundOf(Th, ListItem(_) L) => unboundOf(Th, L) [owise]
  rule jdg(_, _, _, _, \top { _:KoreSort } ( )) => jHolds
  rule jdg(_, _, _, _, \bottom { _:KoreSort } ( )) => jFails
  rule jdg(Cx, Sg, Stk, Th, \and { S:KoreSort } ( Ps:KorePatterns )) => jdOf(conj(Cx, Sg, Stk, wShut(Th, \and { S } ( Ps )), conjOf(\and { S } ( Ps ))))   // EQWIT2: wShut, section 4
  rule jdg(Cx, Sg, Stk, Th, \or { _:KoreSort } ( Ps:KorePatterns )) => jdgOr(Cx, Sg, Stk, Th, Ps)
  rule jdg(Cx, Sg, Stk, Th, \not { _:KoreSort } ( P:KorePattern )) => jNotAt(Th, P, jdg(Cx, Sg, Stk, Th, P))
  rule jdg(Cx, Sg, Stk, Th, \implies { _:KoreSort } ( P:KorePattern , Q:KorePattern ))
    => jOr(jNotAt(Th, P, jdg(Cx, Sg, Stk, Th, P)), jdg(Cx, Sg, Stk, Th, Q))
  rule jdg(Cx, Sg, Stk, Th, \equals { _:KoreSort , _:KoreSort } ( P:KorePattern , Q:KorePattern ))
    => sameSets(cxFa(Cx), readStop(ev(Cx, Sg, Stk, Th, P)), readStop(ev(Cx, Sg, Stk, Th, Q)))   // K224: a predicate holds no operand's value (readStop, section 7)
  rule jdg(Cx, Sg, Stk, Th, \in { _:KoreSort , _:KoreSort } ( P:KorePattern , Q:KorePattern ))
    => inSetsAt(isElemVar(P) orBool isElemVar(Q), cxFa(Cx), readStop(ev(Cx, Sg, Stk, Th, P)), readStop(ev(Cx, Sg, Stk, Th, Q)))   // EQORD round 2: either operand (below)
  rule jdg(Cx, Sg, Stk, Th, \ceil { _:KoreSort , _:KoreSort } ( P:KorePattern )) => ceilOf(cxFa(Cx), readStop(ev(Cx, Sg, Stk, Th, P)))
  rule jdg(Cx, Sg, Stk, Th, \floor { S1:KoreSort , S2:KoreSort } ( P:KorePattern )) => jdgFloor(isPred(P), Cx, Sg, Stk, Th, S1, S2, P)
  rule jdg(Cx, Sg, Stk, Th, \iff { S:KoreSort } ( P:KorePattern , Q:KorePattern ))
    => jdgIff(isPred(P) andBool isPred(Q), Cx, Sg, Stk, Th, \iff { S } ( P , Q ))
  rule jdg(Cx, Sg, Stk, Th, \forall { S1:KoreSort } ( `kore'ElemVar`(X:KoreId, S:KoreSort) , B:KorePattern ))
    => jdgForall(notBool `kore'ElemVar`(X, S) in freeVars(ceilVarTop(`kore'ElemVar`(X, S), B), .Set),
                 Cx, Sg, Stk, Th, ceilVarTop(`kore'ElemVar`(X, S), B), \forall { S1 } ( `kore'ElemVar`(X, S) , B ))
  // A premise's \exists binds its variable in its body: the body is judged with the variable out
  // of the valuation (an outer binding of the name is shadowed) and marked bound by the \exists
  // (exBind), so that where no \in conjunct binds it the evaluation names a witness it lacks, not
  // an unbound variable ([exists-witness], below; KDRENAME3, k-rust-a8's ruling of 2026-11-30).
  rule jdg(Cx, Sg, Stk, Th, \exists { Sx:KoreSort } ( `kore'ElemVar`(X:KoreId, S:KoreSort) , B:KorePattern ))
    => jdOf(exScope(Cx, Sg, Stk, exBind(wShut(Th, \exists { Sx } ( `kore'ElemVar`(X, S) , B )), `kore'ElemVar`(X, S)), ListItem(`kore'ElemVar`(X, S)), .List, conjOf(B)))   // EQWIT2: wShut, section 4
  // EQWIT (REV4-04, REV4-07, ZOOM-04): one scope for nested binders. A conjunct \exists Z. Q of the
  // body is merged into the body's conjunction: P and \exists Z. Q denotes the union over z of P's
  // set met with Q's at Z = z where Z is not free in P (a meet distributes over a union, and P's
  // set does not depend on Z's value; introduction-to-matching-logic.tex:732-741), which is
  // \exists Z. (P and Q). So \exists Y. (\exists U. (U = X and Y = U) and \exists V. (V = Z and
  // Y = V)) is \exists Y U V. (U = X and Y = U and V = Z and Y = V), whose one binding pass gives Y
  // one value for all four conjuncts: at X /= Z it fails (REV4-04), where judging each conjunct's
  // \exists apart let each pick its own Y. Z is merged only where it is free in no other conjunct,
  // kept or still to read (no capture), and where no mark for its name is in Th (the binder's own
  // variable, a sibling merged before, an enclosing binder's): two binders of one name are two
  // variables, (\exists U. U = X) and (\exists U. U = Z) holds at X /= Z, and merging them would
  // not. A conjunct not merged is judged after the passes, its own scope (exBind), with this
  // scope's marks closed (wFreeze).
  // The scope's binders, in the order they are met, are listed (Bs) for wFreeze to close.
  rule exScope(Cx, Sg, Stk, Th, Bs, Ks, .List) => exBody(Cx, Sg, Stk, Th, Bs, Ks)
  // t750 (4): one valuation for the whole meet. A necessary equality can
  // bind its witness here even if it occurs below a connective. Keep the
  // original predicates to judge at that same valuation.
  rule exBody(Cx, Sg, Stk, Th, Bs, Ks) => conjIn(Cx, Sg, Stk, Th, Ks exNeeds(Ks), Bs) [owise]
  // t745, t746: a nonempty intersection requires every factor nonempty.
  // A union with only one non-bottom operand requires that operand.
  // Membership and equality between element variables both require equality.
  // Stop at any other connective, in particular another binder or negation.
  rule exNeeds(.List) => .List
  rule exNeeds(ListItem(\ceil { _:KoreSort , _:KoreSort } ( P:KorePattern )) L) => exFactors(conjOf(P)) exNeeds(L)
  rule exNeeds(ListItem(\or { _:KoreSort } ( Ps:KorePatterns )) L) => exOnly(dropBottoms(disjAll(Ps))) exNeeds(L)
  rule exNeeds(ListItem(_) L) => exNeeds(L) [owise]
  rule exOnly(ListItem(P:KorePattern)) => exFactors(conjOf(P))
  rule exOnly(_) => .List [owise]
  rule exFactors(.List) => .List
  rule exFactors(ListItem(\in { S:KoreSort , R:KoreSort } ( `kore'ElemVar`(X:KoreId, S) , `kore'ElemVar`(Y:KoreId, S) )) L)
    => ListItem(\equals { S , R } ( `kore'ElemVar`(X, S) , `kore'ElemVar`(Y, S) )) exFactors(L)
  rule exFactors(ListItem(\equals { S:KoreSort , R:KoreSort } ( `kore'ElemVar`(X:KoreId, S) , `kore'ElemVar`(Y:KoreId, S) )) L)
    => ListItem(\equals { S , R } ( `kore'ElemVar`(X, S) , `kore'ElemVar`(Y, S) )) exFactors(L)
  rule exFactors(ListItem(C) L) => exNeeds(ListItem(C)) exFactors(L) [owise]

  // For a sole negated conjunction one false factor suffices. If a factor
  // equates the binder to another variable, choose a different element.
  // Bool and Int have at least two elements. Else require a named witness
  // apart from the other variable's value, as for a floor (witApart).
  rule exBody(Cx, _, _, Th, ListItem(V:KorePattern), ListItem(\not { _:KoreSort } ( P:KorePattern )))
    => pj(wFreeze(Th, ListItem(V)), jHolds)
    requires exDifferent(Cx, Th, V, conjOf(P))
  rule exDifferent(_, _, _, .List) => false
  rule exDifferent(Cx, Th, V:KorePattern, ListItem(\equals { S:KoreSort , _:KoreSort } ( `kore'ElemVar`(X:KoreId, S) , `kore'ElemVar`(Y:KoreId, S) )) L)
    => exOther(Cx, Th, V, `kore'ElemVar`(X, S), `kore'ElemVar`(Y, S), S)
       orElseBool exOther(Cx, Th, V, `kore'ElemVar`(Y, S), `kore'ElemVar`(X, S), S)
       orElseBool exDifferent(Cx, Th, V, L)
  rule exDifferent(Cx, Th, V:KorePattern, ListItem(_) L) => exDifferent(Cx, Th, V, L) [owise]
  rule exOther(Cx, Th, V:KorePattern, A:KorePattern, B:KorePattern, S:KoreSort)
    => (V ==K A andBool V =/=K B andBool B in_keys(Th)) andThenBool
       ((domainSort(cxAt(Cx), S, "BOOL.Bool") orBool domainSort(cxAt(Cx), S, "INT.Int"))
        orElseBool exNamed(Cx, Th:Map [ B ] orDefault noValuation(), S))
  rule exNamed(Cx, P:KorePattern, S:KoreSort) => witApart(cxFa(Cx), P, S, cxSy(Cx), symIds(cxAt(Cx)))
  rule exNamed(_, _, _) => false [owise]
  rule [eqwit-exists-merge]: exScope(Cx, Sg, Stk, Th, Bs, Ks, ListItem(\exists { _:KoreSort } ( `kore'ElemVar`(Z:KoreId, S:KoreSort) , Q:KorePattern )) Cs)
    => exScope(Cx, Sg, Stk, exBind(Th, `kore'ElemVar`(Z, S)), Bs ListItem(`kore'ElemVar`(Z, S)), Ks, conjOf(Q) Cs)
    requires notBool exWit(`kore'ElemVar`(Z, S)) in_keys(Th) andBool notBool `kore'ElemVar`(Z, S) in freeVarsAll(Ks Cs, .Set)
  // Freshen on the actual conflict, including one exposed only after opening
  // an intervening binder (R8B-02, c8111/2). A look ahead at sibling heads
  // misses such a binder in one order. Reserve even a vacuous binder in Bs.
  // \exists Z. Q is \exists V. Q[V/Z] for V written nowhere in Q
  // (the name is no part of what the binder denotes; section 15's t480-binder-renamed argues it),
  // and with V written nowhere in the scope's conjuncts either, the merge's conditions hold at V: V
  // has no mark in Th that the scope could read (Th is the binder's own valuation, jdOf keeps none
  // of it, and every outer variable the scope reads is written in it) and V is free in no other
  // conjunct. So the conjunct is merged under V. The name is section 15's boundName(I), I the least
  // index whose name the scope does not write (elemIndex); the body is renamed by section 15's
  // expand with Z's occurrences read as V, which renames an inner binder of V's name first. The
  // name Z is read at its one sort (freeSorts): Q holding Z free at another sort too, or the
  // renaming not built (an alias left unexpanded), keeps the conjunct as before.
  // Before NAMING3 such a pair of siblings was merged by neither (EQWIT2, below), and the same text
  // with one binder renamed merged both: c7846 answered unsupported:exists-witness where its twin
  // c7847 gave {c} (DECISIONS F1, F2).
  rule [eqwit-exists-apart]: exScope(Cx, Sg, Stk, Th, Bs, Ks, ListItem(\exists { Sx:KoreSort } ( `kore'ElemVar`(Z:KoreId, S:KoreSort) , Q:KorePattern )) Cs)
    => exApart(Cx, Sg, Stk, Th, Bs, Ks, Cs, \exists { Sx } ( `kore'ElemVar`(Z, S) , Q ),
               `kore'ElemVar`(koreIdOf(boundName(elemIndex(writtenNames(Q) |Set writtenAll(Bs Ks Cs), 0))), S))
    requires (exWit(`kore'ElemVar`(Z, S)) in_keys(Th) orBool `kore'ElemVar`(Z, S) in freeVarsAll(Ks Cs, .Set))
     andBool freeSorts(Z, Q) <=Set SetItem(S)
  rule exApart(Cx, Sg, Stk, Th, Bs, Ks, Cs, \exists { Sx:KoreSort } ( `kore'ElemVar`(Z:KoreId, S:KoreSort) , Q:KorePattern ), `kore'ElemVar`(V:KoreId, T:KoreSort))
    => exApartBy(Cx, Sg, Stk, Th, Bs, Ks, Cs, \exists { Sx } ( `kore'ElemVar`(Z, S) , Q ), `kore'ElemVar`(V, T),
                 expand(.Map, .Set, .Map, Z |-> `kore'ElemVar`(V, T), SetItem(V), Q))
  rule exApart(Cx, Sg, Stk, Th, Bs, Ks, Cs, P:KorePattern, _) => exScope(Cx, Sg, Stk, Th, Bs, Ks ListItem(P), Cs) [owise]   // the rule above reaches none
  rule exApartBy(Cx, Sg, Stk, Th, Bs, Ks, Cs, _, V:KorePattern, expd(Q:KorePattern))
    => exScope(Cx, Sg, Stk, exBind(Th, V), Bs ListItem(V), Ks, conjOf(Q) Cs)
  rule exApartBy(Cx, Sg, Stk, Th, Bs, Ks, Cs, P:KorePattern, _, _) => exScope(Cx, Sg, Stk, Th, Bs, Ks ListItem(P), Cs) [owise]
  rule exScope(Cx, Sg, Stk, Th, Bs, Ks, ListItem(C) Cs) => exScope(Cx, Sg, Stk, Th, Bs, Ks ListItem(C), Cs) [owise]
  // A bound variable where a premise is due is a term there, as an application is: unsupported:eq-non-ground; an
  // \exists-bound one is bound too, witnessed or not (exWit). Any other form jdg does not read
  // (\iff, \forall, \next, \rewrites, \floor of no predicate, a set variable, a variable nothing
  // binds) is named by formTicket as at a rule's side (KDRENAME2, k-rust-a8's ruling of 2026-11-30;
  // before, unsupported:eq-non-ground); an application or a \dv keeps unsupported:eq-non-ground.
  rule jdg(_, _, _, Th, `kore'ElemVar`(X:KoreId, S:KoreSort)) => jStop(evStop(unsupported(ticketEqS1())))
    requires `kore'ElemVar`(X, S) in_keys(Th) orBool exWit(`kore'ElemVar`(X, S)) in_keys(Th)
  rule jdg(_, _, _, _, P:KorePattern) => jStop(evStop(unsupported(formTicket(P, ticketEqS1())))) [owise]
  // Slice 3 (KDSIDE3, c1040). \floor{T, S}(P) denotes the whole carrier where [P] is the whole of T's
  // carrier and nothing elsewhere (kk:t746-definedness-equality-membership [ruling] (1)).
  //   - P a predicate: where P holds (a predicate is the whole carrier or nothing).
  //   - P = \iff{T}(A, B): [P] holds the elements in both [A] and [B] or in neither
  //     (kk:t745-propositional-connectives-quantifiers [ruling] (2)), so it is the whole carrier
  //     exactly where [A] = [B]: \equals{T, S}(A, B), a double \not taken off each operand (dropNotNot)
  //     (rule t745-floor-iff-read).
  //   - P a term: [P] is the whole carrier only if no element lies outside it. Its value empty, the
  //     carrier not (kk:t782-unification-world): it fails. Its value V one term: it fails where the
  //     text names a witness, a constant W of T, which has an element (someIn), V and W each one
  //     element (termsValuesWhy) and apart (match): W's element is outside [P] (rule
  //     t746-floor-term-read). Any witness does, so the walk over the text's symbols is an or. Where
  //     none does, [P] may be the whole of a one-element carrier, which the text alone does not decide
  //     here: the form's ticket stands.
  // \iff of two predicates: both hold or neither (t745 (2)). \forall X:T. B: as predRead reads it,
  // where X is not free in B once each \ceil of X is \top (ceilVarTop), the body.
  rule jdgFloor(true, Cx, Sg, Stk, Th, _, _, P:KorePattern) => jdg(Cx, Sg, Stk, Th, P)
  rule [t745-floor-iff-read]: jdgFloor(false, Cx, Sg, Stk, Th, S1:KoreSort, S2:KoreSort, \iff { _:KoreSort } ( A:KorePattern , B:KorePattern ))
    => jdg(Cx, Sg, Stk, Th, \equals { S1 , S2 } ( dropNotNot(A) , dropNotNot(B) ))
  rule jdgFloor(false, Cx, Sg, Stk, Th, S1:KoreSort, S2:KoreSort, P:KorePattern)
    => floorTerm(Cx, S1, readStop(ev(Cx, Sg, Stk, Th, P)), \floor { S1 , S2 } ( P )) [owise]
  rule floorTerm(_, _, E, _) => jStop(E) requires notBool isValue(E)
  rule floorTerm(_, _, vals(.List), _) => jFails
  rule floorTerm(Cx, T:KoreSort, vals(ListItem(V:KorePattern)), F:KorePattern)
    => floorWit(witApart(cxFa(Cx), V, T, cxSy(Cx), symIds(cxAt(Cx))), F)   // an orBool over the symbols, in the text's order (symIds, section 2)
  rule floorTerm(_, _, _, F:KorePattern) => jStop(evStop(unsupported(formTicket(F, ticketEqS1())))) [owise]
  rule [t746-floor-term-read]: floorWit(true, _) => jFails
  rule floorWit(false, F:KorePattern) => jStop(evStop(unsupported(formTicket(F, ticketEqS1()))))
  rule witApart(_, _, _, _, .List) => false
  rule witApart(Fa, V:KorePattern, T:KoreSort, Sy, ListItem(F:KoreSymbolId) Fs) => witIs(Fa, V, T, F, Sy:Map [ F ] orDefault 0) orElseBool witApart(Fa, V, T, Sy, Fs)
  rule witApart(Fa, V:KorePattern, T:KoreSort, Sy, ListItem(_) Fs) => witApart(Fa, V, T, Sy, Fs) [owise]
  rule witIs(Fa, V:KorePattern, T:KoreSort, F:KoreSymbolId, sym(.KoreSortVars, .KoreSorts, R:KoreSort, _:Bool))   // either keyword (KEYWORD-UNREAD)
    => R ==K T andThenBool witAt(Fa, V, `kore'App`(F, .KoreSorts, .KorePatterns))
  rule witIs(_, _, _, _, _) => false [owise]
  rule witAt(Fa, V:KorePattern, W:KorePattern)
    => someIn(Fa, W) ==K noWhy andBool termsValuesWhy(Fa, ListItem(V) ListItem(W)) ==K noWhy andBool match(Fa, V, W) ==K apart
  rule jdgIff(true, Cx, Sg, Stk, Th, \iff { _:KoreSort } ( P:KorePattern , Q:KorePattern ))
    => jAnd(jOr(jNotAt(Th, P, jdg(Cx, Sg, Stk, Th, P)), jdg(Cx, Sg, Stk, Th, Q)), jOr(jNotAt(Th, Q, jdg(Cx, Sg, Stk, Th, Q)), jdg(Cx, Sg, Stk, Th, P)))
  rule jdgIff(_, _, _, _, _, P:KorePattern) => jStop(evStop(unsupported(formTicket(P, ticketEqS1())))) [owise]
  rule jdgForall(true, Cx, Sg, Stk, Th, B:KorePattern, _) => jdg(Cx, Sg, Stk, Th, B)
  rule jdgForall(false, _, _, _, _, _, P:KorePattern) => jStop(evStop(unsupported(formTicket(P, ticketEqS1()))))
  rule jdgOr(_, _, _, _, .KorePatterns) => jFails
  rule jdgOr(Cx, Sg, Stk, Th, `kore'Patterns`(P:KorePattern, Ps:KorePatterns)) => jOr(jdg(Cx, Sg, Stk, Th, P), jdgOr(Cx, Sg, Stk, Th, Ps))

  // Two value sets compared. Each term must denote one element where the verdict rests on it
  // (termsValuesWhy); two terms are one element where they match (the same ground term), two
  // where they are apart (section 4).
  rule sameSets(_, E1, E2) => jStop(worseEv(E1, E2)) requires notBool isValue(E1) andBool notBool isValue(E2)
  rule sameSets(_, E1, E2) => jStop(E1) requires notBool isValue(E1) andBool isValue(E2)
  rule sameSets(_, E1, E2) => jStop(E2) requires isValue(E1) andBool notBool isValue(E2)
  rule sameSets(_, vals(.List), vals(.List)) => jHolds
  // Against the empty set only V's existence is read (someIn, section 3; KDEFAULTS's t464 rule).
  rule sameSets(Fa, vals(.List), vals(ListItem(V:KorePattern))) => noneOf(someIn(Fa, V))
  rule sameSets(Fa, vals(ListItem(V:KorePattern)), vals(.List)) => noneOf(someIn(Fa, V))
  rule sameSets(Fa, vals(ListItem(V1:KorePattern)), vals(ListItem(V2:KorePattern))) => sameTerms(Fa, V1, V2)
  rule sameSets(_, _, _) => jStop(evStop(unsupported(ticketEqS1()))) [owise]
  rule inSets(Fa, E1, E2) => sameSets(Fa, E1, E2) requires notBool isValue(E1) orBool notBool isValue(E2)
  rule inSets(_, vals(.List), vals(_)) => jFails
  rule inSets(_, vals(ListItem(_)), vals(.List)) => jFails
  rule inSets(Fa, vals(ListItem(V1:KorePattern)), vals(ListItem(V2:KorePattern))) => sameTerms(Fa, V1, V2)
  rule inSets(_, _, _) => jStop(evStop(unsupported(ticketEqS1()))) [owise]
  rule ceilOf(_, E) => jStop(E) requires notBool isValue(E)
  rule ceilOf(_, vals(.List)) => jFails
  rule ceilOf(Fa, vals(ListItem(V:KorePattern))) => someOf(someIn(Fa, V))   // existence only (someIn)
  rule ceilOf(_, _) => jStop(evStop(unsupported(ticketEqS1()))) [owise]
  // One comparison before and after evaluation. Equal decoded strings
  // at the same sort are one pattern even without a literal sentence
  // (t405 (11)). Otherwise ask the domain, including MInt width and
  // residue (t427) and Float data and format (t90). Equal arguments
  // give equal sets at the same symbol instance by pointwise extension.
  // Failure proves no difference. No variable is bound by this test.
  rule sameReadTerm(At, P:KorePattern, Q:KorePattern) => P ==K Q orElseBool sameReadBy(At, P, Q)
  rule [collwrite2-same-decoded-dv]: sameReadBy(At, \dv { S:KoreSort } ( L:KoreString ), \dv { S } ( M:KoreString ))
    => readDvMatch(At, S, L, M) ==K matched(.Map)
  rule sameReadBy(At, `kore'App`(F:KoreSymbolId, Ss:KoreSorts, Ps:KorePatterns), `kore'App`(F, Ss, Qs:KorePatterns))
    => sameReadArgs(At, Ps, Qs)
  rule sameReadBy(_, _, _) => false [owise]
  rule sameReadArgs(_, .KorePatterns, .KorePatterns) => true
  rule sameReadArgs(At, `kore'Patterns`(P:KorePattern, Ps:KorePatterns), `kore'Patterns`(Q:KorePattern, Qs:KorePatterns))
    => sameReadTerm(At, P, Q) andThenBool sameReadArgs(At, Ps, Qs)
  rule sameReadArgs(_, _, _) => false [owise]
  // Map lookups also carry non-pattern markers. Only patterns have a value spelling.
  rule sameBinding(At, P:KorePattern, Q:KorePattern) => sameReadTerm(At, P, Q)
  rule sameBinding(_, P, Q) => P ==K Q [owise]
  rule sameTerms(Fa, V1:KorePattern, V2:KorePattern) => jHolds requires sameReadTerm(cxAtOf(Fa), V1, V2)
  // \in(P, Q) is \ceil(\and(P, Q)) (kk:t746-definedness-equality-membership (1)): where both sides
  // evaluate to one term V it is \ceil(V), which holds exactly where V denotes an element, so V's
  // existence is read (someIn), as ceilOf reads it, and not V ==K V alone, which is \equals's answer
  // (one pattern denotes one set, empty or not; DEEPREVIEW K137, K29-01). An element variable as P
  // is left to inSets: its value is the element the valuation gives, whose own existence its
  // binding carries (looseOf), so \in(X, Q) at Q's value Th[X] holds.
  // EQORD round 2 (ledger (37)): so is an element variable as Q. \in(P, Q) is \ceil(\and(P, Q)) and
  // \and is commutative (t746 (1)), so \in(P, X) and \in(X, P) denote one set at every valuation; a
  // premise or requires is no equation axiom's conclusion of kk:t12's form, where alone a8's ruling
  // of 2026-12-14 (corrected the same day) makes operand order positional. Where both evaluate to
  // one term it is X's value, whose existence X's binding carries in either position. Before,
  // \in(h(), X) asked someIn of h()'s value where \in(X, h()) did not, and answered
  // unsupported:unstated-fact where its twin gives a conditioned final
  // (native/controls/c11790-in-variable-first-function-unvalued against
  // c11791-in-variable-second-function-unvalued). The alternative, the first operand alone
  // (mutation in-variable-written-order), is kore.k before this change.
  rule isElemVar(`kore'ElemVar`(_:KoreId, _:KoreSort)) => true
  rule isElemVar(_) => false [owise]
  rule [t746-in-same-term-defined]: inSetsAt(false, Fa, vals(ListItem(V1:KorePattern)), vals(ListItem(V2:KorePattern))) => someOf(someIn(Fa, V1))
    requires sameReadTerm(cxAtOf(Fa), V1, V2)
  rule inSetsAt(_, Fa, E1, E2) => inSets(Fa, E1, E2) [owise]
  rule sameTerms(Fa, V1:KorePattern, V2:KorePattern) => gateJd(termsValuesWhy(Fa, ListItem(V1) ListItem(V2)), statedDifference(match(Fa, V1, V2), Fa, V1, V2))
    requires notBool sameReadTerm(cxAtOf(Fa), V1, V2)
  // t746 (1). A stated negated equality holds at every valuation. Use it only
  // when one substitution reproduces BOTH normalized operands, with the exact
  // symbol instances and every repeated variable checked by substitution.
  // fcPlain limits the comparison to ground application trees. termsValuesWhy
  // above checks each node for one value, hence each substituted subterm denotes
  // an element and the unequal sets are disjoint even for the membership caller.
  rule differences(At) => listOr(At:Map [ differencesKey ] orDefault .List, .List)
  rule statedDifference(undecided(_), Fa, U:KorePattern, W:KorePattern) => jFails
    requires differencesKey in_keys(cxAtOf(Fa)) andThenBool fcPlain(Fa, U) andThenBool fcPlain(Fa, W)
     andThenBool differsAt(cxAtOf(Fa), differences(cxAtOf(Fa)), U, W)
  rule statedDifference(M, _, _, _) => sameOne(M) [owise]
  rule differsAt(At, ListItem(\equals { _:KoreSort , _:KoreSort } ( A:KorePattern , B:KorePattern )) L, U:KorePattern, W:KorePattern)
    => differenceInstance(At, diffBindings(B, W, diffBindings(A, U, .Map)), A, B, U, W)
       orElseBool differenceInstance(At, diffBindings(B, U, diffBindings(A, W, .Map)), A, B, W, U)
       orElseBool differsAt(At, L, U, W)
  rule differsAt(_, _, _, _) => false [owise]
  rule differenceInstance(At, Th, A:KorePattern, B:KorePattern, U:KorePattern, W:KorePattern)
    => sameReadTerm(At, subst(Th, A), U) andBool sameReadTerm(At, subst(Th, B), W)
  // Propose bindings by position only. A conflict or a different head cannot
  // pass the subsequent check against the two whole terms.
  rule diffBindings(`kore'ElemVar`(X:KoreId, S:KoreSort), P:KorePattern, Th) => Th:Map [ `kore'ElemVar`(X, S) <- P ]
  rule diffBindings(`kore'App`(_:KoreSymbolId, _:KoreSorts, Ps:KorePatterns), `kore'App`(_:KoreSymbolId, _:KoreSorts, Qs:KorePatterns), Th)
    => diffArguments(Ps, Qs, Th)
  rule diffBindings(_, _, Th) => Th [owise]
  rule diffArguments(`kore'Patterns`(P:KorePattern, Ps:KorePatterns), `kore'Patterns`(Q:KorePattern, Qs:KorePatterns), Th)
    => diffArguments(Ps, Qs, diffBindings(P, Q, Th))
  rule diffArguments(_, _, Th) => Th [owise]
  // A term known to denote one element is not empty (someOf holds, noneOf fails); otherwise the
  // verdict rests on the missing fact. gateJd(W, J): J where the terms are known to be one element
  // each, the missing fact's answer otherwise.
  rule someOf(noWhy) => jHolds
  rule someOf(why(A:Answer)) => jStop(evStop(A))
  rule noneOf(noWhy) => jFails
  rule noneOf(why(A:Answer)) => jStop(evStop(A))
  rule gateJd(noWhy, J) => J
  rule gateJd(why(A:Answer), _) => jStop(evStop(A))

  // ---------------------------------------------------------------- 8. readings and ends
  //
  // An open point is open only where its readings give different ends (../SCHEMA.md 2.3,
  // `open`). The run forks on no open point's readings: a fork (fork, branch) is of one reading,
  // a mark the rest of its branch is under (pResid, pNarrow; evNeeds is made by these alone, section
  // 7; a branch of a split, section 5b, drops the marks of the others, branchSg below), and its end
  // is the end (endsOf).
  // The parameters:
  //   pNum(I, Id): the number of the equation axiom at place I, whose marks leave it open:
  //     Id kk:t409-priority-not-numeral (a priority attribute of another form; its readings
  //     unread-is-50, unstated and as-integer, kk:t409 [ruling.kore], read of the equation by its
  //     reason (6)). Its values are numbers, one of each class (numReadings), each set in turn
  //     while the application is valued (classVals, section 7), not forked on. Marks stating two or more numbers
  //     (kk:t410-two-priority-attributes, kk:t425-eq-owise-beside-another-priority) take the
  //     registry's decided defaults, the least candidate, and fork on none (eqDecidedNum, section 6);
  //   (pNonExec, kk:t214-eq-nonexec-owise's fork, is gone since KD-DECIDE4: the registry decides
  //     the point, in-order, and valued computes it, nonExecInOrder, section 7;)
  //   pBlocks: kk:t03-applied-rule-blocks's applied-blocks (true) or undefined-rhs-does-not-block
  //     (false), one reading for the text. Only a hypothesis fixes it (section 14); with none the
  //     run takes the registry's decided default, applied-blocks (blocksDefault, at the step's
  //     stepEmpty), and no fork is made on it.
  rule withParam(Sg, pNum(I, Id), R) => (Sg:Map [ pNum(I, Id) <- R ])::Map [ pAnyNum <- I ]
  rule withParam(Sg, pNarrow(I, Id, _), R) => (Sg:Map [ pLive(I, Id) <- R ])::Map [ pAnyNum <- I ]
  rule withParam(Sg, Pm, R) => Sg:Map [ Pm <- R ] [owise]
  rule entryOf(pNum(_, Id)) => Id
  rule entryOf(pBlocks) => appliedBlocks()
  rule entryOf(pTotalAttr) => "kk:t464-total-attribute-alone"
  rule entryOf(pInjectiveAttr) => "kk:t493-injective-attribute-alone"
  rule entryOf(pCtorAttr) => ctorAlone()
  rule entryOf(pRootInexact) => "kk:t843-float-root-inexact"
  rule entryOf(pResid(_)) => "kk:t13-fn-no-equation"   // a residual's entry is the run's mark, not read
  rule entryOf(pLive(_, Id)) => Id
  rule entryOf(pNarrow(_, Id, _)) => Id
  rule withReading(begin(Cx, Rs, Sg, P:KorePattern), Pm, R) => begin(Cx, Rs, markLogged(withParam(Sg, Pm, R), Pm, R, condsOf(Sg)), P)
  rule withReading(explore(Cx, Rs, Sg, Q, Seen, Fs, FL), Pm, R) => explore(Cx, Rs, markLogged(withParam(Sg, Pm, R), Pm, R, condsOf(Sg)), Q, Seen, Fs, FL)

  // A fork's mark is its branch's (k-rust-a8's ruling of 2026-12-02, SOUNDNESS, lane PRESID). The
  // readings Sg are one Map for the whole search, and a fork's state is explore(.., T Q, ..): the
  // queue Q holds the states of the other branches of a split (section 5b: a state under conditions,
  // cst, stands for the models where its conditions hold). A mark (pResid's, a residual's
  // definedness; pNarrow's, the live classes of an open number, kept as pLive) is made by evaluating
  // a ground application under the state's conditions, and the evaluation reads the conditions only
  // through their predicates (an equation's premise, premCondAt; a residual's \ceil, ceilHeld): what
  // it records is true in every model of those predicates, and only there. At c27 (rule
  // [t423-eq-premise-split]) k(a) is t13's residual under \not(P) and b under P: a mark made under
  // \not(P), acting under P, applies a fact where it is false. So each mark is logged with the
  // predicates of the state it was made under (markLogged; a mark made before any split, under no
  // condition, with none), and where the search takes up a state under conditions C (the two rules of
  // section 5b that read a cst, branchSg) the logged marks are dropped and only those whose
  // predicates C's include are set again (markHolds): a mark made in a state is set in that state
  // (the fork explores it again) and in every state reached from it, whose predicates carry its own
  // (condSuccs, condCarry, dropCeils, condUnder, condsWith only add), and in no sibling branch, whose
  // predicates carry the split's other side. The marks are listed, never read off the Map's keys, so
  // no order of keys is read. pAnyNum, which a hypothesis's pNum also writes, is not dropped: a
  // second open number anywhere in the run stays unsupported:eq-non-ground (a ticket, never a value).
  rule markLog(Sg) => {Sg [ pMarkLog ] orDefault .List}:>List
  rule predsOf(conds(_, Ps, _, _)) => Ps
  rule predsOf(_) => .List [owise]
  rule markKey(pNarrow(I, Id, _)) => pLive(I, Id)   // the key withParam writes the reading under
  rule markKey(Pm) => Pm [owise]
  rule markLogged(Sg, Pm, R, C) => Sg:Map [ pMarkLog <- markLog(Sg) ListItem(markAt(Pm, R, predsOf(C))) ]
  // [presid-branch-scope]: a mark holds in a state whose predicates include those it was made under.
  rule [presid-branch-scope]: markHolds(Ps, Ps0) => listHasAll(Ps, Ps0)
  rule branchSg(Sg, C) => marksKept(marksDropped(Sg:Map [ pCond <- C ], markLog(Sg)), markLog(Sg), predsOf(C))
  rule marksDropped(Sg, .List) => Sg
  rule marksDropped(Sg, ListItem(markAt(Pm, _, _)) L) => marksDropped(removeAll(Sg, SetItem(markKey(Pm))), L)
  rule marksDropped(Sg, ListItem(_) L) => marksDropped(Sg, L) [owise]
  rule marksKept(Sg, .List, _) => Sg
  rule marksKept(Sg, ListItem(markAt(Pm, R, Ps0)) L, Ps) => marksKept(markKept(markHolds(Ps, Ps0), Sg, Pm, R), L, Ps)
  rule marksKept(Sg, ListItem(_) L, Ps) => marksKept(Sg, L, Ps) [owise]
  rule markKept(true, Sg, Pm, R) => Sg:Map [ markKey(Pm) <- R ]
  rule markKept(false, Sg, _, _) => Sg
  // Every mark of every branch, as the readings held them before PRESID: read only where the run
  // ends with its finals (names-no-datum, an observation that decides no end), whose finals are
  // every branch's, each holding only its own branch's residuals.
  rule marksAll(Sg) => marksAllBy(Sg, markLog(Sg))
  rule marksAllBy(Sg, .List) => Sg
  rule marksAllBy(Sg, ListItem(markAt(Pm, R, _)) L) => marksAllBy(markKept(true, Sg, Pm, R), L)
  rule marksAllBy(Sg, ListItem(_) L) => marksAllBy(Sg, L) [owise]

  // The numbers an equation's open number may have, as far as they part the run. The value of f
  // reads an equation's number only through its order against the numbers of f's other equation
  // axioms (the walk, section 7; kk:t12-eq-priority-owise [ruling.kore]: only f's own equations
  // restrict), so one number of each class of that order stands for the class. The one open form
  // is t409's (numOpen; t410's and t425's take their decided defaults, eqDecidedNum, section 6).
  //
  // kk:t409-priority-not-numeral's decided default (KDROWS3; k-rust-a8's ruling (A), 2026-11-27:
  // the no-hypothesis run is the decision): parameter priority-not-a-numeral, policy
  // nonnegative-numeral-else-unstated (rel64). A sign and digits naming a non-negative integer are
  // read as that integer where the marks are classified ([t409-nonnegative-numeral-as-integer],
  // section 1), so they never reach this rule; at every other form the policy picks
  // kk:t409-priority-not-numeral#unstated, this rule. An attribute indicating a priority that states no
  // natural number gives its axiom a number no sentence names, and each interpretation fixes one;
  // a rank is a natural number (kk:t02-step-successors [ruling.kore] (1)). So the numbers the
  // equation may have are every natural number, and one of each class of the order against f's
  // other numbers stands for the class: below the least sibling number q1 (q1 - 1, where q1 is
  // above 0), each sibling number, one between two that leave a gap, and one above the largest;
  // and 0, the least natural number, which is of the first class or q1 itself, so that an equation
  // with no sibling still has one number to run at. These are interpretations of one reading, not
  // readings: their values combine at the application (rule [t409-unstated-ends], section 7),
  // never as the readings of an open point. Computed in every run, the strict run included; no hypothesis
  // of t409 is read. The alternatives are edits of this rule: unread-is-50 (50, or 200 where
  // owise{}() stands; t409-unread-is-50-taken) and as-integer where the policy picks unstated (the
  // signed integer the argument states, below 0 at a minus sign and digits not all zeros, the one
  // signed form that reaches this rule; t409-as-integer-taken, which asIntOf serves, read by no
  // rule of kore.k as written).
  rule [t409-unstated]: numReadings(eqn(I, F:KoreSymbolId, Ts:KorePatterns, P:KorePattern, Q:KorePattern, As), Es, Sg)
    => allInts(classes(sortInts(siblingNums(eqn(I, F, Ts, P, Q, As), Es, Sg), .List)) ListItem(0), .List)
  rule addInt(Acc, I) => #if I in Acc #then Acc #else Acc ListItem(I) #fi
  rule allInts(.List, Acc) => Acc
  rule allInts(ListItem(I:Int) L, Acc) => allInts(L, addInt(Acc, I))
  rule allInts(ListItem(_) L, Acc) => allInts(L, Acc) [owise]
  rule siblingNums(_, .List, _) => .List
  rule siblingNums(E:EqAx, ListItem(E2:EqAx) Es, Sg) => siblingNums(E, Es, Sg) requires placeOf(E2) ==Int placeOf(E)
  rule siblingNums(E:EqAx, ListItem(E2:EqAx) Es, Sg) => ListItem(eqNumber(E2, Sg)) siblingNums(E, Es, Sg) requires placeOf(E2) =/=Int placeOf(E)
  rule siblingNums(E:EqAx, ListItem(_) Es, Sg) => siblingNums(E, Es, Sg) [owise]
  rule sortInts(.List, Acc) => Acc
  rule sortInts(ListItem(I:Int) L, Acc) => sortInts(L, insertInt(I, Acc))
  rule sortInts(ListItem(_) L, Acc) => sortInts(L, Acc) [owise]
  rule insertInt(I, .List) => ListItem(I)
  rule insertInt(I, ListItem(J:Int) L) => #if I <Int J #then ListItem(I) ListItem(J) L
                                          #else #if I ==Int J #then ListItem(J) L #else ListItem(J) insertInt(I, L) #fi #fi
  rule insertInt(I, ListItem(J) L) => ListItem(J) insertInt(I, L) [owise]
  rule classes(.List) => .List
  rule classes(ListItem(Q:Int) Qs) => #if Q >Int 0 #then ListItem(Q -Int 1) #else .List #fi between(ListItem(Q) Qs)
  rule classes(ListItem(_) Qs) => classes(Qs) [owise]
  rule between(.List) => .List
  rule between(ListItem(Q:Int)) => ListItem(Q) ListItem(Q +Int 1)
  rule between(ListItem(Q:Int) ListItem(R:Int) Rs)
    => ListItem(Q) #if Q +Int 1 <Int R #then ListItem(Q +Int 1) #else .List #fi between(ListItem(R) Rs)
  rule between(_) => .List [owise]
  // as-integer's number: one priority attribute whose argument is a sign and digits. Only a minus
  // sign and digits naming a negative integer reach it (a non-negative signed form is nums, section
  // 1), so signedIntOf's "+" case is not reached under t409-as-integer-taken; it is kept so that
  // asIntOf states as-integer's whole reading.
  rule asIntOf(ListItem(`kore'App`(F:KoreSymbolId, .KoreSorts, `kore'Patterns`(S:KoreString, .KorePatterns))) L)
    => signedInt(attrText(S)) asIntOf(L)   // the decoded argument (attrText; COLLWRITE4)
    requires F ==K #token("priority", "KoreId")
  rule asIntOf(ListItem(_) L) => asIntOf(L) [owise]
  rule asIntOf(.List) => .List
  rule signedInt(S) => signedIntOf(substrString(S, 0, 1), substrString(S, 1, lengthString(S))) requires lengthString(S) >=Int 2 andBool digitsOnly(substrString(S, 1, lengthString(S)))
  rule signedInt(_) => .List [owise]   // H0b: one #if over the same tests before, dispatched by rule so no String2Int stands in an operand a backend may skip
  // signedInt passes D digits only; the head is total, so its equations state String2Int only there
  // (no value off INT's syntax, kk:t466-string-int-conversions-off-syntax), and elsewhere no integer is read.
  rule signedIntOf(C, D) => ListItem(0 -Int String2Int(D)) requires C ==String "-" andBool digitsOnly(D)
  rule signedIntOf(C, D) => ListItem(String2Int(D)) requires C ==String "+" andBool digitsOnly(D)
  rule signedIntOf(_, _) => .List [owise]

  // The end of a fork (section 5, fork, branch): the end of the run under the parameter's one
  // reading. Every fork is of one reading (evNeeds is made by residual's pResid and by
  // classesLive's pNarrow, section 7, each with one reading), so no fork compares ends: t409's
  // classes are interpretations of one reading, combined at the application (numNeedBy,
  // classesAt, rule [t409-unstated-ends], section 7), and no other point forks (the registry
  // decides t410, t425, t214, t03). Before KDRESID3 endsOf also combined the ends of several
  // readings (endsBy, constEnds, and their comparison by what the ends denote); no run reached it
  // once t409's fork was gone (KDROWS3c), and it was deleted; its Facts argument, which only that
  // comparison read, went with branch's rule for a second reading (KDRESID4). The classes of a t409
  // rule's number are compared by a comparison of their own, local to orderEnds (section 5).
  // No model is an end (../SCHEMA.md 2.3, nomodel); the ids a kept no model carries are the union
  // of every class's, where each class's is settled, else none (NOMODEL, NOMODELSET).

  // A residual's mark (pResid, section 7, residual) is one reading, no open point: the run under
  // it is the run, and its end the end.
  rule endsOf(pResid(_), ListItem(E:RunEnd)) => E
  rule endsOf(pNarrow(_, _, Ds), ListItem(E:RunEnd)) => narrowEnd(E, Ds)
  // The [owise] rule is no reading, a totality guard; no decided input reaches it. endsOf's one
  // caller is branch's rule (section 5), which passes the fork's Pm and endsInOrder of one RunEnd,
  // a List of one RunEnd (endInOrder is total at RunEnd), since that rule matches only where no
  // reading is left. Pm is that of an evNeeds(Pm, _) the run stopped at (begun, stepAt), and an
  // evNeeds is made in two places alone: residual, whose Pm is pResid(..), and classesLive, whose
  // Pm is narrowParam(E, ..) at E:EqAx, whose one constructor is eqn, so pNarrow(..). Every other
  // rule (needsOf, worseEv, classesAt, the evaluation's combinations) passes an evNeeds on as it
  // is. So the two rules above cover every input; a fork of two or more readings stops at branch
  // before endsOf, and a Param of another kind would need an evNeeds no rule makes.
  rule endsOf(_, _) => stopEnd(unsupported(ticketEndsUndecided())) [owise]
  rule narrowEnd(E, ListItem(D:RunEnd) Ds) => keptEnd(D, Ds ListItem(E)) requires isNoModelEnd(E)
  rule narrowEnd(E, _) => E [owise]
  rule isNoModelEnd(noModelEnd) => true
  rule isNoModelEnd(noModelEndAt(_)) => true
  rule isNoModelEnd(_) => false [owise]

  // ---------------------------------------------------------------- NOMODEL
  // k-rust-a8's ruling (a), 2026-11-25. Where every class of t409's number ends in no model (at
  // the application, classesAt, or the left-out classes beside the live ones', narrowEnd), the
  // end kept is no model. Its ids are a function of the set of the classes' ends, not of the order
  // they ran in: where every class reaches a settled no model, nomodel of the union of the classes'
  // ids (noModelEndAt(Ids); k-rust-a8's ruling of 2026-12-01, NOMODELSET: each class is an
  // interpretation, every one leaves the text without a model, and the class decides which entry
  // rules it, so each of those entries is a reason and the end names them all, compared as a set;
  // native/controls/c129-t409-nomodel-ids-differ: {t210, t836}); where some class's no model is
  // named by no settled entry (noModelEnd), the interim unsupported:eq-no-model (noModelAnswer), since that
  // class's reason has no id to put in the set. Before NOMODELSET two different ids gave the
  // interim too. keptEnd of another end is it. Where the classes are a rule's (orderEnds), L holds
  // only the classes that reached no model, the others' finals being stated under the hypothesis
  // of a model (section 5).
  rule keptEnd(noModelEndAt(Ids:Set), L) => noModelKept(Ids, L)
  rule keptEnd(E, _) => E [owise]
  rule noModelKept(Ids:Set, .List) => noModelEndAt(Ids)
  rule [nomodel-classes-union]: noModelKept(Ids:Set, ListItem(noModelEndAt(Ids2:Set)) L) => noModelKept(Ids |Set Ids2, L)
  rule noModelKept(_, _) => noModelEnd [owise]
endmodule
