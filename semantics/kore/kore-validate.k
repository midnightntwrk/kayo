requires "kore-decls.k"

module KORE-NATIVE-VALIDATE
  imports KORE-NATIVE-DECLS

  // ---------------------------------------------------------------- answers

  // The declared ends (kink's, FLOW.toml [[end]]). done(_), open(_), nomodel(_), unwritable(_, _)
  // and undetermined(_) finish (answerFinished): an open answer is a named silence, a nomodel one an
  // inconsistency a settled entry rules, an unwritable one a value of a sort the signature names no
  // symbol to write, an undetermined one finals the text's models disagree on. refused(_), a
  // ruled refusal, and unsupported(_), a construct not read yet, each refuse at an end of its own,
  // so no reason's form tells them apart. The reason is the id or ticket, a String. No answer: no class.
  // Every done(Fs) finishes (../SCHEMA.md 2.3): Fs states the end in full, and a final holding an
  // application whose value the text names none of (a residual or an unnamed value, section 7) is
  // a complete answer, the term denoting that value.
  // names-no-datum, a comparison property and no end: answerNamesNoDatum holds at a done(Fs) whose
  // every final holds an element no datum names (finalsNameNoDatum, section 5, into the cell
  // <namesNoDatum>). Such a final is compared as any other; the mark only explains a difference
  // from an answer naming a datum there, one interpretation of the application. No [[end]] names
  // it (FLOW.toml), so it decides no class.
  rule answerNamesNoDatum(<kore> <answer> done(_) </answer> <namesNoDatum> noDatum(B) </namesNoDatum> ... </kore>) => B
  rule answerNamesNoDatum(_) => false [owise]
  rule answerFinished(<kore> <answer> done(_) </answer> ... </kore>) => true
  rule answerFinished(<kore> <answer> open(_) </answer> ... </kore>) => true
  rule answerFinished(<kore> <answer> nomodel(_) </answer> ... </kore>) => true
  rule answerFinished(<kore> <answer> unwritable(_, _) </answer> ... </kore>) => true
  rule answerFinished(<kore> <answer> undetermined(_) </answer> ... </kore>) => true
  rule answerFinished(_) => false [owise]
  rule answerRefused(<kore> <answer> refused(_) </answer> ... </kore>) => true
  rule answerRefused(_) => false [owise]
  rule answerUnsupported(<kore> <answer> unsupported(_) </answer> ... </kore>) => true
  rule answerUnsupported(_) => false [owise]
  rule answerReason(<kore> <answer> refused(R) </answer> ... </kore>) => R
  rule answerReason(<kore> <answer> unsupported(T) </answer> ... </kore>) => T
  // The facts of an end, read by kink-flow's [[end]] `facts` (FLOW.toml, whose comment states the
  // contract): reported beside the end, never compared, so they decide no class and no verdict.
  // answerKind names the answer cell's constructor, answerFinalCount the number of finals of a
  // done(Fs), answerPoint the String an answer names: the ticket of an unsupported(T), the entry of
  // a refused(Id), an unwritable(S, E) or an undetermined(E). Every unsupported answer carries its
  // ticket (section 10, TICKETS.toml), so it is "ticket" and none is "unsupported". An open(Ids)
  // holds a Set of ids, which no rule here takes apart (no rule of kore.k matches a Set pattern,
  // FLOW.toml [spec]), so its point is "". "stuck" is a cell holding no answer of these forms
  // (a8's ruling of 2026-12-04, ANSWERFACTS: refused, unwritable and undetermined are kinds).
  rule answerKind(<kore> <answer> done(_) </answer> ... </kore>) => "finals"
  rule answerKind(<kore> <answer> nomodel(_) </answer> ... </kore>) => "nomodel"
  rule answerKind(<kore> <answer> unsupported(_) </answer> ... </kore>) => "ticket"
  rule answerKind(<kore> <answer> open(_) </answer> ... </kore>) => "open-point"
  rule answerKind(<kore> <answer> refused(_) </answer> ... </kore>) => "refused"
  rule answerKind(<kore> <answer> unwritable(_, _) </answer> ... </kore>) => "unwritable"
  rule answerKind(<kore> <answer> undetermined(_) </answer> ... </kore>) => "undetermined"
  rule answerKind(_) => "stuck" [owise]
  rule answerFinalCount(<kore> <answer> done(Fs) </answer> ... </kore>) => size(Fs)
  rule answerFinalCount(_) => 0 [owise]
  rule answerPoint(<kore> <answer> unsupported(T) </answer> ... </kore>) => T
  rule answerPoint(<kore> <answer> refused(Id) </answer> ... </kore>) => Id
  rule answerPoint(<kore> <answer> unwritable(_, E) </answer> ... </kore>) => E
  rule answerPoint(<kore> <answer> undetermined(E) </answer> ... </kore>) => E
  rule answerPoint(_) => "" [owise]

  // The tickets of an unsupported answer.
  //   Section 10's tickets: a construct a later slice reads, each its own ticket (section 10,
  //     native/TICKETS.toml): \mu, \nu, \left-assoc, \right-assoc (but one operand at a symbol or
  //     an alias declared binary, read as its operand: kk:t691-assoc-chain (1)(e); at an undeclared head or
  //     sort arguments that fail, judged as the bare application), a string literal as a pattern,
  //     an alias sentence; and what the step meets beyond slice 1 ("the step"). A claim sentence is
  //     read since CLAIM (kk:t692-claim-sentence (2): no axiom of the theory).
  //   unsupported:invalid-start-guard: no answer since L2. Within the reader it carries a $MODULE no module of the text
  //     has, which the verdict answers refused(kk:t462-requested-module-absent) since INTEG-E ("the
  //     theory of $MODULE"); a start that is no valid pattern of the theory, which it answered until
  //     L2, is refused by kk:t463-start-not-valid-pattern (stepFrom's sortChecked, rule
  //     t463-start-refused).
  //   unsupported:unstated-fact: the step needs a fact of the symbols that no sentence of the text
  //     states and no entry names ("the step", below).
  // Section 10's tickets share no answer: each construct answers its
  // own whole name, compared as a whole (k-rust-a8, ticket H0b).
  rule ticketUnruled() => "unsupported:invalid-start-guard"

  // The entries whose rulings refuse a text, one per class of validity condition.
  rule rawLiteral()           => "kk:t492-raw-non-ascii-literal"
  rule rawControlLiteral()    => "kk:t807-string-literal-control-character"
  rule duplicateDeclaration() => "kk:t414-duplicate-declaration"
  rule variableBinding()      => "kk:t418-variable-binding"
  rule importOrder()          => "kk:t415-import-order"
  rule undeclaredInScope()    => "kk:t416-undeclared-in-scope"
  rule undeclaredUse()        => "kk:t417-undeclared-use"
  rule illSorted()            => "kk:t412-ill-sorted-application"
  rule aliasSentence()        => "kk:t419-alias-sentence"
  rule assocChain()           => "kk:t691-assoc-chain"
  // The entries whose rulings refuse a request of a valid text (k-rust-a8's ruling (a), MAINMOD).
  rule requestedModuleAbsent() => "kk:t462-requested-module-absent"
  rule startNotValidPattern()  => "kk:t463-start-not-valid-pattern"
  rule stringLiteralPattern()  => "kk:t751-string-literal-pattern"

  // ---------------------------------------------------------------- the order of the checks
  //
  // A text that fails a validity condition of kore-syntax.md:299-331 is not a valid KORE
  // definition and is refused, naming the entry that rules the condition, whichever module holds
  // the fault and whatever $MODULE names: the conditions are on the definition, and a pattern is
  // valid or not in its own module's scope. Whether the text would otherwise have a meaning is
  // each entry's statement, case by case; the refusal is the same either way and carries only the
  // id. Where a text fails several, the answer names the first of
  //   0. kk:t492-raw-non-ascii-literal: a string literal of the definition that holds, as itself,
  //      a character at or above U+0080, which no <char> is (kore-syntax.md:17-29): the text does
  //      not conform to the grammar of <definition> (t492 (1)), and a text is checked against the
  //      conditions below only once it conforms to the grammar (t492 (5), kore-syntax.md:301);
  //   0b. kk:t807-string-literal-control-character: a string literal of the definition that holds,
  //      as itself, a C0 control (U+0000 to U+001F, TAB, LF and CR included) or DEL (U+007F), which
  //      no <char> is either: a fault of the same production, and of the grammar
  //      as 0 is, so it too comes before 1. A text failing both 0 and 0b is refused naming 0,
  //      wherever its characters stand: the answer names an entry by this rank, never by the place
  //      of a fault in the text, and neither entry presupposes the other, since each is the same
  //      condition of the one production for a class of characters disjoint from the other's; 0
  //      keeps the place t492 (5) gives it, first, and 0b follows it;
  //   1. kk:t414-duplicate-declaration: a name given twice where the text asks for one: a sort
  //      variable twice in a sentence's list (definition condition 1b, and 2a for a symbol or
  //      alias), a sort, symbol or alias declared twice or a name shared between categories (3),
  //      two modules of one name (5);
  //   2. kk:t418-variable-binding: a sort variable used in a sentence and not in its list (1a), a
  //      binder's variable at another sort than one of its free occurrences (pattern condition 5);
  //   3. kk:t415-import-order: an import of a module that does not appear earlier in the text
  //      (none, a later one, the module itself), or an import after another sentence (6a, 6b);
  //   4. kk:t416-undeclared-in-scope: a symbol or alias sentence whose argument or result sort has
  //      no declaration in its module's scope (2b);
  //   5. kk:t417-undeclared-use: a symbol or alias applied, or a sort named, in a pattern with no
  //      declaration in its module's scope (pattern condition 3);
  //   5b. kk:t691-assoc-chain: a \left-assoc or \right-assoc of no operand whose head is a symbol or
  //      an alias declared binary in its module's scope, in a pattern of an axiom, a claim or an
  //      alias's two sides (t691 (1)(f): a fold of no operand at a binary head is no valid pattern);
  //   6. kk:t412-ill-sorted-application: a pattern failing condition 1a, 1b, 2 or 4 in its
  //      module's scope (an axiom's, a claim's, an alias's right side);
  //   7. kk:t419-alias-sentence: an alias sentence whose left side is not of distinct variables of
  //      the declared number and sorts, whose right side is not of the declared result sort, or
  //      holds a free variable the left side does not (4a to 4d).
  // Each condition is decided only on a text that meets those it presupposes. Every later one
  // reads a name's declaration or a variable's binding, each of which is one only when names are
  // unique (1). Neither 1 nor 2 reads a declaration or a scope; 2 is a property of one sentence and
  // comes after the definition-wide 1. A module's scope is computed through its imports, and it is
  // determined only when each import names an earlier module of the text (3). 4 and 5 read the
  // declarations in scope; 5 reads the declarations of the symbols a pattern applies, whose sorts
  // 4 checks. 5b reads whether a chain's head is declared binary in scope, which 5 decides, and it
  // decides that the construct stands for no application, which 6's conditions are read of; so it
  // stands after 5 and before 6, where kk:t414-duplicate-declaration (5) names it (a8's ruling Q36,
  // revising Q30, which had it beside 2 on the premise that (1)(f) reads no declaration). 5, 5b and
  // 6 are decided together, per module, in the module's scope (checkModules), and the verdict ranks
  // their faults (Check: undeclared, then noOperand, then ill). A pattern's conditions 1, 2 and 4
  // read "its declaration" (6 needs 5). An alias's
  // right side has a sort to compare with the declared one only when it is a valid pattern (7
  // needs 5 and 6). Within one entry the cases its statement argues to have no meaning come
  // before those that would have a definite theory (in 2, condition 1a before 5), so that within
  // an entry a fault of form only never stands in place of one of meaning; the answer is the
  // entry's id either way. A construct whose failure of a condition is unstated (a string literal
  // operand, kk:t751-string-literal-pattern (5); a chain at a head that is not binary, beyond its
  // written head's 1a, 2 and 3, kk:t691-assoc-chain (3)(a)) is passed over: it leaves partial(T),
  // and the refusal names the first entry the text is stated to fail (kk:t414-duplicate-declaration
  // reason (5), a8's ruling Q40), 7 included. So no partial(T) may stand where a construct's own
  // stated fault (3, 1a, 1b, 2) is: the written head of a chain at a head that is not binary is
  // read by 1a, 2 and 3 (writtenHead, section 5, 6).
  // The start is no sentence of the definition, and validity is a condition on the definition
  // (kk:t463-start-not-valid-pattern (4), kk:t108-kompile-options): an invalid text is refused
  // naming the first of these it fails, and a valid text asked of under a name that names none of
  // its modules is refused naming kk:t462-requested-module-absent, whatever the start
  // (kk:t463-start-not-valid-pattern (6), kk:t462-requested-module-absent (6), SCHEMA.md 2.3 "The
  // start"). So checks 0 and 0b search the definition alone, and the start's literals are searched
  // only once the text is valid and the module found, before any other reading of the start
  // (verdict(pass, ..), section 2; DEEPREVIEW K149).


  rule <k> start(A:KoreAttrs Ms:KoreModules, P:KorePattern, M:KoreId)
        => rawChecked(rawInText(rawChar, A, Ms), A, Ms, P, M) </k>
       <start> _ => P </start> <written> _ => P </written> <readings> H:KorePattern </readings> requires readingsCheck(H) ==K rdPass   // else section 14's refusal

  // RAWONCE: checks 0 and 0b are decided by one walk of the text where neither fails, as in a valid
  // text: rawChar's search finds a literal failing either (section 0). Where it finds one, a second
  // walk, nonAsciiChar's, decides which entry is named: 0 where some literal holds a character at or
  // above U+0080, else 0b, since a literal that rawChar finds and nonAsciiChar does not holds a C0
  // control or DEL. The start is not walked here (K149, above); verdict(pass, ..) walks it.
  rule <k> rawChecked(true, A:KoreAttrs, Ms:KoreModules, _:KorePattern, _:KoreId)
        => rawClassed(rawInText(nonAsciiChar, A, Ms)) </k>
  rule <k> rawChecked(false, _:KoreAttrs, Ms:KoreModules, _:KorePattern, M:KoreId)
        => namesChecked(declaredTwice(Ms, .Set, .Set), Ms, M) </k>

  rule <k> rawClassed(true) => .K </k>
       <answer> _ => refused(rawLiteral()) </answer>
  rule <k> rawClassed(false) => .K </k>
       <answer> _ => refused(rawControlLiteral()) </answer>

  rule <k> namesChecked(true, _, _) => .K </k>
       <answer> _ => refused(duplicateDeclaration()) </answer>
  rule <k> namesChecked(false, Ms:KoreModules, M:KoreId)
        => bindingsChecked(bindingsFail(Ms), Ms, M) </k>

  rule <k> bindingsChecked(true, _, _) => .K </k>
       <answer> _ => refused(variableBinding()) </answer>
  rule <k> bindingsChecked(false, Ms:KoreModules, M:KoreId)
        => importsChecked(importsMisordered(Ms, .Set), Ms, M) </k>

  rule <k> importsChecked(true, _, _) => .K </k>
       <answer> _ => refused(importOrder()) </answer>
  rule <k> importsChecked(false, Ms:KoreModules, M:KoreId)
        => modulesChecked(checkModules(modulesOf(Ms), Ms, scopeNames(visit(modulesOf(Ms), ListItem(M), scope(.Set, .Set, pass, .List)))), Ms, M) </k>

  rule <k> modulesChecked(modCheck(true, _, _), _, _) => .K </k>
       <answer> _ => refused(undeclaredInScope()) </answer>
  rule <k> modulesChecked(modCheck(false, undeclared, _), _, _) => .K </k>
       <answer> _ => refused(undeclaredUse()) </answer>
  rule <k> modulesChecked(modCheck(false, noOperand, _), _, _) => .K </k>
       <answer> _ => refused(assocChain()) </answer>
  rule <k> modulesChecked(modCheck(false, ill, _), _, _) => .K </k>
       <answer> _ => refused(illSorted()) </answer>
  rule <k> modulesChecked(modCheck(false, C, true), _, _) => .K </k>
       <answer> _ => refused(aliasSentence()) </answer>
    requires C =/=K undeclared andBool C =/=K noOperand andBool C =/=K ill
  rule <k> modulesChecked(modCheck(false, C, false), Ms:KoreModules, M:KoreId)
        => read(inTextOrder(visit(modulesOf(Ms), ListItem(M), scope(.Set, .Set, pass, .List)), Ms), C) </k>
    requires C =/=K undeclared andBool C =/=K noOperand andBool C =/=K ill

  // ---------------------------------------------------------------- verdicts
  //
  // A Check is the verdict on the patterns of a part of the text: pass (valid, and every construct
  // read), undeclared (a pattern uses a name with no declaration in scope, kk:t417), noOperand (a
  // \left-assoc or \right-assoc of no operand at a head declared binary in scope, kk:t691 (1)(f)),
  // ill (a pattern fails condition 1a, 1b, 2 or 4, kk:t412), or partial(T) (no condition fails, but
  // a construct of ticket T was not read). A failing part makes the whole text fail, whatever else
  // it holds (kk:t412-ill-sorted-application, [ruling] (2): the text has no meaning, not the one
  // sentence), and undeclared comes before noOperand, and noOperand before ill ("the order of the
  // checks", 5, 5b and 6). Of two partial reasons the one of the lesser rank (partialRank) wins,
  // and of two of one rank the lesser String: the verdict does not depend on the order of
  // sentences, and no name's spelling decides between ranks.

  rule pass        &&C C           => C
  rule undeclared  &&C _           => undeclared
  rule noOperand   &&C undeclared  => undeclared
  rule noOperand   &&C pass        => noOperand
  rule noOperand   &&C noOperand   => noOperand
  rule noOperand   &&C ill         => noOperand
  rule noOperand   &&C partial(_)  => noOperand
  rule ill         &&C undeclared  => undeclared
  rule ill         &&C noOperand   => noOperand
  rule ill         &&C pass        => ill
  rule ill         &&C ill         => ill
  rule ill         &&C partial(_)  => ill
  rule partial(_)  &&C undeclared  => undeclared
  rule partial(_)  &&C noOperand   => noOperand
  rule partial(_)  &&C ill         => ill
  rule partial(T)  &&C pass        => partial(T)
  rule partial(T1) &&C partial(T2) => partial(T1) requires partialBefore(T1, T2)
  rule partial(T1) &&C partial(T2) => partial(T2) requires notBool partialBefore(T1, T2)

  // The rank of a partial reason: ticketValidity4c first (a text whose validity is undecided may
  // have no theory to read constructs of); then every construct's ticket; then an entry id carried
  // as partial, recursiveAlias() and stringLiteralPattern() (a refusal that presupposes a valid
  // text whose constructs are read, so it is answered only where it alone stands); then
  // ticketUnruled() (it names a name, the others a construct or an entry).
  rule partialRank(T) => 0 requires T ==String ticketValidity4c()
  rule partialRank(T) => 2 requires T ==String recursiveAlias() orBool T ==String stringLiteralPattern()
  rule partialRank(T) => 3 requires T ==String ticketUnruled()
  rule partialRank(_) => 1 [owise]
  rule partialBefore(T1, T2)
    => partialRank(T1) <Int partialRank(T2) orBool (partialRank(T1) ==Int partialRank(T2) andBool notBool T2 <String T1)

  // ---------------------------------------------------------------- 0. string literals (kk:t492, kk:t807)
  //
  // A <char> of a string literal is an escape sequence or a printable ASCII character, U+0020 to
  // U+007E, other than '"' and '\' (kore-syntax.md:17-29). kore-syntax.k's KoreString also admits,
  // written as itself, every other character but '"' and '\': a C0 control U+0000 to U+001F (TAB,
  // LF and CR included), DEL U+007F, and any character at or above U+0080, so that a text holding
  // one is read here and refused naming its entry, where the lexer would refuse it naming none. A
  // literal holding one is no <string-literal>, so the text does not conform to the grammar of
  // <definition> and is no valid KORE text, whatever it would otherwise mean; the character is not
  // read as its escape (kk:t492-raw-non-ascii-literal (1)-(3), (5)). The two classes are two
  // entries: at or above U+0080 kk:t492-raw-non-ascii-literal (check 0), a C0 control or DEL
  // kk:t807-string-literal-control-character (check 0b). One pass searches for a literal holding a
  // character of either class (rawChar), and only where it finds one does a second pass search for
  // the first class (nonAsciiChar) to name the entry (RAWONCE, "the order of the checks").
  // rawInText(K, ..) is the disjunction, over every literal of the text, of rawIn(K, its text);
  // rawIn(rawChar, T) is the disjunction of the first class's test of T and the second's, and
  // rawIn(nonAsciiChar, T) the first class's test alone. Each test is made only at a literal holding
  // a character outside printable ASCII (RAWSCAN), in both passes: printableFrom(T, 0, N) and
  // printableSum(T) ==Int N are true exactly where every character of T is at U+0020 to U+007E, and
  // such a character is of neither class (it is below U+0080, not below U+0020 and not U+007F), so
  // there both tests are false and rawIn(K, T) is false without them.
  // How each class is tested, by T's length N, read once (rawBy). At most 12 characters, a walk of
  // T a character a step (rawFrom, controlFrom). Past 12, counts, so that the work is linear in N: a
  // walk's step reads the character at an index by substrString, and each step's substrString and
  // lengthString read the whole of T, work quadratic in N (about 0.14 N^2 polls; a literal of 4096
  // characters with raw line breaks met the poll bound, where its shorter twins were refused naming
  // kk:t807). Each character of T has one code, so it is counted once by the 95 counts of the codes
  // 32 to 126 (printableSum) where its code is in that range, once by the 33 counts of the codes 0
  // to 31 and 127 (controlSum) where its code is a C0 control or DEL, and by neither where its code
  // is at or above 128; the three ranges cover every code. So with O = N - printableSum(T), the
  // characters outside printable ASCII, and C = controlSum(T), T holds a C0 control or DEL exactly
  // where C > 0, and a character at or above U+0080 exactly where O - C > 0, which are controlFrom(T, 0)'s
  // and rawFrom(T, 0)'s Bools: the cut changes no answer. A count (one occurrence of a one-character
  // pattern never overlaps another) costs one poll and one per 64 characters of T; both passes take
  // 128 of them at a literal past 12 characters that holds a character outside the printable range,
  // and 95 at one that does not.
  // Every literal is searched, wherever it stands (t492 (3)): the definition's attributes, each
  // module's and each sentence's (an attribute is an application pattern, kore-syntax.md:232-233),
  // and every pattern of a sentence at any depth, a \dv's literal and a literal as a pattern alike.
  // The start is searched too, by rawInPat, but only once the definition is valid and the module
  // found (verdict(pass, ..), section 2; "the order of the checks"): a pattern text holding such a
  // literal is no valid KORE pattern (t492 (4)), a fault of the request and not of the text
  // (kk:t463-start-not-valid-pattern (4)). The token's own text is read, quotes and escapes included: every escape is written
  // in printable ASCII, so a character of that text at or above U+0080, below U+0020 or at U+007F
  // is one written as itself, and neither "caf\xe9" nor "a\tb" holds one.
  rule rawInText(K:RawKind, A:KoreAttrs, Ms:KoreModules) => rawInAttrs(K, A) orBool rawInModules(K, Ms)
  rule rawInModules(_:RawKind, .KoreModules) => false
  rule rawInModules(K:RawKind, `kore'Module`(_:KoreId, Ss:KoreSentences, A:KoreAttrs) Ms:KoreModules)
    => rawInSentences(K, Ss) orBool rawInAttrs(K, A) orBool rawInModules(K, Ms)
  rule rawInSentences(_:RawKind, .KoreSentences) => false
  rule rawInSentences(K:RawKind, S:KoreSentence Ss:KoreSentences) => rawInSentence(K, S) orBool rawInSentences(K, Ss)
  rule rawInSentence(K:RawKind, import _:KoreId A:KoreAttrs) => rawInAttrs(K, A)
  rule rawInSentence(K:RawKind, sort _:KoreId { _:KoreSortVars } A:KoreAttrs) => rawInAttrs(K, A)
  rule rawInSentence(K:RawKind, hooked-sort _:KoreId { _:KoreSortVars } A:KoreAttrs) => rawInAttrs(K, A)
  rule rawInSentence(K:RawKind, symbol _:KoreHead ( _:KoreSorts ) : _:KoreSort A:KoreAttrs) => rawInAttrs(K, A)
  rule rawInSentence(K:RawKind, hooked-symbol _:KoreHead ( _:KoreSorts ) : _:KoreSort A:KoreAttrs) => rawInAttrs(K, A)
  rule rawInSentence(K:RawKind, alias _:KoreHead ( _:KoreSorts ) : _:KoreSort where L:KoreApp := P:KorePattern A:KoreAttrs)
    => rawInPat(K, L) orBool rawInPat(K, P) orBool rawInAttrs(K, A)
  rule rawInSentence(K:RawKind, axiom { _:KoreSortVars } P:KorePattern A:KoreAttrs) => rawInPat(K, P) orBool rawInAttrs(K, A)
  rule rawInSentence(K:RawKind, `kore'Claim`(_:KoreSortVars, P:KorePattern, A:KoreAttrs)) => rawInPat(K, P) orBool rawInAttrs(K, A)
  rule rawInAttrs(K:RawKind, `kore'Attrs`(Al:KoreAppList)) => rawInPats(K, attrList(Al))
  rule rawInPat(K:RawKind, P:KorePattern) => rawHere(K, P) orBool rawInPats(K, subPatterns(P))
  rule rawInPats(_:RawKind, .List) => false
  rule rawInPats(K:RawKind, ListItem(P:KorePattern) L) => rawInPat(K, P) orBool rawInPats(K, L)
  rule rawHere(K:RawKind, S:KoreString) => rawIn(K, kstring(S))
  rule rawHere(K:RawKind, \dv { _:KoreSort } ( S:KoreString )) => rawIn(K, kstring(S))
  rule rawHere(_:RawKind, _:KorePattern) => false [owise]
  // The printable test is decided two ways by T's length, as the class tests are (above), so that
  // the work is linear in it: the walk (printableFrom) at most 12 characters, past them the 95 counts
  // (printableSum), which sum to lengthString(T) exactly where every character's code is in 32 to 126
  // (about 2.5 x 10^7 polls by the walk for a 20000-digit Int literal, searched at each of the start's
  // reads). The cut stands at 12 characters, about where the counts (95 hooks, each one poll below
  // 64 characters) cost less than the walk (about 15 polls a character); the walk stops at its first
  // character outside the range (andThenBool: printableFrom of a later index is defined there, so the
  // strict conjunction's value is kept, ANDSC3's condition). Past the cut, the count of the
  // characters outside the range, O, is kept for the class tests (rawCounted), so the 95 counts are
  // taken once a pass. Before, the cut stood at 64 and the counts were a recursion over the codes
  // (printableCount), about 870 polls a literal past it and 19 a character below it on the cell-map
  // texts (cost only); and before the class tests were counted past 12 characters they walked T at
  // every length, the second pass with no printable test at all (cost only).
  rule rawIn(K:RawKind, T:String) => rawBy(K, T, lengthString(T))
  rule rawBy(K:RawKind, T:String, N:Int) => rawWalked(K, printableFrom(T, 0, N), T) requires N <=Int 12
  rule rawBy(K:RawKind, T:String, N:Int) => rawCounted(K, N -Int printableSum(T), T) requires N >Int 12
  rule rawWalked(_:RawKind, true, _:String) => false
  rule rawWalked(nonAsciiChar, false, T:String) => rawFrom(T, 0)
  rule rawWalked(rawChar, false, T:String) => rawFrom(T, 0) orBool controlFrom(T, 0)
  rule rawCounted(_:RawKind, O:Int, _:String) => false requires O ==Int 0
  rule rawCounted(K:RawKind, O:Int, T:String) => rawCountedBy(K, O, controlSum(T)) requires O =/=Int 0
  rule rawCountedBy(nonAsciiChar, O:Int, C:Int) => nonAsciiCounted(O, C)
  rule rawCountedBy(rawChar, O:Int, C:Int) => nonAsciiCounted(O, C) orBool controlCounted(C)
  rule [t492-raw-character-counted]: nonAsciiCounted(O:Int, C:Int) => O >Int C
  rule [t807-control-character-counted]: controlCounted(C:Int) => C >Int 0
  rule controlSum(T)
    => countAllOccurrences(T, "\x00") +Int countAllOccurrences(T, "\x01") +Int countAllOccurrences(T, "\x02") +Int countAllOccurrences(T, "\x03")
       +Int countAllOccurrences(T, "\x04") +Int countAllOccurrences(T, "\x05") +Int countAllOccurrences(T, "\x06") +Int countAllOccurrences(T, "\x07")
       +Int countAllOccurrences(T, "\x08") +Int countAllOccurrences(T, "\x09") +Int countAllOccurrences(T, "\x0a") +Int countAllOccurrences(T, "\x0b")
       +Int countAllOccurrences(T, "\x0c") +Int countAllOccurrences(T, "\x0d") +Int countAllOccurrences(T, "\x0e") +Int countAllOccurrences(T, "\x0f")
       +Int countAllOccurrences(T, "\x10") +Int countAllOccurrences(T, "\x11") +Int countAllOccurrences(T, "\x12") +Int countAllOccurrences(T, "\x13")
       +Int countAllOccurrences(T, "\x14") +Int countAllOccurrences(T, "\x15") +Int countAllOccurrences(T, "\x16") +Int countAllOccurrences(T, "\x17")
       +Int countAllOccurrences(T, "\x18") +Int countAllOccurrences(T, "\x19") +Int countAllOccurrences(T, "\x1a") +Int countAllOccurrences(T, "\x1b")
       +Int countAllOccurrences(T, "\x1c") +Int countAllOccurrences(T, "\x1d") +Int countAllOccurrences(T, "\x1e") +Int countAllOccurrences(T, "\x1f")
       +Int countAllOccurrences(T, "\x7f")   // the 33 codes U+0000 to U+001F and U+007F, each once, in order
  rule printableSum(T)
    => countAllOccurrences(T, " ") +Int countAllOccurrences(T, "!") +Int countAllOccurrences(T, "\"") +Int countAllOccurrences(T, "#")
       +Int countAllOccurrences(T, "$") +Int countAllOccurrences(T, "%") +Int countAllOccurrences(T, "&") +Int countAllOccurrences(T, "'")
       +Int countAllOccurrences(T, "(") +Int countAllOccurrences(T, ")") +Int countAllOccurrences(T, "*") +Int countAllOccurrences(T, "+")
       +Int countAllOccurrences(T, ",") +Int countAllOccurrences(T, "-") +Int countAllOccurrences(T, ".") +Int countAllOccurrences(T, "/")
       +Int countAllOccurrences(T, "0") +Int countAllOccurrences(T, "1") +Int countAllOccurrences(T, "2") +Int countAllOccurrences(T, "3")
       +Int countAllOccurrences(T, "4") +Int countAllOccurrences(T, "5") +Int countAllOccurrences(T, "6") +Int countAllOccurrences(T, "7")
       +Int countAllOccurrences(T, "8") +Int countAllOccurrences(T, "9") +Int countAllOccurrences(T, ":") +Int countAllOccurrences(T, ";")
       +Int countAllOccurrences(T, "<") +Int countAllOccurrences(T, "=") +Int countAllOccurrences(T, ">") +Int countAllOccurrences(T, "?")
       +Int countAllOccurrences(T, "@") +Int countAllOccurrences(T, "A") +Int countAllOccurrences(T, "B") +Int countAllOccurrences(T, "C")
       +Int countAllOccurrences(T, "D") +Int countAllOccurrences(T, "E") +Int countAllOccurrences(T, "F") +Int countAllOccurrences(T, "G")
       +Int countAllOccurrences(T, "H") +Int countAllOccurrences(T, "I") +Int countAllOccurrences(T, "J") +Int countAllOccurrences(T, "K")
       +Int countAllOccurrences(T, "L") +Int countAllOccurrences(T, "M") +Int countAllOccurrences(T, "N") +Int countAllOccurrences(T, "O")
       +Int countAllOccurrences(T, "P") +Int countAllOccurrences(T, "Q") +Int countAllOccurrences(T, "R") +Int countAllOccurrences(T, "S")
       +Int countAllOccurrences(T, "T") +Int countAllOccurrences(T, "U") +Int countAllOccurrences(T, "V") +Int countAllOccurrences(T, "W")
       +Int countAllOccurrences(T, "X") +Int countAllOccurrences(T, "Y") +Int countAllOccurrences(T, "Z") +Int countAllOccurrences(T, "[")
       +Int countAllOccurrences(T, "\\") +Int countAllOccurrences(T, "]") +Int countAllOccurrences(T, "^") +Int countAllOccurrences(T, "_")
       +Int countAllOccurrences(T, "`") +Int countAllOccurrences(T, "a") +Int countAllOccurrences(T, "b") +Int countAllOccurrences(T, "c")
       +Int countAllOccurrences(T, "d") +Int countAllOccurrences(T, "e") +Int countAllOccurrences(T, "f") +Int countAllOccurrences(T, "g")
       +Int countAllOccurrences(T, "h") +Int countAllOccurrences(T, "i") +Int countAllOccurrences(T, "j") +Int countAllOccurrences(T, "k")
       +Int countAllOccurrences(T, "l") +Int countAllOccurrences(T, "m") +Int countAllOccurrences(T, "n") +Int countAllOccurrences(T, "o")
       +Int countAllOccurrences(T, "p") +Int countAllOccurrences(T, "q") +Int countAllOccurrences(T, "r") +Int countAllOccurrences(T, "s")
       +Int countAllOccurrences(T, "t") +Int countAllOccurrences(T, "u") +Int countAllOccurrences(T, "v") +Int countAllOccurrences(T, "w")
       +Int countAllOccurrences(T, "x") +Int countAllOccurrences(T, "y") +Int countAllOccurrences(T, "z") +Int countAllOccurrences(T, "{")
       +Int countAllOccurrences(T, "|") +Int countAllOccurrences(T, "}") +Int countAllOccurrences(T, "~")   // the 95 codes U+0020 to U+007E, each once, in order
  // ordChar has a value only at one character (kk:t174-chr-off-range), so these total heads
  // (printableFrom, rawFrom, controlFrom) read the character at an index of T (from 0, as rawIn
  // passes); at I < 0 their value is asserted, not stated.
  rule printableFrom(_, I, N) => true requires I >=Int N
  rule printableFrom(T, I, N) => printableCode(ordChar(substrString(T, I, I +Int 1))) andThenBool printableFrom(T, I +Int 1, N)
    requires I >=Int 0 andBool I <Int N
  rule printableCode(C) => C >=Int 32 andBool C <=Int 126
  rule rawFrom(T, I) => false requires I >=Int lengthString(T)
  rule [t492-raw-character-invalid]: rawFrom(T, I) => ordChar(substrString(T, I, I +Int 1)) >=Int 128 orBool rawFrom(T, I +Int 1)
    requires I >=Int 0 andBool I <Int lengthString(T)
  rule controlFrom(T, I) => false requires I >=Int lengthString(T)
  rule [t807-control-character-invalid]: controlFrom(T, I) => isControlCode(ordChar(substrString(T, I, I +Int 1))) orBool controlFrom(T, I +Int 1)
    requires I >=Int 0 andBool I <Int lengthString(T)
  rule isControlCode(C:Int) => C <Int 32 orBool C ==Int 127

  // ---------------------------------------------------------------- 1. names (kk:t414)
  //
  // A name given twice where the text asks for it once (kk:t414-duplicate-declaration). Every
  // sort, symbol and alias the text declares, in any module, in one set: a name declared a
  // second time, in the same category or another, fails kore-syntax.md:309, which asks a unique
  // name in the definition, not in a scope; and a module name a second time fails :315. A
  // hooked-sort sentence declares a sort, and a hooked-symbol sentence a symbol. A sort name and a
  // symbol name are the same KoreId token when they are written alike, so one set compares them.

  rule declName(sort N:KoreId { _:KoreSortVars } _:KoreAttrs) => named(N)
  rule declName(hooked-sort N:KoreId { _:KoreSortVars } _:KoreAttrs) => named(N)
  rule declName(symbol `kore'Head`(F:KoreSymbolId, _:KoreSortVars) ( _:KoreSorts ) : _:KoreSort _:KoreAttrs) => named(F)
  rule declName(hooked-symbol `kore'Head`(F:KoreSymbolId, _:KoreSortVars) ( _:KoreSorts ) : _:KoreSort _:KoreAttrs) => named(F)
  rule declName(alias `kore'Head`(F:KoreSymbolId, _:KoreSortVars) ( _:KoreSorts ) : _:KoreSort where _:KoreApp := _:KorePattern _:KoreAttrs)
    => named(F)
  rule declName(_:KoreSentence) => unnamed [owise]

  // A sentence's sort variable list names each sort variable once (definition condition 1b); for
  // a symbol or alias sentence the list is the declared sort parameters (2a). An import has none.
  rule sortVarList(sort _:KoreId { Vs:KoreSortVars } _:KoreAttrs) => Vs
  rule sortVarList(hooked-sort _:KoreId { Vs:KoreSortVars } _:KoreAttrs) => Vs
  rule sortVarList(symbol `kore'Head`(_:KoreSymbolId, Vs:KoreSortVars) ( _:KoreSorts ) : _:KoreSort _:KoreAttrs) => Vs
  rule sortVarList(hooked-symbol `kore'Head`(_:KoreSymbolId, Vs:KoreSortVars) ( _:KoreSorts ) : _:KoreSort _:KoreAttrs) => Vs
  rule sortVarList(alias `kore'Head`(_:KoreSymbolId, Vs:KoreSortVars) ( _:KoreSorts ) : _:KoreSort where _:KoreApp := _:KorePattern _:KoreAttrs)
    => Vs
  rule sortVarList(axiom { Vs:KoreSortVars } _:KorePattern _:KoreAttrs) => Vs
  rule sortVarList(`kore'Claim`(Vs:KoreSortVars, _:KorePattern, _:KoreAttrs)) => Vs
  rule sortVarList(import _:KoreId _:KoreAttrs) => .KoreSortVars
  rule repeats(.KoreSortVars, _) => false
  rule repeats(`kore'SortVars`(V:KoreId, _:KoreSortVars), Seen) => true requires V in Seen
  rule repeats(`kore'SortVars`(V:KoreId, Vs:KoreSortVars), Seen) => repeats(Vs, Seen SetItem(V)) requires notBool V in Seen

  // the module names so far, the declared names so far
  rule declaredTwice(.KoreModules, _, _) => false
  rule declaredTwice(`kore'Module`(N:KoreId, _:KoreSentences, _:KoreAttrs) _:KoreModules, Mn, _) => true
    requires N in Mn
  rule declaredTwice(`kore'Module`(N:KoreId, Ss:KoreSentences, _:KoreAttrs) Ms:KoreModules, Mn, Dn)
    => sentencesTwice(Ss, Ms, Mn SetItem(N), Dn)
    requires notBool N in Mn
  rule sentencesTwice(.KoreSentences, Ms:KoreModules, Mn, Dn) => declaredTwice(Ms, Mn, Dn)
  rule sentencesTwice(S:KoreSentence Ss:KoreSentences, Ms:KoreModules, Mn, Dn)
    => repeats(sortVarList(S), .Set) orBool nameTwice(declName(S), Ss, Ms, Mn, Dn)
  rule nameTwice(unnamed, Ss:KoreSentences, Ms:KoreModules, Mn, Dn) => sentencesTwice(Ss, Ms, Mn, Dn)
  rule nameTwice(named(F:KoreSymbolId), _, _, _, Dn) => true requires named(F) in Dn
  rule nameTwice(named(F:KoreSymbolId), Ss:KoreSentences, Ms:KoreModules, Mn, Dn)
    => sentencesTwice(Ss, Ms, Mn, Dn SetItem(named(F)))
    requires notBool named(F) in Dn

  // ---------------------------------------------------------------- the structure of a pattern
  //
  // The sorts written at a pattern's head, and its operands; a binder's operand is its body. Each
  // later walk over patterns is written once over these two.

  rule patList(.KorePatterns) => .List
  rule patList(`kore'Patterns`(P:KorePattern, Ps:KorePatterns)) => ListItem(P) patList(Ps)
  rule sortList(.KoreSorts) => .List
  rule sortList(`kore'Sorts`(S:KoreSort, Ss:KoreSorts)) => ListItem(S) sortList(Ss)

  rule sortsHere(`kore'ElemVar`(_:KoreId, S:KoreSort)) => ListItem(S)
  rule sortsHere(`kore'SetVar`(_:KoreSetVarId, S:KoreSort)) => ListItem(S)
  rule sortsHere(_:KoreString) => .List
  rule sortsHere(`kore'App`(_:KoreSymbolId, Ss:KoreSorts, _:KorePatterns)) => sortList(Ss)
  rule sortsHere(\top { S:KoreSort } ( )) => ListItem(S)
  rule sortsHere(\bottom { S:KoreSort } ( )) => ListItem(S)
  rule sortsHere(\not { S:KoreSort } ( _:KorePattern )) => ListItem(S)
  rule sortsHere(\and { S:KoreSort } ( _:KorePatterns )) => ListItem(S)
  rule sortsHere(\or { S:KoreSort } ( _:KorePatterns )) => ListItem(S)
  rule sortsHere(\implies { S:KoreSort } ( _:KorePattern , _:KorePattern )) => ListItem(S)
  rule sortsHere(\iff { S:KoreSort } ( _:KorePattern , _:KorePattern )) => ListItem(S)
  rule sortsHere(\exists { S:KoreSort } ( `kore'ElemVar`(_:KoreId, T:KoreSort) , _:KorePattern )) => ListItem(S) ListItem(T)
  rule sortsHere(\forall { S:KoreSort } ( `kore'ElemVar`(_:KoreId, T:KoreSort) , _:KorePattern )) => ListItem(S) ListItem(T)
  rule sortsHere(\mu { } ( `kore'SetVar`(_:KoreSetVarId, T:KoreSort) , _:KorePattern )) => ListItem(T)
  rule sortsHere(\nu { } ( `kore'SetVar`(_:KoreSetVarId, T:KoreSort) , _:KorePattern )) => ListItem(T)
  rule sortsHere(\ceil { S1:KoreSort , S2:KoreSort } ( _:KorePattern )) => ListItem(S1) ListItem(S2)
  rule sortsHere(\floor { S1:KoreSort , S2:KoreSort } ( _:KorePattern )) => ListItem(S1) ListItem(S2)
  rule sortsHere(\equals { S1:KoreSort , S2:KoreSort } ( _:KorePattern , _:KorePattern )) => ListItem(S1) ListItem(S2)
  rule sortsHere(\in { S1:KoreSort , S2:KoreSort } ( _:KorePattern , _:KorePattern )) => ListItem(S1) ListItem(S2)
  rule sortsHere(\next { S:KoreSort } ( _:KorePattern )) => ListItem(S)
  rule sortsHere(\rewrites { S:KoreSort } ( _:KorePattern , _:KorePattern )) => ListItem(S)
  rule sortsHere(\dv { S:KoreSort } ( _:KoreString )) => ListItem(S)
  rule sortsHere(\left-assoc { } ( `kore'App`(_:KoreSymbolId, Ss:KoreSorts, _:KorePatterns) )) => sortList(Ss)
  rule sortsHere(\right-assoc { } ( `kore'App`(_:KoreSymbolId, Ss:KoreSorts, _:KorePatterns) )) => sortList(Ss)

  // The four left sides below are disjoint (an application, an element variable, a string, a set
  // variable), so their order gives no value; it is the order the engine tries them in, the most
  // frequent first: each is a pattern of a subsort of KorePattern, tried one after another before
  // the constructors below (cost only).
  rule subPatterns(`kore'App`(_:KoreSymbolId, _:KoreSorts, Ps:KorePatterns)) => patList(Ps)
  rule subPatterns(`kore'ElemVar`(_:KoreId, _:KoreSort)) => .List
  rule subPatterns(_:KoreString) => .List
  rule subPatterns(`kore'SetVar`(_:KoreSetVarId, _:KoreSort)) => .List
  rule subPatterns(\top { _:KoreSort } ( )) => .List
  rule subPatterns(\bottom { _:KoreSort } ( )) => .List
  rule subPatterns(\not { _:KoreSort } ( P:KorePattern )) => ListItem(P)
  rule subPatterns(\and { _:KoreSort } ( Ps:KorePatterns )) => patList(Ps)
  rule subPatterns(\or { _:KoreSort } ( Ps:KorePatterns )) => patList(Ps)
  rule subPatterns(\implies { _:KoreSort } ( P:KorePattern , Q:KorePattern )) => ListItem(P) ListItem(Q)
  rule subPatterns(\iff { _:KoreSort } ( P:KorePattern , Q:KorePattern )) => ListItem(P) ListItem(Q)
  rule subPatterns(\exists { _:KoreSort } ( _:KoreElemVar , P:KorePattern )) => ListItem(P)
  rule subPatterns(\forall { _:KoreSort } ( _:KoreElemVar , P:KorePattern )) => ListItem(P)
  rule subPatterns(\mu { } ( _:KoreSetVar , P:KorePattern )) => ListItem(P)
  rule subPatterns(\nu { } ( _:KoreSetVar , P:KorePattern )) => ListItem(P)
  rule subPatterns(\ceil { _:KoreSort , _:KoreSort } ( P:KorePattern )) => ListItem(P)
  rule subPatterns(\floor { _:KoreSort , _:KoreSort } ( P:KorePattern )) => ListItem(P)
  rule subPatterns(\equals { _:KoreSort , _:KoreSort } ( P:KorePattern , Q:KorePattern )) => ListItem(P) ListItem(Q)
  rule subPatterns(\in { _:KoreSort , _:KoreSort } ( P:KorePattern , Q:KorePattern )) => ListItem(P) ListItem(Q)
  rule subPatterns(\next { _:KoreSort } ( P:KorePattern )) => ListItem(P)
  rule subPatterns(\rewrites { _:KoreSort } ( P:KorePattern , Q:KorePattern )) => ListItem(P) ListItem(Q)
  rule subPatterns(\dv { _:KoreSort } ( _:KoreString )) => .List
  rule subPatterns(\left-assoc { } ( `kore'App`(_:KoreSymbolId, _:KoreSorts, Ps:KorePatterns) )) => patList(Ps)
  rule subPatterns(\right-assoc { } ( `kore'App`(_:KoreSymbolId, _:KoreSorts, Ps:KorePatterns) )) => patList(Ps)

  // A variable, a binder of a variable, or neither. A name is an element variable's KoreId or a set
  // variable's KoreSetVarId, so the two kinds never share a name.
  rule varAt(`kore'ElemVar`(X:KoreId, S:KoreSort)) => isVar(X, S)
  rule varAt(`kore'SetVar`(X:KoreSetVarId, S:KoreSort)) => isVar(X, S)
  rule varAt(\exists { _:KoreSort } ( `kore'ElemVar`(X:KoreId, T:KoreSort) , _:KorePattern )) => bindsVar(X, T)
  rule varAt(\forall { _:KoreSort } ( `kore'ElemVar`(X:KoreId, T:KoreSort) , _:KorePattern )) => bindsVar(X, T)
  rule varAt(\mu { } ( `kore'SetVar`(X:KoreSetVarId, T:KoreSort) , _:KorePattern )) => bindsVar(X, T)
  rule varAt(\nu { } ( `kore'SetVar`(X:KoreSetVarId, T:KoreSort) , _:KorePattern )) => bindsVar(X, T)
  rule varAt(_:KorePattern) => notVar [owise]

  // The sorts at which the name X occurs free in P.
  rule freeSorts(X:KItem, P:KorePattern) => freeSortsAt(X, varAt(P), P)
  rule freeSortsAt(X:KItem, isVar(Y:KItem, S:KoreSort), _) => SetItem(S) requires X ==K Y
  rule freeSortsAt(X:KItem, isVar(Y:KItem, _), _) => .Set requires X =/=K Y
  rule freeSortsAt(X:KItem, bindsVar(Y:KItem, _), _) => .Set requires X ==K Y
  rule freeSortsAt(X:KItem, bindsVar(Y:KItem, _), P:KorePattern) => freeSortsAll(X, subPatterns(P)) requires X =/=K Y
  rule freeSortsAt(X:KItem, notVar, P:KorePattern) => freeSortsAll(X, subPatterns(P))
  rule freeSortsAll(_, .List) => .Set
  rule freeSortsAll(X:KItem, ListItem(P:KorePattern) L) => freeSorts(X, P) |Set freeSortsAll(X, L)

  // The free variables of P, each as its pattern (name and sort); B, the names bound around it.
  rule freeVars(P:KorePattern, B) => freeVarsAt(varAt(P), P, B)
  rule freeVarsAt(isVar(X:KItem, _), P:KorePattern, B) => SetItem(P) requires notBool X in B
  rule freeVarsAt(isVar(X:KItem, _), _, B) => .Set requires X in B
  rule freeVarsAt(bindsVar(X:KItem, _), P:KorePattern, B) => freeVarsAll(subPatterns(P), B |Set SetItem(X))
  rule freeVarsAt(notVar, P:KorePattern, B) => freeVarsAll(subPatterns(P), B)
  rule freeVarsAll(.List, _) => .Set
  rule freeVarsAll(ListItem(P:KorePattern) L, B) => freeVars(P, B) |Set freeVarsAll(L, B)

  // ---------------------------------------------------------------- 2. variable bindings (kk:t418)
  //
  // Every sort variable a sentence uses appears in its sort variable list (definition condition
  // 1a): in a symbol or alias sentence's argument and result sorts, in an alias's two sides, in an
  // axiom's or a claim's pattern. A sort variable is a sort written as a bare name. Attributes are
  // not read. In a binder, \exists, \forall, \mu or \nu, each free occurrence of the bound name in
  // the body is at the bound variable's sort (pattern condition 5); an occurrence under another
  // binder of the same name is not free there. Condition 5 is on a binder: two occurrences X:A and
  // X:B that no binder of X encloses are two variables and fail nothing (kk:t418 (3)).

  rule bindingsFail(.KoreModules) => false
  rule bindingsFail(`kore'Module`(_:KoreId, Ss:KoreSentences, _:KoreAttrs) Ms:KoreModules)
    => sentencesBindFail(Ss) orBool bindingsFail(Ms)
  rule sentencesBindFail(.KoreSentences) => false
  rule sentencesBindFail(S:KoreSentence Ss:KoreSentences) => sentenceBindFails(S) orBool sentencesBindFail(Ss)

  rule sentenceBindFails(symbol `kore'Head`(_:KoreSymbolId, Vs:KoreSortVars) ( As:KoreSorts ) : R:KoreSort _:KoreAttrs)
    => notBool sortVarsIn(sortList(As) ListItem(R)) <=Set varSet(Vs)
  rule sentenceBindFails(hooked-symbol `kore'Head`(_:KoreSymbolId, Vs:KoreSortVars) ( As:KoreSorts ) : R:KoreSort _:KoreAttrs)
    => notBool sortVarsIn(sortList(As) ListItem(R)) <=Set varSet(Vs)
  rule sentenceBindFails(alias `kore'Head`(_:KoreSymbolId, Vs:KoreSortVars) ( As:KoreSorts ) : R:KoreSort where L:KoreApp := P:KorePattern _:KoreAttrs)
    => notBool (sortVarsIn(sortList(As) ListItem(R)) |Set patSortVars(L) |Set patSortVars(P)) <=Set varSet(Vs)
       orBool notBool bindersAgree(P)
  rule sentenceBindFails(axiom { Vs:KoreSortVars } P:KorePattern _:KoreAttrs)
    => notBool patSortVars(P) <=Set varSet(Vs) orBool notBool bindersAgree(P)
  rule sentenceBindFails(`kore'Claim`(Vs:KoreSortVars, P:KorePattern, _:KoreAttrs))
    => notBool patSortVars(P) <=Set varSet(Vs) orBool notBool bindersAgree(P)
  rule sentenceBindFails(_:KoreSentence) => false [owise]
  rule varSet(.KoreSortVars) => .Set
  rule varSet(`kore'SortVars`(V:KoreId, Vs:KoreSortVars)) => SetItem(V) |Set varSet(Vs)
  rule sortVarsIn(.List) => .Set
  rule sortVarsIn(ListItem(S:KoreSort) L) => sortVarsOf(S) |Set sortVarsIn(L)
  rule sortVarsOf(V:KoreId) => SetItem(V)
  rule sortVarsOf(`kore'Sort'App`(_:KoreId, Ss:KoreSorts)) => sortVarsIn(sortList(Ss))
  rule patSortVars(P:KorePattern) => sortVarsIn(sortsHere(P)) |Set patsSortVars(subPatterns(P))
  rule patsSortVars(.List) => .Set
  rule patsSortVars(ListItem(P:KorePattern) L) => patSortVars(P) |Set patsSortVars(L)
  rule bindersAgree(P:KorePattern) => bindersAgreeAt(varAt(P), P)
  // PATWALK: a binder's operands are listed once (subPatterns(P)) and read by both walks.
  rule bindersAgreeAt(bindsVar(X:KItem, T:KoreSort), P:KorePattern) => bindersAgreeIn(X, T, subPatterns(P))
  rule bindersAgreeIn(X:KItem, T:KoreSort, Ps) => freeSortsAll(X, Ps) <=Set SetItem(T) andBool allBindersAgree(Ps)
  rule bindersAgreeAt(_, P:KorePattern) => allBindersAgree(subPatterns(P)) [owise]
  rule allBindersAgree(.List) => true
  rule allBindersAgree(ListItem(P:KorePattern) L) => bindersAgree(P) andBool allBindersAgree(L)

  // ---------------------------------------------------------------- 3. imports (kk:t415)
  //
  // Each import names a module that appears earlier in the text (kore-syntax.md:317): one the text
  // does not hold, one after the importing module, and the importing module itself fail. Each
  // import comes before every other sentence of its module (:318); "non-import declarations" are
  // the other sentences, a sentence being a single declaration (:241).

  // the module names earlier in the text
  rule importsMisordered(.KoreModules, _) => false
  rule importsMisordered(`kore'Module`(N:KoreId, Ss:KoreSentences, _:KoreAttrs) Ms:KoreModules, E)
    => importsMisplaced(Ss, E, false) orBool importsMisordered(Ms, E |Set SetItem(N))
  rule importsMisplaced(.KoreSentences, _, _) => false
  rule importsMisplaced(import N:KoreId _:KoreAttrs Ss:KoreSentences, E, D:Bool)
    => D orBool notBool N in E orBool importsMisplaced(Ss, E, D)
  rule importsMisplaced(_:KoreSentence Ss:KoreSentences, E, _) => importsMisplaced(Ss, E, true) [owise]

  // ---------------------------------------------------------------- module scope
  //
  // A module's scope is the module and, transitively, each module it imports (a declaration is in
  // scope in a module if it appears there or is in scope in a module it imports,
  // kore-syntax.md:320). Each module is read once, however many paths import it. Once the imports
  // are in order (3) every import names a module of the text and none is missing; a name no module
  // has is still recorded in <missing>, which is then $MODULE alone.

  rule modulesOf(.KoreModules) => .Map
  rule modulesOf(`kore'Module`(N:KoreId, Ss:KoreSentences, _:KoreAttrs) Ms:KoreModules)
    => modulesOf(Ms)::Map [ N:KoreId <- mod(Ss)::ModEntry ]

  // visited names, missing names, the verdict so far, the sentences in scope
  rule visit(_, .List, Sc) => Sc
  rule visit(Ms, ListItem(N:KoreId) Q, scope(V, X, C, L)) => visit(Ms, Q, scope(V, X, C, L))
    requires N in V
  rule visit(Ms, ListItem(N:KoreId) Q, scope(V, X, C, L))
    => visit(Ms, Q, scope(V SetItem(N), X SetItem(N), C &&C partial(ticketUnruled()), L))
    requires notBool N in V andBool notBool N in_keys(Ms)
  rule visit(Ms, ListItem(N:KoreId) Q, scope(V, X, C, L))
    => visitEntry(Ms, Q, {Ms:Map [ N:KoreId ]}:>ModEntry, scope(V SetItem(N), X, C, L))
    requires notBool N in V andBool N in_keys(Ms)
  rule visitEntry(Ms, Q, mod(Ss), scope(V, X, C, L))
    => visit(Ms, Q importsOf(Ss), scope(V, X, C, L sentenceList(Ss)))

  // NAMING (R4-NAME-07; DECISIONS F2, import order and duplicate imports): a module's scope is a set
  // of modules (kore-syntax.md:320: a declaration is in scope where it appears or is in scope in a
  // module imported), so the sentences read are those of the modules visit reaches, listed in the
  // order the text writes the modules (inTextOrder), never in the order the imports are visited. Two
  // texts that differ only in the order of a module's imports, or in an import written twice, reach
  // one set of modules and so read one List. Before NAMING the List was visit's, breadth first in
  // the written import order, so M importing U, V and M importing V, U read the two modules'
  // equations in two orders and answered a value in one and a ticket in the other.
  rule inTextOrder(scope(V, X, C, _), Ms:KoreModules) => scope(V, X, C, scopeText(Ms, V))
  rule inTextOrder(Sc, _) => Sc [owise]   // visit gives a scope(..) at every text: none reaches it
  rule scopeText(.KoreModules, _) => .List
  rule scopeText(`kore'Module`(N:KoreId, Ss:KoreSentences, _:KoreAttrs) Ms:KoreModules, V)
    => sentenceList(Ss) scopeText(Ms, V) requires N in V
  rule scopeText(`kore'Module`(N:KoreId, _:KoreSentences, _:KoreAttrs) Ms:KoreModules, V)
    => scopeText(Ms, V) requires notBool N in V
  rule importsOf(.KoreSentences) => .List
  rule importsOf(import N:KoreId _:KoreAttrs Ss:KoreSentences) => ListItem(N) importsOf(Ss)
  rule importsOf(_:KoreSentence Ss:KoreSentences) => importsOf(Ss) [owise]
  rule sentenceList(.KoreSentences) => .List
  rule sentenceList(S:KoreSentence Ss:KoreSentences) => ListItem(S) sentenceList(Ss)
  // The patterns of a module's own sentences: each axiom's and claim's, and each alias's right
  // side (kore-syntax.md:313, "the pattern is valid"). An alias's left side is condition 4's (7).
  rule patternsOf(.KoreSentences) => .List
  rule patternsOf(axiom { _:KoreSortVars } P:KorePattern _:KoreAttrs Ss:KoreSentences)
    => ListItem(P) patternsOf(Ss)
  rule patternsOf(`kore'Claim`(_:KoreSortVars, P:KorePattern, _:KoreAttrs) Ss:KoreSentences)
    => ListItem(P) patternsOf(Ss)
  rule patternsOf(alias _:KoreHead ( _:KoreSorts ) : _:KoreSort where _:KoreApp := P:KorePattern _:KoreAttrs Ss:KoreSentences)
    => ListItem(P) patternsOf(Ss)
  rule patternsOf(_:KoreSentence Ss:KoreSentences) => patternsOf(Ss) [owise]

  // ---------------------------------------------------------------- signature by name
  //
  // Sorts, and symbols and aliases, in scope, in Maps keyed by the name's token. A hooked-sort and
  // a hooked-symbol are declarations like the others, marked hooked. Every name has one
  // declaration in the text: a text that declares one twice is refused before a scope is read (1).
  //   The mark is no meaning of the keyword: kk:t405-hook-attribute [ruling.kore] (2), "kore-syntax.md
  // gives neither keyword a meaning; the hook's name is in the attribute" (read by hookForm and
  // hookOf). So a reader of a symbol's declaration reads a hooked-symbol as its symbol twin (a8's
  // ruling KEYWORD-UNREAD of 2026-12-15; before, isPlainSym and declGate read the mark, and a
  // hooked-symbol with no hook in form answered the gate's ticket where its twin had a value, the
  // HOOKFORM review's HF-01: controls c12822 ~ c12823, c12824 ~ c12825, c12826 ~ c12827). The mark
  // stays read only where a settled entry's reader's test names the sentence kind, as a test over the
  // written text and not as the keyword's meaning: kk:t400-ctor-functional [ruling.kore] (3), "declared
  // by a symbol sentence, not a hooked-symbol sentence" (ctorDecl, and widthHead, whose two-element
  // image needs t400's one value left unstated), and kk:t401-inj-ctor-distinct's test, worded the same
  // (t401Decl). The sort's mark (srt) is not touched by KEYWORD-UNREAD's lane and is read as before.
  // Alternative (MUTATIONS.toml hook-keyword-read): isPlainSym and declGate read the mark again.

  rule varCount(.KoreSortVars) => 0
  rule varCount(`kore'SortVars`(_:KoreId, Vs:KoreSortVars)) => 1 +Int varCount(Vs)
  rule sortCount(.KoreSorts) => 0
  rule sortCount(`kore'Sorts`(_:KoreSort, Ss:KoreSorts)) => 1 +Int sortCount(Ss)
  rule arityOf(srt(Vs:KoreSortVars, _)) => varCount(Vs)

  // sorts, symbols, axioms, the verdict on the sentence kinds
  rule readSentences(.List, G) => G
  rule readSentences(ListItem(S:KoreSentence) L, G) => readSentences(L, readSentence(S, G))

  rule readSentence(import _:KoreId _:KoreAttrs, G) => G   // read by the scope
  rule readSentence(sort N:KoreId { Vs:KoreSortVars } _:KoreAttrs, sig(So, Sy, Ax, C))
    => sig(So:Map [ N <- srt(Vs, false) ], Sy, Ax, C)
  rule readSentence(hooked-sort N:KoreId { Vs:KoreSortVars } _:KoreAttrs, sig(So, Sy, Ax, C))
    => sig(So:Map [ N <- srt(Vs, true) ], Sy, Ax, C)
  rule readSentence(symbol `kore'Head`(F:KoreSymbolId, Vs:KoreSortVars) ( As:KoreSorts ) : R:KoreSort _:KoreAttrs,
                    sig(So, Sy, Ax, C))
    => sig(So, Sy:Map [ F <- sym(Vs, As, R, false) ], Ax, C)
  rule readSentence(hooked-symbol `kore'Head`(F:KoreSymbolId, Vs:KoreSortVars) ( As:KoreSorts ) : R:KoreSort _:KoreAttrs,
                    sig(So, Sy, Ax, C))
    => sig(So, Sy:Map [ F <- sym(Vs, As, R, true) ], Ax, C)
  rule readSentence(alias `kore'Head`(F:KoreSymbolId, Vs:KoreSortVars) ( As:KoreSorts ) : R:KoreSort where _:KoreApp := _:KorePattern _:KoreAttrs,
                    sig(So, Sy, Ax, C))
    => sig(So, Sy:Map [ F <- ali(Vs, As, R) ], Ax, C)   // KK-ALIAS: an alias sentence alone does not bear (section 15)
  // The symbol map's writer invariant (CASTS1; k-rust-a8's rulings 1 and 3 of 2026-12-04). The three
  // rules above are the only writes of an entry into the symbol map, each of a SymDecl (sym or ali);
  // sigJoin (checkModules' scope signature kept per module) only joins maps those rules built, so it
  // writes no entry they did not. It starts as .Map (scopeSig, checkScope, read), reaches <symbols>
  // only through judge, which writes that cell alone, and
  // reaches facts(.., Sy), names(_, Sy) and cxSy(Cx) unchanged (noFacts holds .Map). So every entry
  // is a SymDecl. A reader takes the entry as a KItem, Sy[F] orDefault F (F, a KoreSymbolId, is no
  // SymDecl), and dispatches on it by a typed match; the helpers that read a declaration take a KItem.
  // An entry of another sort would mean this invariant broke, and no text reaches that case. What a
  // reader answers there is fixed per head (k-rust-a8's ruling 1 of 2026-12-04; CASTS1B). Eleven
  // sites whose result carries a ticket answer unsupported:invariant-off-sort (ticketOffSort), never a value:
  // declEv at mintParamAt, listMIntParamAt and noWidthAt, declHArgs at hookArgsOf, (CASTS2) declEv
  // at hookApp, lookupAt, listVal's LIST.size and silentAt, and (CASTS3) declSort's [owise] at
  // appSort (a SortOf, partial), symGateDecl at symGate (a Gate, notRead) and tokTripDecl at tokS2t
  // (an HArgs, hargsStop). Every other head answers
  // its own answer at an absent key, whatever its result's sort; that includes listVal's LIST.update
  // rules, which read the entry in a requires and answer ticketHook as at an absent key, concatKind,
  // whose requires fails as at an absent key. A widened helper's [owise]
  // is there for an alias or a declaration of another shape, and gives that answer through the head
  // only where the two coincide. Where they would not, the head hands the entry to a dispatcher of
  // its own whose [owise] is the absent answer: assocHeadDecl, njAppDeclSorts,
  // njOneValDecl, njCollElemDecl and appAloneDecl, and njNoOtherDecl, whose bodies
  // read cycResIs (njNoOtherDecl's [owise] takes an alias entry too, OWEDFIX: KK-ALIAS); and (CASTS2, the result sort's readers) cycResDecl, ccSameDecl,
  // restBDecl and tokDomDecl (njCollClosedDecl too, until it was removed with its unasked test). resultIn reads the result sort in place where a guard
  // beside it already answers at such an entry (dvEqHead, intCtorUnn) or where its kitemSort() is the head's own absent answer (resultAt). njVarAtDecl
  // gives the value njDeclMayBe's [owise] gave, by a rule of its own. (CASTS3) Helpers read by one
  // head alone take the entry and their [owise] gives that head's absent answer: arityOfSym
  // (symArity, 0), declArgSorts (ovlSorts, .KoreSorts), unitBy (unitOf, noUnit) and njInjAt (false,
  // so njInjIntoA reads the arguments); worldDecl answers through undDecl's [owise] (worldSym,
  // false) and jsonCtorBy through jsonCtorSig's (jsonCtor, jcNone). The readers of the other cast
  // families still cast (no default is argued for them yet, ruling 2 of 2026-12-04).
  rule readSentence(axiom { Vs:KoreSortVars } P:KorePattern `kore'Attrs`(Al:KoreAppList), sig(So, Sy, Ax, C))
    => sig(So, Sy, Ax ListItem(axiom { Vs } P `kore'Attrs`(Al)), C)

  // Validity reads the original patterns. Only the requested theory needs their normal forms.
  // Read after expansion so a connective in an alias and one in the enclosing sentence meet here.
  // Claims add no sentence (t692, Q65). The census still counts their marks as written (t454).
  rule canonAxioms(_, .List) => .List
  rule canonAxioms(At, ListItem(axiom { Vs:KoreSortVars } P:KorePattern `kore'Attrs`(Al:KoreAppList)) L)
    => ListItem(canonAxiom(At, svNames(Vs, 0, .Map, svPrefix("SortVarBound", Vs, svUnlisted(Vs, P, Al))), Vs, P, `kore'Attrs`(Al))) canonAxioms(At, L)
  rule canonAxioms(At, ListItem(X) L) => ListItem(X) canonAxioms(At, L) [owise]

  // NAMING (R4-NAME-01, R4-NAME-05, R4-NAME-06; DECISIONS F2): an axiom of the theory is read up to
  // its presentation, once, here, so that every later reader of the axioms (the rules, the stated
  // facts, the subsort relation, the equations) reads one sentence for every presentation of it.
  //   - Its sort variables. An axiom's sort variables are bound by its list (definition condition
  //     1a: every one it uses is listed), so its theory is the same under any one-to-one renaming of
  //     them (F2, alpha-renaming of axiom sort variables). Each is renamed by its place in the list,
  //     the I-th to SortVarBound<I> (svNames), in the pattern and in the attributes alike
  //     (subsort{P{R}, A{}}() reads the axiom's R). Every variable of the list is renamed at once and
  //     a sort variable is never a sort application, so no renaming captures a name in the pattern,
  //     where condition 1a leaves no unlisted name. The attributes are not bound by the list
  //     (kk:t418-variable-binding [ruling] (3)), so one may write a bare sort name the list does not
  //     hold, and a generated name equal to it would make two of the axiom's names one
  //     (NAMING2, review V07: axiom{X} with subsort{P{X,SortVarBound0},A{}}() would read
  //     P{SortVarBound0,SortVarBound0}). The generated names are therefore fresh in the axiom:
  //     svPrefix lengthens the prefix until no generated name is one the axiom writes unlisted
  //     (svUnlisted). No text writes infinitely many names, so a prefix is found.
  //     Before NAMING the names were kept as written, and two axioms' variables written alike were
  //     read as one name (R4-NAME-01: subsort{P{R},A{}}() on one axiom and subsort{P{R},B{}}() on
  //     another gave P{R} a common lower sort that P{R} and P{S} did not). Neither the written names
  //     nor the generated ones say whether two axioms' schemas share an instance: each axiom's sort
  //     variables are quantified on their own (DECISIONS F4, Q71), and the subsort closure's negative
  //     readers ask subOpen (section 18) before they read a missing pair as no pair (NAMING2, V01).
  //   - Its domain values. A string literal denotes the string its escapes write (kore-syntax.md:17-77;
  //     decodeLit, section 11), so \dv{S}("\x31") and \dv{S}("1") are one pattern (F2, reprints with
  //     equivalent escapes). Each \dv is written in the one spelling an end writes (strDv, section
  //     11), so every reader that compares a literal's text or reads it by its form reads one text.
  //     A \dv no escape of KORE's decodes (decBad; no lexed text holds one) is kept as written.
  // The axiom's element and set variables keep their names: a reader that would read a bound name as
  // a free one is fixed where it reads (freeIn, NAMING, R4-NAME-03). The alias definitions
  // and every other sentence are not rewritten, and the census of written literals reads the text as
  // written (writtenCensus). canonAxiomBy has one rule: the walk rebuilds every axiom and every
  // attribute, so canonSentence gives expd and renameAttrs expl. A stop could come only from
  // rebuild's, canonAll's or renameAttrs' [owise], from the order (ordRank's or patFields' [owise],
  // ordTextBy at a literal that does not decode) or from canonJoin's opsStop. None is reached:
  // subPatterns lists each form's operands in the number and kind rebuild takes back, and canonAll
  // reads one per operand; patRank ranks every form of KorePattern, a rank shared only by the two
  // kinds of variable, whose four pairs patFields orders, so patFields is asked at two forms of one
  // rank only; and every \dv decodes, a written one because kayo's lexer, as kore-syntax.k's
  // KoreString token, admits only KORE's escapes, \u and \U at scalar values alone, and one canonDv
  // writes because dvSpell's writers write no backslash but encStr's, which are those escapes, of
  // a decoded text's characters, or keep a written \dv (heldPat). A [owise] that kept the axiom as written stood
  // here before, reached by no text, and was removed with nothing that reads its answer.
  rule svNames(.KoreSortVars, _, Th, _) => Th
  rule svNames(`kore'SortVars`(V:KoreId, Vs:KoreSortVars), I, Th, Pf)
    => svNames(Vs, I +Int 1, Th:Map [ V <- koreIdOf(Pf +String Int2String(I)) ], Pf)
  rule svUnlisted(Vs:KoreSortVars, P:KorePattern, Al:KoreAppList) => (patSortVars(P) |Set patsSortVars(attrList(Al))) -Set varSet(Vs)
  rule svPrefix(Pf:String, Vs:KoreSortVars, Un:Set) => svPrefix(Pf +String "x", Vs, Un) requires svClash(Pf, 0, Vs, Un)
  rule svPrefix(Pf:String, _:KoreSortVars, _:Set) => Pf [owise]
  rule svClash(_:String, _:Int, .KoreSortVars, _:Set) => false
  rule svClash(Pf:String, I:Int, `kore'SortVars`(_:KoreId, Vs:KoreSortVars), Un:Set)
    => koreIdOf(Pf +String Int2String(I)) in Un orBool svClash(Pf, I +Int 1, Vs, Un)
  rule svRenamed(_, .KoreSortVars) => .KoreSortVars
  rule svRenamed(Th, `kore'SortVars`(V:KoreId, Vs:KoreSortVars)) => `kore'SortVars`(svOne(Th, V), svRenamed(Th, Vs))
  rule svOne(Th, V:KoreId) => {Th:Map [ V ]}:>KoreId requires V in_keys(Th) andBool isKoreId(Th:Map [ V ])
  rule svOne(_, V:KoreId) => V [owise]   // svNames lists every variable: none reaches it
  rule canonAxiom(At, Th, Vs:KoreSortVars, P:KorePattern, `kore'Attrs`(Al:KoreAppList))
    => canonAxiomBy(canonSentence(At, Th, P), renameAttrs(Th, attrList(Al)), Vs, P, `kore'Attrs`(Al), Th, At)
  rule canonAxiomBy(expd(Q:KorePattern), expl(L), Vs:KoreSortVars, P:KorePattern, _, Th, At)
    => axiom { svRenamed(Th, Vs) } writtenKind(At, Th, P, Q) `kore'Attrs`(appsOf(L))
  // Attribute arguments use pattern syntax without the sort checks or the denotation
  // of theory patterns (t418 (3), t751 (6)). In particular t409 reads a string in
  // priority, never a conjunction containing one. Only rename the sort references
  // together with the axiom as above. Rebuild preserves each node, order and literal.
  rule renameAttrs(_, .List) => expl(.List)
  rule renameAttrs(Th, ListItem(P:KorePattern) L) => expCons(renameAttr(Th, P), renameAttrs(Th, L))
  rule renameAttrs(_, _) => expsStop(ticketUnbuilt()) [owise]
  rule renameAttr(Th, `kore'ElemVar`(N:KoreId, S:KoreSort)) => expd(`kore'ElemVar`(N, substSort(Th, S)))
  rule renameAttr(Th, `kore'SetVar`(N:KoreSetVarId, S:KoreSort)) => expd(`kore'SetVar`(N, substSort(Th, S)))
  rule renameAttr(Th, P:KorePattern) => rebuild(P, Th, renameAttrs(Th, subPatterns(P))) [owise]
  rule appsOf(.List) => .KoreAppList
  rule appsOf(ListItem(A:KoreApp) L) => `kore'AppList`(A, appsOf(L))
  rule appsOf(ListItem(_) L) => appsOf(L) [owise]   // rebuild gives an application at an application: none reaches it
  // t03 and t05 distinguish a rewrite's written result from its ensures.
  // Find the separator in written order, through the same units as side.
  // Inside either operand, and on an ordinary right side, all meet laws
  // apply. Do not let sorting an ordinary meet create an ensures.
  rule canonSentence(At, Th, \rewrites { S:KoreSort } ( L:KorePattern , R:KorePattern ))
    => canonRw(rebuild(\rewrites { S } ( L , R ), Th, expCons(canonPat(At, Th, L), expCons(canonResult(At, Th, S, ensSplit(At, ensOps(At, Th, topless(R)))), expl(.List)))))
  // The separator is found on the written right side's top \and of two conjuncts, and each conjunct
  // is read in its normal form before the ensures form is asked of it (ensOps; a8's ruling
  // FORM-BEFORE-IDEM: the form is keyed at the sentence's top, inside operands normalize):
  // \and(\and(E, E), b(X)) is t05's \and(E, b(X)), the ensures conjunct written twice
  // (invariance r18, c11817 under duplicate-operand). The alternative, each conjunct asked as
  // written, is the mutation ensures-conjunct-read-as-written (MUTATIONS.toml).
  rule ensOps(At, Th, \and { S:KoreSort } ( `kore'Patterns`(P1:KorePattern, `kore'Patterns`(P2:KorePattern, .KorePatterns)) ))
    => ensOpsBy(S, canonPat(At, Th, P1), canonPat(At, Th, P2), \and { S } ( `kore'Patterns`(P1, `kore'Patterns`(P2, .KorePatterns)) ))
  rule ensOps(_, _, P:KorePattern) => P [owise]
  rule ensOpsBy(S:KoreSort, expd(Q1:KorePattern), expd(Q2:KorePattern), _) => \and { S } ( `kore'Patterns`(Q1, `kore'Patterns`(Q2, .KorePatterns)) )
  rule ensOpsBy(_, _, _, P:KorePattern) => P [owise]
  // UNITS at a rewrite axiom's left side (OWEDFIX): a left side read as \bottom (\and(L, \bottom),
  // \and(L, \not(\top)), ..) denotes no element at any valuation. The axiom states that every
  // element of its left side has a successor in its right side (introduction-to-matching-logic.tex:
  // 1965-1970), which holds of no element: it holds in every model, as \top does. The two
  // conventions that complete the axioms read it to the same effect (kk:t02-step-successors
  // [ruling.kore]): it applies at no state, so it restricts no rule of a larger number (1), and its
  // disjunct in the closure (2), \exists x. \and(\and(\bottom, ..), \in(Y, R)), is \bottom, the unit
  // of that \or. So the axiom is read as \top, a sentence that states nothing. Before UNITS kore.k
  // read \and(L, \bottom) as a left side with a premise that fails and gave the same step; read
  // \bottom it would be no form the rule reader takes (measured: unsupported:connective).
  rule canonRw(expd(\rewrites { S:KoreSort } ( \bottom { _:KoreSort } ( ) , _:KorePattern ))) => expd(\top { S } ( ))
  rule canonRw(E:Exp) => E [owise]
  rule canonSentence(At, Th, P:KorePattern) => canonPat(At, Th, P) [owise]
  rule canonResult(At, Th, S:KoreSort, ensPart(Q:KorePattern, E:KorePattern))
    => rebuild(\and { S } ( Q , E ), Th, canonAll(At, Th, ListItem(Q) ListItem(E)))
  rule canonResult(At, Th, _, ensNone(P:KorePattern)) => ordinaryResult(At, canonPat(At, Th, P))
  rule canonResult(At, Th, S:KoreSort, ensPlain(Q:KorePattern, E:KorePattern)) => ordinaryResult(At, canonPat(At, Th, \and { S } ( Q , E )))
  // An ordinary right side whose read form is a meet of a term Q and a predicate E of the ensures
  // form, in either order (an ensures-form conjunct beside a unit or a copy, \or(\and(Q, E),
  // \bottom), \or(\and(Q, E), \and(E, Q)), ..), was not written as t05's form, so it is no ensures
  // (a8's ruling FORM-BEFORE-IDEM, amended: t05's convention is keyed on the written form; read by
  // its plain meaning where it is not). It is written \and(Q, \and(E)), the one-operand \and around
  // E denoting E (kk:t745), a form ensSplit reads as the plain meet (ensPlain, kore-theory.k section
  // 2) and never as t05's \and(Q, E) or \and(E, Q). Before, \and(E, Q) was written here, which
  // ENSFORM's rule [ensures-split-term-second] reads as an ensures (review r18 theory3-review, probes
  // e1, e2 under undefined-rhs-does-not-block). The alternative is the mutation
  // ensures-plain-meet-as-ensures (MUTATIONS.toml).
  rule ordinaryResult(At, expd(\and { S:KoreSort } ( Q:KorePattern , E:KorePattern )))
    => expd(\and { S } ( Q , \and { S } ( `kore'Patterns`(E, .KorePatterns) ) )) requires ensForm(At, E) andBool notBool isPred(Q)
  rule ordinaryResult(At, expd(\and { S:KoreSort } ( E:KorePattern , Q:KorePattern )))
    => expd(\and { S } ( Q , \and { S } ( `kore'Patterns`(E, .KorePatterns) ) ))
    requires ensForm(At, E) andBool notBool isPred(Q) andBool notBool (ensForm(At, Q) andBool notBool isPred(E))
  rule ordinaryResult(_, X) => X [owise]
  // NORMREAD. At each valuation \and is intersection and \or union (kk:t745 (2), (3)(a)).
  // Associativity permits flattening each maximal run and rebuilding it right-associated.
  // Commutativity permits sorting its operands after reading them. Idempotence (P ∩ P = P,
  // P ∪ P = P) permits writing an operand once where it occurs more than once after its own
  // normalization (a8's ruling NORMREAD-IDEM, 2026-12-15; canonJoin, opsOnce).
  // The carrier is the unit of intersection, so drop \top, returning \top for the empty meet.
  // A singleton meet is its operand, and so is a singleton union (canonFold); at a sentence's top
  // a read form of a generator's form is written as a one-operand union again (orBare), since the
  // no-junk readers ask for an explicit disjunction. A union left with no operand is \bottom
  // (canonFold).
  // These are identities of sets at every valuation, hence also under binders and applications.
  // In particular \in(X,A) entails \ceil(A) by nonempty intersection (kk:t746).
  // hasMember can compare the two normalized A's directly, without assuming A is a singleton.
  rule canonPat(_, Th, `kore'ElemVar`(N:KoreId, S:KoreSort)) => expd(`kore'ElemVar`(N, substSort(Th, S)))
  rule canonPat(_, Th, `kore'SetVar`(N:KoreSetVarId, S:KoreSort)) => expd(`kore'SetVar`(N, substSort(Th, S)))
  rule canonPat(At, Th, \dv { S:KoreSort } ( L:KoreString )) => expd(canonDv(At, substSort(Th, S), L, decodeLit(unquote(kstring(L)))))
  rule canonPat(At, Th, \and { S:KoreSort } ( Ps:KorePatterns ))
    => canonJoin(true, substSort(Th, S), canonAll(At, Th, dropTops(conjAll(Ps))))
  rule canonPat(At, Th, \or { S:KoreSort } ( Ps:KorePatterns ))
    => canonJoin(false, substSort(Th, S), canonAll(At, Th, disjAll(Ps)))
  rule canonPat(At, Th, P:KorePattern) => rebuild(P, Th, canonAll(At, Th, subPatterns(P))) [owise]
  // UNITS (OWEDFIX, k-rust-a8's ruling A2 on INSIDE403 and its extension at lane E5's c10524):
  // the connectives' units and zeros, read after the operands, so that a reader reads a sentence
  // whatever the spelling (INSIDE403: forcedeq-written read a bare \equals alone; c10524:
  // retryPrem read no premise \not(\and(.., \bottom))). Each is an identity of sets at every
  // valuation (introduction-to-matching-logic.tex:731-735, \not the complement and \and the
  // intersection; :679-684, \top the carrier, \bottom the empty set and \or the union),
  // so it holds at every position: an axiom's pattern, under a binder, an application or a
  // connective, a premise, a start. Each keeps the sort: every operand of \and{S}, \or{S},
  // \not{S} and \implies{S} is at S.
  //   - \and{S} with a \bottom operand is \bottom{S}: the empty set is the zero of intersection
  //     (canonJoin). An operand read as \top is dropped as a written one is.
  //   - \or{S} with a \top operand is \top{S}: the carrier is the zero of union; a \bottom operand
  //     is dropped, the unit of union (canonJoin). Left with one operand it is that operand, with
  //     none \bottom{S} (canonFold).
  //   - \not{S}(\top{S}()) is \bottom{S}() and \not{S}(\bottom{S}()) is \top{S}(): the complement
  //     of the carrier and of the empty set (tex:681; canonNot).
  //   - \implies{S}(\top{S}(), Q) is Q and \implies{S}(\bottom{S}(), Q) is \top{S}(): \implies is
  //     \or(\not(P), Q) (tex:680), so by the two rules above (canonImp).
  // An \implies stays where the written form is a key a convention reads (impKeyed), so that no
  // sentence gains or loses one here:
  //   - Q an \equals with an application of a function symbol as an operand: \implies(\top,
  //     \equals(f(..), Q')) is f's equation axiom and the bare \equals is none
  //     (kk:t12-eq-priority-owise [ruling.kore], 2nd bullet, \top among the premises), and the two
  //     have one theory only where f has no sibling whose number orders against it (its 5th
  //     bullet); the mirrored operand order is read the same way (eqOriented, kore-eval.k). At the
  //     premise \bottom such an axiom states nothing either way, and is kept so that t12's numbers
  //     are counted as written;
  //   - Q a \rewrites: the bare form is a rule of the step (kk:t02-step-successors), the wrapped
  //     one is not;
  //   - Q an \implies: the bare form would be the sentence's \implies, which t12 (\implies(P,
  //     \equals(f(..), ..))) and t02 (\implies(L, \next(R))) key.
  // A premise is canonicalized before the \implies is read, so K's premise \and{R}(\top, \top),
  // and c10524's \not(\and(\in(..), \bottom)), are \top there.
  // The alternatives, each rule as before OWEDFIX, are the mutations owedfix-a2-implies-top-kept
  // and owedfix-a2-and-bottom-kept (MUTATIONS.toml).
  rule canonPat(At, Th, \implies { S:KoreSort } ( P:KorePattern , Q:KorePattern ))
    => canonImp(At, rebuild(\implies { S } ( P , Q ), Th, canonAll(At, Th, ListItem(P) ListItem(Q))))
  rule canonImp(At, expd(\implies { _:KoreSort } ( \top { _:KoreSort } ( ) , Q:KorePattern ))) => expd(Q)
    requires notBool impKeyed(At, Q)
  rule canonImp(At, expd(\implies { S:KoreSort } ( \bottom { _:KoreSort } ( ) , Q:KorePattern ))) => expd(\top { S } ( ))
    requires notBool impKeyed(At, Q)
  rule canonImp(_, E:Exp) => E [owise]
  rule canonPat(At, Th, \not { S:KoreSort } ( P:KorePattern ))
    => canonNot(rebuild(\not { S } ( P ), Th, canonAll(At, Th, ListItem(P))))
  rule canonNot(expd(\not { S:KoreSort } ( \top { _:KoreSort } ( ) ))) => expd(\bottom { S } ( ))
  rule canonNot(expd(\not { S:KoreSort } ( \bottom { _:KoreSort } ( ) ))) => expd(\top { S } ( ))
  rule canonNot(E:Exp) => E [owise]
  rule canonZero(_, .List) => false
  rule canonZero(true, ListItem(\bottom { _:KoreSort } ( )) _) => true
  rule canonZero(false, ListItem(\top { _:KoreSort } ( )) _) => true
  rule canonZero(B:Bool, ListItem(_) L) => canonZero(B, L) [owise]
  rule impKeyed(At, \equals { _:KoreSort , _:KoreSort } ( A:KorePattern , B:KorePattern )) => impFnApp(At, A) orBool impFnApp(At, B)
  rule impKeyed(_, \rewrites { _:KoreSort } ( _:KorePattern , _:KorePattern )) => true
  rule impKeyed(_, \implies { _:KoreSort } ( _:KorePattern , _:KorePattern )) => true
  rule impKeyed(_, _) => false [owise]
  rule impFnApp(At, `kore'App`(F:KoreSymbolId, _:KoreSorts, _:KorePatterns)) => fnAttr(At, F)
  rule impFnApp(_, _) => false [owise]
  rule canonAll(_, _, .List) => expl(.List)
  rule canonAll(At, Th, ListItem(P:KorePattern) L) => expCons(canonPat(At, Th, P), canonAll(At, Th, L))
  rule canonAll(_, _, _) => expsStop(ticketUnbuilt()) [owise]
  // The zeros first (UNITS, above). An operand read as \top (\and) or \bottom (\or) is dropped, and
  // one read as a run of the same connective is spliced, as written ones are.
  rule canonJoin(true, S:KoreSort, expl(L)) => expd(\bottom { S } ( ))
    requires canonZero(true, L)
  rule canonJoin(false, S:KoreSort, expl(L)) => expd(\top { S } ( ))
    requires canonZero(false, L)
  rule canonJoin(true, S:KoreSort, expl(L)) => canonSorted(true, S, opsOnce(opsSort(noKey, dropTops(conjAll(toPats(L)))))) [owise]
  // Removing a meet with top may expose another union. Splice it too, by
  // associativity, before ordering the disjuncts of this outer union.
  rule canonJoin(false, S:KoreSort, expl(L)) => canonSorted(false, S, opsOnce(opsSort(noKey, dropBottoms(disjAll(toPats(L)))))) [owise]
  // NORMREAD-IDEM (a8's ruling of 2026-12-15; owed-miss ledger (32) and (33)): each operand once.
  // \and{S}(P1, .., Pn) denotes [P1] ∩ .. ∩ [Pn] and \or{S}(P1, .., Pn) [P1] ∪ .. ∪ [Pn] at every n
  // and every valuation (kk:t745-propositional-connectives-quantifiers (2), (3)(a)), and a set met
  // with or joined to itself is that set, so an operand written twice adds nothing. The operands are
  // compared after their own normalization (canonAll, then this run's flattening and units), by K
  // identity, and, where both are a binder, up to a renaming of their bound variables (opsHas,
  // below). The first copy in the sorted order is kept, so
  // the node is a function of its operands' set. The arity the readers count is then the number of
  // distinct operands: \not(\and(st(X0), done, done)) is read as the apart form of two (ledger (33)),
  // \or{D}(c, c, \bottom) as the one-generator no-junk sentence (ledger (32)). A meet left with one
  // operand is that operand (canonFold); so is a union (canonFold, orBare at a sentence's top). The alternative, every occurrence
  // kept as before NORMREAD-IDEM, is the mutation normread-idem-copies-kept (MUTATIONS.toml).
  rule opsOnce(opsOk(L)) => opsOk(opsOnceIn(L, .List))
  rule opsOnce(O) => O [owise]
  rule opsOnceIn(.List, Acc:List) => Acc
  rule opsOnceIn(ListItem(P) L:List, Acc:List) => opsOnceIn(L, #if opsHas(Acc, P) #then Acc #else Acc ListItem(P) #fi)
  // A copy up to its bound names (THEORY3; a8's ruling FORM-BEFORE-IDEM, 2026-12-15, which extends
  // NORMREAD-IDEM's copies to \exists and \forall copies equal up to bound-variable renaming).
  // \exists{S}(x:T, P) denotes the union over M_T of [P] at x so valued, and \forall the
  // intersection (kk:t745-propositional-connectives-quantifiers (2), (3)(a); tex:727-742), and \mu,
  // \nu the least and greatest fixpoint over the set variable; none of the four reads the name x
  // outside P, so renaming a binder's variable together with every occurrence it binds, to a name
  // that no occurrence in P it does not bind carries, gives a pattern of the same set at every
  // valuation. Two such patterns are one set, and the second copy adds nothing to an \and or \or.
  // The test is the standard alpha-equivalence, read on both patterns in step (alphaEq): the
  // binders passed are two lists of variables, the innermost last, one per pattern, pushed in step
  // (each the same construct at the same sorts, the variables of one sort); a variable occurrence
  // on each side is bound by the innermost entry of its own list with its name and sort (alphaIdx),
  // and the two occurrences agree only where both are bound at the same depth or both are free and
  // the same variable. So a free variable is compared by name, the siblings' shared names stay
  // fixed, and an occurrence bound on one side and free on the other, or bound by binders at two
  // depths, tells them apart: no renaming captures. Every other node is compared by its form with
  // its operands blanked (alphaShell, rebuild at the identity instance: one constructor, symbol and
  // sorts) and then operand by operand. Unlike condAlpha, which renames under the constructs a
  // final holds only (condWalked), this walks every construct, so it needs no fallback to identity.
  // It is asked only where both operands are binders and not K-identical (identity is the first
  // test), so a run with no quantified copy computes no walk. Copies that differ in a bound name
  // under some other head (c(\exists X. P) beside c(\exists Y. P')) are both kept (a residue, sound).
  // The alternative, copies compared by identity alone, is the mutation
  // normread-idem-alpha-copies-kept (MUTATIONS.toml).
  rule opsHas(Acc:List, P) => P in Acc orElseBool (opsBinder(P) andThenBool opsHasAlpha(Acc, P))
  rule opsBinder(P:KorePattern) => isBindsVar(varAt(P))
  rule opsBinder(_) => false [owise]
  rule isBindsVar(bindsVar(_, _)) => true
  rule isBindsVar(_) => false [owise]
  rule opsHasAlpha(.List, _) => false
  rule opsHasAlpha(ListItem(Q:KorePattern) L, P:KorePattern) => alphaEq(.List, .List, Q, P) orElseBool opsHasAlpha(L, P)
  rule opsHasAlpha(ListItem(_) L, P) => opsHasAlpha(L, P) [owise]
  rule alphaEq(BL, BR, `kore'ElemVar`(X:KoreId, S:KoreSort), `kore'ElemVar`(Y:KoreId, T:KoreSort))
    => alphaVarEq(alphaIdx(BL, `kore'ElemVar`(X, S)), alphaIdx(BR, `kore'ElemVar`(Y, T)), `kore'ElemVar`(X, S), `kore'ElemVar`(Y, T))
  rule alphaEq(BL, BR, `kore'SetVar`(X:KoreSetVarId, S:KoreSort), `kore'SetVar`(Y:KoreSetVarId, T:KoreSort))
    => alphaVarEq(alphaIdx(BL, `kore'SetVar`(X, S)), alphaIdx(BR, `kore'SetVar`(Y, T)), `kore'SetVar`(X, S), `kore'SetVar`(Y, T))
  rule alphaEq(BL, BR, \exists { S:KoreSort } ( `kore'ElemVar`(X:KoreId, T:KoreSort) , P:KorePattern ),
                       \exists { S } ( `kore'ElemVar`(Y:KoreId, T) , Q:KorePattern ))
    => alphaEq(BL ListItem(`kore'ElemVar`(X, T)), BR ListItem(`kore'ElemVar`(Y, T)), P, Q)
  rule alphaEq(BL, BR, \forall { S:KoreSort } ( `kore'ElemVar`(X:KoreId, T:KoreSort) , P:KorePattern ),
                       \forall { S } ( `kore'ElemVar`(Y:KoreId, T) , Q:KorePattern ))
    => alphaEq(BL ListItem(`kore'ElemVar`(X, T)), BR ListItem(`kore'ElemVar`(Y, T)), P, Q)
  rule alphaEq(BL, BR, \mu { } ( `kore'SetVar`(X:KoreSetVarId, T:KoreSort) , P:KorePattern ),
                       \mu { } ( `kore'SetVar`(Y:KoreSetVarId, T) , Q:KorePattern ))
    => alphaEq(BL ListItem(`kore'SetVar`(X, T)), BR ListItem(`kore'SetVar`(Y, T)), P, Q)
  rule alphaEq(BL, BR, \nu { } ( `kore'SetVar`(X:KoreSetVarId, T:KoreSort) , P:KorePattern ),
                       \nu { } ( `kore'SetVar`(Y:KoreSetVarId, T) , Q:KorePattern ))
    => alphaEq(BL ListItem(`kore'SetVar`(X, T)), BR ListItem(`kore'SetVar`(Y, T)), P, Q)
  rule alphaEq(BL, BR, P:KorePattern, Q:KorePattern)
    => (varAt(P) ==K notVar andBool varAt(Q) ==K notVar)
       andThenBool alphaShellOk(alphaShell(P)) andThenBool alphaShell(P) ==K alphaShell(Q)
       andThenBool alphaEqAll(BL, BR, subPatterns(P), subPatterns(Q)) [owise]
  rule alphaEqAll(_, _, .List, .List) => true
  rule alphaEqAll(BL, BR, ListItem(P:KorePattern) Ps, ListItem(Q:KorePattern) Qs) => alphaEq(BL, BR, P, Q) andThenBool alphaEqAll(BL, BR, Ps, Qs)
  rule alphaEqAll(_, _, _, _) => false [owise]
  rule alphaVarEq(I:Int, J:Int, P:KorePattern, Q:KorePattern) => I ==Int J andBool (I >=Int 0 orBool P ==K Q)
  rule alphaIdx(.List, _) => -1
  rule alphaIdx(L ListItem(W), V) => #if W ==K V #then `sizeList`(L) #else alphaIdx(L, V) #fi
  rule alphaShell(P:KorePattern) => rebuild(P, .Map, expl(alphaBlanks(subPatterns(P))))
  rule alphaBlanks(.List) => .List
  rule alphaBlanks(ListItem(_) L) => ListItem(\top { koreIdOf("AlphaShell") } ( )) alphaBlanks(L)
  rule alphaShellOk(expd(_)) => true
  rule alphaShellOk(_) => false [owise]
  rule canonJoin(_, _, expsStop(T)) => expStop(T)
  rule canonSorted(B, S:KoreSort, opsOk(L)) => expd(canonFold(B, S, L))
  rule canonSorted(_, _, opsStop(T)) => expStop(T)
  rule canonFold(true, S:KoreSort, .List) => \top { S } ( )
  rule canonFold(true, _, ListItem(P:KorePattern)) => P
  rule canonFold(true, S:KoreSort, ListItem(P:KorePattern) ListItem(Q:KorePattern) L)
    => canonMeet(S, P, canonFold(true, S, ListItem(Q) L))
  // t411 reads a bare set variable beside the remaining conjuncts on the right.
  // Place a leading set variable there by commutativity, always after sorting.
  rule canonMeet(S:KoreSort, V:KoreSetVar, P:KorePattern)
    => \and { S } ( `kore'Patterns`(P, `kore'Patterns`(V, .KorePatterns)) )
  rule canonMeet(S:KoreSort, P:KorePattern, Q:KorePattern)
    => \and { S } ( `kore'Patterns`(P, `kore'Patterns`(Q, .KorePatterns)) ) [owise]
  rule canonFold(false, S:KoreSort, ListItem(P:KorePattern) ListItem(Q:KorePattern) L)
    => \or { S } ( `kore'Patterns`(P, `kore'Patterns`(canonFold(false, S, ListItem(Q) L), .KorePatterns)) ) requires L =/=K .List
  rule canonFold(false, S:KoreSort, L) => \or { S } ( toPats(L) ) [owise]
  // A union of no set is the empty set (kk:t745-propositional-connectives-quantifiers (3)(a):
  // \or{S}() denotes the union of no operand, \bottom is the empty set, tex:679-684), so an \or
  // with no operand left after its \bottom operands are dropped (canonJoin's dropBottoms:
  // \or(\bottom, \bottom), \or{S}() written so) is read as \bottom{S}(), as a written \bottom is
  // (blind round 3, B3DV-02: before, the node \or{S}() was kept, and a sentence \or(\bottom,
  // \bottom) read as another sentence than \bottom{S}(): a ticket where \bottom gave a value).
  // The alternative, the node kept at arity zero, is the mutation normread-empty-union-kept
  // (MUTATIONS.toml).
  rule canonFold(false, S:KoreSort, .List) => \bottom { S } ( )
  // A union of one set is that set (kk:t745-propositional-connectives-quantifiers (3)(a): \or{S}(P)
  // denotes [P] at every valuation), so a one-operand \or is read as its operand (THEORY3; a8's
  // ruling FORM-BEFORE-IDEM, 2026-12-15: NORMREAD-IDEM's read form where a sentence is read by its
  // plain meaning, and inside operands). Before, the node was kept at arity one wherever it stood,
  // so \or(S, S) of a one-value or no-confusion sentence, and \or(S, \bottom), read as \or(S), a form
  // none of those readers takes, while \and(S, S) read as S: the fact was withheld (invariance
  // triage r18 families D1, L1; probes h02, h05, k3, k4, a1), and \or(w, w) as an equation's
  // value read as \or(w), no value (c10513's twin). The node is written back at one place only, the
  // top of a sentence whose read form has a generator's form, an application under a prefix of
  // \exists, however it is written (orBare, orKept; theoryHeld): that is the one-generator
  // no-junk sentence \or{D}(c(..), \bottom{D}()), read as \or{D}(c(..)), which the no-junk readers
  // (njAt, njOneGens, ovlNjBody, soleGenerator, hasCover) ask for as an explicit disjunction, and
  // \and{D}(\or{D}(c(..), \bottom{D}()), \top{D}()), which senBody holds as it. The sentence
  // \or{D}(Q) states what Q states, so writing the node there changes no sentence's meaning; a
  // written \and{D}(c(), c()) is read so too (c() is D's whole carrier either way). The kind a
  // sentence is read as is not changed by the unwrapping: writtenKind compares the written sentence
  // with the read one after canonPat, so \or(E, E) of an equation or \or(R, R) of a rule is marked
  // as no ranked equation or rule (unrankedBody), and t100 (4)'s errata are selected on the written
  // form before canonAxioms. The alternative, the node kept at every place as before, is the
  // mutation normread-one-operand-or-kept (MUTATIONS.toml).
  rule canonFold(false, _, ListItem(P:KorePattern)) => P
  rule orKept(\exists { _:KoreSort } ( _:KoreElemVar , P:KorePattern )) => orKept(P)
  rule orKept(`kore'App`(_:KoreSymbolId, _:KoreSorts, _:KorePatterns)) => true
  rule orKept(_) => false [owise]
  // A sentence whose read form is a generator's form, an application under a prefix of \exists
  // (orKept), however it is written: \or{D}(c(), \bottom{D}()), \and{D}(c(), c()), the bare
  // application c(), \exists{D}(Z, c()), .. . Each states what \or{D}(Q) states, Q its read form:
  // \or{D}(Q) denotes what Q does at every valuation (kk:t745 (3)(a), a union of one set is that
  // set), so writing the one-operand node changes no sentence's meaning, and every such sentence is
  // read as \or{D}(Q), the explicit disjunction the no-junk readers ask (review r18 theory3-review
  // T3R-02: before, the node was written back only where the sentence was written with an \or or an
  // \and at its top, so written bare the no-junk readers found no disjunction and the theory gave no
  // value where \or(c(), \bottom) gave one). An application carries no sort, so this is read after
  // canonAxioms, with the symbols (orBare in theoryHeld): D is the application's result sort at its
  // written sort arguments (instResult), and an \exists's written sort. The alternative, the node
  // written back on no sentence, is the mutation normread-bare-generator-sentence-unwrapped
  // (MUTATIONS.toml).
  rule orBare(_, .List) => .List
  rule orBare(Sy, ListItem(axiom { Vs:KoreSortVars } P:KorePattern As:KoreAttrs) L)
    => ListItem(axiom { Vs } orBareAt(Sy, P) As) orBare(Sy, L)
  rule orBare(Sy, ListItem(X) L) => ListItem(X) orBare(Sy, L) [owise]
  rule orBareAt(Sy, `kore'App`(F:KoreSymbolId, Ss:KoreSorts, Ts:KorePatterns))
    => \or { instResult(Sy:Map [ F ] orDefault F, Ss) } ( `kore'Patterns`(`kore'App`(F, Ss, Ts), .KorePatterns) )
  rule orBareAt(_, \exists { S:KoreSort } ( X:KoreElemVar , P:KorePattern ))
    => \or { S } ( `kore'Patterns`(\exists { S } ( X , P ), .KorePatterns) ) requires orKept(P)
  rule orBareAt(_, P:KorePattern) => P [owise]
  rule canonFold(true, S:KoreSort, ListItem(_) L) => canonFold(true, S, L) [owise]
  // One spelling per decided element, where sentences are read (NORMREAD; a8's ruling of 2026-12-10,
  // one spelling per element where the element is decided under the reading in force). A \dv is
  // written by dvSpell (section 11), the one writer ev's dvValue uses too, from the literal the
  // reader in force reads (canonLit), so a literal kore.k keeps from the text (a start, a rule's
  // side, a guard that a split copies into a conditioned final, an equation's member or premise)
  // and a literal a step writes are one term wherever their element is one: the seen set, the
  // finals set, condReqKnown's listHas and every reader of K identity see one term per element.
  // Each respelling keeps the pattern's meaning in every model of the reading in force, since the
  // spelling written reads back as the same literal (dvSpell's rules argue it per class). Where no
  // element is decided, or kore.k does not compute it (no literal, an escape, a ticket, an MInt
  // literal under a sort variable, the Float literals kore-float.k's speller holds), dvSpell holds
  // the \dv: strDv of its decoded string, as before, built there alone
  // (heldDec, heldPat), so a literal dvSpell writes itself never walks its text (strDv's encStr is a
  // step per character: a 20000-digit Int literal read where it was not would pass the poll bound).
  //   canonLit asks the reader only at the sorts whose literal has spellings strDv does not unify:
  // INT.Int (a numeral, t405, t466: "007" and "7" one integer), MINT.MInt (t427: "003P8" and
  // "3p8" one machine integer) and FLOAT.Float (t90, t141: "10.0e-1P1X8" and "1.0p1x8" one
  // datum). At any other sort strDv of the decoded string is already dvSpell's spelling: a String
  // or Bytes literal is its decoded string (strDv, dvLitStr, dvLitBytes), a Bool literal "true" or
  // "false", a token its decoded text (t440, dvLitTok), and a text that is no literal is held so;
  // so the reader is not run there. Even a numeral at a hookless sort is a token, where "007" and
  // "7" can differ (t440).
  //   An MInt literal is read only at a sort with no sort variable (sortGround). Which machine
  // integer "003P8" names at SortM{X} depends on X: where X's name writes another width than the
  // suffix the \dv is no literal of the sort (kk:t829-mint-literal-suffix-against-marks's decided
  // marks-width, t829-marks-width-no-literal), and then kk:t815-dv-outside-domain's decided
  // no-sentence makes "003P8" and "3p8" two patterns only the text's sentences constrain, two
  // elements in some models. Under a sort variable (a sort-parametric axiom, read before any
  // instance is taken) X is not known, so the two spellings are not stated one element at every
  // instance, and the literal is kept as written; at its instances it is read where it is
  // evaluated, at the instance's sort. An Int literal's numeral and a Float literal's suffix name
  // its value by the text alone (t405, t90 (1)-(2): the format is the suffix's), so no instance of a
  // sort changes which element they name.
  rule canonDv(At, S:KoreSort, L:KoreString, decOk(T)) => dvSpell(canonLit(At, S, L, T), S, heldDec(S, T))
  rule canonDv(_, S:KoreSort, L:KoreString, _) => \dv { S } ( L ) [owise]
  rule canonLit(At, S:KoreSort, _, T) => litOfInt(intLit(T)) requires domainSort(At, S, "INT.Int")
  rule canonLit(At, S:KoreSort, L:KoreString, _) => litOf(At, S, L)
    requires notBool domainSort(At, S, "INT.Int") andBool ((domainSort(At, S, "MINT.MInt") andBool sortGround(S)) orBool domainSort(At, S, "FLOAT.Float"))
  rule canonLit(_, _, _, _) => dvLitNone [owise]

  // t02 and t12 select rules and ranked equations by written form. Never promote a
  // stated fact to either by removing a conjunction. A singleton intersection records
  // that boundary with the same denotation (t745), for closedSen, impBody and leftAndTop.
  rule unrankedBody(S:KoreSort, P:KorePattern) => \and { S } ( `kore'Patterns`(P, .KorePatterns) )
  //   The kind (OWEDFIX, k-rust-a8's ruling on the pre-land review's probe g1): whether a sentence
  // is a rewrite axiom (t02), an equality with an application on the left under an \implies (the
  // form t12 ranks), or neither, is decided on the written sentence, before canonPat, and canonPat
  // never changes it. wkOf reads the kind of a pattern; where the read sentence Q has a kind its
  // written form P has not, the read form is marked by a singleton \and at the outermost place where
  // the written form departs from Q's kind (unrankedBody), which denotes what the bare form does
  // (t745) and which no reader takes for a rule or a ranked equation:
  //   - a rewrite axiom read from no written rewrite: the whole \rewrites;
  //   - an equation read from no written \implies: the whole \implies;
  //   - from a written \implies whose conclusion is no \equals: the \equals;
  //   - from a written \implies(_, \equals(L, _)) whose L is no application: the left side.
  // So \and(R, \top) around a rule, \implies(\top, f()) or \and(f(), \top) as an equality's left
  // side (g1, NORMREAD), \or(.., \bottom) around a sentence, all read to a ranked form by the units
  // (UNITS), keep the written sentence's kind. Before OWEDFIX the departures were listed one shape at
  // a time (a written \and, a written \and conclusion, a written \and left side), and g1's
  // \implies(\top, f()) left side gained f a number. The alternative is the mutation
  // owedfix-kind-read-from-canon (MUTATIONS.toml).
  rule wkOf(\rewrites { _:KoreSort } ( _:KorePattern , _:KorePattern )) => wkRewrite
  rule wkOf(\implies { _:KoreSort } ( _:KorePattern , \equals { _:KoreSort , _:KoreSort } ( _:KoreApp , _:KorePattern ) )) => wkEquation
  rule wkOf(_) => wkPlain [owise]
  rule writtenKind(_, _, W:KorePattern, \rewrites { S:KoreSort } ( P:KorePattern , Q:KorePattern ))
    => unrankedBody(S, \rewrites { S } ( P , Q ))
    requires wkOf(W) =/=K wkRewrite
  rule writtenKind(At, Th, W:KorePattern, \implies { R:KoreSort } ( P:KorePattern , \equals { S:KoreSort , R } ( A:KoreApp , B:KorePattern ) ))
    => wkMark(At, Th, W, R, P, S, A, B)
    requires wkOf(W) =/=K wkEquation
  // A written \and conclusion is marked at the \equals whatever its left side (before OWEDFIX too):
  // a conjunct beside the equality is no part of t12's form either way.
  rule writtenKind(_, _, \implies { _:KoreSort } ( _:KorePattern , \and { _:KoreSort } ( _:KorePatterns ) ),
                   \implies { R:KoreSort } ( P:KorePattern , \equals { S:KoreSort , R } ( A:KorePattern , B:KorePattern ) ))
    => \implies { R } ( P , unrankedBody(R, \equals { S , R } ( A , B )) )
    requires notBool isKoreApp(A)
  rule writtenKind(_, _, _, Q:KorePattern) => Q [owise]
  rule wkMark(_, _, \implies { _:KoreSort } ( _:KorePattern , C:KorePattern ), R, P, S, A, B) => wkMarkIn(C, R, P, S, A, B)
  // A sentence written as an \and or \or of copies (THEORY3; a8's ruling FORM-BEFORE-IDEM: inside
  // operands, normalize): its read form is its operand's, so the mark is placed where it would be on
  // the first operand written alone, and \and(E, E) of a plain sentence E reads as E written once
  // does (invariance triage r18, c10708's twin: the mark around the whole \implies left the fact
  // f() = k(a) unread where E alone gives it). The operand looked into is the first whose read form
  // is not the connective's unit (wkPick): an operand read as \top in an \and, or as \bottom in an
  // \or, is dropped from the read form (canonJoin; \and(\top, \top) and \not(\bottom) read as \top,
  // kk:t745), so \and(U, E) and \or(U, E) read as E as \and(E, U) and \or(E, U) do, U a unit,
  // whatever the order and however U is written (review r18 theory3-review T3R-01: looked into first
  // as written, a unit first fell to the whole mark). The unit is asked of the operand's read form
  // (canonPat), one operand at a time and only on this path. Whichever operand is looked into,
  // wkMark and wkMarkIn write a one-operand \and somewhere on the equality, so the sentence never
  // becomes an equation axiom it was not written as (c12709, c12710). The alternatives are the
  // mutations written-kind-copies-marked-whole (the whole \implies marked) and
  // written-kind-unit-looked-into (the first operand as written) (MUTATIONS.toml).
  rule wkMark(At, Th, \and { _:KoreSort } ( Ws:KorePatterns ), R, P, S, A, B) => wkMark(At, Th, wkPick(At, Th, true, Ws), R, P, S, A, B)
  rule wkMark(At, Th, \or { _:KoreSort } ( Ws:KorePatterns ), R, P, S, A, B) => wkMark(At, Th, wkPick(At, Th, false, Ws), R, P, S, A, B)
  rule wkPick(At, Th, B:Bool, `kore'Patterns`(W:KorePattern, Ws:KorePatterns))
    => #if wkUnit(B, canonPat(At, Th, W)) #then wkPick(At, Th, B, Ws) #else W #fi
  rule wkPick(_, _, _, .KorePatterns) => \top { koreIdOf("WkNone") } ( )   // all units: wkMark's owise, the whole mark
  rule wkUnit(true, expd(\top { _:KoreSort } ( ))) => true
  rule wkUnit(false, expd(\bottom { _:KoreSort } ( ))) => true
  // A union whose every operand is \bottom is read as \bottom{S}() (canonFold, B3DV-02), the unit
  // of an \or by the rule above (probe w7, \or(\or(\bottom, \bottom), E); c12716). Before, it was
  // read as the node \or{S}() of no operand and asked here by a rule of its own, which no read
  // form now reaches; it was removed with its mutation written-kind-empty-union-looked-into.
  rule wkUnit(_, _) => false [owise]
  rule wkMark(_, _, _, R, P, S, A, B) => unrankedBody(R, \implies { R } ( P , \equals { S , R } ( A , B ) )) [owise]
  rule wkMarkIn(\equals { _:KoreSort , _:KoreSort } ( _:KorePattern , _:KorePattern ), R, P, S, A, B)
    => \implies { R } ( P , \equals { S , R } ( unrankedBody(S, A) , B ) )
  rule wkMarkIn(_, R, P, S, A, B) => \implies { R } ( P , unrankedBody(R, \equals { S , R } ( A , B )) ) [owise]
  // A claim sentence (kk:t692-claim-sentence, settled): its form and the validity conditions on it
  // are an axiom's ((1); read by patternsOf, axiomPatternsOf, sortVarList and sentenceBindFails), and
  // it is no axiom of its module's theory ((2): a property claimed of the theory, to be proved of it,
  // that adds no condition on its models and no rewrite step, which a run by the theory's axioms
  // does not use). So the theory read here is unchanged by it: it enters neither the axioms nor the
  // verdict. Before CLAIM it answered ticketClaim, unsupported:claim. The alternative, taken
  // (MUTATIONS.toml): t692-claim-as-axiom-taken, the claim read as an axiom of the theory.
  rule [t692-claim-no-axiom]: readSentence(`kore'Claim`(_:KoreSortVars, _:KorePattern, _:KoreAttrs), sig(So, Sy, Ax, C))
    => sig(So, Sy, Ax, C)

  // ---------------------------------------------------------------- 4. declarations in scope (kk:t416)
  //
  // In a symbol or alias sentence, hooked or not, the argument and result sorts have declarations
  // in scope (kore-syntax.md:308): each sort the sorts hold, at any depth, is an instance of a sort
  // declaration in the module's scope, at as many sorts as the declaration has parameters. A sort
  // variable has no declaration and is not looked up (kk:t416, and kk:t413-inj-no-subsort-pair
  // reason (1)).

  rule declsUndeclared(_, .KoreSentences) => false
  rule declsUndeclared(So, symbol _:KoreHead ( As:KoreSorts ) : R:KoreSort _:KoreAttrs Ss:KoreSentences)
    => sortsUndeclared(So, As) orBool sortUndeclared(So, R) orBool declsUndeclared(So, Ss)
  rule declsUndeclared(So, hooked-symbol _:KoreHead ( As:KoreSorts ) : R:KoreSort _:KoreAttrs Ss:KoreSentences)
    => sortsUndeclared(So, As) orBool sortUndeclared(So, R) orBool declsUndeclared(So, Ss)
  rule declsUndeclared(So, alias _:KoreHead ( As:KoreSorts ) : R:KoreSort where _:KoreApp := _:KorePattern _:KoreAttrs Ss:KoreSentences)
    => sortsUndeclared(So, As) orBool sortUndeclared(So, R) orBool declsUndeclared(So, Ss)
  rule declsUndeclared(So, _:KoreSentence Ss:KoreSentences) => declsUndeclared(So, Ss) [owise]
  rule sortsUndeclared(_, .KoreSorts) => false
  rule sortsUndeclared(So, `kore'Sorts`(S:KoreSort, Ss:KoreSorts)) => sortUndeclared(So, S) orBool sortsUndeclared(So, Ss)
  rule sortUndeclared(_, _:KoreId) => false
  rule sortUndeclared(So, `kore'Sort'App`(N:KoreId, _:KoreSorts)) => true requires notBool N in_keys(So)
  rule sortUndeclared(So, `kore'Sort'App`(N:KoreId, Ss:KoreSorts))
    => arityOf({So:Map [ N ]}:>SortDecl) =/=Int sortCount(Ss) orBool sortsUndeclared(So, Ss)
    requires N in_keys(So)

  // ---------------------------------------------------------------- every module in its own scope
  //
  // The text is valid only if every module is, each read in its own scope: its sentences and those
  // in scope through its imports (kore-syntax.md:320), whether or not $MODULE imports it. A module's
  // own patterns are checked against its own scope; a pattern of an imported module is checked in
  // that module's scope, where it is written, not in the importer's. modCheck(B, C, A): B, whether
  // a symbol or alias sentence of the module fails 2b (4); C, the verdict on the module's patterns
  // (5, 6) and on the sentence kinds in its scope; A, whether an alias sentence of the module fails
  // condition 4 (7).

  // The third argument of checkModules is the modules of $MODULE's scope (scopeNames), and that of
  // checkModuleSig whether the module checked is one of them: an alias whose right
  // side is a string literal alone is read by whether $MODULE's theory holds it (aliasBody, 15).
  rule scopeNames(scope(V:Set, _, _, _)) => V
  // Each module's scope signature is read once (blind round 3, B3DV-03). A module's scope is the
  // module and, transitively, each module it imports (kore-syntax.md:320), so its sorts and symbols
  // are its own declarations together with those in scope in each module it imports. A module's
  // check reads only the sorts and symbols of the signature (checkModuleSig; the axioms collected
  // are not read), and readSentence writes each declaration under its name and nothing else, so the
  // signature of a scope is the union of its modules' declarations: by (1) no name is declared
  // twice in the text, so two modules' maps agree wherever both hold a name, and the union does
  // not depend on the order of the modules or on a module reached twice (a diamond). So the
  // modules are read in text order with the scope signature of each module read so far kept by
  // name (checkModulesBy's Map), and a module's signature is its imports' kept signatures joined
  // (updateMap) and its own sentences read on top. By (3), checked before (importsChecked), every
  // import names a module earlier in the text, so each import's signature is kept when the
  // importer is read; were one not (importsKept false), the module is read through visit as
  // before. The verdict C of a scope is visit's, pass where no import is missing, which (3)
  // makes every scope's. Before, each module walked and read its whole transitive scope again,
  // so a chain of n modules each importing the one before read about n^2/2 sentences (probe t03:
  // polls 328 n + 22.7 n^2).
  rule checkModules(Mm, Ms:KoreModules, Vm:Set) => checkModulesBy(Mm, Ms, Vm, .Map)
  rule checkModulesBy(_, .KoreModules, _, _) => modCheck(false, pass, false)
  rule checkModulesBy(Mm, `kore'Module`(N:KoreId, Ss:KoreSentences, _:KoreAttrs) Ms:KoreModules, Vm:Set, Me:Map)
    => checkModulesAt(Mm, N, Ss, scopeSig(Mm, N, Ss, Me, importsKept(importsOf(Ss), Me)), Ms, Vm, Me)
  rule checkModulesAt(Mm, N:KoreId, Ss:KoreSentences, G:Sig, Ms:KoreModules, Vm:Set, Me:Map)
    => andMod(checkModuleSig(Ss, G, N in Vm), checkModulesBy(Mm, Ms, Vm, Me:Map [ N <- G ]))
  rule importsKept(.List, _) => true
  rule importsKept(ListItem(I) L, Me:Map) => I in_keys(Me) andBool importsKept(L, Me)
  rule scopeSig(_, _, Ss:KoreSentences, Me:Map, true)
    => readSentences(sentenceList(Ss), importedSig(importsOf(Ss), Me, sig(.Map, .Map, .List, pass)))
  rule scopeSig(Mm, N:KoreId, Ss:KoreSentences, _, false)
    => checkScope(visit(Mm, importsOf(Ss), scope(SetItem(N), .Set, pass, sentenceList(Ss))))
  rule checkScope(scope(_, _, C, L)) => readSentences(L, sig(.Map, .Map, .List, C))
  rule importedSig(.List, _, G:Sig) => G
  rule importedSig(ListItem(I) L, Me:Map, G:Sig) => importedSig(L, Me, sigJoin({Me[I]}:>Sig, G))
    requires I in_keys(Me) andBool isSig(Me[I])
  rule importedSig(_, _, G:Sig) => G [owise]   // importsKept holds every import: none reaches it
  rule sigJoin(sig(So1, Sy1, _, C1), sig(So, Sy, Ax, C)) => sig(updateMap(So, So1), updateMap(Sy, Sy1), Ax, C &&C C1)
  rule checkModuleSig(Ss:KoreSentences, sig(So, Sy, _, C), B:Bool)
    => modCheck(declsUndeclared(So, Ss), C &&C checkPatterns(names(So, Sy), axiomPatternsOf(Ss)) &&C aliasBodiesCheck(names(So, Sy), Ss, B), aliasesFail(names(So, Sy), Ss))
  rule andMod(modCheck(B1, C1, A1), modCheck(B2, C2, A2)) => modCheck(B1 orBool B2, C1 &&C C2, A1 orBool A2)

  // ---------------------------------------------------------------- 7. alias sentences (kk:t419)
  //
  // In an alias sentence alias g{Vs}(A1, ..., An) : R where L := P, L an application of X1, ..., Xm
  // (kore-syntax.md:310-314):
  //   4b  L is g{Vs}(X1, ..., Xm), the alias at its declared sort parameters, in order: 4b compares
  //       L's arguments with the declaration of the alias, which reads L as the alias's own
  //       application (kk:t419-alias-sentence (3), its first case; a8's ruling Q41). A left side of
  //       another head, or at other sort arguments, fails it ([t419-alias-left-head]); a sort
  //       argument that is a variable the sentence does not list is t418's, read first (2);
  //   4a  the Xi are variables, of distinct names;
  //   4b  m is n, and each Xi is of the sort Ai;
  //   4c  P is of sort R (that P is a valid pattern is 5 and 6);
  //   4d  every variable free in P, by name and sort, is one of the Xi.
  // An element and a set variable are both variables. Where a sort in P is not read (\mu, \nu, a
  // string operand, sugar), 4c is not decided: unsupported:alias-rhs-sort-undecided (aliasBodiesCheck, 15); P a
  // string literal alone (kk:t751 (5)): in $MODULE's scope the request is refused naming t751
  // ([t751-alias-literal-in-scope]); elsewhere it answers unsupported:string (aliasBody, 15).

  rule aliasesFail(_, .KoreSentences) => false
  rule aliasesFail(Ns, S:KoreSentence Ss:KoreSentences) => aliasFails(Ns, S) orBool aliasesFail(Ns, Ss)
  rule aliasFails(Ns, alias `kore'Head`(F:KoreSymbolId, Vs:KoreSortVars) ( As:KoreSorts ) : R:KoreSort where `kore'App`(G:KoreSymbolId, Ss:KoreSorts, Xs:KorePatterns) := P:KorePattern _:KoreAttrs)
    => notBool lhsHead(F, Vs, G, Ss)                                     // 4b, L's head
       orBool notBool lhsVars(patList(Xs), sortList(As), .Set)         // 4a, 4b
       orBool notBool resultIs(sortOf(Ns, P), R)                        // 4c
       orBool notBool freeVars(P, .Set) <=Set patSet(Xs)                // 4d
  rule aliasFails(_, _:KoreSentence) => false [owise]
  rule patSet(.KorePatterns) => .Set
  rule patSet(`kore'Patterns`(P:KorePattern, Ps:KorePatterns)) => SetItem(P) |Set patSet(Ps)
  rule lhsVars(.List, .List, _) => true
  rule lhsVars(ListItem(X:KorePattern) Xs, ListItem(A:KoreSort) As, Seen) => lhsVarAt(varAt(X), A, Seen, Xs, As)
  rule lhsVars(.List, ListItem(_) _, _) => false
  rule lhsVars(ListItem(_) _, .List, _) => false
  rule lhsVarAt(isVar(N:KItem, S:KoreSort), A:KoreSort, Seen, Xs, As)
    => S ==K A andBool notBool N in Seen andBool lhsVars(Xs, As, Seen |Set SetItem(N))
  rule lhsVarAt(_, _, _, _, _) => false [owise]
  rule resultIs(sorted(S:KoreSort, _), R:KoreSort) => S ==K R
  rule resultIs(unsorted(_), _) => true
  rule [t419-alias-left-head]: lhsHead(F:KoreSymbolId, Vs:KoreSortVars, G:KoreSymbolId, Ss:KoreSorts) => F ==K G andBool sortsAreVars(Vs, Ss)
  rule sortsAreVars(.KoreSortVars, .KoreSorts) => true
  rule sortsAreVars(`kore'SortVars`(V:KoreId, Vs:KoreSortVars), `kore'Sorts`(S:KoreSort, Ss:KoreSorts)) => V ==K S andBool sortsAreVars(Vs, Ss)
  rule sortsAreVars(_, _) => false [owise]

  // ---------------------------------------------------------------- sort parameters
  //
  // An application f{S1, ..., Sn}(..) of f{V1, ..., Vn}(A1, ..., Am) : R is at the instance of the
  // declaration where each Vi is Si: its argument sorts are the Aj and its sort is R, each with
  // every Vi replaced by Si at once (kk:t413-inj-no-subsort-pair, reason (2)). The replacement is
  // made once, in the declaration's sorts only: a sort variable of the axiom (axiom{R}) stays free
  // and is never replaced, even where it has the name of a declaration's parameter. A
  // declaration's parameters are distinct: a text that repeats one is refused first (1).

  rule instOf(.KoreSortVars, .KoreSorts, Th) => theta(Th)
  rule instOf(`kore'SortVars`(V:KoreId, Vs:KoreSortVars), `kore'Sorts`(S:KoreSort, Ss:KoreSorts), Th)
    => instOf(Vs, Ss, Th:Map [ V <- S ])
  rule instOf(.KoreSortVars, `kore'Sorts`(_:KoreSort, _:KoreSorts), _) => paramCount
  rule instOf(`kore'SortVars`(_:KoreId, _:KoreSortVars), .KoreSorts, _) => paramCount
  rule substSort(Th, V:KoreId) => {Th:Map [ V ]}:>KoreSort requires V in_keys(Th)
  rule substSort(Th, V:KoreId) => V requires notBool V in_keys(Th)
  rule substSort(Th, `kore'Sort'App`(N:KoreId, Ss:KoreSorts)) => `kore'Sort'App`(N, substSorts(Th, Ss))
  rule substSorts(_, .KoreSorts) => .KoreSorts
  rule substSorts(Th, `kore'Sorts`(S:KoreSort, Ss:KoreSorts))
    => `kore'Sorts`(substSort(Th, S), substSorts(Th, Ss))

  // ---------------------------------------------------------------- 5, 6. validity of a pattern (kk:t417, kk:t412)
  //
  // The conditions of a valid KORE pattern (kore-syntax.md:323-330), in its module's scope:
  //   3   a symbol or alias applied, and a sort named, has a declaration in scope
  //       (kk:t417-undeclared-use): undeclared;
  //   1a  an application has as many sort parameters as its symbol's or alias's declaration;
  //   1b  it has as many arguments as the declaration, each of the declared argument sort at the
  //       application's sort parameters (the number and the sorts are two tests below);
  //   2   a sort named has as many sort parameters as its declaration;
  //   4   an operand of a connective is of the connective's argument sort parameter: the one sort
  //       parameter of \not, \and, \or, \implies, \iff, \exists, \forall, \next and \rewrites,
  //       which is also the connective's sort; the first of the two of \ceil, \floor, \equals and
  //       \in, whose second is the sort of the pattern.
  // 1a, 1b, 2 and 4 are kk:t412-ill-sorted-application's: ill. Condition 5 is checked with the
  // bindings (2). The sort of an application is its declaration's result sort at its sort
  // parameters; of a variable, its written sort; of \top, \bottom and \dv, their sort parameter. A
  // pattern whose sort this definition does not read is unsorted, and an operand that is unsorted
  // is compared with nothing. The parts of a failing pattern are still checked, so that an
  // undeclared name inside an ill pattern is found. A sort variable is not looked up. An alias
  // applied is checked as a symbol is, and is read by its meaning (KK-ALIAS, section 15).
  //
  // sortOf(Ns, P) is sorted(S, C): P is of sort S, and C is the verdict on its parts; or
  // unsorted(C): P's sort is not read, C failing or partial. Ns holds the sorts and the symbols
  // and aliases in scope.

  rule withCheck(sorted(S:KoreSort, C), D) => sorted(S, C &&C D)
  rule withCheck(unsorted(C), D) => unsorted(C &&C D)

  rule checkPatterns(_, .List) => pass
  rule checkPatterns(Ns, ListItem(P:KorePattern) L) => sentenceCheck(Ns, P) &&C checkPatterns(Ns, L)
  // An axiom's or a claim's whole pattern. A string literal standing alone there meets every
  // validity condition (kk:t751-string-literal-pattern (2): it is no application, names nothing, is
  // no operand and no binder), so the text is valid; that its module has no theory is decided where
  // $MODULE's theory is read ([t751-no-theory], section 15), not here, since a module the request
  // does not read is not asked for a theory (t751 (3), (7)). A literal inside such a pattern, as an
  // operand or an argument, is t751 (5)'s unstated point: its sort is not read (sortOf, the ticket).
  rule [t751-literal-axiom-valid]: sentenceCheck(_, _:KoreString) => pass
  rule sentenceCheck(Ns, P:KorePattern) => checkAny(Ns, P) [owise]

  rule sortKnown(_, _:KoreId) => pass
  rule sortKnown(names(So, Sy), `kore'Sort'App`(N:KoreId, Ss:KoreSorts)) => sortsKnown(names(So, Sy), Ss)
    requires N in_keys(So) andBool arityOf({So:Map [ N ]}:>SortDecl) ==Int sortCount(Ss)
  rule sortKnown(names(So, Sy), `kore'Sort'App`(N:KoreId, Ss:KoreSorts)) => ill &&C sortsKnown(names(So, Sy), Ss)  // 2
    requires N in_keys(So) andBool arityOf({So:Map [ N ]}:>SortDecl) =/=Int sortCount(Ss)
  rule sortKnown(names(So, Sy), `kore'Sort'App`(N:KoreId, Ss:KoreSorts)) => undeclared &&C sortsKnown(names(So, Sy), Ss)  // 3
    requires notBool N in_keys(So)
  rule sortsKnown(_, .KoreSorts) => pass
  rule sortsKnown(Ns, `kore'Sorts`(S:KoreSort, Ss:KoreSorts)) => sortKnown(Ns, S) &&C sortsKnown(Ns, Ss)

  rule checkAt(Ns, P, E:KoreSort) => checkSorted(sortOf(Ns, P), E)
  rule checkSorted(sorted(S:KoreSort, C), E:KoreSort) => C   requires S ==K E
  rule checkSorted(sorted(S:KoreSort, C), E:KoreSort) => ill &&C C requires S =/=K E
  rule checkSorted(unsorted(C), _) => C
  rule checkAllAt(_, .KorePatterns, _) => pass
  rule checkAllAt(Ns, `kore'Patterns`(P:KorePattern, Ps:KorePatterns), E:KoreSort)
    => checkAt(Ns, P, E) &&C checkAllAt(Ns, Ps, E)

  rule checkAny(Ns, P) => partsOf(sortOf(Ns, P))
  rule partsOf(sorted(_, C)) => C
  rule partsOf(unsorted(C)) => C
  rule checkAll(_, .KorePatterns) => pass
  rule checkAll(Ns, `kore'Patterns`(P:KorePattern, Ps:KorePatterns)) => checkAny(Ns, P) &&C checkAll(Ns, Ps)

  // Variables.
  rule sortOf(Ns, `kore'ElemVar`(_:KoreId, S:KoreSort)) => sorted(S, sortKnown(Ns, S))
  rule sortOf(Ns, `kore'SetVar`(_:KoreSetVarId, S:KoreSort)) => sorted(S, sortKnown(Ns, S))
  // A string literal as a pattern (kore-syntax.md:166): its sort is not read.
  rule sortOf(_, _:KoreString) => unsorted(partial(ticketString()))

  // Applications: 1a, then 1b.
  rule sortOf(Ns, `kore'App`(F:KoreSymbolId, Ss:KoreSorts, Ps:KorePatterns)) => appSort(Ns, F, Ss, Ps)
  rule appSort(names(So, Sy), F:KoreSymbolId, Ss:KoreSorts, Ps)
    => withCheck(declSort(names(So, Sy), Sy:Map [ F ] orDefault F, Ss, Ps), sortsKnown(names(So, Sy), Ss))
    requires F in_keys(Sy)
  rule appSort(names(So, Sy), F:KoreSymbolId, Ss:KoreSorts, Ps)
    => unsorted(undeclared &&C sortsKnown(names(So, Sy), Ss) &&C checkAll(names(So, Sy), Ps))  // 3
    requires notBool F in_keys(Sy)
  rule declSort(Ns, sym(Vs:KoreSortVars, As:KoreSorts, R:KoreSort, _), Ss:KoreSorts, Ps)
    => instSort(Ns, instOf(Vs, Ss, .Map), As, R, Ps)
  rule declSort(Ns, ali(Vs:KoreSortVars, As:KoreSorts, R:KoreSort), Ss:KoreSorts, Ps)
    => instSort(Ns, instOf(Vs, Ss, .Map), As, R, Ps)   // KK-ALIAS: read by its meaning (section 15)
  // An entry that is no SymDecl answers unsupported:invariant-off-sort (CASTS3, k-rust-a8's ruling 1 of
  // 2026-12-04): a SortOf carries a ticket (partial), so the broken invariant is named, not read as
  // an undeclared symbol; the arguments are still checked, as at an absent key and at paramCount.
  // &&C lets a no-model of checkAll (ill, undeclared) outrank the ticket in either order.
  // No text reaches it: the symbol map's writer invariant beside readSentence; so it gets no mutant.
  rule declSort(Ns, _, _, Ps) => unsorted(partial(ticketOffSort()) &&C checkAll(Ns, Ps)) [owise]
  rule instSort(Ns, paramCount, _, _, Ps) => unsorted(ill &&C checkAll(Ns, Ps))              // 1a
  rule instSort(Ns, theta(Th), As:KoreSorts, R:KoreSort, Ps)
    => sorted(substSort(Th, R), argCount(As, Ps) &&C argSorts(Ns, Th, As, Ps))

  rule argCount(.KoreSorts, .KorePatterns) => pass
  rule argCount(`kore'Sorts`(_:KoreSort, As:KoreSorts), `kore'Patterns`(_:KorePattern, Ps:KorePatterns))
    => argCount(As, Ps)
  rule argCount(.KoreSorts, `kore'Patterns`(_:KorePattern, _:KorePatterns)) => ill          // 1b, number
  rule argCount(`kore'Sorts`(_:KoreSort, _:KoreSorts), .KorePatterns) => ill                // 1b, number

  // The arguments the declaration and the application both have, each at its declared sort; an
  // argument beyond the declared number is read at no sort (the number is argCount's).
  rule argSorts(_, _, .KoreSorts, .KorePatterns) => pass
  rule argSorts(Ns, Th, `kore'Sorts`(A:KoreSort, As:KoreSorts), `kore'Patterns`(P:KorePattern, Ps:KorePatterns))
    => checkAt(Ns, P, substSort(Th, A)) &&C argSorts(Ns, Th, As, Ps)                      // 1b, sort
  rule argSorts(Ns, _, .KoreSorts, `kore'Patterns`(P:KorePattern, Ps:KorePatterns))
    => checkAll(Ns, `kore'Patterns`(P, Ps))
  rule argSorts(_, _, `kore'Sorts`(_:KoreSort, _:KoreSorts), .KorePatterns) => pass

  // Connectives: condition 4.
  rule sortOf(Ns, \top { S:KoreSort } ( ))    => sorted(S, sortKnown(Ns, S))
  rule sortOf(Ns, \bottom { S:KoreSort } ( )) => sorted(S, sortKnown(Ns, S))
  rule sortOf(Ns, \not { S:KoreSort } ( P:KorePattern )) => sorted(S, sortKnown(Ns, S) &&C checkAt(Ns, P, S))
  rule sortOf(Ns, \and { S:KoreSort } ( Ps:KorePatterns )) => sorted(S, sortKnown(Ns, S) &&C checkAllAt(Ns, Ps, S))
  rule sortOf(Ns, \or { S:KoreSort } ( Ps:KorePatterns ))  => sorted(S, sortKnown(Ns, S) &&C checkAllAt(Ns, Ps, S))
  rule sortOf(Ns, \implies { S:KoreSort } ( P:KorePattern , Q:KorePattern ))
    => sorted(S, sortKnown(Ns, S) &&C checkAt(Ns, P, S) &&C checkAt(Ns, Q, S))
  rule sortOf(Ns, \iff { S:KoreSort } ( P:KorePattern , Q:KorePattern ))
    => sorted(S, sortKnown(Ns, S) &&C checkAt(Ns, P, S) &&C checkAt(Ns, Q, S))
  // Quantifiers: the bound variable's sort is not compared with its occurrences here, because that
  // comparison, pattern condition 5, is made elsewhere: in a sentence it is kk:t418-variable-binding
  // (3)'s second case, decided by bindersAgree in check 2 (section 2) before any sort is read; at the
  // start it is kk:t463-start-not-valid-pattern (5)'s, decided by bindersAgree on the written start
  // ([t463-start-binder-refused], kore-step.k). The bound variable's sort is looked up like any sort
  // named.
  rule sortOf(Ns, \exists { S:KoreSort } ( `kore'ElemVar`(_:KoreId, T:KoreSort) , P:KorePattern ))
    => sorted(S, sortKnown(Ns, S) &&C sortKnown(Ns, T) &&C checkAt(Ns, P, S))
  rule sortOf(Ns, \forall { S:KoreSort } ( `kore'ElemVar`(_:KoreId, T:KoreSort) , P:KorePattern ))
    => sorted(S, sortKnown(Ns, S) &&C sortKnown(Ns, T) &&C checkAt(Ns, P, S))
  // Fixpoints. kk:t690-mu-nu-meaning (1), settled: \mu{}(@X:T, P) and \nu{}(@X:T, P) are of the
  // variable's sort T, the body of T. Read at the identity body only (P the bound variable up to meet units,
  // identityBody; SMALLI3): its sort is T and it denotes T's carrier or nothing ([t690-nu-identity-read],
  // [t690-mu-identity-read], section 15). Any other body's denotation is not read here:
  // unsupported:fixpoint; but its sort is t690 (1)'s, the variable's sort T, the body checked at T
  // ([t690-fixpoint-sort]; the implicits' signature \mu{}(@X:S, S) : S fixes both), so a parent's
  // conditions and an alias's 4c read it (kk:t832-alias-fixpoint-right-side (1), (3)).
  // Intersection with the carrier leaves every valuation of V unchanged
  // (t745). Check the original body at T even when this test succeeds.
  rule identityBody(V:KoreSetVar, P:KorePattern) => conjNoTop(P) ==K ListItem(V)
  rule sortOf(Ns, \mu { } ( V:KoreSetVar , P:KorePattern )) => fixSort(Ns, V, P)
  rule sortOf(Ns, \nu { } ( V:KoreSetVar , P:KorePattern )) => fixSort(Ns, V, P)
  rule [t690-identity-sort]: fixSort(Ns, `kore'SetVar`(X:KoreSetVarId, T:KoreSort), P:KorePattern) => sorted(T, sortKnown(Ns, T) &&C checkAt(Ns, P, T))
    requires identityBody(`kore'SetVar`(X, T), P)
  rule [t690-fixpoint-sort]: fixSort(Ns, `kore'SetVar`(X:KoreSetVarId, T:KoreSort), P:KorePattern)
    => sorted(T, partial(ticketFixpoint()) &&C sortKnown(Ns, T) &&C checkAt(Ns, P, T))
    requires notBool identityBody(`kore'SetVar`(X, T), P)
  // Predicates: the operand at the first sort parameter, the pattern at the second.
  rule sortOf(Ns, \ceil { S1:KoreSort , S2:KoreSort } ( P:KorePattern ))
    => sorted(S2, sortKnown(Ns, S1) &&C sortKnown(Ns, S2) &&C checkAt(Ns, P, S1))
  rule sortOf(Ns, \floor { S1:KoreSort , S2:KoreSort } ( P:KorePattern ))
    => sorted(S2, sortKnown(Ns, S1) &&C sortKnown(Ns, S2) &&C checkAt(Ns, P, S1))
  rule sortOf(Ns, \equals { S1:KoreSort , S2:KoreSort } ( P:KorePattern , Q:KorePattern ))
    => sorted(S2, sortKnown(Ns, S1) &&C sortKnown(Ns, S2) &&C checkAt(Ns, P, S1) &&C checkAt(Ns, Q, S1))
  rule sortOf(Ns, \in { S1:KoreSort , S2:KoreSort } ( P:KorePattern , Q:KorePattern ))
    => sorted(S2, sortKnown(Ns, S1) &&C sortKnown(Ns, S2) &&C checkAt(Ns, P, S1) &&C checkAt(Ns, Q, S1))
  // Rewriting.
  rule sortOf(Ns, \next { S:KoreSort } ( P:KorePattern )) => sorted(S, sortKnown(Ns, S) &&C checkAt(Ns, P, S))
  rule sortOf(Ns, \rewrites { S:KoreSort } ( P:KorePattern , Q:KorePattern ))
    => sorted(S, sortKnown(Ns, S) &&C checkAt(Ns, P, S) &&C checkAt(Ns, Q, S))
  // Domain values.
  rule sortOf(Ns, \dv { S:KoreSort } ( _:KoreString )) => sorted(S, sortKnown(Ns, S))
  // Syntactic sugar (kk:t691-assoc-chain), by the number of operands. The chain's application is no
  // application of its symbol at its own arity, so its 1b is never read of the written application.
  //   None: at a symbol or an alias declared binary in scope, no valid pattern, of no sort
  //     (t691 (1)(f)): noOperand, which the verdict ranks after undeclared and before ill (5b; a8's
  //     ruling Q36), so that the head's own undeclared sort argument is t417's and a wrong count of
  //     them is still t691's. At a head with no declaration the written head fails condition 3
  //     (t691 (3)(b): t417); at a symbol or an alias of another arity, (1)(f) does not hold, what the
  //     construct stands for is unstated (t691 (3)(a)), and it answers the construct's ticket beside
  //     its written head's 1a, 2 and 3 (noneSort, writtenHead). A start holding a chain of no operand
  //     at a binary head is no valid pattern (t691 (1)(f); kk:t463-start-not-valid-pattern (5), case
  //     6; a8's ruling Q37): noOperand reaches the start's sortChecked, which refuses it naming t463.
  //   One: the construct stands for its operand, at the operand's sort (t691 (1)(e)), where the head
  //     is a symbol or an alias declared binary, read at its written sort arguments (assocHead; an
  //     alias since KDT691ALIAS, by (1)(d) and (3)(a), which treat the two heads alike). Where the
  //     head has no declaration, or is declared binary but its written sort arguments are not the
  //     declaration's number or name a sort that is not declared (at its arity), the chain is still
  //     its operand, and the head as written is judged as the bare application F{Ss}(P1) would be
  //     (bareHead; kk:t691-assoc-chain (2), (1)(e): 1a, 2 and 3 are read of the written head, 1b of the chain): by conditions 1a, 2 and 3 of that application.
  //     At a symbol or an alias of another arity (t691 (3)(a), unstated), the chain is not read and
  //     only its operand is checked.
  //   Two or more (ASSOCSTR): the construct stands for its chain, nested on the left for
  //     \left-assoc and on the right for \right-assoc (t691 (1)(a)-(c)), at every binary head, a
  //     symbol or an alias alike ((1)(d)), and the validity conditions on applications are read of
  //     each application of that chain, not of the written inner application (t691 (2)): its sort is
  //     the chain's, sortOf of the chain built (chainOf). The chain applies its head, so where the
  //     head has no declaration, or is declared binary but its written sort arguments are not the
  //     declaration's number or name an undeclared sort (bareHead), every application of the chain
  //     fails condition 1a, 2 or 3 as the written application does, and the chain's sort answers
  //     that fault (chainSort). At a symbol or an alias of another arity (t691 (3)(a), unstated),
  //     the chain is not read and only its operands are checked.
  //   At every number of operands the written head is read by conditions 1a, 2 and 3 (t691 (2),
  //   (3)(a); a8's ruling Q38): at a binary head assocHead reads them already (binHead or bareHead),
  //   and at a head of another arity writtenHead adds them beside the ticket, so that the ticket
  //   never stands where a stated fault of the written head is (a8's ruling Q40: a partial is passed
  //   over by the refusal, and would let a later entry, t419, be named in that fault's place).
  // The three shapes of the operand list are written apart, so no two rules overlap.
  rule sortOf(Ns, \left-assoc { } ( `kore'App`(F:KoreSymbolId, Ss:KoreSorts, .KorePatterns) ))
    => noneSort(Ns, F, Ss)
  rule sortOf(Ns, \left-assoc { } ( `kore'App`(F:KoreSymbolId, Ss:KoreSorts, `kore'Patterns`(P:KorePattern, .KorePatterns)) ))
    => withCheck(oneSort(Ns, assocHead(Ns, F, Ss), P), writtenHead(Ns, assocHead(Ns, F, Ss), F, Ss))
  rule sortOf(Ns, \left-assoc { } ( `kore'App`(F:KoreSymbolId, Ss:KoreSorts, `kore'Patterns`(P:KorePattern, `kore'Patterns`(Q:KorePattern, Ps:KorePatterns))) ))
    => withCheck(chainSort(Ns, assocHead(Ns, F, Ss), chainOf(\left-assoc { } ( `kore'App`(F, Ss, `kore'Patterns`(P, `kore'Patterns`(Q, Ps))) )), `kore'Patterns`(P, `kore'Patterns`(Q, Ps))), writtenHead(Ns, assocHead(Ns, F, Ss), F, Ss))
  rule sortOf(Ns, \right-assoc { } ( `kore'App`(F:KoreSymbolId, Ss:KoreSorts, .KorePatterns) ))
    => noneSort(Ns, F, Ss)
  rule sortOf(Ns, \right-assoc { } ( `kore'App`(F:KoreSymbolId, Ss:KoreSorts, `kore'Patterns`(P:KorePattern, .KorePatterns)) ))
    => withCheck(oneSort(Ns, assocHead(Ns, F, Ss), P), writtenHead(Ns, assocHead(Ns, F, Ss), F, Ss))
  rule sortOf(Ns, \right-assoc { } ( `kore'App`(F:KoreSymbolId, Ss:KoreSorts, `kore'Patterns`(P:KorePattern, `kore'Patterns`(Q:KorePattern, Ps:KorePatterns))) ))
    => withCheck(chainSort(Ns, assocHead(Ns, F, Ss), chainOf(\right-assoc { } ( `kore'App`(F, Ss, `kore'Patterns`(P, `kore'Patterns`(Q, Ps))) )), `kore'Patterns`(P, `kore'Patterns`(Q, Ps))), writtenHead(Ns, assocHead(Ns, F, Ss), F, Ss))

  // A chain of no operand (t691 (1)(f), (3)): at a head declared binary in scope, a symbol or an
  // alias of two arguments (binaryHead: assocHead gives binHead, or bareHead at a declared head whose
  // written sort arguments fail), no valid pattern; elsewhere the construct's ticket, beside the
  // written head's 1a, 2 and 3 (headCheck), whose condition 3 answers a head with no declaration.
  rule [t691-no-operand-invalid]: noneSort(Ns, F:KoreSymbolId, Ss:KoreSorts) => unsorted(noOperand &&C headCheck(Ns, F, Ss))
    requires binaryHead(Ns, F, Ss)
  rule noneSort(Ns, F:KoreSymbolId, Ss:KoreSorts) => unsorted(partial(ticketAssoc()) &&C headCheck(Ns, F, Ss))
    requires notBool binaryHead(Ns, F, Ss)
  rule binaryHead(names(So, Sy), F:KoreSymbolId, Ss:KoreSorts) => F in_keys(Sy) andBool assocHead(names(So, Sy), F, Ss) =/=K noBinHead

  // The written head's conditions 1a, 2 and 3 (t691 (2)): its name has a declaration in scope (3),
  // its sort arguments are as many as the declaration's parameters (1a), and each is a sort of the
  // scope at its arity (2, 3; sortsKnown). writtenHead adds them where assocHead has not read them,
  // at a head of another arity than two ([t691-written-head-read]).
  rule [t691-written-head-read]: writtenHead(Ns, noBinHead, F:KoreSymbolId, Ss:KoreSorts) => headCheck(Ns, F, Ss)
  rule writtenHead(_, _, _, _) => pass [owise]
  rule headCheck(names(So, Sy), F:KoreSymbolId, Ss:KoreSorts) => undeclared &&C sortsKnown(names(So, Sy), Ss)   // 3
    requires notBool F in_keys(Sy)
  rule headCheck(names(So, Sy), F:KoreSymbolId, Ss:KoreSorts) => paramsAgree(Sy:Map [ F ] orDefault F, Ss) &&C sortsKnown(names(So, Sy), Ss)
    requires F in_keys(Sy)
  rule paramsAgree(sym(Vs:KoreSortVars, _, _, _), Ss:KoreSorts) => ill requires varCount(Vs) =/=Int sortCount(Ss)   // 1a
  rule paramsAgree(ali(Vs:KoreSortVars, _, _), Ss:KoreSorts) => ill requires varCount(Vs) =/=Int sortCount(Ss)      // 1a
  // An entry that is no SymDecl is reached by no text (the writer invariant beside readSentence):
  // the head's sorts are still checked.
  rule paramsAgree(_, _) => pass [owise]

  // The chain a construct of two or more operands stands for (t691 (1)(a), (b)), its head applied at
  // its written sort arguments at every application: \left-assoc{}(F(P1, P2, ..., Pn)) is
  // F(... F(F(P1, P2), P3) ..., Pn), each operand taken in turn into the first argument;
  // \right-assoc{}(F(P1, ..., Pn-1, Pn)) is F(P1, F(P2, ... F(Pn-1, Pn) ...)), the rest's chain in the
  // last. Any other pattern is its own (no reader asks it of one).
  rule chainOf(\left-assoc { } ( `kore'App`(F:KoreSymbolId, Ss:KoreSorts, `kore'Patterns`(P:KorePattern, Ps:KorePatterns)) )) => leftChain(F, Ss, P, Ps)
  rule chainOf(\right-assoc { } ( `kore'App`(F:KoreSymbolId, Ss:KoreSorts, `kore'Patterns`(P:KorePattern, Ps:KorePatterns)) )) => rightChain(F, Ss, P, Ps)
  rule chainOf(P:KorePattern) => P [owise]
  rule leftChain(_, _, C:KorePattern, .KorePatterns) => C
  rule [t691-left-chain]: leftChain(F:KoreSymbolId, Ss:KoreSorts, C:KorePattern, `kore'Patterns`(Q:KorePattern, Ps:KorePatterns))
    => leftChain(F, Ss, `kore'App`(F, Ss, `kore'Patterns`(C, `kore'Patterns`(Q, .KorePatterns))), Ps)
  rule rightChain(_, _, P:KorePattern, .KorePatterns) => P
  rule [t691-right-chain]: rightChain(F:KoreSymbolId, Ss:KoreSorts, P:KorePattern, `kore'Patterns`(Q:KorePattern, Ps:KorePatterns))
    => `kore'App`(F, Ss, `kore'Patterns`(P, `kore'Patterns`(rightChain(F, Ss, Q, Ps), .KorePatterns)))

  // The sort of a chain of two or more operands, by its head (assocHead, as at one operand): at a
  // head declared binary, or one judged as written (bareHead), the chain's own sort and verdict; at
  // another arity, the construct's ticket and its operands checked.
  rule [t691-chain-sort]: chainSort(Ns, binHead(_, _, _), C:KorePattern, _) => sortOf(Ns, C)
  // At a bareHead the verdict is checked per application, not assumed from the head (k-rust-a8's
  // ruling (2) on ASSOCSTR: where every reading fails the same condition 1a, 2 or 3 at that
  // application the verdict is reading-free; where any reading passes, it is open): sortOf of the
  // chain built reads each application by appSort. Every application of every reading, either
  // grouping or the written application, is F{Ss} with the same F and Ss, so each fails alike: an
  // undeclared F (3, undeclared), Ss not of the declaration's number (1a, ill), or a sort of Ss
  // undeclared or of another arity (sortsKnown: 3 or 2, at least ill). No reading passes. A
  // grouping could show only in 1b, the argument sorts read where instOf succeeds; there 1b adds at
  // most ill, which &&C absorbs into the fault already met (undeclared above ill), and every other
  // part of the Check is an operand's own check, the same under each reading. So the verdict is
  // reading-free, and is sortOf of the chain.
  rule [t691-chain-bare]: chainSort(Ns, bareHead(_, _), C:KorePattern, _) => sortOf(Ns, C)
  rule chainSort(Ns, noBinHead, _, Ps:KorePatterns) => unsorted(partial(ticketAssoc()) &&C checkAll(Ns, Ps))

  // The head of a one-operand chain: binHead(A1, A2, R), a symbol or an alias declared binary, at
  // the instance its written sort arguments give; bareHead(F, Ss), a head with no declaration, or a
  // symbol or an alias declared binary whose written sort arguments fail (sortsKnown, instOf); or
  // noBinHead, a symbol or an alias of another arity, whatever its sort arguments (the head's arity
  // is read first). The declaration is looked up only where the head has one (in_keys), and read by
  // its form.
  rule assocHead(names(So, Sy), F:KoreSymbolId, Ss:KoreSorts)
    => assocHeadDecl(F, Sy:Map [ F ] orDefault F, Ss, sortsKnown(names(So, Sy), Ss))
    requires F in_keys(Sy)
  rule assocHead(names(_, Sy), F:KoreSymbolId, Ss:KoreSorts) => bareHead(F, Ss)
    requires notBool F in_keys(Sy)
  // The entry read as a KItem (CASTS1, the writer invariant beside readSentence): a SymDecl is read
  // by its form (assocHeadAt); an AssocHead carries no ticket, so any other entry gives the answer at
  // a head with no declaration (k-rust-a8's ruling 1 of 2026-12-04), reached by no text.
  rule assocHeadDecl(F:KoreSymbolId, D:SymDecl, Ss:KoreSorts, C:Check) => assocHeadAt(F, D, Ss, C)
  rule assocHeadDecl(F:KoreSymbolId, _, Ss:KoreSorts, _) => bareHead(F, Ss) [owise]
  rule assocHeadAt(F:KoreSymbolId, sym(Vs:KoreSortVars, `kore'Sorts`(A1:KoreSort, `kore'Sorts`(A2:KoreSort, .KoreSorts)), R:KoreSort, _), Ss:KoreSorts, pass)
    => assocHeadInst(F, Ss, instOf(Vs, Ss, .Map), A1, A2, R)
  rule assocHeadAt(F:KoreSymbolId, sym(_, `kore'Sorts`(_:KoreSort, `kore'Sorts`(_:KoreSort, .KoreSorts)), _, _), Ss:KoreSorts, C:Check)
    => bareHead(F, Ss)
    requires C =/=K pass
  // An alias declared binary is read as a symbol declared binary is (t691 (1)(d), (3)(a)): the
  // chain of one operand has no application of it, so (1)(e)'s fold does not depend on the head.
  rule [t691-one-operand-alias-head]: assocHeadAt(F:KoreSymbolId, ali(Vs:KoreSortVars, `kore'Sorts`(A1:KoreSort, `kore'Sorts`(A2:KoreSort, .KoreSorts)), R:KoreSort), Ss:KoreSorts, pass)
    => assocHeadInst(F, Ss, instOf(Vs, Ss, .Map), A1, A2, R)
  rule [t691-one-operand-alias-bare]: assocHeadAt(F:KoreSymbolId, ali(_, `kore'Sorts`(_:KoreSort, `kore'Sorts`(_:KoreSort, .KoreSorts)), _), Ss:KoreSorts, C:Check)
    => bareHead(F, Ss)
    requires C =/=K pass
  rule assocHeadAt(_, _, _, _) => noBinHead [owise]
  rule assocHeadInst(_, _, theta(Th), A1:KoreSort, A2:KoreSort, R:KoreSort)
    => binHead(substSort(Th, A1), substSort(Th, A2), substSort(Th, R))
  rule assocHeadInst(F:KoreSymbolId, Ss:KoreSorts, paramCount, _, _, _) => bareHead(F, Ss)

  // t691 (1)(e): at one operand the chain has no application, so no condition on the head's
  // arguments arises, and the pattern is its operand P1, of P1's sort, which need not be one of the
  // head's sorts. The theory reads the operand in the construct's place (oneRead, the verdict).
  // At a bareHead the chain is its operand too, and the head as written is judged as the bare
  // application F{Ss}(P1) is (kk:t691-assoc-chain (2): conditions 1a, 2 and 3 are read of the written head): the answer is kore.k's for that
  // application. Every such head fails 1a, 2 or 3 there, so the application's 1b on its one
  // argument, which (1)(e) says does not arise, never decides the answer.
  rule [t691-one-operand-sort]: oneSort(Ns, binHead(_, _, _), P:KorePattern) => sortOf(Ns, P)
  rule [t691-one-operand-bare]: oneSort(Ns, bareHead(F:KoreSymbolId, Ss:KoreSorts), P:KorePattern) => sortOf(Ns, `kore'App`(F, Ss, `kore'Patterns`(P, .KorePatterns)))
  rule oneSort(Ns, noBinHead, P:KorePattern) => unsorted(partial(ticketAssoc()) &&C checkAny(Ns, P))

  // A sentence's patterns are checked each at no sort (checkPatterns). Attributes are not
  // patterns of the theory and are not checked: an attribute's symbol has no declaration
  // (sortInjection{}() in kk:t413).

  // ---------------------------------------------------------------- axiom kinds
  //
  // A rewrite axiom is a rule of the step (kk:t02-step-successors, [ruling.kore] (2): only rewrite
  // axioms step), held for it with its attributes, which the step reads (priority, t02 (1)). Any
  // other axiom is stated: closure (2) takes only rewrite axioms, so no other axiom is a rule or a
  // competitor. A stated axiom bears on the successors only through what it states: the facts
  // (section 3), and the values of function applications that the equation axioms and the
  // equalities state (sections 6 and 7).

  rule classify(_, axiom { Vs:KoreSortVars } \rewrites { S:KoreSort } ( L:KorePattern , R:KorePattern ) `kore'Attrs`(As:KoreAppList))
    => heldRule(Vs, S, L, R, attrList(As))
  rule classify(At, axiom { Vs:KoreSortVars } P:KorePattern `kore'Attrs`(As:KoreAppList))
    => stated(Vs, anywhereBody(At, senBody(P), attrList(As)), attrList(As))
    [owise]
  // For an anywhere equation, X in A in the premise entails ceil(A)
  // by t746. That conjunct of the conclusion is redundant. Retain
  // every other obligation, and never take a claim for an equation.
  // A conjunctive conclusion has no t12 rank as written. Keep that class
  // after discharge too, using the same singleton meet as writtenKind.
  rule anywhereBody(At, \implies { R:KoreSort } ( P:KorePattern , Q:KorePattern ), As)
    => entailedCeil(At, R, P, Q, conjNoTop(Q))
    requires anywhereMark(As) andBool senInTheory(As)
  rule anywhereBody(_, P:KorePattern, _) => P [owise]
  rule entailedCeil(At, R:KoreSort, P:KorePattern, _, ListItem(Q:KorePattern) ListItem(\ceil { S:KoreSort , R } ( A:KorePattern )))
    => \implies { R } ( P , unrankedBody(R, Q) )
    requires isEquality(Q) andBool hasMember(At, conjNoTop(P), S, A)
  rule entailedCeil(At, R:KoreSort, P:KorePattern, _, ListItem(\ceil { S:KoreSort , R } ( A:KorePattern )) ListItem(Q:KorePattern))
    => \implies { R } ( P , unrankedBody(R, Q) )
    requires isEquality(Q) andBool hasMember(At, conjNoTop(P), S, A)
  rule entailedCeil(_, R:KoreSort, P:KorePattern, Q:KorePattern, _) => \implies { R } ( P , Q ) [owise]
  // EQORD round 2 (ledger (37)): either operand of the premise's \in. \in(P1, B) is
  // \ceil(\and(P1, B)) (kk:t746-definedness-equality-membership [ruling] (1)), which holds only where
  // both operands denote an element, so it entails \ceil(P1) as it entails \ceil(B), and \and is
  // commutative, so \in(B, P1) entails the same; a premise is no equation axiom's conclusion of
  // kk:t12's form, where alone a8's ruling of 2026-12-14 (corrected the same day) makes operand
  // order positional. The conjunct \ceil(A) dropped is entailed by the premise either way. Before,
  // only the second operand was asked, so the premise \in(\and(a, \top), X) left \ceil(a)
  // undischarged and the sentence unread (unsupported:eq-off-form) where its twin \in(X, \and(a, \top)) is
  // read (native/controls/c8820-normread-r10eq-05-a against c11787-entailed-ceil-member-first). The
  // alternative, the second operand alone (mutation entailed-ceil-second-operand-only), is kore.k
  // before this change.
  rule [entailed-ceil-either-operand]: hasMember(At, ListItem(\in { S:KoreSort , _:KoreSort } ( P1:KorePattern , B:KorePattern )) Ps, S, A:KorePattern)
    => sameReadTerm(At, A, B) orElseBool sameReadTerm(At, A, P1) orElseBool hasMember(At, Ps, S, A)
  rule hasMember(At, ListItem(_) Ps, S:KoreSort, A:KorePattern) => hasMember(At, Ps, S, A) [owise]
  rule hasMember(_, .List, _, _) => false
  rule senBody(P:KorePattern) => #if isOr(andTop(P)) #then wtFlat(andTop(P)) #else P #fi
  rule isOr(\or { _:KoreSort } ( _:KorePatterns )) => true
  rule isOr(_) => false [owise]
  // A stated axiom whose pattern is a disjunction is held with its nested disjunctions of the same
  // sort flattened into one (wtFlat; READORD), and a disjunction under a conjunction whose other
  // conjuncts are \top alone is held as that disjunction (andTop: \top is the unit of \and, so
  // \and(D, \top) denotes D at every valuation; senBody). \or is associative and commutative: the
  // union of sets, so \or(d, \or(e, f)) and \or(d, e, f) denote one set at every valuation, and the
  // two texts state one theory. Every other body is held as canonAxioms gives it. Every reader of <stated> (the no-junk readers njAt, njOnlyGens, keepsStop's
  // no-junk cell, the generators of section 2b) then reads one form, the flat one, which was the
  // only one they took; a flat disjunction is held unchanged, so no text written flat reads
  // differently.

  // \and{S}(t, \top{S}()) is t (READAND, k-rust-a8's principle of 2026-12-01): \top{S} denotes the
  // whole carrier of S, so the conjunction, the meet of its operands' sets, denotes what t denotes
  // at every valuation (introduction-to-matching-logic.tex:732-736). The same holds with \top
  // first, and through nesting. andTop is the one reader of that law: it drops a \top operand of a
  // two-operand \and of its own sort, as often as one is there, and leaves every other pattern as
  // written (no other conjunction is read as anything else). kompile writes an equation's right
  // side so, \and{S}(Q, \top{S}()) (its ensures), and a sentence's body may be written so. The
  // readers that read through it: an operand of an equality held
  // for its function symbol (section 6, addEquality and readAxiom), each side of a written
  // constructor equation (section 6, ctorEqForm), the side an equated term is paired with
  // (section 3, pairedSide), the left operand of an equation t493's criterion reads (section 3,
  // spineHead and pairedHead, READAND3), and an \implies's conclusion \and(\equals(..), \top)
  // (section 6, impBody, AUDIT4). No sentence's meaning changes: each is read as the pattern it
  // denotes.
  // A stated axiom's body \and{R}(\equals{S, R}(A, B), \top{R}()) (or with \top first) is held as
  // the bare equality \equals{S, R}(A, B), which states what the conjunction states
  // (native/controls/c1339-worseev-t493-equated-and-form's p and r): canonAxioms (canonPat, NORMREAD)
  // drops the \top and unwraps the meet left with one operand. A bare equality is no equation axiom
  // under kk:t12-eq-priority-owise [ruling.kore]'s key (the written form) but a sentence of the
  // theory read by what it states (t12's 3rd bullet), so reading it through the law gives it no
  // number. eqBody read that form at classify before canonPat did (rule
  // [readand-sentence-equality]); since every stated body is canonAxioms', an \and there has two or
  // more conjuncts other than \top, or is writtenKind's one-operand mark around a \rewrites or an
  // \implies, and andTop of neither is an equality, so eqBody gave every body back and is removed.
  // For the same reason andTop meets no \and{S}(\top{S}(), T) (canonJoin drops every \top operand),
  // and rule [readand-and-top-left] is removed; the conjunct rule below reads that form where T has
  // one conjunct other than \top. Both rows that edited them are retired (readand-sentence-equality-unread,
  // readand-and-top-left-unread: PREMISES.toml).
  rule [readand-and-top-right]: andTop(\and { S:KoreSort } ( `kore'Patterns`(T:KorePattern, `kore'Patterns`(\top { S } ( ), .KorePatterns)) )) => andTop(T)
  // ACREAD2 (V-K231 finding 6 (b); K-DET): an \and of any arity or nesting with exactly one conjunct
  // other than \top (oneConjOk, section 1 below) denotes that conjunct, as the rule above reads
  // the two-operand form: \and(T, \top, \top), \and(\top, \and(T, \top)) and \and(T, \and(\top,
  // \top)) are T. An \and of two or more conjuncts other than \top stays as written
  // (andTop's readers read a side, a left operand or a conclusion as one pattern), and so does an
  // \and of \top alone other than the rule above's \and(\top, \top). Below that rule (priority 60),
  // so the form it reads is its (mutation readand-and-top-two-operands-only).
  rule [readand-and-top-conjunct]: andTop(\and { S:KoreSort } ( Ps:KorePatterns )) => andTop(oneConj(\and { S } ( Ps )))
    requires oneConjOk(\and { S } ( Ps )) [priority(60)]
  rule andTop(P:KorePattern) => P [owise]
  rule isEquality(\equals { _:KoreSort , _:KoreSort } ( _:KorePattern , _:KorePattern )) => true
  rule isEquality(_) => false [owise]

  // A conjunction read up to its laws (ACREAD, K231). \and is associative and commutative and
  // \top{S} is its unit (the meet of sets: introduction-to-matching-logic.tex:732-736), so a
  // conjunction denotes, at every valuation, the meet of its flattened operands other than \top,
  // whatever their order and nesting. A reader of a form kompile writes in one order (an equation's
  // right side \and{S}(T, \top{S}()), its premise \and(Req, \and(\in(X1, V1), .. \top))) reads the
  // conjunction it is given by that set of conjuncts, never by an operand's place: two texts whose
  // sentences differ only in the order or the nesting of an \and's operands state the same theory,
  // and every reader below gives them one reading (lane SPECVAL's metamorphic pilot found c4682,
  // c4685, c4464 and c4608 read in one order only: hbTerm, rhsNothing, plLemma).
  //   conjNoTop(P): P's conjuncts (conjOf: an \and's operands, flattened, in the order written; any
  //     other pattern its own one conjunct) with every \top dropped. Its order is the text's, and no
  //     reader of it decides by that order: each asks how many there are, or looks a conjunct up by
  //     the variable it binds (plInsFor).
  //   oneConjOk(P): exactly one conjunct is left, so P denotes what that one does; oneConj(P) is it.
  //     A reader reads P through oneConj only where oneConjOk holds, so it never meets an \and again.
  //   topless(P): P with every \top operand of an \and dropped, the rest kept as written: one left is
  //     read so again (\and(\top, \and(T, \top)) is T), none is \top{S}(), two or more are their \and
  //     in the order written (\and(\and(A, B), \top) is \and(A, B), as kompile's order was read). For
  //     a reader that reads an \and of two or more operands itself (side, bareRhs).
  // No Set or Map is folded (keysorder.ts): the List is the text's own order, and only its size and
  // its members are read. andTop (above) reads an \and with exactly one conjunct other than \top as
  // that conjunct ([readand-and-top-conjunct]); one with two or more stays as written.
  rule conjNoTop(P:KorePattern) => dropTops(conjOf(P))
  rule dropTops(.List) => .List
  rule [acread-drop-top]: dropTops(ListItem(\top { _:KoreSort } ( )) L) => dropTops(L)
  rule dropTops(ListItem(P) L) => ListItem(P) dropTops(L) [owise]
  rule oneConjOk(P:KorePattern) => `sizeList`(conjNoTop(P)) ==Int 1
  rule oneConj(P:KorePattern) => oneConjOf(P, conjNoTop(P))
  rule oneConjOf(_, ListItem(Q:KorePattern)) => Q
  rule oneConjOf(P:KorePattern, _) => P [owise]
  rule topless(\and { S:KoreSort } ( Ps:KorePatterns )) => toplessOf(S, dropTops(patList(Ps)))
  rule topless(P:KorePattern) => P [owise]
  rule toplessOf(S:KoreSort, .List) => \top { S } ( )
  rule toplessOf(_, ListItem(P:KorePattern)) => topless(P)
  rule toplessOf(S:KoreSort, L:List) => \and { S } ( toPats(L) ) [owise]
  // The dual for a disjunction (ACREAD2, V-K231 finding 3): \or is associative and commutative and
  // \bottom{S} is its unit (the union of sets), so disjNoBot(P) is P's disjuncts (an \or's operands,
  // flattened, in the order written; any other pattern its own one disjunct) with every \bottom
  // dropped. As with conjNoTop, its readers ask how many there are and test each, never its order.
  rule disjOf(\or { _:KoreSort } ( Ps:KorePatterns )) => disjAll(Ps)
  rule disjOf(P:KorePattern) => ListItem(P) [owise]
  rule disjAll(.KorePatterns) => .List
  rule disjAll(`kore'Patterns`(P:KorePattern, Ps:KorePatterns)) => disjOf(P) disjAll(Ps)
  rule dropBottoms(.List) => .List
  rule dropBottoms(ListItem(\bottom { _:KoreSort } ( )) L) => dropBottoms(L)
  rule dropBottoms(ListItem(P) L) => ListItem(P) dropBottoms(L) [owise]
  rule disjNoBot(P:KorePattern) => dropBottoms(disjOf(P))
  rule attrList(.KoreAppList) => .List
  rule attrList(`kore'AppList`(A:KoreApp, As:KoreAppList)) => ListItem(A) attrList(As)
  rule rulesOf(_, .List) => .List
  rule rulesOf(At, ListItem(S:KoreSentence) L) => heldOf(classify(At, S)) rulesOf(At, L)
  rule statedOf(_, .List) => .List
  rule statedOf(At, ListItem(S:KoreSentence) L) => notHeldOf(classify(At, S)) statedOf(At, L)
  rule heldOf(H:Held) => ListItem(H) requires isRule(H)
  rule heldOf(H:Held) => .List       requires notBool isRule(H)
  rule notHeldOf(H:Held) => .List       requires isRule(H)
  rule notHeldOf(H:Held) => ListItem(H) requires notBool isRule(H)
  rule isRule(heldRule(_, _, _, _, _)) => true
  rule isRule(stated(_, _, _)) => false

  // ---------------------------------------------------------------- errata: written sentences the theory leaves out
  //
  // A compiler erratum is a written sentence that the K text does not state, ruled by its exact
  // form; the theory read leaves it out whoever wrote the text, by the id of the entry that rules
  // it. Three entries rule one: kk:t100-ctor-unit [ruling.kore] (4), kk:t35-set-concat-overlap
  // [ruling.kore] (4) and kk:t446-cell-collection-nojunk-erratum [ruling.kore] (1). A held-open
  // sentence, no erratum, is left out the same way, by the id of the entry that holds it open:
  // kk:t207-hook-result-sort [ruling.kore] (3)'s first form (rule t207-held-open-cell-set-idem) and
  // its second (rule t207-held-open-other-sig-idem).
  // The shape test is one function, erratumOf. It reads an axiom's sort variables and its pattern,
  // never the axiom's attributes (each entry: "the sentence is the form"), and gives the id of the
  // entry whose form the sentence has, or "" where it has none, or ticketUnitUndeclared() where it
  // has t100's form only at symbols whose unit attributes name nothing ("t100 (4)'s condition on
  // c", below; errataCheck answers that ticket). Each entry's form is stated by its
  // own rules below, which cite it and state nothing beyond it. Variables are matched up to their
  // renaming: a rule binds each by a K variable, so only which of them are the same is read, and
  // two element variables are the same exactly where they have one name and one sort
  // (kk:t750-element-variable [ruling] (1); errVarsDistinct, below).
  // The filter is applied once, to the axioms of $MODULE's theory as their aliases expand them
  // (t100 (4), the owner's ruling of 2026-12-01, and each other form's entry likewise: t35 (4),
  // t446 (1) and t207 (3)'s two forms; judge and aliasRead, below), before they are
  // sorted by kind, so every reader of <rules> and <stated> (the facts, the equation axioms, the
  // equalities, the sentences not read) reads one theory. The validity conditions still read the
  // whole text: an erratum is a sentence of a valid text. A sentence of another form stays in the
  // theory as written, a fact where section 3 reads one: a variant of t100's form with an
  // exchanged inner pair, or whose symbols are applied with sort arguments, t100's sentences at a
  // symbol carrying no unit{}(e{}()), the idempotency axiom under a premise or at a symbol hooked
  // otherwise than SET.concat, and t100's form with the axiom's sort parameters, axiom{R}
  // (kk:t833-erratum-parametric-variant (3): no erratum, a fact; below). The idempotency axiom at
  // a symbol hooked SET.concat at (S, S) : S has one of three forms, apart and together covering
  // every S: t35's, t207 (3)'s first and t207 (3)'s second (rule t207-held-open-other-sig-idem).

  rule keptAxioms(_, .List) => .List
  // The labels errata-kept, errata-left-out and errata-ticket name, for tools/errata-differential.ts,
  // the one evaluation each axiom gets of keptAxioms (kept or left out) and of errataCheck (a ticket).
  rule [errata-kept]: keptAxioms(Ec, ListItem(S:KoreSentence) L) => ListItem(S) keptAxioms(Ec, L) requires erratumOf(Ec, S) ==String ""
  rule [errata-left-out]: keptAxioms(Ec, ListItem(S:KoreSentence) L) => keptAxioms(Ec, L) requires erratumOf(Ec, S) =/=String ""
  rule keptAxioms(Ec, ListItem(_) L) => keptAxioms(Ec, L) [owise]   // no axiom sentence: none reaches it

  // kk:t100-ctor-unit [ruling.kore] (4)(a): axiom{} \not{S}(\and{S}(c{}(X1, .., Xn), d{}(Y1, .., Ym))),
  // c's application first or second, c a symbol whose declaration carries unit{}(e{}()) (unitMark)
  // and is of no shape of (2) (i) (erratumMark, below), d any symbol, the Xi and Yj pairwise
  // different element variables. Each application's mark is voided at its own symbol before the
  // join, so a sentence whose one marked symbol is of (i)'s shape is of the form where the other is
  // marked and not of (i)'s shape (that one is c), and of no form otherwise; there t100Of gives "",
  // and the sentence stays in the theory as the fact it states.
  rule [t100-erratum-no-confusion-apart]: erratumOf(errCx(Sy, At, _), axiom { Vs:KoreSortVars } \not { _:KoreSort } ( \and { _:KoreSort } ( `kore'Patterns`(`kore'App`(F:KoreSymbolId, .KoreSorts, Xs:KorePatterns),
                  `kore'Patterns`(`kore'App`(G:KoreSymbolId, .KoreSorts, Ys:KorePatterns), .KorePatterns)) ) ) _:KoreAttrs)
    => t100Of(erratumMark(Sy, At, F) |M erratumMark(Sy, At, G))
    requires Vs ==K .KoreSortVars andBool (unitMark(Sy, At, F) |M unitMark(Sy, At, G)) =/=K markNone
             andBool errVarsDistinct(Xs, .Set) andBool errVarsDistinct(Ys, errVarsOf(Xs))
  // kk:t100-ctor-unit [ruling.kore] (4)(b): axiom{} \implies{S}(\and{S}(c{}(X1, .., Xn), c{}(Y1, .., Yn)),
  // c{}(\and{S1}(X1, Y1), .., \and{Sn}(Xn, Yn))), each inner pair strictly in the order written
  // (orderedAnds), c carrying unit{}(e{}()) and of no shape of (2) (i) (erratumMark), the variables
  // pairwise different element variables.
  rule [t100-erratum-no-confusion-same]: erratumOf(errCx(Sy, At, _), axiom { Vs:KoreSortVars } \implies { _:KoreSort } ( \and { _:KoreSort } ( `kore'Patterns`(`kore'App`(F:KoreSymbolId, .KoreSorts, Xs:KorePatterns),
                  `kore'Patterns`(`kore'App`(F, .KoreSorts, Ys:KorePatterns), .KorePatterns)) ) , `kore'App`(F, .KoreSorts, Zs:KorePatterns) ) _:KoreAttrs)
    => t100Of(erratumMark(Sy, At, F))
    requires Vs ==K .KoreSortVars andBool unitMark(Sy, At, F) =/=K markNone
             andBool errVarsDistinct(Xs, .Set) andBool errVarsDistinct(Ys, errVarsOf(Xs)) andBool orderedAnds(Xs, Ys, Zs)
  // t100 (4)'s parametric variant, (a)'s or (b)'s sentence but for the axiom's sort parameters
  // (axiom{R}, ..), is no erratum: kk:t833-erratum-parametric-variant (3) (settled) reads it as the
  // fact it states, t100 (4) fixing its form with no sort parameters and never extending it by
  // analogy. So no rule here gives it an id: the two rules above require Vs ==K .KoreSortVars, it
  // falls to the [owise] rule below and stays in the theory, where section 3 reads its fact (an
  // apart pair or one way, factOf, which reads no sort variable list). Whether that fact leaves the
  // text no model beside the unit law (kk:t833-erratum-parametric-variant (5)) is P3's: kore.k does
  // not decide it (P3CUT2 deleted the check that did).
  // kk:t35-set-concat-overlap [ruling.kore] (4): axiom{R} \equals{S, R}(f{}(K:S, K:S), K:S), up to
  // renaming R and K, f declared with hook{}("SET.concat") (t35 (4)'s H since DEEPREVIEW K067: a hook
  // whose K text makes the operation nilpotent and gives its library production idem, SET.concat
  // alone today) at (S, S) : S, S passing kk:t405-hook-attribute [ruling.kore] (2)'s test (c1Sym, section
  // 12) and no cell collection's sort by its (5)'s reader's test (instanceSort), stated apart as t35
  // states it.
  rule [t35-erratum-set-concat-idem]: erratumOf(errCx(Sy, At, Cs), axiom { `kore'SortVars`(R:KoreId, .KoreSortVars) } \equals { S:KoreSort , R } (
                  `kore'App`(F:KoreSymbolId, .KoreSorts, `kore'Patterns`(`kore'ElemVar`(K:KoreId, S), `kore'Patterns`(`kore'ElemVar`(K, S), .KorePatterns))) ,
                  `kore'ElemVar`(K, S) ) _:KoreAttrs)
    => "kk:t35-set-concat-overlap"
    requires hookOf(At, F) ==String "SET.concat" andBool c1Sym(Sy, At, F) andBool sigSSS(Sy, F, S)
             andBool instanceSort(Sy, At, Cs, S) ==K noSort
  // kk:t207-hook-result-sort [ruling.kore] (3), its first form: the same shape, f declared with
  // hook{}("SET.concat") at (S, S) : S, S declared with hook{}("SET.Set") and a cell collection's sort
  // by kk:t405-hook-attribute [ruling.kore] (5)'s reader's test (instanceSort gives its instance), so
  // apart from t35's rule above by instanceSort alone. It is no erratum but a held-open sentence:
  // whether K's text states it is t207 (5)'s open point, so a text that writes it is read with it held
  // out, under t207's name. No reading removes it from what the theory states at f: under hook-carries
  // (the registry's decided default, hook-at-declared-sort) and rest it is not added back; dedup adds it
  // back, and there it is true of dedup's union at every K (f(K, K) is the collection of K's instances,
  // which is K), so the theory at f is the reading's own either way (t207 [ruling.kore] (3)). Left out
  // here, it no longer stands on f's list of sentences (plainHook), where before HOOKSENT it answered
  // unsupported:hook-eq.
  rule [t207-held-open-cell-set-idem]: erratumOf(errCx(Sy, At, Cs), axiom { `kore'SortVars`(R:KoreId, .KoreSortVars) } \equals { S:KoreSort , R } (
                  `kore'App`(F:KoreSymbolId, .KoreSorts, `kore'Patterns`(`kore'ElemVar`(K:KoreId, S), `kore'Patterns`(`kore'ElemVar`(K, S), .KorePatterns))) ,
                  `kore'ElemVar`(K, S) ) _:KoreAttrs)
    => "kk:t207-hook-result-sort"
    requires hookOf(At, F) ==String "SET.concat" andBool sigSSS(Sy, F, S) andBool domainSort(At, S, "SET.Set")
             andBool instanceSort(Sy, At, Cs, S) =/=K noSort
  // kk:t207-hook-result-sort [ruling.kore] (3), its second form: the same shape, f declared with
  // hook{}("SET.concat") at (S, S) : S, and S passing neither kk:t405-hook-attribute [ruling.kore]
  // (2)'s test for SET.concat (t35's rule above) nor the first form's test (the rule above it). Such
  // an S is a sort at which K's text does not state SET.concat, so f's signature is one of t207
  // [ruling] (7). The requires clause is the complement of the two rules above, so the three forms
  // are apart and together reach every sentence of the shape at a symbol hooked SET.concat at
  // (S, S) : S, as t207 (3) says they do. It is held open under t207's name, and no reading adds it
  // back: under hook-carries (the registry's decided default) and dedup the library operation's graph
  // gives f(K, K) no value at a K holding an element, where the sentence states one, and under rest it
  // is unstated (t207 (3): "under every reading it is out of the theory"). So the theory read leaves
  // it out under every reading, as keptAxioms does with an id. Until LATENTERR (DEEPREVIEW K184) no
  // rule gave it an id, and it stayed in the theory the entry leaves it out of. LATENTERR found no
  // answer that tells the two apart: with f applied in the start the run answers unsupported:hook (the
  // gate, symGate) either way, and with f applied nowhere it gives the same finals either way (two
  // probes, measured). Other places of f (a rule's left side, another symbol's equation) were not
  // probed. So no control kills the rule's removal and no mutation names it.
  rule [t207-held-open-other-sig-idem]: erratumOf(errCx(Sy, At, Cs), axiom { `kore'SortVars`(R:KoreId, .KoreSortVars) } \equals { S:KoreSort , R } (
                  `kore'App`(F:KoreSymbolId, .KoreSorts, `kore'Patterns`(`kore'ElemVar`(K:KoreId, S), `kore'Patterns`(`kore'ElemVar`(K, S), .KorePatterns))) ,
                  `kore'ElemVar`(K, S) ) _:KoreAttrs)
    => "kk:t207-hook-result-sort"
    requires hookOf(At, F) ==String "SET.concat" andBool sigSSS(Sy, F, S)
             andBool notBool (c1Sym(Sy, At, F) andBool instanceSort(Sy, At, Cs, S) ==K noSort)
             andBool notBool (domainSort(At, S, "SET.Set") andBool instanceSort(Sy, At, Cs, S) =/=K noSort)
  // kk:t446-cell-collection-nojunk-erratum [ruling.kore] (1): axiom{} \or{Y}(\exists{Y}(V:C, inj{C, Y}(V:C)),
  // \bottom{Y}()), up to renaming V, inj the symbol declared with sortInjection{}(), Y a cell
  // collection's sort and C its instance sort by kk:t405-hook-attribute [ruling.kore] (5)'s reader's
  // test (instanceSort): Y hooked SET.Set, MAP.Map or LIST.List, C the element's argument sort for
  // SET.Set and LIST.List and its second for MAP.Map (t446 (1)'s conditions; a List collection's
  // since 2026-11-30, kk:t813-list-cell-collection [ruling.kore] (3), rule t405-cell-test-list).
  rule [t446-erratum-cell-nojunk]: erratumOf(errCx(Sy, At, Cs), axiom { Vs:KoreSortVars } \or { Y:KoreSort } ( `kore'Patterns`(
                  \exists { Y } ( `kore'ElemVar`(V:KoreId, C:KoreSort) , `kore'App`(I:KoreSymbolId, `kore'Sorts`(C, `kore'Sorts`(Y, .KoreSorts)), `kore'Patterns`(`kore'ElemVar`(V, C), .KorePatterns)) ),
                  `kore'Patterns`(\bottom { Y } ( ), .KorePatterns)) ) _:KoreAttrs)
    => "kk:t446-cell-collection-nojunk-erratum"
    requires Vs ==K .KoreSortVars andBool symHas(At, I, #token("sortInjection", "KoreId"))
             andBool instanceSort(Sy, At, Cs, Y) ==K someSort(C)
  rule erratumOf(_, _) => "" [owise]

  // The pairs of t100 (4)(b)'s conclusion: \and{Si}(Xi, Yi), Xi first.
  rule orderedAnds(.KorePatterns, .KorePatterns, .KorePatterns) => true
  rule orderedAnds(`kore'Patterns`(X:KorePattern, Xs:KorePatterns), `kore'Patterns`(Y:KorePattern, Ys:KorePatterns),
                   `kore'Patterns`(\and { _:KoreSort } ( `kore'Patterns`(A:KorePattern, `kore'Patterns`(B:KorePattern, .KorePatterns)) ), Zs:KorePatterns))
    => A ==K X andBool B ==K Y andBool orderedAnds(Xs, Ys, Zs)
  rule orderedAnds(_, _, _) => false [owise]

  // t100 (4)'s "its variables pairwise different element variables, matched up to their renaming":
  // each Xi and Yj an element variable, no two of them one variable. Two occurrences are one
  // variable exactly where they have one name and one sort (kk:t750-element-variable [ruling] (1);
  // kk:t418-variable-binding (3): X:A and X:B, no binder around them, are two variables), so a
  // variable is told by its name and its sort together (errVarKey), and a renaming may send X:A and
  // X:B to two different names: \not(\and(c(X0:S, X1:S), d(X0:U))) is (4)(a)'s written form under
  // the renaming X0:S, X1:S, X0:U to X1, X2, Y1. distinctVars (section 3, the facts), which tells a
  // variable by its name alone, is not read here. Until LATENTERR (DEEPREVIEW K183) the two rules
  // above read distinctVars, and such a sentence stayed in the theory where (4) leaves it out
  // (mutation t100-erratum-vars-by-name).
  rule errVarsDistinct(.KorePatterns, _) => true
  rule errVarsDistinct(`kore'Patterns`(`kore'ElemVar`(X:KoreId, S:KoreSort), Ps:KorePatterns), Seen:Set)
    => notBool errVarKey(X, S) in Seen andBool errVarsDistinct(Ps, Seen |Set SetItem(errVarKey(X, S)))
  rule errVarsDistinct(_, _) => false [owise]
  rule errVarsOf(.KorePatterns) => .Set
  rule errVarsOf(`kore'Patterns`(`kore'ElemVar`(X:KoreId, S:KoreSort), Ps:KorePatterns)) => SetItem(errVarKey(X, S)) |Set errVarsOf(Ps)
  rule errVarsOf(`kore'Patterns`(_:KorePattern, Ps:KorePatterns)) => errVarsOf(Ps) [owise]
  rule [t100-erratum-var-key]: errVarKey(X:KoreId, S:KoreSort) => `kore'ElemVar`(X, S)

  // t100 (4)'s condition on c: an attribute unit{}(e{}()) on its declaration, e a symbol declared in
  // scope. A symbol's attributes are its symbol or hooked-symbol sentence's (symAttrs); a sort's
  // unit{}() is no symbol's (a sort and a symbol never share a name, section 1). unitMark gives
  // markNamed where some such attribute names a declared e, markNone where none does. An e declared
  // nowhere marks nothing: a declaration whose every unit{}(e()) names one is a shape of t100 (2) (i)
  // (e() is no pattern, so no form of the law is a sentence), where (4) makes no sentence an erratum
  // (k-rust-a8's ruling of 2026-12-11, narrowing K005's "for any e"; rule
  // t100-unit-undeclared-no-mark below). A declaration with a declared unit beside an undeclared one
  // is no (2) (i) shape, and the declared one marks it. Whether the attribute states the law is
  // (2)'s question, read apart (unitOf); the other shapes of (2) (i) are voided at erratumMark.
  // In (a) the mark of the two applications is joined (|M), so a unit at either symbol, in either
  // order of the conjuncts, makes the sentence t100's erratum.
  rule unitMark(Sy, At, F:KoreSymbolId) => markIn(Sy, attrsAt(At, F), markNone) requires F in_keys(At)
  rule unitMark(_, At, F:KoreSymbolId) => markNone requires notBool F in_keys(At)
  rule markIn(_, .List, M) => M
  rule markIn(Sy, ListItem(`kore'App`(U:KoreSymbolId, .KoreSorts, `kore'Patterns`(`kore'App`(E:KoreSymbolId, .KoreSorts, .KorePatterns), .KorePatterns))) L, M)
    => markIn(Sy, L, M |M markOf(E in_keys(Sy))) requires U ==K #token("unit", "KoreId")
  rule markIn(Sy, ListItem(_) L, M) => markIn(Sy, L, M) [owise]
  rule markOf(true)  => markNamed
  // An attribute unit{}(e{}()) whose e is declared nowhere adds no mark: where it is the declaration's
  // only kind of unit{}(), the shape is t100 (2) (i)'s, no law stands for (4)'s sentences to
  // contradict, and they are the facts they state (k-rust-a8's ruling of 2026-12-11, ERRATA2B). From
  // BOUNDALIAS until then it marked its symbol, (4)'s "for any e" read at every e (rule
  // t100-unit-any-e-marks; mutation t100-undeclared-unit-marks). markUnnamed is built by no rule;
  // its rules keep the join total.
  rule [t100-unit-undeclared-no-mark]: markOf(false) => markNone
  rule markNone    |M M           => M
  rule markNamed   |M _           => markNamed
  rule markShape   |M markNamed   => markNamed
  rule markShape   |M markNone    => markShape
  rule markShape   |M markShape   => markShape
  rule markShape   |M markUnnamed => markShape
  rule markUnnamed |M markShape   => markShape
  rule markUnnamed |M markNamed   => markNamed
  rule markUnnamed |M markUnnamed => markUnnamed
  rule markUnnamed |M markNone    => markUnnamed
  rule t100Of(markNamed)   => "kk:t100-ctor-unit"
  rule t100Of(markShape)   => ticketUnitShape()
  rule t100Of(markUnnamed) => ticketUnitUndeclared()
  rule t100Of(markNone)    => ""
  // t100 (4)'s errata are of a symbol whose unit{}() is of no shape of (2) (i) (k-rust-a8's ruling
  // of 2026-12-11, lane ERRATA2B; t100 (4) as now written). Their ground is the unit law: each is
  // false beside it in every model of the K text ((3), (4)). At a shape of (2) (i) no form of the
  // law is a well-sorted sentence and the attribute states nothing, so no law stands there for a
  // written sentence to contradict, and kompile's no-confusion axioms at c are the facts they
  // state. erratumMark is unitMark but at such a symbol, where it is markNone. The shape is
  // unitOf's, the one classification every reader of the unit law reads (unitSplit, rule
  // [t100-unit-shape-no-form], "the unit law" below), over the closed subsort relation of the
  // axioms of $MODULE's scope as written, which judge puts into the errata context under
  // unitSubKey before any sentence is left out (theoryHeld writes the step's own, over the axioms
  // kept). The two relations are one but where a sentence left out (an erratum, or a rewrite axiom
  // whose alias expansion stops) carries an attribute subsort{A, B}(), which no sentence of an
  // erratum's form kompile writes carries. The shape test is (2) (i)'s own heading, no form of the
  // law a well-sorted sentence (unitSplit, "the unit law" below), so every shape of (i) the test
  // reads is voided here, the shape where operand and unit each fit some argument but only one and
  // the same (c : S, W -> S with e : S) among them. Until LATENTERR (DEEPREVIEW K182) the test was
  // (i)'s sufficient condition alone, and such a shape's sentences were left out where (4) keeps them.
  // Alternative (MUTATIONS.toml t100-erratum-any-shape): the
  // errata at a symbol carrying unit{}(e()) of any shape, t100 (4) before this ruling.
  // R8B-01. unitOther with a schema is a refusal to decide, insufficient
  // to drop a sentence (and with it possibly a subsort edge). Test the
  // two places twice, first admitting only proved pairs, then every
  // possible pair. The test is monotone. If the answers differ, stop at
  // errataCheck unless the other symbol already establishes the erratum.
  rule erratumMark(Sy, At, F:KoreSymbolId) => shapeMark(unitMark(Sy, At, F), unitOf(Sy, At, F), Sy, At, F)
  rule shapeMark(markNamed, unitOther, Sy, At, F:KoreSymbolId)
    => schemaMark(Sy, Sy:Map [ F ] orDefault F, namedUnits(Sy, unitAttrs(attrsAt(At, F))), theoryClosure(At), theoryPairs(At))
    requires schemaAny in theoryClosure(At)
  rule shapeMark(M, U, _, _, _) => voidMark(M, U) [owise]
  rule schemaMark(Sy, sym(.KoreSortVars, As:KoreSorts, R:KoreSort, _), Us, Rel, Ps)
    => placesMark(unitFormSorted(Sy, As, R, Us, unitQuery(Rel, Ps, false), pairLows(Ps, .Set)), unitFormSorted(Sy, As, R, Us, unitQuery(Rel, Ps, true), pairLows(Ps, .Set)))
  rule schemaMark(_, _, _, _, _) => markShape [owise]
  rule placesMark(true, _) => markNamed
  rule placesMark(false, false) => markNone
  rule placesMark(false, true) => markShape
  rule [t100-erratum-unit-void]: voidMark(_:UnitMark, unitVoid) => markNone
  rule voidMark(M:UnitMark, _) => M [owise]
  // The theory read is unsupported where some axiom has t100's form at symbols whose unit
  // attributes name nothing (above): erratumOf gives a ticket there, not an id, and the sentence
  // is neither left out by an entry nor read. (No rule builds that ticket since a8's ruling of
  // 2026-11-30, markUnnamed above; unsupported:erratum-parametric, t100's parametric variant, is retired:
  // kk:t833-erratum-parametric-variant reads the variant as a fact.)
  rule errataTicket(T) => T ==String ticketUnitUndeclared() orBool T ==String ticketUnitShape()
  rule errataCheck(_, .List) => pass
  rule [errata-ticket]: errataCheck(Ec, ListItem(S:KoreSentence) L) => partial(erratumOf(Ec, S)) &&C errataCheck(Ec, L)
    requires errataTicket(erratumOf(Ec, S))
  rule errataCheck(Ec, ListItem(_) L) => errataCheck(Ec, L) [owise]

  // t35's signature (S, S) : S.
  rule sigSSS(Sy, F:KoreSymbolId, S:KoreSort) => declSSS(Sy:Map [ F ] orDefault F, S) requires F in_keys(Sy)
  rule sigSSS(Sy, F:KoreSymbolId, _) => false requires notBool F in_keys(Sy)
  rule declSSS(sym(.KoreSortVars, `kore'Sorts`(S1:KoreSort, `kore'Sorts`(S2:KoreSort, .KoreSorts)), S3:KoreSort, _), S:KoreSort)
    => S1 ==K S andBool S2 ==K S andBool S3 ==K S
  rule declSSS(_, _) => false [owise]

  // kk:t405-hook-attribute [ruling.kore] (5)'s reader's test, from the written text alone. A sort S
  // with no sort parameter declared with hook{}("SET.Set"), hook{}("MAP.Map") or hook{}("LIST.List")
  // is a cell collection's sort where (a) S is the argument sort of a symbol declared with cell{}()
  // (read as one argument, S: a reading this lane added from (a)'s "the argument sort", which states no
  // number of arguments; not settled, KERR Q2), and (b) the symbol S's element{}() attribute names is
  // declared at (C) for SET.Set and for LIST.List, at (K, C) for MAP.Map, C the result sort of a symbol
  // declared with cell{}() (the instance) and, for MAP.Map, K that symbol's first argument sort.
  // instanceSort gives C, or noSort where S fails. The test tells a List cell collection's sort
  // (kk:t813-list-cell-collection's YCellList), and its readers here are t446's erratum (above) and
  // t35's (which no LIST.List sort reaches: c1Sym admits SET.concat at a SET.Set sort only). The
  // convention (5) states at a sort that passes is a SET or MAP collection's alone: what the LIST
  // hooks state at a List collection's sort is kk:t207-hook-result-sort (6)'s point (t405
  // [ruling.kore] (5)), so the convention's reader, cellSort (section 12), is never asked of a
  // List collection (cellSym admits no collList) and keeps the gate's ticket there.
  rule instanceSort(Sy, At, Cs, `kore'Sort'App`(N:KoreId, .KoreSorts))
    => instanceBy(Sy, Cs, `kore'Sort'App`(N, .KoreSorts), "SET.Set", elemOf(attrsAt(At, N), noElem))
    requires N in_keys(At) andBool hookIs(At, N, "SET.Set")
  rule instanceSort(Sy, At, Cs, `kore'Sort'App`(N:KoreId, .KoreSorts))
    => instanceBy(Sy, Cs, `kore'Sort'App`(N, .KoreSorts), "MAP.Map", elemOf(attrsAt(At, N), noElem))
    requires N in_keys(At) andBool hookIs(At, N, "MAP.Map") andBool notBool hookIs(At, N, "SET.Set")   // exclusive of the rule above as written, so the pair joins
  rule [t405-cell-test-list]: instanceSort(Sy, At, Cs, `kore'Sort'App`(N:KoreId, .KoreSorts))
    => instanceBy(Sy, Cs, `kore'Sort'App`(N, .KoreSorts), "LIST.List", elemOf(attrsAt(At, N), noElem))
    requires N in_keys(At) andBool hookIs(At, N, "LIST.List") andBool notBool hookIs(At, N, "SET.Set")
             andBool notBool hookIs(At, N, "MAP.Map")   // exclusive of the two rules above as written
  rule instanceSort(_, _, _, _) => noSort [owise]
  // instanceSort's answers at the cell declarations, computed once where judge writes them (cost only;
  // no value changes). cellSort (section 12) asked instanceSort(Sy, At, cellsIn(At), S) at every
  // symbol cellSym reads, a walk of the cell declarations twice over (collCell, keyedInst) per call,
  // about 330 polls a call over a handful of sorts on the cell-map texts. cellInstsIn keeps
  // instanceSort's answer at each cell declaration's one argument sort (cellInstsAll; the sorts
  // cellSort is asked of on those texts), beside the Sy it was computed with; cellInstOf (section 12)
  // reads the entry at S, and at a sort with none computes instanceSort as before. instanceSort
  // reads At only at a name and at attrIdx(hookIdx) (attrsAt, hookIs), whose sole writer is putAttrs,
  // at read, before judge; and Cs is cellsIn's, cellsKey being written by judge alone, here beside it
  // (the writer invariant beside idxIn). So at every later At the entry is instanceSort's answer
  // there, wherever the Sy asked is this one (cellInstBy tests it, and at another Sy, or an At with
  // no entry, computes instanceSort as before). With no cell declaration the entry is not written
  // (cellInstPut): instanceSort is then noSort at every sort, cheaply, and one more key would make
  // every read of At dearer where its size crosses a poll unit.
  rule cellInstPut(At2, _, _, .List) => At2
  rule cellInstPut(At2, Sy, At, Cs) => At2:Map [ cellInstKey <- cellInstsIn(Sy, At, Cs) ] [owise]
  rule cellInstsIn(Sy, At, Cs) => cellInsts(Sy, cellInstsAll(Sy, At, Cs, Cs, .Map))
  rule cellInstsAll(_, _, _, .List, M) => M
  rule cellInstsAll(Sy, At, Cs, ListItem(cellDecl(`kore'Sorts`(S:KoreSort, .KoreSorts), _)) L, M)
    => cellInstsAll(Sy, At, Cs, L, M:Map [ S <- instanceSort(Sy, At, Cs, S) ])
  rule cellInstsAll(Sy, At, Cs, ListItem(_) L, M) => cellInstsAll(Sy, At, Cs, L, M) [owise]
  rule instanceBy(Sy, Cs, S:KoreSort, H, elemIs(E:KoreSymbolId)) => instanceAt(Cs, S, H, Sy:Map [ E ] orDefault E) requires E in_keys(Sy)
  rule instanceBy(_, _, _, _, _) => noSort [owise]
  rule instanceAt(Cs, S:KoreSort, "SET.Set", sym(_, `kore'Sorts`(C:KoreSort, .KoreSorts), _, _)) => someSort(C)
    requires collCell(Cs, S) andBool keyedInst(Cs, noSort, C)
  rule instanceAt(Cs, S:KoreSort, "MAP.Map", sym(_, `kore'Sorts`(K:KoreSort, `kore'Sorts`(C:KoreSort, .KoreSorts)), _, _)) => someSort(C)
    requires collCell(Cs, S) andBool keyedInst(Cs, someSort(K), C)
  // (b) for LIST.List, as for SET.Set: the element at (C) alone (t405 [ruling.kore] (5); t813 kore.txt:36, 30).
  rule instanceAt(Cs, S:KoreSort, "LIST.List", sym(_, `kore'Sorts`(C:KoreSort, .KoreSorts), _, _)) => someSort(C)
    requires collCell(Cs, S) andBool keyedInst(Cs, noSort, C)
  rule instanceAt(_, _, _, _) => noSort [owise]
  // (a): a cell symbol at (S), one argument by the lane's reading above; (b): a cell symbol of result
  // C, and of first argument K where K is given.
  rule collCell(.List, _) => false
  rule collCell(ListItem(cellDecl(As:KoreSorts, _)) L, S:KoreSort) => As ==K `kore'Sorts`(S, .KoreSorts) orBool collCell(L, S)
  rule collCell(ListItem(_) L, S:KoreSort) => collCell(L, S) [owise]
  rule keyedInst(.List, _, _) => false
  rule keyedInst(ListItem(cellDecl(As:KoreSorts, R:KoreSort)) L, K, C:KoreSort) => (R ==K C andBool firstIs(As, K)) orBool keyedInst(L, K, C)
  rule keyedInst(ListItem(_) L, K, C:KoreSort) => keyedInst(L, K, C) [owise]
  rule firstIs(_, noSort) => true
  rule firstIs(`kore'Sorts`(A:KoreSort, _:KoreSorts), someSort(K:KoreSort)) => A ==K K
  rule firstIs(_, _) => false [owise]
  // The symbols declared with cell{}() among the sentences in scope, in their order.
  rule cellDecls(.List) => .List
  rule cellDecls(ListItem(symbol `kore'Head`(_:KoreSymbolId, _:KoreSortVars) ( As:KoreSorts ) : R:KoreSort `kore'Attrs`(Al:KoreAppList)) L)
    => ListItem(cellDecl(As, R)) cellDecls(L) requires hasBare(attrList(Al), #token("cell", "KoreId"))
  rule cellDecls(ListItem(hooked-symbol `kore'Head`(_:KoreSymbolId, _:KoreSortVars) ( As:KoreSorts ) : R:KoreSort `kore'Attrs`(Al:KoreAppList)) L)
    => ListItem(cellDecl(As, R)) cellDecls(L) requires hasBare(attrList(Al), #token("cell", "KoreId"))
  rule cellDecls(ListItem(_) L) => cellDecls(L) [owise]

  // ---------------------------------------------------------------- the unit law (kk:t100-ctor-unit [ruling.kore] (2))
  //
  // A convention keyed on unit{}(): at a symbol c : S, S -> S, declared by a symbol or hooked-symbol
  // sentence with no sort parameters, whose attributes hold exactly one unit attribute, unit{}(e{}()),
  // e a symbol of no argument and result sort S, the theory holds c(K, e()) = K and c(e(), K) = K.
  // unitOf gives unitLaw(e) there; noUnit where the declaration carries no unit attribute; and at a
  // declaration of another shape (other arities or sorts, an argument that is no such application,
  // more than one unit attribute), where t100 states no form of the law, one of the two kinds t100
  // (2) parts (KCore's ruling of 2026-12-04, with HARTSRES; k-rust-a8's ruling of 2026-12-11, Q4):
  //   - unitVoid, (2) (i): no form of the unit law is a well-sorted sentence, so the attribute
  //     states nothing and c heads no unit law. The step reads c as a symbol with no unit attribute
  //     (evUnit, evFnUnit, unitOpen), and c is no law cell: unitEquates is false, so c keeps
  //     constructor{}()'s facts (kk:t396-ctor-attribute-alone's pattern (c), narrowed to (ii)).
  //   - unitOther, (ii) and every shape kore.k does not place in (i): the point is open and no
  //     entry holds it (ticketUnitShape, native/TICKETS.toml); c is a law cell.
  // The test (unitSplit, rule [t100-unit-shape-no-form]) is t100 (2) (i)'s heading: c declared with
  // no sort parameters and some unit attribute naming a declared symbol, and at none of those
  // attributes two different argument places of c, one taking the operand (a pattern of a sort at or
  // below both the place's sort and c's result sort, rule t100-unit-operand-common-lower; a8's ruling
  // on common-subsort, r16) and the other the unit (a pattern of e's result sort) (unitFormSorted).
  // The entry's "no argument sort of c is, or is above, c's result sort, or none is, or is above, the
  // unit's sort" is a case of it, read with the common lower sort: (ii) where a place and c's result
  // sort share one. An argument of sort A takes a pattern of A or, through inj, of a sort below
  // A, read in the closed subsort relation (subBelow, section 18) of the theory's axioms, rules among
  // them, as convCtx reads it (unitSubKey, written at theoryHeld). Where that relation is not in the
  // attribute map the shape stays unitOther. At three or more argument places the law's form, c
  // applied with the unit at one and the operand at another, leaves a third place the entry gives
  // nothing at; such a shape stays unitOther where two places fit, a ticket (the sound side).
  // Where the step reads it. A constructor application's value (evUnit, section 7): c(V, e()) is V
  // and c(e(), V) is V, the arguments evaluated first, so every term the step reaches holds no
  // application of c with an argument e(). At a function symbol the equations do not read the law
  // (ticketUnitFn). A hooked symbol's value is its hook's (sections 9 and 12): C1's SET.concat and
  // MAP.concat give their unit as the law does. A left side or an equation's argument pattern that
  // applies a symbol carrying a unit attribute and holds a variable is not matched (section 4,
  // ticketUnitMatch): under the law c(X, Y) holds an element t at X = t, Y = e as well, so a syntactic
  // match would miss valuations. A ground one whose c-application has e() as an argument is matched
  // as the law's other side (section 4, rule [t100-unit-law-pattern]; lane N4C5182), so a left side
  // the step does not evaluate reads the law as the terms it builds do.
  // A unit attribute unit{}(e{}()) whose e is declared nowhere in scope states no law: c(K, e()) is no
  // pattern of the text, so no form of the law is a well-sorted sentence, t100 [ruling.kore] (2)(i),
  // where the attribute states nothing and c heads no unit law. unitBy reads it so, before the shape
  // test. (Nor is it t100 (4)'s erratum condition, a (2) (i) shape: unitMark, section 3, rule
  // t100-unit-undeclared-no-mark; k-rust-a8, 2026-12-11.) Before, it answered ticketUnitUndeclared (unitUndeclared; a8's ruling on KERR Q3,
  // 2026-11-27), which no rule builds now.
  // unitOf's condition reads only operands defined at every F (in_keys, symHasNamed); F's
  // declaration and attributes are looked up after it holds (symHasNamed holds only where
  // F in_keys(At)), and unitBy tells an undeclared unit from a declared one. So no condition reads
  // At[F] where F has no attributes, and its value does not hang on whether andBool skips it.
  rule unitOf(Sy, At, F:KoreSymbolId)
    => unitSplit(unitBy(Sy, Sy:Map [ F ] orDefault F, unitAttrs(attrsAt(At, F))), Sy, Sy:Map [ F ] orDefault F,
                 namedUnits(Sy, unitAttrs(attrsAt(At, F))), At:Map [ unitSubKey ] orDefault unitSubKey, pairLows(theoryPairs(At), .Set))
    requires F in_keys(Sy) andBool unitAttr(At, F)   // unit{}(E{}()) alone (ATTRFORM-2)
  rule unitOf(_, _, _) => noUnit [owise]
  // An undeclared unit (t100 [ruling.kore] (2)(i); unsupported:unit-undeclared retired 2026-11-30): where
  // every unit attribute unit{}(e{}()) names an e declared nowhere, no form of the law is a
  // well-sorted sentence (c(K, e()) is no pattern), the attributes state nothing, and the symbol heads
  // no unit law (noUnit). Where one names a declared symbol, unitAt reads all of them: an undeclared
  // one is still a unit{}() of the declaration, whose shape with more than one is not (2)'s form
  // (unitOther, unsupported:unit-shape), as it is not with two declared units. (From KDSMALL2 until BOUNDALIAS
  // unitAt read the declared ones alone, k-rust-a8's statement of 2026-11-30, which K005's ruling of
  // 2026-12-11 retires: the entry as written governs.) t100 (4)'s erratum condition is read apart,
  // on the form (unitMark). unitUndeclared is built by no rule since.
  rule [t100-unit-undeclared-no-law]: unitBy(Sy, D:SymDecl, Us)
    => #if namedUnits(Sy, Us) ==K .List #then noUnit #else unitAt(Sy, D, Us) #fi
  // An entry that is no SymDecl answers noUnit, unitOf's answer at an absent key (CASTS3, k-rust-a8's
  // ruling 1 of 2026-12-04; a UnitLaw carries no ticket). No text reaches it: the symbol map's
  // writer invariant beside readSentence.
  rule unitBy(_, _, _) => noUnit [owise]
  rule namedUnits(_, .List) => .List
  rule namedUnits(Sy, ListItem(`kore'App`(_:KoreSymbolId, .KoreSorts, `kore'Patterns`(`kore'App`(E:KoreSymbolId, .KoreSorts, .KorePatterns), .KorePatterns))) L)
    => namedUnits(Sy, L) requires notBool E in_keys(Sy)
  rule namedUnits(Sy, ListItem(A) L) => ListItem(A) namedUnits(Sy, L) [owise]
  rule unitAt(Sy, sym(.KoreSortVars, `kore'Sorts`(S:KoreSort, `kore'Sorts`(S, .KoreSorts)), S, _),
              ListItem(`kore'App`(_:KoreSymbolId, .KoreSorts, `kore'Patterns`(`kore'App`(E:KoreSymbolId, .KoreSorts, .KorePatterns), .KorePatterns))))
    => unitLaw(E) requires E in_keys(Sy) andBool {Sy:Map [ E ]}:>SymDecl ==K sym(.KoreSortVars, .KoreSorts, S, false)
  rule unitAt(Sy, sym(.KoreSortVars, `kore'Sorts`(S:KoreSort, `kore'Sorts`(S, .KoreSorts)), S, _),
              ListItem(`kore'App`(_:KoreSymbolId, .KoreSorts, `kore'Patterns`(`kore'App`(E:KoreSymbolId, .KoreSorts, .KorePatterns), .KorePatterns))))
    => unitLaw(E) requires E in_keys(Sy) andBool {Sy:Map [ E ]}:>SymDecl ==K sym(.KoreSortVars, .KoreSorts, S, true)
  rule unitAt(_, _, _) => unitOther [owise]
  // t100 (2) (i) against (ii) (k-rust-a8's ruling of 2026-12-11, Q4; the test is described above).
  // Only unitBy's unitOther is parted; every other answer is kept. Alternative (MUTATIONS.toml
  // t100-unit-shape-no-form-law-cell): unitEquates reads unitVoid as a law cell.
  // The test reads the written pairs' closure, which holds every instance of the relation only where
  // no written pair is a schema (DECISIONS F4, Q71): a schema T < U{X} supplies T < U{T}, which the
  // closure lacks, so a place it leaves unfitted may fit at an instance. So (i) is read only where the
  // relation holds no schema (schemaAny, section 18; NAMING3, review R7A-03: c7844 read (i) and kept
  // t100 (4)(a)'s apartness, where its ground twin c7845 reads (ii)); with one, the shape stays
  // unitOther, its ticket. Only erratumMark needs the finer reading at each place.
  rule [t100-unit-shape-no-form]: unitSplit(unitOther, Sy, sym(.KoreSortVars, As:KoreSorts, R:KoreSort, _), Us:List, Rel:Set, Lo:List)
    => unitVoid
    requires Us =/=K .List andBool notBool schemaAny in Rel andBool notBool unitFormSorted(Sy, As, R, Us, Rel, Lo)
  rule unitSplit(U, _, _, _, _, _) => U [owise]
  // Whether some form of the law is a well-sorted sentence, at some unit attribute of Us: t100 (2)'s
  // "a unit law equates c applied with its unit at one argument to the operand at another", so two
  // different argument places, one taking the operand (a pattern of c's result sort) and the other
  // the unit (unitTwoPlaces). The two may not share one place, so c : S, W -> S with e : S, W
  // neither S nor above S, is of (i): c(K:S, e()) puts e at W, c(e(), K:S) puts K at W, and neither
  // is well sorted. At fewer than two arguments no two places exist. Each unit attribute is read on
  // its own, and (i) is where none of them has a well-sorted form. Its unit's sort is read from
  // unit{}(e{}()) with e declared with no sort parameter and no argument (unitSortOf); at another
  // attribute (an argument that is no such application, or e declared otherwise) it is not read and
  // fits every place, so it decides nothing and only the operand's place and a second place are read.
  // Until LATENTERR (DEEPREVIEW K182, K017's residue) the test was (i)'s sufficient condition alone,
  // the operand and the unit each fitting some argument, possibly the same one, at exactly one unit
  // attribute (mutation t100-unit-form-one-place).
  // The last argument is the ground closure or a query admitting subMaybe iff requested.
  // The operand's place (a8's ruling on common-subsort, r16: t100 (2)'s (ii), by (i)'s own
  // criterion). The law's operand need not be a pattern of R itself: with D at or below both an
  // argument sort A and R, c(inj{D, A}(K:D), e()) and inj{D, R}(K:D) are both patterns of R, and the
  // equation between them has the law's shape, so it is a sentence that could be declared and (i)'s
  // ground fails. So A takes the operand where some sort is at or below both A and R, the two sorts
  // themselves counted (D = R: R at or below A, the test before the ruling; D = A: A below R).
  // The sorts tried for D are A, R and Lo, every sort with a written supersort (pairLows: a sort below
  // another in the closed relation has one), each tried, so the test reads no Set's order. Each is
  // read by unitPlace at the relation's form (the closure, or a schema query's proved or possible
  // pairs), so the possible-pairs test still holds wherever the proved-pairs one does.
  rule unitFormSorted(_, _, _, .List, _, _) => false
  rule [t100-unit-operand-common-lower]: unitFormSorted(Sy:Map, As:KoreSorts, R:KoreSort, ListItem(U:KItem) Us:List, Rel:KItem, Lo:List)
    => unitTwoPlaces(As, opLow(R, Lo), unitAttrSort(Sy, U), Rel) orBool unitFormSorted(Sy, As, R, Us, Rel, Lo)
  rule unitPlace(A:KoreSort, opLow(R:KoreSort, Lo:List), Rel:KItem) => unitLowFits(A, R, ListItem(A) ListItem(R) Lo, Rel)
  rule unitLowFits(_, _, .List, _) => false
  rule unitLowFits(A:KoreSort, R:KoreSort, ListItem(D:KoreSort) Ds, Rel:KItem)
    => (unitPlace(A, someSort(D), Rel) andBool unitPlace(R, someSort(D), Rel)) orBool unitLowFits(A, R, Ds, Rel)
  rule unitLowFits(A, R, ListItem(_) Ds, Rel) => unitLowFits(A, R, Ds, Rel) [owise]
  rule unitAttrSort(Sy, `kore'App`(_:KoreSymbolId, .KoreSorts, `kore'Patterns`(`kore'App`(E:KoreSymbolId, .KoreSorts, .KorePatterns), .KorePatterns)))
    => unitSortOf(Sy:Map [ E ] orDefault E)
  rule unitAttrSort(_, _) => noSort [owise]
  rule [t100-unit-form-two-places]: unitTwoPlaces(`kore'Sorts`(A:KoreSort, As:KoreSorts), O:MaybeSort, U:MaybeSort, Rel:KItem)
    => (unitPlace(A, O, Rel) andBool unitSomePlace(As, U, Rel))
       orBool (unitPlace(A, U, Rel) andBool unitSomePlace(As, O, Rel))
       orBool unitTwoPlaces(As, O, U, Rel)
  rule unitTwoPlaces(.KoreSorts, _, _, _) => false
  rule unitPlace(A:KoreSort, someSort(S:KoreSort), Rel:Set) => A ==K S orBool subBelow(S, A) in Rel
  rule unitPlace(A:KoreSort, someSort(S:KoreSort), unitQuery(Rel, Ps, false)) => A ==K S orBool subKnown(Rel, Ps, S, A)
  rule unitPlace(A:KoreSort, someSort(S:KoreSort), unitQuery(Rel, _, true)) => A ==K S orBool subMay(Rel, S, A)
  rule unitPlace(_, noSort, _) => true
  rule unitPlace(_, _, _) => false [owise]
  rule unitSomePlace(`kore'Sorts`(A:KoreSort, As:KoreSorts), X:MaybeSort, Rel:KItem) => unitPlace(A, X, Rel) orBool unitSomePlace(As, X, Rel)
  rule unitSomePlace(.KoreSorts, _, _) => false
  // Some argument sort is S or above S. A unit whose sort is not read (noSort: e declared with
  // sort parameters or arguments, or by no symbol sentence) fits, so it decides nothing.
  rule unitArgFits(`kore'Sorts`(A:KoreSort, As:KoreSorts), someSort(S:KoreSort), Rel)
    => A ==K S orBool subBelow(S, A) in Rel orBool unitArgFits(As, someSort(S), Rel)
  rule unitArgFits(.KoreSorts, someSort(_), _) => false
  rule unitArgFits(_, noSort, _) => true
  rule unitSortOf(sym(.KoreSortVars, .KoreSorts, S:KoreSort, _)) => someSort(S)
  rule unitSortOf(_) => noSort [owise]
  // The closed subsort relation of the scope's axioms, as convWith reads it (section 18), written
  // into the attribute map at theoryHeld so that every reader of unitOf, those that run before
  // convCtx (equatedOf, attrMentionedOf) among them, reads one relation. With the closure go its
  // schema items (schemaItems, section 18), so that subAsk reads it up to instances (NAMING3).
  // The written pairs and the supersort map are each read once (cost only: every axiom's attributes
  // are walked by subPairs). a8's merge of NAMING3 and KEEPS5: KEEPS5's theorySubs writes the same
  // relation from the shared pair list (closePairs), so it carries the schema items too.
  // Only attributes are needed here. Exclude claims before consulting a
  // convention (Q65, Q72), just as at theoryHeld after alias expansion.
  rule unitPairs(.List) => .List
  rule unitPairs(ListItem(axiom { _:KoreSortVars } _:KorePattern `kore'Attrs`(As:KoreAppList)) L)
    => subPairsIn(attrList(As)) unitPairs(L)
  rule unitPairs(ListItem(_) L) => unitPairs(L) [owise]
  rule unitContext(At, Ps) => At:Map [ unitSubKey <- closePairs(Ps) ] [ theoryPairsKey <- Ps ]
  rule closePairs(Ps) => unitSubBy(Ps)
  rule unitSubBy(Ps) => unitSubAt(supersOf(Ps, .Map), Ps)
  rule unitSubAt(M, Ps) => subClosure(M, Ps) |Set schemaItems(M, Ps)
  rule unitAttrs(.List) => .List
  rule unitAttrs(ListItem(A:KoreApp) L) => ListItem(A) unitAttrs(L) requires unitForm(A)   // unit{}(E{}()) alone (ATTRFORM-2)
  rule unitAttrs(ListItem(_) L) => unitAttrs(L) [owise]
  rule ticketUnitUndeclared() => "unsupported:unit-undeclared"
  rule ticketUnitShape() => "unsupported:unit-shape"
  rule ticketUnitFn()    => "unsupported:unit-fn"
  rule ticketUnitMatch() => "unsupported:unit-match"

  // ---------------------------------------------------------------- the theory of $MODULE
  //
  // Reached only when the text meets every validity condition (1 to 7); Cm is pass or partial, the
  // verdict on every module's patterns and on the sentence kinds in each module's scope. $MODULE's
  // scope gives the signature and the axioms of the theory read; a $MODULE no module has is
  // partial(unsupported:invalid-start-guard), with its name in <missing>, which the verdict answers refused by
  // kk:t462-requested-module-absent where no construct ticket stands beside it.


  // The overload attributes of the scope's axioms are checked here (ovlArgCheck, beside overloadArgs
  // below, KDOVLARGS): an argument the member set does not read answers its ticket in the verdict,
  // before any reader runs.
  rule <k> read(scope(_, X, C, L), Cm) => judge(readSentences(L, sig(.Map, .Map, .List, C)), Cm &&C ovlArgCheck(L), aliasDefs(L), cellDecls(L)) </k>
       <missing> _ => X </missing>
       <attrs> _ => writtenCensus(withSymOrder(sortAttrs(L, symAttrs(L)), L), L) </attrs>   // the census of the MInt literals the scope's sentences write (MINTCENSUS3, section 16)

  // The axioms of the theory: each written one read through its aliases (section 15), then the
  // expanded ones but the errata ("errata", above; keptAxioms and errataCheck at aliasRead, below).
  // kk:t100-ctor-unit [ruling.kore] (4), as the owner's ruling of 2026-12-01 states it (00dc47dfde):
  // an alias application in a sentence is read as what it denotes, so the sentence compared with an
  // erratum's form is the one its aliases expand to, and a sentence that expands to the form is of
  // it, whether or not it spells it with an alias; otherwise one sentence would leave or stay in the
  // theory by its notation. An axiom whose expansion stops (an alias whose denotation no entry
  // gives, t481's recursive alias) is kept as written with its ticket (axiomRead), and tested as
  // written. Until T100ALIAS the errata were found among the axioms as written, before any alias was
  // expanded (k-rust-a8's ruling of 2026-11-27, which 00dc47dfde supersedes): mutation
  // judge-filter-before-expand.
  // The errata context carries the closed subsort relation of the scope's axioms as written
  // (unitSubKey), which t100 (2)'s shape test reads at erratumMark (above); an alias expands no
  // attribute, so the relation is the expanded axioms' too.
  rule <k> judge(sig(So, Sy, Ax, C), Cm, Ad, Cs)
        => aliasRead(axiomsRead(names(So, Sy), Ad, Ax), C &&C Cm, Ad, errCx(Sy, unitContext(At, unitPairs(theoryIn(Ax))), Cs)) </k>
       <sorts> _ => So </sorts>
       <symbols> _ => Sy </symbols>
       <attrs> At => cellInstPut(At:Map [ cellsKey <- Cs ], Sy, At, Cs) </attrs>   // the cell declarations, for c1Sym's cell test (cellsIn, section 12), and instanceSort's answers at them (cellInstsIn)

  // A $MODULE no module of the text has (MAINMOD, kk:t462-requested-module-absent, settled; k-rust-a8's
  // ruling (a), 2026-11-27, widening refused to a request a valid text cannot answer): refused by
  // that entry. Only where no construct ticket stands beside it (&&C keeps a construct's ticket
  // before unsupported:invalid-start-guard): a construct not read leaves the text's validity unknown, and t462 rules a
  // valid text. Nothing else reaches the verdict as unsupported:invalid-start-guard: the start is read after it.
  rule <k> verdict(partial(T), _) => .K </k>
       <missing> X:Set </missing>
       <answer> _ => refused(requestedModuleAbsent()) </answer>
    requires T ==String ticketUnruled() andBool X =/=K .Set
  rule <k> verdict(partial(T), _) => .K </k>
       <missing> X:Set </missing>
       <answer> _ => unsupported(T) </answer>
    requires notBool (T ==String ticketUnruled() andBool X =/=K .Set)
  // A valid text: its axioms, each one-operand chain read as its operand (oneRead, kk:t691-assoc-chain
  // (1)(e)) and each longer one at a binary head as its chain ((1)(a)-(d), ASSOCSTR), by kind, then
  // the step from the start, read so too.
  // Ax is the theory k-rust-a8's ruling of 2026-12-01 (2) names: the axioms of $MODULE and of its
  // transitive import closure (visit, importsOf, section 1), after the errata (keptAxioms, aliasRead),
  // and no claim (readSentence leaves a claim out of the theory, t692-claim-no-axiom). The census of
  // MInt literals reads more: every sentence of the closure as written, claims and errata included
  // (writtenCensus, MINTCENSUS3), plus the input evaluated, here the start; kore.k has no prove
  // entry, and one would pass the claim under proof where P stands.
  // The start's literals are searched here, first ("the order of the checks", K149): a start holding
  // a literal that checks 0 or 0b would refuse in the text is no valid KORE pattern
  // (kk:t492-raw-non-ascii-literal (4)), and is refused by the entry of the character's class, as a
  // text's literal is (rawClassed). Only a valid text at a module it has reaches this, so the
  // refusal of an invalid text or of an absent module never depends on the start
  // (kk:t463-start-not-valid-pattern (6)). No entry names this refusal in so many words: t492 (4)
  // says such a start is no valid KORE pattern, and t492 (5) speaks of refusing the text.
  // MINTCENSUS2 (REV6-07, REV6-05): which start these read. By here <start> holds the start after
  // alias expansion ([start-read-expanded]), and <written> the start as it was given. Validity is a
  // property of the text given: t492 (4), (5) apply the lexical production to "a KORE pattern text,
  // read alone", and the given text is what was read. Expansion is a reading of a valid pattern
  // (kk:t419-alias-sentence), and an alias whose right side does not use its argument
  // (ignore{}(@X) := a) drops that argument's literal, so a raw character written there would leave
  // no trace in <start>. So the literal search reads <written>. A literal expansion brings in from an
  // alias's right side was written in the text and passed the text's own search (rawChecked).
  // The census reads both: t454 [ruling.kore] (4) and reason (6) count an MInt literal "wherever the
  // literal is written, a start included". The mark is a reading of the literal's notation, not of
  // what the pattern denotes, so a literal written in an argument the alias drops still marks its
  // sort (boot{}(0p16) := go writes 16 at SortMInt{SortW}). <start> keeps the census's reading of the
  // literals expansion brings in from an alias's right side, as the axioms' are read (Ax expanded).
  // MINTCENSUS3 (VMINT-01, -03, -04): the census continues the one read took of every sentence of the
  // scope as written (writtenCensus, section 16), so an axiom's literal an alias drops, an alias's
  // right side, an erratum and a claim count as the start's written literals do.
  rule [t463-start-literals-after-validity]: <k> verdict(pass, _) => rawClassed(rawInPat(nonAsciiChar, W)) </k>
       <written> W:KorePattern </written>
    requires rawInPat(rawChar, W)
  rule <k> verdict(pass, Ax) => theoryHeld(theoryIn(oneReadAll(names(So, Sy), Ax))) </k>   // no claim (theoryIn, READORD3)
       <start> P:KorePattern </start>
       <written> W:KorePattern </written>
       <sorts> So </sorts>
       <symbols> Sy </symbols>
       <attrs> At => At:Map [ mintLitsKey <- mintLitsIn(At, ListItem(W) ListItem(P) Ax, mintLitsAt(At)) ] </attrs>   // PARAM5's census of MInt literals: the scope's sentences as written (read's writtenCensus), the start as written, and the start and axioms as expanded (MINTCENSUS3, section 16)
    requires notBool rawInPat(rawChar, W)
  // Errata select a written form, even the order of an inner pair (t100 (4)(b), c106)
  // or the position of bottom (t446). Finish that selection before sorting anything.
  // The census, claim filter and chain expansion above also need the original notation.
  // A theory is a set of sentences: a sentence stated twice states nothing more, so no answer may
  // depend on the repetition (round 14, R14A-07 and OBS-2: a duplicated rule or equation moved the
  // search's cut). Each axiom is kept at its first place and its later copies are dropped, once
  // canonAxioms has named the sort variables canonically, so a copy that differs only there is one
  // too. Two sentences that differ in an attribute are two sentences, and both stay. Each overload
  // axiom is oriented by its attribute's roles first (ovlOriented, kore-theory.k section 3b; a8's
  // rulings of 2026-12-14, "The overload axiom's orientation is not semantic" and, on review r16
  // pre-ovlorient PRE-OVL-01, that two sentences identical once oriented are one), so the key sees
  // the held orientation and an overload axiom written in both orders is held once. Every sentence
  // normalTheory reads is so oriented and merged, so no answer depends on the repetition, nor on
  // which of its two orders an overload axiom of a reader's form is written in.
  rule <k> theoryHeld(Ax) => theoryRanked(rankOffForm(At, Ax), Ax) </k>
       <attrs> At </attrs>
  rule <k> theoryRanked(false, Ax) => normalTheory(axiomsOnce(ovlOriented(orBare(Sy, canonAxioms(At, Ax)), At, Sy), .Set)) </k>
       <attrs> At </attrs>
       <symbols> Sy </symbols>
  // A rank mark on a rewrite sentence off t02's written form (a8's ruling PRIO-OFF-FORM, 2026-12-15).
  // A rule's number is a convention: kk:t02-step-successors (1) states the priority restriction of
  // a written rewrite axiom \rewrites{S}(L, R) by the number its marks state (kk:t409-priority-not-
  // numeral's forms, owise{}() at 200 by kk:t04-rule-priority-owise), and a8's ruling
  // FORM-BEFORE-IDEM, amended, keys every convention beyond a sentence's plain meaning on its written
  // form. A sentence that by its plain meaning states a rewrite but is not written in t02's form
  // (rwOffForm, below) is, by that meaning, a rewrite with no rank, and no entry states where it
  // stands in the rule ordering: before or after the ranked rules of its sort, and whether it
  // restricts them or they it. Taking the number its marks state would read the convention off a
  // form t02 does not key it on. So the whole text is
  // answered unsupported:priority-off-form, decided once here, where the sentences are collected, before
  // any is read: a ticket gives no value, so no state's answer can be false. At the kind arm
  // (rwOnSpine) the ticket is sound but conservative: under t02 (2) an axiom whose written top is
  // not \rewrites is no rule but a fact, no competitor of the rules, and the step relation is the
  // rules' (a8, "THEORY3 LANDED"). So probe s2 of review r18 theory3 (c11600's two numbered rules
  // each written \and(R, \top), c12723) answered {d(k)} before this guard, and that answer is no
  // T3: where k = m the fact demands a successor of d(k) the rules deny, and no model has it; the
  // ticket withholds a value that reading gives (c12723's end states both readings). Only a sentence with a
  // rank mark is asked, a priority attribute in any form (t409's forms included) or owise{}()
  // (rankOffAt); an equation off t12's form stays a plain axiom (c12709, c12710), since a plain
  // equation needs no ordering. A rewrite off form with no mark is outside the ruling: it is read
  // as before, with the number 50 of a rule with no mark (probe p6 of THEORY3's PRIO-OFF-FORM round:
  // \rewrites(\or(go, go), c(3)) beside go => c(5) at 45 gives {c(5)}), a point left to a8. The
  // controls are c12722 to c12725 and c12880 to c12890; the alternatives, each arm of rwOffForm
  // read as in form, and owise{}() read as no mark, are the mutations priority-off-form-kind-taken,
  // priority-off-form-read-on-spine-only, priority-off-form-dropped-operand-read,
  // priority-off-form-one-operand-run-read, priority-off-form-t02-unit-unread and
  // priority-off-form-owise-mark-unread (MUTATIONS.toml).
  rule <k> theoryRanked(true, _) => .K </k>
       <answer> _ => unsupported(ticketPriorityOffForm()) </answer>
  rule rankOffForm(_, .List) => false
  rule rankOffForm(At, ListItem(axiom { _:KoreSortVars } P:KorePattern `kore'Attrs`(Al:KoreAppList)) L)
    => rankOffAt(hasNamed(attrList(Al), #token("priority", "KoreId")) orBool hasBare(attrList(Al), #token("owise", "KoreId")), At, P)
       orBool rankOffForm(At, L)
  rule rankOffForm(At, ListItem(_) L) => rankOffForm(At, L) [owise]
  rule rankOffAt(true, At, P) => rwOffForm(At, P)
  rule rankOffAt(false, _, _) => false
  // Off t02's form (rwOffForm), two arms:
  //   - the kind: a \rewrites written under a connective at the sentence's top (\and, \or, an
  //     \implies' conclusion, a quantifier's body: \and(R, \top), \or(R, R), \or(R, \bottom), ..),
  //     so that no written rewrite axiom is the sentence (t02 (2), the closure takes the rewrite
  //     axioms by their kind as written; OWEDFIX's writtenKind marks the read form so);
  //   - a side not written in its read form: a written rewrite axiom one of whose sides, as
  //     written, is not the side's read normal form (canonPat, the form every reader of the
  //     sentence reads it in) up to t02's own unit (a8's ruling on blind round 3, B3DV-01).
  // The criterion is the read form, not a list of spellings. t02 keys the rule's number on its
  // written form (kk:t02-step-successors (1): "its left side as written"; FORM-BEFORE-IDEM,
  // amended), and a side is in that form only where the text writes what the side is read as.
  // Every law canonPat applies rewrites a node into another: a unit or zero of \and, \or, \not
  // or \implies (UNITS: \or(go, \bottom), \and(P, \not(\bottom)), \implies(\top, go)), a copy
  // (NORMREAD-IDEM: \or(go, go), alpha-equal binders), a one-operand \and or \or. Each makes the
  // written side differ from its read form at that node, wherever the node stands (under an
  // \implies, an application's argument, a binder), so each, and any law canonPat comes to apply,
  // is off form with no arm of its own. Before, the guard walked a fixed spine (\and, \or, \exists
  // from the side's top) and asked of it the copy and the union's unit alone, so a side written
  // \implies(\top, go), read go through canonImp, passed as in form and its number was taken
  // (blind round 3, B3DV-01: f01, f02, f08, f11). The comparison (rwSame) allows exactly what is
  // no law rewriting a node, only canonPat's presentation of one: the order of an \and's or
  // \or's operands and the grouping of one connective's run (commutativity and associativity
  // place operands; the run keeps every operand, each written once), and the one spelling of a
  // domain value (canonDv: the \dv node at its sort, its literal written as the element it names).
  // Each written \and and \or node of a run must hold two operands or more. Besides those, one
  // \top{S}() written as an operand of the side's top \and run (below a prefix of \exists, the
  // form kompile writes for ?X) is t02's own unit, \and(P, \top)
  // (kk:t02-step-successors [statement], kore.txt:111-135): it is dropped from the written side
  // before the comparison (rwUnitless), in either order, as kompile writes it first or last. Only
  // a \top written so is the unit; an operand read as \top but written otherwise (\not(\bottom))
  // is a law, off form. An \or of distinct operands is in form (a nondeterministic right side,
  // as at kk:c03-nondet's rules). A side whose canonPat stops is off form (a ticket, never a
  // value; none is reached, canonAxiomBy's note).
  rule rwOffForm(At, \rewrites { _:KoreSort } ( L:KorePattern , R:KorePattern )) => rwSideOff(At, L) orBool rwSideOff(At, R)
  rule rwOffForm(_, P:KorePattern) => rwOnSpine(P) [owise]
  rule rwOnSpine(\rewrites { _:KoreSort } ( _:KorePattern , _:KorePattern )) => true
  rule rwOnSpine(\and { _:KoreSort } ( Ps:KorePatterns )) => rwOnSpineAll(Ps)
  rule rwOnSpine(\or { _:KoreSort } ( Ps:KorePatterns )) => rwOnSpineAll(Ps)
  rule rwOnSpine(\implies { _:KoreSort } ( _:KorePattern , Q:KorePattern )) => rwOnSpine(Q)
  rule rwOnSpine(\exists { _:KoreSort } ( _:KoreElemVar , Q:KorePattern )) => rwOnSpine(Q)
  rule rwOnSpine(\forall { _:KoreSort } ( _:KoreElemVar , Q:KorePattern )) => rwOnSpine(Q)
  rule rwOnSpine(_) => false [owise]
  rule rwOnSpineAll(.KorePatterns) => false
  rule rwOnSpineAll(`kore'Patterns`(P:KorePattern, Ps:KorePatterns)) => rwOnSpine(P) orBool rwOnSpineAll(Ps)
  rule rwSideOff(At, W:KorePattern) => notBool rwRead(At, rwUnitless(W), canonPat(At, .Map, W))
  rule rwRead(At, W:KorePattern, expd(Q:KorePattern)) => rwSame(At, W, Q)
  rule rwRead(_, _, _) => false [owise]
  // t02's unit: the first \top{S}() written in the side's top \and run (its operands, through
  // nested \and nodes of two operands or more) is dropped; what is left is the side's written P.
  rule rwUnitless(\and { S:KoreSort } ( Ps:KorePatterns ))
    => rwUnitlessBy(S, conjAll(Ps), rwDropTop(conjAll(Ps)), \and { S } ( Ps ))
    requires rwNary(true, Ps)
  // Under a prefix of \exists, the form kompile writes for a right side that binds ?X
  // (\exists(?Y, \and(R', \top)), as at c9562), the unit is the meet's under the prefix: the
  // binder only names the witness of the right side t02 writes \and(Q, \top).
  rule rwUnitless(\exists { S:KoreSort } ( X:KoreElemVar , P:KorePattern )) => \exists { S } ( X , rwUnitless(P) )
  rule rwUnitless(W:KorePattern) => W [owise]
  rule rwUnitlessBy(_, A:List, B:List, W:KorePattern) => W requires size(A) ==Int size(B)   // no \top written
  rule rwUnitlessBy(_, A:List, ListItem(P:KorePattern), _) => P requires size(A) =/=Int 1   // rwNary: A holds two or more
  rule rwUnitlessBy(S:KoreSort, _, B:List, _) => \and { S } ( toPats(B) ) [owise]
  rule rwDropTop(.List) => .List
  rule rwDropTop(ListItem(\top { _:KoreSort } ( )) L) => L
  rule rwDropTop(ListItem(P) L) => ListItem(P) rwDropTop(L) [owise]
  // W as written against Q, canonPat's read of it: equal up to the order and grouping of one
  // connective's run and a domain value's spelling (above).
  rule rwSame(At, \and { _:KoreSort } ( Ws:KorePatterns ), Q:KorePattern) => rwNary(true, Ws) andThenBool rwMatch(At, conjAll(Ws), conjOf(Q))
  rule rwSame(At, \or { _:KoreSort } ( Ws:KorePatterns ), Q:KorePattern) => rwNary(false, Ws) andThenBool rwMatch(At, disjAll(Ws), disjOf(Q))
  rule rwSame(At, \dv { S:KoreSort } ( L:KoreString ), Q:KorePattern) => canonPat(At, .Map, \dv { S } ( L )) ==K expd(Q)
  rule rwSame(_, W:KoreElemVar, Q:KorePattern) => W ==K Q
  rule rwSame(_, W:KoreSetVar, Q:KorePattern) => W ==K Q
  rule rwSame(At, W:KorePattern, Q:KorePattern)
    => alphaShellOk(alphaShell(W)) andThenBool alphaShell(W) ==K alphaShell(Q) andThenBool rwSameAll(At, subPatterns(W), subPatterns(Q)) [owise]
  rule rwSameAll(_, .List, .List) => true
  rule rwSameAll(At, ListItem(W:KorePattern) Ws, ListItem(Q:KorePattern) Qs) => rwSame(At, W, Q) andThenBool rwSameAll(At, Ws, Qs)
  rule rwSameAll(_, _, _) => false [owise]
  rule rwNary(B:Bool, Ps:KorePatterns) => size(patList(Ps)) >=Int 2 andBool rwNaryAll(B, Ps)
  rule rwNaryAll(_, .KorePatterns) => true
  rule rwNaryAll(B:Bool, `kore'Patterns`(P:KorePattern, Ps:KorePatterns)) => rwNaryIn(B, P) andBool rwNaryAll(B, Ps)
  rule rwNaryIn(true, \and { _:KoreSort } ( Ps:KorePatterns )) => rwNary(true, Ps)
  rule rwNaryIn(false, \or { _:KoreSort } ( Ps:KorePatterns )) => rwNary(false, Ps)
  rule rwNaryIn(_, _) => true [owise]
  // A run's written operands and its read operands, one to one: each written operand takes a read
  // operand it is the same as, and none is left on either side. A written operand the read form
  // dropped (a copy, a unit) finds none.
  rule rwMatch(_, .List, Lq:List) => Lq ==K .List
  rule rwMatch(At, ListItem(W:KorePattern) Lw, Lq:List) => rwMatchBy(At, Lw, Lq, rwTake(At, W, Lq, .List))
  rule rwMatch(_, _, _) => false [owise]
  rule rwMatchBy(At, Lw:List, _, rwLeft(L)) => rwMatch(At, Lw, L)
  rule rwMatchBy(_, _, _, rwUnmatched) => false
  rule rwTake(_, _, .List, _) => rwUnmatched
  rule rwTake(At, W:KorePattern, ListItem(Q:KorePattern) L, Acc:List) => rwLeft(Acc L) requires rwSame(At, W, Q)
  rule rwTake(At, W:KorePattern, ListItem(Q) L, Acc:List) => rwTake(At, W, L, Acc ListItem(Q)) [owise]
  // Two axioms are one sentence where they differ only in the names of their variables: an
  // injective renaming of a sentence's variables, bound and free alike, gives a sentence with the
  // same models (its free variables are read universally, its binders bind the renamed names). The
  // comparison reads each axiom with its element and set variables named by their first occurrence
  // (axRename), each distinct variable, its name and sort, to a distinct name; the axiom kept is the
  // first as written.
  // canonPat has ordered each conjunction's and disjunction's operands by a key that reads the
  // names, so two renamings of one axiom may hold two operands that differ only in their names in
  // two orders, and name them differently. The key therefore orders the operands of each
  // conjunction and disjunction again by the names just given (axResort, opsSort's order) and names
  // them again, until the order no longer moves (at most four rounds). The first names are taken from an implication's
  // conclusion before its premise (axVars), so an equation's variables are named by their place in
  // its left side whatever order its premise's conjuncts were written or sorted in. Two axioms meet
  // only where one is the other with its variables renamed one to one and the operands of an \and
  // or \or of two or more operands reordered, and where that leaves the axiom's read kind unchanged
  // (a8, 2026-12-14; where the two conflict, the read kind governs, a8 on review r15 pre-bound4,
  // PB4-01). Every other part is kept: the connectives' arities (a one-operand \and, which makes a
  // written fact no rule or ranked equation, writtenKind), the attributes (priority, owise,
  // simplification), and the order of the one conjunction read positionally, a rewrite's right
  // side's (below). The grouping of one connective's operands at one sort is not kept: a chain's
  // operands are sorted together across its nodes, and a node that is itself an operand of its
  // chain is walked into the chain once it sorts last, so across rounds the key regroups by
  // associativity of one connective at one sort, which a8 accepts (DECISIONS.md, 2026-12-14).
  // Unwrapping a one-operand \and would key a wrapped fact as the ranked equation
  // it wraps, and drop the equation's priority restriction (review r15 pre-bound3, PB3-01; controls
  // c9468 to c9471, the fact and the ranked equation in both orders, and MUTATIONS
  // axiom-key-unwraps-singleton; PB3-02's c9472 to c9477, a fact against an owise equation's value
  // and a wrapped rule, in both orders).
  rule axiomsOnce(.List, _) => .List
  rule axiomsOnce(ListItem(X) L, Seen) => axiomsOnceBy(X, axAlpha(X), L, Seen)
  rule axiomsOnceBy(_, K, L, Seen) => axiomsOnce(L, Seen) requires K in Seen
  rule axiomsOnceBy(X, K, L, Seen) => ListItem(X) axiomsOnce(L, Seen SetItem(K)) [owise]
  rule axAlpha(axiom { Vs:KoreSortVars } P:KorePattern As:KoreAttrs)
    => axiom { Vs } axKey(axRename(P), 4) As
  rule axAlpha(X) => X [owise]
  rule axRename(P) => axRen(axIdx(axVars(P, .List), 0, .Map), P)
  rule axKey(P, N) => P requires N <=Int 0
  rule axKey(P, N) => axKeyBy(axResort(P), P, N) [owise]
  rule axKeyBy(Q, P, _) => P requires Q ==K P
  rule axKeyBy(Q, _, N) => axKey(axRename(Q), N -Int 1) [owise]
  // A conjunction's or disjunction's operands are re-sorted, and every connective keeps its arity
  // (a one-operand \and stays one, which writtenKind keeps so that a wrapped fact is no rule or
  // ranked equation). canonPat writes a conjunction or disjunction of several operands as a chain
  // of two-operand nodes nested in the second operand (canonFold); the operands of such a chain
  // (its nodes' first operands and the last node's second, axLeaves) are sorted together and
  // written back as a chain of two-operand nodes. A node of another arity sorts its own operands
  // (two or more; one is kept as it is), at a priority of its own between the chain's and the
  // general rebuild's, so the two fallbacks never overlap. opsSort is stable and drops or merges no
  // operand. Every chain of canonAxioms' output but one is canonPat's writing of one conjunction or
  // disjunction, whose operands the readers read in any order. The one is a rewrite's right side,
  // written by canonResult: its operands keep their written order and are each re-sorted inside
  // (axResult; PB4-01, controls c9480 to c9483). Since ENSFORM (a8, 2026-12-15) its top \and is
  // read in either order too (ensSplit, kore-theory.k rules [t05-ensures-split] and
  // [ensures-split-term-second]: \and(Q, E) and \and(E, Q), E of the ensures form and Q no
  // predicate, are one rule with an ensures), so keeping the written order changes no reading;
  // sorting it there is the equivalent row axiom-key-sorts-rewrite-result (MUTATIONS.toml). No
  // other conjunction is read by position: a rule's left side is read by its operands' kinds in
  // either order (lhsTerm, lhsReq), an equation's premise and a fact's \and(\equals(A, B), \top)
  // likewise (andTop), and the ensures is split only from a rewrite's right side (ensSplit's callers
  // stepRule, totalResult, ensGate and allFormed all read side(R) or topless(R) of a \rewrites).
  rule axResort(\rewrites { S:KoreSort } ( L:KorePattern , R:KorePattern )) => \rewrites { S } ( axResort(L) , axResult(R) )
  rule axResult(\and { S:KoreSort } ( Ps:KorePatterns )) => \and { S } ( toPats(axResortAll(patList(Ps))) )
  rule axResult(P:KorePattern) => axResort(P) [owise]
  rule axResort(\and { S:KoreSort } ( `kore'Patterns`(P:KorePattern, `kore'Patterns`(Q:KorePattern, .KorePatterns)) ))
    => axSpine(true, S, axSorted(axResortAll(ListItem(P) axLeaves(true, S, Q))))
  rule axResort(\or { S:KoreSort } ( `kore'Patterns`(P:KorePattern, `kore'Patterns`(Q:KorePattern, .KorePatterns)) ))
    => axSpine(false, S, axSorted(axResortAll(ListItem(P) axLeaves(false, S, Q))))
  rule axResort(\and { S:KoreSort } ( Ps:KorePatterns )) => \and { S } ( toPats(axSorted(axResortAll(patList(Ps)))) ) [priority(100)]
  rule axResort(\or { S:KoreSort } ( Ps:KorePatterns )) => \or { S } ( toPats(axSorted(axResortAll(patList(Ps)))) ) [priority(100)]
  rule axLeaves(true, S:KoreSort, \and { S } ( `kore'Patterns`(P:KorePattern, `kore'Patterns`(Q:KorePattern, .KorePatterns)) ))
    => ListItem(P) axLeaves(true, S, Q)
  rule axLeaves(false, S:KoreSort, \or { S } ( `kore'Patterns`(P:KorePattern, `kore'Patterns`(Q:KorePattern, .KorePatterns)) ))
    => ListItem(P) axLeaves(false, S, Q)
  rule axLeaves(_, _, P:KorePattern) => ListItem(P) [owise]
  rule axSpine(true, S:KoreSort, ListItem(P:KorePattern) ListItem(Q:KorePattern) L)
    => \and { S } ( `kore'Patterns`(P, `kore'Patterns`(axSpine(true, S, ListItem(Q) L), .KorePatterns)) )
  rule axSpine(false, S:KoreSort, ListItem(P:KorePattern) ListItem(Q:KorePattern) L)
    => \or { S } ( `kore'Patterns`(P, `kore'Patterns`(axSpine(false, S, ListItem(Q) L), .KorePatterns)) )
  rule axSpine(_, _, ListItem(P:KorePattern)) => P
  rule axSpine(_, S:KoreSort, _) => \bottom { S } ( ) [owise]   // not reached: a chain has two or more operands
  rule axSorted(L) => axSortedBy(opsSort(noKey, L), L) requires size(L) >=Int 2
  rule axSorted(L) => L [owise]
  rule axSortedBy(opsOk(L), M) => L requires size(L) ==Int size(M)
  rule axSortedBy(_, M) => M [owise]
  rule axResort(P:KorePattern) => axRebuilt(rebuild(P, .Map, expl(axResortAll(subPatterns(P)))), P) [owise]
  rule axResortAll(.List) => .List
  rule axResortAll(ListItem(P:KorePattern) Ps) => ListItem(axResort(P)) axResortAll(Ps)
  rule axResortAll(ListItem(_) Ps) => axResortAll(Ps) [owise]
  // The variables in order of occurrence, each binder before its body, an implication's
  // conclusion before its premise.
  rule axVars(\implies { _:KoreSort } ( P:KorePattern , Q:KorePattern ), L) => axVars(P, axVars(Q, L))
  rule axVars(`kore'ElemVar`(X:KoreId, S:KoreSort), L) => L ListItem(`kore'ElemVar`(X, S))
  rule axVars(`kore'SetVar`(X:KoreSetVarId, S:KoreSort), L) => L ListItem(`kore'SetVar`(X, S))
  rule axVars(\exists { _:KoreSort } ( V:KoreElemVar , P:KorePattern ), L) => axVars(P, L ListItem(V))
  rule axVars(\forall { _:KoreSort } ( V:KoreElemVar , P:KorePattern ), L) => axVars(P, L ListItem(V))
  rule axVars(\mu { } ( V:KoreSetVar , P:KorePattern ), L) => axVars(P, L ListItem(V))
  rule axVars(\nu { } ( V:KoreSetVar , P:KorePattern ), L) => axVars(P, L ListItem(V))
  rule axVars(P:KorePattern, L) => axVarsAll(subPatterns(P), L) [owise]
  rule axVarsAll(.List, L) => L
  rule axVarsAll(ListItem(P:KorePattern) Ps, L) => axVarsAll(Ps, axVars(P, L))
  rule axVarsAll(ListItem(_) Ps, L) => axVarsAll(Ps, L) [owise]
  rule axIdx(.List, _, M) => M
  rule axIdx(ListItem(V) Vs, N, M) => axIdx(Vs, N, M) requires V in_keys(M)
  rule axIdx(ListItem(V) Vs, N, M) => axIdx(Vs, N +Int 1, M [ V <- N ]) [owise]
  rule axName(M, V) => Int2String(intOr(M [ V ] orDefault -1, -1))
  rule axRen(M, `kore'ElemVar`(X:KoreId, S:KoreSort)) => `kore'ElemVar`(koreIdOf("V" +String axName(M, `kore'ElemVar`(X, S))), S)
  rule axRen(M, `kore'SetVar`(X:KoreSetVarId, S:KoreSort)) => `kore'SetVar`(setVarIdOf("@V" +String axName(M, `kore'SetVar`(X, S))), S)
  rule axRen(M, \exists { T:KoreSort } ( `kore'ElemVar`(X:KoreId, S:KoreSort) , P:KorePattern ))
    => \exists { T } ( `kore'ElemVar`(koreIdOf("V" +String axName(M, `kore'ElemVar`(X, S))), S) , axRen(M, P) )
  rule axRen(M, \forall { T:KoreSort } ( `kore'ElemVar`(X:KoreId, S:KoreSort) , P:KorePattern ))
    => \forall { T } ( `kore'ElemVar`(koreIdOf("V" +String axName(M, `kore'ElemVar`(X, S))), S) , axRen(M, P) )
  rule axRen(M, \mu { } ( `kore'SetVar`(X:KoreSetVarId, S:KoreSort) , P:KorePattern ))
    => \mu { } ( `kore'SetVar`(setVarIdOf("@V" +String axName(M, `kore'SetVar`(X, S))), S) , axRen(M, P) )
  rule axRen(M, \nu { } ( `kore'SetVar`(X:KoreSetVarId, S:KoreSort) , P:KorePattern ))
    => \nu { } ( `kore'SetVar`(setVarIdOf("@V" +String axName(M, `kore'SetVar`(X, S))), S) , axRen(M, P) )
  rule axRen(M, P:KorePattern) => axRebuilt(rebuild(P, .Map, expl(axRenAll(M, subPatterns(P)))), P) [owise]
  rule axRenAll(_, .List) => .List
  rule axRenAll(M, ListItem(P:KorePattern) Ps) => ListItem(axRen(M, P)) axRenAll(M, Ps)
  rule axRenAll(M, ListItem(_) Ps) => axRenAll(M, Ps) [owise]
  rule axRebuilt(expd(Q:KorePattern), _) => Q
  rule axRebuilt(_, P:KorePattern) => P [owise]
  rule <k> normalTheory(Ax) => stepFrom </k>
       <sorts> So </sorts>
       <rules> _ => finiteRules(rulesOf(At, Ax), So, At) </rules>
       <stated> _ => statedOf(At, Ax) </stated>
       <symbols> Sy </symbols>
       <attrs> At => theoryAttrs(statedOf(At, Ax), rulesOf(At, Ax), At, Sy) </attrs>
  // KEEPS5 (R7B-01, c7860). t399 (4) reads a subsort attribute on any axiom of the
  // theory. Collect the pairs once after theoryIn has removed claims (Q72), before
  // section 3b reads either inverse. A rewrite contributes its attributes even though
  // its body is no stated sentence. Keep subPairsKey for convWith alone, since its
  // presence tells injPairWritten and ovlNjComplete that the facts hold the conventions.
  rule theoryAttrs(St, Hs, At, Sy) => theoryCands(St, Hs, theorySubs(At, subPairs(St Hs)), Sy)
  rule theorySubs(At, Ps) => At:Map [ theoryPairsKey <- Ps ] [ unitSubKey <- closePairs(Ps) ] [ convLowsKey <- pairLows(Ps, .Set) ]
  rule theoryPairs(At) => listOr(At:Map [ theoryPairsKey ] orDefault .List, .List)
  rule theoryClosure(At) => setOr(At:Map [ unitSubKey ] orDefault .Set, .Set)
  rule theoryCands(St, Hs, At, Sy) => At:Map [ dvNamedKey <- dvNamedOf(St, At, Sy) ] [ gr2Key <- gr2Cands(St, Hs, At, Sy) ]

  // The attributes of each symbol in scope, by name, a List of KoreApp: the step reads function,
  // hook, constructor and functional there. Each sort's are beside them (sortAttrs, section 9).
  rule symAttrs(.List) => .Map
  // Each name's List is written with its attribute facts beside it (putAttrs, "attributes by name").
  rule symAttrs(ListItem(symbol `kore'Head`(F:KoreSymbolId, _:KoreSortVars) ( _:KoreSorts ) : _:KoreSort `kore'Attrs`(Al:KoreAppList)) L)
    => putAttrs(symAttrs(L), F, attrList(Al))
  rule symAttrs(ListItem(hooked-symbol `kore'Head`(F:KoreSymbolId, _:KoreSortVars) ( _:KoreSorts ) : _:KoreSort `kore'Attrs`(Al:KoreAppList)) L)
    => putAttrs(symAttrs(L), F, attrList(Al))
  rule symAttrs(ListItem(_) L) => symAttrs(L) [owise]

  // The symbols in scope in the text's order (KEYSORDER2). The symbol map (<symbols>, readSentences)
  // is a Map, and the order of its keys_list is the open point kk:t451-collection-member-order
  // leaves unevaluated at two keys or more, so no fold may visit a Map's keys through it. The order a
  // fold visits the symbols in is taken from the text instead: the scope's sentence List, the
  // declaration order of its symbol, hooked-symbol and alias sentences, each name once at its first
  // declaration. These are the names readSentences keys the symbol map by, so the List holds every
  // key of <symbols>, each once, and nothing else. It is kept in the attribute map under
  // symOrderKey, a key no KORE name is (as cellsKey and mintLitsKey), so every Facts and Ctx that
  // holds the attributes holds it, and no Facts gains an argument. A fold whose result is the same
  // for every visit order (an orBool, a |Set union, an update of each key's own entry) reads it
  // through symIds. A fold whose result could depend on the order is made not to (KEYSORDER5: a
  // count of the sortInjection{}() symbols, injSymIn), and visits it too: no
  // fold of kore.k's own reads keys_list; only the text's own applications of MAP.keys_list and
  // RANGEMAP.keys_list are read as hooks (sections 12, 12b).
  rule withSymOrder(At, L) => At:Map [ symOrderKey <- symIdsOf(L, .Set) ] [ attrOrderKey <- attrIdsOf(L, .Set) ]
  rule symIdsOf(.List, _) => .List
  rule symIdsOf(ListItem(symbol `kore'Head`(F:KoreSymbolId, _:KoreSortVars) ( _:KoreSorts ) : _:KoreSort _:KoreAttrs) L, Sn)
    => symIdsNew(F in Sn, F, L, Sn)
  rule symIdsOf(ListItem(hooked-symbol `kore'Head`(F:KoreSymbolId, _:KoreSortVars) ( _:KoreSorts ) : _:KoreSort _:KoreAttrs) L, Sn)
    => symIdsNew(F in Sn, F, L, Sn)
  rule symIdsOf(ListItem(alias `kore'Head`(F:KoreSymbolId, _:KoreSortVars) ( _:KoreSorts ) : _:KoreSort where _:KoreApp := _:KorePattern _:KoreAttrs) L, Sn)
    => symIdsNew(F in Sn, F, L, Sn)
  rule symIdsOf(ListItem(_) L, Sn) => symIdsOf(L, Sn) [owise]
  rule symIdsNew(false, F:KoreSymbolId, L, Sn) => ListItem(F) symIdsOf(L, Sn |Set SetItem(F))
  rule symIdsNew(true, _, L, Sn) => symIdsOf(L, Sn)
  rule symIds(At) => listOr(At:Map [ symOrderKey ] orDefault .List, .List)   // .List at no entry, and at an entry of no List (CASTSA; no text reaches it: the writer invariant beside idxIn)
  // The same for the names the attribute map itself is keyed by (KEYSORDER3): sortAttrs and
  // symAttrs key it by the name of every sort, hooked-sort, symbol and hooked-symbol sentence of the
  // scope (putAttrs writes the name's entry whatever its attributes), so attrIdsOf lists those
  // names in the text's order, each once at its first declaration: every name key of At, each
  // once. The map's other keys (attrIdx, cellsKey, mintLitsKey, symOrderKey, attrOrderKey) are no
  // KORE name, and every fold that read keys_list(At) skips them, so it reads the same through
  // attrIds. Kept under attrOrderKey, as symOrderKey.
  rule attrIdsOf(.List, _) => .List
  rule attrIdsOf(ListItem(sort N:KoreId { _:KoreSortVars } _:KoreAttrs) L, Sn) => attrIdsNew(N in Sn, N, L, Sn)
  rule attrIdsOf(ListItem(hooked-sort N:KoreId { _:KoreSortVars } _:KoreAttrs) L, Sn) => attrIdsNew(N in Sn, N, L, Sn)
  rule attrIdsOf(ListItem(symbol `kore'Head`(F:KoreSymbolId, _:KoreSortVars) ( _:KoreSorts ) : _:KoreSort _:KoreAttrs) L, Sn)
    => attrIdsNew(F in Sn, F, L, Sn)
  rule attrIdsOf(ListItem(hooked-symbol `kore'Head`(F:KoreSymbolId, _:KoreSortVars) ( _:KoreSorts ) : _:KoreSort _:KoreAttrs) L, Sn)
    => attrIdsNew(F in Sn, F, L, Sn)
  rule attrIdsOf(ListItem(_) L, Sn) => attrIdsOf(L, Sn) [owise]
  rule attrIdsNew(false, F:KoreSymbolId, L, Sn) => ListItem(F) attrIdsOf(L, Sn |Set SetItem(F))
  rule attrIdsNew(true, _, L, Sn) => attrIdsOf(L, Sn)
  rule attrIds(At) => listOr(At:Map [ attrOrderKey ] orDefault .List, .List)   // as symIds (CASTSA)
  // keysAmong(Ns, M): the members of Ns that are keys of M, in Ns's order. A map keyed by symbols
  // in scope (the equations' heads, eqsOf; a valid text applies only symbols and aliases it
  // declares) is visited as keysAmong(symIds(At), M): every key of M once, and nothing else.
  rule keysAmong(.List, _) => .List
  rule keysAmong(ListItem(K) L, M:Map) => ListItem(K) keysAmong(L, M) requires K in_keys(M)
  rule keysAmong(ListItem(_) L, M:Map) => keysAmong(L, M) [owise]

  // ================================================================ 14. readings: the hypotheses an end is taken under (DD-S1)
  //
  // The fourth input, $READINGS, is a set of named hypotheses, each kk:<entry>#<reading>: the
  // reading named of the entry's open point is assumed. It is written as a KORE pattern,
  // readings{}("kk:..", ..), one string literal per hypothesis, so the KorePattern parser reads it,
  // and it sits in the cell <readings>, which no rule rewrites: the final configuration carries the
  // hypotheses its end was taken under. readings{}() is the empty set, the strict run.
  // A hypothesis fixes its point's parameter (section 8) before the step begins (prepared): the
  // guards that fork where a parameter is not yet fixed take that reading instead, so a fixed
  // parameter never forks, and a parameter no hypothesis fixes forks as before. With no hypothesis
  // the readings start empty, as before $READINGS, and every answer is the one the strict run gives.
  // kore.k never holds which reading is a default (NORTH-STAR): it computes what the written text
  // gives under the readings it is handed. The exception is KDEFAULTS (k-rust-a8's ruling (A),
  // 2026-11-27: a run with no hypotheses is the decision): at the decided points below every run
  // takes the registry's decided default, each choice one rule (labelled where native/DEFAULTS.toml
  // cites it; section 3's t464 and t493 rules are unlabelled):
  //   kk:t202-int-pow-negative and kk:t208-int-powmod-negative (H2, "the decided defaults at
  //   INT.pow and INT.powmod");
  //   kk:t410-two-priority-attributes and kk:t424-rewrite-owise-beside-another-priority
  //   (section 2, ruleNum);
  //   kk:t03-applied-rule-blocks (section 8, blocksDefault) and
  //   kk:t425-eq-owise-beside-another-priority (eqNumber, eqDecidedNum);
  //   kk:t464-total-attribute-alone, kk:t493-injective-attribute-alone and
  //   kk:t396-ctor-attribute-alone (section 3, "the decided defaults", one rule per choice), where
  //   kore.k reads only the default's hypothesis;
  //   kk:t397-functional-attribute-alone (section 3, "the decided defaults": oneValueWhy's rule
  //   t397-functional-attribute-meaning), whose default has no hypothesis kore.k reads;
  //   kk:t481-recursive-alias (section 15, rule t481-undefined: a recursive alias applied is
  //   refused naming the entry);
  //   kk:t764-array-sort (section 4, rule t764-rest-pair-open: rest at its pair), whose default has
  //   no hypothesis kore.k reads.
  // Slice 1 reads kk:t03-applied-rule-blocks's two readings, which fix pBlocks:
  // applied-blocks true, undefined-rhs-does-not-block false (section 8). A hypothesis is compared
  // with these by whole-value String equality; nothing reads inside it. Since KDEFAULTS (k-rust-a8's
  // ruling (A), 2026-11-27) the strict run takes t03's decided default, applied-blocks
  // (blocksDefault), where it forked before; the hypothesis applied-blocks assumes what it already
  // computes, and undefined-rhs-does-not-block still gives that reading's end.
  // An input kore.k does not read is never ignored: before the text is read (start), the run is
  // refused by a ticket, and no step runs.
  //   unsupported:readings-unread: a hypothesis whose text, its escapes decoded (attrText, COLLWRITE4 below),
  //     is not one of the readings read here (another entry, a reading of no entry), or a $READINGS
  //     of another form; an escaped spelling of a reading read here is that reading;
  //   unsupported:readings-inadmissible: two readings of one open point (at most one per point).
  // native/tools/expect.ts writes $READINGS from native/READINGS.toml and refuses both before any
  // run, so no document of the flow reaches these two tickets (README.md, "The interface", (b)).
  rule ticketReadingsUnread()       => "unsupported:readings-unread"
  rule ticketReadingsInadmissible() => "unsupported:readings-inadmissible"

  // The hypotheses read, whole.
  rule hypAppliedBlocks() => "kk:t03-applied-rule-blocks#applied-blocks"
  rule hypRhsNoBlock()    => "kk:t03-applied-rule-blocks#undefined-rhs-does-not-block"
  // KDEFAULTS (k-rust-a8's ruling, 2026-11-27): the decided defaults kore.k computes (section 3),
  // each read as a hypothesis that assumes what the strict run already computes. It fixes its
  // point's parameter (pTotalAttr, pInjectiveAttr, pCtorAttr), which no fork reads. The
  // alternatives (states-nothing; attribute-only, injectivity-axiom, unique-output;
  // stated-laws-only, no-confusion) are no hypotheses read here. t493's default is
  // injectivity-unless-equated since KCore's rel44b (k-rust-a8, 2026-11-29); unique-output, its
  // default before, is no longer read. t396's is constructors-unless-equated since KCore's rel53;
  // constructors-for-sort, its default before, is no longer read.
  rule hypTotalAtLeastOne() => "kk:t464-total-attribute-alone#at-least-one"
  rule hypInjUnlessEquated() => "kk:t493-injective-attribute-alone#injectivity-unless-equated"
  rule hypCtorsUnlessEquated() => "kk:t396-ctor-attribute-alone#constructors-unless-equated"
  // KDT843 (KCore's ruling of 2026-12-05): kk:t843-float-root-inexact's two readings, which fix
  // pRootInexact. nearest-even, the registry's decided default (float-root-inexact-rounding), assumes
  // what a run with no hypothesis computes; unnamed-or-none leaves an inexact root a residual of
  // unknown definedness, as t522's some-or-none read alone gave before (nearBy, section 9).
  rule hypRootNearest() => "kk:t843-float-root-inexact#nearest-even"
  rule hypRootNone()    => "kk:t843-float-root-inexact#unnamed-or-none"
  rule hypRead(T) => T ==String hypAppliedBlocks() orBool T ==String hypRhsNoBlock()
                     orBool T ==String hypTotalAtLeastOne() orBool T ==String hypInjUnlessEquated()
                     orBool T ==String hypCtorsUnlessEquated()
                     orBool T ==String hypRootNearest() orBool T ==String hypRootNone()
  // The parameter a hypothesis read fixes, and its reading.
  rule hypParam(T) => pBlocks requires T ==String hypAppliedBlocks()
  rule hypParam(T) => pBlocks requires T ==String hypRhsNoBlock()
  rule hypReading(T) => true requires T ==String hypAppliedBlocks()
  rule hypReading(T) => false requires T ==String hypRhsNoBlock()
  rule hypParam(T) => pTotalAttr requires T ==String hypTotalAtLeastOne()
  rule hypParam(T) => pInjectiveAttr requires T ==String hypInjUnlessEquated()
  rule hypReading(T) => T requires T ==String hypTotalAtLeastOne()
  rule hypReading(T) => T requires T ==String hypInjUnlessEquated()
  rule hypParam(T) => pCtorAttr requires T ==String hypCtorsUnlessEquated()
  rule hypReading(T) => T requires T ==String hypCtorsUnlessEquated()
  rule hypParam(T) => pRootInexact requires T ==String hypRootNearest()
  rule hypParam(T) => pRootInexact requires T ==String hypRootNone()
  rule hypReading(T) => T requires T ==String hypRootNearest()
  rule hypReading(T) => T requires T ==String hypRootNone()

  // The check, before the text is read: rdPass, or the ticket that refuses the input. An unread
  // hypothesis is told first, so that a clash is only looked for among readings read; either is
  // decided over the whole list, whatever its order.
  rule readingsCheck(`kore'App`(F:KoreSymbolId, .KoreSorts, Ps:KorePatterns)) => hypsCheck(hypsUnread(patList(Ps)), patList(Ps))
    requires F ==K #token("readings", "KoreId")
  rule readingsCheck(_) => rdStop(ticketReadingsUnread()) [owise]
  rule hypsCheck(true, _) => rdStop(ticketReadingsUnread())
  rule hypsCheck(false, L) => #if hypsClash(L, .Map) #then rdStop(ticketReadingsInadmissible()) #else rdPass #fi
  rule hypsUnread(.List) => false
  // COLLWRITE4 (the decoder audit beside R7B-05): a hypothesis is a KORE string literal, whose escapes
  // write characters (kore-syntax.md:31-77), so each reader below compares its decoded text
  // (attrText), never its spelling: two spellings of one hypothesis are one hypothesis.
  rule hypsUnread(ListItem(S:KoreString) L) => notBool hypRead(attrText(S)) orBool hypsUnread(L)
  rule hypsUnread(ListItem(_) _) => true [owise]
  // Over readings read only (hypsCheck): a second reading of a parameter already fixed otherwise.
  rule hypsClash(.List, _) => false
  rule hypsClash(ListItem(S:KoreString) L, Sg) => hypClashAt(attrText(S), L, Sg)
  rule hypClashAt(T, _, Sg) => true
    requires hypParam(T) in_keys(Sg) andBool (Sg[hypParam(T)] orDefault 0) =/=K hypReading(T)
  rule hypClashAt(T, L, Sg) => hypsClash(L, Sg:Map [ hypParam(T) <- hypReading(T) ]) [owise]

  rule <k> start(_:KoreDefinition, _:KorePattern, _:KoreId) => rdStopped(readingsCheck(H)) </k>
       <readings> H:KorePattern </readings>
    requires readingsCheck(H) =/=K rdPass
  rule <k> rdStopped(rdStop(T)) => .K </k>
       <answer> _ => unsupported(T) </answer>

  // The readings the step begins with (prepared), from hypotheses that passed the check: each
  // fixes its parameter (withParam, section 8).
  rule readingsMap(`kore'App`(_:KoreSymbolId, .KoreSorts, Ps:KorePatterns)) => hypsMap(patList(Ps), .Map)
  rule hypsMap(.List, Sg) => Sg
  rule hypsMap(ListItem(S:KoreString) L, Sg) => hypsMap(L, withParam(Sg, hypParam(attrText(S)), hypReading(attrText(S))))

  // ================================================================ 15. aliases, read by their meaning (KK-ALIAS; its section 12 on its own branch)
  //
  // k-rust-a8's ruling (KK-ALIAS): kore.k reads an alias application by its KORE meaning, the
  // alias's right side with the arguments in place of the parameters, and an alias that no run
  // reaches does not bear. The meaning is kk:t224-all-path-alias reason (2): an alias sentence
  // defines the alias's application by := as its pattern, whose only free variables are the
  // declared ones (kore-syntax.md:270-271, 310-314), so an application denotes that pattern with
  // the arguments in place of the left side's variables; and kk:t480-alias-sort-instance: an
  // application g{S1, ..., Sk}(phi1, ..., phin) of g{V1, ..., Vk} denotes the right side at the
  // instance where each Vi is Si (every sort P writes, its variables' and binders' sorts included,
  // replaced at once as in "sort parameters" above), with each free occurrence of each Xi replaced
  // by phii. The arguments are not instantiated: a sort variable of the axiom stays free even
  // where it has a parameter's name (as there).
  //
  // Two kinds of failure (k-rust-a8's ruling, KK-ALIAS-2):
  //   Validity, eager: a fault anywhere refuses the whole text, in validity order, read or not
  //     (checkModules: an alias's right side counts for kk:t417, kk:t412 and kk:t419 whether or not
  //     it is applied). Where a sort in the right side is not read (\mu, \nu, a string, sugar but a
  //     chain at a head declared binary, kk:t691-assoc-chain (1)(a)-(e), ASSOCSTR), 4c
  //     (kk:t419) is not decided and the text may be invalid: unsupported:alias-rhs-sort-undecided, whether
  //     or not the alias is applied (aliasBodiesCheck); but a right side that is a string literal
  //     alone (kk:t751 (5)) is refused naming t751 where the alias is in $MODULE's scope (either
  //     way 4c goes, no theory: [t751-alias-literal-in-scope], aliasLiterals), and elsewhere answers
  //     the literal's ticket, unsupported:string (aliasBody; e5's dd24cf4fdb: one construct, one
  //     ticket). An alias sentence alone adds nothing else
  //     to the verdict (readSentence); an alias applied is checked as a symbol is (declSort).
  //   kore.k's expansion limit, lazy: met only in the axioms a run reads and in the start (since
  //     SMALLI3 a binder of the right side whose name is free in an argument is renamed,
  //     [t480-binder-renamed]; before, it answered unsupported:alias-capture, a limit of the same class).
  //     unsupported:alias          an alias of another arity than two at the head of \left-assoc
  //                                or \right-assoc (kk:t691-assoc-chain (3)(a), unstated), sugar
  //                                no reader here expands (ticketAlias, section 10); not an alias
  //                                declared binary: one operand stands for the operand and applies
  //                                no alias ((1)(e)), and two or more for the chain of the alias's
  //                                applications, which is expanded ((1)(a)-(d), ALIAS; sugarStop).
  //     Where. Every axiom of $MODULE's scope is expanded (axiomsRead, before the axioms are
  //     classified, so that an axiom written through an alias is classified by its meaning), and
  //     the start (startExp, before stepFrom reads it). An axiom whose expansion stops has no known
  //     meaning, so it is shown unread only by what it writes: a rewrite axiom written
  //     \rewrites{S'}(..), S' with no sort variable, is a rule at S' (kk:t02-step-successors (2)),
  //     and where S' is not the start's sort it is no rule and no competitor of the run; it is left
  //     out and its ticket does not bear (lazyRead). Any other stopped axiom bears: one whose head
  //     is an alias may be a rule at the start's sort, and a stated axiom may be an equation or a
  //     fact the run reads (an over-approximation: an unsupported answer, never a wrong end). The
  //     start bears always. The lazy class holds only axioms stopped by an expansion ticket
  //     (the sugar head; CAPTURE too before SMALLI3); an axiom stopped by a validity ticket (4C, decided in
  //     checkModules before any axiom is expanded) or by REC (axiomRead tests recReached before the
  //     lazy case) is never lazy, whatever its sort (k-rust-a8, KK-ALIAS-2).
  //   A recursive alias applied: an alias applied inside its own expansion, directly or through
  //     another alias. The text is valid (kk:t417 (2): the alias is declared in scope where its
  //     right side applies it), and what such an application denotes is kk:t481-recursive-alias's
  //     open point. Under its reading undefined an axiom applying it gives no theory, under
  //     least-fixpoint a theory, so it bears wherever an axiom of $MODULE's scope applies it, read
  //     or not; a recursive alias that no axiom applies changes no axiom under either reading and
  //     does not bear. A stopped axiom's ticket may hide its recursion (a lesser ticket met first),
  //     so recursion is decided from the right sides alone (recReached). KCore's registry decides
  //     the point (parameter recursive-alias-application, default undefined): a pattern applying
  //     a recursive alias, directly or through other aliases' right sides, stands for no pattern,
  //     so an axiom of the scope that applies one leaves $MODULE no theory, and a start that
  //     applies one is no pattern whose end could be asked. Either way the request has no end, and
  //     it is refused naming kk:t481-recursive-alias (../SCHEMA.md 2.3, refused, the default-mode
  //     case), by rule [t481-undefined] (aliasVerdict). Before KDALSET the answer was the ticket
  //     unsupported:alias-rec. The refusal presupposes a valid text whose constructs are read, so
  //     it is carried as partial(recursiveAlias()), the entry's id, which partialRank ranks after
  //     every ticket: &&C keeps any construct's ticket (unsupported:alias-rhs-sort-undecided among
  //     them) before it, and the refusal is answered only where it alone stands. That is
  //     conservative where a construct ticket bears that hides no invalidity (a lazy stop the run
  //     reads): under undefined the end is the refusal whatever that construct
  //     means, and kore.k answers the construct's ticket instead, an unsupported answer, never a
  //     wrong end. The alternative, least-fixpoint (the least solution of the defining equation,
  //     loop(X) the empty set), is not computed; its mutant t481-least-fixpoint-taken answers the
  //     old ticket in the refusal's place.
  //   Each ticket that bears is folded into the reader's verdict by &&C (the lesser ticket), so the
  //   answer does not depend on the order of axioms or arguments.
  //   An application with another number of sort parameters or arguments than its declaration is
  //     refused before the theory is read (kk:t412: declSort, instSort, argCount), and at the start
  //     is refused by kk:t463-start-not-valid-pattern (startExp leaves a start with a validity fault
  //     as written, and sortChecked answers it, rule t463-start-refused; unsupported:invalid-start-guard until L2). The expansion's own case for it is ticketUnbuilt, which no valid
  //     text reaches.
  rule recursiveAlias()     => "kk:t481-recursive-alias"
  // Ranked before every construct ticket (partialRank, &&C): a text whose validity is undecided
  // may have no theory to read constructs of.
  rule ticketValidity4c()   => "unsupported:alias-rhs-sort-undecided"

  // The alias definitions in scope, by name: the declared sort parameters, the left side's
  // variables and the right side.
  rule aliasDefs(.List) => .Map
  rule aliasDefs(ListItem(alias `kore'Head`(F:KoreSymbolId, Vs:KoreSortVars) ( _:KoreSorts ) : _:KoreSort where `kore'App`(_:KoreSymbolId, _:KoreSorts, Xs:KorePatterns) := P:KorePattern _:KoreAttrs) L)
    => aliasDefs(L)::Map [ F <- aliasDef(Vs, Xs, P) ]
  rule aliasDefs(ListItem(_) L) => aliasDefs(L) [owise]

  // The validity of a module's patterns (checkModuleSig): every axiom's and claim's as before, and
  // each alias's right side for its validity alone: a fault refuses, and a sort in it not read (a
  // construct's ticket there) leaves 4c undecided, unsupported:alias-rhs-sort-undecided, applied or not; a
  // right side that is a string literal alone answers unsupported:string outside $MODULE's scope
  // and nothing here inside it, where t751 refuses (aliasBody, below).
  rule axiomPatternsOf(.KoreSentences) => .List
  rule axiomPatternsOf(axiom { _:KoreSortVars } P:KorePattern _:KoreAttrs Ss:KoreSentences)
    => ListItem(P) axiomPatternsOf(Ss)
  rule axiomPatternsOf(`kore'Claim`(_:KoreSortVars, P:KorePattern, _:KoreAttrs) Ss:KoreSentences)
    => ListItem(P) axiomPatternsOf(Ss)
  rule axiomPatternsOf(_:KoreSentence Ss:KoreSentences) => axiomPatternsOf(Ss) [owise]
  rule aliasBodiesCheck(_, .KoreSentences, _) => pass
  rule aliasBodiesCheck(Ns, alias _:KoreHead ( _:KoreSorts ) : _:KoreSort where L:KoreApp := P:KorePattern _:KoreAttrs Ss:KoreSentences, B:Bool)
    => aliasBody(Ns, P, B) &&C leftNone(Ns, L) &&C aliasBodiesCheck(Ns, Ss, B)
  // An alias's left side is condition 4's, not a pattern of the theory (patternsOf; a8's ruling Q41),
  // so the pattern conditions do not read it, and a chain in it fails 4a, its arguments being
  // variables (t419). But a chain of no operand at a head declared binary in scope is no valid
  // pattern wherever the text holds it (kk:t691-assoc-chain (1)(f)), and t691 comes before t419
  // (kk:t414-duplicate-declaration reason (5)), so the left side is searched for one, at any depth.
  // At a head that is not declared binary, (1)(f) does not hold, and nothing but 4a is stated.
  rule leftNone(Ns, \left-assoc { } ( `kore'App`(F:KoreSymbolId, Ss:KoreSorts, .KorePatterns) )) => noOperand
    requires binaryHead(Ns, F, Ss)
  rule leftNone(Ns, \right-assoc { } ( `kore'App`(F:KoreSymbolId, Ss:KoreSorts, .KorePatterns) )) => noOperand
    requires binaryHead(Ns, F, Ss)
  rule leftNone(Ns, P:KorePattern) => leftNones(Ns, subPatterns(P)) [owise]
  rule leftNones(_, .List) => pass
  rule leftNones(Ns, ListItem(P:KorePattern) L) => leftNone(Ns, P) &&C leftNones(Ns, L)
  rule leftNones(Ns, ListItem(_) L) => leftNones(Ns, L) [owise]
  // A right side that is a string literal standing alone (kk:t751-string-literal-pattern (5), e5's
  // sentence at dd24cf4fdb): whether it fails 4c or falls outside it is unstated, with no reading,
  // as at a literal operand (conditions 4 and 1b). The third argument says whether the alias's
  // module is in $MODULE's scope (checkModules).
  //   In the scope: under either answer the request has no answer. If the literal fails 4c the
  //     alias has no meaning (kk:t419-alias-sentence (2)); if it falls outside 4c the alias's
  //     right side is a pattern of $MODULE's theory that is a string literal standing alone, and no
  //     theory is the module's (t751 (3), (5)). Either way no meaning is given to the text and the
  //     run asked of $MODULE has no answer (t751 (7)), so the undecided 4c does not bear on the
  //     answer: no ticket here, and the verdict refuses naming t751 ([t751-alias-literal-in-scope],
  //     aliasLiterals, with the literal axioms: litStands).
  //   Outside the scope: if the literal fails 4c the text is invalid; if not, $MODULE's theory holds
  //     no part of the alias and has its own end. The two answers differ, and which holds is
  //     unstated (t751 (5)): the literal's own ticket, unsupported:string, as a literal operand
  //     answers (one construct, one ticket), not the generic unsupported:alias-rhs-sort-undecided.
  // A right side \mu{}(@Z:T, Q) or \nu{}(@Z:T, Q) (kk:t832-alias-fixpoint-right-side (1), (3),
  // settled): it is of the sort T by kk:t690-mu-nu-meaning (1), so 4c's comparison is decided
  // (aliasFails reads the sort through [t690-fixpoint-sort]: it holds where T is the declared result
  // sort, and fails, t419's invalid text, where not), and the pattern is valid where Q is a valid
  // pattern of T. What the fixpoint denotes bears only where an application stands for it, and an
  // applied alias is read through its expansion (constructsOf, axiomRead), so its meaning's ticket
  // is no part of 4c: the body Q alone is checked here. A fixpoint not read inside Q still answers
  // unsupported:alias-rhs-sort-undecided (validity4c): its ticket could stand beside one that hides a sort.
  rule [t832-fixpoint-body]: aliasBody(Ns, \mu { } ( V:KoreSetVar , Q:KorePattern ), _) => bodyCheck(fixBodySort(Ns, V, Q))
  rule [t832-fixpoint-body-nu]: aliasBody(Ns, \nu { } ( V:KoreSetVar , Q:KorePattern ), _) => bodyCheck(fixBodySort(Ns, V, Q))
  // Any other right side: its sort read for 4c.
  rule [t751-alias-literal-in-scope]: aliasBody(_, _:KoreString, true) => pass
  rule [t751-alias-literal-body]: aliasBody(_, _:KoreString, false) => partial(ticketString())
  rule aliasBody(Ns, P:KorePattern, _) => bodyCheck(sortOf(Ns, P)) [owise]
  rule aliasBodiesCheck(Ns, _:KoreSentence Ss:KoreSentences, B:Bool) => aliasBodiesCheck(Ns, Ss, B) [owise]
  rule fixBodySort(Ns, `kore'SetVar`(_:KoreSetVarId, T:KoreSort), Q:KorePattern) => sorted(T, sortKnown(Ns, T) &&C checkAt(Ns, Q, T))
  rule bodyCheck(sorted(_, C)) => validity4c(C)
  rule bodyCheck(unsorted(C)) => validity4c(C &&C partial(ticketValidity4c()))   // P's own sort not read
  rule validity4c(partial(_)) => partial(ticketValidity4c())
  rule validity4c(C) => C [owise]
  // An expanded pattern of a valid text is valid (each argument is of its parameter's sort at the
  // instance); a fault there is no case any rule builds.
  rule constructsOf(undeclared) => partial(ticketUnbuilt())
  rule constructsOf(ill) => partial(ticketUnbuilt())
  rule constructsOf(noOperand) => partial(ticketUnbuilt())
  rule constructsOf(C) => C [owise]

  // The axioms of $MODULE's scope with every alias application read (judge), the verdict on what
  // the expansion met that bears whatever the run reads, and the stopped rewrite axioms whose
  // tickets bear only where the run reads them (lazyStop); a text with no alias in scope is read as
  // before.
  rule axiomsRead(_, Ad, Ax) => axExp(Ax, pass, .List) requires Ad ==K .Map
  rule axiomsRead(Ns, Ad, Ax) => expandAxioms(Ns, Ad, Ax, .List, pass, .List) requires Ad =/=K .Map
  rule expandAxioms(_, _, .List, D, C, Z) => axExp(D, C, Z)
  rule expandAxioms(Ns, Ad, ListItem(axiom { Vs:KoreSortVars } P:KorePattern As:KoreAttrs) L, D, C, Z)
    => axiomRead(Ns, Ad, axiom { Vs } P As, expand(Ad, .Set, .Map, .Map, .Set, P), L, D, C, Z)
  rule expandAxioms(Ns, Ad, ListItem(S) L, D, C, Z) => expandAxioms(Ns, Ad, L, D ListItem(S), C, Z) [owise]
  rule axiomRead(Ns, Ad, axiom { Vs:KoreSortVars } P:KorePattern As:KoreAttrs, expd(Q:KorePattern), L, D, C, Z)
    => expandAxioms(Ns, Ad, L, D ListItem(axiom { Vs } Q As), C, Z)
    requires Q ==K P
  rule axiomRead(Ns, Ad, axiom { Vs:KoreSortVars } P:KorePattern As:KoreAttrs, expd(Q:KorePattern), L, D, C, Z)
    => expandAxioms(Ns, Ad, L, D ListItem(axiom { Vs } Q As), C &&C constructsOf(checkAny(Ns, Q)), Z)
    requires Q =/=K P
  // A stopped axiom: a recursive alias reached bears (t481); else a written rewrite axiom at a sort
  // with no sort variable is left out, its ticket lazy; else the ticket bears.
  // ENDKIND (Astra R3-REF-02): an axiom carrying simplification{}() is a claim and no sentence of
  // the theory (kk:t217-simp-ens [ruling] (4); DECISIONS Q65), so a recursive alias it applies is
  // applied by no axiom of the theory read, and kk:t481-recursive-alias (3) gives that theory under
  // every reading: t481 does not bear there. The claim is left out of the axioms read, as no reader
  // takes a claim for a sentence.
  // The guard is claimAttrs(As), the literal complement of the next rule's notBool claimAttrs(As), so
  // the overlap of the two is refuted as written (kink-flow check left it open while this rule spelled
  // claimAttrs's body out); claimAttrs is that body, so no run's result changes.
  rule axiomRead(Ns, Ad, axiom { _:KoreSortVars } P:KorePattern As:KoreAttrs, expStop(_), L, D, C, Z)
    => expandAxioms(Ns, Ad, L, D, C, Z)
    requires recReached(Ad, P) andBool claimAttrs(As)
  rule axiomRead(Ns, Ad, axiom { Vs:KoreSortVars } P:KorePattern As:KoreAttrs, expStop(_), L, D, C, Z)
    => expandAxioms(Ns, Ad, L, D ListItem(axiom { Vs } P As), C &&C partial(recursiveAlias()), Z)
    requires recReached(Ad, P) andBool notBool claimAttrs(As)
  rule axiomRead(Ns, Ad, axiom { _:KoreSortVars } \rewrites { S:KoreSort } ( P1:KorePattern , P2:KorePattern ) _:KoreAttrs, expStop(T), L, D, C, Z)
    => expandAxioms(Ns, Ad, L, D, C, Z ListItem(lazyStop(S, T)))
    requires sortVarsOf(S) ==K .Set
     andBool notBool recReached(Ad, \rewrites { S } ( P1 , P2 ))
  rule axiomRead(Ns, Ad, axiom { Vs:KoreSortVars } P:KorePattern As:KoreAttrs, expStop(T), L, D, C, Z)
    => expandAxioms(Ns, Ad, L, D ListItem(axiom { Vs } P As), C &&C partial(T), Z)
    requires notBool recReached(Ad, P) andBool notBool lazyForm(P)
  rule axiomRead(Ns, Ad, S:KoreSentence, _, L, D, C, Z) => expandAxioms(Ns, Ad, L, D ListItem(S), C, Z) [owise]
  rule claimAttrs(`kore'Attrs`(Al:KoreAppList)) => claimAttr(attrList(Al))
  rule lazyForm(\rewrites { S:KoreSort } ( _:KorePattern , _:KorePattern )) => sortVarsOf(S) ==K .Set
  rule lazyForm(_) => false [owise]

  // Then the start, where it has no validity fault (one that has is answered by sortChecked, as
  // before); then the verdict, as before KK-ALIAS, with the lazy stops the run reads. The last
  // argument of startRead and aliasVerdict is the verdict on the aliases of $MODULE's scope whose
  // right side is a string literal alone (aliasLiterals; t751 (5)), which t751's refusal reads.
  rule <k> aliasRead(axExp(Ax, Cx, Z), C, Ad, Ec) => startRead(startExp(names(So, Sy), Ad, P), C &&C Cx &&C errataCheck(Ec, Ax), keptAxioms(Ec, Ax), Z, aliasLiterals(Ad, keysAmong(symIds(At), Ad))) </k>
       <start> P:KorePattern </start>
       <sorts> So </sorts>
       <symbols> Sy </symbols>
       <attrs> At </attrs>
  rule [start-read-expanded]: <k> startRead(expd(P:KorePattern), C, Ax, Z, Lc) => aliasVerdict(C &&C lazyRead(sortOf(names(So, Sy), P), Z), Ax, Lc) </k>
       <start> _ => P </start>
       <sorts> So </sorts>
       <symbols> Sy </symbols>
  rule [start-read-stopped]: <k> startRead(expStop(T), C, Ax, _, Lc) => aliasVerdict(C &&C partial(T), Ax, Lc) </k>
       <written> W </written>
    requires notBool writtenRaw(W)
  // MINTCENSUS3 (VMINT-06): a start whose expansion stops (a reading no entry gives) but whose
  // written text holds a literal the lexical production refuses is no valid KORE pattern
  // (kk:t492-raw-non-ascii-literal (3)-(5)), whatever its expansion would mean: the stop is not kept,
  // so the verdict's raw search over <written> refuses it ([t463-start-literals-after-validity]),
  // after the text's own checks (C, which a ticket of the text's keeps).
  rule [start-read-stopped-raw]: <k> startRead(expStop(_), C, Ax, _, Lc) => aliasVerdict(C, Ax, Lc) </k>
       <written> W </written>
    requires writtenRaw(W)
  rule writtenRaw(P:KorePattern) => rawInPat(rawChar, P)
  rule writtenRaw(_) => false [owise]

  // kk:t751-string-literal-pattern (5): an alias of $MODULE's scope (Ad holds exactly those) whose
  // right side is a string literal alone leaves the module no theory whichever way 4c goes
  // (aliasBody's comment), so it stands for t751's refusal as a literal axiom of the scope does.
  // The verdict is the same whatever order Ad's entries are visited in (ALIASVALS, k-rust-a8's
  // ruling of 2026-12-04, KEYSORDER5's rule): each entry gives pass or partial(stringLiteralPattern())
  // (aliasLiteral), pass is &&C's unit on either side (pass &&C C => C, partial(T) &&C pass =>
  // partial(T)), and partial(S) &&C partial(S) is partial(S) by either of the two partial rules'
  // guards (S is no ticketUnruled(), and S <String S fails). So the fold is partial(S) where some
  // alias of the scope has a literal alone as its right side and pass where none has: a question
  // of membership, whose answer no order changes. The keys are still not visited through
  // keys_list(Ad) or values(Ad), whose order at two entries or more kk:t451-collection-member-order
  // leaves open and k-rust leaves unevaluated (so a run would split on a verdict no order changes,
  // c91-alias-applied), but in the text's order, keysAmong(symIds(At), Ad): Ad's keys are the names
  // of the scope's alias sentences (aliasDefs, over the scope's sentences that withSymOrder also
  // reads, read), and symIdsOf lists every alias sentence's name once, so every entry of Ad is
  // visited once and nothing else is.
  rule aliasLiterals(_, .List) => pass
  rule aliasLiterals(Ad, ListItem(F) L:List) => aliasLiteral({Ad:Map [ F ]}:>AliasDef) &&C aliasLiterals(Ad, L)
    requires F in_keys(Ad)
  rule aliasLiterals(Ad, ListItem(_) L:List) => aliasLiterals(Ad, L) [owise]
  rule [t751-alias-literal-refuses]: aliasLiteral(aliasDef(_:KoreSortVars, _:KorePatterns, _:KoreString))
    => partial(stringLiteralPattern())
  rule aliasLiteral(_) => pass [owise]

  // kk:t481-recursive-alias, parameter recursive-alias-application, default undefined: where a
  // recursive alias applied is all that stands (an axiom of the scope or the start applies one,
  // and no construct's ticket comes before it), the request has no end, refused naming the entry.
  // Every other verdict is the reader's, as before KK-ALIAS.
  rule recRefused(partial(T)) => T ==String recursiveAlias()
  rule recRefused(_) => false [owise]
  rule [t481-undefined]: <k> aliasVerdict(C, Ax, Lc) => .K </k>
       <answer> _ => refused(recursiveAlias()) </answer>
    requires recRefused(C) andBool notBool litStands(C, Ax, Lc)
  // kk:t751-string-literal-pattern (3), (7) (settled, refuses): an axiom of $MODULE's scope whose
  // whole pattern is a string literal is no pattern of matching logic at any sort, so the axioms of
  // $MODULE's theory would hold a non-pattern: no theory is the module's, and a run asked of it has
  // no answer; it is refused naming the entry (ASSOCSTR). The axiom is not left out with the rest
  // read, and the text is not invalid (t751 (2), (4); [t751-literal-axiom-valid]). Ax is the axioms
  // of $MODULE's scope as read (the errata kept out, aliases expanded, the lazy stops at another
  // sort left out; a literal is none of these, and no alias reading changes it). Like t481's
  // refusal it presupposes a text whose constructs are read: it is carried as partial of the
  // entry's id, which partialRank ranks after every ticket, so &&C keeps any construct's
  // ticket before it.
  // Where t481's refusal also stands, t751's is answered (litStands, [t751-before-t481]), by
  // k-rust-a8's ruling (3) on ASSOCSTR: of two refusals that both stand, the one named rests on the
  // fewest unsettled readings, and either is right where both are settled, the choice kept
  // consistent. t751 is settled (refuses = true) and its refusal holds under every reading of t481's
  // point; t481 is unsettled, and its refusal is its default reading undefined's (under
  // least-fixpoint the alias's application is a pattern and t481 refuses nothing). So t751 is
  // named, whatever the alias; t481's refusal is answered only where no literal axiom stands.
  // An alias of the scope whose right side is a literal alone (Lc, aliasLiterals) stands for the
  // same refusal (t751 (5)), in the same place.
  rule literalAxioms(.List) => pass
  // An axiom carrying simplification{}() is a claim and no sentence of the theory (kk:t217-simp-ens
  // [ruling] (4); kk:t840-axiom-denotes-empty-set (4)), so a literal standing alone there puts no
  // non-pattern into the theory and t751 (3) does not reach it (t751 (5): a claim is no axiom of its
  // module's theory); the theory is read from the other sentences (DEEPREVIEW K216, control c6260).
  rule [t751-literal-axiom]: literalAxioms(ListItem(axiom { _:KoreSortVars } _:KoreString `kore'Attrs`(As:KoreAppList)) L) => partial(stringLiteralPattern()) &&C literalAxioms(L)
    requires notBool claimAttr(attrList(As))
  rule literalAxioms(ListItem(_) L) => literalAxioms(L) [owise]
  rule litRefused(partial(T)) => T ==String stringLiteralPattern()
  rule litRefused(_) => false [owise]
  // t481's refusal set aside, so that only a construct's ticket or a fault comes before t751's.
  rule recLifted(C) => pass requires recRefused(C)
  rule recLifted(C) => C requires notBool recRefused(C)
  rule [t751-before-t481]: litStands(C, Ax, Lc) => litRefused(recLifted(C) &&C literalAxioms(Ax) &&C Lc)
  rule [t751-no-theory]: <k> aliasVerdict(C, Ax, Lc) => .K </k>
       <answer> _ => refused(stringLiteralPattern()) </answer>
    requires litStands(C, Ax, Lc)
  rule <k> aliasVerdict(C, Ax, Lc) => verdict(C, Ax) </k>
    requires notBool recRefused(C) andBool notBool litStands(C, Ax, Lc)

  // The lazy stops the run reads: those at the start's sort S, the one sort of every term the step
  // reaches, where the rules of S are read (prepare, t02 (2)). A start whose sort is not read, or
  // that has a validity fault, leaves the rules' reading unknown here: every stop bears.
  rule lazyRead(sorted(S:KoreSort, C), Z) => stopsAt(S, Z) requires notBool faulty(C)
  rule lazyRead(_, Z) => stopsAll(Z) [owise]
  rule stopsAt(_, .List) => pass
  rule stopsAt(S:KoreSort, ListItem(lazyStop(S2:KoreSort, T)) Z) => partial(T) &&C stopsAt(S, Z) requires S2 ==K S
  rule stopsAt(S:KoreSort, ListItem(_) Z) => stopsAt(S, Z) [owise]
  rule stopsAll(.List) => pass
  rule stopsAll(ListItem(lazyStop(_, T)) Z) => partial(T) &&C stopsAll(Z)
  rule stopsAll(ListItem(_) Z) => stopsAll(Z) [owise]

  // Recursion from the right sides alone: an alias reached from P (applied in P, or in the right
  // side of one reached; at the head of sugar too, but for one operand at a binary alias, which
  // applies it nowhere, sugarApplied) that is reached again from its own right side.
  // The graph is finite, so the walk ends; an expansion of P is endless exactly where this holds.
  rule appliedIn(Ad, `kore'App`(F:KoreSymbolId, _:KoreSorts, Ps:KorePatterns)) => aliasHere(Ad, F) appliedAll(Ad, patList(Ps))
  rule appliedIn(Ad, \left-assoc { } ( `kore'App`(F:KoreSymbolId, _:KoreSorts, Ps:KorePatterns) )) => sugarApplied(Ad, F, Ps) appliedAll(Ad, patList(Ps))
  rule appliedIn(Ad, \right-assoc { } ( `kore'App`(F:KoreSymbolId, _:KoreSorts, Ps:KorePatterns) )) => sugarApplied(Ad, F, Ps) appliedAll(Ad, patList(Ps))
  rule appliedIn(Ad, P:KorePattern) => appliedAll(Ad, subPatterns(P)) [owise]
  // t691 (1)(e): one operand at a binary alias stands for the operand P1, so the alias is applied
  // nowhere there; P1 itself is still walked (appliedAll above).
  rule [t691-one-operand-alias-unapplied]: sugarApplied(Ad, F:KoreSymbolId, Ps:KorePatterns) => .List
    requires oneAtBinAlias(Ad, F, Ps)
  rule sugarApplied(Ad, F:KoreSymbolId, Ps:KorePatterns) => aliasHere(Ad, F)
    requires notBool oneAtBinAlias(Ad, F, Ps)
  rule appliedAll(_, .List) => .List
  rule appliedAll(Ad, ListItem(P:KorePattern) L) => appliedIn(Ad, P) appliedAll(Ad, L)
  rule appliedAll(Ad, ListItem(_) L) => appliedAll(Ad, L) [owise]
  rule aliasHere(Ad, F:KoreSymbolId) => ListItem(F) requires F in_keys(Ad)
  rule aliasHere(Ad, F:KoreSymbolId) => .List requires notBool F in_keys(Ad)
  rule rightApplied(Ad, F:KoreSymbolId) => defApplied(Ad, {Ad:Map [ F ]}:>AliasDef) requires F in_keys(Ad)
  rule rightApplied(Ad, F:KoreSymbolId) => .List requires notBool F in_keys(Ad)
  rule defApplied(Ad, aliasDef(_, _, P:KorePattern)) => appliedIn(Ad, P)
  rule reach(_, .List, _, Out) => Out
  rule reach(Ad, ListItem(F) Ws, Sn, Out) => reach(Ad, Ws, Sn, Out) requires F in Sn
  rule reach(Ad, ListItem(F:KoreSymbolId) Ws, Sn, Out) => reach(Ad, Ws rightApplied(Ad, F), Sn SetItem(F), Out ListItem(F))
    requires notBool F in Sn
  rule reach(Ad, ListItem(_) Ws, Sn, Out) => reach(Ad, Ws, Sn, Out) [owise]
  rule recReached(Ad, P:KorePattern) => recAmong(Ad, reach(Ad, appliedIn(Ad, P), .Set, .List))
  rule recAmong(_, .List) => false
  rule recAmong(Ad, ListItem(F:KoreSymbolId) L) => F in listSet(reach(Ad, rightApplied(Ad, F), .Set, .List)) orBool recAmong(Ad, L)
  rule recAmong(Ad, ListItem(_) L) => recAmong(Ad, L) [owise]
  rule faulty(undeclared) => true
  rule faulty(ill) => true
  rule faulty(noOperand) => true
  rule faulty(_) => false [owise]
  rule startExp(_, Ad, P:KorePattern) => expd(P) requires Ad ==K .Map
  rule startExp(Ns, Ad, P:KorePattern) => expd(P) requires Ad =/=K .Map andBool faulty(checkAny(Ns, P))
  rule startExp(Ns, Ad, P:KorePattern) => expandedBody(expand(Ad, .Set, .Map, .Map, .Set, P))
    requires Ad =/=K .Map andBool notBool faulty(checkAny(Ns, P))

  // The expansion. expand(Ad, Vi, Th, Sb, Fn, P): Ad the alias definitions; Vi the aliases whose
  // right sides P lies in; Th the instance of the sort parameters of the innermost one (.Map
  // outside any); Sb its parameters' names, free here, to their arguments, each already read;
  // Fn the names free in those arguments. A pattern with no alias applied is rebuilt as written.
  // Each walk below carries a table M of the applications already read in this expansion (shared,
  // at aliasExp), which it passes from each part to the next; expand starts it empty and keeps the
  // pattern alone.

  rule expand(Ad, Vi, Th, Sb, Fn, P:KorePattern) => expOf(expandIn(Ad, Vi, Th, Sb, Fn, P, .Map))
  rule expOf(em(E:Exp, _)) => E
  rule expandIn(Ad, Vi, Th, Sb, Fn, P:KorePattern, M) => expandAt(Ad, Vi, Th, Sb, Fn, varAt(P), P, M)
  rule rebuiltIn(P:KorePattern, Th, esm(Es:Exps, M)) => em(rebuild(P, Th, Es), M)

  // A variable: a parameter's free occurrence is its argument; any other is kept, at its sort's
  // instance.
  rule expandAt(_, _, _, Sb, _, isVar(X:KItem, _), _, M) => em(expd({Sb:Map [ X ]}:>KorePattern), M)
    requires X in_keys(Sb)
  rule expandAt(_, _, Th, Sb, _, isVar(X:KItem, _), `kore'ElemVar`(N:KoreId, S:KoreSort), M)
    => em(expd(`kore'ElemVar`(N, substSort(Th, S))), M)
    requires notBool X in_keys(Sb)
  rule expandAt(_, _, Th, Sb, _, isVar(X:KItem, _), `kore'SetVar`(N:KoreSetVarId, S:KoreSort), M)
    => em(expd(`kore'SetVar`(N, substSort(Th, S))), M)
    requires notBool X in_keys(Sb)
  // A binder: the parameter of its name is bound below it; a name free in an argument is not
  // bound there (no capture). Where the binder's name X is free in an argument (Fn), the binder is
  // renamed first ([t480-binder-renamed]; SMALLI3). An application denotes the right side at the
  // valuation where each parameter is valued as its argument (kk:t224-all-path-alias reason (2),
  // kk:t480-alias-sort-instance), and an argument's free name denotes what it denotes outside the
  // application, so a binder of the right side must not bind it. A binder's name is no part of
  // what it denotes: \exists{S}(X:T, B) denotes the union over the elements x of T of B at X
  // valued x, and \exists{S}(Y:T, B') with B' B with Y in place of each free X denotes the same
  // where Y is free in no part of B (likewise \forall, an intersection, and \mu, \nu, fixed points
  // over the subsets valued at @X). So the binder takes a name V written nowhere in it (free or
  // bound) and free in no argument (freshBinder), its free occurrences of X are read as V (Sb), and
  // V joins the names free in the arguments, so that a binder inside it renamed in turn takes
  // another. The right side's own free names are its parameters only (kk:t419 4d), each read as its
  // argument; a name bound around the binder in the right side is written in it.
  rule [t480-binder-renamed]: expandAt(Ad, Vi, Th, Sb, Fn, bindsVar(X:KItem, _), P:KorePattern, M)
    => renamedAt(Ad, Vi, Th, Sb, Fn, X, freshBinder(P, Fn |Set writtenNames(P)), M)
    requires X in Fn
  rule expandAt(Ad, Vi, Th, Sb, Fn, bindsVar(X:KItem, _), P:KorePattern, M)
    => rebuiltIn(P, Th, expandAll(Ad, Vi, Th, Sb[X <- undef], Fn, subPatterns(P), M))
    requires notBool X in Fn
  // Q is the binder renamed, its body as written: X's free occurrences in it are read as Q's
  // variable at the instance Th.
  rule renamedAt(Ad, Vi, Th, Sb, Fn, X:KItem, Q:KorePattern, M)
    => rebuiltIn(Q, Th, expandAll(Ad, Vi, Th, Sb:Map [ X <- varAtInst(Th, binderOf(Q)) ], Fn:Set |Set writtenNames(binderOf(Q)), subPatterns(Q), M))
  // The names a pattern writes, free or bound: each variable's and each binder's.
  rule writtenNames(P:KorePattern) => writtenAt(varAt(P), P)
  rule writtenAt(isVar(X:KItem, _), _) => SetItem(X)
  rule writtenAt(bindsVar(X:KItem, _), P:KorePattern) => SetItem(X) |Set writtenAll(subPatterns(P))
  rule writtenAt(notVar, P:KorePattern) => writtenAll(subPatterns(P))
  rule writtenAll(.List) => .Set
  rule writtenAll(ListItem(P:KorePattern) L) => writtenNames(P) |Set writtenAll(L)
  rule writtenAll(ListItem(_) L) => writtenAll(L) [owise]
  // The binder with its variable named boundName(I), I the least index whose name U does not hold,
  // at the written sort; the body is kept. An element binder takes an element name, a set binder a
  // set name (@ before it).
  rule boundName(I) => "VarAliasBound" +String Int2String(I)
  rule elemIndex(U, I) => elemIndex(U, I +Int 1) requires koreIdOf(boundName(I)) in U
  rule elemIndex(U, I) => I requires notBool koreIdOf(boundName(I)) in U
  rule setIndex(U, I) => setIndex(U, I +Int 1) requires setVarIdOf("@" +String boundName(I)) in U
  rule setIndex(U, I) => I requires notBool setVarIdOf("@" +String boundName(I)) in U
  rule freshBinder(\exists { S:KoreSort } ( `kore'ElemVar`(_:KoreId, T:KoreSort) , B:KorePattern ), U)
    => \exists { S } ( `kore'ElemVar`(koreIdOf(boundName(elemIndex(U, 0))), T) , B )
  rule freshBinder(\forall { S:KoreSort } ( `kore'ElemVar`(_:KoreId, T:KoreSort) , B:KorePattern ), U)
    => \forall { S } ( `kore'ElemVar`(koreIdOf(boundName(elemIndex(U, 0))), T) , B )
  rule freshBinder(\mu { } ( `kore'SetVar`(_:KoreSetVarId, T:KoreSort) , B:KorePattern ), U)
    => \mu { } ( `kore'SetVar`(setVarIdOf("@" +String boundName(setIndex(U, 0))), T) , B )
  rule freshBinder(\nu { } ( `kore'SetVar`(_:KoreSetVarId, T:KoreSort) , B:KorePattern ), U)
    => \nu { } ( `kore'SetVar`(setVarIdOf("@" +String boundName(setIndex(U, 0))), T) , B )
  rule freshBinder(P:KorePattern, _) => P [owise]   // not reached: varAt gives bindsVar at these four only
  rule binderOf(\exists { _:KoreSort } ( V:KoreElemVar , _:KorePattern )) => V
  rule binderOf(\forall { _:KoreSort } ( V:KoreElemVar , _:KorePattern )) => V
  rule binderOf(\mu { } ( V:KoreSetVar , _:KorePattern )) => V
  rule binderOf(\nu { } ( V:KoreSetVar , _:KorePattern )) => V
  rule binderOf(P:KorePattern) => P [owise]   // not reached, as above
  rule varAtInst(Th, `kore'ElemVar`(N:KoreId, T:KoreSort)) => `kore'ElemVar`(N, substSort(Th, T))
  rule varAtInst(Th, `kore'SetVar`(N:KoreSetVarId, T:KoreSort)) => `kore'SetVar`(N, substSort(Th, T))
  rule varAtInst(_, P:KorePattern) => P [owise]   // not reached, as above
  // An alias applied: its arguments first, at the sort parameters' instance here.
  rule expandAt(Ad, Vi, Th, Sb, Fn, notVar, `kore'App`(F:KoreSymbolId, Ss:KoreSorts, Ps:KorePatterns), M)
    => aliasExp(Ad, Vi, F, substSorts(Th, Ss), expandAll(Ad, Vi, Th, Sb, Fn, patList(Ps), M))
    requires F in_keys(Ad)
  // Sugar at an alias head stops (sugarStop) only at an alias of another arity (t691 (3)(a),
  // unstated). One operand at a binary alias: that chain is rebuilt with its operand read (the
  // owise rule), and the verdict reads it as P1 (oneRead); two or more: the chain is expanded below.
  rule expandAt(Ad, _, _, _, _, notVar, \left-assoc { } ( `kore'App`(F:KoreSymbolId, _:KoreSorts, Ps:KorePatterns) ), M)
    => em(expStop(ticketAlias()), M)
    requires sugarStop(Ad, F, Ps)
  rule expandAt(Ad, _, _, _, _, notVar, \right-assoc { } ( `kore'App`(F:KoreSymbolId, _:KoreSorts, Ps:KorePatterns) ), M)
    => em(expStop(ticketAlias()), M)
    requires sugarStop(Ad, F, Ps)
  // Two or more operands at a binary alias (kk:t691-assoc-chain (1)(a)-(d), (2); ALIAS): the
  // construct stands for its chain, nested on the left for \left-assoc and on the right for
  // \right-assoc, the alias applied at its written sort arguments at each application of it
  // ((1)(d) reads a binary alias as a binary symbol). So the chain is built (chainOf) and expanded
  // as any pattern is: each application of the alias is read by its meaning, its arguments first
  // (the operands, each once, and the inner application), at the instance Th.
  rule [t691-chain-alias-expand]: expandAt(Ad, Vi, Th, Sb, Fn, notVar, \left-assoc { } ( `kore'App`(F:KoreSymbolId, Ss:KoreSorts, Ps:KorePatterns) ), M)
    => expandIn(Ad, Vi, Th, Sb, Fn, chainOf(\left-assoc { } ( `kore'App`(F, Ss, Ps) )), M)
    requires chainAtBinAlias(Ad, F, Ps)
  rule [t691-chain-alias-expand-right]: expandAt(Ad, Vi, Th, Sb, Fn, notVar, \right-assoc { } ( `kore'App`(F:KoreSymbolId, Ss:KoreSorts, Ps:KorePatterns) ), M)
    => expandIn(Ad, Vi, Th, Sb, Fn, chainOf(\right-assoc { } ( `kore'App`(F, Ss, Ps) )), M)
    requires chainAtBinAlias(Ad, F, Ps)
  rule expandAt(Ad, Vi, Th, Sb, Fn, _, P:KorePattern, M)
    => rebuiltIn(P, Th, expandAll(Ad, Vi, Th, Sb, Fn, subPatterns(P), M))
    [owise]

  // The right side at the instance, its parameters bound to the arguments; inside it the alias
  // itself is being read (Vi), so an application of it there is recursion.
  // An application read once is not read again (the table M). What aliasExp gives at an
  // application is a function of Ad, Vi, F, the sort arguments at the instance Ss and the arguments
  // read As alone (bodyOf reads nothing else; the outer Th, Sb and Fn reach it only through Ss and
  // As), so it is kept under those and given again where they recur, the term it gave the first time:
  // no answer changes, and the work is that of the applications that differ. Without it the right
  // side A(n-1)(A(n-1)(X)) of a text's alias A(n) read A(n-1)'s right side twice at the one argument,
  // and n nested such aliases read A1's 2^n times, where the pattern they stand for is X (n = 18
  // met the poll bound); with it each A(k) is read once at that argument, work linear in n. An
  // expansion that is itself large (A1(X) := f(X, X)) stays as large: its pattern is written out.
  // Applications at different arguments are each read, every argument too, also one the right side
  // drops (a dropped argument that stops still stops the application), so a text whose aliases
  // apply each other at 2^n different arguments is read 2^n times though its pattern is small.
  // A pattern, expd(Q), is kept under (F, Ss, As) alone (shareKey), whatever Vi: Vi bears on the
  // reading only through the recursion test (F in Vi, above), and where the reading under one Vi
  // gave a pattern it met no alias already being read. Under another Vi' with F not in Vi' the
  // reading is the same unless it meets an alias G of Vi'; G in Vi' means this application is met
  // inside G's right side, so G's right side reaches F, and F's reaches G (it met G): the first
  // reading met G, read G's right side whole (it gave a pattern, so no argument stopped and every
  // application in it was read), and so met F inside F's own reading, where F was in Vi, and gave
  // expStop(recursiveAlias()), not a pattern. So no such G, and the pattern stands under Vi'.
  // A stop's ticket can depend on Vi, but only on the part of Vi that F's right side reaches. Let R
  // be the aliases applied in F's right side or in the right side of one so reached, at any depth
  // (reach, as recReached reads it: at an application, and at sugar's head but for one operand at a
  // binary alias, which applies it nowhere). Reading F's right side walks that side, and the right
  // side of each alias applied in it, and so on, and nothing else: a parameter's occurrence gives its
  // argument as already read, with no walk. So every alias G whose membership in the aliases being
  // read is asked there (G in Vi, above, or G at the chain's applications) is in R, and the aliases
  // added on the way down are F and members of R. So G is being read there exactly where G is in
  // (Vi intersected with R), F added, and the reading, the table's earlier entries aside, is a
  // function of (Vi intersected with R, F, Ss, As); each entry it reads from the table is, by
  // induction on the order the entries were kept in, what the reading without the table gives. So a
  // stop is kept under (Vi intersected with R, F, Ss, As) (stopKey) and given wherever that recurs.
  // Under the whole Vi as key, an alias reached by 2^n stacks that differ only in aliases R does not
  // hold (A(k) applying B(k) and C(k), each applying A(k-1), over a recursive alias) was read 2^n
  // times; R does not hold the aliases above it, so it is now read once at each argument. R is kept
  // once per alias (reachKey), and is computed only where a stop of F at (Ss, As) was kept
  // (stoppedKey) or is being kept, so a text whose expansion stops nowhere pays nothing for it.
  rule aliasExp(_, _, _, _, esm(expsStop(T), M)) => em(expStop(T), M)
  rule aliasExp(_, Vi, F:KoreSymbolId, _, esm(expl(_), M)) => em(expStop(recursiveAlias()), M)
    requires F in Vi
  rule [alias-application-shared]: aliasExp(_, Vi, F:KoreSymbolId, Ss:KoreSorts, esm(expl(As), M))
    => em({M [ shareKey(F, Ss, As) ]}:>Exp, M)
    requires notBool F in Vi andBool shareKey(F, Ss, As) in_keys(M)
  rule aliasExp(Ad, Vi, F:KoreSymbolId, Ss:KoreSorts, esm(expl(As), M))
    => stopKept(Ad, Vi, F, Ss, As, reachIn(Ad, F, M))
    requires notBool F in Vi andBool F in_keys(Ad) andBool notBool shareKey(F, Ss, As) in_keys(M) andBool stoppedKey(F, Ss, As) in_keys(M)
  rule aliasExp(Ad, Vi, F:KoreSymbolId, Ss:KoreSorts, esm(expl(As), M))
    => shared(Ad, Vi, F, Ss, As, bodyOf(Ad, Vi SetItem(F), {Ad:Map [ F ]}:>AliasDef, Ss, As, M))
    requires notBool F in Vi andBool F in_keys(Ad) andBool notBool shareKey(F, Ss, As) in_keys(M) andBool notBool stoppedKey(F, Ss, As) in_keys(M)
  rule aliasExp(_, _, _, _, esm(_, M)) => em(expStop(ticketUnbuilt()), M) [owise]
  rule [alias-application-stop-shared]: stopKept(_, Vi, F, Ss, As, rm(R, M))
    => em({M [ stopKey(intersectSet(Vi, R), F, Ss, As) ]}:>Exp, M)
    requires stopKey(intersectSet(Vi, R), F, Ss, As) in_keys(M)
  rule stopKept(Ad, Vi, F, Ss, As, rm(R, M))
    => shared(Ad, Vi, F, Ss, As, bodyOf(Ad, Vi SetItem(F), {Ad:Map [ F ]}:>AliasDef, Ss, As, M))
    requires notBool stopKey(intersectSet(Vi, R), F, Ss, As) in_keys(M)
  rule shared(_, _, F, Ss, As, em(expd(Q:KorePattern), M)) => em(expd(Q), M [ shareKey(F, Ss, As) <- expd(Q) ])
  rule shared(Ad, Vi, F, Ss, As, em(expStop(T), M)) => stopStored(Vi, F, Ss, As, T, reachIn(Ad, F, M))
  rule stopStored(Vi, F, Ss, As, T, rm(R, M))
    => em(expStop(T), M [ stopKey(intersectSet(Vi, R), F, Ss, As) <- expStop(T) ] [ stoppedKey(F, Ss, As) <- true ])
  rule reachIn(_, F, M) => rm({M [ reachKey(F) ]}:>Set, M) requires reachKey(F) in_keys(M)
  rule reachIn(Ad, F, M) => reachKept(F, listSet(reach(Ad, rightApplied(Ad, F), .Set, .List)), M) requires notBool reachKey(F) in_keys(M)
  rule reachKept(F, R, M) => rm(R, M [ reachKey(F) <- R ])
  rule bodyOf(Ad, Vi, aliasDef(Vs:KoreSortVars, Xs:KorePatterns, P:KorePattern), Ss:KoreSorts, As, M)
    => bodyAt(Ad, Vi, instOf(Vs, Ss, .Map), paramsOf(patList(Xs), As, .Map, .Set), P, M)
  // Read an expanded start once too. The written start stays available for validity
  // and the census. Axioms pass through canonAxioms after the last substitution.
  rule expandedBody(expd(P:KorePattern)) => canonPat(.Map, .Map, P)
  rule expandedBody(expStop(T)) => expStop(T)
  rule bodyAt(Ad, Vi, theta(Th), binds(Sb, Fn), P:KorePattern, M) => expandIn(Ad, Vi, Th, Sb, Fn, P, M)
  rule bodyAt(_, _, _, _, _, M) => em(expStop(ticketUnbuilt()), M) [owise]   // another number: kk:t412 refuses first
  rule paramsOf(.List, .List, Sb, Fn) => binds(Sb, Fn)
  rule paramsOf(ListItem(X:KorePattern) Xs, ListItem(A:KorePattern) As, Sb, Fn) => paramAt(varAt(X), A, Xs, As, Sb, Fn)
  rule paramsOf(_, _, _, _) => bindCount [owise]
  rule paramAt(isVar(N:KItem, _), A:KorePattern, Xs, As, Sb, Fn) => paramsOf(Xs, As, Sb:Map [ N <- A ], Fn |Set freeNames(A, .Set))
  rule paramAt(_, _, _, _, _, _) => bindCount [owise]   // a left side that is no variable: kk:t419 refuses first

  // Each part in turn, the table as the part before it left it.
  rule expandAll(_, _, _, _, _, .List, M) => esm(expl(.List), M)
  rule expandAll(Ad, Vi, Th, Sb, Fn, ListItem(P:KorePattern) L, M)
    => expRest(Ad, Vi, Th, Sb, Fn, expandIn(Ad, Vi, Th, Sb, Fn, P, M), L)
  rule expandAll(_, _, _, _, _, _, M) => esm(expsStop(ticketUnbuilt()), M) [owise]
  rule expRest(Ad, Vi, Th, Sb, Fn, em(E:Exp, M), L) => expConsIn(E, expandAll(Ad, Vi, Th, Sb, Fn, L, M))
  rule expConsIn(E:Exp, esm(Es:Exps, M)) => esm(expCons(E, Es), M)
  rule expCons(expd(P:KorePattern), expl(L)) => expl(ListItem(P) L)
  rule expCons(expd(_), expsStop(T)) => expsStop(T)
  rule expCons(expStop(T), expl(_)) => expsStop(T)
  rule expCons(expStop(T1), expsStop(T2)) => expsStop(#if partialBefore(T1, T2) #then T1 #else T2 #fi)
  rule lesserTicket(T1, T2) => T1 requires notBool T2 <String T1
  rule lesserTicket(T1, T2) => T2 requires T2 <String T1
  rule toPats(.List) => .KorePatterns
  rule toPats(ListItem(P:KorePattern) L) => `kore'Patterns`(P, toPats(L))
  rule toPats(ListItem(_) L) => toPats(L) [owise]

  // One operand at a binary alias (kk:t691-assoc-chain (1)(e)): \left-assoc{}(F(P1)) and
  // \right-assoc{}(F(P1)), F an alias whose left side is two variables, stand for P1, a chain with no
  // application of F, so F is not applied there and the sugar is no stop. The expansion and the
  // recursion walk have the definitions alone, so binary is read of the left side (aliasDef); a
  // valid text's left side is one variable per declared argument sort (kk:t419-alias-sentence 4a,
  // 4b, refused before any expansion), so this agrees with assocHead's reading of the declaration.
  rule oneAtBinAlias(Ad, F:KoreSymbolId, `kore'Patterns`(_:KorePattern, .KorePatterns)) => binAliasDef({Ad:Map [ F ]}:>AliasDef)
    requires F in_keys(Ad)
  rule oneAtBinAlias(_, _, _) => false [owise]
  // Two or more operands at a binary alias (ALIAS): the sugar is its chain of applications of the
  // alias, which the expansion reads ([t691-chain-alias-expand]), so it is no stop either.
  rule chainAtBinAlias(Ad, F:KoreSymbolId, `kore'Patterns`(_:KorePattern, `kore'Patterns`(_:KorePattern, _:KorePatterns))) => binAliasDef({Ad:Map [ F ]}:>AliasDef)
    requires F in_keys(Ad)
  rule chainAtBinAlias(_, _, _) => false [owise]
  rule binAliasDef(aliasDef(_, `kore'Patterns`(_:KorePattern, `kore'Patterns`(_:KorePattern, .KorePatterns)), _)) => true
  rule binAliasDef(_) => false [owise]
  rule [t691-one-operand-alias-expand]: sugarStop(Ad, F:KoreSymbolId, Ps:KorePatterns) => F in_keys(Ad) andBool notBool oneAtBinAlias(Ad, F, Ps) andBool notBool chainAtBinAlias(Ad, F, Ps)

  // Each form rebuilt from its operands read, its sorts at the instance Th.
  rule rebuild(_, _, expsStop(T)) => expStop(T)
  rule rebuild(S:KoreString, _, expl(.List)) => expd(S)
  rule rebuild(`kore'App`(F:KoreSymbolId, Ss:KoreSorts, _:KorePatterns), Th, expl(L))
    => expd(`kore'App`(F, substSorts(Th, Ss), toPats(L)))
  rule rebuild(\top { S:KoreSort } ( ), Th, expl(.List)) => expd(\top { substSort(Th, S) } ( ))
  rule rebuild(\bottom { S:KoreSort } ( ), Th, expl(.List)) => expd(\bottom { substSort(Th, S) } ( ))
  rule rebuild(\not { S:KoreSort } ( _:KorePattern ), Th, expl(ListItem(P:KorePattern)))
    => expd(\not { substSort(Th, S) } ( P ))
  rule rebuild(\and { S:KoreSort } ( _:KorePatterns ), Th, expl(L)) => expd(\and { substSort(Th, S) } ( toPats(L) ))
  rule rebuild(\or { S:KoreSort } ( _:KorePatterns ), Th, expl(L)) => expd(\or { substSort(Th, S) } ( toPats(L) ))
  rule rebuild(\implies { S:KoreSort } ( _:KorePattern , _:KorePattern ), Th, expl(ListItem(P:KorePattern) ListItem(Q:KorePattern)))
    => expd(\implies { substSort(Th, S) } ( P , Q ))
  rule rebuild(\iff { S:KoreSort } ( _:KorePattern , _:KorePattern ), Th, expl(ListItem(P:KorePattern) ListItem(Q:KorePattern)))
    => expd(\iff { substSort(Th, S) } ( P , Q ))
  rule rebuild(\exists { S:KoreSort } ( `kore'ElemVar`(X:KoreId, T:KoreSort) , _:KorePattern ), Th, expl(ListItem(P:KorePattern)))
    => expd(\exists { substSort(Th, S) } ( `kore'ElemVar`(X, substSort(Th, T)) , P ))
  rule rebuild(\forall { S:KoreSort } ( `kore'ElemVar`(X:KoreId, T:KoreSort) , _:KorePattern ), Th, expl(ListItem(P:KorePattern)))
    => expd(\forall { substSort(Th, S) } ( `kore'ElemVar`(X, substSort(Th, T)) , P ))
  rule rebuild(\mu { } ( `kore'SetVar`(X:KoreSetVarId, T:KoreSort) , _:KorePattern ), Th, expl(ListItem(P:KorePattern)))
    => expd(\mu { } ( `kore'SetVar`(X, substSort(Th, T)) , P ))
  rule rebuild(\nu { } ( `kore'SetVar`(X:KoreSetVarId, T:KoreSort) , _:KorePattern ), Th, expl(ListItem(P:KorePattern)))
    => expd(\nu { } ( `kore'SetVar`(X, substSort(Th, T)) , P ))
  rule rebuild(\ceil { S1:KoreSort , S2:KoreSort } ( _:KorePattern ), Th, expl(ListItem(P:KorePattern)))
    => expd(\ceil { substSort(Th, S1) , substSort(Th, S2) } ( P ))
  rule rebuild(\floor { S1:KoreSort , S2:KoreSort } ( _:KorePattern ), Th, expl(ListItem(P:KorePattern)))
    => expd(\floor { substSort(Th, S1) , substSort(Th, S2) } ( P ))
  rule rebuild(\equals { S1:KoreSort , S2:KoreSort } ( _:KorePattern , _:KorePattern ), Th, expl(ListItem(P:KorePattern) ListItem(Q:KorePattern)))
    => expd(\equals { substSort(Th, S1) , substSort(Th, S2) } ( P , Q ))
  rule rebuild(\in { S1:KoreSort , S2:KoreSort } ( _:KorePattern , _:KorePattern ), Th, expl(ListItem(P:KorePattern) ListItem(Q:KorePattern)))
    => expd(\in { substSort(Th, S1) , substSort(Th, S2) } ( P , Q ))
  rule rebuild(\next { S:KoreSort } ( _:KorePattern ), Th, expl(ListItem(P:KorePattern)))
    => expd(\next { substSort(Th, S) } ( P ))
  rule rebuild(\rewrites { S:KoreSort } ( _:KorePattern , _:KorePattern ), Th, expl(ListItem(P:KorePattern) ListItem(Q:KorePattern)))
    => expd(\rewrites { substSort(Th, S) } ( P , Q ))
  rule rebuild(\dv { S:KoreSort } ( V:KoreString ), Th, expl(.List)) => expd(\dv { substSort(Th, S) } ( V ))
  rule rebuild(\left-assoc { } ( `kore'App`(F:KoreSymbolId, Ss:KoreSorts, _:KorePatterns) ), Th, expl(L))
    => expd(\left-assoc { } ( `kore'App`(F, substSorts(Th, Ss), toPats(L)) ))
  rule rebuild(\right-assoc { } ( `kore'App`(F:KoreSymbolId, Ss:KoreSorts, _:KorePatterns) ), Th, expl(L))
    => expd(\right-assoc { } ( `kore'App`(F, substSorts(Th, Ss), toPats(L)) ))
  rule rebuild(_, _, _) => expStop(ticketUnbuilt()) [owise]

  // A one-operand chain read as its operand (kk:t691-assoc-chain (1)(e)). The construct is a
  // notation for its chain ((1)(a), (b)), and the chain of one operand is that operand, so a valid
  // text's theory and its start hold \left-assoc{}(foo(P1)) and \right-assoc{}(foo(P1)), foo a symbol
  // or an alias declared binary (assocHead, as sortOf reads it), as P1. They are read so at the verdict
  // (verdict(pass, ..)), after every alias is expanded, since an alias's right side may hold one; so
  // no reader of <rules>, <stated> or <start> meets such a chain. At an alias head the expansion keeps
  // the chain with its operand expanded and the alias not applied (sugarStop), so it is read here
  // as at a symbol head. Since ASSOCSTR a chain of two or more operands at a binary head is read so
  // too, as its chain (chainRead). A chain sortOf does not read (a head of another arity) is left as
  // written: in an axiom its ticket is the
  // verdict's already, and at the start stepFrom's sortChecked answers it. A chain whose head is
  // judged as the bare application (bareHead) is never in a valid text's axioms, which that
  // application's fault refuses first; at the start it is left as written, and sortChecked answers
  // the fault as it would the bare application's. An axiom or a start with
  // no one-operand chain is kept as it is (oneChainIn), so a text without one is read as before.
  // The other forms are rebuilt from their operands read (rebuild, at no instance).
  rule oneReadAll(_, .List) => .List
  rule oneReadAll(Ns, ListItem(axiom { Vs:KoreSortVars } P:KorePattern As:KoreAttrs) L)
    => ListItem(axiom { Vs } oneRead(Ns, P) As) oneReadAll(Ns, L)
  rule oneReadAll(Ns, ListItem(S) L) => ListItem(S) oneReadAll(Ns, L) [owise]
  // PATWALK: oneChainIn(P) is asked once, one rule per value (ANDSC3's second form); a rule pair
  // requiring it and its negation walked P twice at every axiom with no one-operand chain.
  rule oneRead(Ns, P:KorePattern) => oneReadBy(oneChainIn(P), Ns, P)
  rule oneReadBy(true, Ns, P:KorePattern) => oneReadAt(Ns, P)
  rule oneReadBy(false, _, P:KorePattern) => P
  rule oneReadAt(Ns, \left-assoc { } ( `kore'App`(F:KoreSymbolId, Ss:KoreSorts, `kore'Patterns`(P:KorePattern, .KorePatterns)) ))
    => oneHead(Ns, assocHead(Ns, F, Ss), \left-assoc { } ( `kore'App`(F, Ss, `kore'Patterns`(P, .KorePatterns)) ), P)
  rule oneReadAt(Ns, \right-assoc { } ( `kore'App`(F:KoreSymbolId, Ss:KoreSorts, `kore'Patterns`(P:KorePattern, .KorePatterns)) ))
    => oneHead(Ns, assocHead(Ns, F, Ss), \right-assoc { } ( `kore'App`(F, Ss, `kore'Patterns`(P, .KorePatterns)) ), P)
  rule oneReadAt(_, `kore'ElemVar`(X:KoreId, S:KoreSort)) => `kore'ElemVar`(X, S)
  rule oneReadAt(_, `kore'SetVar`(X:KoreSetVarId, S:KoreSort)) => `kore'SetVar`(X, S)
  rule oneReadAt(Ns, \mu { } ( V:KoreSetVar , P:KorePattern )) => muRead(Ns, V, P)
  rule oneReadAt(Ns, \nu { } ( V:KoreSetVar , P:KorePattern )) => nuRead(Ns, V, P)
  rule oneReadAt(Ns, P:KorePattern) => oneBuilt(rebuild(P, .Map, oneReadList(Ns, subPatterns(P))), P) [owise]
  // A fixpoint at the identity body (kk:t690-mu-nu-meaning (2), settled at a monotone body; SMALLI3).
  // The body @X:T is monotone in @X: the function it gives on the subsets of T's carrier is the
  // identity, A to A, and A included in B gives A included in B. Every subset is a fixed point of
  // the identity, so the least is the empty set and the greatest the whole carrier: \mu{}(@X:T,
  // @X:T) denotes what \bottom{T}() denotes, at every valuation, and \nu{}(@X:T, @X:T) what
  // \top{T}() denotes. The two are read so in the theory and the start, after the aliases are
  // expanded (an alias's right side may hold one), and every reader after this one meets \bottom or
  // \top. Any other fixpoint is left as written, its parts read; its ticket is the verdict's already.
  rule [t690-mu-identity-read]: muRead(_, `kore'SetVar`(X:KoreSetVarId, T:KoreSort), P:KorePattern) => \bottom { T } ( )
    requires identityBody(`kore'SetVar`(X, T), P)
  rule muRead(Ns, V:KoreSetVar, P:KorePattern) => oneBuilt(rebuild(\mu { } ( V , P ), .Map, oneReadList(Ns, ListItem(P))), \mu { } ( V , P ))
    requires notBool identityBody(V, P)
  rule [t690-nu-identity-read]: nuRead(_, `kore'SetVar`(X:KoreSetVarId, T:KoreSort), P:KorePattern) => \top { T } ( )
    requires identityBody(`kore'SetVar`(X, T), P)
  rule nuRead(Ns, V:KoreSetVar, P:KorePattern) => oneBuilt(rebuild(\nu { } ( V , P ), .Map, oneReadList(Ns, ListItem(P))), \nu { } ( V , P ))
    requires notBool identityBody(V, P)
  // A chain of two or more operands at a binary head is read as the chain it stands for
  // (kk:t691-assoc-chain (1)(a)-(d), chainOf), whose operands are read in turn; at any other head it
  // is left as written, as at one operand (ASSOCSTR).
  rule oneReadAt(Ns, \left-assoc { } ( `kore'App`(F:KoreSymbolId, Ss:KoreSorts, `kore'Patterns`(P:KorePattern, `kore'Patterns`(Q:KorePattern, Ps:KorePatterns))) ))
    => chainRead(Ns, assocHead(Ns, F, Ss), \left-assoc { } ( `kore'App`(F, Ss, `kore'Patterns`(P, `kore'Patterns`(Q, Ps))) ))
  rule oneReadAt(Ns, \right-assoc { } ( `kore'App`(F:KoreSymbolId, Ss:KoreSorts, `kore'Patterns`(P:KorePattern, `kore'Patterns`(Q:KorePattern, Ps:KorePatterns))) ))
    => chainRead(Ns, assocHead(Ns, F, Ss), \right-assoc { } ( `kore'App`(F, Ss, `kore'Patterns`(P, `kore'Patterns`(Q, Ps))) ))
  rule [t691-chain-read]: chainRead(Ns, binHead(_, _, _), Q:KorePattern) => oneReadAt(Ns, chainOf(Q))
  rule chainRead(_, noBinHead, Q:KorePattern) => Q
  rule chainRead(_, bareHead(_, _), Q:KorePattern) => Q   // only a faulty start: stepFrom's sortChecked answers it
  rule [t691-one-operand-read]: oneHead(Ns, binHead(_, _, _), _, P:KorePattern) => oneReadAt(Ns, P)
  rule oneHead(_, noBinHead, Q:KorePattern, _) => Q
  rule oneHead(_, bareHead(_, _), Q:KorePattern, _) => Q   // only a faulty start: stepFrom's sortChecked answers it
  rule oneBuilt(expd(Q:KorePattern), _) => Q
  rule oneBuilt(_, P:KorePattern) => P [owise]   // no form rebuild leaves unbuilt reaches here
  rule oneReadList(_, .List) => expl(.List)
  rule oneReadList(Ns, ListItem(P:KorePattern) L) => expCons(expd(oneReadAt(Ns, P)), oneReadList(Ns, L))
  rule oneReadList(_, _) => expsStop(ticketUnbuilt()) [owise]
  rule oneChainIn(\left-assoc { } ( `kore'App`(_:KoreSymbolId, _:KoreSorts, `kore'Patterns`(_:KorePattern, _:KorePatterns)) )) => true
  rule oneChainIn(\right-assoc { } ( `kore'App`(_:KoreSymbolId, _:KoreSorts, `kore'Patterns`(_:KorePattern, _:KorePatterns)) )) => true
  rule oneChainIn(\mu { } ( V:KoreSetVar , P:KorePattern )) => identityBody(V, P) orBool oneChainIn(P)
  rule oneChainIn(\nu { } ( V:KoreSetVar , P:KorePattern )) => identityBody(V, P) orBool oneChainIn(P)
  rule oneChainIn(P:KorePattern) => oneChainAny(subPatterns(P)) [owise]
  rule oneChainAny(.List) => false
  rule oneChainAny(ListItem(P:KorePattern) L) => oneChainIn(P) orBool oneChainAny(L)
  rule oneChainAny(ListItem(_) L) => oneChainAny(L) [owise]

  // The names free in P (an element variable's KoreId, a set variable's KoreSetVarId); B, the
  // names bound around it (freeVars's walk).
  rule freeNames(P:KorePattern, B) => freeNamesAt(varAt(P), P, B)
  rule freeNamesAt(isVar(X:KItem, _), _, B) => SetItem(X) requires notBool X in B
  rule freeNamesAt(isVar(X:KItem, _), _, B) => .Set requires X in B
  rule freeNamesAt(bindsVar(X:KItem, _), P:KorePattern, B) => freeNamesAll(subPatterns(P), B |Set SetItem(X))
  rule freeNamesAt(notVar, P:KorePattern, B) => freeNamesAll(subPatterns(P), B)
  rule freeNamesAll(.List, _) => .Set
  rule freeNamesAll(ListItem(P:KorePattern) L, B) => freeNames(P, B) |Set freeNamesAll(L, B)
endmodule
