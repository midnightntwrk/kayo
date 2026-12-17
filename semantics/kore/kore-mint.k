requires "kore-decls.k"

module KORE-NATIVE-MINT
  imports KORE-NATIVE-DECLS

  // ---------------------------------------------------------------- MINTSLICE: machine integers, MInt{W}
  //
  // native/HOOK-PLAN.md section 6.2, MINT. The sort: a sort application with one argument whose sort
  // is declared with hook{}("MINT.MInt") is MInt at that instance (domainSort, above; t405 [ruling.kore]
  // (1), the key is the attribute; kk:t454-sort-parametric-hook-signature, MInt{N} the sort of width
  // N, the test per instance). A literal marks its sort's width: a KORE sort argument X at which MInt
  // literals of one suffix sit writes that suffix's width (t454 (6), kk:t427-mint-literal-width (4)),
  // so a value's width is its literal's suffix. t454 rules no other case ((4)): which width a sort
  // that no literal marks writes is kk:t800-mint-kore-width's point, decided by-name. A literal at a
  // sort whose name writes another numeral is kk:t829-mint-literal-suffix-against-marks's point,
  // decided marks-width: no literal of the sort (rules t829-marks-width-no-literal and
  // t800-mint-width-by-name, below); at a name t800 (8) leaves unruled (Sort08) it answers
  // ticketMIntWidth (rule t800-mint-marks-part).
  //
  // The values (t427 (1)): MInt{N}'s values are the machine integers of N bits, each read as one
  // unsigned and one signed integer (MInt2Unsigned, MInt2Signed; domains.md:2911-2915). A value is held
  // as dvLitMInt(N, U): N the width, U its unsigned reading, 0 <= U < 2^N, which names it among the
  // machine integers of N bits; its signed reading is the host's MInt2Signed (below).
  //
  // The literals (t427 (2), (3)): a \dv's decoded string is read as MInt's token, an Int literal V
  // (an optional sign and decimal digits, read as intLit reads one: t405 reason (11)) then p or P
  // then the width's decimal digits N (domains.md:2878-2882, 2890-2891). Any other string is no
  // literal (dvLitNone, as at Int). Where 0 <= V and 2V < 2^N the signed and the unsigned reading
  // both give V (t427 (2)), so the literal is the machine integer whose unsigned reading is V under
  // every reading. Elsewhere (V < 0, or 2V >= 2^N) the literal is out of range under at least one
  // account of "value": kk:t427-mint-literal-width's point, decided by the registry (parameter
  // mint-literal-out-of-range, default residue): the machine integer whose unsigned reading is V
  // modulo 2^N. Under the account under which a half-range literal (-1p8, 255p8) is in range, its
  // machine integer is that residue too, so one rule serves the whole point.
  // The facts (t427 (2): each literal one machine integer): a literal is one element; two literals of
  // one width are one element where their residues agree and apart where they differ (dvMatch,
  // litMatch). Two literals of different widths at one sort are t427 (4)'s unruled point (a \dv whose
  // suffix differs from its sort's width): ticketMIntWidth (widthsPart). One whose suffix differs
  // from the width the sort's own marks write is no literal of the sort (t829's marks-width;
  // t829-marks-width-no-literal), save at t800 (8)'s unruled spelling (t800-mint-marks-part).
  // The way back writes one spelling per value: "<U>p<N>", U's decimal numeral and a lowercase p
  // (mintDv); any spelling of the value is a literal of it.
  rule litOf(At, S:KoreSort, L:KoreString) => mintMarked(At, S, mintDec(decodeLit(unquote(kstring(L))))) requires domainSort(At, S, "MINT.MInt")
  rule mintDec(decOk(T)) => mintLit(T)
  rule mintDec(decBad) => dvLitEsc
  rule mintLit(T) => dvLitNone requires T ==String ""   // tested before findString at index 0 (H0b)
  rule mintLit(T) => mintLitAt(#if findString(T, "p", 0) >=Int 0 #then findString(T, "p", 0) #else findString(T, "P", 0) #fi, T)
    requires T =/=String ""
  rule mintLitAt(K, _) => dvLitNone requires K <Int 0
  rule mintLitAt(K, T) => mintLitOf(intLit(substrString(T, 0, K)), substrString(T, K +Int 1, lengthString(T))) requires K >=Int 0
  rule mintLitOf(intVal(V), D) => mintIn(String2Int(D), V) requires D =/=String "" andBool digitsOnly(D)
  rule mintLitOf(_, _) => dvLitNone [owise]
  // The allowance (hostMIntWidth): the widths at which kore.k builds the modulus 2^N and a residue
  // of N bits. A residue's datum has N bits and its one spelling (mintDv) about 0.3 N decimal digits,
  // and each host operation on it is charged by its size (the gate's poll unit: an Int hook per 256
  // bits, a String hook per 64 characters), so a value of N bits costs polls in proportion to N
  // wherever it is built, written and read back, however short the literal written in the text
  // ("-1pN"): no rule can hold such a value at constant polls. a8's ruling COSTCLASS, extended (blind
  // round 2, B2M-03): a literal's cost may grow with its written length but not with its width beyond
  // that; where that cannot be had, the allowance is the widest width whose worst literal stays under
  // a quarter of the FLOW poll bound (2,007,000), and wider widths ticket. Measured on main 3ba15c0a
  // (gate6), polls against the width N of "-1pN": alone as the start, 0.40 a bit; in an equation's
  // right side, 0.39; in a rewrite's right side, 1.77; in an equation's left argument, 1.59; in a
  // rewrite's left side matched by the same literal in the start, 2.48 for the pair. The last at
  // N = 131072 is 350,264 polls (one run), under 501,750; at 262144 it would pass it. So the allowance
  // is N <= 131072 = 2^17, far below hostIntBits (2^24), the host's own Int bound. Past it the
  // datum is the host-size ticket wherever the run needs the residue, as past hostIntBits before.
  // A literal in range under both readings past the allowance is still the machine integer whose unsigned
  // reading is V (t427 (2)), and mintCommon decides that range by V's bit length against N
  // (magBits), never by building 2^N: held as dvLitMInt(N, V), so its spelling, its match against
  // another literal (U against U) and the census's width are read as at any width (c7783; a8's
  // r16 ruling N3-debt: a host bound excuses a ticket only where the run needs the datum). A hook
  // that takes it computes modulo 2^N, which needs the modulus: litArg's wide rule keeps the
  // host-size ticket there, as does an MInt index (mIdxLit). Out of range at a wide width the
  // residue V modulo 2^N is the unsigned reading kore.k holds, which needs the modulus: dvLitWide,
  // the suffix alone for mintLitWidth (rule mint-wide-literal-common).
  rule hostMIntWidth(N) => 0 <=Int N andBool N <=Int 131072
  // Dispatched by Bool (mintInBy: the allowance, the common range), so V's bit length, an Int hook on
  // N bits, is read once a literal and not once a rule (NUMERIC2, B3M-01).
  rule mintIn(N, V) => mintInBy(hostMIntWidth(N), mintCommon(N, V), N, V) requires N >=Int 0
  rule [mint-wide-literal-common]: mintInBy(false, true, N, V) => dvLitMInt(N, V)
  rule mintInBy(false, false, N, _) => dvLitWide(N)
  rule mintMarked(_, _, dvLitWide(_)) => dvLitTicket(ticketHostSize())
  // In range under both readings (t427 (2)): 0 <= 2V < 2^N, including V = 0 at N = 0.
  rule mintCommon(N, V) => V >=Int 0 andBool magBits(2 *Int V) <=Int N
  rule mintInBy(true, true, N, V) => dvLitMInt(N, V)
  // mint-literal-out-of-range's pick at t427's point, a literal out of range under both readings:
  // kk:t427-mint-literal-width#residue. The same rule gives a half-range literal (-1p8, 255p8) its
  // residue, which kk:t810-mint-carrier (settled) names, no longer t427's point (DEEPREVIEW K105).
  rule [t427-mint-literal-residue]: mintInBy(true, false, N, V) => dvLitMInt(N, V modInt (2 ^Int N))
  // TOTALFIX7 (a8 2026-12-04, every total head defined wherever it can be called): a width below 0.
  // MInt{N}'s values are the machine integers of N bits (t427 (1)), and below 0 bits there are none:
  // no format, so no machine integer, no range and no residue modulo 2^N (2^N being no integer there).
  // A width of 0 keeps its value, 2^0 = 1. Below
  // it the answer is a named ticket, never a literal. DvLit carries one (dvLitTicket), and the one
  // that fits is unsupported:unbuilt (ticketUnbuilt): a case no rule builds, kept so the function is
  // total. No text reaches the rule, so no mutant: mintIn's one caller, mintLitOf, passes the width
  // String2Int(D) of digits alone (digitsOnly(D)), which is never below 0.
  rule mintIn(N, _) => dvLitTicket(ticketUnbuilt()) requires N <Int 0 andBool notBool hostMIntWidth(N)
  rule mintDv(R:KoreSort, N, U) => \dv { R } ( koreString("\"" +String Int2String(U) +String "p" +String Int2String(N) +String "\"") )
  rule widthsPart(dvLitMInt(N, _), dvLitMInt(M, _)) => N =/=Int M
  rule widthsPart(_, _) => false [owise]
  // The sort's own marks (kk:t800-mint-kore-width (2)): a width sort X = Sort<D>{}, D decimal digits,
  // marks the numeral D by its name, and X's declaration marks the string M by nat{}("M"). The
  // registry decides t800's point, mint-kore-width, at by-name (rel33b): X writes its name's numeral,
  // and nat writes none (rule t800-mint-width-by-name). Where X's name is Sort followed by a numeral
  // other than the literal's width N in its one spelling (Int2String(N)), the literal's suffix
  // differs from the width X writes: kk:t829-mint-literal-suffix-against-marks's point, decided by
  // the registry (parameter mint-literal-suffix-against-marks, default marks-width): the sort is
  // MInt at the width its marks write, and the literal, of MInt{N} by K's text (t829 (2)), is no
  // literal of it, so its string lies outside the sort's literal language, kk:t815-dv-outside-domain's
  // case (a) (t829 (5)). It is read as any other text that is no literal of its sort (dvLitNone),
  // which t815's decided no-sentence holds as a pattern only the text's own sentences constrain
  // (rule t815-no-sentence-held, section 11; a hook's argument, rule t815-hook-held; at the step's
  // result, section 5a, L3COND, with the sort's witnesses, rule t423-held-dv-mint-wits) (rule
  // t829-marks-width-no-literal). A name spelled with a leading zero or the numeral 0 (Sort08,
  // Sort0) is t800 (8)'s unruled spelling: whether its marks write a width at all is not ruled, so
  // t829's point is not reached there. Where the literal's suffix, in its one spelling Int2String(N),
  // is not the name's digits (5p8 at Sort0 or at Sort08), no value of the \dv is stated, and it
  // answers ticketMIntWidth as a hook's argument (litArg), a fact (litWhy) and an MInt index
  // (mIdxLit) (rule t800-mint-marks-part); as a value by itself it is held as written (dvSpell's
  // owise). Where they are the same digits (0p0 at Sort0), marksPart does not hold (nameMarkAt), so
  // neither rule fires and the literal is read at its suffix's width, 0: under either reading of the
  // name's marks (it writes 0, or none and the literals mark it, t800 (3a)) the sort's width is 0, so
  // the value is the same. Sort08 has no such literal (no suffix spells 08), so 5p8 there tickets
  // though both readings would give 8 too: the ticket is sound, and the spelling Sort08 is not
  // compared by value (blind round 2, B2M-06). A sort whose
  // name is no numeral after Sort (SortEight{} [], SortW{} [nat{}("64")]) is marked by its literals
  // alone (t800 (3a)).
  // mint-literal-suffix-against-marks's pick (kk:t829-mint-literal-suffix-against-marks#marks-width):
  // where X's name writes a width (by-name: a positive numeral with no leading zero) other than the
  // suffix, the \dv is no literal of the sort, t815 (a): dvLitNone.
  rule [t829-marks-width-no-literal]: mintMarked(At, `kore'Sort'App`(_:KoreId, `kore'Sorts`(X:KoreSort, .KoreSorts)), dvLitMInt(N, _))
    => dvLitNone
    requires marksPart(At, X, N) andBool notBool markUnruled(X)
  // t800 (8)'s unruled spelling (Sort08, Sort0): t829's point is not reached; the ticket.
  rule [t800-mint-marks-part]: mintMarked(At, `kore'Sort'App`(_:KoreId, `kore'Sorts`(X:KoreSort, .KoreSorts)), dvLitMInt(N, _))
    => dvLitTicket(ticketMIntWidth())
    requires marksPart(At, X, N) andBool markUnruled(X)
  rule mintMarked(_, _, D) => D [owise]
  rule markUnruled(`kore'Sort'App`(X:KoreId, .KoreSorts)) => nameWidth(idString(X)) ==K rwUnruled
  rule markUnruled(_) => false [owise]
  // mint-kore-width's pick (kk:t800-mint-kore-width#by-name): the width X writes is its name's
  // numeral, whatever its declaration's attributes; nat is a hint that makes X no other sort, so it
  // parts from no literal (natMarkPart is read by the mutants t800-by-nat-taken and t800-rest-taken).
  rule [t800-mint-width-by-name]: marksPart(_, `kore'Sort'App`(X:KoreId, .KoreSorts), N) => nameMarkPart(idString(X), N)
  rule marksPart(_, _, _) => false [owise]   // a sort variable, or a sort with arguments: no mark t800 names
  rule nameMarkPart(T, N) => nameMarkAt(substrString(T, 0, 4), substrString(T, 4, lengthString(T)), N) requires lengthString(T) >Int 4
  rule nameMarkPart(T, _) => false requires lengthString(T) <=Int 4
  rule nameMarkAt(P, D, N) => digitsOnly(D) andBool D =/=String Int2String(N) requires P ==String "Sort"
  rule nameMarkAt(P, _, _) => false requires P =/=String "Sort"
  rule natMarkPart(At, X:KoreId, N) => natMarksPart(attrsAt(At, X), N) requires X in_keys(At)
  rule natMarkPart(At, X:KoreId, _) => false requires notBool X in_keys(At)
  rule natMarksPart(.List, _) => false
  rule natMarksPart(ListItem(A:KoreApp) L, N) => natAttrPart(A, N) orBool natMarksPart(L, N)
  rule natMarksPart(_, _) => false [owise]   // attrList's items are KoreApp: none reaches it
  rule natAttrPart(`kore'App`(F:KoreSymbolId, .KoreSorts, `kore'Patterns`(M:KoreString, .KorePatterns)), N)
    => attrText(M) =/=String Int2String(N)   // the decoded numeral (attrText; COLLWRITE4)
    requires F ==K #token("nat", "KoreId")
  rule natAttrPart(_, _) => false [owise]
  // A hook whose MInt is its result and which no MInt argument carries the width of (lengthMInt,
  // WIDTHNAME): the width is the one the result sort SortMInt{X}'s parameter X writes, by
  // mint-kore-width's pick (kk:t800-mint-kore-width#by-name, rel33b): X's name, whole, Sort followed by
  // the decimal numeral of a positive integer with no leading zero, whatever its declaration's
  // attributes (rule t800-result-width-by-name). A name that is no numeral after Sort writes no width
  // under by-name (wNone); a numeral with a leading zero or 0 (Sort08, Sort0) is t800 (8)'s unruled
  // spelling (wUnruled). Where X's name writes none, the width is its literals' (MINTCENSUS, sortWidth,
  // below). The hook's value is then computed at the width read (widthValue, at the hook), and
  // encodeH writes it at R; no literal's value is read here, so t800-mint-marks-part's guard is
  // untouched.
  // MINTCENSUS (DEEPREVIEW K119): the width a sort SortMInt{X} writes, read where the attributes are
  // held (sortWidth). kk:t800-mint-kore-width (3a): where an MInt literal with suffix pN is written at
  // SortMInt{X} and the sort's own marks write no other width, X writes N; (4): "So does a sort at
  // which a literal is written", under every reading of its point; kk:t454-sort-parametric-hook-
  // signature [ruling.kore] (4) (settled), the same, wherever the literal is written. So X's name is
  // read first (resultWidth, by-name, decided): where it writes a width, that is X's, and a literal of
  // another suffix is kk:t829-mint-literal-suffix-against-marks's point, decided marks-width, which
  // keeps the marks' width (t829-marks-width-no-literal); where it is t800 (8)'s unruled spelling, the
  // unruled reading stays, as at t800-mint-marks-part. Where it writes none (rwNone: by-name's nat writes
  // none either), the census's literals at X write it (litWidthAt, every axiom of the closure Ax and the
  // start, simplification included, MINTCENSUS in section 16): their one suffix N where they have one (rule
  // t800-literal-marks-width); none where no literal is written at X, as before; and where literals of
  // two suffixes sit at X, which t454 (4), t800 (8) and kk:t427-mint-literal-width (4) leave unruled,
  // the unruled reading (rwUnruled), which answers ticketMIntWidth as rwNone does. The census holds
  // that reading per X already (litWidthJoin, section 16), so no Set is read here.
  // Since the value at a hook is built where no attribute is held (hookValue, encodeH), the width is
  // read after it, at hookBy's three callers (hookApp, silentAt and mintParamAt, each holding the
  // attributes): encodeH gives evAtWidth, the result sort, the hook and its held arguments, and
  // atWidthIn there reads the width and writes the value. Before HOOKSENT hookDecided marked
  // evAtWidth as read through hookBy's false case (its flag true), and atWidthIn then passed the
  // value it wrote through hookDecided. No caller passes hookBy false since HOOKSENT (section 9, at
  // hookBy), so hookDecided is removed, evAtWidth's flag is always false, and atWidthDecided passes
  // the value (the flag's plumbing is left for a later cleanup).
  rule sortWidth(At, S:KoreSort) => sortWidthBy(resultWidth(S), At, S)
  rule [t800-literal-marks-width]: sortWidthBy(rwNone, At, `kore'Sort'App`(_:KoreId, `kore'Sorts`(X:KoreSort, .KoreSorts))) => litWidthAt(At, X)
  rule sortWidthBy(W, _, _) => W [owise]   // X's name writes a width, or an unruled spelling of one; or a sort of no parameter t800 reads
  rule atWidthIn(At, evAtWidth(D, R:KoreSort, H, L)) => atWidthDecided(D, H, encodeH(R, widthValue(H, sortWidth(At, R), L)))
  rule atWidthIn(_, E) => E [owise]
  rule atWidthDecided(false, _, E) => E
  rule encodeH(R:KoreSort, hAtWidth(H, L)) => evAtWidth(false, R, H, L)   // the width read by atWidthIn (MINTCENSUS, above)
  rule [t800-result-width-by-name]: resultWidth(`kore'Sort'App`(_:KoreId, `kore'Sorts`(`kore'Sort'App`(X:KoreId, .KoreSorts), .KoreSorts))) => nameWidth(idString(X))
  rule resultWidth(_) => rwNone [owise]   // a sort variable, or a parameter with arguments: no name t800 reads
  rule nameWidth(T) => nameWidthAt(substrString(T, 0, 4), substrString(T, 4, lengthString(T))) requires lengthString(T) >Int 4
  rule nameWidth(T) => rwNone requires lengthString(T) <=Int 4
  rule nameWidthAt(P, D) => digitsWidth(substrString(D, 0, 1), D) requires P ==String "Sort" andBool digitsOnly(D)
  rule nameWidthAt(_, _) => rwNone [owise]
  rule digitsWidth(F, D) => rwN(String2Int(D)) requires F =/=String "0" andBool digitsOnly(D) andBool D =/=String ""
  rule digitsWidth(F, _) => rwUnruled requires F ==String "0"
  rule digitsWidth(_, _) => rwNone [owise]
  // No width, or an unruled spelling of one: t800 (8) (and, at a name with no numeral, kk:t207-hook-result-sort
  // (7)'s point) leaves the value unstated, ticketMIntWidth; a width kore.k writes as no sort, ticketMIntHostWidth.
  rule widthValue(_, rwNone, _) => hTicket(ticketMIntWidth())
  rule widthValue(_, rwUnruled, _) => hTicket(ticketMIntWidth())
  rule litWhy(dvLitMInt(_, _)) => noWhy
  rule litWhy(dvLitTicket(T)) => why(unsupported(T))
  rule dvValue(dvLitTicket(T), _, _) => evStop(unsupported(T)) requires T ==String ticketHostSize()
  // An MInt literal's one spelling (dvSpell, section 11): mintDv's "<U>p<N>", U the unsigned reading
  // of its machine integer, a lowercase p, N the width. The reader holds a literal by (N, U) alone
  // (dvLitMInt; a spelling, a letter case, leading zeros, a sign and a residue are not kept), and
  // two literals of one width are one element exactly where their U agree (dvMatch), so each
  // element of MInt{N} has one spelling; mintDv's text reads back as dvLitMInt(N, U) (U in range,
  // mintIn's first rule) at a width inside the host's allowance, and past it where 2U < 2^N
  // (mint-wide-literal-common); past it, a U with 2^(N-1) <= U < 2^N (which t526-wide-in-range and
  // t456-size-any-width may write) reads back as dvLitWide, the host-size ticket: the value written is
  // right, its reading back is the N3 debt PRE-HS2-06 (r16/pre-hostsize2) names. Such a U has more
  // than 2^17 bits since the allowance was lowered (B2M-03, above), so a text that writes an Int of
  // about 40,000 digits or more can reach it within the poll bound; the reading back is then the
  // ticket, sound and less than the value (N3 debt, no longer unreachable). So "003P8", "3p8" and "259p8" are one \dv, "3p8", wherever kore.k keeps one
  // (canonDv where it reads a sentence, dvValue where a step writes one). A literal the sort's marks
  // part from (dvLitNone) or one answering a ticket (t800-mint-marks-part, a width past the host)
  // states no element here and is held (dvSpell's owise).
  rule dvSpell(dvLitMInt(N, U), S:KoreSort, _) => mintDv(S, N, U)
  rule litArg(dvLitMInt(N, U), hargs(L)) => hargs(ListItem(hMInt(N, U)) L) requires hostMIntWidth(N)
  // A literal at a width past the host's allowance (mint-wide-literal-common): the MINT hooks compute
  // modulo 2^N or read the signed value U - 2^N, so the hook's run needs the modulus, the host-size
  // ticket, the one a wide literal answered at every hook before it was held (dvLitWide).
  rule litArg(dvLitMInt(N, _), hargs(_)) => hargsStop(unsupported(ticketHostSize())) requires notBool hostMIntWidth(N)
  // A hook's argument whose literal answers a ticket (t800-mint-marks-part) stops the hook with it
  // (hargsStop, hookBy), after an argument that is no \dv or no literal (hargsNoDv, hargsNoLit),
  // whatever the order of the arguments.
  rule litArg(dvLitTicket(T), hargs(_)) => hargsStop(unsupported(T))
  rule litArg(D:DvLit, hargsStop(A:Answer)) => stopArg(litArg(D, hargs(.List)), A)
  rule stopArg(hargsNoLit, _) => hargsNoLit
  rule stopArg(hargsHeld, _) => hargsHeld   // KDADDLIT (section 11): the application held
  rule stopArg(_, A:Answer) => hargsStop(A) [owise]
  rule encodeH(R:KoreSort, hMInt(N, U)) => vals(ListItem(mintDv(R, N, U)))
  // A declaration without sort parameters at a sort whose width is unruled (a8's ruling on DEEPREVIEW
  // Q35, (c); blind round 2, B2M-01). A MINT hook, or one of BYTES's MInt variants (mintParamSig covers both), the table reads at one width (msig, and round's
  // hsig: mintParamSig) declared without sort parameters is the instance of the library's {Width}
  // declaration at its own sorts (kk:t454-sort-parametric-hook-signature (1)), and t454 (2) tests it
  // by those sorts. Where an MInt place of it is SortMInt{X}, X's name writing no width and MInt
  // literals of two suffixes sitting at SortMInt{X} (the census's rwUnruled, MINTCENSUS, section 16:
  // paramUnruled), t454 [ruling.kore] (4) gives X a width at each suffix and rules no signature there,
  // and t800 (8), t829 (9) and kk:t427-mint-literal-width (4) leave it open. So whether the hook states
  // a value at this signature is the unruled point, the same one the declaration with sort parameters
  // meets at that instance (rule t454-instance-width-unruled, section 16), and a width per application,
  // read from the operand's suffix, is no sentence's: ticketMIntWidth, before any argument is read or
  // the host is called. hookArgsOf is where every reader of a hook's value takes F's arguments
  // (hookApp, headHValAt, hookUnnamedAt, pastRdBy, silentAt, mintParamAt, printHeadAt and the hookPastBy caller), so each meets the guard;
  // the declaration test is declUnruled's at no sort arguments (instOf's theta(.Map)), which holds of
  // no declaration with sort parameters (paramCount), so mintParamAt and silentAt keep their own.
  // The hook family is tested first, so other hooks pay one hookSig read.
  rule [t454-plain-width-unruled]: hookArgsOf(facts(_, _, _, At, Sy), F:KoreSymbolId, H, _:KorePatterns) => hargsStop(unsupported(ticketMIntWidth()))
    requires mintParamSig(hookSig(H)) andThenBool declUnruled(At, Sy:Map [ F ] orDefault F, .KoreSorts) [priority(45)]

  // The hooks' signatures (t454): each MINT hook at {Width} is stated at every instance, so a
  // declaration passes where its sorts are an instance of the library's (domains.md:2906-3041): each
  // place the library writes MInt{Width} a sort hooked MINT.MInt with one argument, all of them one
  // sort (one instance, t454 (4)), each other place by its sort hook (msig, mintOne). A declaration
  // with sort parameters is read at each instance by the same test (section 16, MINTWIDTH, rule
  // t454-mint-instance).
  rule sigPasses(At, sym(.KoreSortVars, As:KoreSorts, R:KoreSort, _), msig(Ds, D))
    => domainSort(At, R, D) andBool sortsAre(At, As, Ds) andBool size(mintSorts(At, `kore'Sorts`(R, As))) <=Int 1
  rule mintSorts(_, .KoreSorts) => .Set
  rule mintSorts(At, `kore'Sorts`(S:KoreSort, Ss:KoreSorts)) => SetItem(S) mintSorts(At, Ss) requires domainSort(At, S, "MINT.MInt") andBool notBool S in mintSorts(At, Ss)
  rule mintSorts(At, `kore'Sorts`(_:KoreSort, Ss:KoreSorts)) => mintSorts(At, Ss) [owise]
  rule hookSig("MINT.bitwidth") => msig(ListItem("MINT.MInt"), "INT.Int")
  rule hookSig("MINT.svalue")   => msig(ListItem("MINT.MInt"), "INT.Int")
  rule hookSig("MINT.uvalue")   => msig(ListItem("MINT.MInt"), "INT.Int")
  rule hookSig("MINT.and")      => msig(ListItem("MINT.MInt") ListItem("MINT.MInt"), "MINT.MInt")
  rule hookSig("MINT.xor")      => msig(ListItem("MINT.MInt") ListItem("MINT.MInt"), "MINT.MInt")
  rule hookSig("MINT.or")       => msig(ListItem("MINT.MInt") ListItem("MINT.MInt"), "MINT.MInt")
  rule hookSig("MINT.udiv")     => msig(ListItem("MINT.MInt") ListItem("MINT.MInt"), "MINT.MInt")
  rule hookSig("MINT.urem")     => msig(ListItem("MINT.MInt") ListItem("MINT.MInt"), "MINT.MInt")
  rule hookSig("MINT.sdiv")     => msig(ListItem("MINT.MInt") ListItem("MINT.MInt"), "MINT.MInt")
  rule hookSig("MINT.srem")     => msig(ListItem("MINT.MInt") ListItem("MINT.MInt"), "MINT.MInt")
  rule hookSig("MINT.eq")       => msig(ListItem("MINT.MInt") ListItem("MINT.MInt"), "BOOL.Bool")
  rule hookSig("MINT.ne")       => msig(ListItem("MINT.MInt") ListItem("MINT.MInt"), "BOOL.Bool")
  rule hookSig("MINT.ult")      => msig(ListItem("MINT.MInt") ListItem("MINT.MInt"), "BOOL.Bool")
  rule hookSig("MINT.ule")      => msig(ListItem("MINT.MInt") ListItem("MINT.MInt"), "BOOL.Bool")
  rule hookSig("MINT.ugt")      => msig(ListItem("MINT.MInt") ListItem("MINT.MInt"), "BOOL.Bool")
  rule hookSig("MINT.uge")      => msig(ListItem("MINT.MInt") ListItem("MINT.MInt"), "BOOL.Bool")
  rule hookSig("MINT.slt")      => msig(ListItem("MINT.MInt") ListItem("MINT.MInt"), "BOOL.Bool")
  rule hookSig("MINT.sle")      => msig(ListItem("MINT.MInt") ListItem("MINT.MInt"), "BOOL.Bool")
  rule hookSig("MINT.sgt")      => msig(ListItem("MINT.MInt") ListItem("MINT.MInt"), "BOOL.Bool")
  rule hookSig("MINT.sge")      => msig(ListItem("MINT.MInt") ListItem("MINT.MInt"), "BOOL.Bool")

  // The values (domains.md:2903-2915, 2975-2997, 3024-3041) are the host's: kore.k imports MINT and
  // applies each hook's own K operation inside one application (HOOK-PLAN section 1, rule 5): the
  // held arguments are made host MInts at their width, the operation is applied, and its result is
  // read back at once (an MInt by MInt2Unsigned into hMInt; an Int or a Bool as it is). No host MInt
  // leaves the application. kore.k computes none of these operations in K: no catalogue entry shows a
  // convention dispute inside bitwidth, the two readings, &MInt, xorMInt, |MInt, the comparisons or
  // the four divisions where K's text states their value (a8, 2026-11-28: a function is computed in
  // K only where its entry shows such a dispute).
  //
  // The widths: an implementation limit of kore.k's, not a point of the theory. The host call needs
  // the width written as a sort: a host MInt is at a sort MInt{N} written in kore.k's own text, and a
  // rule over {Width} is instantiated only at the sorts written there, never at a width read at run
  // time. So the host is applied at the widths kore.k writes as sorts: 8, the width of domains.md's
  // example (2882), 64 and 256, the widths its remarks name (2931, 2980), and 13, which c345 applies
  // (SMALLI3, below), each with every row of the table (mintAt8, mintAt64, mintAt256, mintAt13); and,
  // for roundMInt alone, 4 and 16, its pairs' other widths (mr8to4, mr8to16, mr16to8, mi16; MINTHOST,
  // below) (a8, 2026-11-28: every width the corpus uses gets an instance). At any other width a hook
  // the host computes answers ticketMIntHostWidth (mint1's, mint2's and mintRoundAt's owise), which is
  // open work, never coverage: one more instance per width closes it there, never a K computation and
  // never a wider width's. The values kore.k computes on Int, with no host MInt, are width-generic
  // inside the allowance (hostMIntWidth): a zero divisor (mintDivZero), a negative signed operand of
  // /sMInt and %sMInt (t828, mintOp) and Int2MInt's residue (t526-int-to-mint-residue).
  // Where kdparam's walk reads the width from the sort argument (t454's instance, SortM{W}), the width
  // it reads selects the instance.
  //
  // The bridge. A held value is (N, U), U its unsigned reading. Its host value is Int2MInt(U) at width
  // N, taken only where MInt2Unsigned of it is U (mint1, mint2): by MInt2Unsigned's statement
  // (2911-2915) the one machine integer of N bits whose unsigned reading is U is the value held, so
  // the bridge rests on that sentence, not on what Int2MInt's states of an Int at or above 2^(N-1)
  // (kk:t427-mint-literal-width (9) rules no such literal).
  //
  // The guards, each before any host call (rule 2): two operands of different widths in one
  // application (mintBin's second rule) and a declaration whose MInt sort carries literals of two
  // suffixes in the text or the start (rule t454-plain-width-unruled, above; at an instance, rule
  // t454-instance-width-unruled, section 16), which t427 (4) leaves unruled (ticketMIntWidth); a
  // literal whose suffix the sort's name parts from is read by litOf before the hook (t829, t800,
  // above); the four divisions at a zero divisor are
  // kk:t441-mint-division-by-zero's point, the registry's decided default (mintDivZero, below), so no
  // host division is applied at 0; /sMInt and %sMInt at a negative operand are
  // kk:t828-mint-signed-division-negative's (settled: t-division, the residue past the range),
  // computed on Int before any host call (rule t828-mint-signed-division-negative, mintOp), so the
  // host's signed division is applied only where both signed readings are at least 0. The
  // per-width ticketMIntSignedNeg rules below are no longer reached (mint2 never receives a
  // negative signed operand of /sMInt or %sMInt) and stay as a backstop.
  // +MInt, -MInt, *MInt, ~MInt, --MInt and the three shifts are applied on the host since HOOK
  // (2026-12-01; their rows follow the min/max's, below). Int2MInt is read since FEED3, computed on
  // Int at the result sort's width (kk:t526-int-to-mint; rule t526-int-to-mint-residue, below), with
  // no host MInt. ^MInt, the min/max, roundMInt and MInt2Bytes are
  // applied on the host since MINTHOST (krust evaluates MINT.pow, smax, smin, umax, umin, round and
  // MInt2bytes; their host tickets unsupported:mint-host-unevaluated-<hook> are retired, TICKETS.toml).
  // Each entry is settled and shows no dispute inside its function, so by HOOK-PLAN 6.2 (a)'s standing
  // rule the value is the host's, each behind the guards of its entry's domain:
  //   - ^MInt (kk:t561-mint-pow): the power of the unsigned readings modulo 2^N at every argument,
  //     0 ^MInt 0 among them (1); behind the width guard alone (mintBin), at the widths below;
  //   - sMaxMInt, sMinMInt, uMaxMInt, uMinMInt (kk:t560-mint-min-max): the operand of the greater or
  //     the lesser signed or unsigned value, at every argument; behind the width guard alone;
  //   - roundMInt (kk:t562-mint-round): the host's where the two widths differ; where they are one
  //     the text names no value (t562 (4)), decided before any host call (rule
  //     t562-round-same-width-unnamed, below);
  //   - MInt2Bytes (kk:t473-mint-bytes-conversion): the host's at width 256 only; at any other width
  //     no sentence names the Bytes (t473 (2)), a point no sentence describes (hDeclSilent, BYTES1),
  //     decided before any host call.
  // No sentence describes signExtendMInt or Bytes2MInt (domains.md:3057-3067 describe roundMInt alone;
  // kk:t473-mint-bytes-conversion (3), kk:t563-mint-sext (3)): they are read as HOOK-UNDESCRIBED's
  // (section 11, after the unnamed values), with no host call, at the library's own {Width1, Width2}
  // and {Width} declarations too (section 16, KDPARAM), since their value is the same at every instance.
  rule hookValue("MINT.bitwidth", ListItem(hMInt(N, U))) => mint1("MINT.bitwidth", N, U)
  rule hookValue("MINT.uvalue", ListItem(hMInt(N, U))) => mint1("MINT.uvalue", N, U)
  rule hookValue("MINT.svalue", ListItem(hMInt(N, U))) => mint1("MINT.svalue", N, U)
  rule hookValue("MINT.and", L) => mintBin("MINT.and", L)
  rule hookValue("MINT.xor", L) => mintBin("MINT.xor", L)
  rule hookValue("MINT.or", L)  => mintBin("MINT.or", L)
  rule hookValue("MINT.udiv", L) => mintBin("MINT.udiv", L)
  rule hookValue("MINT.urem", L) => mintBin("MINT.urem", L)
  rule hookValue("MINT.sdiv", L) => mintBin("MINT.sdiv", L)
  rule hookValue("MINT.srem", L) => mintBin("MINT.srem", L)
  rule hookValue("MINT.eq", L)  => mintBin("MINT.eq", L)
  rule hookValue("MINT.ne", L)  => mintBin("MINT.ne", L)
  rule hookValue("MINT.ult", L) => mintBin("MINT.ult", L)
  rule hookValue("MINT.ule", L) => mintBin("MINT.ule", L)
  rule hookValue("MINT.ugt", L) => mintBin("MINT.ugt", L)
  rule hookValue("MINT.uge", L) => mintBin("MINT.uge", L)
  rule hookValue("MINT.slt", L) => mintBin("MINT.slt", L)
  rule hookValue("MINT.sle", L) => mintBin("MINT.sle", L)
  rule hookValue("MINT.sgt", L) => mintBin("MINT.sgt", L)
  rule hookValue("MINT.sge", L) => mintBin("MINT.sge", L)
  rule hookValue("MINT.pow", L)  => mintBin("MINT.pow", L)
  rule hookValue("MINT.smax", L) => mintBin("MINT.smax", L)
  rule hookValue("MINT.smin", L) => mintBin("MINT.smin", L)
  rule hookValue("MINT.umax", L) => mintBin("MINT.umax", L)
  rule hookValue("MINT.umin", L) => mintBin("MINT.umin", L)
  rule hookSig("MINT.pow")      => msig(ListItem("MINT.MInt") ListItem("MINT.MInt"), "MINT.MInt")
  rule hookSig("MINT.smax")     => msig(ListItem("MINT.MInt") ListItem("MINT.MInt"), "MINT.MInt")
  rule hookSig("MINT.smin")     => msig(ListItem("MINT.MInt") ListItem("MINT.MInt"), "MINT.MInt")
  rule hookSig("MINT.umax")     => msig(ListItem("MINT.MInt") ListItem("MINT.MInt"), "MINT.MInt")
  rule hookSig("MINT.umin")     => msig(ListItem("MINT.MInt") ListItem("MINT.MInt"), "MINT.MInt")
  // ~MInt, --MInt, +MInt, -MInt, *MInt, <<MInt, >>aMInt and >>lMInt (HOOK, 2026-12-01), each at
  // (MInt{W}) : MInt{W} or (MInt{W}, MInt{W}) : MInt{W} (domains.md:3000-3015), applied on the host
  // behind the width guard alone (mint1, mintBin), at the widths below. Each entry is settled and
  // states a value at every argument, so no argument is outside its ruled domain:
  //   - ~MInt (kk:t497-mint-bitwise): bit k of the result is 1 minus bit k of the operand;
  //   - +MInt, -MInt, *MInt, --MInt (kk:t499-mint-result-outside-width): the machine integer
  //     congruent modulo 2^N to the sum, difference, product or negation (wrap), at every argument;
  //   - <<MInt (t499): the one congruent modulo 2^N to u(m) times 2^u(n), N zero bits at u(n) >= N;
  //   - >>aMInt and >>lMInt (kk:t500-mint-right-shifts): the amount u(n), the floor of s(m) / 2^k
  //     (signed reading kept) or of u(m) / 2^k (unsigned), at every k, those at k >= N included.
  // The three shifts are declared function and not total; not being total names no argument
  // without a value (t499 (1), t500 (1)), and the entries state one at each.
  rule [t497-mint-not-host]:   hookSig("MINT.not") => msig(ListItem("MINT.MInt"), "MINT.MInt")
  rule [t499-mint-neg-host]:   hookSig("MINT.neg") => msig(ListItem("MINT.MInt"), "MINT.MInt")
  rule [t499-mint-add-host]:   hookSig("MINT.add") => msig(ListItem("MINT.MInt") ListItem("MINT.MInt"), "MINT.MInt")
  rule [t499-mint-sub-host]:   hookSig("MINT.sub") => msig(ListItem("MINT.MInt") ListItem("MINT.MInt"), "MINT.MInt")
  rule [t499-mint-mul-host]:   hookSig("MINT.mul") => msig(ListItem("MINT.MInt") ListItem("MINT.MInt"), "MINT.MInt")
  rule [t499-mint-shl-host]:   hookSig("MINT.shl") => msig(ListItem("MINT.MInt") ListItem("MINT.MInt"), "MINT.MInt")
  rule [t500-mint-ashr-host]:  hookSig("MINT.ashr") => msig(ListItem("MINT.MInt") ListItem("MINT.MInt"), "MINT.MInt")
  rule [t500-mint-lshr-host]:  hookSig("MINT.lshr") => msig(ListItem("MINT.MInt") ListItem("MINT.MInt"), "MINT.MInt")
  rule hookValue("MINT.not", ListItem(hMInt(N, U))) => mint1("MINT.not", N, U)
  rule hookValue("MINT.neg", ListItem(hMInt(N, U))) => mint1("MINT.neg", N, U)
  rule hookValue("MINT.add", L)  => mintBin("MINT.add", L)
  rule hookValue("MINT.sub", L)  => mintBin("MINT.sub", L)
  rule hookValue("MINT.mul", L)  => mintBin("MINT.mul", L)
  rule hookValue("MINT.shl", L)  => mintBin("MINT.shl", L)
  rule hookValue("MINT.ashr", L) => mintBin("MINT.ashr", L)
  rule hookValue("MINT.lshr", L) => mintBin("MINT.lshr", L)
  // Int2MInt, {Width} MInt{Width} ::= Int2MInt(Int) (domains.md:2926), FEED3. Its MInt is its result
  // alone, so its width W is the one the result sort SortMInt{X}'s parameter writes, by mint-kore-width's
  // pick (kk:t800-mint-kore-width#by-name; resultWidth, hAtWidth and widthValue, as at lengthMInt and
  // roundMInt); at a sort that writes none, widthValue's ticketMIntWidth (t800 (8)), and at an instance
  // of no width PARAM5 reads it (t823). kk:t526-int-to-mint (settled, hook-value): Int2MInt(I) at
  // MInt{W} is the machine integer of W bits congruent to I modulo 2^W, the one whose unsigned value is
  // I's least non-negative residue (rule t526-int-to-mint-residue). It is integer arithmetic on I and
  // W. Past the allowance the residue is written where it is I itself (t526-wide-in-range, c7784).
  rule hookSig("MINT.integer") => msig(ListItem("INT.Int"), "MINT.MInt")
  rule hookValue("MINT.integer", L) => hAtWidth("MINT.integer", L)
  rule [t526-int-to-mint-residue]: widthValue("MINT.integer", rwN(W), ListItem(hInt(I))) => hMInt(W, I modInt (2 ^Int W))
    requires hostMIntWidth(W)
  // Past the host's allowance the residue of 0 <= I < 2^W is I itself, and I < 2^W is magBits(I) <= W,
  // decided without the modulus: the value is written (c7784; a8's r16 ruling N3-debt). Elsewhere the
  // residue's datum is I modulo 2^W, which needs the modulus: the host-size ticket.
  rule [t526-wide-in-range]: widthValue("MINT.integer", rwN(W), ListItem(hInt(I))) => hMInt(W, I)
    requires notBool hostMIntWidth(W) andBool W >=Int 0 andBool I >=Int 0 andBool magBits(I) <=Int W
  rule widthValue("MINT.integer", rwN(W), ListItem(hInt(I))) => hTicket(ticketHostSize())
    requires notBool hostMIntWidth(W) andBool notBool (W >=Int 0 andBool I >=Int 0 andBool magBits(I) <=Int W)
  // roundMInt, {Width1, Width2} MInt{Width1} ::= roundMInt(MInt{Width2}) (domains.md:3059-3066): two
  // width parameters, so its argument and its result are each MInt at an instance of its own (t454,
  // per instance), one sort or two (hsig: each place by its sort hook). It is read at one held MInt.
  // Its result's width W1 is no argument's: it is the one the result sort SortMInt{X}'s parameter
  // writes, by mint-kore-width's pick (kk:t800-mint-kore-width#by-name; resultWidth, as at lengthMInt,
  // hAtWidth and widthValue), and the argument's width W2 its literal's suffix (t454 (6), t427 (4)).
  // kk:t562-mint-round (settled): where W1 < W2 the low W1 bits of m (3059-3061), where W1 > W2 m
  // zero-extended (3061-3063), the host's MINT.round, a library's arithmetic over bits with no dispute
  // inside it, so applied on the host (HOOK-PLAN 6.2 (a)); where W1 = W2 neither sentence speaks, and
  // the text states exactly one value and names none (t562 (4), kk:t14-total-no-equation's shape): the
  // unnamed value, decided before any host call, which would give a value no sentence names (rule
  // t562-round-same-width-unnamed). The host is applied at the pairs of the widths 8, 64 and 256 that
  // mintRoundAt lists (13, written for the other hooks, has no pair), from 8 to 4 and to 16, t562's own points, and from 16 to 8, the low 8 bits of
  // a literal of width 16 at a sort its literals mark as 8 (MINTCENSUS, native/controls/c4080) (round
  // only: no other hook writes 4 or 16); any other pair answers ticketMIntHostWidth.
  rule hookSig("MINT.round") => hsig(ListItem("MINT.MInt"), "MINT.MInt")
  rule hookValue("MINT.round", L) => hAtWidth("MINT.round", L)
  rule widthValue("MINT.round", rwN(W), ListItem(hMInt(N, U))) => mintRound(W, N, U)
  // Existence basis (a8's rulings 2026-12-01 23:50 and 2026-12-02 05:00): t562 (4) needs the
  // application's existence from the text. The rule answers hDeclSilent, which hookApp and mintParamAt
  // decide by the text's own one-value fact (section 9's declSilentEv; a8 2026-12-02 01:40, H2NONE3):
  // a written functional axiom (basis (a)), functional{}() (basis (d)), or function{}() with total{}()
  // on the declaration (basis (e), kk:t465-total-with-function, keyed on the attributes, never on the
  // hook: rule t465-total-function-one-value, extended to hooked symbols by lane HOURSLAND2). Where one
  // is written, the one unnamed value; where none is, t468's rest (t405 (14)). At a sort-parametric
  // instance mintParamAt reads oneValueAt, which does not read basis (e) yet (open: an instance rule
  // beside t397-functional-instance). Alternative: t562-round-same-width-basis-unread (hUnnamed
  // whatever the text writes).
  rule [t562-round-same-width-unnamed]: mintRound(W, N, _) => hDeclSilent requires W ==Int N
  rule mintRound(W, N, U) => mintRoundAt(W, N, U) requires W =/=Int N
  rule mi16(U) => Int2MInt(U)
  rule mr8to4(A) => roundMInt(A)
  rule mr8to16(A) => roundMInt(A)
  rule mr8to64(A) => roundMInt(A)
  rule mr256to64(A) => roundMInt(A)
  rule mr8to256(A) => roundMInt(A)
  rule mr64to256(A) => roundMInt(A)
  rule mr64to8(A) => roundMInt(A)
  rule mr256to8(A) => roundMInt(A)
  rule mr16to8(A) => roundMInt(A)
  rule mintRoundAt(4, 8, U) => hMInt(4, MInt2Unsigned(mr8to4(mi8(U)))) requires MInt2Unsigned(mi8(U)) ==Int U
  rule mintRoundAt(16, 8, U) => hMInt(16, MInt2Unsigned(mr8to16(mi8(U)))) requires MInt2Unsigned(mi8(U)) ==Int U
  rule mintRoundAt(64, 8, U) => hMInt(64, MInt2Unsigned(mr8to64(mi8(U)))) requires MInt2Unsigned(mi8(U)) ==Int U
  rule mintRoundAt(256, 8, U) => hMInt(256, MInt2Unsigned(mr8to256(mi8(U)))) requires MInt2Unsigned(mi8(U)) ==Int U
  rule mintRoundAt(8, 64, U) => hMInt(8, MInt2Unsigned(mr64to8(mi64(U)))) requires MInt2Unsigned(mi64(U)) ==Int U
  rule mintRoundAt(256, 64, U) => hMInt(256, MInt2Unsigned(mr64to256(mi64(U)))) requires MInt2Unsigned(mi64(U)) ==Int U
  rule mintRoundAt(8, 16, U) => hMInt(8, MInt2Unsigned(mr16to8(mi16(U)))) requires MInt2Unsigned(mi16(U)) ==Int U
  rule mintRoundAt(8, 256, U) => hMInt(8, MInt2Unsigned(mr256to8(mi256(U)))) requires MInt2Unsigned(mi256(U)) ==Int U
  rule mintRoundAt(64, 256, U) => hMInt(64, MInt2Unsigned(mr256to64(mi256(U)))) requires MInt2Unsigned(mi256(U)) ==Int U
  rule mintRoundAt(_, _, _) => hTicket(ticketMIntHostWidth()) [owise]
  // MInt2Bytes, {Width} Bytes ::= MInt2Bytes(MInt{Width}) (2933), total, read at one held MInt, its
  // width its literal's suffix (t427 (4)). kk:t473-mint-bytes-conversion (settled): at width 256 its
  // value is the 32 bytes of the word, most significant first (the format clause, 2931), the host's
  // MINT.MInt2bytes, a library's conversion with no dispute inside it, so applied on the host
  // (HOOK-PLAN 6.2 (a); mintBytes256). At any other width no sentence names the Bytes (t473 (2)) and
  // K's declaration is total: a point no sentence describes (hDeclSilent, BYTES1), decided before any
  // host call; declSilentEv (section 9) makes it the unnamed application where the object text writes
  // the symbol's one-value fact (at an instance, oneValueAt's, mintParamAt), else t468's rest.
  rule hookSig("MINT.MInt2bytes") => msig(ListItem("MINT.MInt"), "BYTES.Bytes")
  rule hookValue("MINT.MInt2bytes", ListItem(hMInt(N, U))) => mintBytes256(U) requires N ==Int 256
  rule mintBytes256(U) => hBytes(MInt2Bytes(mi256(U))) requires MInt2Unsigned(mi256(U)) ==Int U
  rule mintBytes256(_) => hTicket(ticketMIntHostWidth()) [owise]
  rule [t473-mint2bytes-width-silent]: hookValue("MINT.MInt2bytes", ListItem(hMInt(N, _))) => hDeclSilent requires N =/=Int 256
  rule mintBin(H, ListItem(hMInt(N, X)) ListItem(hMInt(M, Y))) => mintOp(H, N, X, Y) requires N ==Int M
  rule mintBin(_, ListItem(hMInt(N, _)) ListItem(hMInt(M, _))) => hTicket(ticketMIntWidth()) requires N =/=Int M
  rule mintBin(_, _) => hNone [owise]
  rule mintOp(H, N, X, Y) => mintDivZero(H, N, X) requires isMintDiv(H) andBool Y ==Int 0
  // /sMInt and %sMInt at a nonzero divisor and an operand whose signed reading is negative
  // (2U >= 2^N): kk:t828-mint-signed-division-negative (settled). The operands are read signed
  // (mintSigned, the 2's complement reading, domains.md:2911-2915); the sentences' signs / and %
  // carry t-division, as INT's /Int and %Int item names it (t828 (3); kk:t31-int-division), so the
  // quotient is s(m) /Int s(n), rounded towards zero, and the modulus s(m) %Int s(n), 0 or of the
  // dividend's sign (t828 (4)); the value is the machine integer of N bits whose unsigned reading is
  // the integer's residue modulo 2^N (t828 (5)): at every argument but one that is the machine
  // integer whose signed reading is the integer, and at the least value by -1, whose quotient
  // 2^(N-1) no signed value of N bits is, the least value itself (t828 (5), kk:t499-mint-result-outside-width).
  // Width-generic: no host MInt call, so no width written as a sort is needed.
  rule [t828-mint-signed-division-negative]: mintOp(H, N, X, Y) => mintSDivNeg(H, N, mintSigned(N, X), mintSigned(N, Y))
    requires isMintSDiv(H) andBool Y =/=Int 0 andBool mintSignedNeg(N, X, Y)
  rule mintOp(H, N, X, Y) => mint2(H, N, X, Y) requires notBool (isMintDiv(H) andBool Y ==Int 0) andBool notBool (isMintSDiv(H) andBool mintSignedNeg(N, X, Y))
  rule isMintDiv(H) => H ==String "MINT.udiv" orBool H ==String "MINT.urem" orBool H ==String "MINT.sdiv" orBool H ==String "MINT.srem"
  rule isMintSDiv(H) => H ==String "MINT.sdiv" orBool H ==String "MINT.srem"
  rule mintSignedNeg(N, X, Y) => 2 *Int X >=Int 2 ^Int N orBool 2 *Int Y >=Int 2 ^Int N requires N >=Int 0
  rule mintSigned(N, U) => U requires 2 *Int U <Int 2 ^Int N
  rule mintSigned(N, U) => U -Int 2 ^Int N requires 2 *Int U >=Int 2 ^Int N
  rule mintSDivNeg(H, N, A, B) => hMInt(N, (A /Int B) modInt (2 ^Int N)) requires H ==String "MINT.sdiv" andBool B =/=Int 0 andBool N >=Int 0
  rule mintSDivNeg(H, N, A, B) => hMInt(N, (A %Int B) modInt (2 ^Int N)) requires H ==String "MINT.srem" andBool B =/=Int 0 andBool N >=Int 0
  // A negative width names no machine integer, so no value is built there (hNone, below).
  rule mintSDivNeg(_, _, _, _) => hNone [owise]

  // The instances: Int2MInt at each width kore.k writes as a sort (the bridge, above), and each
  // operation applied there. A width written as no sort here, or a bridge that does not give the held
  // value, answers ticketMIntHostWidth (the host call needs the width written as a sort).
  rule mi8(U) => Int2MInt(U)
  rule mi64(U) => Int2MInt(U)
  rule mi256(U) => Int2MInt(U)
  rule mint1(H, 8, U) => mintAt8(H, mi8(U), mi8(U)) requires MInt2Unsigned(mi8(U)) ==Int U
  rule mint1(H, 64, U) => mintAt64(H, mi64(U), mi64(U)) requires MInt2Unsigned(mi64(U)) ==Int U
  rule mint1(H, 256, U) => mintAt256(H, mi256(U), mi256(U)) requires MInt2Unsigned(mi256(U)) ==Int U
  rule mint1(_, _, _) => hTicket(ticketMIntHostWidth()) [owise]
  rule mint2(H, 8, X, Y) => mintAt8(H, mi8(X), mi8(Y)) requires MInt2Unsigned(mi8(X)) ==Int X andBool MInt2Unsigned(mi8(Y)) ==Int Y
  rule mint2(H, 64, X, Y) => mintAt64(H, mi64(X), mi64(Y)) requires MInt2Unsigned(mi64(X)) ==Int X andBool MInt2Unsigned(mi64(Y)) ==Int Y
  rule mint2(H, 256, X, Y) => mintAt256(H, mi256(X), mi256(Y)) requires MInt2Unsigned(mi256(X)) ==Int X andBool MInt2Unsigned(mi256(Y)) ==Int Y
  rule mint2(_, _, _, _) => hTicket(ticketMIntHostWidth()) [owise]
  // A unary hook reads its first operand (mint1 passes the one value twice).
  // The four divisions take the host's operation only at a nonzero divisor: at 0 the host's operation
  // has no value (kk:t441-mint-division-by-zero, the reading none), and these heads are total. At a zero
  // divisor each width answers what mintOp does (mintDivZero), whatever the dividend's sign; mintOp
  // itself diverts a zero divisor before mint2, so no host call reaches one.
  rule mintAt8("MINT.bitwidth", A, _) => hInt(bitwidthMInt(A))
  rule mintAt8("MINT.uvalue", A, _)   => hInt(MInt2Unsigned(A))
  rule mintAt8("MINT.svalue", A, _)   => hInt(MInt2Signed(A))
  rule mintAt8("MINT.and", A, B)  => hMInt(8, MInt2Unsigned(A &MInt B))
  rule mintAt8("MINT.xor", A, B)  => hMInt(8, MInt2Unsigned(A xorMInt B))
  rule mintAt8("MINT.or", A, B)   => hMInt(8, MInt2Unsigned(A |MInt B))
  rule mintAt8("MINT.eq", A, B)   => hBool(A ==MInt B)
  rule mintAt8("MINT.ne", A, B)   => hBool(A =/=MInt B)
  rule mintAt8("MINT.ult", A, B)  => hBool(A <uMInt B)
  rule mintAt8("MINT.ule", A, B)  => hBool(A <=uMInt B)
  rule mintAt8("MINT.ugt", A, B)  => hBool(A >uMInt B)
  rule mintAt8("MINT.uge", A, B)  => hBool(A >=uMInt B)
  rule mintAt8("MINT.slt", A, B)  => hBool(A <sMInt B)
  rule mintAt8("MINT.sle", A, B)  => hBool(A <=sMInt B)
  rule mintAt8("MINT.sgt", A, B)  => hBool(A >sMInt B)
  rule mintAt8("MINT.sge", A, B)  => hBool(A >=sMInt B)
  rule mintAt8("MINT.udiv", A, B) => hMInt(8, MInt2Unsigned(A /uMInt B)) requires MInt2Unsigned(B) =/=Int 0
  rule mintAt8("MINT.urem", A, B) => hMInt(8, MInt2Unsigned(A %uMInt B)) requires MInt2Unsigned(B) =/=Int 0
  rule mintAt8("MINT.pow", A, B)  => hMInt(8, MInt2Unsigned(A ^MInt B))
  rule mintAt8("MINT.smax", A, B) => hMInt(8, MInt2Unsigned(sMaxMInt(A, B)))
  rule mintAt8("MINT.smin", A, B) => hMInt(8, MInt2Unsigned(sMinMInt(A, B)))
  rule mintAt8("MINT.umax", A, B) => hMInt(8, MInt2Unsigned(uMaxMInt(A, B)))
  rule mintAt8("MINT.umin", A, B) => hMInt(8, MInt2Unsigned(uMinMInt(A, B)))
  rule mintAt8("MINT.not", A, _)  => hMInt(8, MInt2Unsigned(~MInt A))
  rule mintAt8("MINT.neg", A, _)  => hMInt(8, MInt2Unsigned(--MInt A))
  rule mintAt8("MINT.add", A, B)  => hMInt(8, MInt2Unsigned(A +MInt B))
  rule mintAt8("MINT.sub", A, B)  => hMInt(8, MInt2Unsigned(A -MInt B))
  rule mintAt8("MINT.mul", A, B)  => hMInt(8, MInt2Unsigned(A *MInt B))
  rule mintAt8("MINT.shl", A, B)  => hMInt(8, MInt2Unsigned(A <<MInt B))
  rule mintAt8("MINT.ashr", A, B) => hMInt(8, MInt2Unsigned(A >>aMInt B))
  rule mintAt8("MINT.lshr", A, B) => hMInt(8, MInt2Unsigned(A >>lMInt B))
  // CRITMINT (2026-12-04): each width's signed div/rem value rules also state MInt2Unsigned(B) =/=Int 0,
  // which their MInt2Signed(B) >Int 0 already implies (B's signed reading is 0 exactly where its
  // unsigned reading is). Written out, it is the negation of the zero-divisor rule's literal
  // MInt2Unsigned(B) ==Int 0, so the critical-pair check refutes the overlap as written (as CRITPAIR8
  // wrote worseEv's guards); the check does not relate the two readings of one MInt.
  rule mintAt8("MINT.sdiv", A, B) => hMInt(8, MInt2Unsigned(A /sMInt B)) requires MInt2Unsigned(B) =/=Int 0 andBool MInt2Signed(A) >=Int 0 andBool MInt2Signed(B) >Int 0
  rule mintAt8("MINT.srem", A, B) => hMInt(8, MInt2Unsigned(A %sMInt B)) requires MInt2Unsigned(B) =/=Int 0 andBool MInt2Signed(A) >=Int 0 andBool MInt2Signed(B) >Int 0
  rule mintAt8(H, A, B) => hTicket(ticketMIntSignedNeg()) requires (H ==String "MINT.sdiv" orBool H ==String "MINT.srem") andBool MInt2Unsigned(B) =/=Int 0 andBool notBool (MInt2Signed(A) >=Int 0 andBool MInt2Signed(B) >=Int 0)
  rule mintAt8(H, A, B) => mintDivZero(H, 8, MInt2Unsigned(A)) requires isMintDiv(H) andBool MInt2Unsigned(B) ==Int 0
  rule mintAt8(_, _, _) => hNone [owise]
  rule mintAt64("MINT.bitwidth", A, _) => hInt(bitwidthMInt(A))
  rule mintAt64("MINT.uvalue", A, _)   => hInt(MInt2Unsigned(A))
  rule mintAt64("MINT.svalue", A, _)   => hInt(MInt2Signed(A))
  rule mintAt64("MINT.and", A, B)  => hMInt(64, MInt2Unsigned(A &MInt B))
  rule mintAt64("MINT.xor", A, B)  => hMInt(64, MInt2Unsigned(A xorMInt B))
  rule mintAt64("MINT.or", A, B)   => hMInt(64, MInt2Unsigned(A |MInt B))
  rule mintAt64("MINT.eq", A, B)   => hBool(A ==MInt B)
  rule mintAt64("MINT.ne", A, B)   => hBool(A =/=MInt B)
  rule mintAt64("MINT.ult", A, B)  => hBool(A <uMInt B)
  rule mintAt64("MINT.ule", A, B)  => hBool(A <=uMInt B)
  rule mintAt64("MINT.ugt", A, B)  => hBool(A >uMInt B)
  rule mintAt64("MINT.uge", A, B)  => hBool(A >=uMInt B)
  rule mintAt64("MINT.slt", A, B)  => hBool(A <sMInt B)
  rule mintAt64("MINT.sle", A, B)  => hBool(A <=sMInt B)
  rule mintAt64("MINT.sgt", A, B)  => hBool(A >sMInt B)
  rule mintAt64("MINT.sge", A, B)  => hBool(A >=sMInt B)
  rule mintAt64("MINT.udiv", A, B) => hMInt(64, MInt2Unsigned(A /uMInt B)) requires MInt2Unsigned(B) =/=Int 0
  rule mintAt64("MINT.urem", A, B) => hMInt(64, MInt2Unsigned(A %uMInt B)) requires MInt2Unsigned(B) =/=Int 0
  rule mintAt64("MINT.pow", A, B)  => hMInt(64, MInt2Unsigned(A ^MInt B))
  rule mintAt64("MINT.smax", A, B) => hMInt(64, MInt2Unsigned(sMaxMInt(A, B)))
  rule mintAt64("MINT.smin", A, B) => hMInt(64, MInt2Unsigned(sMinMInt(A, B)))
  rule mintAt64("MINT.umax", A, B) => hMInt(64, MInt2Unsigned(uMaxMInt(A, B)))
  rule mintAt64("MINT.umin", A, B) => hMInt(64, MInt2Unsigned(uMinMInt(A, B)))
  rule mintAt64("MINT.not", A, _)  => hMInt(64, MInt2Unsigned(~MInt A))
  rule mintAt64("MINT.neg", A, _)  => hMInt(64, MInt2Unsigned(--MInt A))
  rule mintAt64("MINT.add", A, B)  => hMInt(64, MInt2Unsigned(A +MInt B))
  rule mintAt64("MINT.sub", A, B)  => hMInt(64, MInt2Unsigned(A -MInt B))
  rule mintAt64("MINT.mul", A, B)  => hMInt(64, MInt2Unsigned(A *MInt B))
  rule mintAt64("MINT.shl", A, B)  => hMInt(64, MInt2Unsigned(A <<MInt B))
  rule mintAt64("MINT.ashr", A, B) => hMInt(64, MInt2Unsigned(A >>aMInt B))
  rule mintAt64("MINT.lshr", A, B) => hMInt(64, MInt2Unsigned(A >>lMInt B))
  rule mintAt64("MINT.sdiv", A, B) => hMInt(64, MInt2Unsigned(A /sMInt B)) requires MInt2Unsigned(B) =/=Int 0 andBool MInt2Signed(A) >=Int 0 andBool MInt2Signed(B) >Int 0
  rule mintAt64("MINT.srem", A, B) => hMInt(64, MInt2Unsigned(A %sMInt B)) requires MInt2Unsigned(B) =/=Int 0 andBool MInt2Signed(A) >=Int 0 andBool MInt2Signed(B) >Int 0
  rule mintAt64(H, A, B) => hTicket(ticketMIntSignedNeg()) requires (H ==String "MINT.sdiv" orBool H ==String "MINT.srem") andBool MInt2Unsigned(B) =/=Int 0 andBool notBool (MInt2Signed(A) >=Int 0 andBool MInt2Signed(B) >=Int 0)
  rule mintAt64(H, A, B) => mintDivZero(H, 64, MInt2Unsigned(A)) requires isMintDiv(H) andBool MInt2Unsigned(B) ==Int 0
  rule mintAt64(_, _, _) => hNone [owise]
  rule mintAt256("MINT.bitwidth", A, _) => hInt(bitwidthMInt(A))
  rule mintAt256("MINT.uvalue", A, _)   => hInt(MInt2Unsigned(A))
  rule mintAt256("MINT.svalue", A, _)   => hInt(MInt2Signed(A))
  rule mintAt256("MINT.and", A, B)  => hMInt(256, MInt2Unsigned(A &MInt B))
  rule mintAt256("MINT.xor", A, B)  => hMInt(256, MInt2Unsigned(A xorMInt B))
  rule mintAt256("MINT.or", A, B)   => hMInt(256, MInt2Unsigned(A |MInt B))
  rule mintAt256("MINT.eq", A, B)   => hBool(A ==MInt B)
  rule mintAt256("MINT.ne", A, B)   => hBool(A =/=MInt B)
  rule mintAt256("MINT.ult", A, B)  => hBool(A <uMInt B)
  rule mintAt256("MINT.ule", A, B)  => hBool(A <=uMInt B)
  rule mintAt256("MINT.ugt", A, B)  => hBool(A >uMInt B)
  rule mintAt256("MINT.uge", A, B)  => hBool(A >=uMInt B)
  rule mintAt256("MINT.slt", A, B)  => hBool(A <sMInt B)
  rule mintAt256("MINT.sle", A, B)  => hBool(A <=sMInt B)
  rule mintAt256("MINT.sgt", A, B)  => hBool(A >sMInt B)
  rule mintAt256("MINT.sge", A, B)  => hBool(A >=sMInt B)
  rule mintAt256("MINT.udiv", A, B) => hMInt(256, MInt2Unsigned(A /uMInt B)) requires MInt2Unsigned(B) =/=Int 0
  rule mintAt256("MINT.urem", A, B) => hMInt(256, MInt2Unsigned(A %uMInt B)) requires MInt2Unsigned(B) =/=Int 0
  rule mintAt256("MINT.pow", A, B)  => hMInt(256, MInt2Unsigned(A ^MInt B))
  rule mintAt256("MINT.smax", A, B) => hMInt(256, MInt2Unsigned(sMaxMInt(A, B)))
  rule mintAt256("MINT.smin", A, B) => hMInt(256, MInt2Unsigned(sMinMInt(A, B)))
  rule mintAt256("MINT.umax", A, B) => hMInt(256, MInt2Unsigned(uMaxMInt(A, B)))
  rule mintAt256("MINT.umin", A, B) => hMInt(256, MInt2Unsigned(uMinMInt(A, B)))
  rule mintAt256("MINT.not", A, _)  => hMInt(256, MInt2Unsigned(~MInt A))
  rule mintAt256("MINT.neg", A, _)  => hMInt(256, MInt2Unsigned(--MInt A))
  rule mintAt256("MINT.add", A, B)  => hMInt(256, MInt2Unsigned(A +MInt B))
  rule mintAt256("MINT.sub", A, B)  => hMInt(256, MInt2Unsigned(A -MInt B))
  rule mintAt256("MINT.mul", A, B)  => hMInt(256, MInt2Unsigned(A *MInt B))
  rule mintAt256("MINT.shl", A, B)  => hMInt(256, MInt2Unsigned(A <<MInt B))
  rule mintAt256("MINT.ashr", A, B) => hMInt(256, MInt2Unsigned(A >>aMInt B))
  rule mintAt256("MINT.lshr", A, B) => hMInt(256, MInt2Unsigned(A >>lMInt B))
  rule mintAt256("MINT.sdiv", A, B) => hMInt(256, MInt2Unsigned(A /sMInt B)) requires MInt2Unsigned(B) =/=Int 0 andBool MInt2Signed(A) >=Int 0 andBool MInt2Signed(B) >Int 0
  rule mintAt256("MINT.srem", A, B) => hMInt(256, MInt2Unsigned(A %sMInt B)) requires MInt2Unsigned(B) =/=Int 0 andBool MInt2Signed(A) >=Int 0 andBool MInt2Signed(B) >Int 0
  rule mintAt256(H, A, B) => hTicket(ticketMIntSignedNeg()) requires (H ==String "MINT.sdiv" orBool H ==String "MINT.srem") andBool MInt2Unsigned(B) =/=Int 0 andBool notBool (MInt2Signed(A) >=Int 0 andBool MInt2Signed(B) >=Int 0)
  rule mintAt256(H, A, B) => mintDivZero(H, 256, MInt2Unsigned(A)) requires isMintDiv(H) andBool MInt2Unsigned(B) ==Int 0
  rule mintAt256(_, _, _) => hNone [owise]
  // Width 13 (SMALLI3; a8, 2026-11-28: every width the corpus applies MInt at gets an instance, width
  // by width): c345 applies MINT.uvalue at MInt{13}. The same rows as at 8, 64 and 256, the host's
  // operation at the width the literal's suffix writes (kk:t427-mint-literal-width (4); HOOK-PLAN 6.2
  // (a)'s standing rule). Until blind round 2 (B2M-05, DEEPREVIEW K38-03) the rows of HOOK's eight
  // (~MInt, --MInt, +MInt, -MInt, *MInt, <<MInt, >>aMInt, >>lMInt) were missing here, and those hooks
  // answered mintAt13's owise hNone (unsupported:unbuilt) at width 13; their rows follow the min/max's,
  // with the values HOOK's entries state at every width (kk:t497-mint-bitwise, kk:t499-mint-result-
  // outside-width, kk:t500-mint-right-shifts; MINTSLICE, above), so every row of the table is now
  // at all four widths.
  rule mi13(U) => Int2MInt(U)
  rule mint1(H, 13, U) => mintAt13(H, mi13(U), mi13(U)) requires MInt2Unsigned(mi13(U)) ==Int U
  rule mint2(H, 13, X, Y) => mintAt13(H, mi13(X), mi13(Y)) requires MInt2Unsigned(mi13(X)) ==Int X andBool MInt2Unsigned(mi13(Y)) ==Int Y
  rule mintAt13("MINT.bitwidth", A, _) => hInt(bitwidthMInt(A))
  rule mintAt13("MINT.uvalue", A, _)   => hInt(MInt2Unsigned(A))
  rule mintAt13("MINT.svalue", A, _)   => hInt(MInt2Signed(A))
  rule mintAt13("MINT.and", A, B)  => hMInt(13, MInt2Unsigned(A &MInt B))
  rule mintAt13("MINT.xor", A, B)  => hMInt(13, MInt2Unsigned(A xorMInt B))
  rule mintAt13("MINT.or", A, B)   => hMInt(13, MInt2Unsigned(A |MInt B))
  rule mintAt13("MINT.eq", A, B)   => hBool(A ==MInt B)
  rule mintAt13("MINT.ne", A, B)   => hBool(A =/=MInt B)
  rule mintAt13("MINT.ult", A, B)  => hBool(A <uMInt B)
  rule mintAt13("MINT.ule", A, B)  => hBool(A <=uMInt B)
  rule mintAt13("MINT.ugt", A, B)  => hBool(A >uMInt B)
  rule mintAt13("MINT.uge", A, B)  => hBool(A >=uMInt B)
  rule mintAt13("MINT.slt", A, B)  => hBool(A <sMInt B)
  rule mintAt13("MINT.sle", A, B)  => hBool(A <=sMInt B)
  rule mintAt13("MINT.sgt", A, B)  => hBool(A >sMInt B)
  rule mintAt13("MINT.sge", A, B)  => hBool(A >=sMInt B)
  rule mintAt13("MINT.udiv", A, B) => hMInt(13, MInt2Unsigned(A /uMInt B)) requires MInt2Unsigned(B) =/=Int 0
  rule mintAt13("MINT.urem", A, B) => hMInt(13, MInt2Unsigned(A %uMInt B)) requires MInt2Unsigned(B) =/=Int 0
  rule mintAt13("MINT.pow", A, B)  => hMInt(13, MInt2Unsigned(A ^MInt B))
  rule mintAt13("MINT.smax", A, B) => hMInt(13, MInt2Unsigned(sMaxMInt(A, B)))
  rule mintAt13("MINT.smin", A, B) => hMInt(13, MInt2Unsigned(sMinMInt(A, B)))
  rule mintAt13("MINT.umax", A, B) => hMInt(13, MInt2Unsigned(uMaxMInt(A, B)))
  rule mintAt13("MINT.umin", A, B) => hMInt(13, MInt2Unsigned(uMinMInt(A, B)))
  rule mintAt13("MINT.not", A, _)  => hMInt(13, MInt2Unsigned(~MInt A))
  rule mintAt13("MINT.neg", A, _)  => hMInt(13, MInt2Unsigned(--MInt A))
  rule mintAt13("MINT.add", A, B)  => hMInt(13, MInt2Unsigned(A +MInt B))
  rule mintAt13("MINT.sub", A, B)  => hMInt(13, MInt2Unsigned(A -MInt B))
  rule mintAt13("MINT.mul", A, B)  => hMInt(13, MInt2Unsigned(A *MInt B))
  rule mintAt13("MINT.shl", A, B)  => hMInt(13, MInt2Unsigned(A <<MInt B))
  rule mintAt13("MINT.ashr", A, B) => hMInt(13, MInt2Unsigned(A >>aMInt B))
  rule mintAt13("MINT.lshr", A, B) => hMInt(13, MInt2Unsigned(A >>lMInt B))
  rule mintAt13("MINT.sdiv", A, B) => hMInt(13, MInt2Unsigned(A /sMInt B)) requires MInt2Unsigned(B) =/=Int 0 andBool MInt2Signed(A) >=Int 0 andBool MInt2Signed(B) >Int 0
  rule mintAt13("MINT.srem", A, B) => hMInt(13, MInt2Unsigned(A %sMInt B)) requires MInt2Unsigned(B) =/=Int 0 andBool MInt2Signed(A) >=Int 0 andBool MInt2Signed(B) >Int 0
  rule mintAt13(H, A, B) => hTicket(ticketMIntSignedNeg()) requires (H ==String "MINT.sdiv" orBool H ==String "MINT.srem") andBool MInt2Unsigned(B) =/=Int 0 andBool notBool (MInt2Signed(A) >=Int 0 andBool MInt2Signed(B) >=Int 0)
  rule mintAt13(H, A, B) => mintDivZero(H, 13, MInt2Unsigned(A)) requires isMintDiv(H) andBool MInt2Unsigned(B) ==Int 0
  rule mintAt13(_, _, _) => hNone [owise]

  // ---- the decided default at a zero divisor (kk:t441-mint-division-by-zero, unsettled in the text)
  //
  // Parameter mint-division-by-zero, default no-value: none of the four has a value at a zero
  // divisor. They are the machine counterparts of /Int and %Int, which K's text leaves without a
  // value at a zero divisor, and K's declarations make them function and not total (t441 (2),
  // domains.md:3005-3008), where a zero divisor is the one argument at which that partiality can
  // apply to %uMInt. Where nothing states the symbol's one value, the application denotes nothing.
  // The row is a flat reading with no scope clause over total declarations (REACH, 2026-12-05: "None
  // of the four is total" describes K's library, not a limit on the reading). A text that states the
  // symbol's one value beside it, a symbol declared function{}() with total{}() (kk:t465-total-with-
  // function, settled; k-rust-a8's existence basis (e), 2026-12-02 05:00, read through
  // kk:t405-hook-attribute [ruling.kore] (1)'s bridge, hooked or not, at every instance of a
  // sort-parametric declaration) or a written one-value sentence (basis (a)), then has no model under
  // the default assignment: the row gives the application no element and the one value exactly one.
  // So the default's no value is hNoValueDecided, a registry row's no value, which the hook readers
  // decide by the text's one-value fact at the symbol or its instance (hookApp, silentAt and
  // mintParamAt through hookNoValueIn, section 9: the no model named by the entry that supplies the
  // one value, t465 at a total function (rule t465-decided-no-value-total-no-model), t836 beside a
  // written sentence; vals(.List) where nothing states it). native/controls/c4262-hoursland5-t441-
  // udiv-instance-total-zero (udiv{W} declared function{}() and total{}(), 7p64 / 0p64) ends in
  // nomodel {t465}; c342 and c343, declared function{}() alone, in {}. The alternative (mutation
  // t441-total-declared-unread): the no value read as the unsorted one, hNoValue, the application
  // empty at every text.
  // The readings' alternatives, each a "-taken" mutation: rest (t441-rest-taken: all four are the
  // residual hRest, since AUDIT9), some-value (t441-some-value-taken: all four have a value no sentence names,
  // the unnamed application, hUnnamed), and modulus-dividend (t441-modulus-dividend-taken: the dividend at the moduli,
  // ticketMIntDivZero at the quotients, which that reading leaves as rest does).
  // mint-division-by-zero's default at all four: kk:t441-mint-division-by-zero#no-value, a registry
  // row's decided no value, hNoValueDecided (H2NONE2): the default end's no model where the text
  // states the symbol's one value, by a written one-value sentence (basis (a), t836) or by
  // function{}() with total{}() (t465, basis (e)) (REACH; rules t836-decided-no-value-written-no-model
  // and t465-decided-no-value-total-no-model, read by mintParamAt and hookApp; alternative
  // t441-total-declared-unread, hNoValue).
  rule [t441-mint-div-zero-no-value]: mintDivZero(H, _, _) => hNoValueDecided requires H ==String "MINT.udiv" orBool H ==String "MINT.sdiv" orBool H ==String "MINT.urem" orBool H ==String "MINT.srem"
  rule mintDivZero(_, _, _) => hNone [owise]

  // The tickets of MINTSLICE's points (native/TICKETS.toml).
  rule ticketMIntHostWidth() => "unsupported:mint-host-width"
  rule ticketMIntWidth()     => "unsupported:mint-width"
  rule ticketMIntSignedNeg() => "unsupported:mint-signed-neg"
  rule ticketMIntLitRange()  => "unsupported:mint-lit-range"
  rule ticketMIntDivZero()   => "unsupported:mint-div-zero"
  rule ticketMIntUnnamed()   => "unsupported:mint-unnamed"
  // (^Float's host ticket, unsupported:float-host-unevaluated-pow, is retired by FLOATHOSTK: its host
  // krust evaluates FLOAT.pow where t535 and t826 state the value, and kore.k applies it there.
  // #Rat2Float's, -RAT2FLOAT, and %Float's, -REM, are retired by FLOATSUP5 the same way.)

  // ================================================================ 16. injections (PARAM)
  //
  // An injection is a symbol declared with two different sort parameters, one argument of the
  // first and a result of the second, as an ordinary symbol carrying sortInjection{}() (K's prelude
  // writes it symbol inj{From, To}(From) : To [sortInjection{}()], prelude.kore:50). Applied at
  // S1, S2 it is the injection of S1 into S2, an element of S1 seen at S2.
  //   - The relation. A KORE text writes each subsort pair S1 < S2 as the one-value sentence of
  //     that instance, \exists{R}(Val:S2, \equals{S2, R}(Val:S2, inj{S1, S2}(From:S1)))
  //     (kk:t399-inj-coherence-convention [ruling.kore] (2)): an element of S1 is one element of
  //     S2. factInst keeps such a sentence as the one-value fact inst(F, S1 S2). The relation is
  //     the instances so written of an injection, closed under transitivity.
  //   - Along it a text's theory holds two conventions (kk:t399 [ruling] (3) and [ruling.kore] (3);
  //     kk:t298-inj-triangle-chains): each injection is one-to-one, and at every chain
  //     S1 < S2 < S3, inj{S2,S3}(inj{S1,S2}(x)) = inj{S1,S3}(x), one element. The prelude's own
  //     triangle axiom carries simplification{}() and is a claim (kk:t399 [ruling] (2)), so
  //     factsOf reads nothing of it, and no instance off the relation has either fact.
  //   - This section reads an injection's facts at its written instances (injAt) and, since COREB,
  //     along the closed relation, keyed by the subsort{A, B}() attribute as kk:t399 [ruling.kore]
  //     (4) keys it, which section 18 computes (subBelow) and reads for kk:t401-inj-ctor-distinct
  //     (1) too: one way at each pair, the triangle at each chain, one value at the pairs a chain of
  //     written one-value sentences reaches (injRelAt, injValAt, injLink, after injIs below). Off the
  //     relation an injection's unwritten fact is the missing fact's (kk:t413-inj-no-subsort-pair),
  //     and ticketInj stays only where the text declares other than one injection symbol.
  //   - So an injection application is read where its argument is (the gate, ctorOther, fnOther);
  //     its one value and its one way hold at a written pair (oneValueAt, oneWayAt); its value is
  //     the injection of its argument's value, and a value inj{X,A}(W) injected along A < B is the
  //     one element inj{X,B}(W) where X < B is written too (the triangle at X < A < B; evParam,
  //     injOne); and a pattern inj{A,S}(P) against a value inj{D,S}(V) with D < A written is P
  //     against inj{D,A}(V), the same element by the triangle at D < A < S (kk:t16-match-inj's
  //     ruling; matchOther).
  // Any other application with sort parameters keeps ticketParam, but for the instances the blocks
  // below read (KEQSLICE, KDPARAM, MINTWIDTH, SUBSTSLICE). Two injections into one sort
  // from different sorts, the first not below the second along the relation: where no sort lies
  // below both they share no element, kk:t401-inj-ctor-distinct's convention (2) (rule
  // t401-inj-inj-apart, since COREB); where one does, coherence relates them through it, which this
  // section does not read, and the match answers ticketInj. An injection against a symbol is t401's
  // convention (1), section 18 (apartAt).
  rule ticketInj() => "unsupported:inj"
  rule injSym(Sy, At, F:KoreSymbolId) => injDecl(Sy:Map [ F ] orDefault F) andBool injAttr(At, F)
    requires F in_keys(Sy)
  rule injSym(Sy, _, F:KoreSymbolId) => false requires notBool F in_keys(Sy)
  rule injDecl(sym(`kore'SortVars`(A:KoreId, `kore'SortVars`(B:KoreId, .KoreSortVars)), `kore'Sorts`(X:KoreSort, .KoreSorts), Y:KoreSort, _:Bool))
    => X ==K A andBool Y ==K B andBool A =/=K B
  rule injDecl(_) => false [owise]
  rule injApp(Sy, At, `kore'App`(F:KoreSymbolId, `kore'Sorts`(_:KoreSort, `kore'Sorts`(_:KoreSort, .KoreSorts)), `kore'Patterns`(_:KorePattern, .KorePatterns)))
    => injSym(Sy, At, F)
  rule injApp(_, _, _) => false [owise]
  rule injArg(`kore'App`(_:KoreSymbolId, _:KoreSorts, `kore'Patterns`(P:KorePattern, .KorePatterns))) => P
  rule injArg(P:KorePattern) => P [owise]
  rule sortsOf(`kore'App`(_:KoreSymbolId, Ss:KoreSorts, _:KorePatterns)) => Ss
  rule sortsOf(_) => .KoreSorts [owise]

  // The gate and the reading of a term (section 2 and section 6): an injection is read where its
  // argument is; any other pattern as before.
  rule ctorOther(Sy, At, P:KorePattern, B) => ctorTerm(Sy, At, injArg(P), B) requires injApp(Sy, At, P)
  rule ctorOther(_, At, P:KorePattern, _) => dvTerm(At, P) [owise]
  rule fnOther(Sy, At, P:KorePattern, B) => fnTerm(Sy, At, injArg(P), B) requires injApp(Sy, At, P)
  rule fnOther(Sy, At, P:KorePattern, B) => fnTerms(Sy, At, iteArgs(P), B)
    requires notBool injApp(Sy, At, P) andBool iteApp(Sy, At, P)   // KEQSLICE: KEQUAL.ite at a passing instance
  rule fnOther(Sy, At, P:KorePattern, B) => fnTerms(Sy, At, iteArgs(P), B)
    requires notBool injApp(Sy, At, P) andBool notBool iteApp(Sy, At, P) andBool silentParamApp(Sy, At, P)   // KDPARAM: a silent hook at an instance
  rule fnOther(_, At, P:KorePattern, _) => dvTerm(At, P) [owise]
  rule lhsParamGate(Sy, At, P:KorePattern) => lhsGate(Sy, At, injArg(P)) requires injApp(Sy, At, P)
  rule lhsParamGate(_, _, _) => notRead(ticketParam()) [owise]
  rule rhsParamGate(Sy, At, P:KorePattern, B) => rhsGate(Sy, At, injArg(P), B) requires injApp(Sy, At, P)
  rule rhsParamGate(Sy, At, P:KorePattern, B) => rhsGates(Sy, At, iteArgs(P), B)
    requires notBool injApp(Sy, At, P) andBool iteApp(Sy, At, P)   // KEQSLICE: KEQUAL.ite at a passing instance
  rule rhsParamGate(Sy, At, P:KorePattern, B) => rhsGates(Sy, At, iteArgs(P), B)
    requires notBool injApp(Sy, At, P) andBool notBool iteApp(Sy, At, P) andBool silentParamApp(Sy, At, P)   // KDPARAM: a silent hook at an instance
  rule rhsParamGate(_, _, _, _) => notRead(ticketParam()) [owise]

  // ---------------------------------------------------------------- KEQSLICE: KEQUAL.ite at an instance
  //
  // kk:t32-keq-ite, kk:t454-sort-parametric-hook-signature, kk:t30-hooks-strict; HOOK-PLAN gap G14.
  // A symbol F{V1, ..., Vk}(A1, A2, A3) : R declared with hook{}("KEQUAL.ite"), by its attribute
  // and under any identifier (hookIs; kk:t336-ite-own-hook, kk:t337-ite-pick-hook), applied at sorts
  // S1, ..., Sk, passes t405 [ruling.kore] (2)'s test per instance (t454 [ruling.kore] (2)): the
  // instance's sorts, the Ai and R with each Vj replaced by Sj, are an instance of the library's
  // (Bool, Sort, Sort) : Sort, the first a sort declared with BOOL.Bool's sort hook and the other
  // three one sort (iteApp). There its value is t32's: #if C #then X #else Y #fi is X where C is
  // true and Y where C is false, at every element X and Y (t454, t195). It has no value where any
  // of the three arguments has none, the branch not taken among them (kk:t30-hooks-strict, "each
  // argument of #if"; t32's point at #if true #then 1 #else 1 /Int 0 #fi): so the three are
  // evaluated before a branch is chosen, and an undefined condition gives no value, never the
  // third argument. The branch is chosen by rule at the condition's Bool literal (t405 [ruling.kore]
  // (3), litOf), true or false; a condition that is no \dv answers the hooks' argTicket, a \dv with
  // no Bool literal their litTicket. A sentence of the text that applies F, kept or unread, does not
  // block the value (plainHook, true since HOOKSENT, section 12): the value may be a branch's unnamed
  // element a sentence names, and it is that element in every model. The value is the
  // branch's value as it is: no domain's write-back. An instance that fails the test keeps
  // ticketParam (its value is kk:t207-hook-result-sort's point); so does F in a left side. In an
  // equation's premise or right side F is applied as at the start, as every hook is since INTB2
  // (t405-hook-anywhere: the hook's operation is a sentence that names no place).
  rule iteApp(Sy, At, `kore'App`(F:KoreSymbolId, Ss:KoreSorts, `kore'Patterns`(_:KorePattern, `kore'Patterns`(_:KorePattern, `kore'Patterns`(_:KorePattern, .KorePatterns)))))
    => hookIs(At, F, "KEQUAL.ite") andBool iteSig(At, Sy:Map [ F ] orDefault F, Ss)
    requires F in_keys(Sy)
  rule iteApp(_, _, _) => false [owise]
  rule iteSig(At, sym(Vs:KoreSortVars, As:KoreSorts, R:KoreSort, _), Ss:KoreSorts) => iteInst(At, instOf(Vs, Ss, .Map), As, R)
  rule iteSig(_, _, _) => false [owise]   // an alias
  rule iteInst(At, theta(Th), As:KoreSorts, R:KoreSort) => iteSorts(At, substSorts(Th, As), substSort(Th, R))
  rule iteInst(_, _, _, _) => false [owise]   // another number of sort arguments (paramCount)
  rule iteSorts(At, `kore'Sorts`(B:KoreSort, `kore'Sorts`(X:KoreSort, `kore'Sorts`(Y:KoreSort, .KoreSorts))), R:KoreSort)
    => sigSort(At, B, "BOOL.Bool") andBool X ==K R andBool Y ==K R
  rule iteSorts(_, _, _) => false [owise]
  rule iteArgs(`kore'App`(_:KoreSymbolId, _:KoreSorts, Ps:KorePatterns)) => Ps
  rule iteArgs(_) => .KorePatterns [owise]

  // unsupported:ite-sentence-per-instance (lane SINGLESA3). A sentence of the text's own that applies F at an
  // instance passing iteApp's test, \equals(F{S..}(C, X, Y), Z) (alone, or as the conclusion of an
  // \implies, in either order), where C is a Bool literal, the branch C chooses is the term Z itself,
  // and the branch not chosen is an element variable or a \dv whose literal kore.k reads (Int's or
  // Bool's, one element each: kk:t405-hook-attribute [ruling.kore] (3)), is true of the hook's value
  // at every valuation: by kk:t32-keq-ite at the instance (kk:t454-sort-parametric-hook-signature
  // [ruling.kore] (2)) the left side is the chosen branch wherever the three arguments have values
  // (kk:t30-hooks-strict), the condition and the branch not chosen have one value each, and so the
  // left side denotes what Z denotes, at every valuation, whatever Z is (Z having no value, both are
  // empty). A sentence true of the hook's value adds no value and denies no model (kk:t336-ite-own-hook
  // [ruling] and reason (4)): read so, it is no sentence the evaluation must set aside (readAxiom,
  // section 6), and F's applications keep the hook's value. A condition that is no Bool literal, or a
  // branch not chosen that may have no value (an application, or a \dv whose literal is not read:
  // KDADDLIT, below), is not decided here, and the sentence stays unread, which since HOOKSENT no
  // longer blocks F's value (plainHook).
  rule [t336-ite-sentence-true]: iteTrueEq(Sy, At, `kore'App`(F:KoreSymbolId, Ss:KoreSorts, `kore'Patterns`(C:KorePattern, `kore'Patterns`(X:KorePattern, `kore'Patterns`(Y:KorePattern, .KorePatterns)))), Z:KorePattern)
    => iteHolds(At, argOf(At, C, hargs(.List)), X, Y, Z)
    requires iteApp(Sy, At, `kore'App`(F, Ss, `kore'Patterns`(C, `kore'Patterns`(X, `kore'Patterns`(Y, .KorePatterns)))))
  rule iteTrueEq(_, _, _, _) => false [owise]
  rule iteHolds(At, hargs(ListItem(hBool(true))), X:KorePattern, Y:KorePattern, Z:KorePattern) => sameReadTerm(At, X, Z) andBool iteOneElem(At, Y)
  rule iteHolds(At, hargs(ListItem(hBool(false))), X:KorePattern, Y:KorePattern, Z:KorePattern) => sameReadTerm(At, Y, Z) andBool iteOneElem(At, X)
  rule iteHolds(_, _, _, _, _) => false [owise]
  rule iteOneElem(_, `kore'ElemVar`(_:KoreId, _:KoreSort)) => true
  rule iteOneElem(At, \dv { S:KoreSort } ( L:KoreString )) => iteLitRead(argOf(At, \dv { S } ( L ), hargs(.List)))
  rule iteOneElem(_, _) => false [owise]
  rule iteLitRead(hargs(ListItem(_))) => true
  rule iteLitRead(_) => false [owise]

  // The value (evParam, below): the three arguments evaluated, combined as an application's are
  // (consArg: no value where one has none), then the branch the condition's literal chooses.
  // The branch's value replaces the application, and the branch not taken is read as a value
  // without being kept: where it is or holds a residual of unknown definedness R, the application
  // denotes nothing where R does (t30, above), and the chosen branch, which does not hold R,
  // denotes its element there too. So the value is checked to hold every such residual the three
  // values hold (iteKept, keptOf, section 12; lane RESID3), as a collection hook's is.
  rule iteAt(Cx, Sg, Stk, Th, `kore'App`(F:KoreSymbolId, _:KoreSorts, `kore'Patterns`(C:KorePattern, `kore'Patterns`(X:KorePattern, `kore'Patterns`(Y:KorePattern, .KorePatterns)))))
    => iteChecked(cxFa(Cx), Sg, plainHook(Cx, F), ev(Cx, Sg, Stk, Th, C), ev(Cx, Sg, Stk, Th, X), ev(Cx, Sg, Stk, Th, Y))
  // t30, t32. At this call a branch can be discarded only where it has
  // an element whenever the result does. iteKept accounts for residuals and
  // held literals (including the conditions in a dropMark). An application
  // such as inj{A,B}(x) may still be empty at an element x (t413). Check
  // each discarded head at its actual instance and recurse on its arguments.
  // A part held by the result already carries its emptiness by strictness.
  // With no proof keep the missing fact's ticket. At zero steps heldStartEnd
  // can then use the exact start, or prove its image empty (c8760, c8762).
  rule iteChecked(Fa, Sg, Pl, EC, EX, EY)
    => iteResult(Fa, Sg, EX, EY, iteKept(Sg, Pl, cxAtOf(Fa), EC, EX, EY))
  rule iteResult(Fa, Sg, vals(ListItem(X:KorePattern)), vals(ListItem(Y:KorePattern)), vals(ListItem(V:KorePattern)))
    => #if iteCanDrop(Fa, Sg, X, V) andThenBool iteCanDrop(Fa, Sg, Y, V)
       #then vals(ListItem(V)) #else evStop(unsupported(ticketUnstated())) #fi
  rule iteResult(_, _, _, _, E) => E [owise]
  rule iteCanDrop(Fa, Sg, `kore'App`(F:KoreSymbolId, Ss:KoreSorts, Ps:KorePatterns), V:KorePattern)
    => heldIn(cxAtOf(Fa), `kore'App`(F, Ss, Ps), V) orElseBool pResid(`kore'App`(F, Ss, Ps)) in_keys(Sg)
       orElseBool (headValueAt(Fa, F, Ss, Ps) ==K noWhy andThenBool iteCanDropAll(Fa, Sg, Ps, V))
  rule iteCanDrop(Fa, Sg, dropMark(P:KorePattern, _), V:KorePattern) => iteCanDrop(Fa, Sg, P, V)
  rule iteCanDrop(_, _, \dv { _:KoreSort } ( _:KoreString ), _) => true
  rule iteCanDrop(_, _, _, _) => false [owise]
  rule iteCanDropAll(_, _, .KorePatterns, _) => true
  rule iteCanDropAll(Fa, Sg, `kore'Patterns`(P:KorePattern, Ps:KorePatterns), V:KorePattern)
    => iteCanDrop(Fa, Sg, P, V) andThenBool iteCanDropAll(Fa, Sg, Ps, V)
  rule iteKept(Sg, Pl, At, EC, EX, EY) => keptIn(At, Sg, evResids(At, Sg, EC) evResids(At, Sg, EX) evResids(At, Sg, EY), iteBy(Pl, At, EC, EX, EY))
  rule iteAt(_, _, _, _, _) => evStop(unsupported(ticketUnbuilt())) [owise]   // evParam passes three arguments only
  rule [t30-ite-strict]: iteBy(Pl, At, EC, EX, EY) => iteStrict(Pl, At, consArg(EC, consArg(EX, consArg(EY, argVals(.KorePatterns)))))
  rule iteStrict(_, _, argNone) => vals(.List)
  // consArg loses the position of a stop. Strictness alone cannot show
  // that the selected branch contains an unwritable argument (t30, t32).
  rule iteStrict(_, _, argStop(E)) => readStop(E)
  rule iteStrict(true, At, argVals(`kore'Patterns`(C:KorePattern, `kore'Patterns`(X:KorePattern, `kore'Patterns`(Y:KorePattern, .KorePatterns)))))
    => iteVal(argOf(At, C, hargs(.List)), vals(ListItem(X)), vals(ListItem(Y)))
  rule iteStrict(_, _, _) => evStop(unsupported(ticketUnbuilt())) [owise]   // three values, by iteAt
  rule [t32-ite-then]: iteVal(hargs(ListItem(hBool(true))), EX, _) => EX
  rule [t32-ite-else]: iteVal(hargs(ListItem(hBool(false))), _, EY) => EY
  rule iteVal(hargsNoDv, _, _) => evStop(unsupported(argTicket("KEQUAL.ite")))
  rule iteVal(hargsNoLit, _, _) => evStop(unsupported(litTicket("KEQUAL.ite")))
  // A condition \dv with no Bool literal (hargsHeld, KDADDLIT): valid, and the application's value is
  // the application itself (as at hookBy's hargsHeld, section 11), which this path does not build
  // yet (iteVal does not carry F and its sort arguments): unsupported:hook-lit, narrowed to here and
  // to a collection or MInt hook's index (idxLit, mIdxLit).
  rule iteVal(hargsHeld, _, _) => evStop(unsupported(litTicket("KEQUAL.ite")))
  rule iteVal(_, _, _) => evStop(unsupported(ticketUnbuilt())) [owise]   // a condition of Bool's sort, by the signature

  // ---------------------------------------------------------------- KDPARAM: a silent hook at an instance
  //
  // kk:t454-sort-parametric-hook-signature (1): a declaration with sort parameters is one symbol per
  // instance, and its hook gives each instance what K's text states of the hook at that instance's
  // sorts. Section 11 reads two classes of hooks at which K's text states no value at any argument and
  // so the symbol convention adds nothing at any sort (kk:t405-hook-attribute [ruling.kore] (2), its
  // last sentence; HOOK-UNDESCRIBED's undClass, t405 reason (14), and KKWORLD's worldClass, FFI.free
  // apart): the answer there is the same at every signature, so it is the same at every instance, and
  // no instance's sorts are tested against the library's. The library declares four such hooks with
  // sort parameters: UNIFICATION.rename and UNIFICATION.freezeVariables at {Sort} (unification.k:14,
  // 16; kk:t789-unification-world-results (2): at each sort their result is of their first argument's
  // sort), MINT.sext at {Width1, Width2} and MINT.bytes2MInt at {Width} (domains.md:3067, 2933;
  // kk:t563-mint-sext (3), kk:t473-mint-bytes-conversion (3)). Such a symbol F{V1, ..., Vk}, carrying
  // function{}(), applied at k sorts S1, ..., Sk in a right side, the start, or an equation's premise
  // or right side, is read as section 11 reads it at a declaration without sort parameters (undSym,
  // worldSym), by the same rules and the same decisions: its arguments each one element (undArgs,
  // worldArgs), then the unnamed application where a one-value fact is written (t296-undescribed-unnamed,
  // t296-world-unnamed), else a residual of unknown definedness (t468-undescribed-rest,
  // t789-unification-rest, t468-world-rest; t468's point, decided rest). The application kore.k writes
  // keeps its sort arguments, F{S1, ..., Sk}(V1, ..., Vn): the instance is the symbol (t454 (1)), and
  // F at other sorts is another symbol. A residual's mark (pResid, section 8) is that term, read back
  // before the hook is asked again (silentAt), as hookAtBy reads it. Not read: FFI.free declared with
  // sort parameters (its answer turns on its declared sorts, which section 11's freeSig reads at a
  // declaration without sort parameters only; worldDecl), a declaration without
  // function{}() (t468's point is of a function), a number of sort arguments other than the
  // declaration's (instOf's paramCount), and the symbol in a left side: each keeps the gate's ticket.
  rule silentParamApp(Sy, At, `kore'App`(F:KoreSymbolId, Ss:KoreSorts, _:KorePatterns))
    => silentParamHook(hookOf(At, F)) andBool silentParamDecl(Sy:Map [ F ] orDefault F, Ss) andBool fnAttr(At, F)
    requires F in_keys(Sy)
  rule silentParamApp(_, _, _) => false [owise]
  rule silentParamHook(H) => undescribedHook(H) orBool (worldHook(H) andBool worldClass(H) =/=K wFree) orBool printHook(H)   // and PRINTKORE's (section 11)
  rule silentParamDecl(sym(`kore'SortVars`(V:KoreId, Vs:KoreSortVars), _, _, _), Ss:KoreSorts) => silentInst(instOf(`kore'SortVars`(V, Vs), Ss, .Map))
  rule silentParamDecl(_, _) => false [owise]   // no sort parameters (section 11 reads it), or an alias
  rule silentInst(theta(_)) => true
  rule silentInst(_) => false [owise]
  rule silentAt(_, Sg, `kore'App`(F:KoreSymbolId, Ss:KoreSorts, _:KorePatterns), argVals(Vs:KorePatterns)) => vals(ListItem(`kore'App`(F, Ss, Vs)))
    requires pResid(`kore'App`(F, Ss, Vs)) in_keys(Sg)
  rule silentAt(Cx, Sg, `kore'App`(F:KoreSymbolId, Ss:KoreSorts, _:KorePatterns), argVals(Vs:KorePatterns))
    => declEv(cxSy(Cx)::Map [ F ] orDefault F, silentBy(`kore'App`(F, Ss, Vs), declSilentEv(oneValueAt(cxFa(Cx), F, Ss) ==K noWhy, hookNoValueIn(oneValueAt(cxFa(Cx), F, Ss) ==K noWhy, totalUnwritten(cxFa(Cx), F, Ss), fnAxiomAlone(cxFa(Cx), F, Ss), totalWritten(cxFa(Cx), F, Ss),   // the fact at the instance, as unnTotal below and mintParamAt read it; fnAxiomAlone: KDC1345, section 9; declSilentEv, section 9 (BYTES1); declEv: hookApp's comment (CASTS2); the declaration a total function's (HOOKNV, section 9)
              atWidthIn(cxAt(Cx), hookBy(plainHook(Cx, F), hookOf(cxAt(Cx), F), resultIn(cxSy(Cx)::Map [ F ] orDefault F),   // atWidthIn: MINTCENSUS, section 11
              unnTotal(oneValueAt(cxFa(Cx), F, Ss) ==K noWhy, hookArgsOf(cxFa(Cx), F, hookOf(cxAt(Cx), F), Vs))))))))   // the fact at the instance (PARAM6: before, F's own, which no instance's sentence gives)
    requires notBool pResid(`kore'App`(F, Ss, Vs)) in_keys(Sg) andBool F in_keys(cxSy(Cx))
  rule silentAt(_, _, _, argNone) => vals(.List)
  rule silentAt(_, _, _, argStop(E)) => E
  rule silentAt(_, _, _, _) => evStop(unsupported(ticketUnbuilt())) [owise]   // a symbol not declared: silentParamApp admits none
  rule silentBy(P:KorePattern, evHookRest) => evNeeds(pResid(P), ListItem(resUnknown))   // as residual (section 7)
  rule silentBy(P:KorePattern, evHookUnnamed) => vals(ListItem(P))                      // as unnamedValue (section 7)
  rule silentBy(P:KorePattern, evHookHeld) => vals(ListItem(P))                         // held, as rule t815-hook-held (KDADDLIT)
  rule silentBy(_, E) => E [owise]

  // ---------------------------------------------------------------- MINTWIDTH: a MINT hook at an instance
  //
  // kk:t454-sort-parametric-hook-signature (1), [ruling.kore] (2) and (4); kk:t427-mint-literal-width
  // (2)-(4), parts stated under every reading of its point. A declaration with sort parameters is one
  // symbol per instance, and the instance is the symbol a declaration without sort parameters at the
  // instance's sorts is (t454 (1)). So F{V1, ..., Vk}(A1, ..., An) : R declared with the hook{}() of a
  // hook the table reads at one width (msig: section 11's MINT hooks, MINTSLICE, and BYTES's MInt
  // variants, KDBYTES5; and roundMInt, hsig, PARAM1, below), applied at sorts S1, ..., Sk, is read where its instance, each Vj replaced by
  // Sj, passes the table's test at those sorts (sigPasses at msig: every MInt place one sort
  // SortMInt{X}, each other place by its sort hook; rule t454-mint-instance), as at a declaration
  // without sort parameters. X at which MInt literals of one suffix sit writes that suffix's width,
  // wherever they are written (t454 (6), t427 (4); t454 (4) rules no other case, t800 and t829 are
  // the points beside it): every such hook has an MInt argument, held as a literal of its width
  // (dvLitMInt), so the instance's width is that literal's suffix, as MINTSLICE reads it, and the
  // result, at the same SortMInt{X}, is written at that width. Where no argument is an MInt literal
  // no width is read (hookArgs' argTicket, litTicket); lengthMInt and Int2MInt (FEED3), whose MInt is
  // their result alone, read it at the instance's result sort by name (WIDTHNAME, rule
  // t800-result-width-by-name, MINTSLICE). The value is the table's (hookValue, its guards
  // and host tickets unchanged: two widths at one sort, a zero divisor, a negative signed operand, a
  // hook krust does not evaluate), at the instance's result sort (instResult); nothing is computed
  // here. A literal whose suffix differs from the numeral the sort's name writes (by-name, decided),
  // unruled (kk:t800-mint-kore-width (8)), answers ticketMIntWidth where it is read (litOf,
  // rule t800-mint-marks-part, MINTSLICE), here as at a declaration without sort parameters.
  // roundMInt (hsig, two width parameters) is read at an instance too since PARAM1 (rule
  // t454-round-instance): its result's width is the instance's result sort's, by mint-kore-width's
  // pick where no literal reaches it (t800, decided by-name), as at a declaration without sort
  // parameters (MINTHOST). LIST's getMInt and updateMInt are read at an instance by PARAM2, below.
  // LIST.sizeMInt is read at an instance by PARAM3, beside PARAM2.
  // An instance with a MInt place of no width is not read here: PARAM5 and PARAM6 read it (noWidthApp,
  // below). Not read anywhere, each keeping the gate's ticketParam: a MINT hook the table does not
  // read, an instance that fails the test at places that each write a width (two widths written,
  // kk:t207-hook-result-sort (7)'s point), and the symbol in a left side.
  rule mintParamApp(Sy, At, `kore'App`(F:KoreSymbolId, Ss:KoreSorts, _:KorePatterns))
    => mintParamSig(hookSig(hookOf(At, F))) andBool mintParamDecl(At, hookSig(hookOf(At, F)), Sy:Map [ F ] orDefault F, Ss)
       andBool notBool noWidthApp(Sy, At, `kore'App`(F, Ss, .KorePatterns))   // an instance of no width: PARAM5's and PARAM6's, below
    requires F in_keys(Sy)
  rule mintParamApp(_, _, _) => false [owise]
  rule mintParamSig(msig(_, _)) => true
  rule mintParamSig(hsig(ListItem("MINT.MInt"), "MINT.MInt")) => true   // PARAM1: roundMInt's (MINT.round), below
  rule mintParamSig(_) => false [owise]
  rule mintParamDecl(At, G, sym(`kore'SortVars`(V:KoreId, Vs:KoreSortVars), As:KoreSorts, R:KoreSort, _), Ss:KoreSorts)
    => mintParamInst(At, G, instOf(`kore'SortVars`(V, Vs), Ss, .Map), As, R)
  rule mintParamDecl(_, _, _, _) => false [owise]   // no sort parameters (section 11 reads it), or an alias
  rule [t454-mint-instance]: mintParamInst(At, msig(Ds:List, D:String), theta(Th), As:KoreSorts, R:KoreSort)
    => sigPasses(At, sym(.KoreSortVars, substSorts(Th, As), substSort(Th, R), false), msig(Ds, D))
  // PARAM1: roundMInt at an instance of its {Width1, Width2} declaration. t454 (1): the instance is the
  // symbol a declaration without sort parameters at the instance's sorts is; t454 [ruling.kore] (2) and
  // (4): it passes where those sorts pass, each MInt place a sort SortMInt{X}, Width1 and Width2 two
  // parameters, so the argument and the result each at an instance of its own (no one-sort test, as
  // msig's). The test is the one section 11 applies at a declaration without sort parameters (hsig,
  // each place by its sort hook), at the substituted sorts. The value is then MINTHOST's
  // (kk:t562-mint-round, settled): the argument's width its literal's suffix, the result's width the
  // one the instance's result sort writes (instResult, read by resultWidth, kk:t800-mint-kore-width),
  // the unnamed application at one width (t562-round-same-width-unnamed), written with its sort
  // arguments.
  rule [t454-round-instance]: mintParamInst(At, hsig(ListItem("MINT.MInt"), "MINT.MInt"), theta(Th), As:KoreSorts, R:KoreSort)
    => sigPasses(At, sym(.KoreSortVars, substSorts(Th, As), substSort(Th, R), false), hsig(ListItem("MINT.MInt"), "MINT.MInt"))
  rule mintParamInst(_, _, _, _, _) => false [owise]   // another number of sort arguments (paramCount)
  // The instance's result sort: the declaration's, each sort parameter replaced by the instance's sort.
  rule instResult(sym(Vs:KoreSortVars, _, R:KoreSort, _), Ss:KoreSorts) => instResultBy(instOf(Vs, Ss, .Map), R)
  rule instResult(D, _) => resultIn(D) [owise]
  rule instResultBy(theta(Th), R:KoreSort) => substSort(Th, R)
  rule instResultBy(_, R:KoreSort) => R [owise]
  // The value, its residual mark read back first (as hookAtBy reads one, section 11); the application
  // kore.k writes keeps its sort arguments (t454 (1)).
  rule mintParamAt(_, Sg, `kore'App`(F:KoreSymbolId, Ss:KoreSorts, _:KorePatterns), argVals(Vs:KorePatterns)) => vals(ListItem(`kore'App`(F, Ss, Vs)))
    requires pResid(`kore'App`(F, Ss, Vs)) in_keys(Sg)
  rule mintParamAt(Cx, Sg, `kore'App`(F:KoreSymbolId, Ss:KoreSorts, _:KorePatterns), argVals(Vs:KorePatterns))
    => declEv(cxSy(Cx)::Map [ F ] orDefault F, mintParamBy(`kore'App`(F, Ss, Vs), declSilentEv(oneValueAt(cxFa(Cx), F, Ss) ==K noWhy,   // hDeclSilent decided by the fact at the instance (H2NONE3, a8 2026-12-02 01:40, t562)
              hookNoValueIn(oneValueAt(cxFa(Cx), F, Ss) ==K noWhy, totalUnwritten(cxFa(Cx), F, Ss), fnAxiomAlone(cxFa(Cx), F, Ss), totalWritten(cxFa(Cx), F, Ss),   // the declaration a total function's, no one-value sentence written at Ss (HOOKNV, section 9); the one value functional{}()'s alone (KDC1345, section 9)
              atWidthIn(cxAt(Cx), hookBy(plainHook(Cx, F), hookOf(cxAt(Cx), F), instResult(cxSy(Cx)::Map [ F ] orDefault F, Ss),   // atWidthIn: MINTCENSUS, section 11
              unnTotal(oneValueAt(cxFa(Cx), F, Ss) ==K noWhy, hookArgsOf(cxFa(Cx), F, hookOf(cxAt(Cx), F), Vs))))))))
    requires notBool pResid(`kore'App`(F, Ss, Vs)) in_keys(Sg) andBool F in_keys(cxSy(Cx))
  // An instance one of whose sort arguments X writes no width by its name and has MInt literals of
  // two suffixes at SortMInt{X} (the census's rwUnruled, MINTCENSUS): t454 [ruling.kore] (4) gives X a
  // width at each suffix and rules no instance there, t800 (8), t829 (9) and kk:t427-mint-literal-width
  // (4) leave it open, and t454 (2) tests an instance by its sorts, so a width per application is no
  // sentence's (a8's ruling on DEEPREVIEW Q35, (c)): ticketMIntWidth, before any value is read
  // (KRULES). PARAM2's getMInt and updateMInt read the same test (listMIntParamAt, below).
  // A conflict at round's result leaves its bits unruled. It need not leave
  // its cardinality open. The written existential equality at this very
  // instance (including a matching schema, t454 (3)) gives exactly one result
  // for each element. Require a single decoded input of its sort's determined
  // width (t427, t800). Thus the application itself denotes that one result
  // in every model, even where the hook states no graph (t823 (5)).
  rule [t454-instance-width-unruled]: mintParamAt(Cx, _, `kore'App`(F:KoreSymbolId, Ss:KoreSorts, _:KorePatterns), argVals(Vs:KorePatterns))
    => #if hookIs(cxAt(Cx), F, "MINT.round") andThenBool plainHook(Cx, F)
           andThenBool roundOne(cxFa(Cx), F, Ss, Vs)
       #then vals(ListItem(`kore'App`(F, Ss, Vs)))
       #else evStop(unsupported(ticketMIntWidth())) #fi
    requires declUnruled(cxAt(Cx), cxSy(Cx)::Map [ F ] orDefault F, Ss) [priority(45)]
  rule roundOne(facts(Fu, _, _, At, _), F:KoreSymbolId, Ss:KoreSorts, `kore'Patterns`(\dv { S:KoreSort } ( L:KoreString ), .KorePatterns))
    => notBool sortsHoldVar(Ss) andThenBool instHeld(Fu, At, F, Ss)
       andThenBool roundInput(sortWidth(At, S), litOf(At, S, L))
  rule roundOne(_, _, _, _) => false [owise]
  rule roundInput(rwN(N), dvLitMInt(N, _)) => true
  rule roundInput(_, _) => false [owise]
  // MINTCENSUS3 (VMINT-02, VMINT-07; replaces MINTCENSUS2's recursion into a sort argument): which X
  // is tested. t454 (4) tests an instance at its MInt places, each "a sort SortMInt{X}, SortMInt
  // declared with hook{}("MINT.MInt")", and the width there is X's, the immediate argument of the
  // MInt sort at that place, whatever X's form; t454 (1) makes the instance the declaration's
  // signature at the sort arguments. So the places are read from the declaration with the sort
  // arguments substituted (as t823-no-width-instance reads them): gm{I}(L, I) at SortMInt{SortW} and
  // gm{W}(L, SortMInt{W}) at SortW both have the place SortMInt{SortW}, and X is SortW; a width the
  // declaration fixes (gm{L}(L, SortMInt{SortW}) at SortL) is a place too; gm{W}(L, SortMInt{W}) at
  // SortMInt{SortW} has the place SortMInt{SortMInt{SortW}}, and X is SortMInt{SortW}, whose own
  // literals are read, not SortW's (a conflict at SortW says nothing of the width SortMInt{SortW}
  // writes). The census keys each X whole, a sort with arguments included (mintLitAdd).
  rule declUnruled(At, sym(Vs:KoreSortVars, As:KoreSorts, R:KoreSort, _), Ss:KoreSorts) => instUnruled(At, instOf(Vs, Ss, .Map), As, R)
  rule declUnruled(_, _, _) => false [owise]   // an alias, or no declaration (mintParamApp admits none)
  rule instUnruled(At, theta(Th), As:KoreSorts, R:KoreSort) => placesUnruled(At, `kore'Sorts`(substSort(Th, R), substSorts(Th, As)))
  rule instUnruled(_, _, _, _) => false [owise]   // another number of sort arguments (paramCount)
  rule placesUnruled(_, .KoreSorts) => false
  rule placesUnruled(At, `kore'Sorts`(`kore'Sort'App`(N:KoreId, `kore'Sorts`(X:KoreSort, .KoreSorts)), Ss:KoreSorts))
    => (hookIs(At, N, "MINT.MInt") andBool paramUnruled(At, X)) orBool placesUnruled(At, Ss)
  rule placesUnruled(At, `kore'Sorts`(_:KoreSort, Ss:KoreSorts)) => placesUnruled(At, Ss) [owise]
  rule [t454-census-parted-width]: paramUnruled(At, `kore'Sort'App`(X:KoreId, .KoreSorts))
    => nameWidth(idString(X)) ==K rwNone andBool litWidthAt(At, `kore'Sort'App`(X, .KoreSorts)) ==K rwUnruled
  // An X with sort arguments has no name t800 reads (resultWidth, sortWidth: its width is its
  // literals'), so two suffixes there leave it unruled whatever its head is called.
  rule [t454-census-parted-width-compound]: paramUnruled(At, `kore'Sort'App`(X:KoreId, `kore'Sorts`(S:KoreSort, Ss:KoreSorts)))
    => litWidthAt(At, `kore'Sort'App`(X, `kore'Sorts`(S, Ss))) ==K rwUnruled
  rule paramUnruled(_, _) => false [owise]   // a sort variable: no instance is ground there
  rule mintParamAt(_, _, _, argNone) => vals(.List)
  rule mintParamAt(_, _, _, argStop(E)) => E
  rule mintParamAt(_, _, _, _) => evStop(unsupported(ticketUnbuilt())) [owise]   // a symbol not declared: mintParamApp admits none
  rule mintParamBy(P:KorePattern, evHookRest) => evNeeds(pResid(P), ListItem(resUnknown))   // as residual (section 7)
  rule mintParamBy(P:KorePattern, evHookUnnamed) => vals(ListItem(P))                      // as unnamedValue (section 7)
  rule mintParamBy(P:KorePattern, evHookHeld) => vals(ListItem(P))                         // held, as rule t815-hook-held (KDADDLIT)
  rule mintParamBy(_, E) => E [owise]
  // The gate and the value, beside the injections, KEQSLICE's ite, KDPARAM's silent hooks and
  // SUBSTSLICE's substitution, disjoint from each by its condition.
  rule fnOther(Sy, At, P:KorePattern, B) => fnTerms(Sy, At, iteArgs(P), B)
    requires notBool injApp(Sy, At, P) andBool notBool iteApp(Sy, At, P) andBool notBool silentParamApp(Sy, At, P)
             andBool notBool substApp(Sy, At, P) andBool mintParamApp(Sy, At, P)
  rule rhsParamGate(Sy, At, P:KorePattern, B) => rhsGates(Sy, At, iteArgs(P), B)
    requires notBool injApp(Sy, At, P) andBool notBool iteApp(Sy, At, P) andBool notBool silentParamApp(Sy, At, P)
             andBool notBool substApp(Sy, At, P) andBool mintParamApp(Sy, At, P)
  rule evParam(Cx, Sg, Stk, Th, P:KorePattern) => mintParamAt(Cx, Sg, P, evArgs(Cx, Sg, Stk, Th, iteArgs(P)))
    requires notBool injApp(cxSy(Cx), cxAt(Cx), P) andBool notBool iteApp(cxSy(Cx), cxAt(Cx), P) andBool notBool silentParamApp(cxSy(Cx), cxAt(Cx), P)
             andBool notBool substApp(cxSy(Cx), cxAt(Cx), P) andBool mintParamApp(cxSy(Cx), cxAt(Cx), P)

  // ---------------------------------------------------------------- PARAM2: LIST's MInt variants at an instance
  //
  // LIST.getMInt and LIST.updateMInt, as the library declares them at {Width} (domains.md:969, 979:
  // List "[" MInt{Width} "]" and List "[" MInt{Width} "<-" KItem "]"). kk:t454-sort-parametric-hook-
  // signature (1): the instance F{S} is the symbol a declaration without sort parameters at the
  // instance's sorts is; t454 [ruling.kore] (2), settled: t405 [ruling.kore] (2)'s test is passed or
  // failed by each instance at its sorts. So F{S}(A1, ..., An) is read where the instance, each sort
  // parameter replaced by its sort, passes the test section 12 applies at a declaration without sort
  // parameters (c1Sig at cSigOf's csig: the list place a sort hooked LIST.List, the MInt place a sort
  // hooked MINT.MInt at one parameter, t454 (4), collMInt), rule t454-list-mint-instance, and its
  // value is section 12's (KDLIST: listAt, listVal, mGetAt, mUpdAt, with kk:t456-list-mint-variants-
  // off-range's rules and decided policy unchanged). The index's width and unsigned reading are its
  // literal's (t454 reason (6), kk:t427-mint-literal-width (4)); nothing is read from the instance's
  // sort beyond the test, as at a declaration without sort parameters, save that an instance at an X
  // with MInt literals of two suffixes keeps the width question open (Q35 (c), with the residual
  // case below). At a determined width getMInt gives an item of the list and updateMInt the list's
  // own term. Not read here, each
  // keeping the gate's ticketParam: an instance that fails the test (kk:t207-hook-result-sort's point),
  // another number of sort arguments (paramCount), and the symbol in a left side.
  rule listMIntParamApp(Sy, At, `kore'App`(F:KoreSymbolId, Ss:KoreSorts, _:KorePatterns))
    => listMIntParamHook(hookOf(At, F)) andBool listMIntParamDecl(Sy, At, hookOf(At, F), Sy:Map [ F ] orDefault F, Ss)
       andBool notBool noWidthApp(Sy, At, `kore'App`(F, Ss, .KorePatterns))   // an instance of no width: PARAM5's and PARAM6's, below
    requires F in_keys(Sy)
  rule listMIntParamApp(_, _, _) => false [owise]
  rule listMIntParamHook(H) => H ==String "LIST.getMInt" orBool H ==String "LIST.updateMInt" orBool H ==String "LIST.sizeMInt"   // sizeMInt since PARAM3
  rule listMIntParamDecl(Sy, At, H, sym(`kore'SortVars`(V:KoreId, Vs:KoreSortVars), As:KoreSorts, R:KoreSort, _), Ss:KoreSorts)
    => listMIntParamInst(Sy, At, H, instOf(`kore'SortVars`(V, Vs), Ss, .Map), As, R)
  rule listMIntParamDecl(_, _, _, _, _) => false [owise]   // no sort parameters (section 12 reads it), or an alias
  rule [t454-list-mint-instance]: listMIntParamInst(Sy, At, H, theta(Th), As:KoreSorts, R:KoreSort)
    => c1Sig(Sy, At, sym(.KoreSortVars, substSorts(Th, As), substSort(Th, R), false), cSigOf(H))
  rule listMIntParamInst(_, _, _, _, _, _) => false [owise]   // another number of sort arguments (paramCount)
  // The gate and the value, beside the blocks above, disjoint from each by its condition (the hook).
  rule fnOther(Sy, At, P:KorePattern, B) => fnTerms(Sy, At, iteArgs(P), B)
    requires notBool injApp(Sy, At, P) andBool notBool iteApp(Sy, At, P) andBool notBool silentParamApp(Sy, At, P)
             andBool notBool substApp(Sy, At, P) andBool notBool mintParamApp(Sy, At, P) andBool listMIntParamApp(Sy, At, P)
  rule rhsParamGate(Sy, At, P:KorePattern, B) => rhsGates(Sy, At, iteArgs(P), B)
    requires notBool injApp(Sy, At, P) andBool notBool iteApp(Sy, At, P) andBool notBool silentParamApp(Sy, At, P)
             andBool notBool substApp(Sy, At, P) andBool notBool mintParamApp(Sy, At, P) andBool listMIntParamApp(Sy, At, P)
  rule evParam(Cx, Sg, Stk, Th, `kore'App`(F:KoreSymbolId, Ss:KoreSorts, Ps:KorePatterns))
    => listMIntParamAt(hookOf(cxAt(Cx), F), Cx, Sg, Stk, Th, F, Ss, Ps)
    requires notBool injApp(cxSy(Cx), cxAt(Cx), `kore'App`(F, Ss, Ps)) andBool notBool iteApp(cxSy(Cx), cxAt(Cx), `kore'App`(F, Ss, Ps))
             andBool notBool silentParamApp(cxSy(Cx), cxAt(Cx), `kore'App`(F, Ss, Ps)) andBool notBool substApp(cxSy(Cx), cxAt(Cx), `kore'App`(F, Ss, Ps))
             andBool notBool mintParamApp(cxSy(Cx), cxAt(Cx), `kore'App`(F, Ss, Ps)) andBool listMIntParamApp(cxSy(Cx), cxAt(Cx), `kore'App`(F, Ss, Ps))
  // PARAM3: LIST.sizeMInt at an instance, by the same test (rule t454-list-mint-instance, at cSigOf's
  // csig(List, collMInt)); its value is section 12's (sizeMIntAt), at the instance's result sort
  // (instResult), whose parameter writes the width by name (kk:t800-mint-kore-width#by-name). getMInt
  // and updateMInt read no width from the sort, so they go to section 12 as at a declaration without
  // sort parameters (collAt).
  rule listMIntParamAt("LIST.sizeMInt", Cx, Sg, Stk, Th, F:KoreSymbolId, Ss:KoreSorts, Ps:KorePatterns)
    => declEv(cxSy(Cx)::Map [ F ] orDefault F, holdColl(sizeMIntAt(plainHook(Cx, F), Cx, Sg, Stk, Th, instResult(cxSy(Cx)::Map [ F ] orDefault F, Ss), Ps), Th, F, Ss, Ps))
    requires F in_keys(cxSy(Cx))
  // Q35 (c), Q23, Q64. At a disputed width a plain partial getMInt still denotes at most one
  // item per argument tuple by function{}(). Where the hook applies, the application denotes
  // its result. Where it is silent, t405 (14) and t468 at rest allow one item or none.
  // Keep that same application in both readings. PARAM6 checks the arguments (valuesInAll)
  // and tracks unknown definedness (hRest). Do not select an item by the index's suffix.
  rule listMIntParamAt(H, Cx, Sg, Stk, Th, F:KoreSymbolId, Ss:KoreSorts, Ps:KorePatterns)
    => #if H ==String "LIST.getMInt" andThenBool fnAttr(cxAt(Cx), F) andThenBool plainHook(Cx, F)
           andThenBool oneValueAt(cxFa(Cx), F, Ss) =/=K noWhy
       #then noWidthAt(Cx, Sg, `kore'App`(F, Ss, Ps), evArgs(Cx, Sg, Stk, Th, Ps))
       #else evStop(unsupported(ticketMIntWidth())) #fi
    requires (H ==String "LIST.getMInt" orBool H ==String "LIST.updateMInt") andBool declUnruled(cxAt(Cx), cxSy(Cx)::Map [ F ] orDefault F, Ss) [priority(45)]   // Q35 (c), at mintParamAt's rule t454-instance-width-unruled
  rule listMIntParamAt(H, Cx, Sg, Stk, Th, F:KoreSymbolId, Ss:KoreSorts, Ps:KorePatterns) => holdColl(collAt(H, Cx, Sg, Stk, Th, F, Ps), Th, F, Ss, Ps) [owise]

  // ---------------------------------------------------------------- PARAM5, PARAM6: a MINT hook at an instance of no width
  //
  // PARAM5 reads t823's three hooks, below; PARAM6 the others the table reads at one width and LIST's
  // MInt variants (the paragraph "PARAM6" further down, by the general existence test, not t823).
  // kk:t823-mint-no-width (settled), at MINT.integer, MINT.round and MINT.bitwidth declared with sort
  // parameters, as the library declares Int2MInt, roundMInt and bitwidthMInt at {Width} and {Width1,
  // Width2}. Each instance is the symbol a declaration without sort parameters at its sorts is
  // (kk:t454-sort-parametric-hook-signature (1)), and passes or fails t405 [ruling.kore] (2)'s test at
  // its sorts (t454 [ruling.kore] (2)). Where a place the library holds MInt{Width} at is SortMInt{X},
  // SortMInt hooked MINT.MInt, and X writes no width, the instance fails it (t823 (2)), and K's text
  // states no value there and no absence of one (t823 (3)): the hook adds no sentence, under each
  // reading of kk:t207-hook-result-sort (7) and by every route (t823 (4)). What the text states there is
  // its written one-value sentence alone: an application at such an instance whose one value the text
  // writes has exactly one value, and no sentence names it (t823 (5)): the unnamed application, written
  // with its sort arguments (rule t823-no-width-unnamed). The reading no-value (the library states its
  // values at widths only) is no reading of the text (t823 (6)); its mutant is t823-no-value-taken.
  // X writes no width where it has none of the three marks t823 (2) names (kk:t454 reason (6);
  // kk:t800-mint-kore-width (2), (3a)): its name is no numeral after Sort (nameWidth, rwNone: a numeral
  // with a leading zero is t800 (8)'s unruled spelling, which keeps ticketMIntWidth), its declaration
  // carries no nat{}(..), and no MInt literal is written at SortMInt{X} (a \dv at a sort hooked MINT.MInt
  // whose parameter is X) in the theory's axioms or the start (mintLitXs, over every pattern form by
  // subPatterns, an axiom carrying simplification included: MINTCENSUS, below). A width any of the
  // three writes keeps the instance where MINTWIDTH reads it.
  // Where the one value is not written (no one-value sentence at the instance, no functional{}()), the
  // text does not declare the application total: the hook, which K's text describes nowhere at that
  // signature, is read as kk:t405-hook-attribute (14) rules such a hook, and whether the function has
  // a value is kk:t468-rand-uuid-results's point, decided rest (registry parameter
  // random-and-uuid-results): the application stays a residual of unknown definedness (rule
  // t468-no-width-rest), as at section 11's undescribed hooks (t468-undescribed-rest).
  // An instance whose every MInt place writes a width is MINTWIDTH's (mintParamApp excludes these), and
  // a declaration without sort parameters is section 11's, so neither moves. Not read here, keeping
  // the gate's ticketParam: the symbol in a left side.
  // The census is taken once, where the theory is held (the verdict rule, section 2), and kept in the
  // attribute map under mintLitsKey, a key no KORE name is, as cellsKey (section 12): a Map from each
  // X at which a \dv of a sort hooked MINT.MInt is written to the width its MInt literals write (the
  // suffix of each string read as MInt's token, mintDec, as litOf reads it): rwN(N) where every
  // literal there has the suffix N, rwUnruled where two suffixes sit there; a string of no literal's
  // form adds no entry (MINTCENSUS3, below) (litWidthJoin, joined by the widths' equality as each \dv is read, so no
  // Set of widths is matched). So the configuration holds no second copy of the text. mintLits is its
  // keys, the sorts t823-writes-no-width asks for; litWidthAt the width at one X, which the width
  // reader reads (sortWidth, MINTCENSUS, section 11).
  //
  // MINTCENSUS (DEEPREVIEW K119): which literals the census reads. kk:t454-sort-parametric-hook-signature
  // [ruling.kore] (4) (settled) and its reason (6): X writes a width wherever an MInt literal sits at
  // SortMInt{X}, "wherever the literal is written, a start included, since a start is a pattern over
  // the same signature"; kk:t800-mint-kore-width (3a): "a pattern over the text's signature, a sentence
  // of the text or the start of a run, gives a literal there the same sort". The mark is a reading of
  // the literal's notation, its suffix (domains.md:2878-2882), not a fact a sentence asserts of the
  // models, so what a sentence states does not bear on it: an axiom carrying simplification, a claim
  // that kk:t217-simp-ens keeps out of the theory, is a sentence of the text whose patterns are over the
  // same signature as the start's, and a literal written inside it marks its sort as one written in any
  // other axiom or in the start does. No entry limits the literals that count to the sentences that
  // state something, so the census reads every axiom of Ax, the closure the verdict rule gives it
  // (section 2: $MODULE's import closure after the errata), simplification included, and the start.
  // A module outside the closure is not read: it is not the text whose theory is asked for.
  //
  // MINTCENSUS3 (VMINT-01, VMINT-03, VMINT-04): the census reads what is written, before any alias is
  // expanded. t454 (4) and reason (6) count a literal "wherever the literal is written"; the mark is
  // its notation, so where it sits in the text decides, and what the pattern holding it denotes does
  // not. Alias expansion is a reading of what a pattern denotes (kk:t419-alias-sentence (3),
  // kk:t480-alias-sort-instance (2)): an alias whose right side does not use an argument
  // (boot{}(@X) := go) drops that argument's literals from the expanded pattern, and an alias whose
  // application is so dropped never brings its right side's literals in. Neither changes what was
  // written. So the census reads every pattern of every sentence of the scope as written
  // (the patterns patternsOf, section 1, names: each axiom's, each claim's and each alias's right
  // side, read by mintLitsIn's sentence rules), at read, before
  // any expansion or erratum (writtenCensus), and then, at the verdict, the start as written and the
  // start and the axioms as expanded. The expanded reads add the literals an alias's right side
  // writes at a sort argument of the alias (a{S}() := \dv{SortMInt{S}}("1p8") applied as a{SortW}()
  // puts 1p8 at SortMInt{SortW}), which the written right side holds at its sort variable only.
  //   - An erratum's axiom (kk:t100-ctor-unit (4)) is out of the theory, as a claim is (t692 (2)), and
  //     its patterns are still patterns written in the text over its signature; its literals count.
  //   - A claim (kk:t692-claim-sentence (1): "Its pattern is a pattern", over the module's
  //     signature): t692 (2) excludes what a claim asserts from the theory, and says nothing of its
  //     notation. t454 reason (6) counts the start "since a start is a pattern over the same
  //     signature", a reason that holds of a claim's pattern word for word, and MINTCENSUS already
  //     counts an axiom carrying simplification{}(), which Q65 reads as a claim. Counting one claim
  //     and not the other would make a literal's sort depend on the keyword of the sentence it sits
  //     in. So a claim's literals count.
  //   - A string of no literal's form (\dv{SortMInt{X}}("bad"), kk:t815-dv-outside-domain) writes no
  //     width and is no MInt literal (kk:t427-mint-literal-width (2)-(3)), so it adds no entry
  //     (VMINT-08): t823's test, "no MInt literal is written at SortMInt{X}", reads mintLits, and an
  //     entry of rwNone would read a non-literal as a literal there.
  // The sentences themselves are read (mintLitsIn's sentence rules, below), so an axiom's literals are
  // read by one rule whether written or expanded: the patterns patternsOf gives (section 1), an
  // alias's left side not among them (condition 4's).
  rule writtenCensus(At, L:List) => At [ mintLitsKey <- mintLitXs(At, L) ]
  rule mintLitsAt(At) => mapOr(At:Map [ mintLitsKey ] orDefault .Map, .Map)
  rule mintLits(At) => keys(mapOr(At:Map [ mintLitsKey ] orDefault .Map, .Map))   // .Set at no entry, and at an entry of no Map (CASTSA; no text reaches it: the writer invariant beside idxIn)
  rule litWidthAt(At, X:KoreSort) => widthOr(mapOr(At:Map [ mintLitsKey ] orDefault .Map, .Map) [ X ] orDefault rwNone, rwNone)
  rule widthOr(W:WidthRd, _) => W
  rule widthOr(_, D) => D [owise]   // an entry of no WidthRd (CASTSA; no text reaches it: the writer invariant beside idxIn)
  rule litWidthJoin(rwNone, W) => W
  rule litWidthJoin(rwN(N), rwNone) => rwN(N)
  rule litWidthJoin(rwN(N), rwN(M)) => #if N ==Int M #then rwN(N) #else rwUnruled #fi   // two suffixes at one sort: t454 (4), t427 (4), unruled
  rule litWidthJoin(_, _) => rwUnruled [owise]   // rwUnruled with anything
  rule mintLitXs(At, L:List) => mintLitsIn(At, L, .Map)
  rule mintLitsIn(_, .List, M:Map) => M
  rule [t454-census-simplification-read]: mintLitsIn(At, ListItem(axiom { _:KoreSortVars } P:KorePattern _:KoreAttrs) L:List, M:Map) => mintLitsIn(At, ListItem(P) L, M)   // simplification included (MINTCENSUS, above)
  rule [t454-census-claim-read]: mintLitsIn(At, ListItem(`kore'Claim`(_:KoreSortVars, P:KorePattern, _:KoreAttrs)) L:List, M:Map) => mintLitsIn(At, ListItem(P) L, M)   // a claim's pattern (MINTCENSUS3, above)
  rule [t454-census-alias-read]: mintLitsIn(At, ListItem(alias _:KoreHead ( _:KoreSorts ) : _:KoreSort where _:KoreApp := P:KorePattern _:KoreAttrs) L:List, M:Map) => mintLitsIn(At, ListItem(P) L, M)   // an alias's right side (MINTCENSUS3, above)
  rule mintLitsIn(At, ListItem(P:KorePattern) L:List, M:Map) => mintLitsIn(At, subPatterns(P) L, mintLitAdd(At, P, M))
  rule mintLitsIn(At, ListItem(_) L:List, M:Map) => mintLitsIn(At, L, M) [owise]
  rule mintLitAdd(At, \dv { `kore'Sort'App`(N:KoreId, `kore'Sorts`(X:KoreSort, .KoreSorts)) } ( S:KoreString ), M:Map)
    => M [ X <- litWidthJoin(widthOr(M [ X ] orDefault rwNone, rwNone), mintLitWidth(mintDec(decodeLit(unquote(kstring(S)))))) ]
    requires hookIs(At, N, "MINT.MInt") andBool mintLitWidth(mintDec(decodeLit(unquote(kstring(S))))) =/=K rwNone   // a string of no literal's form adds no entry (MINTCENSUS3, VMINT-08)
  rule mintLitAdd(_, _, M:Map) => M [owise]
  rule mintLitWidth(dvLitMInt(W, _)) => rwN(W)
  rule mintLitWidth(dvLitWide(W)) => rwN(W)
  rule mintLitWidth(_) => rwNone [owise]   // no literal of MInt's token: no width
  // NUMERIC2 (blind round 3, B3M-02; a8's ruling ATTR-UNREAD): the marks are read as t800's decided
  // by-name reads them, the name alone (nameWidth) beside the literals (mintLits). By-name's consequence
  // is "The key nat plays no part in the width: removing it or changing its string changes no hook's
  // value at SortMInt{X}" (kk:t800-mint-kore-width, reading by-name), and of sort SortW{} [nat{}("8")]
  // by-name writes no width, as of sort SortW{} []: so Int2MInt{SortW{}}(5) is t823 (5)'s unnamed
  // application under both declarations. Before, a declaration carrying nat (natCarried) kept the
  // instance from PARAM5 and it answered unsupported:mint-width at MINTWIDTH, where its nat-free twin
  // had the value (B3M-02, probes n01/n02).
  rule [t823-writes-no-width]: noWidthX(At, `kore'Sort'App`(X:KoreId, .KoreSorts))
    => nameWidth(idString(X)) ==K rwNone
       andBool notBool `kore'Sort'App`(X, .KoreSorts) in mintLits(At)
  rule noWidthX(_, _) => false [owise]   // a sort variable, or a sort with arguments: no name t800 reads
  // PARAM6: the other hooks the table reads at one width (msig: the MINT hooks and BYTES's MInt
  // variants, MINTWIDTH's), and LIST's three MInt variants (PARAM2, PARAM3), at an instance of no
  // width, by the general existence test (k-rust-a8's ruling of 2026-12-01 for PARAM7 (1); t823 (9)
  // leaves these hooks unruled by t823 and points to their own entries, so t823 (4), (5) are not read
  // for them). Each instance is the symbol at its sorts (t454 (1)); where a place the library holds
  // MInt{Width} at is SortMInt{X} of no width (MINT.eq and MINT.ne too: their signature carries
  // MInt{Width}), the signature test fails, so the hook states nothing at the instance
  // (kk:t405-hook-attribute [ruling.kore] (2); t454 [ruling.kore] (2), (4)). What is stated there is
  // then the evaluated text's own declaration. A written one-value sentence (oneValueAt: a sentence at
  // the instance, a schema of which it is an instance, PARAM6, or functional{}() under
  // kk:t397-functional-attribute-alone's decided reading, rule t397-functional-instance) gives one value no sentence names,
  // kk:t296-total-silent-hook (1), (3), (4) (rule t296-no-width-unnamed: its One flag, noWidthValue's
  // second argument, is oneValueAt's noWhy: that written sentence, or functional{}() under t397's
  // decided reading, or an injection's value (injValAt), which no MINT or LIST hook is; t823Hook only
  // separates the citation from t823's own hooks). Otherwise the declaration states function{}() alone, as the library declares
  // LIST.getMInt, updateMInt, sizeMInt, BYTES.getMInt and the MINT hooks without total, so
  // kk:t405-hook-attribute (14) routes the application to kk:t468-rand-uuid-results's point, decided
  // rest (rule t468-no-width-rest).
  // Mixed widths: an instance of a text's own declaration at which one MInt place writes a width and
  // another writes none fails the test at the place of no width as an instance of one width does, so
  // the test here is each place by its sort hook (msig read as hsig, noWidthSigOf), without msig's one
  // MInt sort, and noWidthPlaces asks for one place of no width. Two places at two widths written is
  // kk:t207-hook-result-sort (7)'s point (no place of no width), and keeps ticketParam.
  rule noWidthApp(Sy, At, `kore'App`(F:KoreSymbolId, Ss:KoreSorts, _:KorePatterns))
    => noWidthHook(hookOf(At, F)) andBool noWidthDecl(Sy, At, hookOf(At, F), Sy:Map [ F ] orDefault F, Ss)
    requires F in_keys(Sy)
  rule noWidthApp(_, _, _) => false [owise]
  // F is declared a function (DEEPREVIEW K153): kk:t405-hook-attribute reason (14) routes a hook
  // described nowhere at its signature to kk:t468-rand-uuid-results only where it is declared function
  // and not total (its function attribute bounds the application to at most one value, t468 (1);
  // kk:t823-mint-no-width (9)), and rules no declaration that is neither. The rest t468 decides
  // presumes that bound, so a declaration without function{}() keeps the gate's ticket, as at
  // silentParamApp and undSym. noWidthApp itself stays as it is, so that MINTWIDTH and PARAM2 still
  // leave every instance of no width out; only PARAM5 and PARAM6 read noWidthFn (the gate and the
  // value, below), and a declaration without function{}() falls to the gate's ticketParam.
  rule [t405-no-width-function-only]: noWidthFn(At, `kore'App`(F:KoreSymbolId, _:KoreSorts, _:KorePatterns)) => fnAttr(At, F)
  rule noWidthFn(_, _) => false [owise]
  rule t823Hook(H) => H ==String "MINT.integer" orBool H ==String "MINT.round" orBool H ==String "MINT.bitwidth"
  rule noWidthHook(H) => t823Hook(H) orBool mintParamSig(hookSig(H)) orBool listMIntParamHook(H)   // PARAM6: msig's hooks and LIST's MInt variants
  // The library's signatures (domains.md:2926, 3066, 2906): Int2MInt, roundMInt and bitwidthMInt as
  // section 11 reads them (Int2MInt's row since FEED3), each place by its sort hook.
  rule noWidthSig(H) => noWidthSigOf(hookSig(H))
  rule noWidthSigOf(msig(Ds:List, D:String)) => hsig(Ds, D)
  rule noWidthSigOf(G) => G [owise]
  rule noWidthDecl(Sy, At, H, sym(`kore'SortVars`(V:KoreId, Vs:KoreSortVars), As:KoreSorts, R:KoreSort, _), Ss:KoreSorts)
    => noWidthInst(Sy, At, H, instOf(`kore'SortVars`(V, Vs), Ss, .Map), As, R)
  rule noWidthDecl(_, _, _, _, _) => false [owise]   // no sort parameters (section 11 reads it), or an alias
  rule [t823-no-width-instance]: noWidthInst(Sy, At, H, theta(Th), As:KoreSorts, R:KoreSort)
    => noWidthTest(Sy, At, H, sym(.KoreSortVars, substSorts(Th, As), substSort(Th, R), false))
       andBool noWidthPlaces(At, `kore'Sorts`(substSort(Th, R), substSorts(Th, As)))
  rule noWidthInst(_, _, _, _, _, _) => false [owise]   // another number of sort arguments (paramCount)
  // LIST's variants by section 12's test (c1Sig at cSigOf's csig, PARAM2's), the others by their sort hooks.
  rule noWidthTest(Sy, At, H, D:SymDecl) => c1Sig(Sy, At, D, cSigOf(H)) requires listMIntParamHook(H)
  rule noWidthTest(_, At, H, D:SymDecl) => sigPasses(At, D, noWidthSig(H)) requires notBool listMIntParamHook(H)
  rule noWidthPlaces(_, .KoreSorts) => false
  rule noWidthPlaces(At, `kore'Sorts`(`kore'Sort'App`(N:KoreId, `kore'Sorts`(X:KoreSort, .KoreSorts)), Ss:KoreSorts))
    => (hookIs(At, N, "MINT.MInt") andBool noWidthX(At, X)) orBool noWidthPlaces(At, Ss)
  rule noWidthPlaces(At, `kore'Sorts`(_:KoreSort, Ss:KoreSorts)) => noWidthPlaces(At, Ss) [owise]
  // The value: the hook's value is none the text states, so the arguments are read only for having
  // one value each (valuesInAll), and the application's one value is its written one-value fact at
  // the instance (oneValueAt, as mintParamAt's unnTotal reads it). A sentence applying F, kept or
  // unread, does not block it (plainHook, true since HOOKSENT, section 12).
  rule noWidthAt(_, Sg, `kore'App`(F:KoreSymbolId, Ss:KoreSorts, _:KorePatterns), argVals(Vs:KorePatterns)) => vals(ListItem(`kore'App`(F, Ss, Vs)))
    requires pResid(`kore'App`(F, Ss, Vs)) in_keys(Sg)
  rule noWidthAt(Cx, Sg, `kore'App`(F:KoreSymbolId, Ss:KoreSorts, _:KorePatterns), argVals(Vs:KorePatterns))
    => declEv(cxSy(Cx)::Map [ F ] orDefault F, mintParamBy(`kore'App`(F, Ss, Vs), noWidthBy(plainHook(Cx, F), hookOf(cxAt(Cx), F), instResult(cxSy(Cx)::Map [ F ] orDefault F, Ss),
              oneValueAt(cxFa(Cx), F, Ss) ==K noWhy, valuesInAll(cxFa(Cx), Vs))))
    requires notBool pResid(`kore'App`(F, Ss, Vs)) in_keys(Sg) andBool F in_keys(cxSy(Cx))
  rule noWidthAt(_, _, _, argNone) => vals(.List)
  rule noWidthAt(_, _, _, argStop(E)) => E
  rule noWidthAt(_, _, _, _) => evStop(unsupported(ticketUnbuilt())) [owise]   // a symbol not declared: noWidthApp admits none
  rule noWidthBy(true, _, _, _, why(A:Answer)) => evStop(A)
  rule noWidthBy(true, H, R:KoreSort, One:Bool, noWhy) => encodeH(R, noWidthValue(H, One))
  rule noWidthValue(H, true) => noWidthOne(H)
  rule [t468-no-width-rest]: noWidthValue(_, false) => hRest
  rule [t823-no-width-unnamed]: noWidthOne(H) => hUnnamed requires t823Hook(H)
  rule [t296-no-width-unnamed]: noWidthOne(H) => hUnnamed requires notBool t823Hook(H)   // PARAM6/PARAM7: the other hooks at their written one-value sentence (t296 (1), (3), (4); t405 (2), (14); t823 (9) the pointer)
  // The gate and the value, beside the blocks above, disjoint from each by its condition.
  rule fnOther(Sy, At, P:KorePattern, B) => fnTerms(Sy, At, iteArgs(P), B)
    requires notBool injApp(Sy, At, P) andBool notBool iteApp(Sy, At, P) andBool notBool silentParamApp(Sy, At, P)
             andBool notBool substApp(Sy, At, P) andBool notBool mintParamApp(Sy, At, P) andBool notBool listMIntParamApp(Sy, At, P)
             andBool noWidthApp(Sy, At, P) andBool noWidthFn(At, P)
  rule rhsParamGate(Sy, At, P:KorePattern, B) => rhsGates(Sy, At, iteArgs(P), B)
    requires notBool injApp(Sy, At, P) andBool notBool iteApp(Sy, At, P) andBool notBool silentParamApp(Sy, At, P)
             andBool notBool substApp(Sy, At, P) andBool notBool mintParamApp(Sy, At, P) andBool notBool listMIntParamApp(Sy, At, P)
             andBool noWidthApp(Sy, At, P) andBool noWidthFn(At, P)
  rule evParam(Cx, Sg, Stk, Th, P:KorePattern) => noWidthAt(Cx, Sg, P, evArgs(Cx, Sg, Stk, Th, iteArgs(P)))
    requires notBool injApp(cxSy(Cx), cxAt(Cx), P) andBool notBool iteApp(cxSy(Cx), cxAt(Cx), P) andBool notBool silentParamApp(cxSy(Cx), cxAt(Cx), P)
             andBool notBool substApp(cxSy(Cx), cxAt(Cx), P) andBool notBool mintParamApp(cxSy(Cx), cxAt(Cx), P) andBool notBool listMIntParamApp(cxSy(Cx), cxAt(Cx), P)
             andBool noWidthApp(cxSy(Cx), cxAt(Cx), P) andBool noWidthFn(cxAt(Cx), P)

  // One value at sort arguments: the one-value sentence (section 3) of a symbol applied at sorts,
  // either side of the equality.
  // PARAM6 (k-rust-a8's ruling of 2026-12-01 (1)): a sentence whose sort arguments hold a sort
  // variable is a schema, stated of every instance of the sort variables its axiom binds
  // (kk:t454-sort-parametric-hook-signature [ruling.kore] (3), "an axiom being stated of every
  // instance of the sort variables it binds"; kk:t195-ite-other-sort [ruling.kore], of ite's
  // functional axiom{R, SortSort}: "it is stated of every instance"; kk:t823-mint-no-width (5)). A
  // sort variable in a valid axiom's pattern is one its axiom binds (kore-syntax.md:145-153), so the
  // written axiom{R, W} ... f{W}(..) gives f's one-value fact at every ground W. factInst keeps the
  // sentence as written, inst(F, Ss) with the variables, and where Ss holds one also lists Ss among
  // F's schemas, in the attribute map under schemaKey(F), a key no KORE name is (as mintLitsKey,
  // PARAM7: a List, so no Set is walked); oneValueAt matches them at an instance (instHeld, rule
  // t454-schema-one-value).
  rule factInst(facts(Fu, Di, In, At, Sy),
              \exists { _:KoreSort } ( `kore'ElemVar`(V:KoreId, S:KoreSort) ,
                \equals { _:KoreSort , _:KoreSort } ( `kore'ElemVar`(V, S) , `kore'App`(F:KoreSymbolId, `kore'Sorts`(S1:KoreSort, Ss:KoreSorts), Xs:KorePatterns) ) ))
    => facts(Fu |Set SetItem(inst(F, `kore'Sorts`(S1, Ss))), Di, In, schemaAt(At, F, `kore'Sorts`(S1, Ss)), Sy)
    requires distinctVars(Xs, SetItem(V)) andBool notBool inst(F, `kore'Sorts`(S1, Ss)) in Fu
  rule factInst(facts(Fu, Di, In, At, Sy),
              \exists { _:KoreSort } ( `kore'ElemVar`(V:KoreId, S:KoreSort) ,
                \equals { _:KoreSort , _:KoreSort } ( `kore'App`(F:KoreSymbolId, `kore'Sorts`(S1:KoreSort, Ss:KoreSorts), Xs:KorePatterns) , `kore'ElemVar`(V, S) ) ))
    => facts(Fu |Set SetItem(inst(F, `kore'Sorts`(S1, Ss))), Di, In, schemaAt(At, F, `kore'Sorts`(S1, Ss)), Sy)
    requires distinctVars(Xs, SetItem(V)) andBool notBool inst(F, `kore'Sorts`(S1, Ss)) in Fu
  // These sentences concern particular terms or sorts. None states
  // apartness of two heads, or injectivity of any symbol (t399, t401).
  // factInst runs on stated axioms after the claim and erratum filters.
  rule factInst(facts(Fu, Di, In, At, Sy), \not { _:KoreSort } ( \and { _:KoreSort } ( Ps:KorePatterns ) ))
    => facts(Fu, Di |Set groundExclusion(facts(Fu, Di, In, At, Sy), dropTops(conjAll(Ps))), In, At, Sy)
  rule groundExclusion(Fa, ListItem(P:KorePattern) ListItem(Q:KorePattern))
    => SetItem(groundApart(P, Q)) |Set SetItem(groundApart(Q, P))
    requires (injApp(cxSyOf(Fa), cxAtOf(Fa), P) orBool injApp(cxSyOf(Fa), cxAtOf(Fa), Q))
     andThenBool (fcPlain(Fa, P) andBool fcPlain(Fa, Q))
  rule groundExclusion(_, _) => .Set [owise]
  // t750 (3): distinct free variables range independently over the
  // nonempty carrier. If they always agree it has exactly one element.
  rule factInst(facts(Fu, Di, In, At, Sy), \equals { S:KoreSort , _:KoreSort } ( `kore'ElemVar`(X:KoreId, S) , `kore'ElemVar`(Y:KoreId, S) ))
    => facts(Fu, Di |Set SetItem(singletonSort(S)), In, At, Sy)
    requires X =/=K Y andBool sortVarsOf(S) ==K .Set
  // A bare equality of the two applications at independent element
  // variables is universal. The same monomorphic head and the same
  // variable sorts on both sides are essential. A diagonal equality,
  // implication or membership supplies no such fact.
  rule reversal(F:KoreSymbolId,
      `kore'Patterns`(`kore'ElemVar`(X:KoreId, S:KoreSort), `kore'Patterns`(`kore'ElemVar`(Y:KoreId, S), .KorePatterns)),
      `kore'App`(F, .KoreSorts, `kore'Patterns`(`kore'ElemVar`(Y, S), `kore'Patterns`(`kore'ElemVar`(X, S), .KorePatterns))))
    => X =/=K Y
  rule reversal(_, _, _) => false [owise]
  rule factInst(facts(Fu, Di, In, At, Sy), \equals { _:KoreSort , _:KoreSort } (
      `kore'App`(F:KoreSymbolId, .KoreSorts, Ts:KorePatterns) ,
      `kore'App`(F, .KoreSorts, `kore'Patterns`(A:KorePattern, `kore'Patterns`(B:KorePattern, .KorePatterns))) ))
    => facts(Fu, Di |Set SetItem(writtenComm(F)), In, At, Sy)
    requires reversal(F, Ts, `kore'App`(F, .KoreSorts, `kore'Patterns`(A, `kore'Patterns`(B, .KorePatterns))))
       andBool lawCommDecl(Sy:Map [ F ] orDefault F)
  // Written projection g(i(X),Y) = i(X), with independent X and Y.
  // Record only the named instance, irrespective of any subsort convention.
  rule factInst(facts(Fu, Di, In, At, Sy), \equals { S:KoreSort , _:KoreSort } (
      `kore'App`(G:KoreSymbolId, .KoreSorts, `kore'Patterns`(P:KorePattern, `kore'Patterns`(`kore'ElemVar`(Y:KoreId, S), .KorePatterns))) ,
      `kore'App`(I:KoreSymbolId, Ss:KoreSorts, `kore'Patterns`(`kore'ElemVar`(X:KoreId, D:KoreSort), .KorePatterns)) ))
    => facts(Fu, Di |Set SetItem(leftImage(G, I, Ss)), In, At, Sy)
    requires X =/=K Y andBool P ==K `kore'App`(I, Ss, `kore'Patterns`(`kore'ElemVar`(X, D), .KorePatterns))
     andBool injApp(Sy, At, P) andBool notBool sortsHoldVar(Ss)
  // The same projection written i(X) = g(i(X), Y). \equals is symmetric: its operands denote one set
  // at every valuation in either order, so the two sentences hold in the same models and state one
  // theory, and the fact is recorded from either (blind round 17's B1M-04, a K-DET pair: the commuted
  // text answered a ticket, or another value where t401 selects g). No entry keys this sentence on
  // its operand order: g is no function symbol in the scope of kk:t12's positional form, and the axiom
  // carries no anywhere{}() (kk:t818's key). The guards are the rule's above, read of the same
  // operands, so the commuted rule records exactly what the first records of the mirrored sentence.
  // Alternative (MUTATIONS.toml left-image-commuted-unread): this rule dropped, the first order alone.
  rule [left-image-commuted]: factInst(facts(Fu, Di, In, At, Sy), \equals { S:KoreSort , _:KoreSort } (
      `kore'App`(I:KoreSymbolId, Ss:KoreSorts, `kore'Patterns`(`kore'ElemVar`(X:KoreId, D:KoreSort), .KorePatterns)) ,
      `kore'App`(G:KoreSymbolId, .KoreSorts, `kore'Patterns`(P:KorePattern, `kore'Patterns`(`kore'ElemVar`(Y:KoreId, S), .KorePatterns))) ))
    => facts(Fu, Di |Set SetItem(leftImage(G, I, Ss)), In, At, Sy)
    requires X =/=K Y andBool P ==K `kore'App`(I, Ss, `kore'Patterns`(`kore'ElemVar`(X, D), .KorePatterns))
     andBool injApp(Sy, At, P) andBool notBool sortsHoldVar(Ss)
  // factsOf has already excluded claims. Store the predicate, never a pair
  // of disjoint heads. The particular valuation is checked at statedDifference.
  rule factInst(facts(Fu, Di, In, At, Sy), \not { R:KoreSort } ( \equals { D:KoreSort , R } ( A:KorePattern , B:KorePattern ) ))
    => facts(Fu, Di, In, At:Map [ differencesKey <- ListItem(\equals { D , R } ( A , B )) differences(At) ], Sy)
    requires (patSortVars(A) |Set patSortVars(B)) ==K .Set
  rule factInst(Fa, _) => Fa [owise]
  rule schemaAt(At:Map, F:KoreSymbolId, Ss:KoreSorts) => At:Map [ schemaKey(F) <- schemasOf(At, F) ListItem(Ss) ] requires sortsHoldVar(Ss)
  rule schemaAt(At:Map, _, _) => At [owise]
  rule schemasOf(At:Map, F:KoreSymbolId) => listOr(At:Map [ schemaKey(F) ] orDefault .List, .List)   // .List at no entry, and at an entry of no List (CASTSA; no text reaches it: the writer invariant beside idxIn)
  rule sortsHoldVar(.KoreSorts) => false
  rule sortsHoldVar(`kore'Sorts`(_:KoreId, _:KoreSorts)) => true
  rule sortsHoldVar(`kore'Sorts`(`kore'Sort'App`(_:KoreId, Ts:KoreSorts), Ss:KoreSorts)) => sortsHoldVar(Ts) orBool sortsHoldVar(Ss)
  // F's one-value sentence at the instance Ss: written at Ss, or a schema of which Ss is an instance
  // (matchSorts: a replacement of the sentence's sort variables at which its sorts are Ss).
  rule instHeld(Fu, _, F:KoreSymbolId, Ss:KoreSorts) => true requires inst(F, Ss) in Fu
  rule [t454-schema-one-value]: instHeld(Fu, At, F:KoreSymbolId, Ss:KoreSorts) => instSchemaIn(schemasOf(At, F), Ss)
    requires notBool inst(F, Ss) in Fu
  rule instSchemaIn(.List, _) => false
  rule instSchemaIn(ListItem(Ts:KoreSorts) L, Ss:KoreSorts) => (matchSorts(Ts, Ss, .Map) =/=K noSortMatch) orBool instSchemaIn(L, Ss)
  rule instSchemaIn(ListItem(_) L, Ss:KoreSorts) => instSchemaIn(L, Ss) [owise]

  // F an injection at a written pair of the relation: its one-value sentence at those sorts.
  rule injAt(facts(Fu, _, _, At, Sy), F:KoreSymbolId, `kore'Sorts`(A:KoreSort, `kore'Sorts`(B:KoreSort, .KoreSorts)))
    => injSym(Sy, At, F) andBool inst(F, `kore'Sorts`(A, `kore'Sorts`(B, .KoreSorts))) in Fu
  rule injAt(_, _, _) => false [owise]
  rule injIs(facts(_, _, _, At, Sy), F:KoreSymbolId) => injSym(Sy, At, F)

  // The conventions along the closed relation (COREB). kk:t399-inj-coherence-convention [ruling.kore]
  // (4) keys the relation by the subsort{A, B}() attribute, closed under transitivity (section 18's
  // subBelow), and the injection by sortInjection{}(), a text declaring one such symbol; one that
  // declares none or several is not ruled there. Where the text declares exactly one, of an
  // injection's shape (injSym), section 18 adds the item oneInj(F) (injItems), and t399 (3) and (5)
  // give, along the relation:
  //   - one way: at every pair A < B, the no-confusion sentence of inj{A, B}, so it is one-to-one
  //     (injRelAt);
  //   - the triangle: at every chain A < B < C, inj{B, C}(inj{A, B}(x)) = inj{A, C}(x);
  //   - one value: inj{A, B}(x) is one element where the written one-value sentence says so, and at
  //     a pair of the closure only by the triangle, at a chain of such pairs (t399 [ruling.kore] (5):
  //     "at a pair of the closure only by the triangle instance"). So the pairs of one value are the
  //     relation's pairs whose one-value sentence is written, closed under transitivity: the items
  //     injValued(A, B) (valuedPairs, injValAt).
  // Off the relation the conventions add nothing (t399 [ruling.kore] (3); kk:t413-inj-no-subsort-pair
  // [ruling] (2), (3)): the injection is a symbol as any other, whose facts are its written
  // sentences, so a fact asked there and not written is the missing fact's answer,
  // unsupported:unstated-fact (rule t413-off-relation-unstated, injUnread). Where no oneInj item is held
  // (several injection symbols, or facts read before section 18 has added its items) an injection's
  // fact not written keeps ticketInj.
  rule injSyms(_, .List) => .List
  rule injSyms(At, ListItem(F:KoreSymbolId) L) => ListItem(F) injSyms(At, L)
    requires injAttr(At, F)
  rule injSyms(At, ListItem(_) L) => injSyms(At, L) [owise]
  rule [t399-closure-facts]: injItems(Sy, At, ListItem(F:KoreSymbolId), Fu, Ps)
    => SetItem(oneInj(F)) |Set valClosure(valuedPairs(F, Ps, Fu))
    requires injSym(Sy, At, F)
  rule injItems(_, _, _, _, _) => .Set [owise]
  // The written pairs (subPairs) whose one-value sentence of F is written too. A pair of the closure
  // that carries no subsort attribute but whose one-value sentence is written has one value by
  // that sentence (oneValueAt's inst), and is no link the walk below composes: a hand-written
  // text's case, which no kompiled text writes (its subsort axiom is the one-value sentence).
  rule valuedPairs(_, .List, _) => .List
  rule valuedPairs(F:KoreSymbolId, ListItem(subPair(A:KoreSort, B:KoreSort)) L, Fu)
    => ListItem(subPair(A, B)) valuedPairs(F, L, Fu)
    requires inst(F, `kore'Sorts`(A, `kore'Sorts`(B, .KoreSorts))) in Fu
  rule valuedPairs(F:KoreSymbolId, ListItem(_) L, Fu) => valuedPairs(F, L, Fu) [owise]
  // Their closure, walked as section 18's coneFrom walks the relation's: a |Set union over the
  // pairs' lower sorts, visited in the order of the pairs (pairLows, section 18), never the open
  // order of the map's keys_list.
  rule valClosure(Vp) => valCones(supersOf(Vp, .Map), pairLows(Vp, .Set))
  rule valCones(_, .List) => .Set
  rule valCones(M, ListItem(A:KoreSort) L) => valCone(M, A, supersAt(M, A), .Set) |Set valCones(M, L)
  rule valCones(M, ListItem(_) L) => valCones(M, L) [owise]
  rule valCone(_, _, .List, _) => .Set
  rule valCone(M, A:KoreSort, ListItem(B:KoreSort) Ws, Sn) => valCone(M, A, Ws, Sn) requires B in Sn
  rule valCone(M, A:KoreSort, ListItem(B:KoreSort) Ws, Sn)
    => SetItem(injValued(A, B)) |Set valCone(M, A, Ws supersAt(M, B), Sn SetItem(B))
    requires notBool B in Sn
  rule valCone(M, A:KoreSort, ListItem(_) Ws, Sn) => valCone(M, A, Ws, Sn) [owise]
  rule injRelAt(facts(Fu, _, _, _, _), F:KoreSymbolId, `kore'Sorts`(A:KoreSort, `kore'Sorts`(B:KoreSort, .KoreSorts)))
    => oneInj(F) in Fu andBool subBelow(A, B) in Fu
  rule injRelAt(_, _, _) => false [owise]
  rule injValAt(facts(Fu, _, _, _, _), F:KoreSymbolId, `kore'Sorts`(A:KoreSort, `kore'Sorts`(B:KoreSort, .KoreSorts)))
    => oneInj(F) in Fu andBool injValued(A, B) in Fu
  rule injValAt(_, _, _) => false [owise]
  // injLink is where the conventions are read: one way at a pair (oneWayAt), the triangle and one way
  // at a chain (matchOther, injOne). A pair of the relation (injRelAt) holds only where the text
  // declares exactly one injection (oneInj). A written pair (injAt) states one value and nothing
  // more (kk:t399-inj-coherence-convention [ruling.kore] (2)); its one way and its triangle are
  // t399's conventions, about the injection of K's account of subsorts, and where the text declares
  // two or more sortInjection{}() symbols which of them that is, is unstated, with no reading
  // (kk:t841-several-sort-injections [ruling] (4)): the written sentences keep their one value
  // (injAt's other readers: oneValueAt's injValAt, the no-junk bases), and the link is
  // none, so oneWayAt answers injUnread's ticketInj, the chain match keeps matchOther's other rule
  // and the value stays as written (injOne's injWrap). The count is injSymIn's (section 3b),
  // order-free, read only where injAt holds and injRelAt does not. Taking the written pair as a link
  // at every sortInjection{}() symbol is the mutation t841-inj-link-any-injection-taken.
  rule injLink(Fa, F:KoreSymbolId, Ss:KoreSorts) => true requires injRelAt(Fa, F, Ss)
  rule injLink(Fa, F:KoreSymbolId, Ss:KoreSorts) => injLinkAt(Fa, injAt(Fa, F, Ss)) andBool injPairWritten(Fa, Ss) [owise]
  // The written pair must be a pair of the subsort relation (DEEPREVIEW K152): t399's conventions add
  // the triangle and the injectivity along the relation of the pairs some axiom's subsort{A, B}()
  // writes, closed under transitivity, and nothing off it (kk:t399-inj-coherence-convention
  // [ruling.kore] (3), (4); kk:t413 (2)-(4): off it the injection is not stated one-to-one). A
  // one-value sentence of inj{A, B} with no such attribute states one value and nothing more. The
  // relation is known once section 18 has read the written pairs (subPairsKey in the attribute map,
  // convWith); a read made before then keeps the written-pair link as before, which this rule does
  // not narrow (KRULES' limit: the axioms are not in the facts there).
  rule [t399-inj-link-relation-only]: injPairWritten(facts(Fu, _, _, At, _), `kore'Sorts`(A:KoreSort, `kore'Sorts`(B:KoreSort, .KoreSorts)))
    => subBelow(A, B) in Fu requires subPairsKey in_keys(At)
  rule injPairWritten(_, _) => true [owise]
  rule injLinkAt(_, false) => false
  rule [t841-inj-link-unstated]: injLinkAt(Fa, true) => oneInjSym(injSymIn(cxAtOf(Fa), symIds(cxAtOf(Fa))))
  // A fact of F at sort arguments that nothing above gives: ticketInj where F is an injection the
  // conventions are not read for, else the missing fact's.
  rule [t413-off-relation-unstated]: injUnread(facts(Fu, Di, In, At, Sy), F:KoreSymbolId)
    => unreadAt(injIs(facts(Fu, Di, In, At, Sy), F) andBool notBool oneInj(F) in Fu)

  // The facts at sort arguments. At none, a symbol's own facts (section 3). An injection at a
  // written pair has one value (its written sentence) and is one way (one-to-one, the convention);
  // along the closure it is one way at each pair and of one value at the pairs injValued names; off
  // the relation its facts are its written sentences alone (injUnread), and its declaration's
  // functional{}() where it carries one (below). Any other instance has one value where its
  // sentence is written or where its declaration carries functional{}() (below, rule
  // [t397-functional-instance]; unstated otherwise), and its one way is unstated.
  // The attribute at an instance: a declaration with sort parameters is one operation for each
  // assignment of sorts to its parameters (kk:t454-sort-parametric-hook-signature (1)), and an
  // attribute sits on the declaration, that is, on the whole family. functional{}() stands for the
  // symbol's functional axiom (kk:t397-functional-attribute-alone (1), under its default
  // functional-axiom, registry row t397, parameter functional-attribute-meaning), which for a
  // parametric symbol is itself sort-parametric, for all x there is y with f{Ss}(x) = y at every
  // Ss, so it states one value at every instance, as section 3's rule
  // [t397-functional-attribute-meaning] states it at a symbol with none. Under stated-laws-only it
  // states nothing at any instance, as at a plain symbol. The three rules at a nonempty Ss read one
  // guard G, inst(..) in Fu orBool injValAt(..): the first holds where G holds, the other two where
  // it does not, the second where the symbol carries functional{}() and the third where it does
  // not, so exactly one rule applies at each instance, and so under the mutation
  // t397-functional-instance-unread too, which edits the second rule's right side and no guard.
  // The fact reaches every reader of oneValueAt: headValueAt's and someAt's [owise] rules, the
  // MINT hooks' unnamed value (mintParamAt's unnTotal, as hookApp's reads oneValueWhy at a plain
  // symbol), and the substitution's substHead (below).
  rule oneWayAt(Fa, F:KoreSymbolId, .KoreSorts) => oneWayWhy(Fa, F)
  rule oneWayAt(Fa, F:KoreSymbolId, `kore'Sorts`(S:KoreSort, Ss:KoreSorts)) => noWhy
    requires injLink(Fa, F, `kore'Sorts`(S, Ss))
  rule oneWayAt(Fa, F:KoreSymbolId, `kore'Sorts`(S:KoreSort, Ss:KoreSorts)) => injUnread(Fa, F)
    requires notBool injLink(Fa, F, `kore'Sorts`(S, Ss))
  rule oneValueAt(Fa, F:KoreSymbolId, .KoreSorts) => oneValueWhy(Fa, F)
  rule oneValueAt(facts(Fu, Di, In, At, Sy), F:KoreSymbolId, `kore'Sorts`(S:KoreSort, Ss:KoreSorts)) => noWhy
    requires instHeld(Fu, At, F, `kore'Sorts`(S, Ss)) orBool injValAt(facts(Fu, Di, In, At, Sy), F, `kore'Sorts`(S, Ss))   // written at Ss or a schema (PARAM6)
  rule [t397-functional-instance]: oneValueAt(facts(Fu, Di, In, At, Sy), F:KoreSymbolId, `kore'Sorts`(S:KoreSort, Ss:KoreSorts)) => noWhy
    requires notBool (instHeld(Fu, At, F, `kore'Sorts`(S, Ss)) orBool injValAt(facts(Fu, Di, In, At, Sy), F, `kore'Sorts`(S, Ss)))
             andBool symHas(At, F, #token("functional", "KoreId"))
  // kk:t465-total-with-function (settled) at an instance (k-rust-a8's existence basis (e),
  // 2026-12-02; H2NONE3): function{}() with total{}() on the declaration, read through
  // kk:t405-hook-attribute [ruling.kore] (1)'s bridge (keyed on the attribute strings and the
  // signature, hooked or not), states exactly one value at every argument, and an attribute sits on
  // the whole family, as functional{}() does above, so at every instance. So the third rule splits
  // in two by totalFnAttrs, the fourth, [t465-total-function-instance], where the declaration is a
  // total function's, the fifth, as before, where it is not: still exactly one rule at each instance.
  // The alternative (mutation t465-instance-unread): the fourth rule's right side injUnread, the
  // attributes read at no instance.
  rule [t465-total-function-instance]: oneValueAt(facts(Fu, Di, In, At, Sy), F:KoreSymbolId, `kore'Sorts`(S:KoreSort, Ss:KoreSorts)) => noWhy
    requires notBool (instHeld(Fu, At, F, `kore'Sorts`(S, Ss)) orBool injValAt(facts(Fu, Di, In, At, Sy), F, `kore'Sorts`(S, Ss)))
             andBool notBool symHas(At, F, #token("functional", "KoreId"))
             andBool totalFnAttrs(At, F)
  rule oneValueAt(facts(Fu, Di, In, At, Sy), F:KoreSymbolId, `kore'Sorts`(S:KoreSort, Ss:KoreSorts)) => injUnread(facts(Fu, Di, In, At, Sy), F)
    requires notBool (instHeld(Fu, At, F, `kore'Sorts`(S, Ss)) orBool injValAt(facts(Fu, Di, In, At, Sy), F, `kore'Sorts`(S, Ss)))
             andBool notBool symHas(At, F, #token("functional", "KoreId"))
             andBool notBool totalFnAttrs(At, F)
  rule unreadAt(true) => why(unsupported(ticketInj()))
  rule unreadAt(false) => why(unsupported(ticketUnstated()))
  rule headValueAt(Fa, F:KoreSymbolId, .KoreSorts, Ps:KorePatterns) => headValueWhy(Fa, F, Ps)
  rule headValueAt(Fa, F:KoreSymbolId, Ss:KoreSorts, _) => oneValueAt(Fa, F, Ss) [owise]
  rule someAt(.KoreSorts, T:Bool, Fa, F:KoreSymbolId, Ps:KorePatterns) => someHead(T, Fa, F, Ps)
  rule someAt(Ss:KoreSorts, _, Fa, F:KoreSymbolId, Ps:KorePatterns) => worse(oneValueAt(Fa, F, Ss), someInAll(Fa, Ps)) [owise]
  // KREFLECTION.printKORE at an instance (section 11, PRINTKORE): where no one-value fact is written at
  // the instance, its head's one value is the decided value's (hookUnnamedBy at its arguments, as
  // headGuard reads it at a symbol with no sort arguments), so the unnamed application at an instance
  // is one element as it is at a declaration without sort parameters. A rule beside each [owise] rule,
  // apart from the rule at .KoreSorts by Ss.
  rule printInst(facts(_, _, _, At, Sy), F:KoreSymbolId) => printHook(hookOf(At, F)) andBool fnAttr(At, F) requires F in_keys(Sy)
  rule printInst(facts(_, _, _, _, Sy), F:KoreSymbolId) => false requires notBool F in_keys(Sy)
  rule printHeadAt(facts(Fu, Di, In, At, Sy), F:KoreSymbolId, Ss:KoreSorts, Ps:KorePatterns)
    => unnamedBy(oneValueAt(facts(Fu, Di, In, At, Sy), F, Ss), hookUnnamedBy(hookOf(At, F),
         unnTotal(oneValueAt(facts(Fu, Di, In, At, Sy), F, Ss) ==K noWhy, hookArgsOf(facts(Fu, Di, In, At, Sy), F, hookOf(At, F), Ps))))
  rule headValueAt(Fa, F:KoreSymbolId, Ss:KoreSorts, Ps:KorePatterns) => printHeadAt(Fa, F, Ss, Ps)
    requires Ss =/=K .KoreSorts andBool printInst(Fa, F)
  rule someAt(Ss:KoreSorts, _, Fa, F:KoreSymbolId, Ps:KorePatterns) => worse(printHeadAt(Fa, F, Ss, Ps), someInAll(Fa, Ps))
    requires Ss =/=K .KoreSorts andBool printInst(Fa, F)

  // The match of two applications of one symbol at different sorts (section 4). inj{A,S}(P)
  // against inj{D,S}(V), D < A and A < S written or of the relation (injLink): the value is the one element
  // inj{A,S}(inj{D,A}(V)) (the triangle at D < A < S), and inj{A,S} is one-to-one, so the
  // verdict is P's against inj{D,A}(V) (kk:t16-match-inj's ruling). Two applications otherwise:
  // ticketInj (the head of this section).
  rule matchOther(Fa, `kore'App`(F:KoreSymbolId, `kore'Sorts`(A:KoreSort, `kore'Sorts`(S:KoreSort, .KoreSorts)), `kore'Patterns`(P:KorePattern, .KorePatterns)),
                      `kore'App`(F, `kore'Sorts`(D:KoreSort, `kore'Sorts`(S, .KoreSorts)), `kore'Patterns`(V:KorePattern, .KorePatterns)))
    => match(Fa, P, `kore'App`(F, `kore'Sorts`(D, `kore'Sorts`(A, .KoreSorts)), `kore'Patterns`(V, .KorePatterns)))
    requires A =/=K D andBool injLink(Fa, F, `kore'Sorts`(D, `kore'Sorts`(A, .KoreSorts))) andBool injLink(Fa, F, `kore'Sorts`(A, `kore'Sorts`(S, .KoreSorts)))
  rule matchOther(Fa, `kore'App`(F:KoreSymbolId, `kore'Sorts`(A:KoreSort, `kore'Sorts`(S:KoreSort, .KoreSorts)), `kore'Patterns`(P:KorePattern, .KorePatterns)),
                      `kore'App`(F, `kore'Sorts`(D:KoreSort, `kore'Sorts`(S, .KoreSorts)), `kore'Patterns`(V:KorePattern, .KorePatterns)))
    => injInjAt(Fa, injInjApart(Fa, F, A, D, S) orBool injCtorLower(Fa, F, A, P, D, V, S))
    requires A =/=K D andBool notBool (injLink(Fa, F, `kore'Sorts`(D, `kore'Sorts`(A, .KoreSorts))) andBool injLink(Fa, F, `kore'Sorts`(A, `kore'Sorts`(S, .KoreSorts))))
  rule matchOther(Fa, P:KorePattern, T:KorePattern) => dvMatch(Fa, P, T) [owise]
  // Two injections into one sort, neither link of a chain above: kk:t401-inj-ctor-distinct (2), read
  // by its [ruling.kore] (6). At S1 < S and S2 < S of the closed written relation, S1 and S2
  // different, and no sort that is S1 or below it and S2 or below it (so neither is below the
  // other), the theory holds axiom{} \not{S}(\and{S}(inj{S1,S}(X0:S1), inj{S2,S}(Y0:S2))): no
  // element is in both, so the pattern inj{A,S}(P) holds no element of inj{D,S}(V), whatever P, V
  // (rule t401-inj-inj-apart). Where a sort lies below both, the injections share elements by
  // coherence (t401 [ruling] (3), which says nothing there; a constructor's term on either side is
  // kk:t831-inj-ctor-common-lower's, rule t831-inj-ctor-common-lower below), and where a pair is off
  // the relation the convention adds nothing: the match keeps ticketInj, not read here. The items
  // commonBelow(B1, B2) of section 18 (meetItems) name every two sorts with a sort at or below both.
  // The convention is read only where the text declares exactly one sortInjection{}() symbol, as
  // section 18's (1) is (apartInjBy): where it declares two or more, which of them t401's convention
  // is about is unstated (kk:t841-several-sort-injections [ruling] (4): K's account speaks of one
  // injection, and no sentence says which of several symbols carrying the attribute it is), so (2)
  // adds no sentence at any of them, and whether inj{A,S}(P) and inj{D,S}(V) share an element is the
  // unstated fact's: unsupported:unstated-fact, which kk:t423-unstated-fact-conditional-end's form answers
  // (t841 [ruling] (8), [ruling.kore] (2); a8 2026-12-02, INJAPART). No written sentence at an
  // injection's sort arguments is read as apartness here (the written apart pairs, dpair, are of
  // symbols without sort arguments), as at one injection where the test fails. The count is
  // injSymIn's (section 3b), read only where injInjApart holds, and is order-free. noSym does not
  // occur there (injInjApart reads injSym(F)) and keeps ticketInj. Taking (2) at every
  // sortInjection{}() symbol is the mutation t841-inj-inj-apart-any-injection-taken.
  rule injInjAt(_, false) => injInjBy(false)
  rule injInjAt(Fa, true) => injInjSym(injSymIn(cxAtOf(Fa), symIds(cxAtOf(Fa))))
  rule injInjSym(someSym(_:KoreSymbolId)) => injInjBy(true)
  rule [t841-inj-inj-apart-unstated]: injInjSym(severalSyms) => undecided(unsupported(ticketUnstated()))
  rule injInjSym(noSym) => injInjBy(false)
  rule [t401-inj-inj-apart]: injInjBy(true) => apart
  rule injInjBy(false) => undecided(unsupported(ticketInj()))
  rule injInjApart(facts(Fu, _, _, At, Sy), F:KoreSymbolId, A:KoreSort, D:KoreSort, S:KoreSort)
    => injSym(Sy, At, F) andBool A =/=K D andBool subBelow(A, S) in Fu andBool subBelow(D, S) in Fu
       andBool notBool commonBelow(A, D) in Fu andBool notBool subOpen(Fu, A) andBool notBool subOpen(Fu, D)   // NAMING2 (V01): no item is no meet only off a schema
  // A constructor's injection against another injection (SINGLESB3; kk:t831-inj-ctor-common-lower,
  // settled). t831 [ruling.kore] (1): at S1 < S and S2 < S of the closed written relation, S not K
  // (its [ruling] (1)), S1 not below or equal to S2, and c a symbol of result sort S1 that
  // kk:t401-inj-ctor-distinct [ruling.kore] (4)'s scope test selects (t401Selected, section 18), the
  // theory holds axiom{} \not{S}(\and{S}(inj{S1,S}(c(X1, ..., Xn)), inj{S2,S}(Y0:S2))), its element
  // variables over every element, whether or not S1 and S2 have a common lower sort. So
  // inj{A,S}(c(..)) holds no element of inj{D,S}(V), whatever c's arguments and V denote (a symbol
  // applied to a set is the union of its applications to each element,
  // introduction-to-matching-logic.tex:704-715), and by the same sentence with the pairs exchanged,
  // inj{D,S}(c'(..)) none of inj{A,S}(P)'s, c' selected at D and D not below or equal to A
  // (ctorOutside, either side). Read beside injInjApart, which states it already at a pair with no
  // common lower sort (t831 [ruling.kore] (2)), so it adds an answer only at a pair with one, as
  // native/controls/c702-inj-inj-common-lower (C < A, C < B: inj{A,T}(a) against inj{B,T}(b),
  // apart, no rule applies, the start final). Not read: a side whose head is a variable, a function
  // or any symbol the test does not select (an element of S1 no production in scope builds, which
  // t831 [ruling] (2) leaves unruled), which keeps ticketInj. It goes through injInjAt as
  // injInjApart does, so the convention is read only where the text declares exactly one
  // sortInjection{}() symbol (kk:t841-several-sort-injections [ruling] (4), (8): with several,
  // injInjSym's unstated fact). The alternative (MUTATIONS.toml t831-inj-ctor-common-lower-unread):
  // the rule removed, the pair kept at ticketInj.
  rule [t831-inj-ctor-common-lower]: injCtorLower(facts(Fu, Di, In, At, Sy), F:KoreSymbolId, A:KoreSort, P:KorePattern, D:KoreSort, V:KorePattern, S:KoreSort)
    => injSym(Sy, At, F) andBool A =/=K D andBool subBelow(A, S) in Fu andBool subBelow(D, S) in Fu
       andBool S =/=K `kore'Sort'App`(#token("SortK", "KoreId"), .KoreSorts)
       andBool (ctorOutside(facts(Fu, Di, In, At, Sy), P, A, D) orBool ctorOutside(facts(Fu, Di, In, At, Sy), V, D, A))
  rule injCtorLower(_, _, _, _, _, _, _) => false [owise]
  rule ctorOutside(facts(Fu, _, _, At, Sy), `kore'App`(C:KoreSymbolId, .KoreSorts, _:KorePatterns), S1:KoreSort, S2:KoreSort)
    => t401Selected(Sy, At, Fu, C, S1) andBool notBool subBelow(S1, S2) in Fu andBool notBool subOpen(Fu, S2)   // NAMING2 (V01): S1 not below S2 only off a schema
  rule ctorOutside(_, _, _, _) => false [owise]

  // The value of an injection application (section 7): the injection of each value of its
  // argument. A value inj{X,A}(W) injected along A < B, with X < A and X < B written, is the one
  // element inj{X,B}(W) (the triangle at X < A < B), written so; any other value V is inj{A,B}(V).
  rule injCxFacts(ectx(Fa, _, _, _, _, _)) => Fa
  rule evParam(Cx, Sg, Stk, Th, P:KorePattern) => injVals(injCxFacts(Cx), P, ev(Cx, Sg, Stk, Th, injArg(P)))
    requires injApp(cxSy(Cx), cxAt(Cx), P)
  // KEQSLICE: KEQUAL.ite at a passing instance, wherever it stands, as every hook is applied since
  // INTB2 (t405-hook-anywhere).
  rule evParam(Cx, Sg, Stk, Th, P:KorePattern) => iteAt(Cx, Sg, Stk, Th, P)
    requires notBool injApp(cxSy(Cx), cxAt(Cx), P) andBool iteApp(cxSy(Cx), cxAt(Cx), P)
  // KDPARAM: a silent hook at an instance (below), wherever it stands, as section 11 reads it. A
  // SUBSTITUTION hook (SUBSTSLICE, substApp) is one K's text describes, outside undClass and
  // worldClass, so silentParamApp admits none; the guard states that apartness in the rule, so the
  // two rules are disjoint by their conditions (their right sides differ).
  rule evParam(Cx, Sg, Stk, Th, P:KorePattern) => silentAt(Cx, Sg, P, evArgs(Cx, Sg, Stk, Th, iteArgs(P)))
    requires notBool injApp(cxSy(Cx), cxAt(Cx), P) andBool notBool iteApp(cxSy(Cx), cxAt(Cx), P) andBool notBool substApp(cxSy(Cx), cxAt(Cx), P)
             andBool silentParamApp(cxSy(Cx), cxAt(Cx), P)
  // kk:t405-hook-attribute (D), [ruling.kore] (3): a literal of a domain is one element wherever it
  // stands, so a \dv is read in an equation's premise and right side as at the start (INTB2;
  // before, only where Stk was empty, else unsupported:eq-non-ground).
  rule [t405-dv-anywhere]: evParam(Cx, _, _, _, P:KorePattern) => evOther(Cx, true, P) [owise]
  rule injVals(Fa, I:KorePattern, vals(L)) => vals(injAll(Fa, I, L))
  rule injVals(_, _, E) => E [owise]
  rule injAll(_, _, .List) => .List
  rule injAll(Fa, I:KorePattern, ListItem(V:KorePattern) L) => ListItem(injOne(Fa, I, V)) injAll(Fa, I, L)
  rule injAll(Fa, I:KorePattern, ListItem(X) L) => ListItem(X) injAll(Fa, I, L) [owise]
  rule injOne(Fa, `kore'App`(F:KoreSymbolId, `kore'Sorts`(A:KoreSort, `kore'Sorts`(B:KoreSort, .KoreSorts)), _:KorePatterns),
              `kore'App`(F, `kore'Sorts`(X:KoreSort, `kore'Sorts`(A, .KoreSorts)), Ws:KorePatterns))
    => `kore'App`(F, `kore'Sorts`(X, `kore'Sorts`(B, .KoreSorts)), Ws)
    requires injLink(Fa, F, `kore'Sorts`(X, `kore'Sorts`(A, .KoreSorts))) andBool injLink(Fa, F, `kore'Sorts`(A, `kore'Sorts`(B, .KoreSorts)))
     andBool injLink(Fa, F, `kore'Sorts`(X, `kore'Sorts`(B, .KoreSorts)))
  rule injOne(_, I:KorePattern, V:KorePattern) => injWrap(I, V) [owise]
  rule injWrap(`kore'App`(F:KoreSymbolId, Ss:KoreSorts, _:KorePatterns), V:KorePattern) => `kore'App`(F, Ss, `kore'Patterns`(V, .KorePatterns))
  rule injWrap(_, V:KorePattern) => V [owise]   // evParam passes an injection application only

  // ---------------------------------------------------------------- SUBSTSLICE: SUBSTITUTION.substOne and substMany at an instance
  //
  // kk:t742-kvar-sort (settled); kk:t476-substitution-capture-aware (unsettled; registry rows
  // substitution-variable-position, default variable-last, and substitution-uncovered-argument,
  // default uncovered-no-value); kk:t454-sort-parametric-hook-signature; HOOK-PLAN gap G13. k-rust-a8's
  // ruling (2026-11-29): the value is computed by kore.k in K over the text's own terms, as RANGEMAP's
  // and BUFFER's are; no host evaluator is called.
  //
  // KVar. A sort declared with hook{}("KVAR.KVar") is KVar's domain (t742, its statement; in a written
  // text the sort hook carries that domain, its (7)): its elements are the texts of the form
  // [A-Za-z_][A-Za-z0-9_]*, each one element given by its text, two texts two elements, and no other
  // element. So a \dv of such a sort whose decoded string is such a text is one KVar, written in its
  // one spelling (strDv), and two of different texts are apart: dvLitTok with both facts (rule
  // t742-kvar-domain), read as TOKENSLICE reads a hookless token. A \dv of another string writes the
  // text of no KVar: a \dv with no literal (dvLitNone, the missing fact's answer, as at Int's).
  //
  // The symbols. F{V}(A1, ..., An) : R declared with hook{}("SUBSTITUTION.substOne") or
  // hook{}("SUBSTITUTION.substMany"), one sort parameter, applied at S, passes t405 [ruling.kore] (2)'s
  // test per instance (t454 (2)) where the instance's sorts are the library's (substitution.md:95-96):
  // (S, KItem, KItem) : S for substOne, (S, M) : S for substMany, M a Map sort as section 12's
  // collSortIs reads one (substApp). There, whether or not a sentence of the text applies F (plainHook,
  // true since HOOKSENT, section 12: a value holding an unnamed element a sentence names is still that element in every model), the arguments are evaluated (one with no value leaves none,
  // kk:t10-fn-innermost) and the value is t476's:
  //   - The KVar of T[A / B] is B, and A the KItem put in its place (t476 (6), registry default
  //     variable-last; rule t476-variable-last). The keys of T[M] are M's keys, each with its value
  //     (mapPairs reads the map value's standing term, its keys pairwise two by the evaluation that
  //     built it, section 12's dec).
  //   - Which argument is a KVar (kvarOf): a KItem value inj{K, KItem}(\dv{K}(L)), K a KVar sort and L
  //     a KVar's text, is that KVar. A value the matcher finds apart from inj{K, KItem}(X:K) at each
  //     KVar sort K of the text (match, section 4: an injection from a sort with no sort below both,
  //     t401 (2); a constructor, t401 (1)) is no KVar, the argument t476 (7) names. Anything else (no
  //     KVar sort declared, not exactly one injection symbol, a match not apart) is not read.
  //   - The walk (sw): T with each free occurrence of a key replaced by its value, all at once
  //     (t476 (2), "atomically": a value put in is not walked again), and nothing else of T changed.
  //     An occurrence of a KVar is a \dv of a KVar sort, at its own sort or injected,
  //     inj{K, S}(\dv{K}(L)) at S. A constructor application (ctorSym) is walked argument by
  //     argument, and an injection of any other value inside. A constructor declared with binder{}()
  //     of two or more arguments binds the KVar of its first (substitution.md:65-68, as t476 (2) reads
  //     binder): in its last, the bound term, that KVar's occurrences are bound and stay (rule
  //     t476-bound-stays); an argument between the first and the last is outside the bound term, so
  //     there they are free and replaced and no value put in is captured by that binder (t796 (2),
  //     (6); rule t796-middle-free); the binding occurrence itself is never walked. A \dv of any
  //     other sort holds no KVar.
  //   - Placement (place): the value V, a KItem, put at the occurrence's sort S is the element it is
  //     there: V itself at KItem, W where V is inj{S, KItem}(W), inj{Q, S}(W) where V is
  //     inj{Q, KItem}(W) with Q < S in the closed relation (the triangle at Q < S < KItem). Otherwise
  //     the term the description names is no term of T's sort: the ill-sorted replacement t476 (7)
  //     names.
  //   - Capture: where V has a free KVar that a binder the walk crossed to reach the occurrence binds,
  //     the operation prevents the capture and its value is one term no sentence names (t476 (3),
  //     kk:t14-total-no-equation's shape; rule t476-capture-prevented): the unnamed application
  //     F{S}(Vs) itself, one element (rule t476-capture-unnamed), as section 11's unnamed values are.
  //     So no bound variable is renamed, and every value without a capture is the walk's term.
  //   - Uncovered (a KVar place or key holding no KVar, or an ill-sorted replacement at an occurrence):
  //     t476 (7), registry default uncovered-no-value (KCore's rel58): T[A / B] and T[M] substitute a
  //     KItem for a KVar and are not total, so where there is no KVar to substitute for, or the term
  //     the description names is no term of T's sort, the partial operation has no value (rule
  //     t476-uncovered-no-value). An uncovered argument decides before a capture or a part not
  //     read: the description names no term of T's sort there, whatever else the walk meets.
  // Not read (ticketSubstUnread): a value the walk meets that is no constructor application,
  // injection or \dv (an unnamed or residual application, a collection term), a binder of fewer than
  // two arguments or whose first argument is no KVar \dv (t796 (7) rules neither), a KVar
  // \dv with no literal, and a KVar argument the facts do not decide. The symbol in a left side
  // keeps the gate's ticketParam.
  rule kvarText(T) => false requires T ==String ""
  rule kvarText(T) => findString("ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz_", substrString(T, 0, 1), 0) >=Int 0
                      andBool kvarChars(substrString(T, 1, lengthString(T)))
    requires T =/=String ""
  rule kvarChars(T) => true requires T ==String ""
  rule kvarChars(T) => findString("ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789_", substrString(T, 0, 1), 0) >=Int 0
                       andBool kvarChars(substrString(T, 1, lengthString(T)))
    requires T =/=String ""
  rule dvRead(At, S:KoreSort) => true requires domainSort(At, S, "KVAR.KVar") [priority(40)]
  rule [t742-kvar-domain]: litOf(At, S:KoreSort, L:KoreString) => kvarLit(decodeLit(unquote(kstring(L))))
    requires domainSort(At, S, "KVAR.KVar") andThenBool notBool domainSort(At, S, "STRING.String")
             andThenBool notBool domainSort(At, S, "BYTES.Bytes") andThenBool notBool domainSort(At, S, "FLOAT.Float")
             andThenBool notBool tokenSort(At, S) [priority(40)]   // andThenBool: BYTESSLICE's litOf states why
  rule kvarLit(decOk(T)) => dvLitTok(true, true, T) requires kvarText(T)
  rule kvarLit(decOk(T)) => dvLitNone requires notBool kvarText(T)
  rule kvarLit(decBad) => dvLitEsc   // reached by no lexed text, as at strLit

  // The symbols at a passing instance.
  rule substApp(Sy, At, `kore'App`(F:KoreSymbolId, Ss:KoreSorts, _:KorePatterns)) => substSigOf(Sy, At, hookOf(At, F), Sy:Map [ F ] orDefault F, Ss)
    requires F in_keys(Sy)
  rule substApp(_, _, _) => false [owise]
  rule substSigOf(Sy, At, H, sym(`kore'SortVars`(V:KoreId, .KoreSortVars), As:KoreSorts, R:KoreSort, _), Ss:KoreSorts)
    => substInst(Sy, At, H, instOf(`kore'SortVars`(V, .KoreSortVars), Ss, .Map), As, R)
  rule substSigOf(_, _, _, _, _) => false [owise]   // another number of sort parameters, or an alias
  rule substInst(Sy, At, H, theta(Th), As:KoreSorts, R:KoreSort) => substSortsOk(Sy, At, H, substSorts(Th, As), substSort(Th, R))
  rule substInst(_, _, _, _, _, _) => false [owise]   // another number of sort arguments (paramCount)
  rule substSortsOk(_, _, H, `kore'Sorts`(T:KoreSort, `kore'Sorts`(A:KoreSort, `kore'Sorts`(B:KoreSort, .KoreSorts))), R:KoreSort)
    => H ==String "SUBSTITUTION.substOne" andBool T ==K R andBool A ==K kitemSort() andBool B ==K kitemSort()
  rule substSortsOk(Sy, At, H, `kore'Sorts`(T:KoreSort, `kore'Sorts`(M:KoreSort, .KoreSorts)), R:KoreSort)
    => H ==String "SUBSTITUTION.substMany" andBool T ==K R andBool collSortIs(Sy, At, M, collMap)
  rule substSortsOk(_, _, _, _, _) => false [owise]
  // The gate and the value, beside section 16's injections and KEQSLICE's ite.
  rule fnOther(Sy, At, P:KorePattern, B) => fnTerms(Sy, At, iteArgs(P), B)
    requires notBool injApp(Sy, At, P) andBool notBool iteApp(Sy, At, P) andBool substApp(Sy, At, P)
  rule rhsParamGate(Sy, At, P:KorePattern, B) => rhsGates(Sy, At, iteArgs(P), B)
    requires notBool injApp(Sy, At, P) andBool notBool iteApp(Sy, At, P) andBool substApp(Sy, At, P)
  rule evParam(Cx, Sg, Stk, Th, P:KorePattern) => substAt(Cx, Sg, P, evArgs(Cx, Sg, Stk, Th, iteArgs(P)))
    requires notBool injApp(cxSy(Cx), cxAt(Cx), P) andBool notBool iteApp(cxSy(Cx), cxAt(Cx), P) andBool substApp(cxSy(Cx), cxAt(Cx), P)

  // The walk's results, the worse first where two meet (sWorse, as worseEv): an uncovered argument,
  // then a part not read (the lesser ticket), then a capture.
  rule sRank(sStop(_)) => 4
  rule sRank(sUncov) => 3
  rule sRank(sUnread(_)) => 2
  rule sRank(sCapture) => 1
  rule sRank(_) => 0 [owise]
  rule sWorse(R1, R2) => R1 requires sRank(R1) >Int sRank(R2)
  rule sWorse(R1, R2) => R2 requires sRank(R1) <Int sRank(R2)
  rule sWorse(sUnread(T1), sUnread(T2)) => sUnread(T1) requires notBool T2 <String T1
  rule sWorse(sUnread(T1), sUnread(T2)) => sUnread(T2) requires T2 <String T1
  rule sWorse(R1, _) => R1 [owise]
  rule sCons(sOk(P:KorePattern), sOks(Ps:KorePatterns)) => sOks(`kore'Patterns`(P, Ps))
  rule sCons(R1, R2) => sWorse(R1, R2) [owise]
  rule swWrap(F:KoreSymbolId, Ss:KoreSorts, sOks(Ps:KorePatterns)) => sOk(`kore'App`(F, Ss, Ps))
  rule swWrap(_, _, R) => R [owise]

  // The application's value, its residual mark read back first (as hookAtBy reads one, section 11).
  // The walk's value replaces the application, and it need not hold every argument: T[A / B] with B
  // free nowhere in T is T, which holds no part of A, and T[M] drops each value of M whose key does
  // not occur. The application is strict (kk:t30-hooks-strict: a symbol's interpretation is extended
  // to sets pointwise), so where a part of an argument's value denotes nothing, A's or a map value's
  // included, the application denotes nothing too, and T does not. So the value is checked to hold
  // every part of unknown definedness the three (or two) values hold, keptIn (section 12; lane
  // DEFDROP), as a collection hook's and KEQUAL.ite's are: a value that drops one answers
  // silentAnswer at the first evaluation, and at the step's second (pDropMark) is marked, and the
  // step's successor is conditioned on the dropped part's \ceil (rule [t423-cond-end-hook-dropped]).
  // A prevented capture's value (the application itself) and an uncovered one (none) lose nothing.
  rule substAt(_, Sg, `kore'App`(F:KoreSymbolId, Ss:KoreSorts, _:KorePatterns), argVals(Vs:KorePatterns)) => vals(ListItem(`kore'App`(F, Ss, Vs)))
    requires pResid(`kore'App`(F, Ss, Vs)) in_keys(Sg)
  rule [defdrop-subst-kept]: substAt(Cx, Sg, `kore'App`(F:KoreSymbolId, Ss:KoreSorts, _:KorePatterns), argVals(Vs:KorePatterns))
    => keptIn(cxAt(Cx), Sg, keptResidsAll(cxAt(Cx), Sg, Vs), substBy(`kore'App`(F, Ss, Vs), plainHook(Cx, F), hookOf(cxAt(Cx), F), substVal(cxFa(Cx), hookOf(cxAt(Cx), F), Vs)))
    requires notBool pResid(`kore'App`(F, Ss, Vs)) in_keys(Sg)
  // DEFDROP2 (DEFDROP-01): at a step's second evaluation (pDropMark) an argument may be a marked
  // value dropMark(V, Ds), which denotes V where each of Ds has a value and nothing elsewhere. The
  // operation is strict in it (kk:t30-hooks-strict (1)), so its value there is its value at V where
  // every D has a value and nothing elsewhere: the value at the unmarked arguments, marked with the
  // same Ds. The walk reads the unmarked arguments and never a mark as a term: a mark is no KVar,
  // injection or constructor, and read as one it made a used replacement look uncovered (no value)
  // and dropped a valid successor.
  rule [defdrop2-subst-marked]: substAt(Cx, Sg, `kore'App`(F:KoreSymbolId, Ss:KoreSorts, Ps:KorePatterns), argVals(Vs:KorePatterns))
    => substMarked(markDsAll(Vs), substAt(Cx, Sg, `kore'App`(F, Ss, Ps), argVals(unmarkAll(Vs))))
    requires markDsAll(Vs) =/=K .List andBool notBool pResid(`kore'App`(F, Ss, Vs)) in_keys(Sg) [priority(45)]
  rule substMarked(Ds, vals(ListItem(V:KorePattern))) => vals(ListItem(dropMark(V, Ds)))
  rule substMarked(_, E) => E [owise]   // no value (an uncovered argument) or a stop: the marks add nothing
  rule substAt(_, _, _, argNone) => vals(.List)
  rule substAt(_, _, _, argStop(E)) => E
  rule substAt(_, _, _, _) => evStop(unsupported(ticketUnbuilt())) [owise]   // substApp admits a declared symbol only
  rule substBy(_, true, _, sOk(V:KorePattern)) => vals(ListItem(V))
  rule [t476-capture-unnamed]: substBy(P:KorePattern, true, _, sCapture) => vals(ListItem(P))
  rule [t476-uncovered-no-value]: substBy(_, true, _, sUncov) => vals(.List)
  rule substBy(_, true, _, sUnread(T)) => evStop(unsupported(T))
  rule substBy(_, true, _, sStop(E)) => E
  rule substBy(_, true, _, sOks(_)) => evStop(unsupported(ticketUnbuilt()))   // the walk of one value gives one

  // The head's one value (section 12's headValueAt, at sort arguments): the application at a prevented
  // capture is one element, read from the same answer the value is (substVal's sCapture), as headGuard
  // reads an H1 hook's unnamed value; elsewhere the written facts' Why stands. Every term the readers
  // meet here is a value the evaluation built. Since HOOKSENT a symbol a sentence applies is met here
  // too; the one-element fact is t476's of the hook, so it holds in every model whatever the sentence.
  // Apart from PRINTKORE's rule by printInst: substApp admits a SUBSTITUTION hook only (substSortsOk),
  // printInst KREFLECTION.printKORE only, so no symbol meets both.
  rule headValueAt(Fa, F:KoreSymbolId, `kore'Sorts`(S:KoreSort, Ss:KoreSorts), Ps:KorePatterns) => substHead(oneValueAt(Fa, F, `kore'Sorts`(S, Ss)), Fa, F, Ps)
    requires substApp(cxSyOf(Fa), cxAtOf(Fa), `kore'App`(F, `kore'Sorts`(S, Ss), Ps)) andBool notBool printInst(Fa, F)
  rule substHead(noWhy, _, _, _) => noWhy
  rule substHead(W, Fa, F:KoreSymbolId, Ps:KorePatterns) => #if substVal(Fa, hookOf(cxAtOf(Fa), F), Ps) ==K sCapture #then noWhy #else W #fi
    requires W =/=K noWhy
  // The pairs of a map value: the standing term of its unit, element and concatenation symbols
  // (section 12), whose keys the evaluation that built it found pairwise two (dec).
  rule mapPairs(facts(Fu, Di, In, At, Sy), `kore'App`(G:KoreSymbolId, .KoreSorts, Ps:KorePatterns))
    => mapPairsBy(facts(Fu, Di, In, At, Sy), collRole(collMap, hookOf(At, G)), Ps)
    requires c1Sym(Sy, At, G)
  rule mapPairs(_, _) => decStop(evStop(unsupported(ticketCollArg()))) [owise]
  rule mapPairsBy(_, roleUnit, .KorePatterns) => decItems(.List)
  rule mapPairsBy(_, roleElem, `kore'Patterns`(K:KorePattern, `kore'Patterns`(V:KorePattern, .KorePatterns))) => decItems(ListItem(pr(K, V)))
  rule mapPairsBy(Fa, roleConcat, `kore'Patterns`(A:KorePattern, `kore'Patterns`(B:KorePattern, .KorePatterns))) => pairsJoin(mapPairs(Fa, A), mapPairs(Fa, B))
  rule mapPairsBy(_, _, _) => decStop(evStop(unsupported(ticketCollArg()))) [owise]
  rule pairsJoin(decItems(A), decItems(B)) => decItems(A B)
  rule pairsJoin(decStop(E), _) => decStop(E)
  rule pairsJoin(decItems(_), decStop(E)) => decStop(E)
  rule pairsJoin(_, _) => decStop(evStop(unsupported(ticketUnbuilt()))) [owise]   // mapPairs gives no decNone
  rule substVal(Fa, "SUBSTITUTION.substOne", `kore'Patterns`(T:KorePattern, `kore'Patterns`(A:KorePattern, `kore'Patterns`(B:KorePattern, .KorePatterns))))
    => substOneBy(Fa, T, A, B)
  rule substVal(Fa, "SUBSTITUTION.substMany", `kore'Patterns`(T:KorePattern, `kore'Patterns`(M:KorePattern, .KorePatterns)))
    => substMap(Fa, T, mapPairs(Fa, M))
  rule substVal(_, _, _) => sUnread(ticketUnbuilt()) [owise]   // substApp admits these two shapes only
  // kk:t476-substitution-capture-aware (6), registry parameter substitution-variable-position, decided
  // default variable-last: B, after the slash, is the KVar replaced, A the KItem put in its place.
  rule [t476-variable-last]: substOneBy(Fa, T, A, B) => substKV(Fa, T, kvarOf(Fa, B), A)
  rule substKV(Fa, T, kvIs(X:KorePattern), V:KorePattern) => sw(Fa, X |-> V, .Set, T)
  rule substKV(_, _, kvNone, _) => sUncov
  rule substKV(_, _, kvBad(Q), _) => sUnread(Q)
  rule substMap(Fa, T, decItems(L)) => substPairs(Fa, T, L, .Map, sOks(.KorePatterns))
  rule substMap(_, _, decStop(E)) => sStop(E)
  rule substMap(_, _, decNone) => sStop(vals(.List))   // the map has no value: evArgs gave it one, so none is reached
  rule substPairs(Fa, T, .List, M, sOks(_)) => sw(Fa, M, .Set, T)
  rule substPairs(_, _, .List, _, R) => R [owise]
  rule substPairs(Fa, T, ListItem(pr(K:KorePattern, V:KorePattern)) L, M, R) => substPair(Fa, T, kvarOf(Fa, K), V, L, M, R)
  rule substPairs(_, _, ListItem(_) _, _, _) => sUnread(ticketUnbuilt()) [owise]   // dec gives a Map's pairs
  rule substPair(Fa, T, kvIs(X:KorePattern), V, L, M, R) => substPairs(Fa, T, L, M:Map [ X <- V ], R)
  rule substPair(Fa, T, kvNone, _, L, M, R) => substPairs(Fa, T, L, M, sWorse(sUncov, R))
  rule substPair(Fa, T, kvBad(Q), _, L, M, R) => substPairs(Fa, T, L, M, sWorse(sUnread(Q), R))

  // Which value is a KVar: kvIs of its \dv in its one spelling, kvNone where apart from every KVar.
  rule kvarSort(Fa, S:KoreSort) => domainSort(cxAtOf(Fa), S, "KVAR.KVar")
  // An injection is the KVar it is applied to only along the written subsort relation (lane DEFDROP,
  // REV6-06): kk:t399-inj-coherence-convention's conventions (one-to-one, the triangle) hold at the
  // pairs the subsort{K, S}() sentences write, closed (subBelow, section 18; t399 [ruling.kore] (2)
  // to (4)), and there inj{K, S}(x) is x seen at S. Off the relation inj{K, S} is a symbol as any
  // other (kk:t413-inj-no-subsort-pair): inj{K, S}(x) is whatever element the text's sentences
  // leave it, which may be a constant of S with no KVar in it, so it is no occurrence of x.
  rule kvarInj(facts(Fu, Di, In, At, Sy), `kore'App`(F:KoreSymbolId, `kore'Sorts`(K:KoreSort, `kore'Sorts`(S:KoreSort, .KoreSorts)), `kore'Patterns`(\dv { K2:KoreSort } ( _:KoreString ), .KorePatterns)))
    => injIs(facts(Fu, Di, In, At, Sy), F) andBool K ==K K2 andBool kvarSort(facts(Fu, Di, In, At, Sy), K) andBool subBelow(K, S) in Fu
  rule kvarInj(_, _) => false [owise]
  rule kvarOf(Fa, B:KorePattern) => kvarOfBy(Fa, kvarInj(Fa, B), B)
  rule kvarOfBy(Fa, true, `kore'App`(_:KoreSymbolId, `kore'Sorts`(K:KoreSort, _:KoreSorts), `kore'Patterns`(\dv { _:KoreSort } ( L:KoreString ), .KorePatterns))) => kvKey(Fa, K, L)
  // The KVar sorts and the injection symbols in the text's order (attrIds, symIds, section 2): kvApart
  // reads whether the injection symbols are exactly one, and kvApartAll answers kvNone where every
  // KVar sort is apart and the one ticket otherwise, the same for every order.
  rule kvarOfBy(Fa, false, B:KorePattern) => kvApart(Fa, kvarSorts(cxAtOf(Fa), attrIds(cxAtOf(Fa))), injSyms(cxAtOf(Fa), symIds(cxAtOf(Fa))), B)
  rule kvarOfBy(_, _, _) => kvBad(ticketUnbuilt()) [owise]   // kvarInj gives true at that shape only
  rule kvKey(Fa, K:KoreSort, L:KoreString) => kvKeyBy(K, litOf(cxAtOf(Fa), K, L))
  rule kvKeyBy(K:KoreSort, dvLitTok(true, _, T)) => kvIs(strDv(K, T))
  rule kvKeyBy(_, _) => kvBad(ticketSubstUnread()) [owise]
  // A binder's binding occurrence (swHead, fvHead): its KVar where its sort is a KVar sort, else
  // unread; one rule each, so the read of the KVar is never an operand a conditional discards.
  rule kvBinding(true, Fa, K:KoreSort, L:KoreString) => kvKey(Fa, K, L)
  rule kvBinding(false, _, _, _) => kvBad(ticketSubstUnread())
  rule kvApart(_, .List, _, _) => kvBad(ticketSubstUnread())   // the text declares no KVar sort
  rule kvApart(Fa, ListItem(K:KoreSort) Ks, ListItem(F:KoreSymbolId), B:KorePattern) => kvApartAll(Fa, ListItem(K) Ks, F, B)
  rule kvApart(_, _, _, _) => kvBad(ticketSubstUnread()) [owise]   // not exactly one injection symbol
  rule kvApartAll(_, .List, _, _) => kvNone
  rule kvApartAll(Fa, ListItem(K:KoreSort) Ks, F:KoreSymbolId, B:KorePattern)
    => kvApartBy(match(Fa, `kore'App`(F, `kore'Sorts`(K, `kore'Sorts`(kitemSort(), .KoreSorts)), `kore'Patterns`(`kore'ElemVar`(#token("VarKVar", "KoreId"), K), .KorePatterns)), B), Fa, Ks, F, B)
  rule kvApartAll(_, ListItem(_) _, _, _) => kvBad(ticketUnbuilt()) [owise]   // kvarSorts gives sorts
  rule kvApartBy(apart, Fa, Ks, F:KoreSymbolId, B:KorePattern) => kvApartAll(Fa, Ks, F, B)
  rule kvApartBy(_, _, _, _, _) => kvBad(ticketSubstUnread()) [owise]   // matched (a KVar not written as a token) or undecided
  rule kvarSorts(_, .List) => .List
  rule kvarSorts(At, ListItem(N:KoreId) L) => ListItem(`kore'Sort'App`(N, .KoreSorts)) kvarSorts(At, L)
    requires domainSort(At, `kore'Sort'App`(N, .KoreSorts), "KVAR.KVar")
  rule kvarSorts(At, ListItem(_) L) => kvarSorts(At, L) [owise]

  // The walk: facts, each key's value, the KVars bound where the walk stands, a value.
  // Each test is the subject of one rule per answer (skindInj, skindCtor), so no test that reads the
  // facts is an operand a conditional or an andBool discards: a discarded operand holding the facts
  // leaves their definedness an open condition of the run, which a backend that skips it never reads.
  rule skindOf(Fa, `kore'App`(F:KoreSymbolId, Ss:KoreSorts, Ps:KorePatterns))
    => skindInj(injApp(cxSyOf(Fa), cxAtOf(Fa), `kore'App`(F, Ss, Ps)), Fa, F, Ss, Ps)
  rule skindOf(_, _) => skOther [owise]
  // An injection is walked (its argument's KVars its own) only along the written relation (kvarInj's
  // comment; lane DEFDROP): off it the application is no image of its argument, skOther, not read.
  rule skindInj(true, Fa, F:KoreSymbolId, Ss:KoreSorts, Ps:KorePatterns) => skindRel(injOnRel(Fa, Ss), Fa, F, Ss, Ps)
  rule skindRel(true, Fa, F:KoreSymbolId, Ss:KoreSorts, Ps:KorePatterns) => #if kvarInj(Fa, `kore'App`(F, Ss, Ps)) #then skInjVar #else skInj #fi
  rule skindRel(false, _, _, _, _) => skOther
  rule injOnRel(facts(Fu, _, _, _, _), `kore'Sorts`(K:KoreSort, `kore'Sorts`(S:KoreSort, .KoreSorts))) => subBelow(K, S) in Fu
  rule injOnRel(_, _) => false [owise]
  rule skindInj(false, Fa, F:KoreSymbolId, .KoreSorts, _:KorePatterns) => skindCtor(ctorSym(cxSyOf(Fa), cxAtOf(Fa), F), Fa, F)
  rule skindInj(false, _, _, `kore'Sorts`(_:KoreSort, _:KoreSorts), _) => skOther
  rule skindCtor(true, Fa, F:KoreSymbolId) => #if binderAttr(cxAtOf(Fa), F) #then skBinder #else skCtor #fi
  rule skindCtor(false, _, _) => skOther
  // A \dv by one rule each (swDv by whether its sort is a KVar sort), so the read of its KVar, which
  // holds the facts, is never an operand a conditional discards.
  rule sw(Fa, M, Bd, \dv { S:KoreSort } ( L:KoreString )) => swDv(kvarSort(Fa, S), Fa, M, Bd, S, L)
  rule swDv(true, Fa, M, Bd, S:KoreSort, L:KoreString) => swVar(Fa, M, Bd, S, kvKey(Fa, S, L), \dv { S } ( L ))
  rule swDv(false, _, _, _, S:KoreSort, L:KoreString) => sOk(\dv { S } ( L ))
  rule sw(Fa, M, Bd, `kore'App`(F:KoreSymbolId, Ss:KoreSorts, Ps:KorePatterns)) => swHead(Fa, M, Bd, skindOf(Fa, `kore'App`(F, Ss, Ps)), `kore'App`(F, Ss, Ps))
  rule sw(_, _, _, _) => sUnread(ticketSubstUnread()) [owise]
  rule swAll(_, _, _, .KorePatterns) => sOks(.KorePatterns)
  rule swAll(Fa, M, Bd, `kore'Patterns`(P:KorePattern, Ps:KorePatterns)) => sCons(sw(Fa, M, Bd, P), swAll(Fa, M, Bd, Ps))
  rule swHead(Fa, M, Bd, skInjVar, `kore'App`(F:KoreSymbolId, `kore'Sorts`(K:KoreSort, `kore'Sorts`(S:KoreSort, .KoreSorts)), `kore'Patterns`(\dv { K2:KoreSort } ( L:KoreString ), .KorePatterns)))
    => swVar(Fa, M, Bd, S, kvKey(Fa, K, L), `kore'App`(F, `kore'Sorts`(K, `kore'Sorts`(S, .KoreSorts)), `kore'Patterns`(\dv { K2 } ( L ), .KorePatterns)))
  rule swHead(Fa, M, Bd, skInj, `kore'App`(F:KoreSymbolId, Ss:KoreSorts, `kore'Patterns`(P:KorePattern, .KorePatterns)))
    => swWrap(F, Ss, sCons(sw(Fa, M, Bd, P), sOks(.KorePatterns)))
  rule swHead(Fa, M, Bd, skCtor, `kore'App`(F:KoreSymbolId, Ss:KoreSorts, Ps:KorePatterns)) => swWrap(F, Ss, swAll(Fa, M, Bd, Ps))
  rule swHead(Fa, M, Bd, skBinder, `kore'App`(F:KoreSymbolId, _:KoreSorts, `kore'Patterns`(\dv { K:KoreSort } ( L:KoreString ), `kore'Patterns`(B1:KorePattern, Bs:KorePatterns))))
    => swBind(Fa, M, Bd, F, \dv { K } ( L ), kvBinding(kvarSort(Fa, K), Fa, K, L), `kore'Patterns`(B1, Bs))
  rule swHead(_, _, _, _, _) => sUnread(ticketSubstUnread()) [owise]   // skOther; a binder of fewer than two arguments or with no \dv first
  // An occurrence of the KVar X at the sort S: replaced where X is a key, else kept.
  rule swVar(Fa, M, Bd, S:KoreSort, kvIs(X:KorePattern), _) => swPut(Fa, Bd, S, {M:Map [ X ]}:>KorePattern) requires X in_keys(M)
  rule swVar(_, M, _, _, kvIs(X:KorePattern), O:KorePattern) => sOk(O) requires notBool X in_keys(M)
  rule swVar(_, _, _, _, kvBad(T), _) => sUnread(T)
  rule swVar(_, _, _, _, kvNone, _) => sUnread(ticketUnbuilt())   // kvKey gives no kvNone
  rule swPut(Fa, Bd, S:KoreSort, V:KorePattern) => swCap(fvOf(Fa, V), Bd, place(Fa, S, V))
  rule swCap(fvs(Fs), Bd, R) => R requires intersectSet(Fs, Bd) ==K .Set
  rule [t476-capture-prevented]: swCap(fvs(Fs), Bd, R) => sWorse(sCapture, R) requires intersectSet(Fs, Bd) =/=K .Set
  rule swCap(fvBad(T), _, R) => sWorse(sUnread(T), R)
  rule place(_, S:KoreSort, V:KorePattern) => sOk(V) requires S ==K kitemSort()
  rule place(Fa, S:KoreSort, `kore'App`(F:KoreSymbolId, `kore'Sorts`(Q:KoreSort, `kore'Sorts`(_:KoreSort, .KoreSorts)), `kore'Patterns`(W:KorePattern, .KorePatterns)))
    => placeBy(Fa, F, Q, S, W)
    requires S =/=K kitemSort() andBool injIs(Fa, F)
  rule place(_, _, _) => sUncov [owise]   // a KItem that is no injection, put at a sort below KItem
  rule placeBy(_, _, Q:KoreSort, S:KoreSort, W:KorePattern) => sOk(W) requires Q ==K S
  rule placeBy(facts(Fu, _, _, _, _), F:KoreSymbolId, Q:KoreSort, S:KoreSort, W:KorePattern)
    => sOk(`kore'App`(F, `kore'Sorts`(Q, `kore'Sorts`(S, .KoreSorts)), `kore'Patterns`(W, .KorePatterns)))
    requires Q =/=K S andBool subBelow(Q, S) in Fu
  rule placeBy(_, _, _, _, _) => sUncov [owise]   // Q not below S: the ill-sorted replacement of t476 (7)
  // A binder's arguments after its binding occurrence Z (kept, never walked): kk:t796 (1), (2), its
  // last is the bound term, the ones between the first and the last are outside it (swRest).
  rule swBind(Fa, M, Bd, F:KoreSymbolId, Z:KorePattern, kvIs(X:KorePattern), Rs:KorePatterns)
    => swWrap(F, .KoreSorts, sCons(sOk(Z), swRest(Fa, M, Bd, X, Rs)))
  rule swBind(_, _, _, _, _, kvBad(T), _) => sUnread(T)
  rule swBind(_, _, _, _, _, kvNone, _) => sUnread(ticketUnbuilt())   // kvKey gives no kvNone
  // kk:t476 (2): in a binder's bound term, its last argument, its KVar's occurrences are bound, so that
  // KVar is no key there and a value put in below it with that KVar free is a capture.
  rule [t476-bound-stays]: swRest(Fa, M, Bd, X:KorePattern, `kore'Patterns`(Bo:KorePattern, .KorePatterns))
    => sCons(sw(Fa, removeAll(M, SetItem(X)), Bd |Set SetItem(X), Bo), sOks(.KorePatterns))
  // kk:t796-binder-middle-nonterminals (2), (6): an argument between the first and the last is outside
  // the bound term, so it is walked as the binder's context is: its occurrences of X are free and
  // replaced, and a value put in there is captured by no binding of X.
  rule [t796-middle-free]: swRest(Fa, M, Bd, X:KorePattern, `kore'Patterns`(P:KorePattern, `kore'Patterns`(Q:KorePattern, Qs:KorePatterns)))
    => sCons(sw(Fa, M, Bd, P), swRest(Fa, M, Bd, X, `kore'Patterns`(Q, Qs)))
  rule swRest(_, _, _, _, .KorePatterns) => sUnread(ticketUnbuilt())   // swHead passes one argument at least

  // The free KVars of a value (fvOf): its occurrences of KVars not bound by a binder above them.
  // A \dv by one rule each (fvDv, as swDv), so the read of its KVar is never a discarded operand.
  rule fvOf(Fa, \dv { S:KoreSort } ( L:KoreString )) => fvDv(kvarSort(Fa, S), Fa, S, L)
  rule fvDv(true, Fa, S:KoreSort, L:KoreString) => fvKey(kvKey(Fa, S, L))
  rule fvDv(false, _, _, _) => fvs(.Set)
  rule fvOf(Fa, `kore'App`(F:KoreSymbolId, Ss:KoreSorts, Ps:KorePatterns)) => fvHead(Fa, skindOf(Fa, `kore'App`(F, Ss, Ps)), `kore'App`(F, Ss, Ps))
  rule fvOf(_, _) => fvBad(ticketSubstUnread()) [owise]
  rule fvHead(Fa, skInjVar, `kore'App`(_:KoreSymbolId, `kore'Sorts`(K:KoreSort, _:KoreSorts), `kore'Patterns`(\dv { _:KoreSort } ( L:KoreString ), .KorePatterns))) => fvKey(kvKey(Fa, K, L))
  rule fvHead(Fa, skInj, `kore'App`(_:KoreSymbolId, _:KoreSorts, `kore'Patterns`(P:KorePattern, .KorePatterns))) => fvOf(Fa, P)
  rule fvHead(Fa, skCtor, `kore'App`(_:KoreSymbolId, _:KoreSorts, Ps:KorePatterns)) => fvAll(Fa, Ps)
  rule fvHead(Fa, skBinder, `kore'App`(_:KoreSymbolId, _:KoreSorts, `kore'Patterns`(\dv { K:KoreSort } ( L:KoreString ), `kore'Patterns`(B1:KorePattern, Bs:KorePatterns))))
    => fvRest(Fa, kvBinding(kvarSort(Fa, K), Fa, K, L), `kore'Patterns`(B1, Bs))
  rule fvHead(_, _, _) => fvBad(ticketSubstUnread()) [owise]
  // A binder's free KVars, as the walk reads its scope: the last argument's less the bound KVar, and
  // the middle ones' all free (kk:t796-binder-middle-nonterminals (2)).
  rule fvRest(Fa, Kv, `kore'Patterns`(Bo:KorePattern, .KorePatterns)) => fvBind(Kv, fvOf(Fa, Bo))
  rule [t796-middle-free-fv]: fvRest(Fa, Kv, `kore'Patterns`(P:KorePattern, `kore'Patterns`(Q:KorePattern, Qs:KorePatterns)))
    => fvUnion(fvOf(Fa, P), fvRest(Fa, Kv, `kore'Patterns`(Q, Qs)))
  rule fvRest(_, _, .KorePatterns) => fvBad(ticketUnbuilt())   // fvHead passes one argument at least
  rule fvAll(_, .KorePatterns) => fvs(.Set)
  rule fvAll(Fa, `kore'Patterns`(P:KorePattern, Ps:KorePatterns)) => fvUnion(fvOf(Fa, P), fvAll(Fa, Ps))
  rule fvUnion(fvs(A), fvs(B)) => fvs(A |Set B)
  rule fvUnion(fvBad(T), _) => fvBad(T)
  rule fvUnion(fvs(_), fvBad(T)) => fvBad(T)
  rule fvKey(kvIs(X:KorePattern)) => fvs(SetItem(X))
  rule fvKey(_) => fvBad(ticketSubstUnread()) [owise]
  rule fvBind(kvIs(X:KorePattern), fvs(A)) => fvs(A -Set SetItem(X))
  rule fvBind(_, fvBad(T)) => fvBad(T)
  rule fvBind(_, _) => fvBad(ticketSubstUnread()) [owise]


  // ---------------------------------------------------------------- TOKENSLICE: hookless tokens and the token hooks
  //
  // native/HOOK-PLAN.md section 6.1 (b), the rows STRING.token2string and STRING.string2token, and
  // the token sorts with no hook (kk:t19-token-sort-pred, kk:t440-hookless-token-dv). Increment 1.
  //
  // The sort. A sort declared with the attribute hasDomainValues{}() and with no hook{}(), with no
  // sort parameter, whichever keyword declares it (tokenSort), is the written form of a token sort
  // with no hook: the token attribute tells the KORE generator that the sort is inhabited by domain
  // values (user_manual.md:610-611), and every reading of t440 is keyed on that attribute alone, the
  // written text holding no regular expression and no token production (t440 [ruling.kore] (3)). A
  // sort that carries hook{}() is outside it under every reading: its domain values are t405 D's.
  //
  // The value. A token of such a sort is given by its sort and its text (t19 (4)), and it is written
  // as a domain value of its sort whose string literal holds the text (t19 [ruling]; user_manual.md:
  // 2925). KORE decodes the literal's escapes, so every reading speaks of a \dv by its decoded string
  // (t440 (1)): the text is decoded by STRSLICE's decodeLit, and a value is written by strDv in the
  // one spelling the canonical form of a pattern gives, as a String's is (HOOK-PLAN 6.1 (c)). Two \dv
  // of one sort and one decoded string are one pattern under every reading (t440 (1), second bullet).
  //
  // What such a \dv denotes is t440's open point. The registry decides it (kcore/open-points.toml,
  // parameter hookless-token-literal), default distinct-elements: each \dv of the sort is one
  // element, at every string literal (t440 (4) (b)), and two of different decoded strings are
  // different elements ((4) (a)). The choice rule t440-distinct-elements states the two facts as
  // tokLit's two flags, the one-element fact first, the apart fact second. The alternatives, each a
  // -taken mutation of those flags (MUTATIONS.toml): unconstrained (neither fact), distinct-texts
  // (the apart fact alone) and every-string-one-element (the one-element fact alone). A fact a
  // reading does not state is the missing fact's answer, unsupported:unstated-fact ("The step",
  // Matching): the one-element fact at litWhy, as at any \dv with no literal; the apart fact at
  // tokMatch, as at two constants no sentence sets apart (c85-kplain-apart-unstated). Under a reading
  // with the apart fact, two \dv of different decoded strings share no element, so a match of one
  // against the other fails whether or not either denotes an element (t440 (4): (a) alone states
  // nothing at a \dv that denotes none, and its conjunction is empty there).
  //
  // The token hooks. t405 (A) gives STRING.token2string and STRING.string2token at any token sort,
  // which the manual names (user_manual.md:620-631; t405 reason (1)): token2string converts a token
  // to a String holding its text (Id2String, "a String containing its name", domains.md:2274), and
  // string2token a String to the token of the sort with that text, with no parsing or validation
  // (user_manual.md:634-635; domains.md:2275), so at every string (t443 (3)). Both are total
  // (domains.md:2295-2296). Their signature is read as t405 (2)'s test reads any hook's
  // (sigPasses), each argument and result sort by its domain, the token side being a token sort
  // with no hook (tokenDomain in place of a sort hook, sigSort): at a sort with a hook two texts can
  // write one element (Int's 7 and 07), and a token's text is not a function of its element there
  // (t19 (6), second bullet), so token2string's String is read at hookless sorts alone. At a sort
  // hooked INT.Int, a token sort of K's (Int's literal production is a token production) whose \dv are
  // read (section 11), the hook's test passes (the manual states it at any token sort, t527 (3)) and
  // K's text states no value there (kk:t527-token2string (4); kk:t529-string2token-hooked-sort (5)
  // leaves it unruled): a hook's point no sentence describes, hDeclSilent (rule
  // t527-token2string-hooked-silent; tokenOrInt), decided by the text's own existence basis as every
  // such point is (declSilentEv): a written one-value axiom or function{}() with total{}() (basis (a)
  // or (e), k-rust-a8's rulings of 2026-12-01 23:50 and 2026-12-02 05:00) gives the unnamed
  // application, one String no sentence names; with none, t468's rest (control c1262). Other sorts
  // with a hook (Bool, KVar, String, ...) keep the gate's ticket: KVar's \dv is read as a token
  // (hTok), and t527 states nothing at a sort with a hook, so its hookless reading must not reach
  // there. The
  // token of a text is written as the \dv of that text, which denotes it where the one-element fact
  // holds; under a reading without that fact a \dv argument has no literal (litArg) and the hook
  // answers its literal ticket. Which texts a K sort has tokens of beyond those its productions parse
  // is t443's point, of K's #token term; it adds no sentence to a written KORE text (t443 (6)).
  //
  // string2token into a sort with a hook (STR2TOK; kk:t529-string2token-hooked-sort). Its result side
  // is tokenOrHooked: a hookless token sort as above, or a sort hooked INT.Int, BOOL.Bool or
  // KVAR.KVar (tokHookOf), the three domains whose \dv text is the text of the sort's K token, so
  // that a literal of the token syntax is read by the domain's own literal reader: Int's
  // r"[\+\-]?[0-9]+" (domains.md:1210, 1215) by intLit, Bool's true and false (BOOL-SYNTAX), KVar's
  // identifiers by kvarText (kk:t742-kvar-sort (3)). At every other sort with a hook the hook keeps
  // the gate's ticket, unsupported:hook: a String's or a Bytes' K token is a quoted literal whose
  // text is not the \dv's, Float's literal forms are kk:t90-float-literal-forms's point (HOOK-PLAN
  // 6.2), and MInt, a sort with a parameter, is not read. The production is a function and, where
  // the text writes its one-value fact (oneValueWhy, the functional axiom kompile writes for a
  // symbol declared total), has exactly one value at every string (user_manual.md:546-551;
  // kk:t296-total-silent-hook (1)). The value at a string T (tokValue; tokArgs carries the result
  // sort's domain to it, read at hookApp and at hookUnnamedAt alike):
  //   - T a literal of the sort's token syntax: the token of the sort whose text is T is that
  //     literal, which denotes the element it writes (kk:t405-hook-attribute D; t529 (3), under every
  //     reading), written in its one spelling (intDv, boolDv, strDv): StringToInt("07") is 7;
  //   - T no literal of it, the one value stated: t529 (4)'s open point, decided by the registry,
  //     parameter string-to-token-no-element, default unnamed-element: one element of the sort that
  //     no sentence names, the unnamed application itself (rule t529-unnamed-element, tokEv).
  //     Its alternatives are -taken mutations of that rule (MUTATIONS.toml): no-model and rest;
  //   - T no literal of it and no one-value fact written: outside t529's point, which is of a
  //     production written total; the missing fact's answer, unsupported:unstated-fact.
  // A token sort (kk:t440-hookless-token-dv [ruling.kore] (3)'s key): a sort declaration with no sort
  // parameter that carries hasDomainValues{}(), in that form alone (dvAttr; D2-02, D2-05 (3)), and no hook
  // attribute in hook's form hook{}("NAME") (hookAttrForm, kore-theory.k; the head in another form
  // names no hook and states nothing, a8's ruling ATTRFORM-2 of 2026-12-15, lane HOOKFORM).
  rule tokenSort(At, `kore'Sort'App`(N:KoreId, .KoreSorts)) => tokAttrs(attrsAt(At, N), false, false) requires N in_keys(At)
  rule tokenSort(_, _) => false [owise]
  rule tokAttrs(.List, D, H) => D andBool notBool H
  rule tokAttrs(ListItem(A:KoreApp) L, D, H)
    => tokAttrs(L, D orBool dvAttr(A), H orBool hookAttrForm(A))
  rule tokAttrs(ListItem(_) L, D, H) => tokAttrs(L, D, H) [owise]
  // The token side of a token hook's row: no sort hook names it, so the row names it by this string,
  // which sigSort alone reads and domainSort never sees.
  rule tokenDomain() => "hasDomainValues"
  // string2token's result side: a hookless token sort, or a sort of tokHookOf's domains (STR2TOK).
  rule tokenOrHooked() => "hasDomainValues or a token hook"
  // token2string's argument side: a hookless token sort, or a sort hooked INT.Int (TOKENSLICE above;
  // kk:t527-token2string (4), HOOKSUP3).
  rule tokenOrInt() => "hasDomainValues or INT.Int"
  rule tokHookOf(At, S:KoreSort)
    => #if domainSort(At, S, "INT.Int") #then "INT.Int"
       #else #if domainSort(At, S, "BOOL.Bool") #then "BOOL.Bool"
       #else #if domainSort(At, S, "KVAR.KVar") #then "KVAR.KVar" #else "" #fi #fi #fi
  rule sigSort(At, S:KoreSort, D) => tokenSort(At, S) requires D ==String tokenDomain()
  rule sigSort(At, S:KoreSort, D)
    => #if D ==String tokenOrHooked() #then tokenSort(At, S) orBool tokHookOf(At, S) =/=String ""
       #else #if D ==String tokenOrInt() #then tokenSort(At, S) orBool domainSort(At, S, "INT.Int")
       #else domainSort(At, S, D) #fi #fi
    requires D =/=String tokenDomain()

  // The \dv read (dvRead, litOf: these are tried before H1's rules, as STRSLICE's are).
  rule dvRead(At, S:KoreSort) => true requires tokenSort(At, S) [priority(40)]
  // KDADDLIT. A sort declared with neither hook{}() nor hasDomainValues{}(), with no sort parameter
  // (bareSort), has no domain: no sentence gives its \dv a literal (t815 (5), case (b)). Under
  // kk:t815-dv-outside-domain's decided default no-sentence such a \dv is valid and read, a pattern
  // the text's own sentences alone constrain (litOf gives dvLitNone; dvNone, section 11, rule
  // t815-no-sentence-held), so the gate lets it stand (native/controls/c80-h1-unhooked-sortint).
  rule bareSort(At, `kore'Sort'App`(N:KoreId, .KoreSorts)) => bareAt(At:Map [ N ] orDefault N) requires N in_keys(At)
  rule bareSort(_, _) => false [owise]
  rule bareAt(L:List) => bareAttrs(L, false)
  // An attribute entry that is no List answers as an absent name does, false (CASTSA;
  // bareAttrs(.List, false) is true). No text reaches it: the attribute map's writer invariant
  // beside idxIn.
  rule bareAt(_) => false [owise]
  rule bareAttrs(.List, B) => notBool B
  // hook in hook's form (hookAttrForm; another form states nothing, ATTRFORM-2, lane HOOKFORM)
  rule bareAttrs(ListItem(A:KoreApp) L, B)
    => bareAttrs(L, B orBool dvAttr(A) orBool hookAttrForm(A))
  rule bareAttrs(ListItem(_) L, B) => bareAttrs(L, B) [owise]
  rule [t815-no-sentence-bare-sort]: dvRead(At, S:KoreSort) => true requires bareSort(At, S) [priority(40)]
  // kk:t440-hookless-token-dv, parameter hookless-token-literal, decided default distinct-elements.
  // A token sort carries no hook (tokenSort), so it is never STRING.String's sort; the second
  // conjunct states that, making this equation and STRSLICE's litOf apart by a complementary literal.
  rule [t440-distinct-elements]: litOf(At, S:KoreSort, L:KoreString) => tokLit(true, true, decodeLit(unquote(kstring(L))))
    requires tokenSort(At, S) andThenBool notBool domainSort(At, S, "STRING.String") [priority(40)]   // andThenBool: BYTESSLICE's litOf states why
  rule tokLit(O, A, decOk(T)) => dvLitTok(O, A, T)
  rule tokLit(_, _, decBad) => dvLitEsc   // reached by no lexed text, as at strLit
  rule litWhy(dvLitTok(true, _, _)) => noWhy
  rule litWhy(dvLitTok(false, _, _)) => why(unsupported(ticketUnstated()))
  rule dvSpell(dvLitTok(true, _, T), S:KoreSort, _) => strDv(S, T)
  // Two \dv of one token sort matched, of different written texts (dvMatch): one decoded string is
  // one pattern; two are apart where the apart fact is stated, else the fact is missing.
  rule dvMatchBy(false, dvLitTok(_, A1, T1), dvLitTok(_, A2, T2)) => tokMatch(T1 ==String T2, A1 andBool A2) [priority(40)]
  rule tokMatch(true, _) => matched(.Map)
  rule tokMatch(false, true) => apart
  rule tokMatch(false, false) => undecided(unsupported(ticketUnstated()))

  // The token hooks (hookSig, hookValue, encodeH): a token's value is its text (hTok).
  rule litArg(dvLitTok(true, _, T), hargs(L)) => hargs(ListItem(hTok(T)) L)
  rule hookSig("STRING.token2string") => hsig(ListItem(tokenOrInt()), "STRING.String")
  rule hookSig("STRING.string2token") => hsig(ListItem("STRING.String"), tokenOrHooked())
  rule hookValue("STRING.token2string", ListItem(hTok(T))) => hStr(T)
  // At an integer, an element of a sort hooked INT.Int: no sentence of K's text states the String
  // (kk:t527-token2string (4)), the point decided by the text's existence basis (declSilentEv).
  rule [t527-token2string-hooked-silent]: hookValue("STRING.token2string", ListItem(hInt(_))) => hDeclSilent
  rule hookValue("STRING.string2token", ListItem(hStr(T))) => hTok(T)
  rule encodeH(R:KoreSort, hTok(T)) => vals(ListItem(strDv(R, T)))

  // string2token into a sort with a hook (STR2TOK, above). tokArgs takes the arguments as hookArgs
  // read them and, at string2token whose result sort's domain D is tokHookOf's, the String T,
  // gives hargsTok(D, T, O), O the symbol's value count as the text states it (tokCount); hookBy and
  // hookUnnamedBy read it by tokValue. At a hookless result sort D is "" and the arguments stand
  // (hookValue above).
  //   tokCount: tcOne where the symbol's one value is stated (oneValueWhy noWhy); tcAtMost where it
  // is not but the symbol carries function{}() (fnAttr), which bounds each application to at most one
  // element (kk:t244-eq-many-valued-no-functional [ruling.kore] (5)); tcFree where neither holds, the
  // application bounded by no sentence (UNSTATED).
  rule tokCount(true, _) => tcOne
  rule tokCount(false, true) => tcAtMost
  rule tokCount(false, false) => tcFree
  rule tokDomOf(At, Sy, F:KoreSymbolId) => tokDomDecl(At, Sy:Map [ F ] orDefault F) requires F in_keys(Sy)
  rule tokDomOf(_, Sy, F:KoreSymbolId) => "" requires notBool F in_keys(Sy)
  rule tokDomDecl(At, Fd:SymDecl) => tokHookOf(At, resultOf(Fd))
  // An entry that is no SymDecl answers "", as an absent key does (CASTS2, k-rust-a8's ruling 1 of
  // 2026-12-04; resultIn's kitemSort() would otherwise ask tokHookOf at SortKItem). No text reaches
  // it: the symbol map's writer invariant beside readSentence.
  rule tokDomDecl(_, _) => "" [owise]
  rule tokArgs(D, O, H, hargs(ListItem(hStr(T)))) => hargsTok(D, T, O)
    requires H ==String "STRING.string2token" andBool D =/=String ""
  rule tokArgs(_, _, _, A) => A [owise]
  rule hookBy(true, _, R:KoreSort, hargsTok(D, T, O)) => tokEv(R, tokValue(D, T, O))
  rule hookUnnamedBy(_, hargsTok(D, T, O)) => tokValue(D, T, O) ==K hTokOff   // its head's one value (section 12)
  // At a literal, the element it writes (kk:t405-hook-attribute D; t529 (3)), in its one spelling.
  rule tokValue("INT.Int", T, O) => tokInt(intLit(T), O)
  rule tokValue("BOOL.Bool", T, O) => #if T ==String "true" orBool T ==String "false" #then hBool(T ==String "true") #else tokOff(O) #fi
  rule tokValue("KVAR.KVar", T, O) => #if kvarText(T) #then hTok(T) #else tokOff(O) #fi
  rule tokValue(_, _, _) => hTicket(ticketHook()) [owise]   // another domain: no signature passes there (tokHookOf), so none reaches it
  rule tokInt(intVal(I), _) => hInt(I)
  rule tokInt(noIntLit, O) => tokOff(O)
  rule tokOff(tcOne) => hTokOff
  // UNSTATED (c1265). No one-value fact written, so t529's point, which speaks of a production the
  // text states one value of, is not met, and no sentence names the token's element. Where the
  // symbol carries function{}(), the application is at most one element
  // (kk:t244-eq-many-valued-no-functional [ruling.kore] (5)), and whether it is one is a fact no
  // sentence states (kk:t423-unstated-fact-conditional-end (6)(ii)). The application itself, a
  // residual of unknown definedness (hRest, as [t13-rest] at an uncovered function, section 7),
  // denotes exactly that in every model: the element where there is one, nothing where there is
  // none. A final that holds it carries its definedness pointwise (t423 (5), the conditioned end's
  // condition absorbed; ../SCHEMA.md 2.3), and a step past it asks its definedness as the residual
  // machinery does (residStepBy, section 5). The alternative, the ticket kept (mutation
  // unstated-tok-at-most-ticket), is killed by value at c1265.
  rule [t423-tok-at-most-held]: tokOff(tcAtMost) => hRest
  // No bound written at all: the application may denote several elements, and the ticket stays.
  rule tokOff(tcFree) => hTicket(ticketUnstated())
  // kk:t529-string2token-hooked-sort, parameter string-to-token-no-element, decided default
  // unnamed-element: off the literals, one element of the sort no sentence names (t529 (4), first
  // bullet), the unnamed application (evHookUnnamed, which hookRestBy writes as unnamedValue).
  rule [t529-unnamed-element]: tokEv(_, hTokOff) => evHookUnnamed
  rule tokEv(R:KoreSort, V) => encodeH(R, V) [owise]

  // The token hooks at an argument that is no \dv (T766READ). kk:t296-total-silent-hook: a hooked
  // symbol declared total has exactly one value at every argument of its sorts, an argument at which
  // neither the hook's prose nor a sentence states a value included; with function{}() and the
  // functional axiom kompile writes (oneValueWhy, unnTotal) that is one element. kk:t527-token2string
  // states token2string's value at a token alone, and kk:t528-string2token string2token's at every
  // String, a token of its result sort.
  //   token2string at X, one element of a token sort with no hook (valuesIn) that is no \dv: X an
  // application (an uncovered function's value, kk:t14-total-no-equation's shape, or an unnamed
  // value), whose text, if it is a token, no sentence names. So t2s(X) is one String no sentence
  // names, under every reading of kk:t766-token-sort-only-tokens: the unnamed application
  // (hargsTokUnn, hUnnamed), read as one element by hookUnnamedAt (section 12) through the same
  // answer. Any other argument that is no \dv (no one value stated) keeps argTicket.
  //   string2token at an unnamed String Y (unnamedArg): the token of its result sort whose text is Y,
  // one element no sentence names, the unnamed application, under every reading. Where Y is t2s(X),
  // X of string2token's own result sort, the value is kk:t766-token-sort-only-tokens's point (its
  // (4)): under only-dvs X is the token of some text t (with kk:t440-hookless-token-dv's one-element
  // fact), t2s(X) is t (t527) and s2t(t) the token of t (t528), one element (kk:t19-token-sort-pred
  // (4)), X itself. Under inhabited-includes-dvs X may be an element no token names, and two models
  // of every sentence part the equation: one whose carrier holds an element j beside the tokens, X = j
  // and t2s(j) = "x", where s2t(t2s(X)) is the token x and not j; one where X is a token, where it is
  // X. So no sentence names s2t(t2s(X)): the unnamed application.
  // kk:t766-token-sort-only-tokens, parameter hookless-token-sort-inhabitants, decided default
  // inhabited-includes-dvs: rule t766-inhabited-includes-dvs. Its alternative only-dvs, the mutation
  // t766-only-dvs-taken, gives X there (hargsTokTrip; hookBy tests the sorts).
  rule unnReads(Fa, H, `kore'Patterns`(V:KorePattern, .KorePatterns), hargsNoDv)
    => #if valuesIn(Fa, V) ==K noWhy #then hargsTokUnn #else hargsNoDv #fi
    requires H ==String "STRING.token2string" andBool notBool readsUnn(H)
  rule unnReads(Fa, H, `kore'Patterns`(V:KorePattern, .KorePatterns), hargsNoDv) => tokS2t(Fa, V, unnamedArg(Fa, V))
    requires H ==String "STRING.string2token" andBool notBool readsUnn(H)
  rule tokS2t(_, _, false) => hargsNoDv
  rule tokS2t(facts(_, _, _, At, Sy), `kore'App`(G:KoreSymbolId, .KoreSorts, `kore'Patterns`(X:KorePattern, .KorePatterns)), true)
    => tokTripDecl(Sy:Map [ G ] orDefault G, X)
    requires G in_keys(Sy) andBool hookOf(At, G) ==String "STRING.token2string"
  rule tokS2t(_, _, true) => hargsTokUnn [owise]
  rule tokTripDecl(D:SymDecl, X:KorePattern) => tokTrip(D, X)
  // An entry that is no SymDecl answers unsupported:invariant-off-sort (CASTS3, k-rust-a8's ruling 1 of
  // 2026-12-04): an HArgs carries a ticket (hargsStop), as at declHArgs, so the broken invariant is
  // named (tokTrip's rule would answer hargsTokUnn without reading the entry). No text reaches it:
  // the symbol map's writer invariant beside readSentence; so it gets no mutant.
  rule tokTripDecl(_, _) => hargsStop(unsupported(ticketOffSort())) [owise]
  rule [t766-inhabited-includes-dvs]: tokTrip(_, _) => hargsTokUnn
  rule tokArgIs(sym(_, `kore'Sorts`(S:KoreSort, .KoreSorts), _, _), R:KoreSort) => S ==K R
  rule tokArgIs(_, _) => false [owise]
  rule unnTotal(false, hargsTokUnn) => hargsNoDv
  rule unnTotal(false, hargsTokTrip(_, _)) => hargsNoDv
  rule hookBy(true, _, R:KoreSort, hargsTokUnn) => encodeH(R, hUnnamed)
  rule hookBy(true, _, R:KoreSort, hargsTokTrip(D:SymDecl, X:KorePattern))
    => #if tokArgIs(D, R) #then vals(ListItem(X)) #else encodeH(R, hUnnamed) #fi
  rule hookUnnamedBy(_, hargsTokUnn) => true
  rule hookUnnamedBy(_, hargsTokTrip(_, _)) => true   // one element either way: X, or the unnamed application
endmodule
