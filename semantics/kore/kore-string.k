requires "kore-decls.k"

module KORE-NATIVE-STRING
  imports KORE-NATIVE-DECLS

  // ---------------------------------------------------------------- STRSLICE: STRING values and hooks
  //
  // native/HOOK-PLAN.md section 6.1 (c), slice STRSLICE. A sort declared with the sort hook
  // STRING.String (by its attribute, domainSort) is String's domain (kk:t405-hook-attribute
  // [ruling.kore] (3); reason (12)): a \dv{S}(L) of it is the string L decodes to, each such
  // literal one element, two literals of one decoded string one element, two of different decoded
  // strings apart. The facts and the gate are H1's (litOf, dvMatch, dvValuesWhy, dvRead, lhsGate);
  // this block adds the String case to each, by rules of higher priority where H1's rule is written
  // for INT and BOOL alone, so that H1's rules keep their text.
  //
  // Decoding (decodeLit), from KORE's lexical syntax alone (kore-syntax.md:17-77): a string literal is
  // a sequence of characters between quotes, each a printable ASCII character U+0020 to U+007E but
  // " and \, standing for itself, or an escape: \t, \n, \f, \r, \" and \\ (U+0009, U+000A,
  // U+000C, U+000D, U+0022, U+005C), \xhh, \uhhhh and \Uhhhhhhhh (the code point of the hex digits,
  // either case). A surrogate (U+D800 to U+DFFF) or a number above U+10FFFF in an escape is no
  // escape of KORE's (kore-syntax.md:33-34), and an unknown escape letter none either: the literal
  // is not read (decBad, dvLitEsc, ticketDv). kore-syntax.k's KoreString lexes none, so no text reaches it.
  //
  // Writing (strDv), one spelling per string, so that a String value is one pattern in a
  // configuration and in an end. Which spelling is not kore.k's to choose: an end is compared
  // through the project's canonical form of a pattern (../SCHEMA.md 2.3, "The patterns": k-rust's
  // canonical form; native/tools/expect.ts, CANONICAL_FIXED_POINT: every finals pattern is its own
  // canonical form), and that form writes a \dv's decoded string in one spelling, which an end must
  // therefore be written in for the answer term to equal the finals term: the six code points a
  // letter escape names (U+0009, U+000A, U+000C, U+000D, U+0022, U+005C) as \t, \n, \f, \r, \" and
  // \\ (escLetter); every other character U+0020 to U+007E as itself; every other code point as
  // \xhh at or below U+00FF, \uhhhh at or below U+FFFF, \Uhhhhhhhh above, the hex digits lowercase
  // and of that fixed width. It is built from kore.k's own digits (hexN), never from Base2String
  // (whose letter case is a point of its own, registry row base2string-letter-case, which its
  // mutant moves; the escape's spelling is the canonical form's and moves with no mutant). Any spelling of
  // one string is a literal of the same value (t405 (3)).
  //
  // The hooks (hookSig, hookValue; HOOK-PLAN 6.1 (b)): concat, length and the six comparisons, total
  // and described at every argument (domains.md:1725, 1733, 1865-1872: the comparisons by code point,
  // lexicographically); chr and ord, substr, find, rfind, findChar, rfindChar, replace, replaceAll,
  // replaceFirst and countAllOccurrences, and the conversions String2Int, Int2String, Base2String
  // and String2Base, each guarded by the domain its entries rule, as H2's are (strDom predicates below, h2Value's rows). replace and
  // countAllOccurrences are computed by their library equations (domains.md:1896-1899, 1911-1916;
  // the count at every non-empty needle; where two occurrences overlap, row string-count-overlapping-
  // occurrences' default left-to-right, [t733-count-overlap-left-to-right]), the prefix before an occurrence and the rest after it being the described strings, never
  // substrString at an empty range (kk:t171-substr-empty-range's point).
  rule litArg(dvLitStr(T), hargs(L)) => hargs(ListItem(hStr(T)) L)
  rule encodeH(R:KoreSort, hStr(T)) => vals(ListItem(strDv(R, T)))
  rule dvSpell(dvLitStr(T), S:KoreSort, _) => strDv(S, T)
  rule litWhy(dvLitStr(_)) => noWhy
  rule h2Value(h2Str(T), _, _) => hStr(T)
  // h2Unnamed (STRMINT, a8's ruling of 2026-12-03): the answer of a STRING predicate at a point where
  // the hook has exactly one value and no sentence names which, the value of a reading some-value
  // ("one value, none named"). That value is the unnamed application, hUnnamed (FLOATSLICE's, which
  // encodeH carries to hookApp as F(Vs) itself, unnamedValue): one element of the result sort, the
  // application, whose datum nothing fixes. The STRING predicates answer an HDom, not an HVal, so
  // h2Unnamed is the HDom that h2Value reads as hUnnamed and nothing more; no rule of kore.k writes it.
  // It is the form of the -taken mutants of some-value at those predicates (t175-some-value-taken,
  // t174-some-value-evidence, t466-base2string-radix-some-value-taken), as hUnnamed is
  // t442-some-value-taken's at an HVal site.
  rule h2Value(h2Unnamed, _, _) => hUnnamed

  // The String case of litOf and dvRead (H1's rules read INT and BOOL; these are tried first).
  rule litOf(At, S:KoreSort, L:KoreString) => strLit(decodeLit(unquote(kstring(L))))
    requires domainSort(At, S, "STRING.String") [priority(40)]
  rule dvRead(At, S:KoreSort) => true requires domainSort(At, S, "STRING.String") [priority(40)]
  rule strLit(decOk(T)) => dvLitStr(T)
  // decBad and dvLitEsc are reachable by no program. kore-syntax.k's KoreString token (line 54)
  // admits exactly KORE's escapes: \t \n \f \r \" \\, \x with two hex digits, \u with four and
  // \U with eight, \u and \U writing no surrogate and \U nothing above U+10FFFF. So every text the
  // lexer reads decodes, and decodeLit gives decOk at every \dv of a lexed text. The two branches
  // remain only so that decodeLit, strLit and litOf stay total. The token also admits, written as
  // itself, a C0 control, DEL or a character at or above U+0080, but a text or start holding one is
  // refused before any literal is decoded (section 0: kk:t492-raw-non-ascii-literal,
  // kk:t807-string-literal-control-character), so decFrom never reads one.
  rule strLit(decBad) => dvLitEsc

  // The decoder: the text between the quotes, the index, the decoded prefix.
  // Windows (NUMERIC2, B3STR-T2-01): each host hook decFrom calls is charged by its arguments'
  // length, and decFrom reads the whole text once an escape, so a long text of many escapes costs
  // their number times its length. decodeLit decodes the text a window of at most 512 characters at
  // a time, each cut at an escape's boundary (decCut), so each escape's reads are of the window. The
  // decoding of a text is the decodings of its pieces joined in order, wherever the cuts fall between
  // escapes (a run of plain characters is its own decoding, cut or not), and decBad where any piece
  // has a bad escape: the same as decoding it whole.
  rule decodeLit(T) => decWin(T, lengthString(T), 0, "")
  rule decWin(T, L, I, Acc) => decJoin(Acc, decFrom(substrString(T, I, L), 0, "")) requires I >=Int 0 andBool L -Int I <=Int 512
  // Where more than a window is left, the run of plain characters before the next backslash is
  // copied in one step, as decFrom copies it, and the window starts at that backslash, an escape's.
  rule decWin(T, L, I, Acc) => decRun(T, L, I, Acc, findString(T, "\\", I)) requires I >=Int 0 andBool L -Int I >Int 512
  rule decRun(T, L, I, Acc, J) => decOk(Acc +String substrString(T, I, L)) requires J <Int 0
  rule decRun(T, L, I, Acc, J) => decStep(T, L, J, Acc +String substrString(T, I, J), substrString(T, J, J +Int 512))
    requires J >=Int I andBool L -Int J >Int 512
  rule decRun(T, L, I, Acc, J) => decJoin(Acc +String substrString(T, I, J), decFrom(substrString(T, J, L), 0, ""))
    requires J >=Int I andBool L -Int J <=Int 512
  rule decWin(_, _, I, _) => decBad requires I <Int 0   // decodeLit passes 0
  rule decStep(T, L, I, Acc, W) => decCutGo(T, L, I, Acc, W, decCut(W, 0))
  rule decCutGo(T, L, I, Acc, W, C) => decNext(T, L, I +Int C, Acc, decFrom(substrString(W, 0, C), 0, ""))
  rule decNext(T, L, I, Acc, decOk(D)) => decWin(T, L, I, Acc +String D)
  rule decNext(_, _, _, _, decBad) => decBad
  rule decJoin(Acc, decOk(D)) => decOk(Acc +String D)
  rule decJoin(_, decBad) => decBad
  // The cut: from the window's start, a boundary, each escape is skipped whole (its backslash, its
  // letter, and the digits a hex escape's letter takes, escTail) until a boundary at index 502 or
  // more, or the window's end where no backslash follows. An escape is at most 10 characters
  // (\U and 8 digits), so one starting before 502 ends inside the 512 of the window; one starting at
  // 502 or later is left whole to the next window. An unknown letter is skipped as two characters:
  // decFrom answers decBad at it, whatever follows. The cut is at least 502: each window advances.
  rule decCut(W, P) => P requires P >=Int 502
  rule decCut(W, P) => decCutAt(W, findString(W, "\\", P)) requires P <Int 502
  rule decCutAt(W, J) => lengthString(W) requires J <Int 0
  rule decCutAt(_, J) => J requires J >=Int 502
  rule decCutAt(W, J) => decCut(W, J +Int 2 +Int escTail(substrString(W, J +Int 1, J +Int 2))) requires J >=Int 0 andBool J <Int 502
  rule escTail(C) => 0 requires escCode(C) >=Int 0
  rule escTail(C) => hexWidth(C) requires escCode(C) <Int 0
  // The run of characters before the next backslash (findString, read at an index inside T) is its
  // own decoding, copied in one step; where none follows, that run is the rest of the text. The
  // same string as copying one character a step, which costs a step per character of a long
  // literal (a Float kore.k writes in full has up to about 65000).
  rule decFrom(T, I, Acc) => decOk(Acc) requires I >=Int lengthString(T)
  rule decFrom(T, I, Acc) => decOk(Acc +String substrString(T, I, lengthString(T)))
    requires I <Int lengthString(T) andBool findString(T, "\\", I) <Int 0
  rule decFrom(T, I, Acc) => decEsc(T, findString(T, "\\", I) +Int 1, Acc +String substrString(T, I, findString(T, "\\", I)))
    requires I <Int lengthString(T) andBool findString(T, "\\", I) >=Int 0
  rule decEsc(T, J, _) => decBad requires J >=Int lengthString(T)
  rule decEsc(T, J, Acc) => decAt(T, J, Acc, substrString(T, J, J +Int 1)) requires J <Int lengthString(T)
  rule decAt(T, J, Acc, C) => decFrom(T, J +Int 1, Acc +String chrChar(escCode(C))) requires escCode(C) >=Int 0
  rule decAt(T, J, Acc, C) => decHex(T, J +Int 1, hexWidth(C), Acc) requires escCode(C) <Int 0 andBool hexWidth(C) >Int 0
  rule decAt(_, _, _, C) => decBad requires escCode(C) <Int 0 andBool hexWidth(C) ==Int 0
  rule decHex(T, K, N, Acc) => decCode(hexVal(substrString(T, K, K +Int N), 0, 0), T, K +Int N, Acc)
    requires K +Int N <=Int lengthString(T)
  rule decHex(T, K, N, _) => decBad requires K +Int N >Int lengthString(T)
  rule decCode(V, T, K, Acc) => decFrom(T, K, Acc +String chrChar(V)) requires scalarValue(V)
  rule decCode(V, _, _, _) => decBad requires notBool scalarValue(V)
  // The code of a one-letter escape, -1 at another letter; the digits a hex escape's letter takes, 0
  // at another.
  rule escCode(C) => 9  requires C ==String "t"
  rule escCode(C) => 10 requires C ==String "n"
  rule escCode(C) => 12 requires C ==String "f"
  rule escCode(C) => 13 requires C ==String "r"
  rule escCode(C) => 34 requires C ==String "\""
  rule escCode(C) => 92 requires C ==String "\\"
  rule escCode(_) => -1 [owise]
  rule hexWidth(C) => 2 requires C ==String "x"
  rule hexWidth(C) => 4 requires C ==String "u"
  rule hexWidth(C) => 8 requires C ==String "U"
  rule hexWidth(_) => 0 [owise]
  rule hexVal(H, I, V) => V requires I >=Int lengthString(H)
  rule hexVal(H, I, V) => hexValBy(H, I, V, hexDigit(substrString(H, I, I +Int 1))) requires I <Int lengthString(H)
  rule hexValBy(_, _, _, D) => -1 requires D <Int 0
  rule hexValBy(H, I, V, D) => hexVal(H, I +Int 1, V *Int 16 +Int D) requires D >=Int 0
  rule hexDigit(C) => hexIdx(findString("0123456789abcdefABCDEF", C, 0))
  rule hexIdx(X) => X requires X <Int 16
  rule hexIdx(X) => X -Int 6 requires X >=Int 16
  // A Unicode scalar value: a code point, not a surrogate (what a KORE escape may write).
  rule scalarValue(V) => V >=Int 0 andBool V <=Int 1114111 andBool (V <Int 55296 orBool V >Int 57343)

  // The writer: \dv{R}("<the one spelling of T>").
  rule strDv(R:KoreSort, T) => \dv { R } ( koreString("\"" +String encStr(T, 0, "") +String "\"") )
  rule encStr(T, I, Acc) => Acc requires I >=Int lengthString(T)
  rule encStr(T, I, Acc) => Acc +String encHalves(substrString(T, I, lengthString(T)), lengthString(T) -Int I)
    requires I >=Int 0 andBool I <Int lengthString(T)   // strDv passes 0; halved as textBytes is (NUMERIC2, B3STR-T2-01)
  rule encHalves(S, L) => encChar(ordChar(S)) requires L ==Int 1   // ordChar at one character (kk:t174-chr-off-range)
  rule encHalves(S, L) => encHalves(substrString(S, 0, L /Int 2), L /Int 2) +String encHalves(substrString(S, L /Int 2, L), L -Int L /Int 2)
    requires L >Int 1
  rule encHalves(_, L) => "" requires L <Int 1
  rule encChar(V) => "\\" +String escLetter(V) requires escLetter(V) =/=String ""
  rule encChar(V) => chrChar(V) requires escLetter(V) ==String "" andBool V >=Int 32 andBool V <=Int 126
  rule encChar(V) => "\\x" +String hexN(V, 2)
    requires escLetter(V) ==String "" andBool (V <Int 32 orBool V >Int 126) andBool V <=Int 255
  // escLetter(V) is "" above 255 (its letters are at 9 to 92); the \u and \U equations state it, as
  // the two before do, so no V meets the letter equation and another.
  rule encChar(V) => "\\u" +String hexN(V, 4) requires escLetter(V) ==String "" andBool V >Int 255 andBool V <=Int 65535
  rule escLetter(V) => "t"  requires V ==Int 9
  rule escLetter(V) => "n"  requires V ==Int 10
  rule escLetter(V) => "f"  requires V ==Int 12
  rule escLetter(V) => "r"  requires V ==Int 13
  rule escLetter(V) => "\"" requires V ==Int 34
  rule escLetter(V) => "\\" requires V ==Int 92
  rule escLetter(_) => "" [owise]
  rule encChar(V) => "\\U" +String hexN(V, 8) requires escLetter(V) ==String "" andBool V >Int 65535
  rule hexN(_, N) => "" requires N <=Int 0
  rule hexN(V, N) => hexN(V /Int 16, N -Int 1) +String substrString("0123456789abcdef", V %Int 16, (V %Int 16) +Int 1)
    requires N >Int 0

  // STRSLICE: the STRING rows of the table (domains.md:1725-1872).
  rule hookSig("STRING.concat") => hsig(ListItem("STRING.String") ListItem("STRING.String"), "STRING.String")
  rule hookSig("STRING.length") => hsig(ListItem("STRING.String"), "INT.Int")
  rule hookSig("STRING.chr")    => hsig(ListItem("INT.Int"), "STRING.String")
  rule hookSig("STRING.ord")    => hsig(ListItem("STRING.String"), "INT.Int")
  rule hookSig("STRING.substr") => hsig(ListItem("STRING.String") ListItem("INT.Int") ListItem("INT.Int"), "STRING.String")
  rule hookSig("STRING.find")   => hsig(ListItem("STRING.String") ListItem("STRING.String") ListItem("INT.Int"), "INT.Int")
  rule hookSig("STRING.replace") => hsig(ListItem("STRING.String") ListItem("STRING.String") ListItem("STRING.String") ListItem("INT.Int"), "STRING.String")
  rule hookSig("STRING.countAllOccurrences") => hsig(ListItem("STRING.String") ListItem("STRING.String"), "INT.Int")
  rule hookSig("STRING.rfind")     => hsig(ListItem("STRING.String") ListItem("STRING.String") ListItem("INT.Int"), "INT.Int")
  rule hookSig("STRING.findChar")  => hsig(ListItem("STRING.String") ListItem("STRING.String") ListItem("INT.Int"), "INT.Int")
  rule hookSig("STRING.rfindChar") => hsig(ListItem("STRING.String") ListItem("STRING.String") ListItem("INT.Int"), "INT.Int")
  rule hookSig("STRING.replaceAll")   => hsig(ListItem("STRING.String") ListItem("STRING.String") ListItem("STRING.String"), "STRING.String")
  rule hookSig("STRING.replaceFirst") => hsig(ListItem("STRING.String") ListItem("STRING.String") ListItem("STRING.String"), "STRING.String")
  rule hookSig("STRING.eq") => hsig(ListItem("STRING.String") ListItem("STRING.String"), "BOOL.Bool")
  rule hookSig("STRING.ne") => hsig(ListItem("STRING.String") ListItem("STRING.String"), "BOOL.Bool")
  rule hookSig("STRING.lt") => hsig(ListItem("STRING.String") ListItem("STRING.String"), "BOOL.Bool")
  rule hookSig("STRING.le") => hsig(ListItem("STRING.String") ListItem("STRING.String"), "BOOL.Bool")
  rule hookSig("STRING.gt") => hsig(ListItem("STRING.String") ListItem("STRING.String"), "BOOL.Bool")
  rule hookSig("STRING.ge") => hsig(ListItem("STRING.String") ListItem("STRING.String"), "BOOL.Bool")
  rule hookSig("STRING.string2int")  => hsig(ListItem("STRING.String"), "INT.Int")
  rule hookSig("STRING.int2string")  => hsig(ListItem("INT.Int"), "STRING.String")
  rule hookSig("STRING.base2string") => hsig(ListItem("INT.Int") ListItem("INT.Int"), "STRING.String")
  rule hookSig("STRING.string2base") => hsig(ListItem("STRING.String") ListItem("INT.Int"), "INT.Int")
  rule hookValue("STRING.concat", ListItem(hStr(X)) ListItem(hStr(Y))) => hStr(X +String Y)
  rule hookValue("STRING.length", ListItem(hStr(X))) => hInt(lengthString(X))
  rule hookValue("STRING.eq", ListItem(hStr(X)) ListItem(hStr(Y))) => hBool(X ==String Y)
  rule hookValue("STRING.ne", ListItem(hStr(X)) ListItem(hStr(Y))) => hBool(X =/=String Y)
  rule hookValue("STRING.lt", ListItem(hStr(X)) ListItem(hStr(Y))) => hBool(X <String Y)
  rule hookValue("STRING.le", ListItem(hStr(X)) ListItem(hStr(Y))) => hBool(X <=String Y)
  rule hookValue("STRING.gt", ListItem(hStr(X)) ListItem(hStr(Y))) => hBool(X >String Y)
  rule hookValue("STRING.ge", ListItem(hStr(X)) ListItem(hStr(Y))) => hBool(X >=String Y)
  rule hookValue("STRING.chr", L)    => h2Value(chrDom(L), "STRING.chr", L)
  rule hookValue("STRING.ord", L)    => h2Value(ordDom(L), "STRING.ord", L)
  rule hookValue("STRING.substr", L) => h2Value(substrDom(L), "STRING.substr", L)
  rule hookValue("STRING.find", L)   => h2Value(findDom(L), "STRING.find", L)
  rule hookValue("STRING.replace", L) => h2Value(replaceDom(L), "STRING.replace", L)
  rule hookValue("STRING.countAllOccurrences", L) => h2Value(countDom(L), "STRING.countAllOccurrences", L)
  rule hookValue("STRING.rfind", L)        => h2Value(rfindDom(L), "STRING.rfind", L)
  rule hookValue("STRING.findChar", L)     => h2Value(findCharDom(L), "STRING.findChar", L)
  rule hookValue("STRING.rfindChar", L)    => h2Value(rfindCharDom(L), "STRING.rfindChar", L)
  rule hookValue("STRING.replaceAll", L)   => h2Value(replaceAllDom(L), "STRING.replaceAll", L)
  rule hookValue("STRING.replaceFirst", L) => h2Value(replaceFirstDom(L), "STRING.replaceFirst", L)
  rule hookValue("STRING.string2int", L)   => h2Value(string2IntDom(L), "STRING.string2int", L)
  rule hookValue("STRING.int2string", L)   => h2Value(int2StringDom(L), "STRING.int2string", L)
  rule hookValue("STRING.base2string", L)  => h2Value(base2StringDom(L), "STRING.base2string", L)
  rule hookValue("STRING.string2base", L)  => h2Value(string2BaseDom(L), "STRING.string2base", L)

  // The domains, one predicate per hook, each deciding by the arguments' values alone.
  // kk:t174-chr-off-range, settled by the text (a8's re-read, 2026-11-30): chrChar has no value at
  // a number that is no code point (below 0 or above 0x10FFFF), ordChar none at a string that is not
  // one code point (its reasons (4) and (5)). No registry row decides it, and no reading stands
  // beside it. Evidence mutants, no readings: t174-some-value-evidence (a value no sentence names,
  // the unnamed application, h2Unnamed) and t174-rest-evidence (each interpretation's
  // choice, which its reason (3) makes no reading; ticketChrOrd).
  // The text states that absence, so both rules answer h2NoneStated, the text's no value (CHRREC,
  // from CHRTOTALFIX): where a sentence of the text also states chr's or ord's one value (a written
  // one-value sentence), the two clash and hookApp answers nomodel(kk:t836-written-facts-no-denotation)
  // (rule t836-hook-no-value-no-model, section 9); elsewhere it is no value, as h2None.
  // A surrogate's number is a code point, no point of t174's. chrChar there is
  // kk:t712-chrchar-surrogate, whose readings are aliases of kk:t802-string-surrogate-characters's
  // (a8, 2026-11-30): t712's point is t802's, decided by row string-surrogate-code-points,
  // scalar-values-only. No String then holds a surrogate, so no character has the number, and
  // chrChar, not total, has no value there (t712's no-value, t174 (5)'s argument; h2NoneDecided, no
  // host call). Where a sentence of the text states chr's one value (a written one-value sentence),
  // the decided reading and that sentence leave the text no model under the default assignment, and
  // hookApp answers nomodel(kk:t836-written-facts-no-denotation) (rule
  // t836-decided-no-value-written-no-model, section 9; REACH). Alternatives: rest, t802-rest-taken (the application a residual; t712's readings, aliases
  // of t802's, carry no mutant); t712-fffd-substitution-evidence (an implementation's
  // U+FFFD, no reading). surrogates-are-characters (t712's surrogate-string) is a String no host
  // value holds (native/UNMUTATED.toml).
  rule [t174-chr-no-value]: chrDom(ListItem(hInt(V))) => h2NoneStated requires V <Int 0 orBool V >Int 1114111
  rule [t712-chrchar-surrogate-no-value]: chrDom(ListItem(hInt(V))) => h2NoneDecided requires V >=Int 55296 andBool V <=Int 57343
  rule chrDom(_) => h2In [owise]
  rule [t174-ord-no-value]: ordDom(ListItem(hStr(S))) => h2NoneStated requires lengthString(S) =/=Int 1
  rule ordDom(_) => h2In [owise]
  // substrString(S, B, E): described at 0 <= B < E <= the length n (domains.md:1751-1755), the host's
  // substr there (h2In). Every other pair is a point of one entry, each decided by a registry row
  // (kcore/open-points.toml; native/DEFAULTS.toml), one labelled rule per row, the four guards apart
  // pairwise by a literal and its negation (B > E, B = E, B < E; then B < 0 or not):
  //   - B > E, at every sign: kk:t170-substr-invalid-indices, row substr-start-after-end, default
  //     empty-string: the interval [B..E) holds no index, "" ([t170-substr-empty-string]).
  //   - B = E, at every sign, but the two edges below: kk:t171-substr-empty-range, row
  //     substr-empty-range-inside, default empty-range: every empty range is "", the empty S's (0, 0)
  //     included ([t171-substr-empty-range]).
  //   - B < E and B < 0, at every E: kk:t183-substr-negative-start, row substr-negative-start,
  //     default characters-in-range: the characters of S at the interval's indices, a negative
  //     startIndex acting as 0, so the first min(E, n) characters, "" where E <= 0, S where E > n
  //     ([t183-substr-negative-start], prefixOf: the host's substr at the valid pair (0, min(E, n))).
  //   - 0 <= B < E and E > n: kk:t182-substr-past-length, row substr-end-past-length, default
  //     characters-in-range: an endIndex past the length acts as the length, so S from B on, "" where
  //     B >= n ([t182-substr-past-length], suffixFrom: the host's substr at the valid pair (B, n)).
  // The alternatives, taken (MUTATIONS.toml): t170-rest-taken, t171-rest-taken, t182-rest-taken and
  // t183-rest-taken (each interpretation's string, so the application stays a residual, h2Rest, as
  // t176-rest-taken's); t171-prose-holds-taken (no value inside the string).
  // The edges. At (0, 0) and (n, n) of a non-empty S of length n, t171's reason derives "" under
  // every reading (its "edge empty ranges", decided 2026-11-26): replaceFirst(S, S, "c") is "c" by
  // its description, and its equation (domains.md:1901-1903) makes it substrString(S, 0, 0) +String
  // "c" +String substrString(S, n, n), each one string; so both are "", no reading's choice and no
  // default (substrEdge, h2Str("")). At the empty S, (0, 0) is no edge of that derivation: there
  // the derivation turns on findString("", "", 0), whether the empty string occurs at index 0 = n,
  // which is kk:t245-rfind-direction's length point (searchAtLength); the text settles it (the empty
  // string occurs at n), under which the derivation gives "" there too, the value t171's decided
  // default gives ([t171-substr-empty-range], which still answers there; t171's slice, not widened here).
  rule substrEdge(S, B) => lengthString(S) >Int 0 andBool (B ==Int 0 orBool B ==Int lengthString(S))
  rule [t170-substr-empty-string]: substrDom(ListItem(hStr(_)) ListItem(hInt(B)) ListItem(hInt(E))) => h2Str("") requires B >Int E
  rule [t171-substr-empty-range]: substrDom(ListItem(hStr(S)) ListItem(hInt(B)) ListItem(hInt(E))) => h2Str("") requires B ==Int E andBool notBool substrEdge(S, B)
  rule substrDom(ListItem(hStr(S)) ListItem(hInt(B)) ListItem(hInt(E))) => h2Str("") requires B ==Int E andBool substrEdge(S, B)
  rule [t183-substr-negative-start]: substrDom(ListItem(hStr(S)) ListItem(hInt(B)) ListItem(hInt(E))) => h2Str(prefixOf(S, minInt(E, lengthString(S))))
    requires B <Int E andBool B <Int 0
  rule [t182-substr-past-length]: substrDom(ListItem(hStr(S)) ListItem(hInt(B)) ListItem(hInt(E))) => h2Str(suffixFrom(S, B))
    requires B <Int E andBool notBool B <Int 0 andBool E >Int lengthString(S)
  rule substrDom(_) => h2In [owise]
  // findString(S, T, I): the first occurrence of T in S starting at I, -1 where T is not found
  // (domains.md:1763-1765). The sentence speaks at every index, the index bounding the search, and T
  // occurs in S only at indices from 0 to n, n the length (kk:t185-find-empty-needle (2)). So at
  // I > n no occurrence is at or after I: -1 at every needle, the empty one included
  // (kk:t172-find-out-of-range, settled). These are values, not the host's findString, whose
  // behaviour past the end is no sentence's.
  //   - I = n, T not empty: no occurrence of a non-empty T starts at n, nor after it, so -1 under
  //     every reading of the length.
  //   - I = n, T empty: kk:t245-rfind-direction's length point, whether the empty string occurs at
  //     index n. It is one choice, shared by every application it fixes (searchAtLength, below), not
  //     a silence at each: an interpretation that has "" occur at n for findString and not for
  //     countAllOccurrences breaks the equations relating them (domains.md:1896, 1904, 1915) at
  //     ("", ""). The text settles it: "" occurs at every index 0 to n (S is S +String "", t185 (2);
  //     t245 (4), (5)), so findString(S, "", n) = n, for every S, findString("", "", 0) = 0 included
  //     (occurs-at-length, a8's ruling on KCore's rel47, 2026-11-29; the row search-at-length goes).
  //   - I < 0: kk:t184-find-negative-index, settled: a search starting at an index covers the
  //     positions at or after it, and at I < 0 every position of S is, so the first occurrence from I
  //     is the first from 0: findString(S, T, I) = findString(S, T, 0) (t184 (2); a8's ruling on
  //     rel47, 2026-11-29; the row find-negative-index goes). [t184-find-negative-from-start] gives
  //     findDom's answer at 0, read at the index 0 (h2From), so the host is asked at 0 alone, inside
  //     its domain, and each hook's own value at 0 is taken: findChar's equation at 0 (1891,
  //     findCharDom), not findString of the whole search string. The alternatives, taken
  //     (MUTATIONS.toml): t184-rest-taken (the application a residual, h2Rest, the decision this
  //     replaces) and t184-no-value-taken (h2None, an implementation's throw).
  //   - 0 <= I < n, T empty: kk:t185-find-empty-needle, settled: the empty string occurs in S at
  //     every index 0 to n (t185 (2)), so the first occurrence at or after I is at I, and
  //     findString(S, "", I) = I (t185 (3)). A value, not the host's findString: no choice is made.
  rule [t184-find-negative-from-start]: findDom(ListItem(hStr(S)) ListItem(hStr(T)) ListItem(hInt(I))) => h2From(0, findDom(ListItem(hStr(S)) ListItem(hStr(T)) ListItem(hInt(0)))) requires I <Int 0
  rule findDom(ListItem(hStr(S)) ListItem(hStr(_)) ListItem(hInt(I))) => h2Val(-1)
    requires I >Int lengthString(S)
  rule findDom(ListItem(hStr(S)) ListItem(hStr(T)) ListItem(hInt(I))) => findAtLength(searchAtLength(), I)
    requires I ==Int lengthString(S) andBool T ==String ""
  rule findDom(ListItem(hStr(S)) ListItem(hStr(T)) ListItem(hInt(I))) => h2Val(-1)
    requires I ==Int lengthString(S) andBool T =/=String ""
  rule findDom(ListItem(hStr(S)) ListItem(hStr(T)) ListItem(hInt(I))) => h2Val(I)
    requires I >=Int 0 andBool I <Int lengthString(S) andBool T ==String ""
  rule findDom(_) => h2In [owise]
  // The length point (kk:t245-rfind-direction (4), (5)), one choice for every application it fixes:
  // whether the empty string occurs at index n, n the length. Its readings: occurs-at-length (the
  // text: "" occurs at every index 0 to n, kk:t185-find-empty-needle (2)), not-at-length ("" occurs
  // at the indices of S alone, 0 to n - 1), un-rebased-offset (findString(S, "", n) is 0 at every S,
  // a value no sentence gives at n > 0), and rest. What each fixes here: findString(S, "", n), n or
  // -1 (0 under un-rebased-offset); rfindString(S, "", I) at I >= n, the last index at or before I
  // where "" occurs (rfind's decided direction), n or n - 1 (which is -1 at the empty S, where ""
  // occurs at no index of S); replaceFirst("", "", R), R where "" occurs at 0 = n in "", else ""
  // (replaceFirstAtLength). The text settles the point (no [[reading]] of t245 parts it): the empty
  // string is part of every string at every index 0 to n, S being S +String "" and substrString(S,
  // n, n) "" (t185 (2)), so it occurs at n: occurs-at-length ([t245-search-at-length-occurs-at-length];
  // a8's ruling on KCore's rel47, 2026-11-29, the row search-at-length going). The alternatives,
  // taken (MUTATIONS.toml), each one edit of this rule: t245-length-rest-taken (each application a
  // residual, h2Rest, the decision this replaces), t245-length-not-at-length-taken and
  // t245-length-un-rebased-offset-taken (an implementation's offset; it names no rfind value, which
  // stays a residual). countAllOccurrences(S, "") and replace(S, "", R, k) at k > n turn on the same
  // choice, and each has its own registry row (count-empty-needle, replace-empty-needle), decided
  // description with it by a8's ruling on KCore's rel51 (n + 1 occurrences), and is read by that
  // row's rule (countDom, replaceEmptyPick), not through this one.
  rule [t245-search-at-length-occurs-at-length]: searchAtLength() => lenOccurs
  rule findAtLength(lenOccurs, N) => h2Val(N)
  rule findAtLength(lenNotAt, _) => h2Val(-1)
  rule findAtLength(lenOffset, _) => h2Val(0)
  rule findAtLength(lenRest, _) => h2Rest
  rule rfindAtLength(lenOccurs, N) => h2Val(N)
  rule rfindAtLength(lenNotAt, N) => h2Val(N -Int 1)
  rule rfindAtLength(lenOffset, _) => h2Rest
  rule rfindAtLength(lenRest, _) => h2Rest
  // replaceFirst("", "", R): findString("", "", 0) is the length point's at n = 0, so the first
  // occurrence of "" in "" is at 0 (occurs-at-length, and un-rebased-offset, whose offset at 0 is 0),
  // replaced by R; or there is none (not-at-length), and replaceFirst is "" (1843-1845; 1901-1905).
  rule replaceFirstAtLength(lenOccurs, R) => h2Str(R)
  rule replaceFirstAtLength(lenNotAt, _) => h2Str("")
  rule replaceFirstAtLength(lenOffset, R) => h2Str(R)
  rule replaceFirstAtLength(lenRest, _) => h2Rest
  // kk:t175-replace-negative-count, parameter replace-negative-count, decided default no-value:
  // replace has no value at a negative count. The alternatives: some-value (t175-some-value-taken,
  // the unnamed application, h2Unnamed) and rest (t175-rest-taken, the residual, h2Rest).
  // The empty needle at a count k > 0, S of length n: kk:t186-replace-empty-needle, row
  // replace-empty-needle, decided description (replaceEmpty, below).
  // The no-value pick is a registry row's decided no value: h2NoneDecided, the default end's no model
  // where something states replace's one value (REACH, hookNoValueDecBy, section 9; H2NONE2;
  // alternative t175-decided-no-value-unsorted-taken, the unsorted h2None).
  rule [t175-replace-no-value]: replaceDom(ListItem(hStr(_)) ListItem(hStr(_)) ListItem(hStr(_)) ListItem(hInt(N))) => h2NoneDecided
    requires N <Int 0
  rule replaceDom(ListItem(hStr(S)) ListItem(hStr(T)) ListItem(hStr(R)) ListItem(hInt(N))) => replaceEmpty(S, R, N)
    requires N >Int 0 andBool T ==String ""
  rule replaceDom(_) => h2In [owise]
  // replace(S, "", R, k), k >= 0 (replace's own domain gives k < 0 its value first; replaceAll
  // reaches here at the count, never below 0). At k = 0 both sentences give S (the owise equation,
  // 1915-1916; the prose replaces no occurrence). At k > 0, t186's two readings: description (the
  // prose, 1845: the first k occurrences of "", each replaced by R) and equation (1911-1916: R
  // repeated k times, then S). They agree at k = 1 (R +String S) and part at k >= 2. Decided
  // description (a8's ruling on KCore's rel51, 2026-11-29; native/DEFAULTS.toml), one labelled rule
  // ([t186-replace-empty-description]) at every k > 0: replace replaces the first k occurrences of
  // its needle, and "" occurs at each index 0 to n, the length included (t185 (2); t245's length
  // point, occurs-at-length, which the text settles), so R goes before each of the first min(k, n + 1)
  // indices: replace("ab", "", "x", 1) = "xab", (..., 2) = "xaxb", (..., 3) = "xaxbx", and
  // replace("", "", "x", 1) = "x" (beforeEach, a value, the host not asked: kore.k's replaceN, which
  // writes 1911-1916, puts R before S k times). The equation finds "" at 0 again after each step,
  // replacing one occurrence k times rather than k occurrences. The alternatives, taken
  // (MUTATIONS.toml): t186-equation-taken (R^k then S, the sentence the decision departs from),
  // t186-not-past-length-taken (an implementation's value: R before each index below min(k, n), none
  // after the last character), and t186-rest-taken (the decision this replaces: description at
  // 1 <= k <= n, a residual at k > n, the empty S included). The values of every pick are computed
  // by replaceEmptyBy.
  rule replaceEmpty(S, _, K) => h2Str(S) requires K <=Int 0
  rule replaceEmpty(S, R, K) => replaceEmptyBy(replaceEmptyPick(S, K), S, R, K) requires K >Int 0
  rule [t186-replace-empty-description]: replaceEmptyPick(_, _) => repDescription
  rule replaceEmptyBy(repDescription, S, R, K) => h2Str(beforeEach(S, R, K))
  rule replaceEmptyBy(repRest, _, _, _) => h2Rest
  rule replaceEmptyBy(repEquation, S, R, K) => h2Str(repeatStr(R, K) +String S)
  rule replaceEmptyBy(repNotPast, S, R, K) => h2Str(beforeEach(S, R, minInt(K, lengthString(S))))
  // R before each of the first K indices of S, 0 to n: before each character, and at the empty rest
  // (the index n) once more where K is left.
  rule beforeEach(S, _, K) => S requires K <=Int 0
  rule beforeEach(S, R, K) => R requires K >Int 0 andBool S ==String ""
  rule beforeEach(S, R, K) => R +String prefixOf(S, 1) +String beforeEach(suffixFrom(S, 1), R, K -Int 1)
    requires K >Int 0 andBool S =/=String ""
  rule repeatStr(_, K) => "" requires K <=Int 0
  rule repeatStr(R, K) => R +String repeatStr(R, K -Int 1) requires K >Int 0
  // countAllOccurrences(S, ""): kk:t176-count-empty-needle, row count-empty-needle, decided
  // description (a8's ruling on KCore's rel51, 2026-11-29; native/DEFAULTS.toml). The
  // entry's two sentences part at every S: the prose with the total declaration counts the
  // occurrences of "" (description), and the second equation states c = 1 + c, which holds only
  // where the application has no value (1898-holds). countAllOccurrences counts the occurrences of
  // its needle, and "" occurs at each index 0 to n of S of length n, the length included (t185 (5);
  // t245's length point, occurs-at-length, which the text settles): n + 1 occurrences, so the count
  // is n + 1, 3 at ("ab", "") and 1 at ("", "") ([t176-count-empty-description], a value, the host
  // not asked: kore.k's countN, which writes 1896-1899, meets the empty needle at 0 without end).
  // The declaration is total, so the count has a value; 1898 defines the count by consuming a
  // nonempty match and states nothing a total function could take at the empty one. The
  // alternatives, taken (MUTATIONS.toml): t176-rest-taken (a residual, h2Rest, the decision this
  // replaces), t176-below-length-taken (n, "" counted at each index below n, an implementation's
  // count) and t176-1898-holds-taken (no value, the sentence the decision departs from).
  rule [t176-count-empty-description]: countDom(ListItem(hStr(S)) ListItem(hStr(T))) => h2Val(lengthString(S) +Int 1) requires T ==String ""
  // countAllOccurrences(S, T) at a non-empty T two of whose occurrences in S overlap:
  // kk:t733-string-count-overlap, row string-count-overlapping-occurrences, decided left-to-right
  // (rel64; native/DEFAULTS.toml). T occurs in S at i where S is u T v with u of length i (t733 (2)). The
  // entry's two readings part exactly there: every-index (the prose, each index at which T occurs one
  // time it occurs) counts every occurrence, left-to-right (the equations 1896-1899, each step resuming
  // past the whole occurrence it found) skips each occurrence that overlaps one counted before it. The
  // equations' count is a set of occurrences pairwise apart, so where two overlap it misses one, and
  // where none overlap it misses none, the count both readings give, kk:t732-string-count-replace-
  // ordinary's settled value (h2In, countN). The decision is the equations' count: countAllOccurrences
  // stands beside replace and replaceAll, its one use is replaceAll's count (1917), and the settled
  // kk:t785-replace-overlap reads replaceAll's "every occurrence" as the occurrences found left to
  // right, so the count counts those (t733's [default] reason): cnt("aaa", "aa") = 1
  // ([t733-count-overlap-left-to-right], countN, the count h2In takes where none overlap). Whether two occurrences
  // overlap is decided on the host strings (overlapIn below): two occurrences at i < j overlap where
  // j < i + |T|, and then T's suffix from j - i is its prefix of length |T| - (j - i), a proper suffix
  // that is a prefix; a needle with no such suffix has no overlapping occurrences in any haystack, and
  // one with such a suffix may have none in S (t732: cnt("aab", "aa") = 1). The alternatives, taken
  // (MUTATIONS.toml): the other reading, t733-every-index-taken (countEach, every index), and the
  // decision rel64 replaces, t733-rest-taken (h2Rest, a residual). The rule is kept apart from the
  // owise below, which gives the same count, so that the decision has its labelled rule and the
  // alternatives their edit. replaceAll(S, T, R) at such a needle does not pass through this rule
  // (replaceAllDom); its value is kk:t785-replace-overlap's, settled.
  rule [t733-count-overlap-left-to-right]: countDom(ListItem(hStr(S)) ListItem(hStr(T))) => h2Val(countN(S, T, 0)) requires T =/=String "" andBool overlapIn(S, T)
  rule countDom(_) => h2In [owise]
  // Whether two occurrences of T in S overlap: the occurrences taken in order, each found by findString
  // one past the first character of the one before it (firstAt), so that an occurrence overlapping it is
  // found; two overlap exactly where some consecutive two do. overlapNext's R is the haystack after the
  // first character of an occurrence, which stood at R's index -1 and so covers R's indices up to
  // |T| - 2, and J the first occurrence of T in R (-1 where none): the next occurrence overlaps that
  // one where J < |T| - 1. Each step drops at least one character, so the recursion ends at every T,
  // the empty one included (firstAt("", T) = -1).
  rule overlapIn(S, T) => false requires firstAt(S, T) <Int 0
  rule overlapIn(S, T) => overlapNext(suffixFrom(S, firstAt(S, T) +Int 1), T, firstAt(suffixFrom(S, firstAt(S, T) +Int 1), T)) requires firstAt(S, T) >=Int 0
  rule overlapNext(_, _, J) => false requires J <Int 0
  rule overlapNext(_, T, J) => true requires J >=Int 0 andBool J <Int lengthString(T) -Int 1
  rule overlapNext(R, T, J) => overlapNext(suffixFrom(R, J +Int 1), T, firstAt(suffixFrom(R, J +Int 1), T))
    requires J >=Int 0 andBool J >=Int lengthString(T) -Int 1
  // every-index's count, the number of indices at which T, not empty, occurs in S: each next search
  // one past the first character of the occurrence found. It is read by t733-every-index-taken only
  // (MUTATIONS.toml); kore.k's own answers never reach it.
  rule countEach(S, T, C) => countEachAt(S, T, firstAt(S, T), C)
  rule countEachAt(_, _, I, C) => C requires I <Int 0
  rule countEachAt(S, T, I, C) => countEach(suffixFrom(S, I +Int 1), T, C +Int 1) requires I >=Int 0

  // The second STRING hooks (HOOK-PLAN 6.1 (c), "Left"): rfind, findChar, rfindChar, replaceAll and
  // replaceFirst. Each open point has one rule, shared by every hook that meets it, so that a reading
  // taken is one edit of that rule.
  // findChar(S, T, I): by its equations (domains.md:1891-1892), -1 at the empty T at every S and I
  // (1892); else findString of T's characters at I, the least found (1891; findCharEq). So its
  // domain is findString's at I: an index of S, 0 <= I < the length, the needle being one character
  // and never empty. Off it the values are findString's, and findDom gives them: at I >= n, -1, every
  // findString of the equation being -1 at a needle not empty (kk:t172-find-out-of-range (4)); at
  // I < 0, t184's settled value ([t184-find-negative-from-start]): every findString of the equation
  // is at the one negative index, so the point is findString's, and findChar's value is its value at
  // 0 (t184 (4)), the host asked at 0 (h2From).
  rule findCharDom(ListItem(hStr(_)) ListItem(hStr(T)) ListItem(hInt(_))) => h2Val(-1) requires T ==String ""
  rule findCharDom(ListItem(hStr(S)) ListItem(hStr(T)) ListItem(hInt(I))) => findDom(ListItem(hStr(S)) ListItem(hStr(T)) ListItem(hInt(I)))
    requires T =/=String ""
  rule findCharDom(_) => h2In [owise]
  // rfindString(S, T, I) and rfindChar(S, T, I), "the last occurrence ... starting at a certain
  // index" (domains.md:1763-1765, 1774-1776). One phrase serves the first and the last occurrence
  // ("first (respectively, last)"), so the sentence speaks at the same indices for findString and
  // rfindString, and K's text names none of them (kk:t245-rfind-direction (4)). The host's
  // rfindString is never applied: the positions are found by findString at indices of S, and a
  // needle occurs at a position p where S's characters from p on begin with it (overlapping
  // occurrences each a position; lastUpTo). n is the length.
  //   - The direction, t245's point "direction": the last occurrence starting at I is the last at a
  //     position at most I (at-or-before) or at least I (at-or-after); the sentence reads both ways.
  //     Decided at-or-before (registry row rfind-direction; native/DEFAULTS.toml): rule
  //     [t245-direction-at-or-before], one rule for both hooks (rfindDir), at every I >= 0 but the
  //     empty T's I >= n (below). Its alternative, taken (MUTATIONS.toml):
  //     t245-direction-at-or-after-taken. rfindDir's first argument, the last position in S, is
  //     an answer (h2Val of it), since at the empty T it is the length point's.
  //   - I >= n, T not empty: no occurrence starts at n or after it, so the positions at most I are
  //     S's positions, and at-or-before gives the last occurrence in S, -1 where none (the bound
  //     taken at n, and at n - 1 for rfindChar's characters). kk:t494-rfind-out-of-range past the
  //     length is so answered by the direction, and needs no point of its own.
  //   - rfindChar: -1 at the empty T at every S and I (1894), an equation that holds under every
  //     reading; else the positions are those of any character of T (charLastUpTo), by 1893.
  //   - The empty T in rfindString at 0 <= I < n: kk:t185-find-empty-needle (2), settled, places ""
  //     at every index 0 to n, so the last position at most I is I itself, and at-or-before gives I
  //     (rfindDir, B = I). The last position in S is n by the length point (rfindAtLength at n),
  //     which only another direction reads.
  //   - The empty T in rfindString at I >= n: the last index at most I where "" occurs, which is
  //     the length point's (searchAtLength, at findDom): rfindAtLength, n.
  //   - I < 0, t494's point "below-zero" (rfindString at every T, rfindChar at a T not empty): under
  //     at-or-before the last occurrence at a position at most I, and below 0 there is none, so -1,
  //     the "not found" of 1763-1765 (bound-at-or-before; registry row rfind-below-zero, decided so
  //     by a8's ruling on KCore's rel47, 2026-11-29; native/DEFAULTS.toml): one rule for both hooks
  //     ([t494-below-zero-bound-at-or-before], rfindBelowZero), a value, no host call. Its
  //     alternatives, taken: t494-below-zero-rest-taken (a residual, the decision this replaces),
  //     t494-below-zero-below-zero-no-value-taken (no value, an implementation's throw) and
  //     t494-below-zero-bound-at-or-after-taken (the last occurrence in S).
  rule rfindDom(ListItem(hStr(_)) ListItem(hStr(_)) ListItem(hInt(I))) => rfindBelowZero() requires I <Int 0
  rule rfindDom(ListItem(hStr(S)) ListItem(hStr(T)) ListItem(hInt(I))) => rfindAtLength(searchAtLength(), lengthString(S))
    requires I >=Int lengthString(S) andBool T ==String ""
  rule rfindDom(ListItem(hStr(S)) ListItem(hStr(T)) ListItem(hInt(I))) => rfindDir(rfindAtLength(searchAtLength(), lengthString(S)), I, I)
    requires I >=Int 0 andBool I <Int lengthString(S) andBool T ==String ""
  rule rfindDom(ListItem(hStr(S)) ListItem(hStr(T)) ListItem(hInt(I)))
    => rfindDir(h2Val(lastUpTo(S, T, lengthString(S))), lastUpTo(S, T, minInt(I, lengthString(S))), I)
    requires I >=Int 0 andBool T =/=String ""
  rule rfindDom(_) => h2In [owise]
  rule rfindCharDom(ListItem(hStr(_)) ListItem(hStr(T)) ListItem(hInt(_))) => h2Val(-1) requires T ==String ""
  rule rfindCharDom(ListItem(hStr(_)) ListItem(hStr(T)) ListItem(hInt(I))) => rfindBelowZero()
    requires T =/=String "" andBool I <Int 0
  rule rfindCharDom(ListItem(hStr(S)) ListItem(hStr(T)) ListItem(hInt(I)))
    => rfindDir(h2Val(charLastUpTo(S, T, lengthString(S) -Int 1)), charLastUpTo(S, T, minInt(I, lengthString(S) -Int 1)), I)
    requires T =/=String "" andBool I >=Int 0
  rule rfindCharDom(_) => h2In [owise]
  rule [t494-below-zero-bound-at-or-before]: rfindBelowZero() => h2Val(-1)
  // t245's direction, one rule for both hooks: L the last position in S (an answer), B the last at
  // most I.
  rule [t245-direction-at-or-before]: rfindDir(_, B, _) => h2Val(B)
  // replaceAll(S, T, R) is replace(S, T, R, countAllOccurrences(S, T)) (domains.md:1917): at a
  // non-empty T the count's value, and replace's at it (h2In). Not countDom there: at a needle two of
  // whose occurrences in S overlap the count is [t733-count-overlap-left-to-right]'s countN, the
  // count h2In passes to replace too, and replaceAll's value there is kk:t785-replace-overlap's,
  // settled (the occurrences found left to right). At the empty T the count is
  // kk:t176-count-empty-needle's point, which t176's reason names replaceAll's too ("shares the
  // point"), so countDom answers, and replaceAllAt carries its answer to replace's at that count:
  // under the decided description the count is n + 1 ([t176-count-empty-description]), and
  // replaceAll(S, "", R) is replace(S, "", R, n + 1), t186's point at that count (replaceEmpty), R
  // before each of the n + 1 indices; a count a mutant states is replace at it, a residual count a
  // residual replacement (h2Rest), and no count no replacement (h2None).
  rule replaceAllDom(ListItem(hStr(_)) ListItem(hStr(T)) ListItem(hStr(_))) => h2In
    requires T =/=String ""
  rule replaceAllDom(ListItem(hStr(S)) ListItem(hStr(T)) ListItem(hStr(R))) => replaceAllAt(countDom(ListItem(hStr(S)) ListItem(hStr(T))), S, R)
    requires T ==String ""
  rule replaceAllDom(_) => h2In [owise]
  rule replaceAllAt(h2Val(C), S, R) => replaceEmpty(S, R, C)
  rule replaceAllAt(D, _, _) => D [owise]
  // replaceFirst(S, T, R) replaces exactly one occurrence, the first (domains.md:1843-1845), by its
  // equations (1901-1905): at a non-empty T, the prefix before T's first occurrence, R and the rest
  // after it, or S where T occurs in S nowhere (replaceN at the count 1, which writes those
  // equations; the empty S holds no occurrence, firstAt). At the empty T and a non-empty S, the
  // first occurrence of "" is at 0 (kk:t185-find-empty-needle, settled): the prose puts R before
  // the character at 0, and the equation gives substrString(S, 0, 0) +String R +String
  // substrString(S, 0, n), "" (t171's edge) then R then S, so R +String S under both sentences,
  // kk:t186-replace-empty-needle (4)'s count 1, which no reading parts. At the empty S, whether ""
  // occurs at 0 = n is the length point: replaceFirstAtLength.
  rule replaceFirstDom(ListItem(hStr(S)) ListItem(hStr(T)) ListItem(hStr(R))) => h2Str(R +String S)
    requires T ==String "" andBool S =/=String ""
  rule replaceFirstDom(ListItem(hStr(S)) ListItem(hStr(T)) ListItem(hStr(R))) => replaceFirstAtLength(searchAtLength(), R)
    requires T ==String "" andBool S ==String ""
  rule replaceFirstDom(_) => h2In [owise]
  // The positions: the last at most B at which T, not empty, occurs in S (-1 where none), by
  // findString at indices of S, each next search one past the last found, so that an occurrence
  // overlapping the last is found; the last position at most P (P below the length) whose character
  // is one of T's, T not empty; and findChar's equations.
  rule lastUpTo(S, T, B) => lastScan(S, T, 0, -1, B)
  rule lastScan(S, _, J, P, B) => P requires J >=Int lengthString(S) orBool J >Int B
  rule lastScan(S, T, J, P, B) => P
    requires J <Int lengthString(S) andBool J <=Int B andBool (findString(S, T, J) <Int 0 orBool findString(S, T, J) >Int B)
  rule lastScan(S, T, J, _, B) => lastScan(S, T, findString(S, T, J) +Int 1, findString(S, T, J), B)
    requires J <Int lengthString(S) andBool J <=Int B andBool findString(S, T, J) >=Int 0 andBool findString(S, T, J) <=Int B
  rule charLastUpTo(_, _, P) => -1 requires P <Int 0
  rule charLastUpTo(S, T, P) => P requires P >=Int 0 andBool findString(T, substrString(S, P, P +Int 1), 0) >=Int 0
  rule charLastUpTo(S, T, P) => charLastUpTo(S, T, P -Int 1) requires P >=Int 0 andBool findString(T, substrString(S, P, P +Int 1), 0) <Int 0
  rule findCharEq(_, T, _) => -1 requires T ==String ""
  rule findCharEq(S, T, I) => firstOf(findString(S, prefixOf(T, 1), I), findCharEq(S, suffixFrom(T, 1), I)) requires T =/=String ""
  rule firstOf(A, B) => B requires A ==Int -1
  rule firstOf(A, B) => A requires A =/=Int -1 andBool B ==Int -1
  rule firstOf(A, B) => minInt(A, B) requires A =/=Int -1 andBool B =/=Int -1

  // The values inside the domains.
  rule h2Value(h2In, "STRING.chr", ListItem(hInt(V))) => hStr(chrChar(V))
  rule h2Value(h2In, "STRING.ord", ListItem(hStr(S))) => hInt(ordChar(S))
  rule h2Value(h2In, "STRING.substr", ListItem(hStr(S)) ListItem(hInt(B)) ListItem(hInt(E))) => hStr(substrString(S, B, E))
  rule h2Value(h2In, "STRING.find", ListItem(hStr(S)) ListItem(hStr(T)) ListItem(hInt(I))) => hInt(findString(S, T, I))
  rule h2Value(h2In, "STRING.replace", ListItem(hStr(S)) ListItem(hStr(T)) ListItem(hStr(R)) ListItem(hInt(N))) => hStr(replaceN(S, T, R, N))
  rule h2Value(h2In, "STRING.countAllOccurrences", ListItem(hStr(S)) ListItem(hStr(T))) => hInt(countN(S, T, 0))
  rule h2Value(h2In, "STRING.findChar", ListItem(hStr(S)) ListItem(hStr(T)) ListItem(hInt(I))) => hInt(findCharEq(S, T, I))
  rule h2Value(h2In, "STRING.replaceAll", ListItem(hStr(S)) ListItem(hStr(T)) ListItem(hStr(R))) => hStr(replaceN(S, T, R, countN(S, T, 0)))
  rule h2Value(h2In, "STRING.replaceFirst", ListItem(hStr(S)) ListItem(hStr(T)) ListItem(hStr(R))) => hStr(replaceN(S, T, R, 1))
  // The first occurrence of a non-empty T in S, -1 where none (the empty S holds none, and holds no
  // index at which findString would start).
  rule firstAt(S, _) => -1 requires S ==String ""
  rule firstAt(S, T) => findString(S, T, 0) requires S =/=String ""
  rule prefixOf(_, I) => "" requires I <=Int 0
  rule prefixOf(S, I) => substrString(S, 0, I) requires I >Int 0
  rule suffixFrom(S, I) => "" requires I >=Int lengthString(S)
  rule suffixFrom(S, I) => substrString(S, I, lengthString(S)) requires I <Int lengthString(S)
  // replace's equations (domains.md:1911-1916): the first occurrence replaced and the rest replaced
  // N - 1 times, while N > 0 and T occurs; else S.
  rule replaceN(S, T, R, N) => prefixOf(S, firstAt(S, T)) +String R +String replaceN(suffixFrom(S, firstAt(S, T) +Int lengthString(T)), T, R, N -Int 1)
    requires N >Int 0 andBool firstAt(S, T) >=Int 0
  rule replaceN(S, T, _, N) => S requires N <=Int 0 orBool firstAt(S, T) <Int 0
  // countAllOccurrences's equations (domains.md:1896-1899), left to right without overlap.
  rule countN(S, T, C) => countN(suffixFrom(S, firstAt(S, T) +Int lengthString(T)), T, C +Int 1) requires firstAt(S, T) >=Int 0
  rule countN(S, T, C) => C requires firstAt(S, T) <Int 0

  // The conversions (HOOK-PLAN 6.1 (c), seventh lane): String2Int, Int2String, Base2String and
  // String2Base (domains.md:1820-1837), whose points are kk:t466-string-int-conversions-off-syntax's
  // and kk:t173-string2base-sign's (KDSTR5). t173 is settled, and t466 settles every point in its
  // text column but one, base2string-letter-case, which KCore's registry row of that name decides,
  // lowercase (kcore/open-points.toml; native/DEFAULTS.toml). Each decided answer is one labelled
  // rule. Where a sentence states a domain the arguments fall outside, the prelude's "not defined"
  // (domains.md:14-15) reads as no value, and 16-17 ground no other reading (t466, t173 (1)).
  //   - String2Int(S) at a string of INT's syntax, an optional + or - and one or more digits, is the
  //     integer it writes in base ten (t466 (2): String2Int("+007") = 7, String2Int("-0") = 0), the
  //     host's String2Int on the digits (intLit, t405 (11)). Off it ("abc", "", " 7", "7.0") no value,
  //     t466 (5): 1820-1821 state the strings converted (rule t466-string2int-off-syntax-no-value).
  //   - String2Base(S, N). The radix first: outside 2 to 36 no value, t173 (3), "This radix can be
  //     anywhere between 2 and 36" (1826) stating the radix domain (rule
  //     t173-string2base-radix-no-value). Then the strings converted, on the reach premise t173 (2)
  //     and t466 (8)(b) share (1820-1822's parenthetical carried into the radix paragraph, the
  //     radix's digits, 1826-1828, in place of base ten's): an optional sign, + or -, before a
  //     nonempty sequence of the radix's digits, letters of either case (1828-1829). After the
  //     optional sign, nothing left (the empty string, and a sign alone) is no value, t466 (8)(b)
  //     (rule t466-string2base-empty-no-value); a character that is no digit of the radix (a second
  //     sign among them) no value, t466 (8)(a) (rule t466-string2base-off-digits-no-value). Inside the
  //     domain the value is the host's String2Base at the digits alone (t466 (3): String2Base("ff",
  //     16) = String2Base("FF", 16) = 255), negated after - (t173 (2): String2Base("-10", 2) = -2;
  //     rule t173-string2base-sign-signed), so the host never reads a sign.
  //   - Int2String(I) is the host's Int2String at every integer: it is total (1835), and t466 names
  //     no point inside it, (9) the leading zeros included (no sentence reads either way; the padded
  //     numeral is a probe), so kore.k has nothing of its own to decide there: the host's hook at
  //     arguments where K's text states the value (HOOK-PLAN rule 2, 6.2 (a)).
  //   - Base2String(I, N) outside 2 to 36 no value, t466 (6), the same radix sentence (rule
  //     t466-base2string-radix-no-value); at I < 0 the sign - before the numeral of -I, t466 (7) on the
  //     reach premise (rule t466-base2string-negative-signed), so the host is asked only at I >= 0 and
  //     a radix in 2 to 36. There the value is the host's Base2String(I, N) in the letter case the
  //     registry row base2string-letter-case decides, lowercase (rule t466-base2string-lowercase,
  //     b2sCase, which both rules read, so the case is one choice for every application, as the
  //     consistency clause of 1829-1831 asks; uppercase is the reading mutant). The decision is the
  //     row's; the host is the means: krust's Base2String writes lower-case letters (krust krun of a
  //     scratch definition, KDSTR6: Base2String(255, 16) = "ff", Base2String(10, 11) = "a"), so the
  //     decided case is its result unchanged, and c770 holds that. Leading zeros are no point ((9)).
  //     So every argument of Base2String is ruled, and none waits on the host: inside the domain the
  //     row decides the one open point, the case; outside it, a radix off 2 to 36, (6) settles no
  //     value in the text column, and the host is never asked there (c773 at 37, c2031 at 1, c2032 at
  //     1 of -5, the radix guard read before the sign rule).
  //     (intDv, kore.k's one spelling of an Int value in a pattern, is the end writer's, and no value
  //     of this hook.)
  rule string2IntDom(ListItem(hStr(S))) => string2IntBy(intLit(S))
  rule string2IntDom(_) => h2In [owise]
  rule string2IntBy(intVal(I)) => h2Val(I)
  // H2NONE2: the no values of t466 and t173 below are settled in the text column (t466 (5), (6),
  // (8)(a), (8)(b) and (10); t173 (4)): the text's own statement, h2NoneStated, read against a
  // written one-value sentence by hookNoValueIn (rule t836-hook-no-value-no-model, section 9).
  // Alternatives, each the site read as the unsorted h2None: t466-string2int-stated-unread,
  // t466-base2string-radix-stated-unread, t173-string2base-radix-stated-unread,
  // t466-string2base-empty-stated-unread, t466-string2base-off-digits-stated-unread.
  rule [t466-string2int-off-syntax-no-value]: string2IntBy(noIntLit) => h2NoneStated
  rule int2StringDom(_) => h2In
  rule h2Value(h2In, "STRING.int2string", ListItem(hInt(I))) => hStr(Int2String(I))
  rule radixIn(N) => N >=Int 2 andBool N <=Int 36
  rule [t466-base2string-radix-no-value]: base2StringDom(ListItem(hInt(_)) ListItem(hInt(N))) => h2NoneStated requires notBool radixIn(N)
  rule base2StringDom(_) => h2In [owise]
  // Inside the radix guard (a radix in 2 to 36) the host is asked at I >= 0 only, and its numeral
  // passes through b2sCase, the one site of the letter case registry row base2string-letter-case
  // decides (lowercase): the host's numeral unchanged, since the host writes lower case (above; the
  // uppercase mutant edits this rule alone); at I < 0 the sign rule writes "-" before that numeral
  // of -I. The radix guard above is reached first, so no
  // radix off 2 to 36 reaches the host.
  rule h2Value(h2In, "STRING.base2string", ListItem(hInt(I)) ListItem(hInt(N))) => hStr(b2sCase(Base2String(I, N))) requires I >=Int 0
  rule [t466-base2string-negative-signed]: h2Value(h2In, "STRING.base2string", ListItem(hInt(I)) ListItem(hInt(N))) => hStr("-" +String b2sCase(Base2String(0 -Int I, N))) requires I <Int 0
  rule [t466-base2string-lowercase]: b2sCase(S) => S
  rule [t173-string2base-radix-no-value]: string2BaseDom(ListItem(hStr(_)) ListItem(hInt(N))) => h2NoneStated requires notBool radixIn(N)
  rule string2BaseDom(ListItem(hStr(S)) ListItem(hInt(N))) => string2BaseBy(radixSign(substrString(S, 0, 1)), suffixFrom(S, 1), N) requires radixIn(N) andBool hasSign(S)
  rule string2BaseDom(ListItem(hStr(S)) ListItem(hInt(N))) => string2BaseBy(0, S, N) requires radixIn(N) andBool notBool hasSign(S)
  rule string2BaseDom(_) => h2In [owise]
  rule [t466-string2base-empty-no-value]: string2BaseBy(_, D, _) => h2NoneStated requires D ==String ""
  rule [t466-string2base-off-digits-no-value]: string2BaseBy(_, D, N) => h2NoneStated requires D =/=String "" andBool notBool allRadix(D, N)
  rule string2BaseBy(G, D, N) => h2Val(String2Base(D, N)) requires G ==Int 0 andBool D =/=String "" andBool allRadix(D, N)
  rule [t173-string2base-sign-signed]: string2BaseBy(G, D, N) => h2Val(G *Int String2Base(D, N)) requires G =/=Int 0 andBool D =/=String "" andBool allRadix(D, N)
  rule hasSign(S) => false requires S ==String ""
  rule hasSign(S) => substrString(S, 0, 1) ==String "+" orBool substrString(S, 0, 1) ==String "-" requires S =/=String ""
  rule radixSign(C) => -1 requires C ==String "-"
  rule radixSign(_) => 1 [owise]
  rule allRadix(D, _) => true requires D ==String ""
  rule allRadix(D, N) => digitOf(substrString(D, 0, 1)) >=Int 0 andBool digitOf(substrString(D, 0, 1)) <Int N
                         andBool allRadix(suffixFrom(D, 1), N)
    requires D =/=String ""
  rule digitOf(C) => maxInt(findString("0123456789abcdefghijklmnopqrstuvwxyz", C, 0), findString("0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZ", C, 0))

  // The tickets of the STRING points (native/TICKETS.toml).
  // unsupported:str-surrogate is retired (KDDEFCITE): chrChar at a surrogate's number is computed
  // as no value under t802's decided scalar-values-only ([t712-chrchar-surrogate-no-value]).
  rule ticketChrOrd()         => "unsupported:chr-ord"
  rule ticketReplaceNeg()     => "unsupported:replace-neg"
  rule ticketStrUnnamed()     => "unsupported:str-unnamed"

  // ---------------------------------------------------------------- BYTESSLICE: BYTES values and hooks
  //
  // native/HOOK-PLAN.md section 6.2, slice BYTESSLICE, increment 2. A sort declared with the sort
  // hook BYTES.Bytes (domainSort) is Bytes's domain: its values are the finite sequences of bytes,
  // the integers 0 to 255, different sequences different elements (kk:t405-hook-attribute [ruling]
  // D, reason (12)). kore.k imports BYTES (k-rust-a8, 2026-11-28): where K's text states a hook's
  // value, the value is the host's BYTES hook, applied inside one application (HOOK-PLAN section 1,
  // rule 5): the arguments read into host Bytes (hBytes), the host hook applied, the result written
  // back. Each call sits behind its domain (rule 2), and every point a catalogue entry rules is a
  // rule of kore.k's own, citing its entry and registry row, decided before any host call. No
  // function of the family is computed in K: no catalogue entry shows a convention dispute inside
  // a value kore.k computes (kk:t461-bytes-string-char-map, Bytes2String's map, is settled latin1,
  // the host's inside kore.k's guard, below; kk:t177-bytes-valid-index is settled, one reading, and
  // only guards the calls).
  //
  // The carrier. Between steps a value stands in the term as a \dv of its sort spelled as strDv
  // spells the string of one character per byte, the code point b for the byte b (dvLitBytes): the
  // \dv that denotes that value (kk:t405-hook-attribute (12)), in the canonical form's one spelling.
  // It becomes host Bytes in one application only
  // (litArg: textBytes, by Int2Bytes(1, b, LE) at each byte, kk:t180-int2bytes-length, and +Bytes)
  // and a carrier again in encodeH (bytesText, by lengthBytes and the lookup at each valid index,
  // t177). It never goes through the host's String2Bytes or Bytes2String: it was built while
  // kk:t461-bytes-string-char-map's map was open, and it does not depend on t461's settled latin1.
  // It is also the value's written form in an end: kk:t835-bytes-end-written-form (settled, G10)
  // writes a Bytes value as that \dv, so canonP keeps it as it is (rule t835-bytes-end-dv, below).
  //
  // A \dv of a Bytes sort written in a text is read (G11, rule t405-bytes-dv-read, below).
  // kk:t405-hook-attribute (12), as re-read 2026-11-30 (a8's ruling), and [ruling.kore] (3) at
  // BYTES.Bytes state its value: \dv{S}(L) denotes the sequence of bytes whose values are the code
  // points of L's decoded string, in order, one byte per code point, where each is at most 0xFF
  // (litOf, bytesLit: dvLitBytes); two literals of one decoded string are one element, of two
  // different ones two (dvMatch reads the decoded strings). That is the carrier's own form, so a
  // text's \dv and kore.k's carrier are one value form, and ev writes a text's \dv in the carrier's
  // spelling (dvValue, strDv). A \dv whose decoded string holds a code point above 0xFF holds no
  // Bytes literal and K's text gives it no denotation (t405 (12), as reason (11) says of an Int \dv
  // that is no literal): bytesLit gives dvLitNone, and it is held as written (t405-no-literal-held),
  // its missing one-value fact answered as at Int and Bool (litWhy's dvLitNone).
  //
  // What is not read, and why.
  //   - Endianness and Signedness carry no sort hook (domains.md:2038-2054). K's text declares LE,
  //     BE, Signed and Unsigned with the attributes symbol(littleEndianBytes), symbol(bigEndianBytes),
  //     symbol(signedBytes), symbol(unsignedBytes), which a KORE declaration writes as the attribute
  //     symbol'Kywd'{}("..."), and kompile writes the symbol's id from the same argument
  //     (LbllittleEndianBytes). kore.k reads such an argument by both marks, the attribute (kwOf) and
  //     the id (idKw), and accepts any sort without parameters at those two places of the signature
  //     (domainSort's BYTES.Endianness and BYTES.Signedness rows). Which mark carries the hook
  //     convention is kk:t790-hook-constant-recognition's point, decided by-id: a symbol is the
  //     constant its id names, whatever its symbol'Kywd' holds ([t790-marks-by-id], constMark), so
  //     marks that part leave no residual. Any other argument at those places (a
  //     foreign constructor, neither mark naming a constant: kk:t357-endianness-extended and
  //     kk:t495-bytes-foreign-enum-value, t495 decided described) answers unsupported:bytes-enum.
  //
  // The hooks (domains.md:2030-2216), each guarded by the domain K's text and its entries state,
  // the host's hook applied inside it: empty, length, concat and reverse, total; substr (#Bottom
  // off 0 <= start <= end <= length, 2136-2139); get and update (#False off a valid index, t177:
  // 0 <= i < length; update also off a value in 0..255, 2101-2105); replaceAt (t178, t447, t448
  // kore.k's own); int2bytes (t180: the length low-order bytes of the integer in two's complement,
  // in the order given; a negative length is one Bytes no sentence names, held as the unnamed value
  // where the declaration is total, hDeclSilent, t180 settled; NUMERIC2, B3STR-J-01); bytes2int
  // (2059-2063: two's complement or unsigned, in the order given; .Bytes is t445's point, kore.k's
  // own); memset, whose points (t449 settled, t179, t447, t450, t459, t460, t478) are kore.k's own
  // and whose value inside them is the description's, composed from the host's substr, padRight and
  // concat, the host's BYTES.memset not called (rule t449-memset-run-host; NUMERIC2, B3STR-J-02;
  // before N3S2, the ticket unsupported:bytes-host-unevaluated-memset, retired); bytes2hex (kk:t477-bytes2hex-letter-case,
  // settled), whose value at a Bytes with no hexadecimal letter digit is the host's BYTES.bytes2hex
  // (N3S2; before, unsupported:bytes-host-unevaluated-bytes2hex, retired), and at one holding a
  // letter digit is one String no sentence names (hDeclSilent). padLeft and padRight (no value at a negative
  // length or a value off 0..255, t181's settled part; elsewhere t181's decided fewest, the host's)
  // and bytes2string and string2bytes (t461's settled latin1, the host's at code points at most
  // 255) are host calls inside kore.k's own guards. The six MInt variants that take an MInt
  // argument (getMInt, updateMInt, substrMInt, replaceAtMInt, padLeftMInt, padRightMInt) are read
  // below (KDBYTES5): each MInt argument by the integer kk:t538-bytes-mint-signedness's decided
  // default names, then the Int variant's points, the host's MInt hook inside them (KDMINTHOOKS).
  // lengthMInt, whose MInt is its result, is read since WIDTHNAME (below the six): no argument
  // carries the result's width, so it is the one the result sort's parameter writes by name, the
  // registry's decided kk:t800-mint-kore-width#by-name (rule t800-result-width-by-name).
  rule litArg(dvLitBytes(T), hargs(L)) => hargs(ListItem(hBytes(textBytes(T, 0))) L)
  rule encodeH(R:KoreSort, hBytes(B)) => vals(ListItem(strDv(R, bytesText(B, 0))))
  rule dvSpell(dvLitBytes(T), S:KoreSort, _) => strDv(S, T)
  rule litWhy(dvLitBytes(_)) => noWhy
  rule h2Value(h2Bytes(B), _, _) => hBytes(B)
  rule h2Value(h2Dest, _, ListItem(hBytes(D)) _) => hBytes(D)
  // The carrier's text into host Bytes, and back: each character's code point (at most 255, bytesLit)
  // the one byte Int2Bytes(1, b, LE) gives; each byte at a valid index the character of its value.
  // Cost (NUMERIC2, B3STR-T2-01): a host String or Bytes hook is charged by its arguments' length,
  // so a walk of one character a step that reads the whole value at each step costs the square of
  // the length. Each walk here takes the rest of the value once and halves it (textHalves,
  // bytesHalves, allHalves, encHalves): each level of halving reads every character once, the
  // levels are about log2 of the length, and a piece of one character is the step's own work. The
  // value is the same: the halves' results joined in order, as the walk joined each character's.
  rule textBytes(T, I) => .Bytes requires I >=Int lengthString(T)
  rule textBytes(T, I) => textHalves(substrString(T, I, lengthString(T)), lengthString(T) -Int I)
    requires I >=Int 0 andBool I <Int lengthString(T)   // litArg passes 0
  rule textHalves(S, L) => Int2Bytes(1, ordChar(S), LE) requires L ==Int 1   // ordChar at one character (kk:t174-chr-off-range)
  rule textHalves(S, L) => textHalves(substrString(S, 0, L /Int 2), L /Int 2) +Bytes textHalves(substrString(S, L /Int 2, L), L -Int L /Int 2)
    requires L >Int 1
  rule textHalves(_, L) => .Bytes requires L <Int 1
  rule bytesText(B, I) => "" requires I >=Int lengthBytes(B)
  rule bytesText(B:Bytes, I) => bytesHalves(substrBytes(B, I, lengthBytes(B)), lengthBytes(B) -Int I) requires 0 <=Int I andBool I <Int lengthBytes(B)
  rule bytesText(_, I) => "" requires I <Int 0
  rule bytesHalves(B:Bytes, L) => chrChar(B[0]) requires L ==Int 1
  rule bytesHalves(B, L) => bytesHalves(substrBytes(B, 0, L /Int 2), L /Int 2) +String bytesHalves(substrBytes(B, L /Int 2, L), L -Int L /Int 2)
    requires L >Int 1
  rule bytesHalves(_, L) => "" requires L <Int 1

  // A \dv of a Bytes sort is read at the gate (G11; kk:t405-hook-attribute (12) and [ruling.kore] (3)
  // at BYTES.Bytes), as STRSLICE's dvRead reads a String sort's.
  rule [t405-bytes-dv-read]: dvRead(At, S:KoreSort) => true requires domainSort(At, S, "BYTES.Bytes") [priority(40)]
  // A Bytes \dv, written in a text or the carrier, read (litOf): its decoded string, each code point
  // a byte where every one is at most 0xFF (dvLitBytes), else no denotation (dvLitNone). A sort is one domain's by its
  // one sort hook, and a token sort carries none (tokenSort), so a Bytes sort is neither STRING.String's
  // nor a token sort; the last two conjuncts state that, making this equation, STRSLICE's litOf and
  // t440-distinct-elements apart by complementary literals.
  // The conjuncts of this requires and of litOf's other priority-40 requires (FLOATSLICE's, KVAR's,
  // t440's) are joined by andThenBool, so a sort whose first test fails pays for no other: every
  // conjunct is domainSort or tokenSort of values. Below them the attribute map is read only
  // through in_keys and orDefault (hookIs, hookIsIdx, attrsAt), each rule set ends in an owise or
  // covers its constructors (domainSort, tokenSort, tokAttrs, hookAttrIs, hookAttrForm, hookBeside,
  // hookNamesIn, hookOneIn), the string hooks are guarded (unquote by length; decodeLit's decFrom
  // reads substrString inside T's length and chrChar at a scalar value only), and hooksAre, which
  // has no rule for an attribute item that is no KoreApp, is never given one: the attribute map's
  // writer invariant beside idxIn. So each skipped operand is defined and not stuck, and
  // andThenBool gives the strict conjunction's value (ANDSC3's condition; cost only).
  rule litOf(At, S:KoreSort, L:KoreString) => bytesLit(decodeLit(unquote(kstring(L))))
    requires domainSort(At, S, "BYTES.Bytes") andThenBool notBool domainSort(At, S, "STRING.String")
             andThenBool notBool tokenSort(At, S) [priority(40)]
  rule bytesLit(decOk(T)) => dvLitBytes(T) requires allBytes(T, 0)
  rule bytesLit(_) => dvLitNone [owise]
  rule allBytes(T, I) => true requires I >=Int lengthString(T)
  rule allBytes(T, I) => allHalves(substrString(T, I, lengthString(T)), lengthString(T) -Int I)
    requires I >=Int 0 andBool I <Int lengthString(T)   // callers pass 0; halved as textBytes is (NUMERIC2)
  rule allHalves(S, L) => ordChar(S) <=Int 255 requires L ==Int 1   // ordChar at one character (kk:t174-chr-off-range)
  rule allHalves(S, L) => allHalves(substrString(S, 0, L /Int 2), L /Int 2) andBool allHalves(substrString(S, L /Int 2, L), L -Int L /Int 2)
    requires L >Int 1
  rule allHalves(_, L) => true requires L <Int 1

  // A Bytes value in an end (G10), kk:t835-bytes-end-written-form (settled): at a sort S declared
  // with hook BYTES.Bytes, \dv{S}(L), L a literal whose decoded code points are the bytes in order,
  // denotes exactly that value in every model (kk:t405-hook-attribute [ruling.kore] (3)), so a final
  // holding the value is written with that \dv in its place, its context kept; a \dv needs no symbol
  // of the text, so no Bytes value is unwritable (t835 (6)). The carrier is that \dv, and every Bytes
  // \dv a term holds is written by strDv (encodeH, dvValue) from the string of one code point per
  // byte, in the canonical form's one spelling (\xhh off printable ASCII), the spelling an end is
  // compared in: a hook's result by encodeH, and a \dv a text writes (read since G11,
  // t405-bytes-dv-read) by ev's dvValue, which respells it from its decoded string wherever it
  // stands, so \dv{S}("\x61") reaches an end as \dv{S}("a"). The one Bytes \dv a term holds as
  // written is one with no denotation (a code point above 0xFF, dvLitNone; t405-no-literal-held), as
  // an Int or Bool \dv that is no literal is: it is no value, so no value's spelling applies to it.
  rule [t835-bytes-end-dv]: canonP(_, At, \dv { S:KoreSort } ( L:KoreString )) => canonOk(\dv { S } ( L ))
    requires domainSort(At, S, "BYTES.Bytes")

  // Endianness and Signedness arguments, by their two marks (kk:t790-hook-constant-recognition):
  // the constant the symbol's symbol'Kywd' names (kwOf) and the one its id names (idKw), each one of
  // the four or "" for none. A constant symbol whose id names one of the four is read here
  // (constMark); one whose id names none is t790 (10)'s value outside BYTES' constants, t495's and
  // t357's foreign value, read at int2bytes and bytes2int as hEnum("") where it is a constructor of
  // its sort (getArgs, rule t495-foreign-constant-read) and left to argOf's owise elsewhere (hargsNoDv).
  //   The constant is read so only where its declared result sort is no domain's (enumSorted: a
  // sort with no hook attribute, as K's Endianness and Signedness are, which domainSort admits at
  // those places, below). A symbol's id and symbol'Kywd' are names, not semantic facts (k-rust-a8's
  // ruling of 2026-12-10 on c4900, lane N3S3: t790 reads by declared sort): a constant declared at a
  // sort hooked INT.Int (or any other domain) denotes an element of that domain's carrier
  // (kk:t405-hook-attribute [ruling.kore] (3)), whatever its id, and is read as any argument of that
  // sort is (argOf). Before N3S3 the constant was read at any sort
  // (native/controls/c4900-covctrl-bytesowise-get-enum-index). Alternative: mutation
  // t790-declared-sort-unread, the constant read at any sort again.
  rule domainSort(_, `kore'Sort'App`(_:KoreId, .KoreSorts), D) => true
    requires D ==String "BYTES.Endianness" orBool D ==String "BYTES.Signedness" [priority(40)]
  // NAMING (R4-NAME-08; DECISIONS F2, attribute order): a symbol's attributes are a set, so the
  // symbol'Kywd' marks are read as the set of the constants they name (kwEnumsOf), never as the
  // first one written. Two texts whose one symbol carries the same marks in another order state one
  // theory and are read alike. Before NAMING the first mark alone was read (kwOf), so a mark naming
  // no constant written before one naming littleEndianBytes left the constant unread.
  //   NUMERIC2 (blind round 3, B3STR-KDET-01; a8's ruling ATTR-UNREAD): the constant is read here
  // where its id names one of the four, whatever symbol'Kywd' holds. Under t790's decided by-id,
  // "symbol'Kywd' plays no part in what the text states of the hooks' applications: changing or
  // removing it changes none of their values, nor whether one exists" (the reading's consequence), so
  // the mark is not what decides whether the constant is read. Before, a mark naming one of the four
  // also fired this rule, at every hook's arguments, so i2b(2, 257, le) with le marked
  // littleEndianBytes had a value and its unmarked twin the ticket unsupported:bytes-enum. A constant
  // whose id names none is t790 (10)'s value outside BYTES' constants, read at the two conversions
  // alone (getArgs, t495-foreign-constant-read, below), marked or not.
  rule [t790-declared-sort]: argIn(At, Sy, `kore'App`(F:KoreSymbolId, .KoreSorts, .KorePatterns), A) => enumArg(constMark(kwOne(kwEnumsOf(At, F)), idKw(symString(F))), A)
    requires isEnumKw(idKw(symString(F))) andBool enumSorted(At, resultAt(Sy, F))
  // The constants the symbol's symbol'Kywd' marks name, each mark read; kwOne(Ks) the one they name,
  // or "" where they name none or two (two marks that part; by-id reads the id then, t790-marks-by-id).
  rule kwEnumsIn(.List) => .Set
  rule kwEnumsIn(ListItem(`kore'App`(N:KoreSymbolId, .KoreSorts, `kore'Patterns`(S:KoreString, .KorePatterns))) L)
    => SetItem(attrText(S)) |Set kwEnumsIn(L)   // the decoded keyword, as kwCand reads it (COLLWRITE attrText; COLLWRITE4, R7B-05)
    requires N ==K #token("symbol'Kywd'", "KoreId") andBool isEnumKw(attrText(S))
  rule kwEnumsIn(ListItem(_) L) => kwEnumsIn(L) [owise]
  rule kwEnumsOf(At, F:KoreSymbolId) => kwEnumsIn(attrsAt(At, F)) requires F in_keys(At)
  rule kwEnumsOf(At, F:KoreSymbolId) => .Set requires notBool F in_keys(At)
  rule kwOne(SetItem(K:String)) => K
  rule kwOne(_) => "" [owise]
  rule enumSorted(At, `kore'Sort'App`(N:KoreId, .KoreSorts)) => hookOf(At, N) ==String ""
  rule enumSorted(_, _) => false [owise]
  rule enumArg(V:HVal, hargs(L)) => hargs(ListItem(V) L)
  rule enumArg(_, A) => A [owise]
  // constMark(K, N): K the constant symbol'Kywd' names, N the one the id names, one of them at least
  // one of the four. The marks agree where both name one constant, K and N the same keyword (the id
  // being Lbl followed by the symbol(_) argument that symbol'Kywd' holds, as kompile writes both from
  // that one argument, t790 (2)): that constant, every reading's value (t790 (4)). Where they part
  // (two constants exchanged, or one mark renamed so that it names none), the entry's decided default
  // is by-id (kk:t790-hook-constant-recognition [default]; kcore/open-points.toml
  // hook-constant-recognition): a symbol is its declared name (user_manual.md:326-344, a name
  // declared once, kore-syntax.md:309), and symbol'Kywd' is a hint no sentence describes, so the
  // constant is the one the id names, hEnum(N), whatever symbol'Kywd' holds. An id that names none
  // gives hEnum(""), a value outside BYTES' constants, t495's point, which the hooks read by t495's
  // decided described (rules t495-int2bytes-described and t495-bytes2int-described).
  // Alternatives: by-kywd, t790-by-kywd-taken (the constant symbol'Kywd' names, K); rest,
  // t790-rest-taken (a constant only where both marks name it, else no stated value: hEnumParted,
  // then hRest at the two hooks below, which only that mutant reaches).
  rule [t790-marks-by-id]: constMark(_, N) => hEnum(N)
  // The constant a symbol's id names: the keyword whose id kompile writes, Lbl followed by the
  // symbol(_) argument (user_manual.md:341-344), or "" where the id is none of the four.
  rule idKw(S) => "littleEndianBytes" requires S ==String "LbllittleEndianBytes"
  rule idKw(S) => "bigEndianBytes" requires S ==String "LblbigEndianBytes"
  rule idKw(S) => "signedBytes" requires S ==String "LblsignedBytes"
  rule idKw(S) => "unsignedBytes" requires S ==String "LblunsignedBytes"
  rule idKw(S) => "" requires notBool (S ==String "LbllittleEndianBytes" orBool S ==String "LblbigEndianBytes"
                                       orBool S ==String "LblsignedBytes" orBool S ==String "LblunsignedBytes")
  rule kwOf(At, F:KoreSymbolId) => kwCand(attrsAt(At, F)) requires F in_keys(At)
  rule kwOf(At, F:KoreSymbolId) => "" requires notBool F in_keys(At)
  rule kwCand(.List) => ""
  rule kwCand(ListItem(`kore'App`(N:KoreSymbolId, .KoreSorts, `kore'Patterns`(S:KoreString, .KorePatterns))) _) => attrText(S)   // decoded (COLLWRITE, REV5-07)
    requires N ==K #token("symbol'Kywd'", "KoreId")
  rule kwCand(ListItem(_) L) => kwCand(L) [owise]
  rule isEnumKw(K) => isEndian(K) orBool isSign(K)
  rule isEndian(K) => K ==String "littleEndianBytes" orBool K ==String "bigEndianBytes"
  rule isSign(K) => K ==String "signedBytes" orBool K ==String "unsignedBytes"
  // A constant at an Endianness or Signedness place of int2bytes or bytes2int whose id names none of
  // the four (NUMERIC2, B3STR-KDET-01): t790 (10) puts it at kk:t495-bytes-foreign-enum-value's point,
  // a production added to the sort, and t495's decided described reads each conversion there as one of
  // those the prose describes (rules t495-int2bytes-described and t495-bytes2int-described). By-id's
  // consequence (t790) makes the reading the same whether symbol'Kywd' is written or not, and
  // ATTR-UNREAD reads an unmarked text as the marked one less the mark: so i2b(2, 257, le), at which LE
  // and BE agree, is <01 01> in both. The arguments are read again (argsEnumOf) where the run's own
  // reading left hargsNoDv, so a constant reaches hEnum("") only at these two hooks, not at a hook
  // that takes it as an element (LIST, MAP, a token hook). Only a constructor of its sort is read so
  // (ctorSym: a plain symbol, no function{}() and no hook): t495's point is a production added to the
  // sort, and a function constant's application may denote nothing, where the conversion has no value;
  // it keeps the ticket. The marks still go to constMark, so t790's other readings (the mutants
  // t790-by-kywd-taken, t790-rest-taken) read them here too.
  rule [t495-foreign-constant-read]: getArgs(H, At, Sy, Vs:KorePatterns, hargsNoDv) => enumReread(argsEnumOf(At, Sy, Vs))
    requires H ==String "BYTES.int2bytes" orBool H ==String "BYTES.bytes2int"
  rule enumReread(hargs(L)) => hargs(L)
  rule enumReread(_) => hargsNoDv [owise]
  rule argsEnumOf(_, _, .KorePatterns) => hargs(.List)
  rule argsEnumOf(At, Sy, `kore'Patterns`(V:KorePattern, Vs:KorePatterns)) => argInE(At, Sy, V, argsEnumOf(At, Sy, Vs))
  rule argInE(At, Sy, `kore'App`(F:KoreSymbolId, .KoreSorts, .KorePatterns), A) => enumArg(constMark(kwOne(kwEnumsOf(At, F)), idKw(symString(F))), A)
    requires notBool isEnumKw(idKw(symString(F))) andBool enumSorted(At, resultAt(Sy, F)) andBool ctorSym(Sy, At, F)
  rule argInE(At, Sy, V:KorePattern, A) => argIn(At, Sy, V, A) [owise]
  // An argument of int2bytes or bytes2int that is no literal and no such constructor: t357's and
  // t495's foreign value at a term that is no constructor constant, or a value no sentence names.
  rule hookBy(true, H, _, hargsNoDv) => evStop(unsupported(ticketBytesEnum()))
    requires H ==String "BYTES.int2bytes" orBool H ==String "BYTES.bytes2int" [priority(40)]

  // BYTESSLICE: the BYTES rows of the table (domains.md:2030-2216).
  rule hookSig("BYTES.empty")    => hsig(.List, "BYTES.Bytes")
  rule hookSig("BYTES.length")   => hsig(ListItem("BYTES.Bytes"), "INT.Int")
  rule hookSig("BYTES.concat")   => hsig(ListItem("BYTES.Bytes") ListItem("BYTES.Bytes"), "BYTES.Bytes")
  rule hookSig("BYTES.reverse")  => hsig(ListItem("BYTES.Bytes"), "BYTES.Bytes")
  rule hookSig("BYTES.substr")   => hsig(ListItem("BYTES.Bytes") ListItem("INT.Int") ListItem("INT.Int"), "BYTES.Bytes")
  rule hookSig("BYTES.get")      => hsig(ListItem("BYTES.Bytes") ListItem("INT.Int"), "INT.Int")
  rule hookSig("BYTES.update")   => hsig(ListItem("BYTES.Bytes") ListItem("INT.Int") ListItem("INT.Int"), "BYTES.Bytes")
  rule hookSig("BYTES.replaceAt") => hsig(ListItem("BYTES.Bytes") ListItem("INT.Int") ListItem("BYTES.Bytes"), "BYTES.Bytes")
  rule hookSig("BYTES.memset")   => hsig(ListItem("BYTES.Bytes") ListItem("INT.Int") ListItem("INT.Int") ListItem("INT.Int"), "BYTES.Bytes")
  rule hookSig("BYTES.padLeft")  => hsig(ListItem("BYTES.Bytes") ListItem("INT.Int") ListItem("INT.Int"), "BYTES.Bytes")
  rule hookSig("BYTES.padRight") => hsig(ListItem("BYTES.Bytes") ListItem("INT.Int") ListItem("INT.Int"), "BYTES.Bytes")
  rule hookSig("BYTES.bytes2string") => hsig(ListItem("BYTES.Bytes"), "STRING.String")
  rule hookSig("BYTES.string2bytes") => hsig(ListItem("STRING.String"), "BYTES.Bytes")
  rule hookSig("BYTES.bytes2hex") => hsig(ListItem("BYTES.Bytes"), "STRING.String")
  rule hookSig("BYTES.int2bytes") => hsig(ListItem("INT.Int") ListItem("INT.Int") ListItem("BYTES.Endianness"), "BYTES.Bytes")
  rule hookSig("BYTES.bytes2int") => hsig(ListItem("BYTES.Bytes") ListItem("BYTES.Endianness") ListItem("BYTES.Signedness"), "INT.Int")
  rule hookValue("BYTES.empty", .List) => hBytes(.Bytes)
  rule hookValue("BYTES.length", ListItem(hBytes(X))) => hInt(lengthBytes(X)::Int)
  rule hookValue("BYTES.concat", ListItem(hBytes(X)) ListItem(hBytes(Y))) => hBytes(X +Bytes Y)
  rule hookValue("BYTES.reverse", ListItem(hBytes(X))) => hBytes(reverseBytes(X))
  rule hookValue("BYTES.substr", L)    => h2Value(bSubstrDom(L), "BYTES.substr", L)
  rule hookValue("BYTES.get", L)       => h2Value(bGetDom(L), "BYTES.get", L)
  rule hookValue("BYTES.update", L)    => h2Value(bUpdateDom(L), "BYTES.update", L)
  rule hookValue("BYTES.replaceAt", L) => h2Value(replaceAtDom(L), "BYTES.replaceAt", L)
  rule hookValue("BYTES.memset", L)    => h2Value(memsetDom(L), "BYTES.memset", L)
  rule hookValue("BYTES.padLeft", L)   => h2Value(padDom(L), "BYTES.padLeft", L)
  rule hookValue("BYTES.padRight", L)  => h2Value(padDom(L), "BYTES.padRight", L)
  // kk:t461-bytes-string-char-map, settled latin1 (a8's re-read, 2026-11-30): a byte b is the
  // code point b. Bytes2String is then the host's at every Bytes, each byte at most 255; String2Bytes
  // the host's at a string each of whose code points is at most 255 (allBytes). Above 255 latin1
  // names no Bytes, and K's declaration is total: a point no sentence describes (hDeclSilent, BYTES1;
  // declSilentEv, section 9: the unnamed application where the object text writes the one-value
  // fact, else t468's rest).
  rule [t461-bytes2string-latin1]: hookValue("BYTES.bytes2string", ListItem(hBytes(B))) => hStr(Bytes2String(B))
  rule [t461-string2bytes-latin1]: hookValue("BYTES.string2bytes", ListItem(hStr(T))) => hBytes(String2Bytes(T))
    requires allBytes(T, 0)
  rule [t461-string2bytes-above-silent]: hookValue("BYTES.string2bytes", ListItem(hStr(T))) => hDeclSilent
    requires notBool allBytes(T, 0)
  // Bytes2Hex (kk:t477-bytes2hex-letter-case, settled; domains.md:2091, 2095), total: each byte in
  // order as two hexadecimal digits, the more significant first. At a Bytes none of whose bytes
  // writes a digit a to f (both digits of every byte 0 to 9, .Bytes included) that is the value,
  // the host's BYTES.bytes2hex (rule t477-bytes2hex-digits-host; N3S2, before which krust did not
  // evaluate the hook and kore.k answered its host ticket). At a Bytes holding such a digit no sentence names the
  // String (t477 (4): no sentence names the letter case), and K's declaration is total: a point no
  // sentence describes (hDeclSilent, BYTES1), decided before any host call. Where the object text
  // states the symbol's one-value fact (a written one-value axiom, or function{}() with total{}(),
  // kk:t465-total-with-function, rule [t465-bridge-attributes-signature]) it is one String no sentence
  // names (kk:t296-total-silent-hook (1), (3)), the unnamed application; where it does not, t468's
  // point, decided rest (declSilentEv, section 9; before BYTES1 a ticket, ticketStrUnnamed).
  rule [t477-bytes2hex-letter-unnamed]: hookValue("BYTES.bytes2hex", ListItem(hBytes(B))) => hDeclSilent
    requires hexLetter(B, 0)
  rule [t477-bytes2hex-digits-host]: hookValue("BYTES.bytes2hex", ListItem(hBytes(B))) => hStr(Bytes2Hex(B))
    requires notBool hexLetter(B, 0)
  // Some byte at index I or after writes a hexadecimal digit of 10 or more, a letter.
  rule hexLetter(B, I) => false requires I >=Int lengthBytes(B)
  rule hexLetter(B:Bytes, I) => (B[I] /Int 16 >=Int 10 orBool B[I] %Int 16 >=Int 10) orBool hexLetter(B, I +Int 1)
    requires 0 <=Int I andBool I <Int lengthBytes(B)
  rule hexLetter(_, I) => false requires I <Int 0
  // Int2Bytes (kk:t180-int2bytes-length, settled): at a length N >= 0 the N low-order bytes of I in
  // two's complement, least significant first under LE, most significant first under BE, the
  // host's int2bytes; at N < 0 no sentence names the Bytes and K's declaration is total, a point no
  // sentence describes (hDeclSilent, BYTES1; declSilentEv, section 9), tested before any call. At an
  // order whose id names no constant (hEnum(""): under t790's decided by-id a value
  // of the order's sort outside BYTES' constants, t495's foreign value) the value is t495's decided
  // described's, below (rule t495-int2bytes-described). At an order that names a constant of the other
  // sort (Signed or Unsigned at the order's place), the ticket.
  // The result has exactly N bytes even at I = 0 (c7782). Both treatments
  // of a foreign order below re-enter these rules and agree on the ticket.
  rule hookValue("BYTES.int2bytes", ListItem(hInt(N)) ListItem(hInt(I)) ListItem(hEnum(E))) => hBytes(Int2Bytes(N, I, endOf(E)))
    requires N >=Int 0 andBool isEndian(E) andBool N *Int 8 <=Int hostIntBits()
  // Past the host's allowance the point is still inside t180's domain (N >= 0, an order of BYTES'
  // constants), where the entry names the value: held as written (hPast, kore-hooks.k section 11;
  // a8's r16 ruling N3-debt), not built. Its length N is read without the bytes (pastLenBy, BYTES.length).
  rule [t180-int2bytes-past-held]: hookValue("BYTES.int2bytes", ListItem(hInt(N)) ListItem(hInt(_)) ListItem(hEnum(E))) => hPast
    requires N >=Int 0 andBool isEndian(E) andBool N *Int 8 >Int hostIntBits()
  rule [t180-int2bytes-negative-silent]: hookValue("BYTES.int2bytes", ListItem(hInt(N)) ListItem(hInt(_)) ListItem(hEnum(E))) => hDeclSilent
    requires N <Int 0 andBool isEndian(E)
  rule hookValue("BYTES.int2bytes", ListItem(hInt(_)) ListItem(hInt(_)) ListItem(hEnum(E))) => hTicket(ticketBytesEnum())
    requires notBool isEndian(E) andBool E =/=String ""
  // kk:t495-bytes-foreign-enum-value, decided described (registry bytes-conversion-added-enum-
  // constructor; t495 [default], (3) and (5)): K's either-or sentences are said of the conversions
  // (domains.md:2038-2040, 2049-2050, 2059-2072), so a conversion at a value of Endianness or
  // Signedness outside BYTES' constants treats it as one of the two the prose describes, the same
  // treatment at every conversion, the text not saying which. The application's value is then the
  // value of the conversion at one of the two constants in each interpretation: one value, which the
  // value at each constant states (t180, t445 and 2059-2063 at a constant, the rows above), so its
  // existence is K's text's and not a written one-value fact's. Where the conversion at the two
  // constants (at bytes2int, at each pair of constants for the foreign places) gives one value, that
  // is the value, in every interpretation (t495 (5)'s i2bNoLenBiased; a negative length's one Bytes no
  // sentence names likewise). Where they give different values, the value is one of them and no
  // sentence names which: the unnamed application itself (hUnnamed; ../SCHEMA.md 2.3's value the
  // text names none of), never one treatment's value. kore.k does not carry which treatment a foreign
  // value gets, so a second conversion at the same value is read as a separate unnamed value
  // (its argument the unnamed application: argTicket), a weaker end than the text's.
  // Alternatives: rest, t495-rest-taken (the one value unnamed at every argument, the two treatments
  // never compared); one treatment taken, t495-one-treatment-taken (the foreign value read as LE,
  // and as Signed, the consequence t495 [reading] described calls one interpretation's choice);
  // closed-sort, t495-closed-sort-taken (at enumArg, where the value hEnum("") is read: the
  // definition refused naming kk:t495-bytes-foreign-enum-value).
  rule [t495-int2bytes-described]: hookValue("BYTES.int2bytes", ListItem(hInt(N)) ListItem(hInt(I)) ListItem(hEnum(E)))
    => described2(hookValue("BYTES.int2bytes", ListItem(hInt(N)) ListItem(hInt(I)) ListItem(hEnum("littleEndianBytes"))),
                  hookValue("BYTES.int2bytes", ListItem(hInt(N)) ListItem(hInt(I)) ListItem(hEnum("bigEndianBytes"))))
    requires E ==String ""
  rule [t495-described-agree]: described2(V1:HVal, V2:HVal) => V1 requires V1 ==K V2
  rule [t495-described-part]: described2(V1:HVal, V2:HVal) => hUnnamed requires V1 =/=K V2
  // No rule here reads Int2Bytes without a length (id LblInt2BytesNoLen). It carries no hook
  // (kk:t790-hook-constant-recognition (10)), and a one-to-one renaming of a symbol no hook reads
  // leaves the theory unchanged (kk:t107-generated-names, kk:t756-symbol-label-names), so its id
  // states nothing, and K's length sentence for it (domains.md:2077-2079) is no sentence of the
  // written text. Its application is read as any hookless function's (section 7, uncovered).
  // DEEPREVIEW K145 removed N1E's name-keyed length bound.
  rule hookValue("BYTES.bytes2int", ListItem(hBytes(B)) ListItem(hEnum(E)) ListItem(hEnum(G))) => b2iVal(B, E, G)
  // An order or signedness argument whose two marks part, under t790's rest (reached only by the
  // mutant t790-rest-taken; the decided by-id, [t790-marks-by-id], names a constant there): no
  // constant is recognised, so the application has no stated value whatever the other arguments are
  // (a negative length, .Bytes, a constant of the other sort): hRest, the residual. An argument neither
  // of whose marks names a constant answers unsupported:bytes-enum first (argsOf, hargsNoDv).
  rule hookValue("BYTES.int2bytes", ListItem(hInt(_)) ListItem(hInt(_)) ListItem(hEnumParted)) => hRest
  rule hookValue("BYTES.bytes2int", ListItem(hBytes(_)) ListItem(hEnumParted) ListItem(_)) => hRest
  rule hookValue("BYTES.bytes2int", ListItem(hBytes(_)) ListItem(hEnum(_)) ListItem(hEnumParted)) => hRest
  rule b2iVal(_, E, G) => hTicket(ticketBytesEnum()) requires notBool (endOrForeign(E) andBool signOrForeign(G))
  // t495's described at bytes2int (rule t495-int2bytes-described's argument): an order, a signedness
  // or both whose id names no constant, each read at both of its place's constants. Under
  // endOrForeign and signOrForeign, "not both a constant" (notBool b2iConsts) is "E or G is \"\"";
  // the constant rules below require b2iConsts, so the two guards are complementary as written.
  rule [t495-bytes2int-described]: b2iVal(B, E, G) => b2iDesc(B, E, G)
    requires endOrForeign(E) andBool signOrForeign(G) andBool notBool b2iConsts(E, G)
  rule endOrForeign(E) => isEndian(E) orBool E ==String ""
  rule signOrForeign(G) => isSign(G) orBool G ==String ""
  rule b2iConsts(E, G) => isEndian(E) andBool isSign(G)
  rule b2iDesc(B, E, G) => described2(b2iDesc(B, "littleEndianBytes", G), b2iDesc(B, "bigEndianBytes", G)) requires E ==String ""
  rule b2iDesc(B, E, G) => described2(b2iDesc(B, E, "signedBytes"), b2iDesc(B, E, "unsignedBytes")) requires E =/=String "" andBool G ==String ""
  rule b2iDesc(B, E, G) => b2iVal(B, E, G) requires E =/=String "" andBool G =/=String ""
  // kk:t445-bytes2int-empty, decided default zero (kcore/open-points.toml bytes-to-int-empty;
  // native/DEFAULTS.toml): Bytes2Int(.Bytes, E, S) = 0 at every order and signedness, never the
  // host's answer there.
  rule [t445-bytes2int-zero]: b2iVal(B, E, G) => hInt(0) requires lengthBytes(B) ==Int 0 andBool b2iConsts(E, G)
  rule b2iVal(B, E, G) => hInt(Bytes2Int(B, endOf(E), signOf(G)))
    requires lengthBytes(B) >Int 0 andBool b2iConsts(E, G)
  // K's constructors of the two sorts (domains.md:2044, 2054), by the keyword the id names
  // (kk:t790-hook-constant-recognition, constMark); each applied only behind isEndian or isSign. The
  // identification of LE, BE, Signed and Unsigned (G16) is t790's point, decided by-id
  // ([t790-marks-by-id]); a value whose id names none of them is t495's and t357's, read at both
  // constants of its place by t495's decided described (described2, b2iDesc).
  rule endOf(E) => LE requires E ==String "littleEndianBytes"
  rule endOf(E) => BE requires E ==String "bigEndianBytes"
  rule signOf(G) => Signed requires G ==String "signedBytes"
  rule signOf(G) => Unsigned requires G ==String "unsignedBytes"

  // The domains (t177: a valid index of a Bytes of length L is 0 <= i < L).
  rule bSubstrDom(ListItem(hBytes(S)) ListItem(hInt(B)) ListItem(hInt(E))) => h2In
    requires 0 <=Int B andBool B <=Int E andBool E <=Int lengthBytes(S)
  // H2NONE2: each no value below that the text states (substrBytes's #Bottom at an invalid range,
  // 2136-2139; the #False of getByte and updateByte at an invalid index or a value off 0..255,
  // 2103-2105 and 2115; kk:t177-bytes-valid-index, settled) is h2NoneStated, read against a written
  // one-value sentence of the symbol by hookNoValueIn (rule t836-hook-no-value-no-model, section 9).
  // Alternatives: t177-substr-stated-unread, t177-get-stated-unread, t177-update-stated-unread (the
  // unsorted h2None, empty whatever the text writes of the symbol's one value).
  rule [t177-substr-stated-no-value]: bSubstrDom(ListItem(hBytes(S)) ListItem(hInt(B)) ListItem(hInt(E))) => h2NoneStated
    requires B <Int 0 orBool E <Int B orBool lengthBytes(S) <Int E
  // BYTESOWISE (a8 Q72 (a), 2026-12-04): the value of each of the six predicates at a list of another
  // shape than its rules match, so that each total predicate has a written equation at every list.
  // - The rules at the signature's shape (hookSig's sorts in order, each BYTES.Bytes item hBytes and
  //   each INT.Int item hInt) are exhaustive there, so each [owise] answers other shapes alone.
  // - The value: no domain of the hook applies at such a list, and the text states no value and no
  //   absence of the hook there, so nothing is claimed: h2Open(ticketUnbuilt()), as bIntDom's filler
  //   answers. Its HVal, hTicket(ticketUnbuilt()), is encoded as hNone's is (encodeH: both
  //   evStop(unsupported(ticketUnbuilt()))), which is what the INT and STRING predicates' owise h2In
  //   reaches through h2Value's owise at such a list. h2In itself is not taken here: it states the point
  //   inside the domain, and here it would not even fall to h2Value's owise uniformly (BYTES.memset's
  //   h2In row reads any list; on the MInt route bMIntAt sends h2In to the host's bMIntCall at a list
  //   no predicate took). h2None, h2NoneStated and h2NoneDecided are not taken either: each states that
  //   the application denotes nothing, which no sentence of the text states at such a list (H2NONE2).
  // - Reach: hookValue's BYTES rows are applied at a passing signature alone (h1Sym's sigPasses: the
  //   arity and sorts of hookSig's), each argument read by argsOf, a \dv at a hooked sort as that
  //   sort's literal (litOf by domainSort): hBytes at BYTES.Bytes, hInt at INT.Int. bIntDom (the MInt
  //   variants, through bMInt) passes mintInts of a list that passed msig: each MInt item an hInt, so
  //   the Int variant's shape. Until N3S3 one reading put another value in such a list: argOf's
  //   constant rule (kk:t790-hook-constant-recognition, enumArg) read a nullary application whose
  //   symbol'Kywd' or id names an Endianness or Signedness constant as that constant at any sort, and
  //   native/controls/c4900-covctrl-bytesowise-get-enum-index reached bGetDom's [owise] so (COVCTRL).
  //   Since N3S3 the constant is read so only at a declared sort that is no domain's (rule
  //   t790-declared-sort), which no place of these hooks is, so no text reaches any of the six
  //   [owise] rules; each stays so that the predicate is total. Mutant bytesowise-get-owise-dropped
  //   is retired as unreachable (MUTATIONS.toml), and no mutant is written for the other five.
  // bSubstrDom: its two rules above, at (hBytes, hInt, hInt), partition B, E and S's length.
  rule bSubstrDom(_) => h2Open(ticketUnbuilt()) [owise]
  rule bGetDom(ListItem(hBytes(S)) ListItem(hInt(I))) => h2In requires 0 <=Int I andBool I <Int lengthBytes(S)
  rule [t177-get-stated-no-value]: bGetDom(ListItem(hBytes(S)) ListItem(hInt(I))) => h2NoneStated requires I <Int 0 orBool I >=Int lengthBytes(S)
  // bGetDom: its two rules, at (hBytes, hInt), partition I; another shape is BYTESOWISE's (above).
  rule bGetDom(_) => h2Open(ticketUnbuilt()) [owise]
  // BYTES.get at the empty Bytes and an index that is no literal (k-rust-a8's ruling of 2026-12-10 on
  // c4900, lane N3S3, extending KDHOURS2's reading of an unnamed argument): K's text states get's
  // absence at every index of a Bytes of length 0 (kk:t177-bytes-valid-index: no integer is a valid
  // index there), so the application at that Bytes is empty at every element of the index's carrier,
  // and an application at a set of arguments is the union of its values at their elements: empty,
  // whatever the index denotes, one integer no sentence names, several, or none. So the no value the
  // text states (hNoValueStated, as rule t177-get-stated-no-value gives it at a literal index, read
  // against a written one-value sentence of get by hookNoValueIn) holds at any index, named or not.
  // Read where the arguments are not all literals (hargsNoDv, hargsUnnamed where the index is an
  // H1 hook's unnamed value, or hargsHeld where it is a \dv at Int that is no Int literal, kept by
  // [t405-no-literal-held]: it denotes some set of integers no sentence names, and the union over that
  // set is empty as at any other; HOOKS4, Astra's R4SB-5, control c7715) and the first is the empty
  // Bytes literal; a Bytes argument that is no literal, or of another length, keeps its answer.
  // Alternative: mutation t177-get-empty-any-index-unread.
  rule [t177-get-empty-any-index]: getArgs(H, At, Sy, `kore'Patterns`(B:KorePattern, `kore'Patterns`(_:KorePattern, .KorePatterns)), A) => hargsGetEmpty
    requires H ==String "BYTES.get" andBool (A ==K hargsNoDv orBool A ==K hargsUnnamed orBool A ==K hargsHeld)
     andBool argsOf(At, Sy, `kore'Patterns`(B, .KorePatterns)) ==K hargs(ListItem(hBytes(.Bytes)))
  // t173 (3) excludes radices outside 2..36 and t466 (8) excludes
  // the empty numeral at all others. Their union over any radix pattern
  // is empty. As for get, only hookBy at the library signature uses this.
  rule getArgs("STRING.string2base", At, Sy, `kore'Patterns`(B:KorePattern, `kore'Patterns`(_:KorePattern, .KorePatterns)), A) => hargsGetEmpty
    requires (A ==K hargsNoDv orBool A ==K hargsUnnamed orBool A ==K hargsHeld)
     andBool argsOf(At, Sy, `kore'Patterns`(B, .KorePatterns)) ==K hargs(ListItem(hStr("")))
  rule getArgs(_, _, _, _, A) => A [owise]
  rule hookBy(true, _, R:KoreSort, hargsGetEmpty) => encodeH(R, hNoValueStated)
  rule bUpdateDom(ListItem(hBytes(S)) ListItem(hInt(I)) ListItem(hInt(V))) => h2In
    requires 0 <=Int I andBool I <Int lengthBytes(S) andBool 0 <=Int V andBool V <=Int 255
  rule [t177-update-stated-no-value]: bUpdateDom(ListItem(hBytes(S)) ListItem(hInt(I)) ListItem(hInt(V))) => h2NoneStated
    requires I <Int 0 orBool I >=Int lengthBytes(S) orBool V <Int 0 orBool V >Int 255
  // bUpdateDom: its two rules, at (hBytes, hInt, hInt), partition I and V; another shape is
  // BYTESOWISE's (above).
  rule bUpdateDom(_) => h2Open(ticketUnbuilt()) [owise]
  rule replaceAtDom(ListItem(hBytes(D)) ListItem(hInt(I)) ListItem(hBytes(S))) => replAtDom(lengthBytes(D)::Int, I, lengthBytes(S)::Int, D, S)
  // replaceAtDom: its one rule takes every (hBytes, hInt, hBytes) to replAtDom; another shape is
  // BYTESOWISE's (above).
  rule replaceAtDom(_) => h2Open(ticketUnbuilt()) [owise]
  // replaceAt(dest, I, src), N the length of src, L of dest (2143-2149): the run inside dest, its
  // end I + N a valid index, is the description's value, the host's replaceAt; past the end, with
  // N >= 1, no value.
  rule replAtDom(L, I, N, _, _) => h2In requires 0 <=Int I andBool I +Int N <Int L
  // kk:t178-replaceat-end-bound, decided default description (replaceat-end-bound): at I + N = L
  // the value the description names, dest's first I bytes then src: the host's substr at
  // 0 <= 0 <= I <= L and its concat, never the host's replaceAt there.
  rule [t178-replaceat-end-bound]: replAtDom(L, I, N, D, S) => h2Bytes(substrBytes(D, 0, I) +Bytes S)
    requires 0 <=Int I andBool I +Int N ==Int L
  // Past the end, I + N > L, written as neither below L nor at it: the run inside dest's guard and
  // t178's then meet this one at a complementary literal each. The #False sentence (2146-2147) states
  // the absence (kk:t177-bytes-valid-index, kk:t449-memset-end-bound, settled): h2NoneStated
  // (H2NONE2; alternative t177-replaceat-past-end-stated-unread, the unsorted h2None).
  rule [t177-replaceat-past-end-stated-no-value]: replAtDom(L, I, N, _, _) => h2NoneStated
    requires 0 <=Int I andBool notBool I +Int N <Int L andBool notBool I +Int N ==Int L andBool N >Int 0
  // kk:t448-replaceat-empty-off-range, decided default description (replaceat-empty-off-range): an
  // empty src at I < 0 or I > L. The value is dest with the N bytes starting at I replaced by src's
  // (2143-2144), and the #False sentence (2146-2147) is about those replaced positions, as
  // [t178-replaceat-end-bound] reads it. At N = 0 there is no replaced position, so none lies
  // outside dest and nothing is replaced: the value is dest at every I, replacing nothing
  // (h2Bytes(D), D itself; no host call). Alternatives: letter, t448-letter-taken (no value);
  // rest, t448-rest-taken (a residual of unknown definedness).
  rule [t448-replaceat-empty-description]: replAtDom(L, I, N, D, _) => h2Bytes(D) requires N ==Int 0 andBool (I <Int 0 orBool I >Int L)
  // kk:t447-replaceat-memset-negative-start, decided default no-value (bytes-negative-start): I < 0
  // whose end I + N is a valid index. A registry row's decided no value: h2NoneDecided (H2NONE2; the
  // default end's no model where something states the symbol's one value, REACH, hookNoValueDecBy;
  // alternative t447-decided-no-value-unsorted-taken).
  rule [t447-replaceat-negative-start]: replAtDom(L, I, N, _, _) => h2NoneDecided
    requires I <Int 0 andBool N >Int 0 andBool 0 <=Int I +Int N andBool I +Int N <Int L
  // I < 0 whose end I + N is no valid index: the #False sentence (2146-2147) states the absence
  // (kk:t177-bytes-valid-index, settled): h2NoneStated (H2NONE2; alternative
  // t177-replaceat-negative-end-stated-unread).
  rule [t177-replaceat-negative-end-stated-no-value]: replAtDom(L, I, N, _, _) => h2NoneStated
    requires I <Int 0 andBool N >Int 0 andBool (I +Int N <Int 0 orBool I +Int N >=Int L)
  rule memsetDom(ListItem(hBytes(D)) ListItem(hInt(I)) ListItem(hInt(C)) ListItem(hInt(V))) => msDom(lengthBytes(D)::Int, I, C, V)
  // memsetDom: its one rule takes every (hBytes, hInt, hInt, hInt) to msDom; another shape is
  // BYTESOWISE's (above). h2In is not taken here: BYTES.memset's h2In row reads (hBytes, hInt, hInt,
  // hInt) alone, msDom's one shape.
  rule memsetDom(_) => h2Open(ticketUnbuilt()) [owise]
  // memset(dest, I, count, v) (2158-2164): count bytes of Int2Bytes(1, v, _) from I. A run inside
  // dest at v in -128..127 is the description's value, its end at L included (kk:t449-memset-end-bound,
  // settled): dest's bytes before I, count copies of v's low-order byte, and dest's bytes from
  // I + count, composed of the host's substr, padRight and concat (rule t449-memset-run-host; the
  // host's BYTES.memset is not called; NUMERIC2, B3STR-J-02; before N3S2 kore.k answered
  // unsupported:bytes-host-unevaluated-memset).
  rule msDom(L, I, C, V) => h2In requires C >Int 0 andBool 0 <=Int I andBool I +Int C <=Int L andBool msByte(V)
  // kk:t450-memset-value-range, decided default letter (memset-value-range): v outside -128..127 at
  // a run the description names has no value. Each memset no value below is a registry row's decided
  // no value (t450, t447, t179, t478, t460; none settled): h2NoneDecided, the default end's no model
  // where something states the symbol's one value (REACH, hookNoValueDecBy, section 9; H2NONE2).
  // Alternatives: t450-decided-no-value-unsorted-taken and its like at t447,
  // t179, t478 and t460 (the unsorted h2None, empty against a written one value).
  rule [t450-memset-value-letter]: msDom(L, I, C, V) => h2NoneDecided
    requires C >Int 0 andBool 0 <=Int I andBool I +Int C <=Int L andBool notBool msByte(V)
  // t447, decided default no-value: I < 0 whose end I + C is a valid index.
  rule [t447-memset-negative-start]: msDom(L, I, C, _) => h2NoneDecided
    requires C >Int 0 andBool I <Int 0 andBool 0 <=Int I +Int C andBool I +Int C <Int L
  // kk:t179-memset-bounds, decided default no-value (memset-bounds): a run that leaves dest.
  rule [t179-memset-bounds]: msDom(L, I, C, _) => h2NoneDecided
    requires C >Int 0 andBool (I +Int C >Int L orBool (I <Int 0 andBool (I +Int C <Int 0 orBool I +Int C >=Int L)))
  // The empty run. Inside dest at v in range it is dest under every reading
  // (kk:t478-memset-empty-in-range (2)), kore.k's own rule, its value dest as it is.
  rule msDom(L, I, C, V) => h2Dest requires C ==Int 0 andBool 0 <=Int I andBool I <Int L andBool msByte(V)
  // kk:t478-memset-empty-in-range, decided default letter (memset-empty-value-range): inside dest at
  // v outside -128..127 the range sentence, read by its letter, leaves no value.
  rule [t478-memset-empty-value-letter]: msDom(L, I, C, V) => h2NoneDecided
    requires C ==Int 0 andBool 0 <=Int I andBool I <Int L andBool notBool msByte(V)
  // kk:t459-memset-empty-off-range, decided description (memset-empty-off-range; a8's ruling on
  // KCore's rel51, 2026-11-29), at v in range (the entry's scope): memsetBytes replaces the count
  // bytes starting at index (2158-2160), and at count 0 no byte is replaced and none is written, so
  // the value is dest at every index, dest as it is (h2Dest, the host not asked): at I = L
  // ([t459-memset-empty-end-description]) and at I < 0 or I > L
  // ([t459-memset-empty-off-description]), one rule per site, apart by I ==Int L and its negation.
  // The alternatives, taken (MUTATIONS.toml): t459-no-value-taken-end and t459-no-value-taken-off
  // (no value at the site, the policy valid-end-else-none this replaces took it off the range),
  // t459-rest-taken (the residual at both).
  rule [t459-memset-empty-end-description]: msDom(L, I, C, V) => h2Dest
    requires C ==Int 0 andBool I ==Int L andBool msByte(V)
  rule [t459-memset-empty-off-description]: msDom(L, I, C, V) => h2Dest
    requires C ==Int 0 andBool notBool I ==Int L andBool (I <Int 0 orBool I >Int L) andBool msByte(V)
  // Off dest (I < 0 or I >= L) with v outside -128..127: t459's and t450's questions together, which
  // no entry rules (HOOK-PLAN.md 6.2 (b), gap G10; t459 (6) and t478 (5) each leave it): the ticket.
  rule msDom(L, I, C, V) => h2Open(ticketMemsetEmptyOff())
    requires C ==Int 0 andBool (I <Int 0 orBool I >=Int L) andBool notBool msByte(V)
  // kk:t460-memset-negative-count, decided default no-value (memset-negative-count): at every index and v.
  rule [t460-memset-negative-count]: msDom(_, _, C, _) => h2NoneDecided requires C <Int 0
  rule msByte(V) => -128 <=Int V andBool V <=Int 127
  // padLeft and padRight (2172-2177): no value at a negative length or a value off 0..255 (the
  // #False sentence, kk:t181-pad-at-least's settled part). Elsewhere how many bytes are added is
  // t181's point, decided default fewest (bytes-pad-added-length): the fewest that reach the length,
  // none where the input already has it, a result of max(length, the input's length) bytes, the
  // host's padLeftBytes and padRightBytes (h2Value, below). The #False is the text's statement
  // (t181 (1), settled there): h2NoneStated (H2NONE2; alternative t181-pad-stated-unread).
  rule [t181-pad-stated-no-value]: padDom(ListItem(hBytes(_)) ListItem(hInt(N)) ListItem(hInt(V))) => h2NoneStated
    requires N <Int 0 orBool V <Int 0 orBool V >Int 255
  // padDom, for padLeft and padRight alike (one signature): its two rules, at (hBytes, hInt, hInt),
  // partition N and V; another shape is BYTESOWISE's (above). The host's work allowance (HOOKS4,
  // OBLIGATIONS T2, control c7719) is decided in padSize (below) before any host call, and only where
  // the result grows (HOOKS5, c7824). Both MInt pads reach this test through bIntDom before bMIntCall
  // (HOSTSIZE2, c7781).
  rule [t181-pad-fewest]: padDom(ListItem(hBytes(B)) ListItem(hInt(N)) ListItem(hInt(V))) => padSize(B, N)
    requires N >=Int 0 andBool V >=Int 0 andBool V <=Int 255
  rule padDom(_) => h2Open(ticketUnbuilt()) [owise]
  // Under fewest the input is already the result when it has at least N bytes (c7824).
  // Only growth builds a new string of N bytes and needs the work allowance (c7719).
  rule padSize(B, N) => h2Bytes(B) requires N <=Int lengthBytes(B)
  // Past the allowance padDom has already put the point inside t181's domain, where fewest names the
  // result: held as written (h2Past, section 11 of kore-hooks.k), not built.
  rule padSize(_, N) => #if N *Int 8 <=Int hostIntBits() #then h2In #else h2Past #fi [owise]

  // The values inside the domains: the host's hook at h2In alone. memset's value there is the
  // description's (2158-2164): dest with the count bytes from the index each Int2Bytes(1, v, _), the
  // one byte whose two's-complement value is v, that is the byte v modulo 256. msDom gives h2In only
  // at count >= 1, 0 <= index and index + count <= length (the run inside dest, its end at the length
  // included, t449), and v in -128..127. There dest is its first index bytes, then the run, then its
  // bytes from index + count to its length, each part a substr inside 0 <= start <= end <= length
  // (2136-2139), and the run is count bytes of v modulo 256, padRight of .Bytes to count, the fewest
  // bytes that reach the length (t181's decided fewest; the value is in 0..255): the host's substr,
  // padRight and concat, each inside its own domain, compose it (rule t449-memset-run-host; N3S2).
  // The host's BYTES.memset gives the same Bytes there (krust evaluates it since 17286806a7), and is
  // not called, so that a reading which reaches this row at a v outside -128..127
  // (t450-description-taken) gets the description's byte, v modulo 256, rather than a host refusal.
  rule h2Value(h2In, "BYTES.substr", ListItem(hBytes(S)) ListItem(hInt(B)) ListItem(hInt(E))) => hBytes(substrBytes(S, B:Int, E:Int))
  rule h2Value(h2In, "BYTES.get", ListItem(hBytes(S:Bytes)) ListItem(hInt(I))) => hInt(S[I:Int])
  rule h2Value(h2In, "BYTES.update", ListItem(hBytes(S:Bytes)) ListItem(hInt(I)) ListItem(hInt(V))) => hBytes(S[I:Int <- V:Int])
  rule h2Value(h2In, "BYTES.replaceAt", ListItem(hBytes(D)) ListItem(hInt(I)) ListItem(hBytes(S))) => hBytes(replaceAtBytes(D, I:Int, S))
  rule [t449-memset-run-host]: h2Value(h2In, "BYTES.memset", ListItem(hBytes(D)) ListItem(hInt(I)) ListItem(hInt(C)) ListItem(hInt(V)))
    => hBytes(substrBytes(D, 0, I:Int) +Bytes padRightBytes(.Bytes, C:Int, V:Int modInt 256) +Bytes substrBytes(D, I:Int +Int C:Int, lengthBytes(D)))
  rule h2Value(h2In, "BYTES.padLeft", ListItem(hBytes(B)) ListItem(hInt(N)) ListItem(hInt(V))) => hBytes(padLeftBytes(B, N:Int, V:Int))
  rule h2Value(h2In, "BYTES.padRight", ListItem(hBytes(B)) ListItem(hInt(N)) ListItem(hInt(V))) => hBytes(padRightBytes(B, N:Int, V:Int))

  // KDBYTES5: the MInt variants (domains.md:2101-2186), {Width} over MInt{Width}, read at an
  // instance (t454): each place the library writes MInt{Width} a sort hooked MINT.MInt, all one sort
  // (msig). Each is "a variant of" its Int operation (2178), taking the same arguments in another
  // sort (kk:t538-bytes-mint-signedness (3)); the remark that only widths 64 and 256 are supported
  // states no value and no absence (t538 (1)), so the reading holds at every width. Two MInt
  // arguments of different widths (their literals' suffixes) at one sort, which t427 (4) leaves
  // unruled, answer ticketMIntWidth.
  // Each MInt argument is read as one integer (mintArg, t538's decided default), and the Int
  // variant's points apply at it unchanged (t538 (3): t177, t520, t178, t181 and the memset-free
  // rest of BYTESSLICE's guards, each decided as at the Int arguments). Inside the Int variant's
  // domain (h2In) the value is the host's MInt hook at the MInt arguments (bMIntCall, below), never
  // the Int hook's value at the integer read; krust evaluates the six since e1's
  // krust-bytes-mint-hooks (main 7170951b0a), which retired their host tickets (KDMINTHOOKS).
  rule hookSig("BYTES.getMInt")       => msig(ListItem("BYTES.Bytes") ListItem("MINT.MInt"), "MINT.MInt")
  rule hookSig("BYTES.updateMInt")    => msig(ListItem("BYTES.Bytes") ListItem("MINT.MInt") ListItem("MINT.MInt"), "BYTES.Bytes")
  rule hookSig("BYTES.substrMInt")    => msig(ListItem("BYTES.Bytes") ListItem("MINT.MInt") ListItem("MINT.MInt"), "BYTES.Bytes")
  rule hookSig("BYTES.replaceAtMInt") => msig(ListItem("BYTES.Bytes") ListItem("MINT.MInt") ListItem("BYTES.Bytes"), "BYTES.Bytes")
  rule hookSig("BYTES.padLeftMInt")   => msig(ListItem("BYTES.Bytes") ListItem("MINT.MInt") ListItem("MINT.MInt"), "BYTES.Bytes")
  rule hookSig("BYTES.padRightMInt")  => msig(ListItem("BYTES.Bytes") ListItem("MINT.MInt") ListItem("MINT.MInt"), "BYTES.Bytes")
  rule hookValue("BYTES.getMInt", L)       => bMInt("BYTES.getMInt", L)
  rule hookValue("BYTES.updateMInt", L)    => bMInt("BYTES.updateMInt", L)
  rule hookValue("BYTES.substrMInt", L)    => bMInt("BYTES.substrMInt", L)
  rule hookValue("BYTES.replaceAtMInt", L) => bMInt("BYTES.replaceAtMInt", L)
  rule hookValue("BYTES.padLeftMInt", L)   => bMInt("BYTES.padLeftMInt", L)
  rule hookValue("BYTES.padRightMInt", L)  => bMInt("BYTES.padRightMInt", L)
  rule bMInt(_, L) => hTicket(ticketMIntWidth()) requires size(mintWidths(L)) >Int 1
  rule bMInt(H, L) => bMIntAt(H, bIntDom(bIntOf(H), mintInts(L)), L) requires size(mintWidths(L)) <=Int 1
  rule bMIntAt(H, h2In, L) => bMIntCall(H, L)
  // H2DOM (k-rust-a8, 2026-12-04, ruling 3): an h2From answer is ticketed here, never passed to
  // h2Value. h2Value reads h2From(J, D) as D at the list with its third item replaced by hInt(J), so
  // at D = h2In (or another h2From around it) it would apply an Int variant's host operation at a
  // list no predicate took, which may lie off that operation's domain. h2From states an index that
  // moves (STRING.find's t184), which no BYTES MInt variant has: bIntDom answers bGetDom, bUpdateDom,
  // bSubstrDom, replaceAtDom, padDom or h2Open, and none of those (nor their helpers) builds h2From.
  // So no program reaches this rule, and it carries no mutant; it keeps bMIntAt from re-entering an
  // h2In row by construction rather than by that caller's argument. The ticket is the unbuilt case's
  // (unsupported:unbuilt), as at mintIn.
  rule bMIntAt(_, h2From(_, _), _) => hTicket(ticketUnbuilt())
  rule bMIntAt(H, D, L) => h2Value(D, bIntOf(H), mintInts(L)) [owise]
  rule mintWidths(.List) => .Set
  rule mintWidths(ListItem(hMInt(N, _)) L) => SetItem(N) |Set mintWidths(L)
  rule mintWidths(ListItem(_) L) => mintWidths(L) [owise]
  rule mintInts(.List) => .List
  rule mintInts(ListItem(hMInt(N, U)) L) => ListItem(hInt(mintArg(N, U))) mintInts(L)
  rule mintInts(ListItem(V) L) => ListItem(V) mintInts(L) [owise]
  // kk:t538-bytes-mint-signedness, decided default unsigned (bytes-mint-argument-signedness): each
  // MInt argument of the six is its unsigned value, MInt2Unsigned's (domains.md:2911-2915), which is
  // the held reading U itself (MINTSLICE's bridge). So a top-bit-1 index, bound, length or byte
  // value is a non-negative integer of 2^(N-1) or more, and the Int variant's points meet it there.
  rule [t538-bytes-mint-unsigned]: mintArg(_, U) => U
  rule bIntOf("BYTES.getMInt")       => "BYTES.get"
  rule bIntOf("BYTES.updateMInt")    => "BYTES.update"
  rule bIntOf("BYTES.substrMInt")    => "BYTES.substr"
  rule bIntOf("BYTES.replaceAtMInt") => "BYTES.replaceAt"
  rule bIntOf("BYTES.padLeftMInt")   => "BYTES.padLeft"
  rule bIntOf("BYTES.padRightMInt")  => "BYTES.padRight"
  rule bIntOf(_) => "" [owise]
  rule bIntDom("BYTES.get", L)       => bGetDom(L)
  rule bIntDom("BYTES.update", L)    => bUpdateDom(L)
  rule bIntDom("BYTES.substr", L)    => bSubstrDom(L)
  rule bIntDom("BYTES.replaceAt", L) => replaceAtDom(L)
  rule bIntDom("BYTES.padLeft", L)   => padDom(L)
  rule bIntDom("BYTES.padRight", L)  => padDom(L)
  // bIntOf maps only the six hooks above, so no run reaches this rule: filler for totality, and no
  // statement of the text, so the unbuilt ticket (hNone's, section 11), never a no value (H2NONE2).
  rule bIntDom(_, _) => h2Open(ticketUnbuilt()) [owise]
  // The host calls (KDMINTHOOKS), inside the Int variant's domain at the integers read: the host's
  // MInt hook at the held arguments, each MInt made a host MInt at its width by MINTSLICE's bridge
  // (Int2MInt(U) at a width kore.k writes as a sort, kept where MInt2Unsigned of it is U), its
  // result read back at once (getMInt's MInt by MInt2Unsigned into hMInt; a Bytes as it is). The
  // host reads each MInt argument as its unsigned value (t538's decided default, the reading
  // kore.k's guards were judged at), so the call and the guards read one integer. At a width
  // kore.k does not write as a sort, ticketMIntHostWidth.
  // The argument lists are written in prefix form, `_List_`(..), the term the juxtaposition
  // ListItem(..) ListItem(..) .. denotes, nested to the left: juxtaposition has more than one parse,
  // and with the parametric MInt productions of these rules the no-Z3 frontend does not choose (NOZ3).
  // For the same reason each call of a BYTES hook is written in prefix form by its MInt variant's own
  // label, the label domains.md's {Width} production (BYTES.getMInt, .updateMInt, .substrMInt,
  // .replaceAtMInt, .padLeftMInt, .padRightMInt) is given: the Int variant shares its concrete syntax,
  // so the mixfix call names two productions, while the label names one.
  rule bMIntCall("BYTES.getMInt", `_List_`(ListItem(hBytes(B)), ListItem(hMInt(8, I)))) => getMIntByte8(MInt2Unsigned(`_[_]_BYTES-HOOKED_MInt_Bytes_MInt`(B, mi8(I))))
    requires MInt2Unsigned(mi8(I)) ==Int I
  // getMInt's result names a machine integer by the byte's value v, 0..255 (kk:t538-bytes-mint-signedness
  // (3)), the step (9) analyses for lengthMInt's: where v < 2^(W-1) one machine integer of W bits has
  // unsigned and signed value v, under every reading; where 2^(W-1) <= v < 2^W it is the unsigned value
  // of one and the signed value of none (a8's ruling Q54, r16: the signed reading reaches getMInt's
  // result). So at W = 8 the bytes 128..255 are t538's point, decided unsigned
  // (bytes-mint-argument-signedness): the machine integer whose unsigned value is v (rule
  // t538-bytes-mint-unsigned-get). At W = 64 and 256 every byte is below 2^(W-1). Under signed, getMInt
  // (function, not total) has no named value there and the text states neither a value nor its
  // absence, which the mutant t538-signed-taken-get reads as the declaration's silent value.
  rule getMIntByte8(V) => hMInt(8, V) requires V <Int 128
  rule [t538-bytes-mint-unsigned-get]: getMIntByte8(V) => hMInt(8, V) requires V >=Int 128
  rule bMIntCall("BYTES.getMInt", `_List_`(ListItem(hBytes(B)), ListItem(hMInt(64, I)))) => hMInt(64, MInt2Unsigned(`_[_]_BYTES-HOOKED_MInt_Bytes_MInt`(B, mi64(I))))
    requires MInt2Unsigned(mi64(I)) ==Int I
  rule bMIntCall("BYTES.getMInt", `_List_`(ListItem(hBytes(B)), ListItem(hMInt(256, I)))) => hMInt(256, MInt2Unsigned(`_[_]_BYTES-HOOKED_MInt_Bytes_MInt`(B, mi256(I))))
    requires MInt2Unsigned(mi256(I)) ==Int I
  rule bMIntCall("BYTES.updateMInt", `_List_`(`_List_`(ListItem(hBytes(B)), ListItem(hMInt(8, I))), ListItem(hMInt(8, V)))) => hBytes(`_[_<-_]_BYTES-HOOKED_Bytes_Bytes_MInt_MInt`(B, mi8(I), mi8(V)))
    requires MInt2Unsigned(mi8(I)) ==Int I andBool MInt2Unsigned(mi8(V)) ==Int V
  rule bMIntCall("BYTES.updateMInt", `_List_`(`_List_`(ListItem(hBytes(B)), ListItem(hMInt(64, I))), ListItem(hMInt(64, V)))) => hBytes(`_[_<-_]_BYTES-HOOKED_Bytes_Bytes_MInt_MInt`(B, mi64(I), mi64(V)))
    requires MInt2Unsigned(mi64(I)) ==Int I andBool MInt2Unsigned(mi64(V)) ==Int V
  rule bMIntCall("BYTES.updateMInt", `_List_`(`_List_`(ListItem(hBytes(B)), ListItem(hMInt(256, I))), ListItem(hMInt(256, V)))) => hBytes(`_[_<-_]_BYTES-HOOKED_Bytes_Bytes_MInt_MInt`(B, mi256(I), mi256(V)))
    requires MInt2Unsigned(mi256(I)) ==Int I andBool MInt2Unsigned(mi256(V)) ==Int V
  rule bMIntCall("BYTES.substrMInt", `_List_`(`_List_`(ListItem(hBytes(B)), ListItem(hMInt(8, X))), ListItem(hMInt(8, Y)))) => hBytes(`substrBytes(_,_,_)_BYTES-HOOKED_Bytes_Bytes_MInt_MInt`(B, mi8(X), mi8(Y)))
    requires MInt2Unsigned(mi8(X)) ==Int X andBool MInt2Unsigned(mi8(Y)) ==Int Y
  rule bMIntCall("BYTES.substrMInt", `_List_`(`_List_`(ListItem(hBytes(B)), ListItem(hMInt(64, X))), ListItem(hMInt(64, Y)))) => hBytes(`substrBytes(_,_,_)_BYTES-HOOKED_Bytes_Bytes_MInt_MInt`(B, mi64(X), mi64(Y)))
    requires MInt2Unsigned(mi64(X)) ==Int X andBool MInt2Unsigned(mi64(Y)) ==Int Y
  rule bMIntCall("BYTES.substrMInt", `_List_`(`_List_`(ListItem(hBytes(B)), ListItem(hMInt(256, X))), ListItem(hMInt(256, Y)))) => hBytes(`substrBytes(_,_,_)_BYTES-HOOKED_Bytes_Bytes_MInt_MInt`(B, mi256(X), mi256(Y)))
    requires MInt2Unsigned(mi256(X)) ==Int X andBool MInt2Unsigned(mi256(Y)) ==Int Y
  rule bMIntCall("BYTES.replaceAtMInt", `_List_`(`_List_`(ListItem(hBytes(D)), ListItem(hMInt(8, I))), ListItem(hBytes(S)))) => hBytes(`replaceAtBytes(_,_,_)_BYTES-HOOKED_Bytes_Bytes_MInt_Bytes`(D, mi8(I), S))
    requires MInt2Unsigned(mi8(I)) ==Int I
  rule bMIntCall("BYTES.replaceAtMInt", `_List_`(`_List_`(ListItem(hBytes(D)), ListItem(hMInt(64, I))), ListItem(hBytes(S)))) => hBytes(`replaceAtBytes(_,_,_)_BYTES-HOOKED_Bytes_Bytes_MInt_Bytes`(D, mi64(I), S))
    requires MInt2Unsigned(mi64(I)) ==Int I
  rule bMIntCall("BYTES.replaceAtMInt", `_List_`(`_List_`(ListItem(hBytes(D)), ListItem(hMInt(256, I))), ListItem(hBytes(S)))) => hBytes(`replaceAtBytes(_,_,_)_BYTES-HOOKED_Bytes_Bytes_MInt_Bytes`(D, mi256(I), S))
    requires MInt2Unsigned(mi256(I)) ==Int I
  rule bMIntCall("BYTES.padLeftMInt", `_List_`(`_List_`(ListItem(hBytes(B)), ListItem(hMInt(8, N))), ListItem(hMInt(8, V)))) => hBytes(`padLeftBytes(_,_,_)_BYTES-HOOKED_Bytes_Bytes_MInt_MInt`(B, mi8(N), mi8(V)))
    requires MInt2Unsigned(mi8(N)) ==Int N andBool MInt2Unsigned(mi8(V)) ==Int V
  rule bMIntCall("BYTES.padLeftMInt", `_List_`(`_List_`(ListItem(hBytes(B)), ListItem(hMInt(64, N))), ListItem(hMInt(64, V)))) => hBytes(`padLeftBytes(_,_,_)_BYTES-HOOKED_Bytes_Bytes_MInt_MInt`(B, mi64(N), mi64(V)))
    requires MInt2Unsigned(mi64(N)) ==Int N andBool MInt2Unsigned(mi64(V)) ==Int V
  rule bMIntCall("BYTES.padLeftMInt", `_List_`(`_List_`(ListItem(hBytes(B)), ListItem(hMInt(256, N))), ListItem(hMInt(256, V)))) => hBytes(`padLeftBytes(_,_,_)_BYTES-HOOKED_Bytes_Bytes_MInt_MInt`(B, mi256(N), mi256(V)))
    requires MInt2Unsigned(mi256(N)) ==Int N andBool MInt2Unsigned(mi256(V)) ==Int V
  rule bMIntCall("BYTES.padRightMInt", `_List_`(`_List_`(ListItem(hBytes(B)), ListItem(hMInt(8, N))), ListItem(hMInt(8, V)))) => hBytes(`padRightBytes(_,_,_)_BYTES-HOOKED_Bytes_Bytes_MInt_MInt`(B, mi8(N), mi8(V)))
    requires MInt2Unsigned(mi8(N)) ==Int N andBool MInt2Unsigned(mi8(V)) ==Int V
  rule bMIntCall("BYTES.padRightMInt", `_List_`(`_List_`(ListItem(hBytes(B)), ListItem(hMInt(64, N))), ListItem(hMInt(64, V)))) => hBytes(`padRightBytes(_,_,_)_BYTES-HOOKED_Bytes_Bytes_MInt_MInt`(B, mi64(N), mi64(V)))
    requires MInt2Unsigned(mi64(N)) ==Int N andBool MInt2Unsigned(mi64(V)) ==Int V
  rule bMIntCall("BYTES.padRightMInt", `_List_`(`_List_`(ListItem(hBytes(B)), ListItem(hMInt(256, N))), ListItem(hMInt(256, V)))) => hBytes(`padRightBytes(_,_,_)_BYTES-HOOKED_Bytes_Bytes_MInt_MInt`(B, mi256(N), mi256(V)))
    requires MInt2Unsigned(mi256(N)) ==Int N andBool MInt2Unsigned(mi256(V)) ==Int V
  rule bMIntCall(_, _) => hTicket(ticketMIntHostWidth()) [owise]
  // lengthBytes at MInt{Width} (BYTES.lengthMInt, domains.md:2201-2206), function and total, read
  // since WIDTHNAME at an instance of {Width} MInt{Width} ::= lengthBytes(Bytes) (msig). Its MInt is
  // its result, so its width W is the one the result sort's parameter writes, by name
  // (kk:t800-mint-kore-width#by-name, rule t800-result-width-by-name, MINTSLICE). At the length n of B
  // (kk:t538-bytes-mint-signedness (9), (10)): n < 2^(W-1), one machine integer of W bits whose
  // unsigned and signed values are n, under every reading; 2^(W-1) <= n < 2^W, t538's point, decided
  // unsigned (bytes-mint-argument-signedness): the machine integer whose unsigned value is n (rule
  // t538-bytes-mint-unsigned-length); n >= 2^W, a value the declaration's total gives and no sentence
  // names (kk:t296-total-silent-hook), the unnamed value, no host call. The value is the host's
  // BYTES.lengthMInt at MInt{W} (krust evaluates it since e1's krust-bytes-mint-hooks), read back by
  // MInt2Unsigned, at the widths kore.k writes as sorts; elsewhere ticketMIntHostWidth.
  rule hookSig("BYTES.lengthMInt") => msig(ListItem("BYTES.Bytes"), "MINT.MInt")
  rule hookValue("BYTES.lengthMInt", L) => hAtWidth("BYTES.lengthMInt", L)
  rule widthValue("BYTES.lengthMInt", rwN(W), ListItem(hBytes(B))) => bLenMInt(W, lengthBytes(B)::Int, B)
    requires W ==Int 8 orBool W ==Int 64 orBool W ==Int 256
  rule widthValue("BYTES.lengthMInt", rwN(W), ListItem(hBytes(_))) => hTicket(ticketMIntHostWidth())
    requires notBool (W ==Int 8 orBool W ==Int 64 orBool W ==Int 256)
  rule widthValue(_, _, _) => hNone [owise]   // another hook, or no Bytes held: no value built
  // The three bands are one function's three constructors (lenBand), so their rules cannot overlap.
  rule lenBand(W, N) => #if N <Int 2 ^Int (W -Int 1) #then lbLow #else #if N <Int 2 ^Int W #then lbMid #else lbHigh #fi #fi requires W >=Int 1
  rule bLenMInt(W, N, B) => bLenBand(lenBand(W, N), W, B)
  rule bLenBand(lbLow, W, B) => bLenCall(W, B)
  rule [t538-bytes-mint-unsigned-length]: bLenBand(lbMid, W, B) => bLenCall(W, B)
  // At n >= 2^W only the declaration's total gives the value (t538 (9)-(10)), and kk:t296's existence
  // is carried by the written one-value fact alone: so hDeclSilent, which the reader decides by the
  // instance's fact (declSilentEv: the unnamed value where it is written, the residual of t468's rest
  // where it is not), never hUnnamed unconditionally (HOOKS4, Astra's R4SB-1: len declared function and
  // hook only, at 256 bytes and width 8, was counted as one list item; control c7710).
  rule [t296-length-mint-unnamed]: bLenBand(lbHigh, _, _) => hDeclSilent
  // lengthBytes at MInt{W}, called by its own label (BYTES.lengthMInt's production): the Int variant
  // shares its concrete syntax, and the no-Z3 frontend does not choose between them (NOZ3).
  rule ml8(B) => `lengthBytes(_)_BYTES-HOOKED_MInt_Bytes`(B)
  rule ml64(B) => `lengthBytes(_)_BYTES-HOOKED_MInt_Bytes`(B)
  rule ml256(B) => `lengthBytes(_)_BYTES-HOOKED_MInt_Bytes`(B)
  rule bLenCall(8, B) => hMInt(8, MInt2Unsigned(ml8(B)))
  rule bLenCall(64, B) => hMInt(64, MInt2Unsigned(ml64(B)))
  rule bLenCall(256, B) => hMInt(256, MInt2Unsigned(ml256(B)))
  rule bLenCall(_, _) => hTicket(ticketMIntHostWidth()) [owise]

  // KDBYTES5: encodeBytes and decodeBytes (domains.md:2012-2016), function and neither total.
  //   - An encoding String none of "UTF-8", "UTF-16LE", "UTF-16BE", "UTF-32LE", "UTF-32BE" (codecName):
  //     no value, whatever the other argument (kk:t540-bytes-encoding-unlisted-name, settled).
  //   - encodeBytes at a listed name: the host's encodeBytes (kk:t539-bytes-encode-decode-wellformed,
  //     settled, at a String of scalar values). A String holding a surrogate code point,
  //     kk:t543-encodebytes-surrogate's scope (settled no value, a8's ruling Q55 (a2), 2026-12-11:
  //     the named encodings state encodeBytes' domain, the Strings of scalar values), is no String kore.k holds: a
  //     surrogate escape in a literal is no escape of KORE's and is not read (decodeLit: decBad,
  //     ticketDv), chrChar at a surrogate's number has no value, never a String value
  //     ([t712-chrchar-surrogate-no-value]; kk:t802-string-surrogate-characters's point, which the registry row string-surrogate-code-points decides
  //     scalar-values-only: no String holds a surrogate), and the host's String holds scalar values
  //     only. So t543's statement has no instance here and no rule.
  //   - decodeBytes at a listed name (decDom): .Bytes is "" (t539), the host's. A length that is no
  //     whole number of the scheme's code units (cuSize) is outside the domain the named encodings
  //     state, no value (kk:t542-decodebytes-partial-code-unit, settled). At whole code units, a
  //     sequence that is ill-formed in the encoding form is kk:t541-decodebytes-ill-formed's point,
  //     decided default no-value (decodebytes-ill-formed-input), and a well-formed one is t539's value,
  //     the host's decodeBytes. kore.k decides which, before any call, by a recogniser of the code
  //     units' values (decUnits), as digitsOnly guards String2Int: it decides the domain and computes no
  //     character. It is t539 (10)'s scan, from the rows t539 quotes whole: at UTF-32 a unit is
  //     well-formed where it is a scalar value (D90, t541 external_quote[3]); at UTF-16 (Table 3-5,
  //     t539 external_quote[21]) a unit outside D800..DFFF is one, and a unit of D800..DBFF followed by
  //     one of DC00..DFFF is a pair, and any other unit of D800..DFFF is ill-formed (u16Ok); at UTF-8
  //     the nine rows of Table 3-7 (t539 external_quote[9], [22]), the first byte naming the row
  //     (u8Ok, u8Row). Well-formed goes to the host's hook; every other B of whole code units is
  //     t541's point, no value by rule t541-decodebytes-ill-formed-no-value.
  // Code unit values are the host's Bytes2Int of each unit's bytes in the scheme's order, unsigned.
  rule hookSig("BYTES.decodeBytes") => hsig(ListItem("STRING.String") ListItem("BYTES.Bytes"), "STRING.String")
  rule hookSig("BYTES.encodeBytes") => hsig(ListItem("STRING.String") ListItem("STRING.String"), "BYTES.Bytes")
  // A codec name no sentence lists: no value, which kk:t540-bytes-encoding-unlisted-name settles, the
  // text's statement: hNoValueStated (H2NONE2; read against a written one-value sentence by
  // hookNoValueIn, rule t836-hook-no-value-no-model; alternative t540-codec-stated-unread, hNoValue).
  rule [t540-encode-codec-stated-no-value]: hookValue("BYTES.encodeBytes", ListItem(hStr(E)) ListItem(hStr(_))) => hNoValueStated requires notBool codecName(E)
  rule [t540-decode-codec-stated-no-value]: hookValue("BYTES.decodeBytes", ListItem(hStr(E)) ListItem(hBytes(_))) => hNoValueStated requires notBool codecName(E)
  rule hookValue("BYTES.encodeBytes", ListItem(hStr(E)) ListItem(hStr(T))) => hBytes(encodeBytes(E, T)) requires codecName(E)
  rule hookValue("BYTES.decodeBytes", ListItem(hStr(E)) ListItem(hBytes(B))) => h2Value(decDom(E, B), "BYTES.decodeBytes", ListItem(hStr(E)) ListItem(hBytes(B)))
    requires codecName(E)
  rule h2Value(h2In, "BYTES.decodeBytes", ListItem(hStr(E)) ListItem(hBytes(B))) => hStr(decodeBytes(E, B))
  rule codecName(E) => E ==String "UTF-8" orBool E ==String "UTF-16LE" orBool E ==String "UTF-16BE"
                       orBool E ==String "UTF-32LE" orBool E ==String "UTF-32BE"
  rule cuSize(E) => 2 requires E ==String "UTF-16LE" orBool E ==String "UTF-16BE"
  rule cuSize(E) => 4 requires E ==String "UTF-32LE" orBool E ==String "UTF-32BE"
  rule cuSize(_) => 1 [owise]
  rule cuEnd(E) => LE requires E ==String "UTF-16LE" orBool E ==String "UTF-32LE"
  rule cuEnd(_) => BE [owise]
  rule decDom(_, B) => h2In requires lengthBytes(B) ==Int 0
  // kk:t542-decodebytes-partial-code-unit, settled (a8's ruling Q55 (a2), 2026-12-11): Bytes of no
  // whole number of code units are the serialization of no String, outside the domain the named
  // encodings state, so the text states the absence: h2NoneStated (alternative
  // t542-decodebytes-partial-stated-unread), as t174's chrChar off the code points.
  rule [t542-decodebytes-partial-stated-no-value]: decDom(E, B) => h2NoneStated
    requires lengthBytes(B) >Int 0 andBool lengthBytes(B) %Int cuSize(E) =/=Int 0
  rule decDom(E, B) => decUnits(E, B) requires lengthBytes(B) >Int 0 andBool lengthBytes(B) %Int cuSize(E) ==Int 0
  rule decUnits(E, B) => h2In requires cuSize(E) ==Int 1 andBool u8Ok(B, 0)
  rule decUnits(E, B) => h2In requires cuSize(E) ==Int 4 andBool cuAll32(B, cuEnd(E), 0)
  rule decUnits(E, B) => h2In requires cuSize(E) ==Int 2 andBool u16Ok(B, cuEnd(E), 0)
  // kk:t541-decodebytes-ill-formed, decided default no-value (decodebytes-ill-formed-input).
  rule [t541-decodebytes-ill-formed-no-value]: decUnits(E, B) => h2NoneDecided
    requires (cuSize(E) ==Int 1 andBool notBool u8Ok(B, 0)) orBool (cuSize(E) ==Int 4 andBool notBool cuAll32(B, cuEnd(E), 0))
             orBool (cuSize(E) ==Int 2 andBool notBool u16Ok(B, cuEnd(E), 0))
  // The code unit J of K bytes, by the host's Bytes2Int; -1 at an index off the units, so that every
  // neighbour test is defined.
  rule cuAt(B, En, K, J) => Bytes2Int(substrBytes(B, J *Int K, J *Int K +Int K), En, Unsigned)
    requires 0 <=Int J andBool J *Int K +Int K <=Int lengthBytes(B)
  rule cuAt(B, _, K, J) => -1 requires J <Int 0 orBool J *Int K +Int K >Int lengthBytes(B)
  rule cuAll32(B, _, J) => true requires J *Int 4 >=Int lengthBytes(B)
  rule cuAll32(B, En, J) => cuScalar(cuAt(B, En, 4, J)) andBool cuAll32(B, En, J +Int 1) requires J *Int 4 <Int lengthBytes(B)
  // 0..D7FF and E000..10FFFF; D800..DFFF; D800..DBFF, top six bits 110110; DC00..DFFF, top six bits
  // 110111 (Table 3-5's pair, t539 external_quote[21]).
  rule cuScalar(V) => (0 <=Int V andBool V <=Int 55295) orBool (57344 <=Int V andBool V <=Int 1114111)
  rule cuSur(V)  => 55296 <=Int V andBool V <=Int 57343
  rule cuHigh(V) => 55296 <=Int V andBool V <=Int 56319
  rule cuLow(V)  => 56320 <=Int V andBool V <=Int 57343
  // UTF-16, kk:t539-bytes-encode-decode-wellformed (10): Table 3-5's two rows, scanned from the left.
  // A unit outside D800..DFFF is its own scalar value (row xxxxxxxxxxxxxxxx); a unit of D800..DBFF
  // then one of DC00..DFFF is a pair (row 000uuuuuxxxxxxxxxxxxxxxx, wwww = uuuuu - 1 over all sixteen
  // values); any other unit of D800..DFFF is part of no well-formed subsequence.
  rule u16Ok(B, _, J) => true requires J *Int 2 >=Int lengthBytes(B)
  rule [t539-utf16-unit]: u16Ok(B, En, J) => u16Ok(B, En, J +Int 1)
    requires J *Int 2 <Int lengthBytes(B) andBool notBool cuSur(cuAt(B, En, 2, J))
  rule [t539-utf16-pair]: u16Ok(B, En, J) => u16Ok(B, En, J +Int 2)
    requires J *Int 2 <Int lengthBytes(B) andBool cuHigh(cuAt(B, En, 2, J)) andBool cuLow(cuAt(B, En, 2, J +Int 1))
  rule u16Ok(B, En, J) => false
    requires J *Int 2 <Int lengthBytes(B) andBool cuSur(cuAt(B, En, 2, J))
             andBool notBool (cuHigh(cuAt(B, En, 2, J)) andBool cuLow(cuAt(B, En, 2, J +Int 1)))
  // UTF-8, kk:t539-bytes-encode-decode-wellformed (10): Table 3-7 lists all the well-formed byte
  // sequences (t539 external_quote[9], [22]). No row's first byte is in 80..BF and the first-byte
  // ranges are disjoint, so the byte at J names the one row that can start there; u8Row is that row's
  // length where its later bytes are in its ranges, 0 where no row matches. Byte ranges in decimal.
  rule u8Ok(B, J) => true requires J >=Int lengthBytes(B)
  rule u8Ok(B, J) => u8Ok(B, J +Int u8Row(B, J)) requires J <Int lengthBytes(B) andBool u8Row(B, J) >Int 0
  rule u8Ok(B, J) => false requires J <Int lengthBytes(B) andBool u8Row(B, J) ==Int 0
  rule u8In(B, J, Lo, Hi) => Lo <=Int cuAt(B, BE, 1, J) andBool cuAt(B, BE, 1, J) <=Int Hi
  // U+0000..U+007F: 00..7F
  rule [t539-utf8-row-1]: u8Row(B, J) => 1 requires u8In(B, J, 0, 127)
  // U+0080..U+07FF: C2..DF 80..BF
  rule [t539-utf8-row-2]: u8Row(B, J) => 2 requires u8In(B, J, 194, 223) andBool u8In(B, J +Int 1, 128, 191)
  // U+0800..U+0FFF: E0 A0..BF 80..BF
  rule [t539-utf8-row-3]: u8Row(B, J) => 3
    requires u8In(B, J, 224, 224) andBool u8In(B, J +Int 1, 160, 191) andBool u8In(B, J +Int 2, 128, 191)
  // U+1000..U+CFFF: E1..EC 80..BF 80..BF
  rule [t539-utf8-row-4]: u8Row(B, J) => 3
    requires u8In(B, J, 225, 236) andBool u8In(B, J +Int 1, 128, 191) andBool u8In(B, J +Int 2, 128, 191)
  // U+D000..U+D7FF: ED 80..9F 80..BF
  rule [t539-utf8-row-5]: u8Row(B, J) => 3
    requires u8In(B, J, 237, 237) andBool u8In(B, J +Int 1, 128, 159) andBool u8In(B, J +Int 2, 128, 191)
  // U+E000..U+FFFF: EE..EF 80..BF 80..BF
  rule [t539-utf8-row-6]: u8Row(B, J) => 3
    requires u8In(B, J, 238, 239) andBool u8In(B, J +Int 1, 128, 191) andBool u8In(B, J +Int 2, 128, 191)
  // U+10000..U+3FFFF: F0 90..BF 80..BF 80..BF
  rule [t539-utf8-row-7]: u8Row(B, J) => 4
    requires u8In(B, J, 240, 240) andBool u8In(B, J +Int 1, 144, 191) andBool u8In(B, J +Int 2, 128, 191) andBool u8In(B, J +Int 3, 128, 191)
  // U+40000..U+FFFFF: F1..F3 80..BF 80..BF 80..BF
  rule [t539-utf8-row-8]: u8Row(B, J) => 4
    requires u8In(B, J, 241, 243) andBool u8In(B, J +Int 1, 128, 191) andBool u8In(B, J +Int 2, 128, 191) andBool u8In(B, J +Int 3, 128, 191)
  // U+100000..U+10FFFF: F4 80..8F 80..BF 80..BF
  rule [t539-utf8-row-9]: u8Row(B, J) => 4
    requires u8In(B, J, 244, 244) andBool u8In(B, J +Int 1, 128, 143) andBool u8In(B, J +Int 2, 128, 191) andBool u8In(B, J +Int 3, 128, 191)
  rule u8Row(_, _) => 0 [owise]
  rule ticketDecodeSubst()     => "unsupported:decodebytes-subst"

  // The BYTES tickets (native/TICKETS.toml).
  rule ticketBytesEnum()        => "unsupported:bytes-enum"
  rule ticketBytesStringMap()   => "unsupported:bytes-string-map"
  rule ticketMemsetEmptyOff()   => "unsupported:memset-empty-off"
endmodule
