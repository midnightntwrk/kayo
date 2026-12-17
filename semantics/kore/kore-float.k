requires "kore-decls.k"

module KORE-NATIVE-FLOAT
  imports KORE-NATIVE-DECLS

  // ---------------------------------------------------------------- FLOATSLICE: FLOAT values and hooks
  //
  // Increment 2 (the owner's decision, 2026-11-28): kore.k imports FLOAT and calls its host's hooks
  // for what K's text states, by HOOK-PLAN rule 5: a value stays a \dv; inside one application its
  // literal is decoded to a host Float (kore.k's reader gives the datum, built on the host from
  // integers by Int2Float and exact scaling, fBuild: kink admits no token-creating hook into a hooked
  // sort, so STRING.string2token at Float is not called), the host hook applied, and the result
  // written back (f2s, STRING.token2string). Every catalogue point is kore.k's own rule, guarded before any host call:
  // the literal's form (kk:t90-float-literal-forms (1)), its format (those the host computes, fHostBox:
  // 2 <= N <= 16384 significand bits, 2 <= M <= 17 exponent bits; NUMERIC2, B3N-F03), and
  // its value where t90 (3) leaves it (a tie, a magnitude past the format's range). The host's own
  // value at such a point is never the meaning (HOOK-PLAN rule 2).
  //
  // A Float value is a datum of a format: N bits of precision and M bits of exponent, as the literal
  // `<value>p<N>x<M>` names them (domains.md:1484-1490). The format is part of the datum:
  // precisionFloat and exponentBitsFloat are functions (1511, 1519) with different values at 1.0f
  // and 1.0, so the two are different elements. A literal read (FDat) is fVal(F), a number whose
  // value the text states (nonzero, or the zero of a literal with no sign - written, below), held as
  // the host's Float F; fNaN(N, M) a NaN literal of its suffix's format, held by the format alone
  // (t90 (3) leaves which NaN open; the registry decides one-positive-nan, rules t90-nan-literal-*
  // below); fInf(F) the token Infinity of its suffix's format
  // (which value it names is kk:t144-float-comparisons's point, ends or rest); fSome(T) a literal
  // that has a value of its format which kore.k does not compute (its ticket T); fMaybe(T) a literal
  // of which the readings part on whether it has a value (its ticket T).
  // FLOATREST (2026-11-29) reads exponentFloat, Float2Int at a non-finite operand and floatFormat at
  // "%Rb", after the arithmetic below (HOOK-PLAN 6.2 (a), "FLOATREST"); T797REST (2026-11-30)
  // floatFormat at "%Ra" and "%RA" at a power of two, widened to every nonzero number (KDFLOATFMT).
  rule litArg(dvLitFloat(D), hargs(L)) => hargs(ListItem(hFl(fArg(D))) L)
  // A hook's argument: a past-range literal (fOvf) is read there as the infinity of its format and
  // sign, the datum kk:t90-float-literal-forms's overflow-to-infinity names directly (below, at
  // fNum), and is held as fInf, so a hook at it is answered by fInf's rules. Their answers hold there
  // by t90's reading and the representation alone (the infinity's sign bit, no NaN, its place in the
  // order): kk:t144-float-comparisons bears only where an infinity is written as its token Infinity,
  // and its decided ends is what those rules add at a token. Every other literal as read. One
  // rule per constructor, so no two overlap. Alternative: the probe t90-out-of-range-hook-arg-unread
  // (the literal's ticket kept at every hook, as before KDFLOAT9; KDT90B).
  rule fArg(fVal(F)) => fVal(F)
  rule fArg(fNaN(N, M)) => fNaN(N, M)
  rule fArg(fInf(Neg, N, M)) => fInf(Neg, N, M)
  rule fArg(fSome(T)) => fSome(T)
  rule fArg(fThin(_, _, _)) => fSome(ticketFloatFormat())
  rule fArg(fMaybe(T)) => fMaybe(T)
  rule fArg(fOvf(Neg, N, M, _, _)) => fInf(Neg, N, M)
  // A Float literal is one element where its value is stated (fVal); a literal kore.k does not
  // compute has no fact kore.k states: its ticket, never a match. A token and a NaN literal: below.
  rule litWhy(dvLitFloat(fVal(_))) => noWhy
  // A NaN literal (KDNANK): kk:t90-float-literal-forms (3) states, since KCore's rel65, that every
  // NaN literal of a format, a string of the third production with that format's suffix
  // (domains.md:1497), denotes one element of the format, whatever its spelling, and that NaN
  // literals of different formats are different elements: a literal is a constant, the suffix names
  // the format (1484-1490), and the production writes one token before it. That element's sign is
  // t90's point nan-literal-sign (nan-literal-identity before rel65), which the registry decides
  // one-positive-nan (parameter float-nan-literal-identity): a NaN whose sign is positive. So the
  // \dv is one element (here); two NaN literals of other text are one element where their suffixes name one
  // format (1484-1490: NaN, NaNd, NaND and NaNp53x11 at binary64; NaNf, NaNF and NaNp24x8 at
  // binary32), apart where they name two (t90-nan-literal-spellings-one); and signFloat at one is
  // false (t90-nan-literal-sign-positive, at fSign). The reader holds a NaN literal by its format
  // alone (fNaN(N, M)), so its spelling is never read. A NaN literal against a number literal (fVal)
  // is apart by the generic litMatch: isNaN, a function (1541, 1544), is true at the one and false at
  // the other, so they are no one element. Against a token or a literal kore.k does not compute,
  // that literal's ticket (fInfMatchWhy, litWhy). Alternatives, probes with no reading (t90's
  // kore.k note), mutations t90-nan-literal-identity-occurrence-distinct-taken (no one-value fact),
  // -spelling-distinct-taken and -negative-nan-taken (their ids keep the point's former name).
  rule [t90-nan-literal-one-element]: litWhy(dvLitFloat(fNaN(_, _))) => noWhy
  rule [t90-nan-literal-spellings-one]: dvMatchBy(false, dvLitFloat(fNaN(N1, M1)), dvLitFloat(fNaN(N2, M2)))
    => #if N1 ==Int N2 andBool M1 ==Int M2 #then matched(.Map) #else apart #fi [priority(40)]
  // A token Infinity is one element (KDFLOAT7): under both of kk:t144-float-comparisons's readings
  // it names one value of its suffix's format in each interpretation (ends: the value above, or
  // below, every other; rest: some value of the format), t144 (6) governing the token's value (Q25), and the
  // registry decides ends (parameter float-infinity-token-order). A match of a token against a
  // literal of other text is decided where the literal is a token (t90-infinity-token-spellings-one,
  // below), a number (t144-infinity-token-number-apart) or a past-range literal
  // (t90-out-of-range-match-token); against a NaN literal or a literal kore.k does not compute it
  // keeps the ticket it had (fInfMatchWhy, below).
  rule [t144-infinity-token-one-value]: litWhy(dvLitFloat(fInf(_, _, _))) => noWhy
  // A literal at or above its format's overflow threshold (fcRange, below; KDFLOAT8, KDT90):
  // kk:t90-float-literal-forms's point out-of-range-literal, ruled overflow-to-infinity (a8, KDT90;
  // the registry row float-literal-above-range decides it, and DEFAULTS.toml names this rule): the literal
  // names the infinity of its format with its sign (fOvf, at fNum). Under both of the point's
  // readings its value is some: the literal sentence (1478-1483) rounds it to a value of its format,
  // so it has one in each interpretation. So the \dv is one element, as a token is, and stands in a
  // term in its one spelling (t90-out-of-range-canonical-spelling, at dvValue). Alternative: the
  // probe t90-out-of-range-one-value-unread.
  rule [t90-out-of-range-one-value]: litWhy(dvLitFloat(fOvf(_, _, _, _, _))) => noWhy
  rule litWhy(dvLitFloat(fSome(T))) => noWhy requires T ==String ticketFloatRange()
  // A literal of a format with a field of 1 (fSome of ticketFloatFormat; N1B): kk:t141-float-thin-formats
  // (settled) makes the format one like any other, at which a literal has a value (1478-1483; t141 (1),
  // (2)), Infinity and NaN included, and a literal at or above the format's threshold has some value
  // under both readings of t90's out-of-range-literal (as at t90-out-of-range-one-value). The reader
  // has already parted the literal's form (fBody, fDec: a form t90 gives no value is dvLitNone), so
  // the \dv is one element, which datum kore.k does not compute: its one-value fact needs no host.
  // What needs the datum (a hook, a match of two such literals) keeps the format's ticket. Alternative:
  // the probe t90-uncomputed-literal-ticketed (c5666, past the flow's work budget; FLOW.toml waives it).
  rule [t141-thin-format-literal-one-value]: litWhy(dvLitFloat(fSome(T))) => noWhy requires T ==String ticketFloatFormat()
  rule litWhy(dvLitFloat(fThin(_, _, _))) => noWhy
  rule litWhy(dvLitFloat(D)) => why(unsupported(fTk(D))) [owise]
  // A match with a token Infinity or a past-range literal under the reading rest (fSome of
  // ticketFloatRange) on either side: undecided, that literal's ticket against the other operand's (as
  // before, when litWhy gave each its ticket). Apart from fVal's match by the pattern (neither is an
  // fVal); a match of one \dv text is matched before (dvMatchBy(true, ..)). Under rest a past-range
  // literal names a datum the text leaves open, so it is neither stated one with a number nor apart
  // from it (the reading's consequence: no point that depends on which datum is stated). A token
  // against another token, a number or a past-range literal under overflow-to-infinity (fOvf) is not
  // this rule's: each pair is decided below (fInfMet), so the side condition leaves those pairs out,
  // either order. What stays here at a token: a NaN literal, and a literal kore.k does not compute
  // (unsupported:float-infinity against that literal's ticket).
  rule fInfMatchWhy(fInf(_, _, _)) => why(unsupported(ticketFloatInfinity()))
  rule fInfMatchWhy(fSome(T)) => why(unsupported(T)) requires T ==String ticketFloatRange()
  rule fInfMatchWhy(D) => litWhy(dvLitFloat(D)) [owise]
  rule dvMatchBy(false, dvLitFloat(A), dvLitFloat(B)) => litMatch(worse(fInfMatchWhy(A), fInfMatchWhy(B)), dvLitFloat(A), dvLitFloat(B))
    requires (isFInf(A) andBool notBool fInfMet(B)) orBool (isFInf(B) andBool notBool fInfMet(A)) orBool isFRange(A) orBool isFRange(B) [priority(40)]
  // The literals a token's match is decided against (SMALL3, unsupported:float-infinity's token part):
  // another token, a number (fVal) and a past-range literal under overflow-to-infinity (fOvf).
  rule fInfMet(fInf(_, _, _)) => true
  rule fInfMet(fVal(_)) => true
  rule fInfMet(fOvf(_, _, _, _, _)) => true
  rule fInfMet(_) => false [owise]
  // Two tokens Infinity of other text (SMALL3, a8's ruling of 2026-11-30; reworded by Q25, a8
  // 2026-12-11): which value a token of the second production (domains.md:1496-1497) names is
  // kk:t144-float-comparisons's point float-infinity-token-order (t144 (6); Q25 struck
  // kk:t90-float-literal-forms (3)'s pairing of the token with the infinite value by its name). Under
  // the decided ends a token names, by its optional sign and its suffix, the value above (below, with
  // a minus sign) every other in the suffix's format: one value per sign and format. Under rest no
  // sentence makes two spellings one datum. The reader holds a token by its sign and its suffix's
  // format alone (fInf(Neg, N, M): no sign and + are one sign; no suffix, d, D and p53x11 one format,
  // 1484-1490), so its spelling is never read. So under ends two tokens of one sign and one format are one
  // datum, whatever their spelling (Infinity, +Infinity and Infinityd at binary64; Infinityf and
  // +InfinityP24X8 at binary32), and apart where the signs or the formats differ (signFloat, a
  // function, tells the two infinities of a format apart, 1532-1536; precisionFloat or
  // exponentBitsFloat two formats, 1511, 1519), as t90-nan-literal-spellings-one reads a NaN literal.
  // Alternative, a probe with no reading: t90-infinity-token-spelling-distinct-taken (each spelling
  // its own datum).
  rule [t90-infinity-token-spellings-one]: dvMatchBy(false, dvLitFloat(fInf(G1, N1, M1)), dvLitFloat(fInf(G2, N2, M2)))
    => #if (G1 ==Bool G2) andBool N1 ==Int N2 andBool M1 ==Int M2 #then matched(.Map) #else apart #fi [priority(40)]
  // A token Infinity against a number (fVal), either order (SMALL3, a8's ruling of 2026-11-30): a
  // number is a literal of the first production whose rational lies below its format's rounding
  // threshold T (t90 (2), (3): at or above T the reader holds fOvf, matched by
  // t90-out-of-range-match-token), so it names a finite datum of its format, while the token names an
  // infinite value by kk:t144-float-comparisons's decided ends (parameter float-infinity-token-order;
  // as at fArg): isInfiniteFloat, a function (1541), tells the two apart, of one format or two. One
  // rule per order of the pair, each handing to the one choice rule. Alternative: t144's reading rest
  // (mutation t144-infinity-token-number-rest-taken: the token names some value of its format, a
  // finite one among them, so whether it is the number's datum is open per interpretation).
  rule dvMatchBy(false, dvLitFloat(fInf(_, _, _)), dvLitFloat(fVal(_))) => fInfNum() [priority(40)]
  rule dvMatchBy(false, dvLitFloat(fVal(_)), dvLitFloat(fInf(_, _, _))) => fInfNum() [priority(40)]
  rule [t144-infinity-token-number-apart]: fInfNum() => apart
  // A token Infinity against a past-range literal of other text (KDINF, a8's ruling (a), 2026-11-29):
  // kk:t90-float-literal-forms's out-of-range-literal, decided overflow-to-infinity (registry parameter
  // float-literal-above-range; KCore's rel51), whose consequence is that such a literal "is ==K the
  // Infinity literal of its sign and format (domains.md:1496)" (entry.toml, the reading's
  // consequence): the literal names the infinity of its rational's sign and of its suffix's format,
  // the datum the token Infinity of that sign and format names (the token being that infinity by
  // kk:t144-float-comparisons's decided ends, as at fArg). So the two are one element where their
  // signs and formats agree (Infinityp53x11 or Infinity against 1.0e401; Infinityf against 1.0e39f),
  // and apart where either differs: signFloat, a function, tells the two infinities of a format
  // apart (1532-1536), and precisionFloat or exponentBitsFloat two formats (1511, 1519). One rule per
  // order of the pair, each handing the token's sign and format first to the one choice rule.
  // Alternative: the probe t90-out-of-range-match-token-unread (the token's ticket kept, as before).
  rule dvMatchBy(false, dvLitFloat(fInf(G1, N1, M1)), dvLitFloat(fOvf(G2, N2, M2, _, _))) => fInfOvf(G1, N1, M1, G2, N2, M2) [priority(40)]
  rule dvMatchBy(false, dvLitFloat(fOvf(G2, N2, M2, _, _)), dvLitFloat(fInf(G1, N1, M1))) => fInfOvf(G1, N1, M1, G2, N2, M2) [priority(40)]
  // (==Bool is parenthesised: BOOL's ==Bool is below andBool, so unbracketed it would compare G1 with
  // the conjunction of the rest.)
  rule [t90-out-of-range-match-token]: fInfOvf(G1, N1, M1, G2, N2, M2)
    => #if (G1 ==Bool G2) andBool N1 ==Int N2 andBool M1 ==Int M2 #then matched(.Map) #else apart #fi
  // Two past-range literals of different texts (KDT90): each names the infinity of its format and
  // sign (t90's overflow-to-infinity), so they are one element where their signs and formats agree
  // (1.0e39f and 2.0e39f, binary32's positive infinity; 1.0e400 and 1.0e401 at binary64), and apart
  // where either differs (1.0e400 and -1.0e400: signFloat, a function, tells the two infinities
  // apart, 1532-1536; two formats: precisionFloat or exponentBitsFloat, 1511, 1519). Against a
  // number (fVal) a past-range literal is apart by the generic litMatch, the infinity being no
  // finite datum (isInfiniteFloat, a function, 1541); against a NaN literal likewise (isNaN); against
  // a token Infinity, one element or apart by sign and format (t90-out-of-range-match-token, above).
  // Alternatives: the reading rest (t90-out-of-range-literal-rest-taken, at fNum: which datum each
  // names is open, the match undecided by the unlabelled rule after this one), and LLVM's
  // finite value outside the format, the literal's rational at the format's precision, which tells
  // 1.0e39f from 2.0e39f (t90-out-of-range-finite-outside-format-taken: apart).
  rule [t90-out-of-range-match-infinity]: dvMatchBy(false, dvLitFloat(fOvf(G1, N1, M1, _, _)), dvLitFloat(fOvf(G2, N2, M2, _, _)))
    => #if (G1 ==Bool G2) andBool N1 ==Int N2 andBool M1 ==Int M2 #then matched(.Map) #else apart #fi [priority(40)]
  // Under the reading rest alone (reached only by t90-out-of-range-literal-rest-taken): two
  // past-range literals of different texts, which datum each names open per interpretation, so
  // whether they are one is open too.
  rule dvMatchBy(false, dvLitFloat(fSome(A)), dvLitFloat(fSome(B))) => undecided(unsupported(ticketFloatRange()))
    requires A ==String ticketFloatRange() andBool B ==String ticketFloatRange() [priority(39)]
  // t141 and t525 (3). The finite p1xM data below have no trailing bits.
  // The sign, format and exponent code therefore determine the datum in every model.
  // fSome may hide the very same datum, so keep the ticket in either order.
  rule dvMatchBy(false, dvLitFloat(fThin(S, M, E)), dvLitFloat(fThin(T, N, F)))
    => #if (S ==Bool T) andBool M ==Int N andBool E ==Int F #then matched(.Map) #else apart #fi [priority(39)]
  rule dvMatchBy(false, dvLitFloat(fThin(_, _, _)), dvLitFloat(fSome(T))) => undecided(unsupported(T)) [priority(39)]
  rule dvMatchBy(false, dvLitFloat(fSome(T)), dvLitFloat(fThin(_, _, _))) => undecided(unsupported(T)) [priority(39)]
  rule [t141-thin-format-pair-undecided]: dvMatchBy(false, dvLitFloat(fSome(A)), dvLitFloat(fSome(B))) => undecided(unsupported(ticketFloatFormat()))
    requires A ==String ticketFloatFormat() andBool B ==String ticketFloatFormat() [priority(39)]
  rule isFRange(fSome(T)) => T ==String ticketFloatRange()
  rule isFRange(_) => false [owise]
  rule isFOvf(fOvf(_, _, _, _, _)) => true
  rule isFOvf(_) => false [owise]
  rule encodeH(R:KoreSort, hFloat(F)) => floatDv(R, F)
  rule encodeH(R:KoreSort, hPosZero(N, M)) => vals(ListItem(fZeroDv(R, N, M)))
  rule encodeH(_, hUnnamed) => evHookUnnamed
  rule encodeH(R:KoreSort, hInf(Neg, N, M)) => vals(ListItem(fTextDv(R, #if Neg #then "-Infinity" #else "Infinity" #fi +String fSuf(N, M))))
  // The NaN literal's element of the format N, M (FLOATNAN): written as the NaN literal with that
  // format's suffix, which names it whatever the spelling (kk:t90-float-literal-forms (3)).
  rule encodeH(R:KoreSort, hNaNLit(N, M)) => vals(ListItem(fTextDv(R, "NaN" +String fSuf(N, M))))
  // A Float \dv, kept (dvSpell, section 11: as a value by dvValue, and where a sentence is read by
  // canonDv): a number, a past-range literal, a token Infinity, a NaN literal and a literal of a thin
  // format (fThin) in their one spelling, and a literal whose datum kore.k does not compute (fSome)
  // in its element's one spelling where a ruling decides that element (fSomeSpell, below); the rest
  // (fMaybe, and the fSome classes fSomeSpell names) held as written. An end is compared as a set of elements, so its printed form is a function of the
  // element each \dv denotes (a8's ruling of 2026-12-10, from c5134, lane N3EQ2): one spelling per
  // element, where the element is decided under the reading in force. A token Infinity names, under
  // both of kk:t144-float-comparisons's readings, one value of its sign and its suffix's format
  // (t144-infinity-token-one-value), and the reader holds it by those alone (fInf: no sign and + one
  // sign; no suffix, d, D and p53x11 one format, 1484-1490), so its spellings of one sign and format
  // are one element (t90-infinity-token-spellings-one): written as kore.k writes a computed infinity
  // (hInf), [-]Infinity and pNxM. A NaN literal names one element of its suffix's format whatever its
  // spelling (t90-nan-literal-one-element, t90-nan-literal-spellings-one): written as hNaNLit, NaN and
  // pNxM. What each \dv denotes is unchanged; only its spelling is. The alternative, each held as the
  // source wrote it, as before, changes a printed form alone: the mutations
  // t90-infinity-token-canonical-spelling-unread and t90-nan-literal-canonical-spelling-unread,
  // EQUIVALENT (unobservable) since HOOKSENT.
  // A number (fVal): the datum the reader built, written by the writer (floatDv: the exact decimal
  // of the datum, its sign and pNxM, a zero by its sign), which reads back as that datum (fSame), so
  // "1.0", "1.00", "10e-1" and "1.0D" are one \dv, "1.0p53x11". Every fVal the reader builds is a
  // finite datum of its format (fNum's two classes below the threshold; fBuild), so floatDv's NaN and
  // past-the-largest arms are reached by none here, and spellOf's held \dv stands for totality alone.
  rule dvSpell(dvLitFloat(fVal(F)), R:KoreSort, H:DvHeld) => spellOf(floatDv(R, F), H)
  rule [t90-infinity-token-canonical-spelling]: dvSpell(dvLitFloat(fInf(Neg, N, M)), R:KoreSort, _)
    => fTextDv(R, #if Neg #then "-Infinity" #else "Infinity" #fi +String fSuf(N, M))
  rule [t90-nan-literal-canonical-spelling]: dvSpell(dvLitFloat(fNaN(N, M)), R:KoreSort, _)
    => fTextDv(R, "NaN" +String fSuf(N, M))
  // A literal of a thin format (fThin(Neg, M, E): p1xM inside thinBox; kk:t141-float-thin-formats,
  // settled, makes p1xM a format like any other; t525 (3), ieee-encoding). With one bit of precision a
  // finite datum has no trailing bits, so its sign, its format and its exponent code E decide it in
  // every model (t141 and t525 (3), as the match fThin/fThin reads it): E = 0 is the zero of the
  // written sign (t290-thin-written-sign), and E in 1 .. 2 emax is 2^(E - emax) with that sign
  // (fThinU: a datum S * 2^U, S = 1 or 2, has E = emax + U + S - 1). So the \dv is written as the
  // writer writes a number (floatDv): the sign, the exact decimal of 2^(E - emax) (fDecText(1, ..)),
  // or 0.0 at a zero, then p1xM. That text reads back as the same fThin: its rational is the datum
  // itself, which fThinAt classes exact, and its digits and exponent lie inside thinBox (|E - emax| <=
  // 2^16 at M <= 17). So "10.0e-1P1X8", "1.0P1X8" and "1.0p1x8" are one \dv, "1.0p1x8". Before it, the
  // literal fell to dvSpell's owise and was held as written, though its element is decided, so two
  // spellings of it were two terms in an end, the seen set and the finals set (R14B-01, R14C-02).
  // Alternative, a probe with no reading: t141-thin-format-canonical-spelling-unread (held as written).
  rule [t141-thin-format-canonical-spelling]: dvSpell(dvLitFloat(fThin(Neg, M, E)), R:KoreSort, _)
    => fTextDv(R, fThinText(Neg, M, E))
  // (fThin is built at 2 <= M <= 17 alone, thinBox, so fEmax is read inside its domain.)
  // A known limit, not a regression: the spelling of a far datum of p1x17 is long (2^-65534's exact
  // decimal has 65534 fractional digits, 2^65535's about 19700 digits), and such a text, given as a
  // start, does not finish inside the poll bound, on main as here (pre-land review r14, PL-03); so
  // the read-back argued above is shown by reading, and measured only where the text is shorter
  // (p1x2, p1x8, and p1x17 at E = 0 and E = emax).
  rule fThinText(Neg, M, E) => #if Neg #then "-" #else "" #fi +String #if E ==Int 0 #then "0.0" #else fDecText(1, E -Int fEmax(M)) #fi +String fSuf(1, M)
  // A literal at or above its format's overflow threshold (fOvf; a8's ruling with e1 of 2026-11-30,
  // recorded as KDFLOATCANON in HOOK-PLAN.md, from kk:t90-float-literal-forms (2)-(3)): every reading of the point out-of-range-literal is a
  // function of the literal's rational value and its format, never of its spelling, and the entry
  // rules spelling-distinct senses out. So the \dv is written in one spelling of that pair, the form
  // the writer gives a number (below): the rational's exact decimal expansion (a decimal rational has
  // a finite one), its sign, then pNxM. 1.0e39f, 10e38f and 1000000000000000000000000000000000000000f
  // are one \dv, 1000000000000000000000000000000000000000.0p24x8; the writer's text reads back as
  // the same fOvf. What the \dv denotes is fOvf's, unchanged. The alternative, the \dv held as the
  // source wrote it, as before, changes a printed form alone: the mutation
  // t90-out-of-range-canonical-spelling-unread, EQUIVALENT (unobservable) since HOOKSENT.
  rule [t90-out-of-range-canonical-spelling]: dvSpell(dvLitFloat(fOvf(Neg, N, M, D, X)), R:KoreSort, _)
    => fTextDv(R, #if Neg #then "-" #else "" #fi +String fOvfText(D, X) +String fSuf(N, M))
  // D * 10^X (D > 0) as its exact decimal: an integer as I.0 (fDecText at J = 0); else, the trailing
  // zeros of D cancelled against X first so that no spelling of one rational writes another string,
  // the integer part, a point and the -X fractional digits (fFrac), the last of them not 0.
  // Past the allowance (fOvfFar, below) the exact decimal is not written: one scientific spelling of
  // the same rational is (fSciText).
  // Cancelling zeros here only decreases the magnitude of a negative scale.
  // A Float literal kore.k does not compute (fSome of ticketFloatFormat: a format outside the host's
  // box, a thin format past thinBox; fFmtTk, fTkDat, fThinAt's owise) whose element a ruling decides
  // with no datum computed on the host is written in that element's one spelling, as every other
  // decided class is (a8's ruling of 2026-12-10, one spelling per decided element; a8's ruling on
  // PL-01 of the pre-land review r14, 2026-12-14). It is read from the reader's own parse of the held
  // text (fLit, re-read), so the speller sees the parts the reader saw:
  //   - the NaN token: kk:t141-float-thin-formats (settled; (2), (4)) gives a NaN literal at every
  //     format of positive fields, and kk:t90-float-literal-forms (3) makes every NaN literal of one
  //     format one element whatever its spelling: written NaN and pNxM, as
  //     t90-nan-literal-canonical-spelling writes one at a format kore.k computes;
  //   - the token Infinity: t141 (2), and kk:t144-float-comparisons's decided ends (registry row
  //     float-infinity-token-order): one value per sign and format, written [-]Infinity and pNxM, as
  //     t90-infinity-token-canonical-spelling writes one;
  //   - a number D * 10^X: t90 (2), its rational rounded to the nearest datum of its format, classed
  //     by the reader's own format-generic integer tests (fClass: below half the least datum, a
  //     datum, nearer one datum, a tie, at or above the threshold), which are stated from N and emax
  //     in integers alone and build no host datum. A zero (D = 0, or fcZero): the zero of its written
  //     sign (kk:t290-float-literal-neg-zero's decided written-sign; t290-thin-written-sign at a thin
  //     format), 0.0 or -0.0, then pNxM. A datum, or the one datum nearest (fcExact, fcInexact):
  //     S * 2^U, with U the least bit's exponent at q's magnitude, max(floor(log2 q) - N + 1, minE),
  //     and S = fRound(q, U), as fBuildQ and fThinU take them, written as the writer writes a number:
  //     its sign, the datum's exact decimal (fOdd, fDecText), pNxM. That text names the datum itself,
  //     so it is read back as the same parts' class fcExact at the same format and spelled the same.
  //     A tie at N >= 2: t90 (3)'s settled ties-to-even (fEven, as t90-midway-ties-to-even reads it),
  //     the zero of the written sign where the even neighbour is 0. At or above the threshold T at
  //     N >= 2, and above it at N = 1: t90's decided overflow-to-infinity (kk:t90-float-literal-forms
  //     (3): q past T rounds, to nearest, beyond the largest datum whichever way a tie at T goes),
  //     written as an fOvf is (the rational's exact decimal, fOvfText), so its spellings of one
  //     rational are one term; it and the token Infinity of its sign and format are two terms of one
  //     element, as at a format kore.k computes (dvSpell's comment, kore-hooks.k).
  // Held as written, and why: (a) at N = 1, a tie, and a literal at the threshold T itself (M >= 2;
  // T = 3 * 2^(emax - 1), midway between the largest datum 2^emax and 2^(emax + 1)), which fThinAt
  // leaves unread inside thinBox too: kk:t141-float-thin-formats's statement leaves "a tie between two
  // data at p = 1" unruled, and t90 (3)'s ties-to-even names neither neighbour there (both have the
  // significand 1), the tie at T included; no other entry rules it, so the element is open and the
  // literal keeps its spelling (fThinTie, below); (b)
  // an unread scale (fcScaleLimit, the reader's own bound on a power of ten); (c) a number at a format
  // past fSpellBox, whose datum is decided but whose integers (2^emax, 2^N, the datum's decimal)
  // kore.k does not build there: a limit of kore.k, as the host's box is (M <= 20, emax = 2^19 - 1;
  // N <= 65536). Any other fSome (ticketFloatRange, under t90's reading rest alone) is held by
  // dvSpell's owise. Alternatives, probes with no reading: t141-uncomputed-nan-spelling-unread,
  // t141-uncomputed-infinity-spelling-unread, t90-uncomputed-number-spelling-unread (each held as the
  // source wrote it, as before).
  rule dvSpell(dvLitFloat(fSome(T)), R:KoreSort, H:DvHeld) => fSomeSpell(R, fLit(heldText(H), fSufAt(heldText(H))), H)
    requires T ==String ticketFloatFormat()
  rule [t141-uncomputed-nan-canonical-spelling]: fSomeSpell(R:KoreSort, dvLitFPar(fpNaN(N, M)), _)
    => fTextDv(R, "NaN" +String fSuf(N, M))
  rule [t141-uncomputed-infinity-canonical-spelling]: fSomeSpell(R:KoreSort, dvLitFPar(fpInf(Neg, N, M)), _)
    => fTextDv(R, fSgnText(Neg) +String "Infinity" +String fSuf(N, M))
  rule fSomeSpell(R:KoreSort, dvLitFPar(fpNum(Neg, D, X, N, M)), H:DvHeld) => fOutSpell(R, Neg, D, X, N, M, H)
  rule fSomeSpell(_, _, H:DvHeld) => heldPat(H) [owise]
  rule [t90-uncomputed-zero-canonical-spelling]: fOutSpell(R:KoreSort, Neg, D, _, N, M, _)
    => fTextDv(R, fSgnText(Neg) +String "0.0" +String fSuf(N, M))
    requires D ==Int 0
  rule fOutSpell(R:KoreSort, Neg, D, X, N, M, H:DvHeld) => fOutBy(fClass(D, X, N, M), R, Neg, D, X, N, M, H)
    requires D >Int 0 andBool fSpellBox(N, M)
  rule fOutSpell(_, _, _, _, _, _, H:DvHeld) => heldPat(H) [owise]
  rule fOutBy(fcZero, R:KoreSort, Neg, _, _, N, M, _) => fTextDv(R, fSgnText(Neg) +String "0.0" +String fSuf(N, M))
  rule [t90-uncomputed-number-canonical-spelling]: fOutBy(C, R:KoreSort, Neg, D, X, N, M, _)
    => fTextDv(R, fSgnText(Neg) +String fNearText(false, D, X, N, M) +String fSuf(N, M))
    requires C ==K fcExact orBool C ==K fcInexact
  rule fOutBy(fcTie, R:KoreSort, Neg, D, X, N, M, _) => fTextDv(R, fSgnText(Neg) +String fNearText(true, D, X, N, M) +String fSuf(N, M))
    requires N >=Int 2
  rule fOutBy(fcRange, R:KoreSort, Neg, D, X, N, M, _) => fTextDv(R, fSgnText(Neg) +String fOvfText(D, X) +String fSuf(N, M))
    requires N >=Int 2 orBool notBool fThinTie(D, X, M)
  rule fOutBy(_, _, _, _, _, _, _, H:DvHeld) => heldPat(H) [owise]
  rule fNearText(T, D, X, N, M) => fNearQ(T, D *Int (10 ^Int X), 1, N, M) requires X >=Int 0
  rule fNearText(T, D, X, N, M) => fNearQ(T, D, 10 ^Int (0 -Int X), N, M) requires X <Int 0
  rule fNearU(A, B, N, M) => maxInt(fLog2Q(A, B) -Int N +Int 1, fMinE(N, M))
  rule fNearQ(false, A, B, N, M) => fNearS(fRound(A, B, fNearU(A, B, N, M)), fNearU(A, B, N, M))
  rule fNearQ(true, A, B, N, M) => fNearS(fEven(fRound(A, B, fNearU(A, B, N, M))), fNearU(A, B, N, M))
  rule fNearS(S, U) => fOdd(S, U) requires S >Int 0
  rule fNearS(_, _) => "0.0" [owise]
  rule fSgnText(Neg) => #if Neg #then "-" #else "" #fi
  // At N = 1 and M >= 2, whether q = D * 10^X is T = 3 * 2^(emax - 1). For X > 0, 5^X divides q and
  // not T, so no; for X < 0, q = T needs D >= 10^-X, so 10^-X is built only below D's own size.
  rule fThinTie(D, X, M) => D ==Int 3 *Int (2 ^Int (fEmax(M) -Int 1)) requires M >=Int 2 andBool X ==Int 0
  rule fThinTie(D, X, M) => D ==Int 3 *Int (2 ^Int (fEmax(M) -Int 1)) *Int (10 ^Int (0 -Int X))
    requires M >=Int 2 andBool X <Int 0 andBool lengthString(Int2String(D)) >Int 0 -Int X
  rule fThinTie(_, _, _) => false [owise]
  // The box inside which the speller builds its integers: emax = 2^(M-1) - 1 up to 2^19 - 1 and N up
  // to 2^16, so that 2^(emax + N), 10^|X| (bounded by fClass's own scale test) and the datum's
  // decimal stay far within the host's 2^24-bit Int results (hostIntBits).
  rule fSpellBox(N, M) => N >=Int 1 andBool M >=Int 1 andBool N <=Int 65536 andBool M <=Int 20
  // An fOvf whose exact decimal needs a power of ten past the allowance (fOvfFar): fOvfText builds
  // 10^X at X >= 0 (the integer D * 10^X) and 10^|X'| at X < 0 (fFrac), with X' the scale once D's
  // trailing zeros are cancelled. One element is written in one spelling, and that spelling must
  // denote it under every reading of the point out-of-range-literal (a8's corrected ruling on
  // PRE-HS2-02 of the review r16/pre-hostsize2, 2026-12-14; DECISIONS Q20 (a), SCHEMA 2.3 "A final's
  // spelling"). Every reading of that point is a function of the literal's rational value and its
  // format alone (kk:t90-float-literal-forms (2)-(3); the entry rules spelling-distinct senses out),
  // so a spelling of the same rational and format names the same element under each of them; the
  // token Infinity would name it under overflow-to-infinity only (and through kk:t144's own point),
  // so it is not written. Past the allowance the spelling is the rational's canonical scientific one,
  // read from the reader's own parse (D, X; fSciText): D's trailing zeros cancelled, its first digit,
  // a point, its other digits (0 where it has none), e, the decimal exponent E = X + digits(D) - 1
  // with its sign always written (+ or -), then the sign before it all and pNxM after. Each string is
  // in both of t90's literal forms (1) (a point with a digit on each side, a signed exponent, N and M
  // positive). So 1.0e1000000001p53x11, 10.0e1000000000p53x11 and 1e1000000001p53x11 are one \dv,
  // 1.0e+1000000001p53x11, and 12.50e1000000000p53x11 is 1.25e+1000000001p53x11. No power is built:
  // the digits are D's decimal string, which fClass already read. The text read back parses to
  // another (D, X) of the same rational (10 and E - 1 for 1.0e+E), whose E and cancelled digits are
  // the same, so it is the same fOvf and is spelled the same; it is far by the same test. The test
  // reads only what every spelling of one rational shares, so two spellings of it are never split
  // across the allowance: the decimal exponent E = X + digits(D) - 1 (floor(log10 q)), which bounds
  // 10^X at X >= 0 (10^X <= 10^E < 2^(4E) at E > 0), and X', which is the same for every spelling
  // (D' * 10^X' with D' not a multiple of 10, or X' = 0 where q is an integer). Inside the allowance
  // the exact decimal is written as before (t90-out-of-range-canonical-spelling). At the uncomputed
  // formats (fOutBy, inside fSpellBox, emax <= 2^19 - 1) a far q >= 10^E > 2^(2^24) is above the
  // thin tie at T (fThinTie), so no tie is read there.
  rule fOvfFar(D, X) => 4 *Int (X +Int lengthString(Int2String(D)) -Int 1) >Int hostIntBits()
    orBool 4 *Int (0 -Int fOvfScale(D, X)) >Int hostIntBits()
  rule fOvfScale(D, X) => fOvfScale(D /Int 10, X +Int 1) requires X <Int 0 andBool D =/=Int 0 andBool D %Int 10 ==Int 0
  rule fOvfScale(_, X) => X [owise]
  rule [t90-far-overflow-scientific-spelling]: dvSpell(dvLitFloat(fOvf(Neg, N, M, D, X)), R:KoreSort, _)
    => fTextDv(R, fSgnText(Neg) +String fSciText(D, X) +String fSuf(N, M)) requires fOvfFar(D, X) [priority(40)]
  rule [t90-uncomputed-far-overflow-scientific-spelling]: fOutBy(fcRange, R:KoreSort, Neg, D, X, N, M, _)
    => fTextDv(R, fSgnText(Neg) +String fSciText(D, X) +String fSuf(N, M)) requires fOvfFar(D, X) [priority(40)]
  // D > 0 here (fOvf and fOutBy's fcRange are built at D > 0), so S has a non-zero digit and L >= 0 is
  // the index of its last one: S's digits up to L are D with its trailing zeros cancelled.
  rule fSciText(D, X) => fSciS(Int2String(D), X)
  rule fSciS(S, X) => fSciBy(S, rfindChar(S, "123456789", lengthString(S) -Int 1), X)
  rule fSciBy(S, L, X) => substrString(S, 0, 1) +String "." +String #if L <=Int 0 #then "0" #else substrString(S, 1, L +Int 1) #fi
    +String "e" +String fExpText(X +Int lengthString(S) -Int 1)
  rule fExpText(E) => #if E <Int 0 #then "-" +String Int2String(0 -Int E) #else "+" +String Int2String(E) #fi
  rule fOvfText(D, X) => fDecText(D *Int (10 ^Int X), 0) requires X >=Int 0
  rule fOvfText(D, X) => fOvfText(D /Int 10, X +Int 1) requires X <Int 0 andBool D %Int 10 ==Int 0
  rule fOvfText(D, X) => fFrac(D, 0 -Int X) requires X <Int 0 andBool D %Int 10 =/=Int 0
  // Two Float literals of stated values matched: one element where they are one datum, the same
  // format (precisionFloat, exponentBitsFloat) and the same number (==Float, t144 (1), (2): the
  // numbers' equality, and no NaN reaches fVal) of the same sign (signFloat, 1532-1536: ==Float
  // equates the two zeros, 1638, which are two data, the zero of each written sign by t290's
  // written-sign); else apart, literals of different values being apart (t405 [ruling.kore] (3)).
  // Never by host ==K, which t90 (3) leaves no ground for.
  rule dvMatchBy(false, dvLitFloat(fVal(A)), dvLitFloat(fVal(B))) => #if fSame(A, B) #then matched(.Map) #else apart #fi [priority(40)]
  rule fSame(A, B) => precisionFloat(A) ==Int precisionFloat(B) andBool exponentBitsFloat(A) ==Int exponentBitsFloat(B) andBool A ==Float B
                      andBool (signFloat(A) ==Bool signFloat(B))   // bracketed: BOOL's ==Bool is below andBool

  // The Float case of litOf and dvRead (as STRSLICE's String case, tried first). A sort whose hook
  // is FLOAT.Float carries no other hook (hookIs), so it is neither String's sort, nor Bytes's, nor a
  // token sort with no hook; the three conjuncts state that, making this equation apart from
  // STRSLICE's, BYTESSLICE's and TOKENSLICE's litOf by complementary literals.
  rule litOf(At, S:KoreSort, L:KoreString) => floatLit(decodeLit(unquote(kstring(L))))
    requires domainSort(At, S, "FLOAT.Float") andThenBool notBool domainSort(At, S, "STRING.String")
             andThenBool notBool domainSort(At, S, "BYTES.Bytes") andThenBool notBool tokenSort(At, S) [priority(40)]   // andThenBool: BYTESSLICE's litOf states why
  rule dvRead(At, S:KoreSort) => true requires domainSort(At, S, "FLOAT.Float") [priority(40)]

  // The tickets of the Float points (native/TICKETS.toml).
  rule ticketFloatUnnamed()  => "unsupported:float-unnamed"
  rule ticketFloatForm()     => "unsupported:float-form"
  rule ticketFloatRound()    => "unsupported:float-round"
  rule ticketFloatRange()    => "unsupported:float-range"
  rule ticketFloatInfinity() => "unsupported:float-infinity"
  rule ticketFloatNaN()      => "unsupported:float-nan"
  rule ticketFloatFormat()   => "unsupported:float-format"
  rule fTk(fVal(_)) => ""
  rule fTk(fNaN(_, _)) => ticketFloatNaN()
  rule fTk(fInf(_, _, _)) => ticketFloatInfinity()
  rule fTk(fSome(T)) => T
  rule fTk(fThin(_, _, _)) => ticketFloatFormat()
  rule fTk(fMaybe(T)) => T
  rule fTk(fOvf(_, _, _, _, _)) => ""
  // A NaN literal as one operand of two, the other a datum kore.k holds as one element: a number, a NaN
  // literal or a token Infinity (FLOATNAN: atan2Float, maxFloat and minFloat at a NaN operand, whose
  // value no sentence states whatever the other operand is). A literal kore.k does not compute keeps
  // its own ticket.
  rule fNaNPair(A, B) => (fNaNLit(A) andBool fHeldDat(B)) orBool (fHeldDat(A) andBool fNaNLit(B))
  rule fNaNLit(fNaN(_, _)) => true
  rule fNaNLit(_) => false [owise]
  rule fHeldDat(fVal(_)) => true
  rule fHeldDat(fNaN(_, _)) => true
  rule fHeldDat(fInf(_, _, _)) => true
  rule fHeldDat(_) => false [owise]
  // A NaN literal beside a held datum of the same format (FLOATNAN3): the premise of the NaN rules of
  // +Float, -Float, *Float, /Float and ^Float (kk:t837-float-arith-nan-operand's nan-propagates) and of
  // %Float (t809's nan-operand-nan), each reading naming "the operands' format" (k-rust-a8's ruling (2)
  // of 2026-12-01); the declaration readings at a NaN take fNaNPair, no format premise. fDatP and
  // fDatE give a held datum's precision and exponent
  // width, 0 at any other, so the test is defined at every pair.
  rule fNaNOne(A, B) => fNaNPair(A, B) andBool fDatP(A) ==Int fDatP(B) andBool fDatE(A) ==Int fDatE(B)
  rule fDatP(fVal(F)) => precisionFloat(F)
  rule fDatP(fNaN(N, _)) => N
  rule fDatP(fInf(_, N, _)) => N
  rule fDatP(_) => 0 [owise]
  rule fDatE(fVal(F)) => exponentBitsFloat(F)
  rule fDatE(fNaN(_, M)) => M
  rule fDatE(fInf(_, _, M)) => M
  rule fDatE(_) => 0 [owise]
  rule tLess(T1, T2) => T2 requires T1 ==String ""
  rule tLess(T1, T2) => T1 requires T1 =/=String "" andBool (T2 ==String "" orBool notBool T2 <String T1)
  rule tLess(T1, T2) => T2 requires T1 =/=String "" andBool T2 =/=String "" andBool T2 <String T1

  // The decoder of a Float literal, from its decoded text (kk:t90-float-literal-forms (1), (2)):
  // FLOAT-SYNTAX's three productions (domains.md:1495-1497) and the prose's form (1469-1476). Where
  // both read the string alike it is read: a mantissa with a decimal point and an integer part, or
  // with no sign and a fractional part; an exponent; a suffix f F d D or pNxM. Where they part
  // (t90's readings productions and prose-form): a mantissa with no point (1e3, digits alone), a
  // sign before a mantissa with no integer part (+.5): read by the reading that gives each a value,
  // t90's decided policy either-form-value (fNoPoint, fPointFrac); a field of 0: ticketFloatForm
  // (fFmtTk). A string of neither (+NaN, 1.0p24) is no literal (t90 (4)): dvLitNone.
  rule floatLit(decOk(T)) => fRead(fLit(T, fSufAt(T)))
  rule floatLit(decBad) => dvLitEsc
  // The suffix starts at the first p or P; with none, at the last character where it is f F d or D,
  // read by fLast ("" at the empty text); else at the end. The cases are apart by the index alone,
  // and every operand of their conditions is defined at every T.
  rule fSufAt(T) => fSufBy(T, fFirst(fFind(T, "p"), fFind(T, "P")))
  rule fSufBy(_, I) => I requires I >=Int 0
  rule fSufBy(T, I) => lengthString(T) -Int 1 requires I <Int 0 andBool fSufFD(fLast(T))
  rule fSufBy(T, I) => lengthString(T) requires I <Int 0 andBool notBool fSufFD(fLast(T))
  rule fSufFD(C) => C ==String "f" orBool C ==String "F" orBool C ==String "d" orBool C ==String "D"
  // findString at index 0, which is off the empty string's domain (H0b, intLit): -1 there, since no
  // character occurs in it, and findString's elsewhere. Its two cases are apart by S's emptiness.
  rule fFind(S, _) => -1 requires S ==String ""
  rule fFind(S, C) => findString(S, C, 0) requires S =/=String ""
  rule fFirst(A, B) => B requires A <Int 0
  rule fFirst(A, B) => A requires A >=Int 0 andBool (B <Int 0 orBool A <=Int B)
  rule fFirst(A, B) => B requires A >=Int 0 andBool B >=Int 0 andBool B <Int A
  rule fLit(T, I) => fFmt(substrString(T, 0, I), fmtOf(substrString(T, I, lengthString(T))))
  // The suffix: none, d or D binary64; f or F binary32; pNxM, either case, N bits of precision and
  // M of exponent (1484-1490).
  // Dispatched by Bool (fmtBy), so that its three cases are apart by their patterns.
  rule fmtOf(X) => fmtBy(X ==String "" orBool X ==String "d" orBool X ==String "D", X ==String "f" orBool X ==String "F", X)
  rule fmtBy(true, _, _) => fmt(53, 11)
  rule fmtBy(false, true, _) => fmt(24, 8)
  rule fmtBy(false, false, X) => fmtP(X)
  // pNxM: the suffix is cut at its x into three strings, each a substring that exists, and only
  // those are tested. The two cases of fmtPAt are apart by the one condition under which the cuts
  // exist (an x after the first character), so no test reads a substring of an index outside X;
  // where there is none, the suffix has no N and M (noFmt).
  rule fmtP(X) => fmtPAt(X, fFirst(fFind(X, "x"), fFind(X, "X")))
  rule fmtPAt(X, I) => fmtPN(substrString(X, 0, 1), substrString(X, 1, I), substrString(X, I +Int 1, lengthString(X)))
    requires I >=Int 1 andBool I <Int lengthString(X)
  rule fmtPAt(X, I) => noFmt requires notBool (I >=Int 1 andBool I <Int lengthString(X))
  rule fmtPN(P, N, M) => fmt(String2Int(N), String2Int(M))
    requires (P ==String "p" orBool P ==String "P") andBool fDigits(N) andBool fDigits(M)
  rule fmtPN(P, N, M) => noFmt
    requires notBool ((P ==String "p" orBool P ==String "P") andBool fDigits(N) andBool fDigits(M))
  // Every character a decimal digit, counted by the host (decimalChars: the ten digits' occurrences
  // sum to the length) in a fixed number of steps, where a scan took a step per character: a Float
  // literal kore.k writes in full (an fOvf, a datum of a wide format, a thin datum of p1x17, up to
  // about 65000 digits) is read back at every evaluation.
  rule fDigits(S) => S =/=String "" andBool decimalChars(S)
  // A string's first character and the rest after it, each "" at the empty string: total, its two
  // cases apart by S's emptiness, so a test of either is defined wherever it is read.
  rule fHead(S) => substrString(S, 0, 1) requires lengthString(S) >Int 0
  rule fHead(S) => "" requires lengthString(S) <=Int 0
  rule fTail(S) => substrString(S, 1, lengthString(S)) requires lengthString(S) >Int 0
  rule fTail(S) => "" requires lengthString(S) <=Int 0
  rule fLast(S) => substrString(S, lengthString(S) -Int 1, lengthString(S)) requires lengthString(S) >Int 0
  rule fLast(S) => "" requires lengthString(S) <=Int 0
  // The format (1484-1490). kore.k calls the host's Float operations at every format whose two
  // fields are at least 2 and inside the host's box below (FLOATHOSTK, 2026-12-01; kore.k's reader and
  // writer are stated from the format's own emax, minE and precision since FLOATFMT-K: fOverT, fClassL,
  // fScale, fDatum, fSigOf). What the calls rely on is docs/FLOAT-CONTRACT.md (a8's ruling HOSTCLAIM,
  // amended 2026-12-15): section 1, every datum-valued operation rounds the exact real value once to
  // nearest-even into the target format, with no binary64 intermediate at any precision; section 2,
  // the exact box 2 <= P <= 16384, 2 <= E <= 17 for +, -, *, /, rem, int2float, rat2float, round,
  // float2int, ceil, floor, trunc, abs, neg, min, max, the comparisons, root and exact-power pow, and
  // the transcendental box P <= 1024 for exp, log, sin, cos, tan, asin, acos, atan, atan2, irrational
  // pow and high-degree root, HostRefused (a halt, no value) outside a box and Symbolic at a NaN
  // result or two formats; section 3, each hook's special values. In particular the reader's fDatum
  // (host Int2Float of a significand of at most N bits, then exact scalings by powers of two) builds a
  // datum exactly by section 3.2. (kayo gate6's host computed in binary64 and rounded again; it
  // misbuilt a datum just below a power of two at a format of 53 bits or fewer, R18FS-08: controls
  // c12461, c12463, c12464.) A field of 1 is a format like any other (kk:t141-float-thin-formats),
  // outside the contract's boxes (P >= 2, E >= 2): ticketFloatFormat there, a limit of kore.k's host,
  // not a point of the text. rootFloat keeps that ticket at every format but binary32 and binary64
  // (fBinFmt, a limit of kore.k's own now: section 3.6 states root in the exact box). A field of 0 is
  // where t90's readings part (the productions admit p0x0, the prose's N and M are positive):
  // ticketFloatForm. t90's decided policy picks prose-form there, no value; kore.k carries no \dv that
  // denotes nothing (litWhy, dvValue and the match would each need one), so the ticket stands at a
  // field of 0 wherever the literal's datum is needed: a hook's argument, a match, a one-value fact. A
  // bare literal that nothing reads is held as written (dvValue's owise, dvSpell's): by DECISIONS F7
  // (R4-ARITH-01) such a \dv lacks a literal sentence and is not stated empty, a pattern only the text's
  // sentences constrain, so kf(\dv("1.0p0x0")) under a constructor ends as the held start (c7714).
  // (kk:t442-float-nonpositive-format-field rules the Int fields of four operations, not a suffix: its
  // "Not ruled here".) The three cases are apart: both fields >= 2 inside the host's box, a field 0,
  // and the rest.
  // The host's box (T2HALT, 2026-12-12): N <= 16384 and M <= 17. Every host call at a format is
  // bounded in its fields, and a call past a bound does not reduce: it stays an unevaluated
  // application, which no [owise] of kore.k's catches, and the run halts with no Answer (OBLIGATIONS
  // T2). So the box is decided here, by integer constants alone (fEmax(M) is itself 2 ^Int (M - 1),
  // a host call), before any call at the format, and a format outside it answers ticketFloatFormat,
  // a limit of kore.k's host, as a field of 1 does. The bounds are docs/FLOAT-CONTRACT.md section 2's
  // exact box, 2 <= P <= 16384 and 2 <= E <= 17, every exact hook kore.k calls (the arithmetic, rem,
  // int2float, rat2float, round, the comparisons, min, max, maxValue and minValue, which the writer
  // reads at every datum, fBeyond) answering inside it as section 3 states and HostRefused outside;
  // the transcendentals' smaller box (P <= 1024) is kept by their own rules, which ask the host at
  // binary64 alone, and root's by fBinFmt. (Before the contract the same box was derived from krust's
  // measured limits: maxValueFloat at M <= 21, a rational rounded within an estimated 2^20 bits.)
  // kore.k's own Int work at the format (fOverT's 2^(emax - N), fScale's steps)
  // has about emax + N bits, far within the host's 2^24-bit Int results. The internal format of
  // fDatum, (N, fWideM(N, M)), stays in the box: log2Int(16384) + 2 = 16 <= 17. Measured on main
  // (T2HALT twins, kink-flow baselines): a zero ends at p2x17 to p2x20 and halts at p2x21 and p2x22
  // (R4-ARITH-02); 1e39450p53x18 and 1e-39470p53x18 end, and 1e78900p53x19 and 1e-78920p53x19 halt
  // on the host's refusal; 1.125p3x66 halts at depth 19 (R2C-01 B; fOverT asks 2 ^Int (2^65 - 4),
  // past the host's Int bound, before any FLOAT call); 1.5p15000x11
  // ends and 1.5p400000x11 passes the 10-minute bound. Past the box no host call is made: the reader
  // answers the format's ticket (fTkDat's fSome), and the speller (fSomeSpell, above) writes the
  // literal from kore.k's own integer tests alone, inside fSpellBox. Controls c7650-c7656.
  rule fHostBox(N, M) => N >=Int 2 andBool M >=Int 2 andBool N <=Int 16384 andBool M <=Int 17
  rule fFmtTk(N, M) => "" requires fHostBox(N, M)
  rule fFmtTk(N, M) => ticketFloatForm() requires N ==Int 0 orBool M ==Int 0
  rule fFmtTk(N, M) => ticketFloatFormat()
    requires N =/=Int 0 andBool M =/=Int 0 andBool notBool fHostBox(N, M)
  rule fSuf(N, M) => "p" +String Int2String(N) +String "x" +String Int2String(M)
  rule fTkDat(T) => fMaybe(T) requires T ==String ticketFloatForm()
  rule fTkDat(T) => fSome(T) requires notBool T ==String ticketFloatForm()
  rule fFmt(_, noFmt) => dvLitNone
  // A sign is the body's first character, read by fHead, which is "" at the empty body: so the two
  // cases are apart by one condition, every operand of which is defined at every B.
  rule fFmt(B, fmt(N, M)) => fBody(true, fHead(B) ==String "-", fTail(B), N, M)
    requires fHead(B) ==String "+" orBool fHead(B) ==String "-"
  rule fFmt(B, fmt(N, M)) => fBody(false, false, B, N, M)
    requires notBool (fHead(B) ==String "+" orBool fHead(B) ==String "-")
  // Infinity, after an optional sign; NaN, with none (1496-1497): the host reads the token kore.k
  // writes, with the suffix pNxM, at a format it computes.
  rule fBody(_, Neg, R, N, M) => dvLitFPar(fpInf(Neg, N, M)) requires R ==String "Infinity"
  rule fBody(false, _, R, N, M) => dvLitFPar(fpNaN(N, M)) requires R ==String "NaN"
  // The parse read (fRead): a token, a NaN token or a number, at the format's ticket (fFmtTk); any
  // other parse (dvLitNone) is itself. fLit stops at the parse so that the speller of a literal
  // kore.k does not compute (fSomeSpell, below) reads the same parts the reader did.
  rule fRead(dvLitFPar(fpInf(Neg, N, M))) => dvLitFloat(fInfAt(fFmtTk(N, M), Neg, N, M))
  rule fRead(dvLitFPar(fpNaN(N, M))) => dvLitFloat(fNaNAt(fFmtTk(N, M), N, M))
  rule fRead(dvLitFPar(fpNum(Neg, D, X, N, M))) => dvLitFloat(fDecAt(fFmtTk(N, M), Neg, D, X, N, M))
  rule fRead(D) => D [owise]
  rule fInfAt(T, Neg, N, M) => fInf(Neg, N, M) requires T ==String ""
  rule fInfAt(T, _, _, _) => fTkDat(T) requires notBool T ==String ""
  rule fNaNAt(T, N, M) => fNaN(N, M) requires T ==String ""
  rule fNaNAt(T, _, _) => fTkDat(T) requires notBool T ==String ""
  rule fBody(true, _, R, _, _) => dvLitNone requires R ==String "NaN"
  // Any other rest: cut at its first e or E (fFind, -1 at the empty rest), into the mantissa and
  // the exponent's text. fBodyAt's three cases are apart by the one condition under which the cuts
  // exist (an e after the first character), so no test reads a substring of an index outside R;
  // an e first, or none of R's characters before it, is no literal (dvLitNone).
  rule fBody(Sg, Neg, R, N, M) => fBodyAt(Sg, Neg, R, fFirst(fFind(R, "e"), fFind(R, "E")), N, M)
    requires R =/=String "Infinity" andBool R =/=String "NaN"
  rule fBodyAt(Sg, Neg, R, E, N, M) => fMant(Sg, Neg, substrString(R, 0, E), substrString(R, E +Int 1, lengthString(R)), N, M,
                                             fFind(substrString(R, 0, E), "."))
    requires E >Int 0 andBool E <Int lengthString(R)
  rule fBodyAt(Sg, Neg, R, E, N, M) => fMant(Sg, Neg, R, "0", N, M, fFind(R, ".")) requires E <Int 0
  rule fBodyAt(_, _, R, E, _, _) => dvLitNone requires E >=Int 0 andBool notBool (E >Int 0 andBool E <Int lengthString(R))
  // The mantissa and the exponent (a signed integer of one digit or more).
  // Digits, or a sign and then digits: fHead and fTail are defined at every X, "" at the empty one.
  rule fExpOk(X) => fDigits(X) orBool (lengthString(X) >Int 1 andBool (fHead(X) ==String "+" orBool fHead(X) ==String "-") andBool fDigits(fTail(X)))
  // The exponent's integer, dispatched by Bool (fExpBy) on the three forms fExpOk admits, each a
  // test defined at every X, so its cases are apart by their patterns and String2Int is applied
  // only to digits. At a text of none of the three, 0: no caller reads it there (fPoint reads fExp
  // only under fExpOk), and it is no literal's exponent; fExp is total without that precondition.
  rule fExp(X) => fExpBy(fDigits(X), fHead(X) ==String "+" andBool fDigits(fTail(X)), fHead(X) ==String "-" andBool fDigits(fTail(X)), X)
  rule fExpBy(true, _, _, X) => String2Int(X)
  rule fExpBy(false, true, _, X) => String2Int(fTail(X))
  rule fExpBy(false, false, true, X) => 0 -Int String2Int(fTail(X))
  rule fExpBy(false, false, false, _) => 0
  // The mantissa, at the index Pt of its point (-1 none). A point inside Mn: Mn is cut there into
  // its integer part and its fractional part, each a substring that exists, and only those are
  // tested (fPoint). The cases are apart by Pt, and each test of the parts is a Bool dispatched on
  // (fNoPoint, fPointInt, fPointFrac), every operand of which is defined at every Mn.
  rule fMant(_, Neg, Mn, X, N, M, Pt) => fNoPoint(fDigits(Mn) andBool fExpOk(X), Neg, Mn, X, N, M) requires Pt <Int 0
  rule fMant(Sg, Neg, Mn, X, N, M, Pt) => fPoint(Sg, Neg, substrString(Mn, 0, Pt), substrString(Mn, Pt +Int 1, lengthString(Mn)), X, N, M)
    requires Pt >=Int 0 andBool Pt <Int lengthString(Mn)
  rule fMant(_, _, Mn, _, _, _, Pt) => dvLitNone requires Pt >=Int 0 andBool notBool Pt <Int lengthString(Mn)
  // No point, digits: the productions' literal, not the prose's form. kk:t90-float-literal-forms's
  // point literal-forms is decided by policy (registry parameter float-literal-forms,
  // either-form-value, picks productions and prose-form): at a string of one form only, the reading
  // under which it has a stated value. Here that is productions: the digits as the mantissa, times
  // 10 to the exponent (domains.md:1478-1483), so 1e3 is 1000 and digits alone their integer.
  rule [t90-literal-forms-productions]: fNoPoint(true, Neg, Mn, X, N, M) => fDec(Neg, String2Int(Mn), fExp(X), N, M)
  rule fNoPoint(false, _, _, _, _, _) => dvLitNone
  rule fPoint(_, Neg, I, F, X, N, M) => fPointInt(fDigits(I) andBool fExpOk(X) andBool (F ==String "" orBool fDigits(F)), Neg, I, F, X, N, M)
    requires I =/=String ""
  rule fPoint(Sg, Neg, I, F, X, N, M) => fPointFrac(fDigits(F) andBool fExpOk(X), Sg, Neg, F, X, N, M) requires I ==String ""
  // A point, an integer part I: both read it, the fractional part F empty or digits.
  rule fPointInt(true, Neg, I, F, X, N, M) => fDec(Neg, String2Int(I +String F), fExp(X) -Int lengthString(F), N, M)
  rule fPointInt(false, _, _, _, _, _, _) => dvLitNone
  // No integer part, a fractional part: unsigned both read it; signed, the prose's form only, which
  // t90's decided policy (either-form-value, above) picks there: +.5 is 1/2 and -.5 is -1/2.
  rule fPointFrac(true, false, Neg, F, X, N, M) => fDec(Neg, String2Int(F), fExp(X) -Int lengthString(F), N, M)
  rule [t90-literal-forms-prose-form]: fPointFrac(true, true, Neg, F, X, N, M) => fDec(Neg, String2Int(F), fExp(X) -Int lengthString(F), N, M)
  rule fPointFrac(false, _, _, _, _, _, _) => dvLitNone
  // Why this part is computed in K (fClass, fClassQ, fBuild here; the writer fDatText below), when
  // HOOK-PLAN 6.2 (a) leaves a function to the host unless its entry shows a dispute inside it.
  // Reading a literal is a catalogue point: which strings are literals is t90's and t290's, and
  // which datum a decimal names is t90 (2) and (3)'s. There the implementations part: KCore's PROBE3
  // measured LLVM admitting an out-of-range literal as a finite value outside its format, krust
  // giving it +-Infinity or +0, and KCore's own reader giving it no value. So kore.k owns the
  // reading in K, and the host is handed only the integers of a datum the text states, with
  // ticketFloatRound (FLOAT-ROUND) and ticketFloatRange (FLOAT-RANGE) at the open points. Writing a
  // value back as its exact decimal (fDatText) is kore.k's own written form of a Float in a term,
  // not arithmetic.
  // The value (1478-1483; t90 (2)): the digits D times 10^X, the rational q, rounded to the nearest
  // value of the suffix's format. kore.k tests q before the host reads the literal (fClass, below):
  // where q is a datum or lies nearer one datum than any other, the text states the value, that
  // datum (fBuild), the largest value too where q lies between it and the rounding threshold T (the
  // largest value plus half its unit in the last place; t90 (3): every sense gives the largest value
  // there); where q is midway between two data, t90 (3) settles the value (a8, 2026-11-30): the one of
  // even significand (fTie, below); at or above T, t90's point out-of-range-literal, decided
  // overflow-to-infinity (fOvf, below). kk:t142-float-inexact-rounding's points are of Int2Float and
  // roundFloat, not of a literal. A zero: the zero of its written sign, kk:t290-float-literal-neg-zero's
  // decided written-sign (fZeroLit, below).
  rule fDec(Neg, D, X, N, M) => dvLitFPar(fpNum(Neg, D, X, N, M))
  rule fDecAt(T, Neg, D, X, N, M) => fThinDec(Neg, D, X, M)
    requires T =/=String "" andBool thinBox(D, X, N, M)
  rule fDecAt(T, _, D, X, N, M) => fTkDat(T) requires T =/=String "" andBool notBool thinBox(D, X, N, M)
  // t525 (3), ieee-encoding. With one precision bit and M >= 2, the
  // positive finite values are exactly 2^e at codes e + emax from
  // 1 through 2*emax. Keep the host Float out of this comparison.
  // Bound each integer operand well within hostIntBits even after
  // scaling by 2^emax and multiplying by the denominator (M <= 17).
  rule [t525-thin-decimal-ieee-encoding]: thinBox(D, X, N, M) => N ==Int 1 andBool M >=Int 2 andBool M <=Int 17
    andBool absInt(X) <=Int 65536 andBool lengthString(Int2String(D)) <=Int 65536
  rule fThinDec(Neg, D, _, M) => fThinZero(Neg, M) requires D ==Int 0
  rule fThinDec(Neg, D, X, M) => fThinQ(Neg, D *Int (10 ^Int X), 1, M) requires D >Int 0 andBool X >=Int 0
  rule fThinDec(Neg, D, X, M) => fThinQ(Neg, D, 10 ^Int (0 -Int X), M) requires D >Int 0 andBool X <Int 0
  rule fThinQ(Neg, A, B, M) => fThinAt(fClassQ(A, B, 1, M), Neg, A, B, M)
  // t290's written sign distinguishes the two zeros, including underflow.
  rule [t290-thin-written-sign]: fThinZero(Neg, M) => fThin(Neg, M, 0)
  rule fThinAt(fcZero, Neg, _, _, M) => fThinZero(Neg, M)
  // t90 (2). Above half the least datum and below overflow, with
  // ties excluded, q rounds uniquely to S * 2^U. S is 1 or 2,
  // so the exponent is U + S - 1 even across a power of two.
  rule fThinAt(C, Neg, A, B, M) => fThinU(Neg, A, B, M, maxInt(fLog2Q(A, B), fMinE(1, M)))
    requires C ==K fcExact orBool C ==K fcInexact
  rule fThinU(Neg, A, B, M, U) => fThin(Neg, M, fEmax(M) +Int U +Int fRound(A, B, U) -Int 1)
  rule fThinAt(_, _, _, _, _) => fSome(ticketFloatFormat()) [owise]
  rule fDecAt(T, Neg, D, _, N, M) => fZeroLit(Neg, N, M) requires T ==String "" andBool D ==Int 0
  rule fDecAt(T, Neg, D, X, N, M) => fNum(fClass(D, X, N, M), Neg, D, X, N, M) requires T ==String "" andBool D >Int 0
  rule fNum(fcExact, Neg, D, X, N, M) => fVal(fBuild(Neg, D, X, N, M))
  rule fNum(fcInexact, Neg, D, X, N, M) => fVal(fBuild(Neg, D, X, N, M))
  // Unlike a format outside fHostBox, an unread scale can have the same
  // format and value as a computed datum. Keep the ticket in litWhy too,
  // so the generic literal match cannot conclude that the two are apart.
  rule fNum(fcScaleLimit, _, _, _, _, _) => fMaybe(ticketFloatFormat())
  rule dvValue(dvLitFloat(fMaybe(T)), _, _) => evStop(unsupported(T)) requires T ==String ticketFloatFormat()
  // The datum, built on the host from integers (kink admits no token-creating hook into a hooked
  // sort, so STRING.string2token at Float is not called): q * 2^-U rounded to the nearest integer S
  // (q is no tie here, so the nearest is one integer: floor(q * 2^-U + 1/2)), S * 2^U being the
  // nearest datum (S <= 2^N; at most the largest value, q being in range), built by fDatum.
  // fDatum(S, U, N, M), S * 2^U a datum of (N, M) and |S| <= 2^N: Int2Float(S) is exact where S is a
  // datum, at most N bits and at most the largest value, which holds at every S where 2^N <= 2^emax,
  // that is where N <= emax; and the scaling by 2^U is exact (fScale). Where N > emax (as p20x4, emax
  // 7), S may lie past the format's range though S * 2^U does not (1.5p20x4 is 3 * 2^19 times 2^-20),
  // so S is converted and scaled in (N, W), W = max(M, log2Int(N) + 2), whose emax 2^(W-1) - 1 >= N
  // holds every such S, and whose data hold every datum of (N, M) (the same precision, a wider
  // exponent); the datum is read back by roundFloat, which at a datum of its format is that datum.
  // Where N <= emax and M >= 2, W is M itself (log2Int(N) + 2 <= M), and nothing is read back.
  rule fWideM(N, M) => maxInt(M, log2Int(N) +Int 2) requires N >Int 0
  rule fDatum(S, U, N, M) => fNarrow(fScale(Int2Float(S, N, fWideM(N, M)), U, N, fWideM(N, M)), N, M, fWideM(N, M)) requires N >Int 0
  rule fNarrow(F, _, M, W) => F requires W ==Int M
  rule fNarrow(F, N, M, W) => roundFloat(F, N, M) requires W =/=Int M andBool N >Int 0 andBool M >Int 0
  rule fBuild(Neg, D, X, N, M) => fBuildQ(Neg, D *Int (10 ^Int X), 1, N, M) requires X >=Int 0
  rule fBuild(Neg, D, X, N, M) => fBuildQ(Neg, D, 10 ^Int (0 -Int X), N, M) requires X <Int 0
  rule fBuildQ(Neg, A, B, N, M) => fBuildU(Neg, A, B, maxInt(fLog2Q(A, B) -Int N +Int 1, fMinE(N, M)), N, M)
  rule fBuildU(Neg, A, B, U, N, M) => fDatum(#if Neg #then 0 -Int fRound(A, B, U) #else fRound(A, B, U) #fi, U, N, M)
  rule fRound(A, B, U) => (A *Int (2 ^Int (1 -Int U)) +Int B) /Int (2 *Int B) requires U <=Int 0 andBool B =/=Int 0
  rule fRound(A, B, U) => (2 *Int A +Int B *Int (2 ^Int U)) /Int (B *Int (2 ^Int (U +Int 1))) requires U >Int 0 andBool B =/=Int 0
  // fScale(F, U, N, M): F * 2^U, F and F * 2^U data of (N, M), so every intermediate, between them in
  // magnitude and in its least bit, is one too and each step is exact. A step multiplies or divides
  // by 2^K, K at most emax = 2^(M-1) - 1, the format's largest power of two (a datum of one bit), so
  // its Int2Float is exact at every format with M >= 2 (emax >= 1, so each step moves U). At M = 1
  // (emax = 0) no power of two but 1 is a datum, so no step can be taken in the format: F is read in
  // (N, 2), whose data hold every datum of (N, 1) (each below 2, a multiple of 2^(2-N); (N, 2)'s minE
  // is 1 - N and its largest value 4 - 2^(2-N) >= 2), scaled there, and the result, a datum of (N, 1), read back by roundFloat, which at a datum of
  // its format is that datum.
  rule fScale(F, U, _, _) => F requires U ==Int 0
  rule fScale(F, U, N, M) => fScale(F *Float Int2Float(2 ^Int minInt(U, fEmax(M)), N, M), U -Int minInt(U, fEmax(M)), N, M)
    requires U >Int 0 andBool M >=Int 2 andBool N >Int 0
  rule fScale(F, U, N, M) => fScale(F /Float Int2Float(2 ^Int minInt(0 -Int U, fEmax(M)), N, M), U +Int minInt(0 -Int U, fEmax(M)), N, M)
    requires U <Int 0 andBool M >=Int 2 andBool N >Int 0
  rule fScale(F, U, N, M) => roundFloat(fScale(roundFloat(F, N, 2), U, N, 2), N, M) requires U =/=Int 0 andBool M <Int 2 andBool N >Int 0 andBool M >Int 0
  // Midway between two data (fcTie): kk:t90-float-literal-forms (3), settled (a8, 2026-11-30, read
  // with kk:t537-rat2float-nearest (4)): "rounded to the nearest possible value in a floating-point
  // type represented like an IEEE754 floating-point type" (1481-1483) is rounding to nearest with ties
  // to even, so the literal names the one of the two data whose significand's last bit is 0:
  // 9007199254740993.0 (2^53 + 1) is 2^53 and 9007199254740995.0 (2^53 + 3) is 2^53 + 4. At the
  // tie, q * 2^-U is k + 1/2 and fRound gives k + 1, the neighbour of larger magnitude; the even one
  // of k and k + 1 is fRound minus its last bit (fEven). Where that is 0 (q midway between 0 and the
  // least datum 2^minE), the value is 0 and which zero is t290's point, read by fZeroLit as at any
  // literal of value 0 (t90 (3)); else the datum S * 2^U of the literal's sign, built as fBuildU builds
  // one. A tie at T is fcRange, not this case. Rule t90-midway-ties-to-even; alternatives: the tie to
  // the neighbour of larger magnitude (float-literal-tie-host-read) and the zero of a midway literal
  // built unsigned (t90-midway-zero-sign-dropped).
  rule [t90-midway-ties-to-even]: fNum(fcTie, Neg, D, X, N, M) => fTie(Neg, D, X, N, M)
  rule fTie(Neg, D, X, N, M) => fTieQ(Neg, D *Int (10 ^Int X), 1, N, M) requires X >=Int 0
  rule fTie(Neg, D, X, N, M) => fTieQ(Neg, D, 10 ^Int (0 -Int X), N, M) requires X <Int 0
  rule fTieQ(Neg, A, B, N, M) => fTieU(Neg, A, B, maxInt(fLog2Q(A, B) -Int N +Int 1, fMinE(N, M)), N, M)
  rule fTieU(Neg, A, B, U, N, M) => fTieBy(fEven(fRound(A, B, U)) ==Int 0, Neg, fEven(fRound(A, B, U)), U, N, M)
  rule fEven(S) => S -Int (S %Int 2)
  rule fTieBy(true, Neg, _, _, N, M) => fZeroLit(Neg, N, M)
  rule fTieBy(false, Neg, S, U, N, M) => fVal(fDatum(#if Neg #then 0 -Int S #else S #fi, U, N, M))
  // At or above the rounding threshold T (fcRange): kk:t90-float-literal-forms's point
  // out-of-range-literal, ruled overflow-to-infinity (a8, KDT90): the literal sentence's "rounded to
  // the nearest possible value in a floating-point type represented like an IEEE754 floating-point
  // type" (1481-1483) read as IEEE 754's rounding to nearest at the suffix's format, under which a
  // magnitude at or above T overflows to the infinity of the rational's sign, a value of the format
  // (1541; the second production names it, 1496). So the literal names that infinity: fOvf, its
  // written sign and its format. fClass decides T in integers before any host call; no datum is
  // built. 1.0e400 (binary64) names binary64's positive infinity, -1.0e400 its negative one, and
  // 2^128 at p24x8 binary32's positive infinity. The registry row float-literal-above-range decides
  // overflow-to-infinity, so a run with no hypothesis takes it (KDEFAULTS); strict mode leaves the
  // point open, and an end that turns on it is open there. Alternative: the reading rest, one datum of the format per
  // interpretation, none named (t90-out-of-range-literal-rest-taken: fSome(ticketFloatRange())).
  rule [t90-out-of-range-overflow-to-infinity]: fNum(fcRange, Neg, D, X, N, M) => fOvf(Neg, N, M, D, X)
  // Nearer 0 than any datum (fClass): the value 0, so which zero is t290's point as at a zero
  // literal (fDecAt), read by the same rule.
  rule fNum(fcZero, Neg, _, _, N, M) => fZeroLit(Neg, N, M)
  // A literal of value 0 (a zero literal, or one nearer 0 than any datum): which zero it names is
  // kk:t290-float-literal-neg-zero's point, decided written-sign as a departure (registry parameter
  // float-zero-literal-sign, the evaluating backend's measured sense): the zero of its written sign,
  // -0.0 the negative zero, 0.0 and +0.0 the positive one. The negative zero is built on the host as
  // --Float of the positive one, which 1554 states at binary64 and t143's decided neg-flip-zero at
  // binary32. Alternative: t290's rest, t290-rest-taken.
  rule [t290-written-sign]: fZeroLit(Neg, N, M) => fVal(#if Neg #then --Float Int2Float(0, N, M) #else Int2Float(0, N, M) #fi) requires N >Int 0 andBool M >Int 0

  // Where a positive rational A / B lies in a format of N bits of precision and M of exponent (IEEE
  // 754's binary formats, kk:t140-float-ieee-references), at every format of positive fields
  // (kk:t141-float-thin-formats): emax = 2^(M-1) - 1, the least bit's exponent minE = 2 - emax - N
  // (the subnormals included). Where q overflows (fOverT, below: at or above the rounding threshold T,
  // the largest value plus half its unit in the last place, where the largest value is normal),
  // fcRange (t90 (3)'s point out-of-range-literal); between the largest value and T, q is nearer the
  // largest value than any datum, fcInexact (by the test below).
  // Below half the least datum 2^minE, fcZero: q is
  // nearer 0 than any datum, so t90 (2) states 0, the literal's sign choosing the zero (t290's
  // decided written-sign, registry parameter float-zero-literal-sign; t90's row
  // float-literal-above-range: "Below the smallest subnormal the text gives 0"); at half of it q is
  // midway between 0 and 2^minE (fcTie), and above, nearer 2^minE (fcInexact, built as the datum
  // 2^minE). Else, with U the exponent of the least bit of a datum at
  // q's magnitude, max(floor(log2 q) - N + 1, minE), q is a datum (fcExact) where q * 2^-U is an
  // integer, midway between two (fcTie) where q * 2^(1-U) is one and q * 2^-U is not, and else
  // nearer one datum than any other (fcInexact). fClass reads a literal's D * 10^X, first by its
  // digits' count L = X + (D's digits), so 10^(L-1) <= q < 10^L, against the format's own range, so
  // that no power of ten past it is built (fClassL): since 2^3 < 10, 10^K >= 2^(3K) at K >= 0. Where
  // 3(L-1) > emax, q >= 2^(emax+1), above T at every format (T < 2^(emax+1); at M = 1, T < 2), so
  // fcRange. Where 3L < minE (so L <= 0, minE <= 1), q < 2^(3L) <= 2^(minE-1), below half the least
  // datum, where fClassQ's class is one at every q (fcZero where the format has a positive datum, and
  // fcRange at p1x1, whose every positive q overflows; that one class lies below T at every other
  // format, T > 2^(minE-1)); so fClassQ is read at 2^(minE-2), a rational of that band whose powers
  // are of the format's size. Else q is read exactly within the host bound.
  // The digit count bounds the order of q but cannot bound -X if D is long.
  // For K > 0, 10^K < 2^(4K). Bound the power separately, before fClassQ,
  // fBuild, fTie or the overflow writer can ask for it. Only the underflow
  // shortcut needs no decimal power on either side of the reader (c7788).
  rule fClass(D, X, N, M) => fClassL(3 *Int (X +Int lengthString(Int2String(D)) -Int 1) >Int fEmax(M),
                                     3 *Int (X +Int lengthString(Int2String(D))) <Int fMinE(N, M),
                                     4 *Int absInt(X) <=Int hostIntBits(), D, X, N, M)
  // The first test decides the range with no power built, whatever X's size and sign: D > 0 has
  // lengthString(Int2String(D)) digits, so D >= 10^(digits - 1) and q = D * 10^X >= 10^(L-1) >=
  // 2^(3(L-1)) >= 2^(emax+1) > T, at a negative X too. So the scale bound (the third test) does not
  // bear on it: fcRange, t90's decided overflow-to-infinity, read without 10^X (c7786; a8's r16
  // ruling N3-debt: a host bound excuses a ticket only where the run needs the datum). The class is
  // read without 10^X; the speller writes such an fOvf's exact decimal only where the power it
  // builds (10^X, or fFrac's 10^|X'|) is inside the allowance, and the scientific spelling of the
  // same rational past it (fOvfFar, fSciText, above), so no path from this rule builds a power past
  // the allowance.
  // A zero mantissa never reaches fClass (fDecAt and fOutSpell read D = 0 first); it keeps the
  // scale's own reading.
  rule [t90-range-by-digit-count]: fClassL(true, _, _, D, _, _, _) => fcRange requires D >Int 0
  rule fClassL(true, _, S, D, _, _, _) => #if S #then fcRange #else fcScaleLimit #fi requires D <=Int 0
  rule fClassL(false, true, _, _, _, N, M) => fClassQ(1, 2 ^Int (2 -Int fMinE(N, M)), N, M) requires 2 -Int fMinE(N, M) >=Int 0
  rule fClassL(false, false, false, _, _, _, _) => fcScaleLimit
  rule fClassL(false, false, true, D, X, N, M) => fClassQ(D *Int (10 ^Int X), 1, N, M) requires X >=Int 0
  rule fClassL(false, false, true, D, X, N, M) => fClassQ(D, 10 ^Int (0 -Int X), N, M) requires X <Int 0
  rule fEmax(M) => 2 ^Int (M -Int 1) -Int 1 requires M >=Int 1
  rule fMinE(N, M) => 3 -Int (2 ^Int (M -Int 1)) -Int N requires M >=Int 1
  // Dispatched by Bool (fClassAbove, fClassBelow): the test below the least bit, a power 2^(1-minE)
  // (minE <= 1 at every format of positive fields, so the power is defined), is read only where q
  // does not overflow, so no andBool holds it after the test that decides.
  // The overflow test (t90's out-of-range-literal, decided overflow-to-infinity; registry row
  // float-literal-above-range): q overflows where its rounding to nearest, ties to even, at the
  // format's precision N with the exponent unbounded exceeds the largest finite datum MAX (IEEE 754's
  // overflow). It is stated from the format's own emax = 2^(M-1) - 1 and N, in integers, with no power
  // of a negative exponent (fGeQC), at every format of positive fields:
  //   - M >= 2 (emin = 1 - emax <= emax, so MAX is normal): MAX = (2^N - 1) * 2^(emax-N+1), the next
  //     value of precision N above it 2^(emax+1), and T = MAX + 2^(emax-N) = (2^(N+1) - 1) * 2^(emax-N)
  //     their midpoint. MAX's significand 2^N - 1 is odd, so a tie at T goes to 2^(emax+1), past MAX:
  //     q >= T, T included (t90 (3)). q in (MAX, T) is nearer MAX than any other datum and rounds to
  //     MAX at the precision too, so it is fcInexact below and read as MAX.
  //   - M = 1 (emax = 0 < emin = 1: no normal datum; kk:t141-float-thin-formats, a format like any
  //     other): the finite data are the subnormal k * 2^minE, k < 2^(N-1), minE = 2 - N. At N >= 2 MAX
  //     = 2 - 2^(2-N) lies in [1, 2), where the grid of precision N is 2^(1-N): its significand there
  //     2^N - 2 is even, so the tie at T = MAX + 2^-N = (2^(N+1) - 3) * 2^-N goes to MAX, and q
  //     overflows where q > T, T excluded (the row's p2x1: above 1.25, 1.25 itself MAX). At N = 1
  //     (p1x1) MAX is a zero (kk:t525-float-bounds-no-positive-datum (5)), and every positive q rounds
  //     at precision 1 to a power of two above it: every positive q overflows (the row's every
  //     positive literal of p1x1).
  // The M = 1 data are kk:t525-float-bounds-no-positive-datum's point thin-format-finite-data,
  // decided ieee-encoding (registry parameter float-thin-format-finite-data): IEEE 754's binary
  // encoding at the format's widths, the all-ones exponent code kept for the infinities, which at
  // M = 1 is the one nonzero code, so the finite data are the zeros and the subnormals, and at N = 1
  // the zeros alone. The two M = 1 rules state the threshold from those data: the labelled rules
  // t525-thin-exponent-one-ieee-encoding and t525-p1x1-ieee-encoding-overflow. Under the reading
  // rest a thin format's data are unstated, and with them the threshold.
  rule fClassQ(A, B, N, M) => fClassAbove(fOverT(A, B, N, M), A, B, N, M)
  rule fOverT(A, B, N, M) => fOverTBy(M >=Int 2, A, B, N, M)
  rule fOverTBy(true, A, B, N, M) => fGeQC(A, B, 2 ^Int (N +Int 1) -Int 1, fEmax(M) -Int N) requires N +Int 1 >=Int 0
  rule [t525-thin-exponent-one-ieee-encoding]: fOverTBy(false, A, B, N, _) => A *Int (2 ^Int N) >Int (2 ^Int (N +Int 1) -Int 3) *Int B requires N >=Int 2
  rule [t525-p1x1-ieee-encoding-overflow]: fOverTBy(false, _, _, N, _) => true requires N <Int 2
  rule fGeQC(A, B, C, K) => A >=Int C *Int (2 ^Int K) *Int B requires K >=Int 0
  rule fGeQC(A, B, C, K) => A *Int (2 ^Int (0 -Int K)) >=Int C *Int B requires K <Int 0
  rule fClassAbove(true, _, _, _, _) => fcRange
  rule fClassAbove(false, A, B, N, M) => fClassBelow(A *Int (2 ^Int (1 -Int fMinE(N, M))) <Int B, A, B, N, M) requires 1 -Int fMinE(N, M) >=Int 0
  rule fClassBelow(true, _, _, _, _) => fcZero
  rule fClassBelow(false, A, B, N, M) => fUlpBy(fIntQ(A, B, 0 -Int maxInt(fLog2Q(A, B) -Int N +Int 1, fMinE(N, M))),
                                                fIntQ(A, B, 1 -Int maxInt(fLog2Q(A, B) -Int N +Int 1, fMinE(N, M))))
  rule fUlpBy(true, _) => fcExact
  rule fUlpBy(false, true) => fcTie
  rule fUlpBy(false, false) => fcInexact
  rule fIntQ(A, B, K) => (A *Int (2 ^Int K)) %Int B ==Int 0 requires K >=Int 0 andBool B =/=Int 0
  rule fIntQ(A, B, K) => A %Int (B *Int (2 ^Int (0 -Int K))) ==Int 0 requires K <Int 0 andBool B =/=Int 0
  // floor(log2(A / B)): log2Int(A) - log2Int(B), or one less (A in [2^a, 2^(a+1)), B in [2^b, 2^(b+1))).
  // E itself where A / B >= 2^E, else E - 1. The comparison is of integers on either side of E's
  // sign (fGeQ2), each case stating it by the one condition on E, so no comparison is read with a
  // power 2^E of a negative E, which ^Int leaves undefined.
  rule fLog2Q(A, B) => fLog2By(A, B, log2Int(A) -Int log2Int(B)) requires A >Int 0 andBool B >Int 0
  rule fLog2By(A, B, E) => fLog2At(E, fGeQ2(A, B, E))
  rule fLog2At(E, true) => E
  rule fLog2At(E, false) => E -Int 1
  rule fGeQ2(A, B, E) => A >=Int B *Int (2 ^Int E) requires E >=Int 0
  rule fGeQ2(A, B, E) => A *Int (2 ^Int (0 -Int E)) >=Int B requires E <Int 0

  // The writer. A number is written as its datum's exact decimal expansion (a dyadic rational has a
  // finite one): an integer part, a point, a fractional part, then pNxM, which both of t90's readings
  // read, and read as this datum with no rounding. (The host's own spelling, STRING.token2string at
  // Float, is not called: kink admits that hook at a token sort with no sort hook alone.) A zero is
  // written 0.0pNxM and the negative zero -0.0pNxM, which the reader reads back as that zero by
  // t290's decided written-sign (fZeroLit). A NaN and an infinity: their tickets (which NaN, and which value the token
  // names, are open). This spelling is kore.k's own written form, not arithmetic (why it is in K: the
  // note before the literal's value, above).
  rule fBeyond(F) => absFloat(F) >Float maxValueFloat(precisionFloat(F), exponentBitsFloat(F))
  rule floatDv(R:KoreSort, F) => floatDvBy(R, F, isNaN(F), fBeyond(F), F ==Float 0.0)
  // A host NaN (FLOATNAN3, k-rust-a8's ruling 4, decided with (a)): no point of the text. Every
  // producer of hFloat takes finite data where a sentence or a decided row states the value (negation,
  // absolute value, the four operations of finite operands and a nonzero divisor, rounding, a root,
  // conversions, max and min), none of which is a NaN, and dvValue hands the writer fVal data alone;
  // every NaN kore.k answers is its own (hNaNAny, hNaNLit, hDeclSilent). So the arm is a guard of the
  // writer against a host defect, and its ticket stands. k-rust-a8's ruling (FLOATNAN4, 2026-12-01):
  // every producer takes finite data, so no NaN reaches floatDv. Do not add a NaN rule here: a NaN
  // point of the text is read where its operation is (the rules named above), never at the writer.
  rule floatDvBy(_, _, true, _, _) => evStop(unsupported(ticketFloatNaN()))
  rule floatDvBy(_, _, false, true, _) => evStop(unsupported(ticketFloatInfinity()))
  rule floatDvBy(R:KoreSort, F, false, false, true) => vals(ListItem(fZeroDv(R, precisionFloat(F), exponentBitsFloat(F)))) requires notBool signFloat(F)
  rule floatDvBy(R:KoreSort, F, false, false, true) => vals(ListItem(fTextDv(R, "-0.0" +String fSuf(precisionFloat(F), exponentBitsFloat(F))))) requires signFloat(F)
  rule floatDvBy(R:KoreSort, F, false, false, false)
    => vals(ListItem(fTextDv(R, #if signFloat(F) #then "-" #else "" #fi
                               +String fDatText(absFloat(F), precisionFloat(F), exponentBitsFloat(F)) +String fSuf(precisionFloat(F), exponentBitsFloat(F)))))
  // The datum of a positive finite F: its least bit's exponent U (from E = floor(log2 F), found by
  // exact comparisons with powers of two, fE2), its significand F * 2^-U, an integer the host's
  // Float2Int gives exactly, then I * 2^J with I odd (fOdd), written by fDecText.
  rule fPow2(K, N, M) => fScale(Int2Float(1, N, M), K, N, M) requires N >Int 0 andBool M >Int 0
  // Dispatched by Bool (fE2At): the comparison with 2^K, whose Int2Float the host leaves undefined
  // at a format it does not compute, is read only where Lo < Hi, so no andBool holds it after the
  // test that decides.
  rule fE2(_, Lo, Hi, _, _) => Lo requires Lo >=Int Hi
  rule fE2(F, Lo, Hi, N, M) => fE2At(fPow2((Lo +Int Hi +Int 1) divInt 2, N, M) <=Float F, F, Lo, Hi, N, M) requires Lo <Int Hi
  rule fE2At(true, F, Lo, Hi, N, M) => fE2(F, (Lo +Int Hi +Int 1) divInt 2, Hi, N, M)
  rule fE2At(false, F, Lo, Hi, N, M) => fE2(F, Lo, (Lo +Int Hi +Int 1) divInt 2 -Int 1, N, M)
  rule fDatText(F, N, M) => fOdd(fSigOf(F, maxInt(fE2(F, fMinE(N, M), 2 ^Int (M -Int 1) -Int 1, N, M) -Int N +Int 1, fMinE(N, M)), N, M),
                                 maxInt(fE2(F, fMinE(N, M), 2 ^Int (M -Int 1) -Int 1, N, M) -Int N +Int 1, fMinE(N, M)))
    requires M >=Int 1
  // fSigOf(F, U, N, M): the integer F * 2^-U, below 2^N, of a datum F >= 0 of (N, M) whose least bit
  // is at U or above, by Float2Int of an exact scaling. Where N > emax that integer may lie past the
  // format's range (1.5p20x4's significand 3 * 2^19 above p20x4's largest value), so F is read in
  // (N, W) (fWideM, as fDatum builds a datum), whose data hold F and every integer below 2^N, by
  // roundFloat, which at a datum of its format is that datum; where N <= emax W is M and F is read
  // as it is.
  rule fSigOf(F, U, N, M) => Float2Int(fScale(fWiden(F, N, M, fWideM(N, M)), 0 -Int U, N, fWideM(N, M)))
    requires notBool isNaN(fScale(fWiden(F, N, M, fWideM(N, M)), 0 -Int U, N, fWideM(N, M)))
     andBool notBool fBeyond(fScale(fWiden(F, N, M, fWideM(N, M)), 0 -Int U, N, fWideM(N, M)))
  rule fWiden(F, _, M, W) => F requires W ==Int M
  rule fWiden(F, N, M, W) => roundFloat(F, N, W) requires W =/=Int M andBool N >Int 0 andBool W >Int 0
  // I's trailing zero bits moved into J in one step (fTz: I & -I is I's lowest set bit), the same
  // string as halving I a step at a time, which costs a step per bit (up to N of them).
  rule fOdd(I, J) => fDecText(I >>Int fTz(I), J +Int fTz(I)) requires I >Int 0
  rule fOdd(I, J) => fDecText(I, J) requires I <=Int 0
  rule fTz(I) => log2Int(I &Int (0 -Int I)) requires I >Int 0
  rule fTz(_) => 0 [owise]
  rule fZeroDv(R:KoreSort, N, M) => fTextDv(R, "0.0" +String fSuf(N, M))
  rule fTextDv(R:KoreSort, T) => \dv { R } ( koreString("\"" +String T +String "\"") )
  rule fDecText(I, J) => Int2String(I *Int (2 ^Int J)) +String ".0" requires J >=Int 0
  rule fDecText(I, J) => fFrac(I *Int (5 ^Int (0 -Int J)), 0 -Int J) requires J <Int 0
  rule fFrac(V, K) => Int2String(V /Int (10 ^Int K)) +String "." +String fPad(Int2String(V %Int (10 ^Int K)), K) requires K >=Int 0
  // The K - |S| zeros in one step: 10^n's numeral is a 1 and n zeros. The same string as padding one
  // zero at a time, which costs a step per zero, about 20000 at a thin datum of p1x17 written in full
  // (fThinText; R14B-01's canonical spelling made it a written value).
  rule fPad(S, K) => substrString(Int2String(10 ^Int (K -Int lengthString(S))), 1, K -Int lengthString(S) +Int 1) +String S
    requires lengthString(S) <Int K
  rule fPad(S, K) => S requires lengthString(S) >=Int K

  // FLOATSLICE: the FLOAT rows of the table (domains.md:1511-1648), at the sorts K's text states.
  rule hookSig("FLOAT.precision")    => hsig(ListItem("FLOAT.Float"), "INT.Int")
  rule hookSig("FLOAT.exponentBits") => hsig(ListItem("FLOAT.Float"), "INT.Int")
  rule hookSig("FLOAT.sign")         => hsig(ListItem("FLOAT.Float"), "BOOL.Bool")
  rule hookSig("FLOAT.isNaN")        => hsig(ListItem("FLOAT.Float"), "BOOL.Bool")
  rule hookSig("FLOAT.neg")          => hsig(ListItem("FLOAT.Float"), "FLOAT.Float")
  rule hookSig("FLOAT.abs")          => hsig(ListItem("FLOAT.Float"), "FLOAT.Float")
  rule hookSig("FLOAT.le") => hsig(ListItem("FLOAT.Float") ListItem("FLOAT.Float"), "BOOL.Bool")
  rule hookSig("FLOAT.lt") => hsig(ListItem("FLOAT.Float") ListItem("FLOAT.Float"), "BOOL.Bool")
  rule hookSig("FLOAT.ge") => hsig(ListItem("FLOAT.Float") ListItem("FLOAT.Float"), "BOOL.Bool")
  rule hookSig("FLOAT.gt") => hsig(ListItem("FLOAT.Float") ListItem("FLOAT.Float"), "BOOL.Bool")
  rule hookSig("FLOAT.eq") => hsig(ListItem("FLOAT.Float") ListItem("FLOAT.Float"), "BOOL.Bool")
  rule hookSig("FLOAT.add") => hsig(ListItem("FLOAT.Float") ListItem("FLOAT.Float"), "FLOAT.Float")
  rule hookSig("FLOAT.sub") => hsig(ListItem("FLOAT.Float") ListItem("FLOAT.Float"), "FLOAT.Float")
  rule hookSig("FLOAT.mul") => hsig(ListItem("FLOAT.Float") ListItem("FLOAT.Float"), "FLOAT.Float")
  rule hookSig("FLOAT.div") => hsig(ListItem("FLOAT.Float") ListItem("FLOAT.Float"), "FLOAT.Float")
  rule hookSig("FLOAT.maxValue")  => hsig(ListItem("INT.Int") ListItem("INT.Int"), "FLOAT.Float")
  rule hookSig("FLOAT.int2float") => hsig(ListItem("INT.Int") ListItem("INT.Int") ListItem("INT.Int"), "FLOAT.Float")
  rule hookSig("FLOAT.minValue")  => hsig(ListItem("INT.Int") ListItem("INT.Int"), "FLOAT.Float")
  rule hookSig("FLOAT.round")     => hsig(ListItem("FLOAT.Float") ListItem("INT.Int") ListItem("INT.Int"), "FLOAT.Float")
  // The host computes each value below where K's text states it, every operand having passed
  // kore.k's literal guards (floatLit); each catalogue point is kore.k's own rule, before the host.
  rule hookValue("FLOAT.precision", ListItem(hFl(D)))    => fPrec(true, D)
  rule hookValue("FLOAT.exponentBits", ListItem(hFl(D))) => fPrec(false, D)
  rule hookValue("FLOAT.sign", ListItem(hFl(D)))         => fSign(D)
  rule hookValue("FLOAT.isNaN", ListItem(hFl(D)))        => fIsNaN(D)
  rule hookValue("FLOAT.neg", ListItem(hFl(D)))          => fNeg(D)
  rule hookValue("FLOAT.abs", ListItem(hFl(D)))          => fAbs(D)
  rule hookValue("FLOAT.le", ListItem(hFl(A)) ListItem(hFl(B))) => fCmp("le", A, B)
  rule hookValue("FLOAT.lt", ListItem(hFl(A)) ListItem(hFl(B))) => fCmp("lt", A, B)
  rule hookValue("FLOAT.ge", ListItem(hFl(A)) ListItem(hFl(B))) => fCmp("ge", A, B)
  rule hookValue("FLOAT.gt", ListItem(hFl(A)) ListItem(hFl(B))) => fCmp("gt", A, B)
  rule hookValue("FLOAT.eq", ListItem(hFl(A)) ListItem(hFl(B))) => fCmp("eq", A, B)
  rule hookValue("FLOAT.add", ListItem(hFl(A)) ListItem(hFl(B))) => fArith(fAdd, A, B)
  rule hookValue("FLOAT.sub", ListItem(hFl(A)) ListItem(hFl(B))) => fArith(fSub, A, B)
  rule hookValue("FLOAT.mul", ListItem(hFl(A)) ListItem(hFl(B))) => fArith(fMul, A, B)
  rule hookValue("FLOAT.div", ListItem(hFl(A)) ListItem(hFl(B))) => fArith(fDiv, A, B)
  rule hookValue("FLOAT.maxValue", ListItem(hInt(P)) ListItem(hInt(E))) => fMaxAt(fField(P, E), P, E)
  rule hookValue("FLOAT.int2float", ListItem(hInt(I)) ListItem(hInt(P)) ListItem(hInt(E))) => fI2fAt(fField(P, E), I, P, E)
  rule hookValue("FLOAT.minValue", ListItem(hInt(P)) ListItem(hInt(E))) => fMinAt(fField(P, E), P, E)
  rule hookValue("FLOAT.round", ListItem(hFl(D)) ListItem(hInt(P)) ListItem(hInt(E))) => fRoundAt(fField(P, E), D, P, E)
  // precisionFloat and exponentBitsFloat (1508-1519): the format, which a token's and a NaN
  // literal's suffix names too (t90 (3), t144 (6)).
  rule fPrec(P, fVal(F)) => #if P #then hInt(precisionFloat(F)) #else hInt(exponentBitsFloat(F)) #fi
  rule fPrec(P, fNaN(N, M)) => #if P #then hInt(N) #else hInt(M) #fi
  rule fPrec(P, fInf(_, N, M)) => #if P #then hInt(N) #else hInt(M) #fi
  rule fPrec(_, fSome(T)) => hTicket(T)
  rule fPrec(_, fMaybe(T)) => hTicket(T)
  // signFloat: the sign bit (1532-1536) of a number. At a zero literal it is which zero the literal
  // names (signFloat(0.0) is in kk:t290-float-literal-neg-zero's list): the slice reads and writes a
  // zero literal by t290's decided written-sign throughout (fZeroLit, the writer), so 0.0pNxM is the
  // positive zero, sign false, and -0.0pNxM the negative one, sign true. At a NaN literal: false,
  // by the registry's decided one-positive-nan (parameter float-nan-literal-identity, t90's point
  // nan-literal-sign): the literal denotes the NaN of its format whose sign is positive, and
  // signFloat retrieves the sign bit, true where it is set (1532-1536). Alternatives: t90's reading
  // rest, the sign the interpretation's and signFloat (total, 1536) the unnamed application there
  // (t90-nan-literal-sign-rest-taken), and the probe t90-nan-literal-identity-negative-nan-taken
  // (the literal the negative NaN).
  // At a token (KDFLOAT8; a8's ruling of 2026-11-28): two grounds together fix the bit.
  // (a) The registry row float-infinity-token-order, t144's decided ends: Infinity and +Infinity
  // name the value above every other Float value and -Infinity the value below every other, each an
  // infinite value of the suffix's format (the reading's statement). (b) The format's representation:
  // a value of the format is represented like an IEEE754 type (1481-1490), a value the
  // representation states (kk:t140-float-ieee-references (1), (7)), and signFloat retrieves its sign
  // bit, true where it is set (1532-1536). In that representation the value above every other is
  // +infinity, whose sign bit is clear, and the value below every other is -infinity, whose sign bit
  // is set. kore.k reads that bit from the token's written sign (fInf's Bool, fBody: "-" alone sets
  // it), computing nothing of IEEE 754. t90 (3) alone does not carry it. A catalogue point, not
  // decided here: t144 (6) finds that no sentence states that the token names an infinite value or
  // that its sign puts -Infinity below and Infinity above, and t144 (6) governs (a8's ruling Q25,
  // 2026-12-11, which struck t90 (3)'s reading of Infinity with its sign as naming that value of the
  // suffix's format); the rule rests on the row, which decides ends, and
  // on the representation. Alternative: t144's rest, under which the token names some value of its
  // format and the bit is stated by no sentence (t144-infinity-sign-rest-taken). At a past-range
  // literal (fOvf, held as fInf by fArg) t144 does not bear, since no token is written: t90's
  // overflow-to-infinity names the infinity, and the representation gives its bit.
  rule fSign(fVal(F)) => hBool(signFloat(F))
  rule [t90-nan-literal-sign-positive]: fSign(fNaN(_, _)) => hBool(false)
  rule [t144-infinity-sign-ends]: fSign(fInf(Neg, _, _)) => hBool(Neg)
  // At a literal at or above its format's overflow threshold (fSome of ticketFloatRange, KDFLOAT9;
  // a8's ruling of 2026-11-28): kk:t296-total-silent-hook, settled, states that a hooked symbol
  // declared total has exactly one value at every argument of its sorts (its (1): total and
  // function), and signFloat is declared total (domains.md:1536). The literal is one element (rule
  // t90-out-of-range-one-value: t90's rest, value some, one datum of the format per
  // interpretation), and no sentence states which datum, so none states its sign bit (t296 (5):
  // the entry rules where no sentence and no prose states a value). So signFloat there has one
  // value and none is named: the unnamed application (hUnnamed, as at t145-mixed-formats-some-value),
  // which headGuard reads as one element. A literal midway between two data is no such literal:
  // t90 (3) settles it to the datum of even significand (t90-midway-ties-to-even), a number or a
  // zero, read above. Since KDT90 a
  // past-range literal is fSome only under t90's reading rest (t90-out-of-range-literal-rest-taken):
  // kore.k reads it at a hook as the infinity it names (fArg), so this rule and its kin at isNaN,
  // --Float and absFloat are that mutant's, and their probes are retired (PREMISES, KDT90B).
  // Existence basis (a8's rulings 2026-12-01 23:50 and 2026-12-02 05:00): the four rules answer
  // hDeclSilent, which section 9's declSilentEv decides by the text's own one-value fact at the
  // symbol. That fact is a written functional axiom (basis (a)), functional{}() (basis (d)), or
  // function{}() with total{}() written on the declaration (basis (e), kk:t465-total-with-function,
  // read through t405 [ruling.kore] (1)'s bridge on the attributes, never on the hook: rule
  // t465-total-function-one-value, which lane HOURSLAND2 extends to hooked symbols). Where any is
  // written: the one unnamed value (t296's point at a total hooked symbol); where none is, t468's rest
  // (t405 (14)). Alternative: t296-range-unnamed-unread-taken (hUnnamed whatever the text writes).
  rule [t296-range-sign-unnamed]: fSign(fSome(T)) => hDeclSilent requires T ==String ticketFloatRange()
  rule fSign(fSome(T)) => hTicket(T) requires notBool T ==String ticketFloatRange()
  rule fSign(fMaybe(T)) => hTicket(T)
  // isNaN: false at a number, true at a NaN literal, whichever NaN (1541); at a token,
  // kk:t144-float-comparisons's point, decided ends (registry parameter float-infinity-token-order):
  // the token names an infinite value of its format, no NaN, so false (the reading's consequence:
  // "isNaN false"). Alternative: the text's rest, which states nothing there, t144-rest-taken. At a
  // past-range literal (fOvf, held as fInf by fArg) t144 does not bear, no token being written: the
  // infinity t90's overflow-to-infinity names is no NaN (1541).
  rule fIsNaN(fVal(F)) => hBool(isNaN(F))
  rule fIsNaN(fNaN(_, _)) => hBool(true)
  rule [t144-infinity-isnan-ends]: fIsNaN(fInf(_, _, _)) => hBool(false)
  // At a past-range literal: isNaN is declared total (1544), so by kk:t296-total-silent-hook it has
  // one value there, and no sentence states which datum the literal names (t90's rest): the unnamed
  // application, as fSign's (under t90's rest only since KDT90, as fSign's note says).
  rule [t296-range-isnan-unnamed]: fIsNaN(fSome(T)) => hDeclSilent requires T ==String ticketFloatRange()
  rule fIsNaN(fSome(T)) => hTicket(T) requires notBool T ==String ticketFloatRange()
  rule fIsNaN(fMaybe(T)) => hTicket(T)

  // maxValueFloat and minValueFloat (1601-1604, 1625-1626), Int2Float (1653-1654, 1661) and
  // roundFloat (1579-1582, 1609) at their Int fields. A field not positive is
  // kk:t442-float-nonpositive-format-field's point, at each of the four (its (1)), decided no-value
  // (registry parameter float-format-nonpositive-field): the labelled rule below, no value, whatever
  // roundFloat's operand is (t442 (5): no format, so no datum). Its scope is a field of 0 or less: a
  // field of 1 is a format like any other (kk:t141-float-thin-formats), at which kore.k does not call
  // the host (ticketFloatFormat; fFmtTk calls it at every format of fields >= 2); at p1x1
  // maxValueFloat and minValueFloat read past that ticket, their values needing no host
  // (kk:t525-float-bounds-no-positive-datum: fMaxTk, fMinTk).
  rule [t442-float-format-nonpositive-field]: fField(P, E) => fldNone requires P <=Int 0 orBool E <=Int 0
  rule fField(P, E) => fldHost requires P >Int 0 andBool E >Int 0 andBool fFmtTk(P, E) ==String ""
  rule fField(P, E) => fldTk(ticketFloatFormat()) requires P >Int 0 andBool E >Int 0 andBool notBool fFmtTk(P, E) ==String ""
  // t442's no-value pick is a registry row's decided no value at each of the four: hNoValueDecided
  // (H2NONE2; the default end's no model where something states the symbol's one value, REACH,
  // hookNoValueDecBy; alternative t442-decided-no-value-unsorted-taken, hNoValue).
  rule fMaxAt(fldNone, _, _) => hNoValueDecided
  rule fMaxAt(fldTk(T), P, E) => fMaxTk(P ==Int 1 andBool E ==Int 1, T)
  rule fMaxAt(fldHost, P, E) => fMaxBy(maxValueFloat(P, E) ==Float 0.0, maxValueFloat(P, E)) requires P >Int 0 andBool E >Int 0
  // Where the largest finite value is 0 (p1x1, kk:t525-float-bounds-no-positive-datum (5)), the text
  // states the value and names no datum: both zeros meet it, and maxValueFloat, a function, is one of
  // them. That is the unnamed application itself (hUnnamed), never the host's zero, which floatDv
  // would write as a datum the text does not name. The fields (1, 1) are positive, so they specify a
  // format, p1x1 (t525 (2), kk:t141-float-thin-formats), and t442's point does not arise; the host
  // computes no thin format (fFmtTk), so fField answers ticketFloatFormat there. That ticket says
  // the host's value is not asked, not that the arguments name no format, and the value at (1, 1)
  // needs no host: t525 (5) states it from the fields alone under the entry's point
  // thin-format-finite-data, decided ieee-encoding (registry parameter float-thin-format-finite-data:
  // p1x1's finite data are its two zeros), and opens no point of its own. So fMaxTk gives it at
  // (1, 1) under the format ticket: the labelled rule t525-p1x1-max-zero-unnamed, which decides
  // ieee-encoding there (under rest p1x1's data, and so its MAX, are unstated). Every other format
  // the host does not compute keeps the ticket. fMaxBy's true case stays for a format the host
  // computes whose largest finite value is 0, which binary32 and binary64 are not.
  rule fMaxBy(false, F) => hFloat(F)
  rule fMaxBy(true, _) => hUnnamed
  rule fMaxTk(false, T) => hTicket(T)
  // Existence basis (b) (a8's ruling 2026-12-01 23:50): maxValueFloat's own sentence (1601-1602) states
  // the largest finite value at every format, and at p1x1 that value is 0 (t525 (5)), which both zeros
  // have; the arguments are Int fields, so neither a NaN nor two formats reach this rule.
  rule [t525-p1x1-max-zero-unnamed]: fMaxTk(true, _) => hUnnamed
  // Int2Float at a nonzero integer that is a datum of the format: that datum (t142, "What is
  // stated"); at any other nonzero integer, kk:t142-float-inexact-rounding's point, which the
  // registry decides at t142's reading nearest-even (parameter float-inexact-conversion: round to
  // nearest, ties to even, an overflow the infinity of the integer's sign), which is the host's
  // Int2Float by docs/FLOAT-CONTRACT.md section 3.2 (one nearest-even rounding from the integer, no
  // binary64 intermediate; overflow to the infinity; kayo gate6's host rounded twice: R18FS-08,
  // controls c12462, c12472): the labelled rule t142-inexact-conversion-nearest-even. The alternative reading rest is
  // the mutation t142-rest-taken. At 0: the positive zero of the format, stated by
  // kk:t143-float-special-operands (a) (a8, 2026-11-30, with kk:t537-rat2float-nearest (4)): the
  // conversion brings the exact integer 0 into the format by IEEE 754's rounding to nearest, whose
  // result takes the exact value's sign, and the integer 0 has none, so the positive zero; no point is
  // open. kore.k writes it (hPosZero), as at t143-abs-positive-zero, and asks the host nothing whose
  // sign would be its own choice (rule t143-int2float-zero-positive; alternative
  // t143-int2float-zero-unnamed-taken).
  rule fI2fAt(fldNone, _, _, _) => hNoValueDecided
  rule fI2fAt(fldTk(T), _, _, _) => hTicket(T)
  rule [t143-int2float-zero-positive]: fI2fAt(fldHost, I, P, E) => hPosZero(P, E) requires I ==Int 0
  rule fI2fAt(fldHost, I, P, E) => fI2fBy(fClassQ(absInt(I), 1, P, E), I, P, E) requires I =/=Int 0
  rule fI2fBy(fcExact, I, P, E) => hFloat(Int2Float(I, P, E)) requires P >Int 0 andBool E >Int 0
  rule [t142-inexact-conversion-nearest-even]: fI2fBy(C, I, P, E) => hFloat(Int2Float(I, P, E)) requires C =/=K fcExact andBool P >Int 0 andBool E >Int 0
  // minValueFloat at a format the host computes: "the smallest positive finite value expressible" in
  // it (1603-1604), which the format's IEEE-style representation states at every format of
  // fHostBox, binary32's and binary64's among them (1488-1490, kk:t140-float-ieee-references (1),
  // (7); NUMERIC2, B3N-F03), a positive value, so one datum: the host's. At p1x1, where
  // the format has no positive finite datum (t525 (3), (4)), kk:t525-float-bounds-no-positive-datum's
  // point min-no-positive-datum, decided no-value (parameter float-min-value-off-domain, t525's
  // [[default]]): the set the sentence asks the least of is empty, and minValueFloat, not total, has
  // no value there. (1, 1) is a format, p1x1, as at fMaxTk: fField's ticketFloatFormat there says only
  // that the host is not asked, and the decided answer asks none. So fMinTk gives it under the format
  // ticket: the labelled rule t525-min-no-positive-datum-no-value. Alternatives: some-value,
  // t525-min-no-positive-datum-some-value-taken; rest, t525-min-no-positive-datum-rest-taken. Every
  // other format the host does not compute keeps the ticket.
  rule fMinAt(fldNone, _, _) => hNoValueDecided
  rule fMinAt(fldTk(T), P, E) => fMinTk(P ==Int 1 andBool E ==Int 1, T)
  rule fMinAt(fldHost, P, E) => hFloat(minValueFloat(P, E)) requires P >Int 0 andBool E >Int 0 andBool notBool (P ==Int 1 andBool E ==Int 1)
  rule fMinTk(false, T) => hTicket(T)
  // A registry row's decided no value: hNoValueDecided (H2NONE2; REACH, hookNoValueDecBy;
  // alternative t525-min-decided-no-value-unsorted-taken, hNoValue).
  rule [t525-min-no-positive-datum-no-value]: fMinTk(true, _) => hNoValueDecided
  // roundFloat at a format the host computes, by its operand:
  //   - no number (a NaN literal, a token): its ticket, as at fArith; no sentence states the rounding
  //     of an infinity or a NaN, and no decided row reads it (kk:t143-float-special-operands);
  //   - a zero: the value 0, which both zeros of the format have; which zero is
  //     kk:t143-float-special-operands's point round-zero, which the registry decides round-keeps-zero
  //     (parameter float-round-zero-sign): the datum moved into the format, its sign with it, so the
  //     zero of F's sign at (P, E) (rule t143-round-zero-round-keeps-zero, fZeroOf; alternative
  //     exact-value-sign, the positive zero at both, t143-round-zero-exact-value-sign-taken);
  //   - a nonzero number that is a datum of the format: that datum, the sentence's ("Round a
  //     floating-point number to a specified precision and exponent range", 1579-1580), the value
  //     already being one of the range, and a nonzero value naming one datum: the host's;
  //   - any other nonzero number: kk:t142-float-inexact-rounding's point, which the registry decides
  //     at t142's reading nearest-even (parameter float-inexact-conversion), the one decision for both
  //     conversions into a format (t142's [default] reason: domains.md:1653-1654, 1579-1582): the
  //     nearest datum of (P, E), its subnormals included, the one whose last significand bit is 0 at a
  //     tie, an overflow the infinity of F's sign, and a result that so rounds to zero the zero of F's
  //     sign. That is the host's roundFloat (docs/FLOAT-CONTRACT.md section 3.2: one nearest-even
  //     rounding from the source dyadic, exact box) in its magnitude; the sign of a zero it gives at a
  //     nonzero F is the host's, which section 3.2's round row states only at a zero operand
  //     ("+-0.0 preserves sign"; NUMERIC2, B3N-F02, left to the contract: the row's underflow sign is
  //     a contract item, as rat2float's row states it), as the host's Int2Float is at
  //     t142-inexact-conversion-nearest-even: the labelled rule t142-inexact-round-nearest-even. The
  //     readings rest, down and up are the edits of t142-rest-taken, t142-down-taken and t142-up-taken
  //     at this rule, each with its edit at Int2Float.
  // Whether a nonzero F is a datum of (P, E) is told by the host alone: F rounded to (P, E) and back
  // to F's own format is F exactly when it is (each rounding single and nearest-even by
  // docs/FLOAT-CONTRACT.md section 3.2, so a datum of both formats survives both unchanged). At any
  // pair of formats of fHostBox, nested or not (p2x5 into p5x2 included; NUMERIC2, B3N-F03): where F
  // is no datum of (P, E), its rounding G is a datum of (P, E) other than F, or an infinity, or a
  // zero. F is no datum of (P, E) because it has more significant bits than P, or its lowest set bit
  // is below (P, E)'s least subnormal step, or it is past (P, E)'s range; in each case a finite
  // nonzero G is a multiple of a power of two no less than F's lowest set bit and at most twice F in
  // magnitude, so G is a datum of F's format or past its largest finite, and rounding back gives G
  // or an infinity, never F.
  // Where F is a datum of (P, E), both roundings are exact and give F.
  // Dispatched by Bool (fRoundZ, fRoundBy), so each case is apart by its pattern.
  rule fRoundAt(fldNone, _, _, _) => hNoValueDecided
  rule fRoundAt(fldTk(T), D, P, E) => fRoundTk(D, T, P, E)
  rule fRoundAt(fldHost, fVal(F), P, E) => fRoundZ(F ==Float 0.0, F, P, E)
  rule fRoundAt(fldHost, D, _, _) => hTicket(fTk(D)) [owise]
  // A NaN or an infinite operand at a target format of positive fields, by
  // kk:t847-float-round-special-operands (N1B; before it, FLOATNAN3 read a NaN by the declaration),
  // each point decided:
  //   - nan-operand (roundFloat(NaN, 24, 8), roundFloat(NaNf, 53, 11), roundFloat(NaN, 2, 3)):
  //     registry parameter float-round-nan-operand, decided nan-propagates. There is no number to
  //     round, and a value that is no number, moved into a format, is carried on: a NaN of the target
  //     format (P, E) whose datum no sentence names (hNaNAny; rules t847-nan-propagates and, at a
  //     target format the host does not compute, t847-nan-propagates-unhosted: no host is asked).
  //     Alternative: nan-no-value (t847-nan-no-value-taken).
  //   - infinite-operand (roundFloat(Infinity, 24, 8), roundFloat(-Infinity, 2, 3)): registry
  //     parameter float-round-infinite-operand, decided infinity-kept, under
  //     kk:t144-float-comparisons's decided ends (float-infinity-token-order). An infinity's place is
  //     the end of the order on its side, and the target format's infinity of that sign holds that
  //     place, so no rounding arises: the infinity of the operand's sign in (P, E) (hInf; rules
  //     t847-infinity-kept and t847-infinity-kept-unhosted). Alternative: unnamed-or-none
  //     (t847-infinity-rest-taken).
  // A field of 0 or less is kk:t442's no value (fldNone, stated, above), and at a literal kore.k does
  // not compute the literal's or the format's ticket stays.
  rule [t847-nan-propagates]: fRoundAt(fldHost, fNaN(_, _), P, E) => hNaNAny(P, E)
  rule [t847-infinity-kept]: fRoundAt(fldHost, fInf(Neg, _, _), P, E) => hInf(Neg, P, E)
  rule [t847-nan-propagates-unhosted]: fRoundTk(fNaN(_, _), _, P, E) => hNaNAny(P, E)
  rule [t847-infinity-kept-unhosted]: fRoundTk(fInf(Neg, _, _), _, P, E) => hInf(Neg, P, E)
  rule fRoundTk(_, T, _, _) => hTicket(T) [owise]
  rule [t143-round-zero-round-keeps-zero]: fRoundZ(true, F, P, E) => fZeroOf(signFloat(F), P, E)
  // The zero of a sign (negative) at a format the host computes, as kore.k writes a zero result whose
  // sign a rule decides: the positive one by kore.k (hPosZero), the negative one built on the host as
  // --Float of the positive one, as t290-written-sign builds a literal's (fZeroLit). Dispatched by Bool.
  rule fZeroOf(false, N, M) => hPosZero(N, M)
  rule fZeroOf(true, N, M) => hFloat(--Float Int2Float(0, N, M)) requires N >Int 0 andBool M >Int 0
  rule fRoundZ(false, F, P, E) => fRoundBy(roundFloat(roundFloat(F, P, E), precisionFloat(F), exponentBitsFloat(F)) ==Float F, F, P, E) requires P >Int 0 andBool E >Int 0
  rule fRoundBy(true, F, P, E) => hFloat(roundFloat(F, P, E)) requires P >Int 0 andBool E >Int 0
  rule [t142-inexact-round-nearest-even]: fRoundBy(false, F, P, E) => hFloat(roundFloat(F, P, E)) requires P >Int 0 andBool E >Int 0

  // --Float (1552-1554): the other sign at a number not zero; --Float 0.0 is negative zero, which
  // the text states at binary64's positive zero. Every other zero (-0.0 at binary64, both zeros at
  // every other format) is kk:t143-float-special-operands's point neg-zero, which the registry
  // decides (parameter float-neg-zero, default neg-flip-zero: the zero of the other sign). Its
  // infinities and NaNs are the points neg-infinity and neg-nan, decided neg-infinity and neg-nan (below).
  // The operand here is a number (fVal), either zero by t290's written-sign (fZeroLit).
  rule fNeg(fVal(F)) => fNegBy(F ==Float 0.0, fPosZero64(F), F)
  rule fNegBy(false, _, F) => hFloat(--Float F)
  rule fNegBy(true, true, F) => hFloat(--Float F)
  rule [t143-neg-flip-zero]: fNegBy(true, false, F) => hFloat(--Float F)
  // At a NaN literal: kk:t143's point neg-nan, decided neg-nan (parameter float-neg-nan, measured):
  // a NaN of the operand's format, which NaN datum not said. Which one is the refinement
  // nan-sign-after-negation (t143 (c)): the sign of that NaN, as signFloat observes it, and whether
  // it is the literal's element, as ==K observes it. No sentence states either, and the registry
  // decides rest (parameter float-nan-sign-after-negation, a departure: no measured sense survives),
  // whose value is some: --Float is declared total (domains.md:1562) and the operand is one element
  // (t90-nan-literal-one-element, KDNANK), so the result is one datum, a NaN of the operand's format
  // by neg-nan, which no sentence names. That is the unnamed application, never the host's --Float,
  // whose sign would be its own choice. Two rules, one per point (KDFOLLOWD): neg-nan makes the
  // value a NaN of the literal's format N, M (fNegNaN(N, M), rule t143-neg-nan-of-format), and
  // nan-sign-after-negation's rest leaves which NaN datum it is unnamed (rule
  // t143-nan-sign-after-negation-rest): hNaNAny(N, M), KDFOLLOWB's carrier, written as the unnamed
  // application and read as one element as hUnnamed is, and read back by the comparisons as a NaN of
  // its format, false at every NaN whichever datum (kk:t144-float-comparisons (2)); signFloat, --Float
  // and ==K at it keep the unnamed argument, as at hUnnamed. Alternative of neg-nan: the reading rest,
  // one Float the interpretation gives that no sentence states to be a NaN, of which nothing is read
  // back (hUnnamed; t143-neg-nan-rest-taken, control c1786-kdfollowd-t143-neg-nan-compare). The probe
  // alternative sign-kept (the literal's element) is t143-nan-sign-after-negation-sign-kept-taken;
  // sign-flips (a new element with the sign set) has no carrier in kore.k, which holds no negative
  // NaN (a signed NaN is no literal, fBody), so it is built where it shows: signFloat over the
  // unnamed NaN answers true (t143-nan-sign-after-negation-sign-flips-taken, an edit of rule
  // t296-hook-arg-unnamed, section 11, KDUNNAMED; control c950).
  rule [t143-neg-nan-of-format]: fNeg(fNaN(N, M)) => fNegNaN(N, M)
  rule [t143-nan-sign-after-negation-rest]: fNegNaN(N, M) => hNaNAny(N, M)
  // At a token Infinity: kk:t143-float-special-operands's point neg-infinity, decided neg-infinity
  // (parameter float-neg-infinity, measured): the datum with the other sign, the one the token of
  // the other sign of the operand's format writes (domains.md:1496, whose tokens carry an optional
  // sign). The reading is a statement of the tokens, which holds whichever value t144's readings give
  // them, so kore.k writes that token (hInf) and asks the host nothing: a token is held by its sign
  // and format only (fInf), with no host datum to negate. The written token is one element
  // (t144-infinity-token-one-value). Alternative: the reading rest, one datum no sentence names, the
  // unnamed application (t143-neg-infinity-rest-taken).
  rule [t143-neg-infinity-named]: fNeg(fInf(Neg, N, M)) => hInf(notBool Neg, N, M)
  // At a past-range literal: --Float is declared total (1562), so by kk:t296-total-silent-hook it
  // has one value there; the literal names one datum no sentence names (t90's rest), so neither is
  // the value of its negation named: the unnamed application, as fSign's (under t90's rest only
  // since KDT90, as fSign's note says). absFloat there likewise (fAbs's).
  rule [t296-range-neg-unnamed]: fNeg(fSome(T)) => hDeclSilent requires T ==String ticketFloatRange()
  rule fNeg(fSome(T)) => hTicket(T) requires notBool T ==String ticketFloatRange()
  rule fNeg(fMaybe(T)) => hTicket(T)
  // absFloat (1578, 1608): the number without its sign at a number not zero. At both zeros of every
  // format, kk:t143-float-special-operands's point abs-zero, which the registry decides (parameter
  // float-abs-zero, default abs-positive-zero: the positive zero of the operand's format). Its
  // infinities and NaNs, the points abs-infinity and abs-nan, decided abs-infinity and abs-nan (below).
  rule fAbs(fVal(F)) => fAbsBy(F ==Float 0.0, F)
  rule fAbsBy(false, F) => hFloat(absFloat(F))
  rule [t143-abs-positive-zero]: fAbsBy(true, F) => hPosZero(precisionFloat(F), exponentBitsFloat(F))
  // At a NaN literal: kk:t143-float-special-operands's point abs-nan, decided abs-nan (parameter
  // float-abs-nan, measured): absFloat is declared total (1608), and the reading's value is a NaN of
  // the operand's format, which NaN datum not said (the entry's (c)). So the application is one
  // element, a NaN of the literal's format (N, M), whose datum no sentence names: hNaNAny(N, M), the
  // unnamed application, never the host's absFloat, whose datum (its sign cleared) would be its own
  // choice. What the reading states of it, that it is a NaN, is read back by the comparisons, which
  // are false at every NaN (kk:t144-float-comparisons (2)) (hNaNAny, FLOATZERO's section 15).
  // Alternative: the reading rest, one value no sentence names, of which nothing is read back (hUnnamed;
  // t143-abs-nan-rest-taken, control c1766-kdfollowb-t143-abs-nan).
  rule [t143-abs-nan-of-format]: fAbs(fNaN(N, M)) => hNaNAny(N, M)
  // At a token: the point abs-infinity, decided abs-infinity (parameter float-abs-infinity,
  // measured): the datum without its sign, the one the token Infinity of the operand's format
  // writes, kore.k's own token as at fNeg. Alternative: the reading rest, the unnamed application
  // (t143-abs-infinity-rest-taken).
  rule [t143-abs-infinity-named]: fAbs(fInf(_, N, M)) => hInf(false, N, M)
  // At a past-range literal (KDFLOAT10; a8's ruling of 2026-11-28): absFloat is declared total
  // (1608), so by kk:t296-total-silent-hook it has one value there; the literal names one datum no
  // sentence names (t90's rest), so neither is the value of its magnitude named: the unnamed
  // application, as fSign's, decided with no host read (under t90's rest only since KDT90, as
  // fSign's note says). A literal midway between two data is no such literal: t90 (3) settles it to
  // the datum of even significand (t90-midway-ties-to-even), a number or a zero, read above.
  rule [t296-range-abs-unnamed]: fAbs(fSome(T)) => hDeclSilent requires T ==String ticketFloatRange()
  rule fAbs(fSome(T)) => hTicket(T) requires notBool T ==String ticketFloatRange()
  rule fAbs(fMaybe(T)) => hTicket(T)

  // The comparisons (1631-1648; kk:t144-float-comparisons (1) to (3)): the relation between the two
  // numbers, of any formats, the zeros equal; at a NaN each is false. A literal of which the
  // readings part on whether it has a value gives its ticket before a NaN decides; a token Infinity,
  // against a number or a token and no NaN, the extended order (t144's decided ends, below); a
  // literal kore.k does not compute, against no NaN, its ticket (the lesser of two).
  // The host compares two numbers (fVal, of any formats: t144 (1)), and kore.k answers false at a
  // NaN literal against any operand (t144 (2)), before the host is asked.
  rule fMayTk(fMaybe(T)) => T
  rule fMayTk(_) => "" [owise]
  rule isFNaN(fNaN(_, _)) => true
  rule isFNaN(_) => false [owise]
  rule fCmp(Op, A, B) => fCmpBy(Op, A, B, tLess(fMayTk(A), fMayTk(B)), isFNaN(A) orBool isFNaN(B))
  rule fCmpBy(_, _, _, T, _) => hTicket(T) requires notBool T ==String ""
  rule fCmpBy(_, _, _, T, true) => hBool(false) requires T ==String ""
  rule fCmpBy(Op, fVal(X), fVal(Y), T, false) => hBool(fRel(Op, X, Y)) requires T ==String ""
  // A token Infinity against a number or a token, no NaN: kk:t144-float-comparisons's point, decided
  // ends (registry parameter float-infinity-token-order): Infinity names the value above every other
  // Float value, of every format, and -Infinity the value below every other, so each comparison is
  // the extended order's. Its rank (fRk): -1 at -Infinity, 1 at Infinity, 0 at a number (fVal is a
  // number the text states, finite: an infinity is never a literal's value). Two tokens of one sign
  // are of one rank, of one format or of two: each is above (or below) every other value, so neither
  // is above the other, and the reading's own answer has Infinity ==Float Infinity. Alternative: the
  // text's rest, t144-rest-taken. A token against a literal kore.k does not compute: that literal's
  // ticket (fCmpTk), the token's value being decided. At a past-range literal (fOvf, held as fInf by
  // fArg) t144 does not bear, no token being written: t90's overflow-to-infinity names the infinity,
  // whose place in the order is the extended order's.
  rule [t144-infinity-token-order-ends]: fCmpBy(Op, A, B, T, false) => hBool(fRelRk(Op, fRk(A), fRk(B)))
    requires T ==String "" andBool fRankable(A) andBool fRankable(B) andBool (isFInf(A) orBool isFInf(B))
  rule fCmpBy(_, A, B, _, _) => hTicket(tLess(fCmpTk(A), fCmpTk(B))) [owise]
  rule isFInf(fInf(_, _, _)) => true
  rule isFInf(_) => false [owise]
  rule fRankable(fVal(_)) => true
  rule fRankable(fInf(_, _, _)) => true
  rule fRankable(_) => false [owise]
  rule fRk(fInf(Neg, _, _)) => #if Neg #then -1 #else 1 #fi
  rule fRk(_) => 0 [owise]
  rule fRelRk("le", I, J) => I <=Int J
  rule fRelRk("lt", I, J) => I <Int J
  rule fRelRk("ge", I, J) => I >=Int J
  rule fRelRk("gt", I, J) => I >Int J
  rule fRelRk("eq", I, J) => I ==Int J
  rule fRelRk(_, _, _) => false [owise]
  rule fCmpTk(fInf(_, _, _)) => ""
  rule fCmpTk(D) => fTk(D) [owise]
  rule fRel("le", X, Y) => X <=Float Y
  rule fRel("lt", X, Y) => X <Float Y
  rule fRel("ge", X, Y) => X >=Float Y
  rule fRel("gt", X, Y) => X >Float Y
  rule fRel("eq", X, Y) => X ==Float Y
  rule fRel(_, _, _) => false [owise]

  // +Float, -Float, *Float and /Float (1556-1559, 1565-1570; FLOAT increment 3). The four sentences
  // compute the sum, difference, product and quotient of two floats and name no rounding
  // (kk:t140-float-ieee-references (3)). kore.k decides every point from the operands' exact
  // rationals before the host is asked (fExactOf: each operand's datum I * 2^U, the writer's
  // decomposition), in this order:
  //   - an operand that is no number (fVal): its ticket, the lesser of two (as fCmp's), but where a
  //     decided row reads the pair: t837's NaN operand and the zero-divisor row at a NaN dividend
  //     (below, fArithNan), and t849's infinite-operand at an infinity beside a number or an
  //     infinity of one format (below, fArithInf; lane N3EQ);
  //   - two formats: kk:t145-float-arith-two-formats, decided some-value (registry parameter
  //     float-arith-mixed-formats): a value of a format the text does not name, the reading's value
  //     some (one value, none named), so the unnamed application (hUnnamed, KDFLOAT7), its one value
  //     the row's (section 12, "the decided row's one value"; rule t145-mixed-formats-some-value);
  //   - /Float at a zero divisor: kk:t143's point zero-divisor, which the registry decides per case
  //     (parameter float-zero-divisor, measured; policy per-case, picks signed-limits and
  //     nan-and-negative-zero), by the dividend (fDivZero, below); a NaN dividend at a zero divisor of
  //     its format likewise (rule t143-zero-divisor-nan-dividend, before fArith's owise);
  //   - an exact result 0: the sentence states the value 0, which both zeros have (1638). At +Float
  //     and -Float which zero is kk:t143's point zero-result-sign, decided per case (parameter
  //     float-zero-result-sign, measured): the negative zero where both addends are negative zeros
  //     (nan-and-negative-zero), else the positive zero (signed-limits); rules
  //     t143-zero-result-sign-signed-limits and t143-zero-result-sign-nan-and-negative-zero (fSumZero).
  //     The one stated instance, 0.0 -Float 0.0 at binary64's two positive zeros, is positive zero
  //     (1553, an example stating its own instance). At *Float and /Float an exact zero (0.0f *Float
  //     -2.0f) is t143's point zero-product-sign, decided operand-signs (parameter
  //     float-zero-product-sign): the zero of the operands' sign product (below, at fArithZero);
  //   - an exact result that is a datum of the format (fClassQ, fcExact): that datum, the stated
  //     value, the host's, which docs/FLOAT-CONTRACT.md section 3.5 (FLOAT.add, sub, mul, div, exact
  //     box) states as the exact result rounded once, so a datum is returned as itself;
  //   - any other result (between two data, midway, above the largest value, nearer 0 than the least
  //     datum): kk:t804-float-inexact-arithmetic's point, which the registry decides at t804's
  //     reading nearest-even (parameter float-inexact-arithmetic-rounding), the host's value, the
  //     exact result rounded once to nearest-even into the operands' format by the same section and
  //     section 1 (kayo gate6's host rounded twice below 53 bits: R18FS-08, control c12460): rule
  //     t804-inexact-arithmetic-rounding; the alternative reading rest is the mutation
  //     t804-rest-taken. An overflow is the host's infinity, which the writer answers
  //     ticketFloatInfinity; an underflow the host's zero of the exact result's sign. Those limits
  //     are t804's point, not t143's (t804's reading nearest-even states them).
  rule fArith(Op, fVal(X), fVal(Y))
    => fArithFmt(precisionFloat(X) ==Int precisionFloat(Y) andBool exponentBitsFloat(X) ==Int exponentBitsFloat(Y), Op, X, Y)
    requires precisionFloat(X) >=Int 1 andBool exponentBitsFloat(X) >=Int 1 andBool precisionFloat(Y) >=Int 1 andBool exponentBitsFloat(Y) >=Int 1
  // TOTALFIX7 (a8 2026-12-04, every total head defined wherever it can be called): an operand of a
  // format with a field of 0 or less (b). The exact result is built from each operand's least bit
  // (fExactOf, fUlpOf), whose formula has a value at fields >= 1 alone, and no reading states the data
  // of such a format (kk:t442-float-nonpositive-format-field (5); kk:t90-float-literal-forms's
  // productions admit p0x0 and name no datum of it), nor at two formats a one-format value t145's
  // some-value could stand on; so the answer is the reader's ticket for that format's literal (fFmtTk),
  // never a value, and fUlpOf is not reached there. No text reaches the rule, so no mutant: fVal holds
  // only what the literal reader builds after fFmtTk sends every field below 2 to a ticket, a hook's
  // Float result reaches another hook only as floatDv's \dv read back by that reader, and Int2Float,
  // roundFloat, maxValueFloat and minValueFloat answer no value at a field of 0 or less (fField).
  rule fArith(_, fVal(X), fVal(Y)) => hTicket(ticketFloatForm())
    requires precisionFloat(X) <Int 1 orBool exponentBitsFloat(X) <Int 1 orBool precisionFloat(Y) <Int 1 orBool exponentBitsFloat(Y) <Int 1
  // Past the numbers: an infinity beside a number or an infinity (fInfPair, FLOATINF below), else a NaN
  // literal or a literal kore.k does not compute (fArithNan). Dispatched by Bool, so the two are apart
  // by their patterns, and no rule of fArith's but the owise reads an infinity.
  rule fArith(Op, A, B) => fArithSp(fInfPair(A, B), Op, A, B) [owise]
  rule fArithSp(false, _, A, B) => fArithNan(fNaNOne(A, B), A, B)
  rule fArithSp(true, Op, A, B) => fArithInf(fDatP(A) ==Int fDatP(B) andBool fDatE(A) ==Int fDatE(B), fInfPt(Op, A, B), Op, A, B)
  // FLOATINF (lane N3EQ, 2026-12-10): an infinity beside a number or a second infinity, no NaN, each
  // operand of fields >= 1 (fInfPair). kk:t849-float-arith-infinite-operand (3) sorts such a pair by
  // point, in its order: a NaN operand is t837's (fInfPair holds at none), a zero divisor of an
  // infinite dividend t143's zero-divisor, then indeterminate (two infinities whose sum, difference or
  // quotient has no limit), zero-times-infinity, infinite-divisor (a number by an infinity), and every
  // other pair is the point infinite-operand ((4)): +Float of an infinity and a number, a zero
  // included, in either order, and of two infinities of one sign; -Float of an infinity and a number
  // in either order, and of two infinities of opposite signs; *Float of an infinity and a nonzero
  // number in either order, and of two infinities; /Float of an infinity by a nonzero number
  // (fInfPt). The registry decides infinite-operand infinity-limit (parameter
  // float-arith-infinite-operand), under t144's decided ends (float-infinity-token-order): the value
  // is the real operation's limit as the infinite operand tends to its end of the order, the
  // infinity of the operands' format whose sign (fInfSign) is the infinite operand's at +Float, the
  // first operand's at -Float where the first is infinite and the opposite of the second's where it
  // is not (c - y with y tending to an end tends to the other end), and the product of the two signs
  // at *Float and /Float (t849 (4)). kore.k writes that token (hInf), as at
  // t143-zero-divisor-signed-limits, asking the host only for a number's sign (rule
  // t849-infinite-operand-limit). A past-range literal held as fInf by fArg (t90's
  // overflow-to-infinity) is the same infinity, so the same point. Since
  // lane N3EQ3 (2026-12-10) the entry's other three points, each decided (t849's [[default]]s, under
  // t144's ends), are read too:
  //   - indeterminate ((7): Infinity +Float -Infinity and its sign variants, Infinity -Float Infinity
  //     and -Infinity -Float -Infinity, the four quotients of two infinities), decided indeterminate-nan
  //     (registry float-arith-indeterminate), and zero-times-infinity ((6): a zero factor beside an
  //     infinite one, either order), decided indeterminate-nan too (float-zero-times-infinity): a NaN of
  //     the operands' format whose datum no sentence names ((9)), hNaNAny, as
  //     t143-zero-divisor-nan-and-negative-zero writes 0.0 /Float 0.0's (rules t849-indeterminate-nan,
  //     t849-zero-times-infinity-nan);
  //   - infinite-divisor ((5): a number, a zero included, by an infinity), decided limit-signed-zero
  //     (float-arith-infinite-divisor): the zero of the operands' format whose sign is the product of
  //     the operands' signs, a zero dividend's sign read as the side of 0 it stands on (fZeroOf, as
  //     t143-zero-quotient-sign-operand-signs writes a zero quotient; rule
  //     t849-infinite-divisor-signed-zero).
  // fInfPt sorts the pair into those points by the operation's constructor and the operands' kinds
  // (an infinity, a zero, a nonzero number), in (3)'s order. Two formats: kk:t145-float-arith-two-formats's
  // decided some-value (registry float-arith-mixed-formats) gives the one-format answer its format
  // unnamed where that answer is a value, which it is at each of the four points: the unnamed
  // application (hUnnamed), as t145-mixed-formats-some-value writes it at two numbers (rule
  // t145-infinity-pair-some-value). Its operands are written in their one spelling (dvValue,
  // t90-infinity-token-canonical-spelling: a8's ruling of 2026-12-10, one spelling per element).
  // An infinite dividend by a zero (N1B) is t143's point zero-divisor, which t849 (3) leaves to t143.
  // Its decided row float-zero-divisor (policy per-case) picks signed-limits at every nonzero dividend,
  // "finite or infinite" in the row's own words: x divided by a number tending to 0 from the zero's
  // side grows without bound with the quotient's sign, and an infinity is a nonzero end of the order
  // under t144's ends, so the value is the infinity of the operands' format whose sign is the product
  // of the operands' signs (Infinity /Float -0.0 is -Infinity; rule
  // t143-zero-divisor-infinite-dividend, as t143-zero-divisor-signed-limits writes a finite
  // dividend's). With that point a value, each of the five points has one at one format, so t145's
  // some-value reads every two-format infinity pair as the unnamed application (no guard: Infinity
  // /Float 0.0f is one Float none names, as 1.0 /Float 0.0f is at t145-mixed-formats-some-value).
  // Alternatives: t143-infinite-dividend-rest-taken, t143-infinite-dividend-sign-dividend-taken and
  // t145-zero-divisor-infinity-ticket-taken. fArithInf is reached only at a pair fInfPair admits, and
  // its rules cover each point at one format and every point at two, so it has no owise.
  // Alternatives: t849-infinite-operand-rest-taken, t849-indeterminate-rest-taken,
  // t849-zero-times-infinity-held-zero-taken, t849-infinite-divisor-positive-zero-taken and
  // t145-infinity-pair-rest-taken, each a reading of its point the registry did not decide; and the
  // probes t849-subtrahend-sign-kept, t849-product-sign-infinite-factor, t849-sum-sign-first-operand,
  // t849-quotient-sign-dividend, t849-indeterminate-taken-as-limit, t849-sum-opposite-infinities-taken-as-limit,
  // t849-quotient-infinities-taken-as-limit and t849-zero-times-infinity-taken-as-limit, each a sign or a
  // point no reading gives (controls c5130-c5133, c5648, c5649, c5650-c5653, c5134).
  rule fInfPair(A, B) => (isFInf(A) orBool isFInf(B)) andBool fRankable(A) andBool fRankable(B)
    andBool fDatP(A) >=Int 1 andBool fDatE(A) >=Int 1 andBool fDatP(B) >=Int 1 andBool fDatE(B) >=Int 1
  rule fDatNeg(fInf(Neg, _, _)) => Neg
  rule fDatNeg(fVal(F)) => signFloat(F)
  rule fDatNeg(_) => false [owise]
  rule fDatZero(fVal(F)) => F ==Float 0.0
  rule fDatZero(_) => false [owise]
  // One rule per operation, by its constructor (FOp's four), so no two of them overlap.
  // ==Bool and =/=Bool bind looser than andBool (BOOL's priorities), hence their parentheses.
  // At a pair fInfPair holds at, one operand at least is an infinity, so at /Float a finite divisor
  // means an infinite dividend, and a finite dividend an infinite divisor.
  rule fInfPt(fAdd, A, B) => #if isFInf(A) andBool isFInf(B) andBool (fDatNeg(A) =/=Bool fDatNeg(B)) #then ipIndet #else ipOperand #fi
  rule fInfPt(fSub, A, B) => #if isFInf(A) andBool isFInf(B) andBool (fDatNeg(A) ==Bool fDatNeg(B)) #then ipIndet #else ipOperand #fi
  rule fInfPt(fMul, A, B) => #if fDatZero(A) orBool fDatZero(B) #then ipZeroInf #else ipOperand #fi
  rule fInfPt(fDiv, A, B) => #if isFInf(B) #then (#if isFInf(A) #then ipIndet #else ipDivisor #fi)
                             #else (#if fDatZero(B) #then ipZeroDivisor #else ipOperand #fi) #fi
  rule fInfSign(fAdd, A, B) => #if isFInf(A) #then fDatNeg(A) #else fDatNeg(B) #fi
  rule fInfSign(fSub, A, B) => #if isFInf(A) #then fDatNeg(A) #else notBool fDatNeg(B) #fi
  rule fInfSign(fMul, A, B) => fDatNeg(A) =/=Bool fDatNeg(B)
  rule fInfSign(fDiv, A, B) => fDatNeg(A) =/=Bool fDatNeg(B)
  rule [t849-infinite-operand-limit]: fArithInf(true, ipOperand, Op, A, B) => hInf(fInfSign(Op, A, B), fDatP(A), fDatE(A))
  rule [t849-indeterminate-nan]: fArithInf(true, ipIndet, _, A, _) => hNaNAny(fDatP(A), fDatE(A))
  rule [t849-zero-times-infinity-nan]: fArithInf(true, ipZeroInf, _, A, _) => hNaNAny(fDatP(A), fDatE(A))
  rule [t849-infinite-divisor-signed-zero]: fArithInf(true, ipDivisor, _, A, B) => fZeroOf(fDatNeg(A) =/=Bool fDatNeg(B), fDatP(A), fDatE(A))
  rule [t143-zero-divisor-infinite-dividend]: fArithInf(true, ipZeroDivisor, _, A, B) => hInf(fDatNeg(A) =/=Bool fDatNeg(B), fDatP(A), fDatE(A))
  rule [t145-infinity-pair-some-value]: fArithInf(false, _, _, _, _) => hUnnamed
  // A NaN literal as either operand, the other a datum kore.k holds of the same format (fNaNOne), but a
  // NaN dividend at a zero divisor of its format (t143-zero-divisor-nan-dividend, below: t143's
  // zero-divisor point, which kk:t837-float-arith-nan-operand (5) leaves those two quotients to):
  // kk:t837-float-arith-nan-operand's point, decided nan-propagates (registry parameter
  // float-arith-nan-operand; FLOATNAN4, 2026-12-01): a NaN of the operands' format whose datum no
  // sentence names, hNaNAny (rule t837-arith-nan-propagates). That reading's words name "the
  // operands' format", two operands of one format, so the rule needs one format (k-rust-a8's ruling (2)
  // of 2026-12-01: the format premise is what the deciding sentence's words require); operands of two
  // formats are kk:t145-float-arith-two-formats's (t837 (5)): rule t145-nan-two-formats-unnamed, below.
  // Alternatives: nan-no-value (t837-arith-nan-no-value-taken), and the declaration reading FLOATNAN3
  // took before t837's row, hDeclSilent (t837-arith-declaration-taken).
  rule [t837-arith-nan-propagates]: fArithNan(true, A, _) => hNaNAny(fDatP(A), fDatE(A))
  // A NaN literal beside a held datum of another format (FLOAT145, a8, 2026-12-01; t145's scope at main
  // 64e575ae51): kk:t145-float-arith-two-formats decides only the result's format, and the value is the
  // one-format answer, here t837's nan-propagates, a NaN; t145's decided some-value leaves its format
  // unnamed (t145 (reason, last paragraph): "1.0f +Float NaN is a NaN by kk:t837-float-arith-nan-
  // operand's nan-propagates, of a format the text does not name"). One element no sentence names,
  // written as the unnamed application (hUnnamed), as hNaNAny is at one format; no reader takes it as a
  // NaN of a named format. Existence basis (c): the decided readings t837 nan-propagates and t145
  // some-value, a strict end open on both. Alternative: t145-nan-two-formats-ticket-taken (the lesser
  // ticket, the reading before FLOAT145).
  rule [t145-nan-two-formats-unnamed]: fArithNan(false, A, B) => hUnnamed requires fNaNPair(A, B)
  rule fArithNan(false, A, B) => hTicket(tLess(fTk(A), fTk(B))) requires notBool fNaNPair(A, B)
  // Existence basis (c) (a8's ruling 2026-12-01 23:50): t145's decided some-value states that the value
  // exists where the one-format operation has one, which +Float, -Float, *Float and /Float have at
  // every two numbers (exact, t804's rounding, t143's decided zero-divisor picks); a strict end that
  // reads it is open on t145.
  rule [t145-mixed-formats-some-value]: fArithFmt(false, _, _, _) => hUnnamed
  rule fArithFmt(true, Op, X, Y) => fArithBy(Op ==K fDiv andBool Y ==Float 0.0, Op, X, Y)
  // A zero divisor: kk:t143-float-special-operands's point zero-divisor, decided per case (parameter
  // float-zero-divisor, measured; policy per-case). /Float is not total and writes no #False at a zero
  // divisor; the picks by the dividend X, a number of the divisor's format:
  //   - X not zero: signed-limits, the infinity of the quotient's sign, negative where exactly one of
  //     X and the zero Y is negative (the zero's sign is its written one, t290's written-sign). kore.k
  //     writes that token of the format (hInf), as at t143-neg-infinity-named, and asks the host
  //     nothing but the two signs (a host infinity would be written ticketFloatInfinity, fArithCls);
  //   - X a zero of either sign: nan-and-negative-zero, a NaN of the format whose datum no sentence
  //     names (hNaNAny), as at t143-abs-nan-of-format; the quotient of two zeros has no sign.
  // Dispatched by Bool (fDivZero: the dividend zero), so the two picks are apart by their patterns.
  // A NaN dividend at a zero divisor of its format is the pick nan-and-negative-zero too (rule
  // t143-zero-divisor-nan-dividend, at fArith). An infinite dividend over a zero divisor is the
  // infinity of the signs' product (fInfPt classes it ipZeroDivisor; rule
  // t143-zero-divisor-infinite-dividend, argued below from the row's "finite or infinite"; NUMERIC2,
  // B3N-F04: before, this comment said it kept a ticket, which no rule does). Alternatives: each pick taken at every case (t143-zero-divisor-signed-limits-taken,
  // t143-zero-divisor-nan-and-negative-zero-taken) and the reading rest, some value or none per
  // interpretation, the residual of unknown definedness (t143-zero-divisor-rest-taken); control
  // c1767-kdfollowb-t143-zero-divisor-picks (c507 the nonzero dividend).
  rule fArithBy(true, _, X, Y) => fDivZero(X ==Float 0.0, X, Y)
  rule [t143-zero-divisor-signed-limits]: fDivZero(false, X, Y)
    => hInf(signFloat(X) =/=Bool signFloat(Y), precisionFloat(X), exponentBitsFloat(X))
  rule [t143-zero-divisor-nan-and-negative-zero]: fDivZero(true, X, _)
    => hNaNAny(precisionFloat(X), exponentBitsFloat(X))
  rule [t143-zero-divisor-nan-dividend]: fArith(fDiv, fNaN(N, M), fVal(Y)) => hNaNAny(N, M)
    requires Y ==Float 0.0 andBool precisionFloat(Y) ==Int N andBool exponentBitsFloat(Y) ==Int M
  rule fArithBy(false, Op, X, Y) => fArithQ(Op, X, Y, fExactOf(Op, X, Y))
  rule fArithQ(Op, X, Y, fq(Z, _, _)) => fArithZero(Op ==K fSub andBool fPosZero64(X) andBool fPosZero64(Y), precisionFloat(X), exponentBitsFloat(X), Op, X, Y)
    requires Z ==Int 0
  rule fArithQ(Op, X, Y, fq(Z, D, E)) => fArithCls(fClassFq(fq(Z, D, E), precisionFloat(X), exponentBitsFloat(X)), Op, X, Y)
    requires Z =/=Int 0
  rule fArithZero(true, N, M, _, _, _) => hPosZero(N, M)
  // One rule per operation, by its constructor (FOp's four), so no two of them overlap.
  rule fArithZero(false, N, M, fAdd, X, Y) => fSumZero(fNegZero(X) andBool fNegZero(Y), N, M, fAdd, X, Y)
  rule fArithZero(false, N, M, fSub, X, Y) => fSumZero(fNegZero(X) andBool fPosZero(Y), N, M, fSub, X, Y)
  // An exact zero product or quotient of finite operands (one operand of *Float a zero; the dividend
  // of /Float a zero, the divisor not, a zero divisor being answered at fArithBy):
  // kk:t143-float-special-operands's point zero-product-sign, which the registry decides operand-signs
  // (parameter float-zero-product-sign): the sign of the product or quotient is the product of the
  // operands' signs, a zero's included, so the zero is negative exactly where one operand is
  // negative: -0.0 *Float 1.0 and 0.0 /Float -1.0 are -0.0, -0.0 *Float -1.0 is 0.0. kore.k decides
  // that sign and writes the zero (fZeroOf), asking the host only for the operands' signs (rules
  // t143-zero-product-sign-operand-signs, t143-zero-quotient-sign-operand-signs). Alternative:
  // exact-value-sign, the positive zero at each (t143-zero-product-sign-exact-value-sign-taken).
  rule [t143-zero-product-sign-operand-signs]: fArithZero(false, N, M, fMul, X, Y) => fZeroOf(signFloat(X) =/=Bool signFloat(Y), N, M)
  rule [t143-zero-quotient-sign-operand-signs]: fArithZero(false, N, M, fDiv, X, Y) => fZeroOf(signFloat(X) =/=Bool signFloat(Y), N, M)
  // An exact zero sum or difference: kk:t143-float-special-operands's point zero-result-sign,
  // decided per case (parameter float-zero-result-sign, measured; policy per-case, picks
  // signed-limits and nan-and-negative-zero). Where both addends are negative zeros (X +Float Y at
  // -0.0 and -0.0, X -Float Y at -0.0 and 0.0) the pick is nan-and-negative-zero, the negative zero,
  // which the host's sum is there; at every other exact zero (equal nonzero operands cancelling,
  // zeros of opposite sign, two positive zeros) signed-limits, the positive zero of the format,
  // which kore.k writes. Alternatives: each case taken at the other pick
  // (t143-zero-result-sign-signed-limits-taken, t143-zero-result-sign-nan-and-negative-zero-taken)
  // and the reading rest, one zero none named (t143-zero-result-sign-rest-taken).
  rule [t143-zero-result-sign-signed-limits]: fSumZero(false, N, M, _, _, _) => hPosZero(N, M)
  rule [t143-zero-result-sign-nan-and-negative-zero]: fSumZero(true, _, _, Op, X, Y) => hFloat(fHost(Op, X, Y))
  rule fNegZero(F) => F ==Float 0.0 andBool signFloat(F)
  rule fPosZero(F) => F ==Float 0.0 andBool notBool signFloat(F)
  rule fArithCls(fcExact, Op, X, Y) => hFloat(fHost(Op, X, Y))
  rule [t804-inexact-arithmetic-rounding]: fArithCls(C, Op, X, Y) => hFloat(fHost(Op, X, Y)) requires C =/=K fcExact
  rule fPosZero64(F) => precisionFloat(F) ==Int 53 andBool exponentBitsFloat(F) ==Int 11 andBool F ==Float 0.0 andBool notBool signFloat(F)
  rule fHost(fAdd, X, Y) => X +Float Y
  rule fHost(fSub, X, Y) => X -Float Y
  rule fHost(fMul, X, Y) => X *Float Y
  rule fHost(fDiv, X, Y) => X /Float Y
  // The exact result q = Z / D * 2^E, from each operand's signed significand I and exponent U (the
  // datum I * 2^U, as the writer finds it: fE2, then Float2Int of an exact scaling; I is 0 at a
  // zero). A sum or difference is taken at the lesser exponent, so every power is of an exponent not
  // negative; a quotient keeps its denominator positive. fExactBy at a zero divisor is never read
  // (fArithBy answers it first); its rule there states only that fExactBy is total.
  // TOTALFIX6 (a8 via e1's HOOKDOMAIN measure, 2026-12-04): fUlpOf's formula has a value at fields
  // >= 1 alone (2^(M-1), fMinE, fE2's fPow2), and that a Float's fields are >= 1 is no fact: under
  // kk:t442-float-nonpositive-format-field (5) and kk:t90-float-literal-forms's productions a field of
  // 0 may name a format, whose data no sentence states. fUlpOf is an Int and carries no ticket, so (b)
  // by the declaration: the equation keeps its formula's own domain, and at a field of 0 or less the
  // value is the one integer fUlpOf's `total` states and no sentence names (as TOTALFIX2 left fEmax
  // and fMinE). Its callers (fExactOf, fRndPast, fRootBy, fRootCmp, fRemExactBy, fRemTieBy, fRemTwice,
  // fPowDatum, fFmtEBy) test no field themselves; the HVal heads they are reached from do, and ticket
  // first (ticketFloatForm): fArith, fRnd, fRoot and fGap (TOTALFIX7) and fFmtHexBy (TOTALFIX6), so
  // that unnamed integer is never read into a value. Every Float a text gives has fields >= 2
  // (fFmtTk), so no value moves.
  rule fUlpOf(F) => maxInt(fE2(absFloat(F), fMinE(precisionFloat(F), exponentBitsFloat(F)), 2 ^Int (exponentBitsFloat(F) -Int 1) -Int 1,
                               precisionFloat(F), exponentBitsFloat(F)) -Int precisionFloat(F) +Int 1,
                           fMinE(precisionFloat(F), exponentBitsFloat(F)))
    requires precisionFloat(F) >=Int 1 andBool exponentBitsFloat(F) >=Int 1
  rule fSigAt(F, U) => #if signFloat(F) #then 0 -Int fSigOf(absFloat(F), U, precisionFloat(F), exponentBitsFloat(F))
                       #else fSigOf(absFloat(F), U, precisionFloat(F), exponentBitsFloat(F)) #fi
  rule fExactOf(Op, X, Y) => fExactAt(Op, X, fUlpOf(X), Y, fUlpOf(Y))
  rule fExactAt(Op, X, UX, Y, UY) => fExactBy(Op, fSigAt(X, UX), UX, fSigAt(Y, UY), UY)
  rule fExactBy(fAdd, A, UA, B, UB) => fq(A *Int (2 ^Int (UA -Int minInt(UA, UB))) +Int B *Int (2 ^Int (UB -Int minInt(UA, UB))), 1, minInt(UA, UB))
  rule fExactBy(fSub, A, UA, B, UB) => fq(A *Int (2 ^Int (UA -Int minInt(UA, UB))) -Int B *Int (2 ^Int (UB -Int minInt(UA, UB))), 1, minInt(UA, UB))
  rule fExactBy(fMul, A, UA, B, UB) => fq(A *Int B, 1, UA +Int UB)
  rule fExactBy(fDiv, A, UA, B, UB) => fq(A, B, UA -Int UB) requires B >Int 0
  rule fExactBy(fDiv, A, UA, B, UB) => fq(0 -Int A, 0 -Int B, UA -Int UB) requires B <Int 0
  rule fExactBy(fDiv, _, _, B, _) => fq(0, 1, 0) requires B ==Int 0
  // |q| for fClassQ, two positive integers: at E not negative the numerator carries 2^E, else the
  // denominator 2^-E, so no power of a negative exponent is read.
  rule fClassFq(fq(Z, D, E), N, M) => fClassQ(absInt(Z) *Int (2 ^Int E), D, N, M) requires E >=Int 0
  rule fClassFq(fq(Z, D, E), N, M) => fClassQ(absInt(Z), D *Int (2 ^Int (0 -Int E)), N, M) requires E <Int 0

  // FLOATREST (2026-11-29): exponentFloat, Float2Int at a non-finite operand, and floatFormat at the
  // conversion b. None is evaluated by krust, kore.k's host, but Float2Int (exponentFloat,
  // floatFormat: e1's E4 inventory), so no host hook is called below but the reader's. The reader's
  // own Float2Int (fSigOf) takes an integer below 2^N, N <= 16384 in the exact box, exact by
  // docs/FLOAT-CONTRACT.md section 3.2 and far inside its 2^24-bit HostRefused bound (section 2).
  rule hookSig("FLOAT.exponent")    => hsig(ListItem("FLOAT.Float"), "INT.Int")
  rule hookSig("FLOAT.float2int")   => hsig(ListItem("FLOAT.Float"), "INT.Int")
  rule hookSig("STRING.floatFormat") => hsig(ListItem("FLOAT.Float") ListItem("STRING.String"), "STRING.String")
  rule hookValue("FLOAT.exponent", ListItem(hFl(D)))  => fExpo(D)
  rule hookValue("FLOAT.float2int", ListItem(hFl(D))) => fF2i(D)
  rule hookValue("STRING.floatFormat", ListItem(hFl(D)) ListItem(hStr(S))) => fFmtStr(D, S)
  rule ticketFloatPointUnread() => "unsupported:float-point-unread"
  // exponentFloat (1524-1527): kk:t728-float-exponent's open point, whether the value is the biased
  // exponent field or the exponent e of the datum's value (+ or -) 1.f x 2^e, which the registry
  // decides exponent (parameter float-exponent-value). The entry's dispute is inside the function, so
  // kore.k computes it in K (HOOK-PLAN 6.2 (a), INT.powmod's pattern), and krust does not evaluate
  // FLOAT.exponent besides. At a normal datum (e >= 2 - 2^(M-1), not below the format's normal range,
  // t728 (2)) e is the greatest K with 2^K <= |F|, which fE2 finds by exact comparisons with powers of
  // two, the writer's own step: rule t728-float-exponent-exponent. At a zero the reading names no e,
  // and exponentFloat is total, so its value is one integer the text does not name (t728 (3), (4)(b);
  // kk:t296-total-silent-hook): the unnamed application, rule t728-exponent-zero-unnamed. Alternative:
  // the reading field, e + 2^(M-1) - 1 at a normal datum and 0 at a zero (t728-field-taken, both
  // rules). A subnormal datum, a NaN and the infinities are not ruled by t728 (its (6)): a token keeps its own
  // ticket (a NaN literal: FLOATNAN, below), a subnormal datum t825's emin (below), a past-range literal its
  // ticket as at every hook but the four t296 rules name.
  //   FLOATNAN (k-rust-a8's ruling of 2026-11-30): at a NaN literal no sentence states the value: t728
  // (6) lists a NaN as not ruled under either reading (as kk:t825-float-exponent-subnormal (6) does),
  // and (1524) names no value there. So only the declaration constrains the application, and the text
  // decides by its own: where it writes expo's one-value fact (the functional axiom kompile writes for
  // K's declaration, function and total, domains.md:1527), exactly one integer no sentence names
  // (kk:t296-total-silent-hook), the unnamed application; where it writes none, t468's point, decided
  // rest (kk:t405-hook-attribute reason (14)), the residual. Rule t296-exponent-nan-declared answers
  // hDeclSilent, which section 9's declSilentEv decides by that fact. Probe: the encoding's all-ones
  // field 2^M - 1 (t728 (6)'s parenthetical, a NaN under field; t296-exponent-nan-field-taken).
  rule fExpo(fVal(F)) => fExpoBy(F ==Float 0.0, F)
  rule [t296-exponent-nan-declared]: fExpo(fNaN(_, _)) => hDeclSilent
  rule fExpo(fInf(_, _, _)) => hTicket(ticketFloatInfinity())
  rule fExpo(fSome(T)) => hTicket(T)
  rule fExpo(fMaybe(T)) => hTicket(T)
  // Existence basis (c) (a8's ruling 2026-12-01 23:50): t728's decided reading exponent states a value
  // (value some) at a zero too; a strict end that reads it is open on t728.
  rule [t728-exponent-zero-unnamed]: fExpoBy(true, _) => hUnnamed
  rule fExpoBy(false, F)
    => fExpoAt(fE2(absFloat(F), fMinE(precisionFloat(F), exponentBitsFloat(F)), 2 ^Int (exponentBitsFloat(F) -Int 1) -Int 1, precisionFloat(F), exponentBitsFloat(F))
                 >=Int 2 -Int 2 ^Int (exponentBitsFloat(F) -Int 1),
               fE2(absFloat(F), fMinE(precisionFloat(F), exponentBitsFloat(F)), 2 ^Int (exponentBitsFloat(F) -Int 1) -Int 1, precisionFloat(F), exponentBitsFloat(F)),
               exponentBitsFloat(F))
    requires precisionFloat(F) >=Int 1 andBool exponentBitsFloat(F) >=Int 1
  // TOTALFIX6: a nonzero datum at a field of 0 or less (b): such a format is named under no decided
  // reading (t442's no-value, t90's prose-form) and its data's exponent under none (t90's productions
  // admit p0x0 and state no datum of it), so the answer is the point the reader's own ticket for that
  // format's literal names (fFmtTk), never a value; t728's emin and e are stated only from M >= 1.
  rule fExpoBy(false, F) => hTicket(ticketFloatForm()) requires precisionFloat(F) <Int 1 orBool exponentBitsFloat(F) <Int 1
  rule [t728-float-exponent-exponent]: fExpoAt(true, E, _) => hInt(E)
  // A subnormal datum (FLOATSUP, 2026-12-03): nonzero, its leading bit below the normal range. Under
  // t728's decided exponent the value is the exponent the representation records, and the
  // representation K describes writes a subnormal datum 0.f x 2^emin, with no leading 1 (1487-1488;
  // kk:t825-float-exponent-subnormal (2)): t825's point, readings field, exponent-emin and
  // exponent-leading-bit, decided exponent-emin (registry parameter float-exponent-subnormal). So the
  // value is emin = 2 - 2^(M-1), the least normal exponent, -1022 at binary64 and -126 at binary32
  // (rule t825-exponent-subnormal-emin), at every format. Alternatives: field, 0
  // (t825-field-taken), and exponent-leading-bit, floor(log2 |F|) (t825-exponent-leading-bit-taken).
  rule [t825-exponent-subnormal-emin]: fExpoAt(false, _, M) => hInt(2 -Int 2 ^Int (M -Int 1)) requires M >=Int 1
  // Float2Int (1653-1655, 1662) at a NaN literal and at a token Infinity:
  // kk:t143-float-special-operands's point float2int-non-finite, whose one reading is rest (registry
  // parameter float-to-int-non-finite): the sentence names the nearest integer, and no integer is
  // nearest a NaN, nor an infinity under t144's ends, while under t144's rest the token's value is
  // the interpretation's; Float2Int is total, so its value is one integer the text does not name
  // (kk:t296-total-silent-hook, whose own instance Float2Int(NaN) is): the unnamed application. A
  // reading with no value there contradicts total (t296 (4)) and is none. At a number, the rounding
  // to the nearest integer and its ties, not read yet (ticketFloatPointUnread).
  // Existence basis (c) (a8's ruling 2026-12-01 23:50): t143's decided reading rest at
  // float2int-non-finite has value some (one integer per interpretation); a strict end that reads it is
  // open on t143. (t296's "total" is the K declaration's and is not the basis here.)
  rule [t143-float2int-non-finite-rest]: fF2i(fNaN(_, _)) => hUnnamed
  rule [t143-float2int-infinity-rest]: fF2i(fInf(_, _, _)) => hUnnamed
  rule fF2i(fVal(_)) => hTicket(ticketFloatPointUnread())
  rule fF2i(fSome(T)) => hTicket(T)
  rule fF2i(fMaybe(T)) => hTicket(T)
  // Float2String(Float, format) (1806-1808, 1814) at a number and the format "%Rb", MPFR's conversion
  // b of type R: kk:t797-floatformat-hex-binary (2) and (7), under every reading of its open point
  // (the leading digit of a and A, which b does not reach): the manual gives each Float a string, so
  // the application has exactly one value, and its layout is MPFR's alone to state, which no sentence
  // names: the unnamed application. At "%Ra" and "%RA", fFmtHexBy below; at "%Re" and "%RE",
  // fFmtEBy below, which fFmtHexBy's false case reaches. Any other format, and a literal that is no
  // number, not read yet. Each format is dispatched by Bool, one rule per value, so no two overlap.
  rule [t797-floatformat-binary-unnamed]: fFmtStr(fVal(_), S) => hUnnamed requires S ==String "%Rb"
  rule fFmtStr(fVal(F), S) => fFmtHexBy(S ==String "%Ra" orBool S ==String "%RA", F, S) requires S =/=String "%Rb"
  // T797REST (2026-11-30), widened by KDFLOATFMT (2026-11-30): Float2String at "%Ra" and "%RA",
  // MPFR's conversions a and A of type R (hexadecimal, C99 style), at a nonzero number F.
  // kk:t797-floatformat-hex-binary read only values exact at every precision of the mpfr_t (16.0, 1.0;
  // its (3)), because the precision of the mpfr_t carrying the Float is kk:t472-floatformat-mpfr-precision's
  // open point (6), and listed every other value as not ruled (its (9)). The registry decides that
  // point own-precision (parameter floatformat-input-precision; t472's reading: the mpfr_t that carries
  // a Float F to mpfr_printf has F's precision, the N of its format). A number of format pNxM is
  // I * 2^U with |I| < 2^N, the subnormal range included (fewer significant bits, not more), so an
  // mpfr_t of precision N holds every number of the format exactly, and no rounding mode bears. So at
  // every nonzero F, as at 2^K, the manual gives F one string ((2), function: exactly one), its layout
  // C's [-]0xh.hhhhp±d with as many hexadecimal digits after the point as an exact representation with
  // no trailing zeros takes ((4), MPFR's sentence on a missing precision for a, A and b), and the
  // leading digit h is t797's open point (5): digit-1, digit-2, digit-4, digit-8 or rest, each reading
  // stated "at every nonzero real value". The registry decides rest (parameter
  // floatformat-hex-leading-digit), whose value is some (one string), and names none of the four: the
  // application has one value of a string no sentence names, the unnamed application (hUnnamed, as
  // t143-float2int-non-finite-rest writes a rest whose value is some): rule
  // t797-floatformat-hex-leading-digit-rest. Under t472's other reading, rest (some precision per
  // interpretation), the string would still be one per interpretation, unnamed, so the answer here is
  // the same; own-precision is what carries t797's reading from 2^K to every nonzero number.
  // A zero (either sign: --Float 0.0 ==Float 0.0) is kk:t808-floatformat-hex-zero's, not t797's (whose
  // point and readings are stated at a nonzero real value only): with no precision, flag, width or
  // rounding field the string is settled under every reading, "0x0p+0" under a and "0X0P+0" under A
  // (t808 (3), (4): C fixes a zero's exponent at zero, the exact representation with no trailing zeros
  // has the one digit 0 and no point, then p, a plus sign and the exponent 0 in decimal), and whether a
  // minus sign comes first at the negative zero is t808 (5), whose readings are aliases of
  // kk:t472-floatformat-mpfr-precision's point zero-sign, decided negative-sign (registry
  // floatformat-negative-zero-sign): rule t808-floatformat-hex-zero, the sign written by t472's own
  // fFmtSign (rule t472-floatformat-negative-sign) at the zero's significand 0, so
  // t472-zero-sign-negative-value-taken reaches it too. A NaN and the infinities never reach here: fVal holds a number, a
  // NaN literal, the token Infinity and a past-range literal having constructors of their own (fNaN,
  // fInf, fOvf; t144-floatformat-infinity-ends writes the infinities), and a hook's Float result
  // reaches another hook only as the \dv floatDv writes, which stops at a NaN or an infinite result
  // (floatDvBy) and is read back as a literal. K, the greatest K with
  // 2^K <= |F| (fE2, as exponentFloat finds it, by exact comparisons with powers of two, the subnormal
  // range included), is the exponent the alternatives' strings are written from; the default does not
  // read it. Dispatched by Bool, one rule per value, so no two overlap. Alternatives:
  // t797-digit-1-taken, t797-digit-2-taken, t797-digit-4-taken and t797-digit-8-taken, each writing its
  // reading's string where |F| is 2^K (no digit after the point), and leaving rest's answer elsewhere.
  rule fFmtHexBy(false, F, S) => fFmtEBy(S ==String "%Re" orBool S ==String "%RE", F, S)
    requires precisionFloat(F) >=Int 1 andBool exponentBitsFloat(F) >=Int 1
  rule fFmtHexBy(true, F, S)
    => fFmtHexAt(F =/=Float 0.0, F, fE2(absFloat(F), fMinE(precisionFloat(F), exponentBitsFloat(F)), 2 ^Int (exponentBitsFloat(F) -Int 1) -Int 1, precisionFloat(F), exponentBitsFloat(F)), S)
    requires precisionFloat(F) >=Int 1 andBool exponentBitsFloat(F) >=Int 1
  // TOTALFIX6: a datum at a field of 0 or less, at every conversion (b): the digits of a, A, e and E
  // are written from the format's own precision and exponent range (t472's own-precision, fE2,
  // fUlpOf), which no reading states at such a format (t442 (5); t90's productions name it and no
  // datum of it), so the answer is the reader's ticket for that format's literal (fFmtTk), and no
  // string is written from fUlpOf's unnamed integer there.
  rule fFmtHexBy(_, F, _) => hTicket(ticketFloatForm()) requires precisionFloat(F) <Int 1 orBool exponentBitsFloat(F) <Int 1
  rule [t797-floatformat-hex-leading-digit-rest]: fFmtHexAt(true, _, _, _) => hUnnamed
  rule [t808-floatformat-hex-zero]: fFmtHexAt(false, F, _, S) => hStr(fFmtSign(F, 0) +String #if S ==String "%RA" #then "0X0P+0" #else "0x0p+0" #fi)
  // T472PREC (2026-11-30): Float2String(F, "%Re") and Float2String(F, "%RE") at a number F, one
  // conversion e or E of type R with no flag, width, precision or rounding field:
  // kk:t472-floatformat-mpfr-precision. Why in K: krust, kore.k's host, does not evaluate
  // STRING.floatFormat (crates/k-rust-backend/src/builtin/evaluated.rs, NOT_EVALUATED), and t472 shows
  // three convention disputes inside the function, its open points (6), (5)(d) and (5)(e), each decided
  // by the registry, so kore.k computes the string in K (HOOK-PLAN 6.2 (a); t728's fExpo is the
  // precedent), from the datum's exact rational I * 2^U (fSigAt, fUlpOf) in integers alone.
  //   Settled for the versions read (t472 (4), (5)(a) to (5)(c)): with no rounding field the rounding is
  // to nearest, ties to even (4)(a); no precision written at e and E, the digits after the point are
  // ceil(p log(2)/log(10)) (4)(b); the style [-]d.ddde+-dd, one digit before the point, nonzero unless
  // the value is zero, E for e at E, a zero's exponent zero (5)(c); no width, no padding (5)(a). With
  // at least one digit after the point no # flag is needed for the point. The three decided points:
  //   p, the precision of the mpfr_t, is the Float's own N (t472 (6), registry floatformat-input-precision,
  // decided own-precision): rule t472-floatformat-own-precision, the digit count the least D with
  // 10^D >= 2^N (fDig10; 2^N is no power of ten at N >= 1, so that D is ceil(N log(2)/log(10))): 16 at
  // binary64, 8 at binary32. Alternative: rest, the mpfr_t's precision per interpretation, so the string
  // is one no sentence names, the unnamed application (t472-input-precision-rest-taken).
  //   The exponent's digits (t472 (5)(d), registry floatformat-exponent-digits, decided two-digit): at
  // least two, more only as needed, rule t472-floatformat-exponent-two-digit. Alternative: minimal
  // (t472-exponent-digits-minimal-taken).
  //   The sign (t472 (5)(e), registry floatformat-negative-zero-sign, decided negative-sign): a minus
  // sign where the value's sign is negative, the negative zero among them, rule
  // t472-floatformat-negative-sign. Alternative: negative-value, a minus only at a value less than zero
  // (t472-zero-sign-negative-value-taken). Elsewhere the two readings agree.
  rule fFmtEBy(false, _, _) => hTicket(ticketFloatPointUnread())
  rule [t472-floatformat-own-precision]: fFmtEBy(true, F, S) => hStr(fFmtEText(F, fSigAt(F, fUlpOf(F)), fUlpOf(F), fDig10(precisionFloat(F), 0), S ==String "%RE"))
  rule fDig10(N, D) => D requires (10 ^Int D) >=Int (2 ^Int N)
  rule fDig10(N, D) => fDig10(N, D +Int 1) requires (10 ^Int D) <Int (2 ^Int N)
  rule fFmtEText(F, I, U, P, Up) => fFmtSign(F, I) +String fFmtEMag(I ==Int 0, absInt(I), U, P, Up)
  rule [t472-floatformat-negative-sign]: fFmtSign(F, _) => #if signFloat(F) #then "-" #else "" #fi
  // A zero: every digit 0 and the exponent zero ((5)(c)). Else |F| = A / B with A = |I| * 2^max(U, 0)
  // and B = 2^max(-U, 0), X = floor(log10(A / B)) (L the difference of the two numerals' lengths, so X
  // is L or L - 1), M the integer nearest A / B * 10^(P - X), ties to even ((4)(a)); M = 10^(P + 1)
  // where the rounding carries, written 10^P at X + 1.
  rule fFmtEMag(true, _, _, P, Up) => fFmtEOut(0, 0, P, Up)
  rule fFmtEMag(false, A, U, P, Up)
    => fFmtEMagX(A *Int (2 ^Int maxInt(U, 0)), 2 ^Int maxInt(0 -Int U, 0), P, Up)
  rule fFmtEMagX(A, B, P, Up) => fFmtEMagAt(A, B, fLog10At(A, B, lengthString(Int2String(A)) -Int lengthString(Int2String(B))), P, Up)
  rule fLog10At(A, B, L) => #if fGe10(A, B, L) #then L #else L -Int 1 #fi
  rule fGe10(A, B, L) => A >=Int B *Int (10 ^Int L) requires L >=Int 0
  rule fGe10(A, B, L) => A *Int (10 ^Int (0 -Int L)) >=Int B requires L <Int 0
  rule fFmtEMagAt(A, B, X, P, Up)
    => fFmtEOutAt(fRne(A *Int (10 ^Int maxInt(P -Int X, 0)), B *Int (10 ^Int maxInt(X -Int P, 0))), X, P, Up)
  rule fFmtEOutAt(M, X, P, Up) => fFmtEOut(M, X, P, Up) requires M <Int (10 ^Int (P +Int 1))
  rule fFmtEOutAt(M, X, P, Up) => fFmtEOut(M /Int 10, X +Int 1, P, Up) requires M >=Int (10 ^Int (P +Int 1))
  rule fRne(A, B) => fRneAt(A /Int B, A %Int B, B) requires B =/=Int 0
  rule fRneAt(Q, R, B) => Q +Int 1 requires 2 *Int R >Int B
  rule fRneAt(Q, R, B) => Q requires 2 *Int R <Int B
  rule fRneAt(Q, R, B) => Q +Int (Q %Int 2) requires 2 *Int R ==Int B
  rule fFmtEOut(M, X, P, Up)
    => Int2String(M /Int (10 ^Int P)) +String "." +String fPad(Int2String(M %Int (10 ^Int P)), P)
       +String #if Up #then "E" #else "e" #fi +String #if X <Int 0 #then "-" #else "+" #fi +String fFmtExpDigits(absInt(X))
    requires P >=Int 0
  rule [t472-floatformat-exponent-two-digit]: fFmtExpDigits(X) => fPad(Int2String(X), 2)
  // At a NaN literal and a format of one conversion, %R and its letter with no flag, width,
  // precision or rounding letter (CLOSE3): kk:t472-floatformat-mpfr-precision (4)(d), settled for
  // the version read, writes a NaN as nan at a, b, e, f and g and NAN at A, E, F and G, with - before
  // it where that NaN's sign is negative and nothing more with no flag, and (5)(a) adds no padding
  // with no width; which sign the literal's NaN has, (4)(d) leaves to kk:t90-float-literal-forms (3).
  // That is t90's point nan-literal-sign, which the registry decides one-positive-nan (parameter
  // float-nan-literal-identity, decided: the one element of the format's NaN literals is a NaN whose
  // sign is positive), so the string is nan or NAN, with no sign. Neither the format of the literal
  // nor its spelling bears: MPFR writes no payload and no format. Alternative: t90's reading rest,
  // the sign open per interpretation, so Float2String's one value there is nan or -nan, which no
  // sentence names: the unnamed application (t90-nan-literal-sign-floatformat-rest-taken).
  rule [t90-nan-literal-sign-floatformat]: fFmtStr(fNaN(_, _), S) => hStr(#if fFmtInfUp(S) #then "NAN" #else "nan" #fi)
    requires fFmtInfLow(S) orBool fFmtInfUp(S)
  // Any other format at a NaN literal (a flag, width, precision or rounding letter): such a format is
  // not read yet at any operand (ticketFloatPointUnread, as at a number), which is no NaN point (FLOATNAN).
  rule fFmtStr(fNaN(_, _), S) => hTicket(ticketFloatPointUnread()) requires notBool (fFmtInfLow(S) orBool fFmtInfUp(S))
  // At a token Infinity or -Infinity and a format of one conversion, %R and its letter with no flag,
  // width, precision or rounding letter: kk:t472-floatformat-mpfr-precision (4)(d), settled for the
  // version read, writes a value that is not real as inf at a, b, e, f and g and INF at A, E, F and G,
  // with - before it at a negative value and nothing more with no flag, and (5) adds no padding with
  // no width. Which value the token names is kk:t144-float-comparisons's open point, decided ends
  // (registry float-infinity-token-order): Infinity the infinity above every value, -Infinity the one
  // below, whose sign is negative (as t144-infinity-sign-ends reads it), so the string is the token's
  // sign and inf or INF. Alternative: rest, the token's value open, t144-floatformat-rest-taken.
  rule fFmtInfLow(S) => S ==String "%Ra" orBool S ==String "%Rb" orBool S ==String "%Re" orBool S ==String "%Rf" orBool S ==String "%Rg"
  rule fFmtInfUp(S) => S ==String "%RA" orBool S ==String "%RE" orBool S ==String "%RF" orBool S ==String "%RG"
  rule [t144-floatformat-infinity-ends]: fFmtStr(fInf(Neg, _, _), S)
    => hStr(#if Neg #then "-" #else "" #fi +String #if fFmtInfUp(S) #then "INF" #else "inf" #fi)
    requires fFmtInfLow(S) orBool fFmtInfUp(S)
  rule fFmtStr(fInf(_, _, _), S) => hTicket(ticketFloatInfinity()) requires notBool (fFmtInfLow(S) orBool fFmtInfUp(S))
  rule fFmtStr(fSome(T), _) => hTicket(T)
  rule fFmtStr(fMaybe(T), _) => hTicket(T)

  // FLOATZERO (2026-11-29): the transcendental hooks, atan2, Float2String and String2Float, at the
  // points their entries rule. At each point read below the text states the value itself (1.0, a
  // zero of the format, an unnamed value, none), so no host hook is called there but the reader's and
  // the comparisons'. FLOATSUP (2026-12-03) and FLOATSUP7: at a computed irrational result of exp,
  // cos, sin, atan, atan2, log, tan, asin and acos at binary64, decided nearest-even, kore.k takes the
  // host's hook, which docs/FLOAT-CONTRACT.md section 3.7 states as the nearest datum inside the
  // transcendental box (section 2), binary64 among it (a8's ruling HOSTCLAIM, amended 2026-12-15).
  //   A zero of the format whose sign is unnamed (hZeroAny(N, M)): a result the text states to have
  // the value 0, a datum of the operand's format, and names neither zero of (kk:t247-float-round-integral
  // (4)'s form, which kk:t725-float-exp-sin-cos-atan (3), kk:t531-float-log-tan-asin-acos (3) and
  // kk:t532-float-atan2's ordinate-first answer take). The operation is a function and the text
  // states a value, so the application is one element, and which datum is named by no sentence: it
  // is written as the unnamed application (encodeH, evHookUnnamed), as hUnnamed is, and read as one
  // element where hookUnnamedBy (section 12) reads its head's value (isUnnHVal). What the text does
  // state of it, its value 0 and its format, is read back where it suffices (unnReads, section 11):
  // by ==Float, <=Float, <Float, >=Float and >Float, whose value is the comparison of the two values
  // (kk:t144-float-comparisons (1)) and so the same at both zeros (0.0 ==Float -0.0 is true, its
  // (2)), so the argument is read as the zero of its format built by Int2Float, which neither of them
  // tells from the other. Every other hook keeps the unnamed argument as before (signFloat, --Float
  // and /Float at it tell the zeros apart).
  //   Float2String's unnamed string (hF2s(D)): the one string Float2String gives the number D, which
  // the text names none of (kk:t471-float2string-spelling), written as the unnamed application too;
  // what t471 states of it, that String2Float of it is D itself, the same element, its format kept,
  // is read back by STRING.string2float alone.
  rule encodeH(_, hZeroAny(_, _)) => evHookUnnamed
  rule encodeH(_, hF2s(_)) => evHookUnnamed
  rule isUnnHVal(hZeroAny(_, _)) => true
  rule isUnnHVal(hF2s(_)) => true
  // At a field of 0 or less no format, so no zero of it, is named (kk:t442's no format), and the
  // comparison reads no argument there (hNoRead, the owise rule).
  rule unnReadAs(H, hZeroAny(N, M)) => hFl(fVal(Int2Float(0, N, M))) requires fCmpHook(H) andBool N >Int 0 andBool M >Int 0
  //   A NaN of the format whose datum is unnamed (hNaNAny(N, M); KDFOLLOWB): a result the text states
  // to be a NaN of the format N, M and names no datum of (t143's decided abs-nan and the zero-divisor
  // pick nan-and-negative-zero), written and read as one element as hZeroAny is. The comparisons'
  // value is false at every NaN (kk:t144-float-comparisons (2)), whichever datum, so they read it as
  // the NaN literal of its format (fNaN), which they tell from no other NaN.
  //   isNaN (FLOATROUND, c4271; k-rust-a8 2026-12-02, after e1's FLOATNAN-K-2: "is a NaN of format F"
  // is a stated fact of an unnamed-datum NaN result, as the rows that give one state it, e.g.
  // float-rem-nan-operand's nan-operand-nan, t837's NaN propagation, t143's abs-nan): isNaN checks
  // whether a Float value is Not-a-Number (domains.md:1541; kk:t141-float-thin-formats (4)), so it
  // is true at every NaN, whichever datum, and the argument is read as the NaN literal of its format,
  // whose isNaN is true (fIsNaN; rule t141-isnan-unnamed-nan-true). Alternative: isNaN of it one
  // Bool none names, the unnamed application, as if the unstated datum left NaN-ness unstated too
  // (mutation t141-isnan-unnamed-nan-unnamed).
  //   Every other hook keeps the unnamed argument (rule t296-nan-datum-unread): signFloat names the
  // datum's sign bit (1532-1536), which no row giving hNaNAny names, so signFloat at it is one Bool
  // none names, the unnamed application by t296-hook-arg-unnamed (signFloat is declared total,
  // 1536); --Float and absFloat at it are a NaN datum's own likewise. Alternative: the sign read as
  // the NaN literal's, positive (t90-nan-literal-sign-positive), as if the result were that literal
  // (mutation t296-nan-sign-literal-read).
  rule encodeH(_, hNaNAny(_, _)) => evHookUnnamed
  rule isUnnHVal(hNaNAny(_, _)) => true
  rule unnReadAs(H, hNaNAny(N, M)) => unnNaNReadBy(fCmpHook(H), H ==String "FLOAT.isNaN", N, M)
  rule unnNaNReadBy(true, _, N, M) => hFl(fNaN(N, M))
  rule [t141-isnan-unnamed-nan-true]: unnNaNReadBy(false, true, N, M) => hFl(fNaN(N, M))
  rule [t296-nan-datum-unread]: unnNaNReadBy(false, false, _, _) => hNoRead
  rule unnReadAs(H, hF2s(D)) => hF2s(D) requires H ==String "STRING.string2float"
  rule readsUnn(H) => fCmpHook(H) orBool H ==String "STRING.string2float" orBool H ==String "FLOAT.isNaN"
  rule fCmpHook(H) => H ==String "FLOAT.eq" orBool H ==String "FLOAT.le" orBool H ==String "FLOAT.lt"
                      orBool H ==String "FLOAT.ge" orBool H ==String "FLOAT.gt"
  rule fB64(F) => precisionFloat(F) ==Int 53 andBool exponentBitsFloat(F) ==Int 11
  rule hookSig("FLOAT.exp")  => hsig(ListItem("FLOAT.Float"), "FLOAT.Float")
  rule hookSig("FLOAT.cos")  => hsig(ListItem("FLOAT.Float"), "FLOAT.Float")
  rule hookSig("FLOAT.sin")  => hsig(ListItem("FLOAT.Float"), "FLOAT.Float")
  rule hookSig("FLOAT.atan") => hsig(ListItem("FLOAT.Float"), "FLOAT.Float")
  rule hookSig("FLOAT.log")  => hsig(ListItem("FLOAT.Float"), "FLOAT.Float")
  rule hookSig("FLOAT.tan")  => hsig(ListItem("FLOAT.Float"), "FLOAT.Float")
  rule hookSig("FLOAT.asin") => hsig(ListItem("FLOAT.Float"), "FLOAT.Float")
  rule hookSig("FLOAT.acos") => hsig(ListItem("FLOAT.Float"), "FLOAT.Float")
  rule hookSig("FLOAT.atan2") => hsig(ListItem("FLOAT.Float") ListItem("FLOAT.Float"), "FLOAT.Float")
  rule hookSig("STRING.float2string") => hsig(ListItem("FLOAT.Float"), "STRING.String")
  rule hookSig("STRING.string2float") => hsig(ListItem("STRING.String"), "FLOAT.Float")
  rule hookValue("FLOAT.exp", ListItem(hFl(D)))  => fTot(fxExp, D)
  rule hookValue("FLOAT.cos", ListItem(hFl(D)))  => fTot(fxCos, D)
  rule hookValue("FLOAT.sin", ListItem(hFl(D)))  => fTot(fxSin, D)
  rule hookValue("FLOAT.atan", ListItem(hFl(D))) => fTot(fxAtan, D)
  rule hookValue("FLOAT.log", ListItem(hFl(D)))  => fPartOf(fxLog, D)
  rule hookValue("FLOAT.acos", ListItem(hFl(D))) => fPartOf(fxAcos, D)
  rule hookValue("FLOAT.tan", ListItem(hFl(D)))  => fPartOf(fxTan, D)
  rule hookValue("FLOAT.asin", ListItem(hFl(D))) => fPartOf(fxAsin, D)
  rule hookValue("FLOAT.atan2", ListItem(hFl(A)) ListItem(hFl(B))) => fAtan2(A, B)
  rule hookValue("STRING.float2string", ListItem(hFl(D))) => fF2s(D)
  rule hookValue("STRING.string2float", ListItem(hF2s(D))) => fS2fBack(D)
  rule hookValue("STRING.string2float", ListItem(hStr(S))) => fS2fStr(fLit(S, fSufAt(S)), S)
  // expFloat, cosFloat, sinFloat and atanFloat, each total (1613, 1615, 1616, 1620), by
  // kk:t725-float-exp-sin-cos-atan, at binary64 alone (its (8)). At either zero exp and cos
  // are 1.0, the one datum of binary64 of value 1 (its (3); rule t725-exp-cos-zero-one), sin and atan
  // a zero of binary64 whose sign no sentence names (t725-sin-atan-zero-sign-unnamed).
  //   At a finite nonzero datum (every fVal is finite; FLOATROUND, k-rust-a8's ruling of 2026-12-02,
  // which supersedes FLOATNAN4's declaration reading here): the real value is irrational, the value of
  // no datum (kk:t725-float-exp-sin-cos-atan (4); a datum's value is rational, 1478-1490, at every
  // binary format, its (4a)), and the operation has to put it into the operand's format. Rounding a
  // computed irrational result is one question across FLOAT, which kk:t804-float-inexact-arithmetic,
  // kk:t142-float-inexact-rounding, kk:t90-float-literal-forms and kk:t824-float-log-tan-asin-acos-operands
  // (registry parameter float-transcendental-rounding) answer nearest-even: the datum nearest the real
  // value. FLOATSUP (2026-12-03, after e1's INTEG11): at binary64 (t725 (8)) kore.k takes that datum
  // from the host's expFloat, cosFloat, sinFloat or atanFloat (rule t725-nonzero-nearest-even), as
  // t804-inexact-arithmetic-rounding takes the rounded sum from the host's +Float. What the rule
  // relies on: docs/FLOAT-CONTRACT.md section 3.7 (FLOAT.exp, sin, cos, atan) and section 1 (provably
  // correct transcendentals): inside the transcendental box (section 2: 2 <= P <= 1024, 2 <= E <= 17,
  // binary64 among them) the host returns the real value rounded once to nearest-even, which is what
  // the decided reading states; sin and cos past a binary exponent of 16384 are HostRefused there,
  // which no binary64 operand reaches (its largest exponent is 1023). Ziv's refinement failing within
  // 4096 guard bits is HostRefused too (section 2), a halt and no value. (kayo gate6's host gave the
  // platform libm value, one unit off at some operands: R18FS-05, controls c12470, c12473.) The datum
  // is kept only where it is a normal number of binary64 (fNear):
  // a result past the largest datum (exp above 709.78) is t537's above-range point, and one below the
  // least normal (exp below -708.4, sin and atan at a subnormal operand) meets the subnormal data,
  // which this rule does not read; both answer ticketFloatPointUnread, as every other format does
  // (rule t725-nonzero-rounding-unread), where t725 (8) rules no rounding and no host value is asked
  // (a format past the transcendental box would be HostRefused: control c12474).
  // The point is t725's own since e5's restatement (its (4), (6): readings nearest-even and unnamed,
  // registry parameter float-exp-sin-cos-atan-rounding, decided nearest-even). Alternatives: t725's
  // reading unnamed, read through the text's own declaration as FLOATNAN4 did (hDeclSilent: the
  // unnamed application where the text writes the functional axiom, t468's rest where it writes none),
  // t725-unnamed-taken; unnamed with its existence read from K's declaration whatever the text
  // declares (no basis that reaches the text, k-rust-a8's ruling of 2026-12-02 05:00),
  // t725-total-builtin-total-taken.
  //   At a NaN the value is no datum and no rounding applies (its (5)), so no sentence states a value
  // and t725 reads one value there from K's declaration, total. The text kore.k evaluates may declare
  // the symbol otherwise, and its own declaration is what constrains the application (k-rust-a8's
  // rulings (b) and (1) of 2026-12-01): rule t725-nan-declared answers hDeclSilent, decided by the
  // text's one-value fact (section 9's declSilentEv): where it writes the functional axiom kompile
  // writes for K's declaration, the unnamed application, as t725 (5) reads it
  // (kk:t296-total-silent-hook); where it writes none, t468's point (kk:t405-hook-attribute reason
  // (14)), decided rest. A declaration reading needs no format premise (k-rust-a8's ruling (2)): a NaN
  // of any format is no number (1541), so the rule takes every format. The zeros of another format
  // stay ticketFloatPointUnread: there the sentence names the real value (1 or 0), and whether a datum
  // of the format has it is t725 (8)'s further question. Alternative at a NaN: the unnamed application
  // whatever the text declares (t725-nan-builtin-total-taken). A token is not ruled (which value it
  // names is t144's point): its ticket; a literal kore.k does not compute, its ticket.
  rule fTot(X, fVal(F)) => fTotAt(fB64(F), F ==Float 0.0, X ==K fxExp orBool X ==K fxCos, X, F)
  rule [t725-exp-cos-zero-one]: fTotAt(true, true, true, _, _) => hFloat(1.0)
  rule [t725-sin-atan-zero-sign-unnamed]: fTotAt(true, true, false, _, _) => hZeroAny(53, 11)
  rule [t725-nonzero-nearest-even]: fTotAt(true, false, _, X, F) => fNear(fxHost(X, F))
  rule [t725-nonzero-rounding-unread]: fTotAt(false, false, _, _, _) => hTicket(ticketFloatPointUnread())
  rule fTotAt(false, true, _, _, _) => hTicket(ticketFloatPointUnread())
  rule fxHost(fxExp, F) => expFloat(F)
  rule fxHost(fxCos, F) => cosFloat(F)
  rule fxHost(fxSin, F) => sinFloat(F)
  rule fxHost(fxAtan, F) => atanFloat(F)
  // fNear: the host's binary64 datum where it is a normal number (at least 2^-1022 in magnitude and
  // not past the largest datum, fBeyond); elsewhere the ticket of the FLOAT points kore.k does not read
  // (t537's above-range, the subnormal data). The restriction is kore.k's, not the host's:
  // docs/FLOAT-CONTRACT.md section 1 rounds into the whole IEEE format, so a host value at a
  // subnormal or overflowing result would be the contract's too; the points there are unread.
  rule fNear(R) => fNearBy(absFloat(R) >=Float fPow2(1 -Int fEmax(11), 53, 11) andBool notBool fBeyond(R), R)
  rule fNearBy(true, R) => hFloat(R)
  rule fNearBy(false, _) => hTicket(ticketFloatPointUnread())
  rule [t725-nan-declared]: fTot(_, fNaN(_, _)) => hDeclSilent
  // FLOATSUP7: at an infinite datum t725 (5) states what it states at a NaN: the sentences compute a
  // function of a real number and an infinite value is none (domains.md:1541); that e^x at an
  // infinite x is an infinity or a zero reads the infinities as extended reals, which no sentence
  // writes. So no sentence names a value there, under both readings of (4)'s point (nearest-even
  // rounds a real value, and there is none), and the text's own declaration decides, as at a NaN:
  // hDeclSilent (rule t725-infinity-declared), every format, a declaration reading needing no format
  // premise. fInf is the datum a token Infinity names under kk:t144-float-comparisons's decided ends
  // (registry parameter float-infinity-token-order; t725 (5) leaves which value a token names to
  // t144 and rules the infinite datum whichever token names it). Alternative: the unnamed
  // application whatever the text declares (t725-infinity-builtin-total-taken).
  rule [t725-infinity-declared]: fTot(_, fInf(_, _, _)) => hDeclSilent
  rule fTot(_, fSome(T)) => hTicket(T)
  rule fTot(_, fMaybe(T)) => hTicket(T)
  // logFloat, tanFloat, asinFloat and acosFloat, not total (1614, 1617-1619), by
  // kk:t531-float-log-tan-asin-acos (settled): where the real value is 0, log and acos at 1.0, tan and
  // asin at a zero (the real 0, which both zeros have: the entry's 0.0 names a zero of value 0 under
  // every reading of kk:t290-float-literal-neg-zero), a zero of binary64 whose sign no sentence names
  // (its (3); rule t531-zero-sign-unnamed). Its other points are silences at listed arguments or not
  // ruled (its (4), (6)), which kk:t824-float-log-tan-asin-acos-operands and kk:t820-float-log-zero
  // split at the other finite operands of binary64 (FLOATSUP7; fPartOf below knows the hook, which
  // fPart(A, D) cannot: log and acos share A):
  //   The second kind (t824 (4)): the real value exists and is irrational, no datum (logFloat(2.0);
  // log at x > 0, x =/= 1; tan at every finite x =/= 0; asin at 0 < |x| <= 1; acos at -1 <= x < 1):
  // t824's point, decided nearest-even (registry parameter float-transcendental-rounding), the datum
  // nearest the real value, which kore.k takes from the host's logFloat, tanFloat, asinFloat or
  // acosFloat (rule t824-irrational-nearest-even), as t725-nonzero-nearest-even takes expFloat's. What
  // the rule relies on: docs/FLOAT-CONTRACT.md section 3.7 (FLOAT.log, tan, asin, acos; transcendental
  // box, binary64 inside it): the real value rounded once to nearest-even, proved by Ziv refinement
  // (section 1); a value outside the function's domain is Symbolic there, and lxIn keeps the host from
  // being asked at one. (kayo gate6's host gave libm values, tan, asin and acos one unit off: R18FS-05.)
  // fNear keeps it only where it is a normal number of binary64 (tan and asin at a subnormal operand
  // meet the subnormal data: the ticket). lxHost's rules carry each function's domain, so the host is
  // asked only where the real value exists. Alternative: t824's unnamed-or-none, the residual
  // (t824-unnamed-or-none-taken).
  //   The third kind (t824 (5), t820 (4), t531 (4)): no real value, log at x <= 0 (both zeros, whose
  // value is 0, t820 (2)), asin and acos at |x| > 1. The sentences compute the function outside its
  // domain and say nothing of what that gives, and no sentence says the application has a value or
  // has none: only the declaration constrains it, as at a NaN (FLOATNAN, below): hDeclSilent (rule
  // t824-off-domain-declared). Alternative: the unnamed application whatever the text declares
  // (t824-off-domain-any-member-taken).
  //   An infinite datum (rule t531-infinity-declared). No entry rules it (t531 (6), t824 (9), t820
  // (7) list it as not ruled), and no sentence states a value there: each sentence names the
  // function's value at a real number (t531 (2)), and an infinite value is none (1541); reading log
  // at Infinity as Infinity reads the infinities as extended reals, which no sentence writes (t820
  // (3), t725 (5)). So the point is a silence of the kind FLOATNAN reads at a NaN, and the
  // declaration decides: hDeclSilent, every format. fInf is the datum a token names under
  // kk:t144-float-comparisons's decided ends, as at fTot. Alternative: the unnamed application
  // whatever the text declares (t531-infinity-any-member-taken).
  //   Operands of another format than binary64 stay ticketFloatPointUnread (t531 (6), t824 (9)).
  // expFloat, sinFloat, cosFloat and atanFloat at a finite nonzero binary64 operand
  // (t725-nonzero-nearest-even, above) and atan2Float at an irrational angle of binary64
  // (t532-irrational-angle-nearest-even, below) reach the datum since FLOATSUP.
  //   N1B, kk:t848-float-log-tan-asin-acos-special-operands, which takes the four's non-finite
  // operands of binary64, each point decided:
  //   - nan-operand (logFloat(NaN), tanFloat(NaN), asinFloat(NaN), acosFloat(NaN), the NaN of
  // binary64): registry parameter float-transcendental-nan-operand, decided nan-propagates. The operand
  // is no number, and a value that is no number is carried on: a NaN of binary64 whose datum no
  // sentence names (hNaNAny; rule t848-nan-propagates). Alternative: nan-no-value
  // (t848-nan-no-value-taken).
  //   - log-infinity (logFloat(Infinity) of binary64): registry parameter float-log-infinity, decided
  // infinity-limit, under kk:t144-float-comparisons's decided ends (float-infinity-token-order). The
  // natural logarithm is strictly increasing and unbounded on the positive reals, so its limit toward
  // the top end is that end: Infinity of binary64 (hInf; rule t848-log-infinity-limit, at fPartOf,
  // which knows the hook). Alternative: unnamed-or-none (t848-log-infinity-rest-taken).
  // t848 (5)'s silences with no reading (logFloat(-Infinity), tanFloat, asinFloat and acosFloat at
  // either infinity) keep the declaration reading below (rule t531-infinity-declared), and a NaN of
  // another format, which t848 (8) leaves, keeps FLOATNAN's:
  //   FLOATNAN (k-rust-a8's ruling of 2026-11-30): at a NaN literal no sentence states a value (t531
  // (6) lists a NaN operand as not ruled; kk:t824-float-log-tan-asin-acos-operands (9) likewise), so
  // only the declaration constrains the application: rule t531-nan-declared answers hDeclSilent, which
  // section 9's declSilentEv decides by the text's own one-value fact. K's declarations of the four
  // are function and not total (1614, 1617-1619), and kompile writes no one-value fact for them, so at
  // such a text the point is kk:t468-rand-uuid-results's (kk:t405-hook-attribute reason (14)), decided
  // rest: the residual. Alternative: t468's any-member at the four, the unnamed application
  // (t468-any-member-taken-fpart).
  rule [t531-zero-sign-unnamed]: fPart(A, fVal(F)) => hZeroAny(53, 11) requires fB64(F) andBool F ==Float A
  rule fPart(A, fVal(F)) => hTicket(ticketFloatPointUnread()) requires notBool (fB64(F) andBool F ==Float A)
  rule [t848-nan-propagates]: fPart(_, fNaN(53, 11)) => hNaNAny(53, 11)
  rule [t531-nan-declared]: fPart(_, fNaN(N, M)) => hDeclSilent requires notBool (N ==Int 53 andBool M ==Int 11)
  rule [t531-infinity-declared]: fPart(_, fInf(_, _, _)) => hDeclSilent
  rule fPart(_, fSome(T)) => hTicket(T)
  rule fPart(_, fMaybe(T)) => hTicket(T)
  rule lxZero(fxLog) => 1.0
  rule lxZero(fxAcos) => 1.0
  rule lxZero(fxTan) => 0.0
  rule lxZero(fxAsin) => 0.0
  rule lxIn(fxLog, F) => F >Float 0.0
  rule lxIn(fxTan, _) => true
  rule lxIn(fxAsin, F) => absFloat(F) <=Float 1.0
  rule lxIn(fxAcos, F) => absFloat(F) <=Float 1.0
  rule fPartOf(X, fVal(F)) => fPartAt(lxIn(X, F), X, F) requires fB64(F) andBool F =/=Float lxZero(X)
  rule [t848-log-infinity-limit]: fPartOf(fxLog, fInf(false, 53, 11)) => hInf(false, 53, 11)
  rule fPartOf(X, D) => fPart(lxZero(X), D) [owise]
  rule [t824-irrational-nearest-even]: fPartAt(true, X, F) => fNear(lxHost(X, F))
  rule [t824-off-domain-declared]: fPartAt(false, _, _) => hDeclSilent
  rule lxHost(fxLog, F) => logFloat(F) requires lxIn(fxLog, F)
  rule lxHost(fxTan, F) => tanFloat(F) requires lxIn(fxTan, F)
  rule lxHost(fxAsin, F) => asinFloat(F) requires lxIn(fxAsin, F)
  rule lxHost(fxAcos, F) => acosFloat(F) requires lxIn(fxAcos, F)
  // atan2Float, not total (1621): kk:t532-float-atan2's open point, which float is the ordinate,
  // decided ordinate-first (registry parameter atan2-argument-order): atan2Float(Y, X) is the angle of
  // the point (X, Y), at operands not negative (rule t532-ordinate-first; fAtan2Pt takes the ordinate
  // first). At binary64 operands (the reading's consequence): at the positive zero and a positive X the
  // angle is the real 0, a zero of binary64 whose sign no sentence names (t532-angle-zero-sign-unnamed);
  // at a positive ordinate and the positive zero it is pi/2, irrational, no datum, no rounding stated,
  // and the operation is not total: since FLOATROUND the irrational angles' rounding (below,
  // t532-irrational-angle-rounding-unread). The origin: the declaration's (rule t532-origin-declared,
  // FLOAT145). Elsewhere (a negative or a negative zero operand, other formats at the angle zero, two
  // formats; t532 (3), (6)) not read yet.
  // Alternative: abscissa-first, t532-argument-order-abscissa-first-taken (the ordinate second).
  rule [t532-ordinate-first]: fAtan2(fVal(Y), fVal(X)) => fAtan2Pt(Y, X)
  rule fAtan2(A, B) => fAtan2Nan(fNaNPair(A, B), A, B) [owise]
  // FLOATNAN (k-rust-a8's ruling of 2026-11-30): a NaN literal as either operand, the other a datum
  // kore.k holds (fNaNPair): no sentence states the value (t532 (6) lists a NaN operand as not ruled),
  // so only the declaration constrains it: rule t532-nan-declared answers hDeclSilent, decided by the
  // text's own one-value fact (section 9's declSilentEv). K declares atan2Float a function, not total
  // (1621): at such a text t468's point (t405 (14)), decided rest, the residual. Alternative: t468's
  // any-member there, the unnamed application (t468-any-member-taken-atan2). Any other operand pair
  // keeps the lesser ticket of its operands.
  rule [t532-nan-declared]: fAtan2Nan(true, _, _) => hDeclSilent
  rule fAtan2Nan(false, A, B) => hTicket(tLess(fTk(A), fTk(B)))
  // Dispatched by Bool (fAtan2By: the angle zero, the angle pi/2), so its cases are apart by their
  // patterns; every operand of the two tests is defined at two fVal data. The second test (FLOATROUND)
  // is the irrational angle among the operands t532 rules (not negative, the abscissa not -0.0): a
  // positive ordinate O beside a positive abscissa or the positive zero, at one format. Its positive
  // ordinate keeps the origin out (the origin is not this rule's; it stays the declaration's, rule
  // t532-origin-declared, which the dispatching rule's guard leaves alone).
  // The origin (FLOAT145, a8, 2026-12-01): both operands zeros, of either sign (both zeros have the
  // value 0, 1638), at one format or two. The point is the origin, whose angle the mathematics the
  // sentence names does not define, and no sentence states a value or its absence (kk:t532-float-atan2
  // (3): a silence under both readings); at two formats kk:t145-float-arith-two-formats keeps that
  // silence (its reason's last paragraph: atan2Float(0.0f, 0.0) "keeps kk:t532-float-atan2 (3)'s
  // silence"). So only the declaration constrains it, as at a NaN operand: hDeclSilent, decided by the
  // text's own one-value fact (section 9's declSilentEv; at a text with no functional axiom of atan2,
  // t468's rest, t405 (14)). Alternative: t532-origin-no-value-taken (the origin read as no value, as
  // if a sentence stated the absence; killed by value at c4250). The ticket the origin answered before
  // FLOAT145 is no reading, so it has no mutation.
  rule [t532-origin-declared]: fAtan2Pt(O, A) => hDeclSilent requires O ==Float 0.0 andBool A ==Float 0.0
  // Two formats: FLOAT145 read the quarter turn at two formats as at one (t145 decides only the
  // result's format). Under FLOATROUND an irrational angle at one format answers the unread rounding's
  // ticket, and two formats (fOneFmt false) reach the same ticket (fAtan2By(false, false, ...), below).
  rule fAtan2Pt(O, A)
    => fAtan2By(fB64(O) andBool fB64(A) andBool O ==Float 0.0 andBool notBool signFloat(O) andBool A >Float 0.0,
                fOneFmt(O, A) andBool O >Float 0.0 andBool (A >Float 0.0 orBool (A ==Float 0.0 andBool notBool signFloat(A))),
                fB64(O) andBool fB64(A), O, A)
    requires notBool (O ==Float 0.0 andBool A ==Float 0.0)
  rule [t532-angle-zero-sign-unnamed]: fAtan2By(true, _, _, _, _) => hZeroAny(53, 11)
  // An irrational angle (FLOATROUND, k-rust-a8's ruling of 2026-12-02, which supersedes FLOATNAN3's
  // declaration reading at the quarter turn and H2NONE2's at (1.0, 1.0)): under the decided
  // ordinate-first (registry parameter atan2-argument-order) atan2Float(O, A), O > 0, is the angle of
  // the point (A, O): pi/2 at A the positive zero (the quarter turn), arctan(O/A) at A > 0
  // (kk:t532-float-atan2 (3), (3a): pi/4 at (1.0, 1.0)). Each is irrational (t532 (3a): arctan of a
  // nonzero rational is transcendental, and pi/2 is irrational); so each is the value of no datum of
  // any binary format (1478-1490), and the operation has to put it into the operands' format: t532's
  // point irrational-angle (readings nearest-even and rest, registry parameter
  // float-atan2-irrational-rounding, decided nearest-even). Rounding a computed irrational result is
  // one question across FLOAT, answered nearest-even (kk:t804-float-inexact-arithmetic,
  // kk:t142-float-inexact-rounding, kk:t90-float-literal-forms, kk:t824-float-log-tan-asin-acos-operands,
  // kk:t725-float-exp-sin-cos-atan): the datum nearest the angle. FLOATSUP (2026-12-03, after e1's
  // INTEG11): at binary64 kore.k takes that datum from the host's atan2Float, given the ordinate
  // first as the decided order reads it (rule t532-irrational-angle-nearest-even), as
  // t725-nonzero-nearest-even takes expFloat's. What the rule relies on: docs/FLOAT-CONTRACT.md section
  // 3.7 (FLOAT.atan2; transcendental box, binary64 inside it): the angle rounded once to nearest-even,
  // proved by Ziv refinement, with atan2(+-0.0, +-0.0) Symbolic, which this rule never asks (a positive
  // ordinate). fNear keeps the datum where it is a normal number (arctan(O/A) below 2^-1022 at a
  // tiny ratio meets the subnormal data, which this rule does not read: the ticket). At another
  // format kore.k asks no host value (one inside the box would be correctly rounded by the same
  // section; that reading is open work), and the application answers ticketFloatPointUnread (rule
  // t532-irrational-angle-rounding-unread), as fPart does. Alternative: t532's reading
  // rest, read through the text's own declaration as FLOATNAN3 read the quarter turn (hDeclSilent: the
  // unnamed application where the text writes atan2's functional axiom, t468's rest where it writes
  // none), t532-irrational-angle-rest-taken. Two formats (fOneFmt false) fall to
  // the ticket below: kk:t145-float-arith-two-formats decides only the result's format, which this
  // rule does not read.
  rule [t532-irrational-angle-nearest-even]: fAtan2By(false, true, true, O, A) => fNear(atan2Float(O, A))
  rule [t532-irrational-angle-rounding-unread]: fAtan2By(false, true, false, _, _) => hTicket(ticketFloatPointUnread())
  rule fAtan2By(false, false, _, _, _) => hTicket(ticketFloatPointUnread())
  // Float2String (1806-1808, 1813), total: kk:t471-float2string-spelling (settled), exactly one
  // string at every Float, which the text names none of. At a number the unnamed string hF2s(D), whose
  // String2Float is D (rule t471-float2string-unnamed); at a NaN literal and a token one string too,
  // the unnamed application (t471-float2string-other-unnamed), not read back. A literal kore.k does not
  // compute keeps its ticket.
  rule [t471-float2string-unnamed]: fF2s(fVal(F)) => hF2s(fVal(F))
  // At a NaN literal (FLOATNAN3): the one string Float2String gives the literal's element, unnamed as
  // at a number (hF2s), so String2Float reads it back (fS2fBack, below).
  rule [t471-float2string-other-unnamed]: fF2s(fNaN(N, M)) => hF2s(fNaN(N, M))
  rule fF2s(fInf(_, _, _)) => hUnnamed
  rule fF2s(fSome(T)) => hTicket(T)
  rule fF2s(fMaybe(T)) => hTicket(T)
  // String2Float (1806-1808, 1815), not total. At Float2String's string of a number D: D itself, the
  // same element, its format kept (t471's statement; rule t471-string2float-round-trip), written in
  // its one spelling. At a string literal that is a string of Float's syntax under neither reading of
  // kk:t90-float-literal-forms (the decoder's dvLitNone, t90 (4)): no value
  // (kk:t470-string2float-off-syntax, settled; rule t470-string2float-off-syntax-none). At a string of
  // Float's syntax (S2FHOST, 2026-11-29): the Float the literal denotes (t470 (2): "The String will be
  // represented in the syntax of the `Float` sort", 1799-1801, so String2Float of a literal is its
  // value), read by the decoder that reads a \dv (fLit), so which strings are literals and what each
  // states are t90's and t290's as there, and a number's datum is the one that literal's \dv names,
  // built by the same reader from the integers the decoder hands it (fBuild, exact integer
  // arithmetic in K; rule t470-string2float-literal-value): String2Float of a literal and the literal
  // are one value by construction, and no host string reader is asked. A string past its
  // format's range (fOvf): the infinity of its sign and format, kk:t90-float-literal-forms's decided
  // overflow-to-infinity, written as that token (hInf, as fArg reads it at a hook; rule
  // t470-string2float-above-range-infinity), never the host's above-range term. The token Infinity:
  // the token itself, hInf. A NaN literal, a field of 0 and a format the host does not compute keep
  // their tickets (fTk); a string midway between two data is read as its literal is, ties to even.
  rule [t471-string2float-round-trip]: fS2fBack(fVal(F)) => hFloat(F)
  // At Float2String's string of a NaN literal (FLOATNAN3, k-rust-a8's ruling (a) of 2026-12-01: a
  // sentence states it): kk:t471-float2string-spelling (2)(c), "converting that String back to a Float
  // is guaranteed to return the original Float", the element converted, not one ==Float equal to it;
  // the NaN literal of a format denotes one element (kk:t90-float-literal-forms (3), since KCore's
  // rel65), so String2Float(Float2String(NaN)) is that element, written as the NaN literal of its
  // format (hNaNLit; rule t471-string2float-round-trip-nan). Alternative, a probe: some NaN of the
  // format no sentence names (t471-round-trip-nan-some-nan-taken).
  rule [t471-string2float-round-trip-nan]: fS2fBack(fNaN(N, M)) => hNaNLit(N, M)
  rule fS2fBack(D) => hTicket(fTk(D)) [owise]
  // kk:t470-string2float-off-syntax, settled: the text states no value off FLOAT's syntax, so
  // hNoValueStated (H2NONE2; read against a written one-value sentence by hookNoValueIn, rule
  // t836-hook-no-value-no-model; alternative t470-off-syntax-stated-unread, hNoValue).
  rule [t470-string2float-off-syntax-none]: fS2fStr(dvLitNone, _) => hNoValueStated
  rule fS2fStr(dvLitFloat(D), _) => fS2fDat(D)
  rule fS2fStr(dvLitFPar(P), S) => fS2fStr(fRead(dvLitFPar(P)), S)   // fLit's parse, read as floatLit reads it
  rule fS2fStr(_, _) => hTicket(ticketFloatPointUnread()) [owise]   // no other DvLit is fLit's
  rule [t470-string2float-literal-value]: fS2fDat(fVal(F)) => hFloat(F)
  rule [t470-string2float-above-range-infinity]: fS2fDat(fOvf(Neg, N, M, _, _)) => hInf(Neg, N, M)
  rule fS2fDat(fInf(Neg, N, M)) => hInf(Neg, N, M)
  // A NaN literal (FLOATNAN): String2Float of a literal is the Float it denotes (t470 (2)), and the
  // NaN literal of a format denotes one element of the format, whatever its spelling
  // (kk:t90-float-literal-forms (3), since KCore's rel65; t90-nan-literal-one-element): so
  // String2Float("NaN") is that element itself, written as the NaN literal of its format (hNaNLit;
  // rule t470-string2float-nan-literal), its sign whatever t90's nan-literal-sign gives the literal.
  // Alternative: a NaN of the format no sentence names (hNaNAny), t470 (2) read before rel65
  // (t470-string2float-nan-some-nan-taken).
  rule [t470-string2float-nan-literal]: fS2fDat(fNaN(N, M)) => hNaNLit(N, M)
  rule fS2fDat(fSome(T)) => hTicket(T)
  rule fS2fDat(fThin(_, _, _)) => hTicket(ticketFloatFormat())
  rule fS2fDat(fMaybe(T)) => hTicket(T)

  // FLOATHOST (2026-11-29): floorFloat, ceilFloat, truncFloat, maxFloat, minFloat and rootFloat, which
  // krust, kore.k's host, evaluates, are called inside the domain their entries rule, each guard
  // decided before the host is asked; a hook it did not evaluate (crates/k-rust-backend/src/builtin/
  // evaluated.rs, NOT_EVALUATED) answered a kore.k ticket at that hook,
  // unsupported:float-host-unevaluated-<hook> (native/TICKETS.toml), as MINT's host gaps do: a limit of
  // the host, never a reason to compute the hook in K, closing when krust evaluates it. ^Float's closed
  // with FLOATHOSTK, #Rat2Float's and %Float's with FLOATSUP5 (fR2f and fRemNz, below). What the
  // values rely on: docs/FLOAT-CONTRACT.md section 3.3 (floor, ceil, trunc: exact integral rounding),
  // 3.4 (min, max: exact comparison; Symbolic at +0.0 against -0.0, which fMaxMinBy's nonzero test and
  // fMaxMinZZ keep the host from) and 3.6 (root), each in the exact box of section 2. Sections 2 and
  // 3.3 make floor, ceil and trunc Symbolic where a nonzero datum maps to zero (floorFloat(0.5)), so
  // kore.k asks the host for none of them there (NUMERIC2, B3N-F01): fRndAt decides from the operand
  // whether the integer is 0 before the host is called (fRndZero), and fGapDom decides whether a pow
  // exponent is an integer from its datum (fIntDat), with no host floor. Before, both asked the host
  // there: fRndAt's test reduced only through the engine's f64 class of the stuck application, and
  // fGapDom's did not reduce at all (pow(-4.0, 0.5) answered another rule's refusal).
  rule hookSig("FLOAT.floor") => hsig(ListItem("FLOAT.Float"), "FLOAT.Float")
  rule hookSig("FLOAT.ceil")  => hsig(ListItem("FLOAT.Float"), "FLOAT.Float")
  rule hookSig("FLOAT.trunc") => hsig(ListItem("FLOAT.Float"), "FLOAT.Float")
  rule hookSig("FLOAT.max")   => hsig(ListItem("FLOAT.Float") ListItem("FLOAT.Float"), "FLOAT.Float")
  rule hookSig("FLOAT.min")   => hsig(ListItem("FLOAT.Float") ListItem("FLOAT.Float"), "FLOAT.Float")
  rule hookSig("FLOAT.root")  => hsig(ListItem("FLOAT.Float") ListItem("INT.Int"), "FLOAT.Float")
  rule hookSig("FLOAT.pow")   => hsig(ListItem("FLOAT.Float") ListItem("FLOAT.Float"), "FLOAT.Float")
  rule hookSig("FLOAT.rem")   => hsig(ListItem("FLOAT.Float") ListItem("FLOAT.Float"), "FLOAT.Float")
  rule hookSig("FLOAT.rat2float") => hsig(ListItem("INT.Int") ListItem("INT.Int") ListItem("INT.Int") ListItem("INT.Int"), "FLOAT.Float")
  rule hookValue("FLOAT.floor", ListItem(hFl(D))) => fRnd(fFloor, D)
  rule hookValue("FLOAT.ceil", ListItem(hFl(D)))  => fRnd(fCeil, D)
  rule hookValue("FLOAT.trunc", ListItem(hFl(D))) => fRnd(fTrunc, D)
  rule hookValue("FLOAT.max", ListItem(hFl(A)) ListItem(hFl(B))) => fMaxMin(true, A, B)
  rule hookValue("FLOAT.min", ListItem(hFl(A)) ListItem(hFl(B))) => fMaxMin(false, A, B)
  rule hookValue("FLOAT.root", ListItem(hFl(D)) ListItem(hInt(N))) => fRoot(D, N)
  rule hookValue("FLOAT.pow", ListItem(hFl(A)) ListItem(hFl(B))) => fGap(fgPow, A, B)
  rule hookValue("FLOAT.rem", ListItem(hFl(A)) ListItem(hFl(B))) => fGap(fgRem, A, B)
  // The pair is first divided by its common power of two 2^K (K the lesser count of trailing zero
  // bits of N and D, at nonzero N and D): by kk:t827-rat2float-nonpositive-denominator the hook is
  // Rat2Float at the quotient N / D, which the division leaves unchanged, so every rule below gives
  // the same value at the reduced pair, and the host's rounding budget (fRatBox) is read at the pair
  // it is asked at (c7787: 2^1048576 / 2^1048576 is 1 / 1; a8's r16 ruling N3-debt: a host bound
  // excuses a ticket only where the run needs the datum). For A = |X| > 0 with K trailing zero bits,
  // A xorInt (A - 1) is 2^(K+1) - 1, so K is read on nonnegative integers no longer than A; an
  // arithmetic shift of a multiple of 2^K is exact at either sign.
  rule hookValue("FLOAT.rat2float", ListItem(hInt(N)) ListItem(hInt(D)) ListItem(hInt(P)) ListItem(hInt(E)))
    => fR2fRed(N, D, P, E, #if N =/=Int 0 andBool D =/=Int 0 #then minInt(lowBit(N), lowBit(D)) #else 0 #fi)
  rule lowBit(X) => log2Int(absInt(X) xorInt (absInt(X) -Int 1)) requires X =/=Int 0
  rule lowBit(_) => 0 [owise]
  rule [t827-rat2float-pair-reduced]: fR2fRed(N, D, P, E, K) => fR2fAt(fR2fPast(fField(P, E), N >>Int K, D >>Int K, P, E), N >>Int K, D >>Int K, P, E)
  // #Rat2Float past the range (FLOATSUP4, 2026-12-03): at a format the host computes, a nonzero
  // denominator and a nonzero numerator whose quotient r (kk:t827-rat2float-nonpositive-denominator:
  // N / D at every nonzero D) is at or above the overflow threshold in magnitude (fOverQ: MAX plus half
  // its last place, a tie there going past MAX), kk:t537-rat2float-nearest's point above-range, decided
  // overflow-to-infinity (registry parameter rat2float-above-range): the infinity of r's sign, negative
  // where exactly one of N and D is (fAboveRange, rule t537-above-range-overflow-to-infinity), written
  // in K with no host call. Every other argument goes to fR2f (below, FLOATSUP5: the host's value inside
  // the range, the positive zero at a zero numerator).
  rule fR2fAt(true, N, D, P, E) => fAboveRange((N <Int 0) =/=Bool (D <Int 0), P, E)
  rule fR2fAt(false, N, D, P, E) => fR2f(fRatField(fField(P, E), N, D, P), N, D, P, E)
  // krust budgeted the unreduced pair, even at N/D = 1 (c7787).
  // With operand lengths A and B, the binary scale lies between A-B-1
  // and A-B+1. Allow S = 2P + |A-B-1| + 2 bits for alignment and rounding
  // and another 3S for decimal conversion (5^S < 2^(3S)). The budget,
  // 2^20 bits, was krust's; docs/FLOAT-CONTRACT.md section 3.2 states
  // rat2float in the whole exact box, and section 2 lists no bit budget
  // for it, so fRatBox is now kore.k's own limit (a ticket, no value).
  // Zero and undefined quotients
  // retain their own answers below, and overflow was decided in K above.
  rule fRatBox(A, B, P) => maxInt(A, B) +Int 4 *Int (2 *Int P +Int absInt(A -Int B -Int 1) +Int 2) <=Int 1048576
  rule fRatField(fldHost, N, D, P) => fldTk(ticketFloatFormat())
    requires N =/=Int 0 andBool D =/=Int 0 andBool notBool fRatBox(magBits(N), magBits(D), P)
  rule fRatField(F, _, _, _) => F [owise]
  rule fR2fPast(fldHost, N, D, P, E) => fR2fPastBy(N =/=Int 0 andBool D =/=Int 0, N, D, P, E)
  rule fR2fPast(_, _, _, _, _) => false [owise]
  rule fR2fPastBy(true, N, D, P, E) => fOverQ(absInt(N), absInt(D), P, E)
  rule fR2fPastBy(false, _, _, _, _) => false
  // fOverQ, at a format the host computes (both fields >= 2, so MAX is normal and at least 2^emax):
  // A / B < 2^(log2Int(A) + 1 - log2Int(B)), so where that exponent is at most emax the rational lies
  // below 2^emax <= MAX and cannot overflow, and no power of the format's size is built; else fOverT's
  // exact test, whose power 2^(emax - P) is then below 2A.
  rule fOverQ(A, B, P, E) => fOverQBy(log2Int(A) -Int log2Int(B) +Int 1 >Int fEmax(E), A, B, P, E) requires A >Int 0 andBool B >Int 0
  rule fOverQBy(true, A, B, P, E) => fOverT(A, B, P, E)
  rule fOverQBy(false, _, _, _, _) => false
  rule [t537-above-range-overflow-to-infinity]: fAboveRange(Neg, P, E) => hInf(Neg, P, E)
  rule fOneFmt(X, Y) => precisionFloat(X) ==Int precisionFloat(Y) andBool exponentBitsFloat(X) ==Int exponentBitsFloat(Y)
  // floorFloat, ceilFloat and truncFloat, total (1610-1612), by kk:t247-float-round-integral
  // (settled): at a number the integer the sentence names (below it, above it, towards zero; the
  // operand itself at an integral value), a datum of the operand's format, the host's value. Where
  // that value is 0 (floorFloat(0.5), ceilFloat(-0.5), truncFloat(-0.0)), t247 (4): both zeros have
  // the value 0 and the sentence names neither, so the result is a zero of the operand's format whose
  // sign is unnamed (hZeroAny, FLOATZERO), never the host's zero (rule t247-integral-zero-unnamed);
  // otherwise the host's datum (t247-integral-host). The zero is tested on the host's result, not the
  // operand: every operand in (-1, 1) gives 0 at one of the three.
  //   floorFloat at a token Infinity: kk:t143-float-special-operands's point floor-infinity, decided
  // signed-limits (registry parameter float-floor-infinity, measured): the operand itself, the token
  // as written, of its sign and format (hInf), with no host call (rule t143-floor-infinity-signed-limits).
  // Alternatives: nan-and-negative-zero, a NaN, which the writer does not carry (its ticket, as at a
  // host NaN; t143-floor-infinity-nan-and-negative-zero-taken), and rest, one value no sentence names,
  // the unnamed application (t143-floor-infinity-rest-taken). The point speaks of floorFloat alone:
  // ceilFloat and truncFloat at a token keep the token's ticket. A literal kore.k does not compute
  // keeps its own.
  //   A NaN literal (FLOATNAN): the three sentences (1583-1588) name an integer next to the operand's
  // value, and a NaN is no number (1541), so they have no referent there, and no other sentence states a
  // value (t247 rules integral values; t143's floor-infinity speaks of an infinity only). So only the
  // declaration constrains the application (FLOATNAN2, k-rust-a8's "existence before unnamed",
  // 2026-11-30): rule t296-round-integral-nan-unnamed answers hDeclSilent, decided by the text's own
  // one-value fact (section 9's declSilentEv). K declares the three total (1610-1612), and where the
  // text writes the functional axiom kompile writes for that, the application has exactly one value,
  // a Float the text does not name, nor states to be a NaN (kk:t296-total-silent-hook): the unnamed
  // application; where it writes none, t468's point (t405 (14)), decided rest, the residual.
  // Alternative, a probe: a NaN of the operand's format, IEEE 754's propagation, which naming IEEE 754
  // does not state (kk:t140-float-ieee-references) (t296-round-integral-nan-of-format-taken).
  rule fRndHost(fFloor, F) => floorFloat(F)
  rule fRndHost(fCeil, F)  => ceilFloat(F)
  rule fRndHost(fTrunc, F) => truncFloat(F)
  //   Past the range (FLOATSUP4, 2026-12-03): ceilFloat at a positive number and floorFloat at a
  // negative one whose integer n (the next one above, below) lies past the format's MAX, at or above
  // its overflow threshold (only where MAX is no integer: p11x2's MAX 3.998046875 and ceilFloat(3.5p11x2),
  // whose n is 4), meet kk:t537-rat2float-nearest's point above-range (its (4): the double rounding of
  // 1655-1658 brings n into the operand's format as Rat2Float brings a rational), decided
  // overflow-to-infinity (registry parameter rat2float-above-range): the infinity of the operand's sign
  // (fAboveRange, rule t537-above-range-overflow-to-infinity, with no host call). n is read in K:
  // |F| = I * 2^U with I odd (fOddQ); at U >= 0 F is an integer, n is F, a datum; at U < 0 F is none, and
  // n = floor(I / 2^-U) + 1 in magnitude, tested by fOverQ. truncFloat's integer lies between 0 and the
  // operand and never reaches the point.
  rule fRnd(Op, fVal(F)) => fRndOvf(fRndPast(Op, F), Op, F)
    requires precisionFloat(F) >=Int 1 andBool exponentBitsFloat(F) >=Int 1
  // TOTALFIX7 (a8 2026-12-04): a datum of a format with a field of 0 or less (b). n past the range is
  // tested from the datum's least bit (fRndPast, fUlpOf), whose formula has a value at fields >= 1
  // alone, and t247's integer is a datum of the operand's format, which no reading states at such a
  // format (t442 (5); t90's productions name it and no datum of it): the reader's ticket for that
  // format's literal (fFmtTk), never a value, and fUlpOf is not reached. No text reaches the rule, so
  // no mutant: no text gives fVal a field below 1 (fFmtTk; floatDv's \dv read back by that reader;
  // fField's no value at the four Int-field operations), as at fArith.
  rule fRnd(_, fVal(F)) => hTicket(ticketFloatForm()) requires precisionFloat(F) <Int 1 orBool exponentBitsFloat(F) <Int 1
  rule fRndOvf(true, _, F) => fAboveRange(signFloat(F), precisionFloat(F), exponentBitsFloat(F))
  rule fRndOvf(false, Op, F) => fRndAt(Op, F)
  rule fRndPast(fCeil, F) => fRndPastQ(fOddQ(fSigAt(absFloat(F), fUlpOf(F)), fUlpOf(F)), F) requires F >Float 0.0
  rule fRndPast(fFloor, F) => fRndPastQ(fOddQ(fSigAt(absFloat(F), fUlpOf(F)), fUlpOf(F)), F) requires F <Float 0.0
  rule fRndPast(_, _) => false [owise]
  rule fRndPastQ(fq(I, _, U), F) => fOverQ(I /Int (2 ^Int (0 -Int U)) +Int 1, 1, precisionFloat(F), exponentBitsFloat(F)) requires U <Int 0
  rule fRndPastQ(fq(_, _, U), _) => false requires U >=Int 0
  // Whether t247's integer is 0 is read from the operand in K, before the host is asked (NUMERIC2,
  // B3N-F01's second call site): floorFloat(F) is 0 exactly where 0 <= F < 1, ceilFloat(F) where
  // -1 < F <= 0, truncFloat(F) where -1 < F < 1 (fRndZero), a zero operand of either sign included.
  // There t247 (4)'s unnamed zero is written (hZeroAny) and the host is not called; elsewhere the
  // integer is nonzero, and the host's value is section 3.3's exact integral rounding. The
  // comparisons are FLOAT.ge, gt, lt and le against 1.0 and 0.0, exact across formats (section 3.4);
  // absFloat is section 3.3's exact sign clear. Before, the zero was tested on the host's result
  // (R ==Float 0.0), which sections 2 and 3.3 make Symbolic wherever it is 0 at a nonzero operand:
  // the test then reduced only through the engine's own class of the stuck application (an f64
  // reading of the operand), which no contract states, and at an operand f64 rounds to +-1.0
  // (floorFloat(1 - 2^-64) at p64x15) it did not reduce, and the run's answer was another rule's
  // refusal (control c12936).
  rule fRndAt(Op, F) => fRndBy(fRndZero(Op, F), Op, F)
  rule fRndZero(fFloor, F) => F >=Float 0.0 andBool F <Float 1.0
  rule fRndZero(fCeil, F)  => F <=Float 0.0 andBool absFloat(F) <Float 1.0
  rule fRndZero(fTrunc, F) => absFloat(F) <Float 1.0
  rule [t247-integral-zero-unnamed]: fRndBy(true, _, F) => hZeroAny(precisionFloat(F), exponentBitsFloat(F))
  rule [t247-integral-host]: fRndBy(false, Op, F) => hFloat(fRndHost(Op, F))
  rule [t143-floor-infinity-signed-limits]: fRnd(fFloor, fInf(Neg, N, M)) => hInf(Neg, N, M)
  rule fRnd(fCeil, fInf(_, _, _))  => hTicket(ticketFloatInfinity())
  rule fRnd(fTrunc, fInf(_, _, _)) => hTicket(ticketFloatInfinity())
  rule [t296-round-integral-nan-unnamed]: fRnd(_, fNaN(_, _)) => hDeclSilent
  rule fRnd(_, fSome(T))   => hTicket(T)
  rule fRnd(_, fMaybe(T))  => hTicket(T)
  // maxFloat and minFloat, not total (1622-1623), by kk:t523-float-max-min (settled): at two finite
  // data of one format, neither a zero, the one of larger (smaller) value, or that datum where both are
  // one, which is an operand and the host's value (rules t523-max-host, t523-min-host). At a zero
  // operand of one format, by kk:t814-float-max-min-zero (settled, 2026-11-30), every number literal
  // being finite (fVal):
  //   - a zero beside a nonzero number: the two values differ, and the result is the operand of larger
  //     (smaller) value, that datum itself, the zero operand included (t814 (3): minFloat(0.0, 1.0) is
  //     the datum 0.0 names, maxFloat(-1.0, -0.0) the datum -0.0 names). The host's maxFloat and
  //     minFloat give that operand where the values differ, and have no choice to make there (rules
  //     t814-zero-beside-number-max, t814-zero-beside-number-min);
  //   - two zeros: the value 0, and the result one of the two operands (t814 (4)). Where they are one
  //     datum, that datum (rule t814-one-zero-twice-that-datum). Where they are the format's two zeros,
  //     the text names neither: a zero of the format whose sign is unstated, one datum since maxFloat is
  //     a function, the unnamed zero hZeroAny (FLOATZERO's carrier, as t247 (4)'s zero; rule
  //     t814-two-zeros-sign-unnamed), never the host's zero, whose sign would be its own choice. ==Float
  //     is true at both pairs (1636-1638) and cannot tell one zero twice from the two zeros, so the test
  //     is of the signs (signFloat, 1532-1536, a zero's sign being part of its datum).
  // At two finite data of two formats, by kk:t821-float-max-min-formats (settled, 2026-11-30), every
  // number literal being finite (fVal), zeros included:
  //   - values that differ: the operand of larger (smaller) value, that operand itself, of its own
  //     format (t821 (3): maxFloat(1.0, 2.0f) is 2.0f, minFloat(0.0f, 1.0) the datum 0.0f names). Which
  //     operand is the comparison of the two values, the host's <Float, which kk:t144-float-comparisons
  //     (1) reads at two numbers of any formats (as fCmp asks it). kore.k writes the operand itself and
  //     never asks the host's maxFloat or minFloat there: no sentence brings the two operands into one
  //     format (t821 (6)), and a host that does so would write a datum of a format the result does not
  //     have (rules t821-values-differ-first-operand, t821-values-differ-second-operand);
  //   - one value (==Float, t144 (1), true at the two zeros too): the result is one of the two operands,
  //     a datum of that value, and the text names neither datum nor format (t821 (4); at the zeros (5)).
  //     maxFloat is a function, so the application is one element of the two, the text naming none:
  //     the unnamed application hUnnamed (rule t821-one-value-datum-unnamed), never the host's datum,
  //     nor an order of formats, which no sentence states.
  // A NaN and a token are not ruled by t523 (5), t814 (7) or t821 (7); at two operands of one format
  // kk:t846-float-max-min-special-operands takes them (N1B), each point decided:
  //   - nan-operand (a NaN literal beside a held datum of the same format, fNaNOne: maxFloat(NaN, 1.0),
  //     maxFloat(NaN, Infinity), maxFloat(NaN, NaN)): registry parameter float-max-min-nan-operand,
  //     decided nan-propagates. A NaN is ordered with nothing (1636-1638), so no operand is at least as
  //     high as the other, and a value that is no number is carried on: a NaN of the operands' format
  //     whose datum no sentence names (hNaNAny; rule t846-nan-propagates). Alternative: nan-no-value
  //     (t846-nan-no-value-taken).
  //   - infinite-operand (an infinity, no NaN, one format, fInfOne: maxFloat(Infinity, 1.0),
  //     minFloat(-Infinity, -0.0)): registry parameter float-max-min-infinite-operand, decided
  //     order-extends, under kk:t144-float-comparisons's decided ends (float-infinity-token-order).
  //     The ends are in the order, so the maximum (minimum) is the operand at least as high (low) as
  //     both, that operand itself, with no rounding and no choice of format (t523 (2), (3)): the
  //     operand of the larger (smaller) rank fRk, the infinities at +1 and -1 and a number at 0
  //     (rule t846-infinite-operand-order-extends; two infinities of one sign are one datum, so either
  //     operand). Alternatives: unnamed-or-none (t846-infinite-operand-rest-taken), the first operand
  //     whatever the order (t846-infinite-operand-first-operand-taken).
  // A NaN beside a datum of another format (fNaNPair, not fNaNOne) is t846 (8)'s not-ruled pair (the
  // format question is t821's and t145's kind): no sentence states the value, so only the declaration
  // constrains it (FLOATNAN, k-rust-a8's ruling of 2026-11-30): rule t523-nan-declared answers
  // hDeclSilent, decided by the text's own one-value fact (section 9's declSilentEv). K declares
  // maxFloat and minFloat functions, not total (1622-1623): at such a text t468's point (t405 (14)),
  // decided rest, the residual. Alternative: t468's any-member there, the unnamed application
  // (t468-any-member-taken-maxmin). A token beside a number of another format, or beside a literal
  // kore.k does not compute: the ticket. Dispatched by Bool (fMaxMinBy, fMaxMinZ, fMaxMinZZ,
  // fMaxMinTwo, fMaxMinSp, fMaxMinNan), so no two rules overlap.
  // Alternatives: t814-zero-beside-number-unnamed-taken, t814-zero-sign-by-value-taken,
  // t814-one-zero-twice-unnamed-taken, t814-two-zeros-ordered-taken; t821-common-format-taken and
  // t523-two-formats-called (the host at two formats, t821 (6)'s common format), t821-values-differ-unnamed-taken,
  // t821-one-value-first-operand-taken, t821-one-value-wider-format-taken (MUTATIONS.toml).
  rule fMaxMin(Max, fVal(X), fVal(Y)) => fMaxMinBy(fOneFmt(X, Y) andBool X =/=Float 0.0 andBool Y =/=Float 0.0, Max, X, Y)
  rule fMaxMin(Max, A, B) => fMaxMinSp(fNaNOne(A, B), fInfOne(A, B), Max, A, B) [owise]
  rule fInfOne(A, B) => fRankable(A) andBool fRankable(B) andBool (isFInf(A) orBool isFInf(B))
                        andBool fDatP(A) ==Int fDatP(B) andBool fDatE(A) ==Int fDatE(B)
  rule fDatHV(fVal(F)) => hFloat(F)
  rule fDatHV(fInf(Neg, N, M)) => hInf(Neg, N, M)
  rule fDatHV(D) => hTicket(fTk(D)) [owise]
  rule [t846-nan-propagates]: fMaxMinSp(true, _, _, A, _) => hNaNAny(fDatP(A), fDatE(A))
  rule [t846-infinite-operand-order-extends]: fMaxMinSp(false, true, Max, A, B)
    => fMaxMinPick(Max ==Bool (fRk(A) >=Int fRk(B)), A, B)
  rule fMaxMinPick(true, A, _) => fDatHV(A)
  rule fMaxMinPick(false, _, B) => fDatHV(B)
  rule fMaxMinSp(false, false, _, A, B) => fMaxMinNan(fNaNPair(A, B), A, B)
  rule [t523-nan-declared]: fMaxMinNan(true, _, _) => hDeclSilent
  rule fMaxMinNan(false, A, B) => hTicket(tLess(fTk(A), fTk(B)))
  rule [t523-max-host]: fMaxMinBy(true, true, X, Y)  => hFloat(maxFloat(X, Y))
  rule [t523-min-host]: fMaxMinBy(true, false, X, Y) => hFloat(minFloat(X, Y))
  rule fMaxMinBy(false, Max, X, Y) => fMaxMinZ(fOneFmt(X, Y), X ==Float 0.0 andBool Y ==Float 0.0, Max, X, Y)
  rule fMaxMinZ(false, _, Max, X, Y) => fMaxMinTwo(X ==Float Y, Max ==Bool (X <Float Y), X, Y)
  rule [t821-values-differ-second-operand]: fMaxMinTwo(false, true, _, Y) => hFloat(Y)
  rule [t821-values-differ-first-operand]: fMaxMinTwo(false, false, X, _) => hFloat(X)
  rule [t821-one-value-datum-unnamed]: fMaxMinTwo(true, _, _, _) => hUnnamed
  rule [t814-zero-beside-number-max]: fMaxMinZ(true, false, true, X, Y)  => hFloat(maxFloat(X, Y))
  rule [t814-zero-beside-number-min]: fMaxMinZ(true, false, false, X, Y) => hFloat(minFloat(X, Y))
  rule fMaxMinZ(true, true, Max, X, Y) => fMaxMinZZ(signFloat(X) ==Bool signFloat(Y), Max, X, Y)
  rule [t814-one-zero-twice-that-datum]: fMaxMinZZ(true, _, X, _) => hFloat(X)
  rule [t814-two-zeros-sign-unnamed]: fMaxMinZZ(false, _, X, _) => hZeroAny(precisionFloat(X), exponentBitsFloat(X))
  // rootFloat, not total (1607), by kk:t522-float-root (settled): at a finite F of positive value and
  // N >= 1 the Nth root, where the one real r > 0 with r^N = F is the value of a datum of F's format,
  // is that datum; where it is none t522 (4) states neither a value nor that there is none, and
  // kk:t843-float-root-inexact's decided nearest-even gives the datum nearest the root (KDT843, rules
  // t843-root-inexact-nearest and t843-root-far-nearest; the residual under its unnamed-or-none, read
  // at nearBy, section 9). kore.k asks the host for its
  // root R and tests in K, exactly, whether R is that datum: R a positive finite datum of F's format
  // with R^N = F (rule t522-root-exact), r being unique. The test is in integers: R = I * 2^U and
  // F = J * 2^V with I and J odd (fOddQ of each significand at its least bit, fUlpOf and fSigAt), and
  // R^N = F exactly where I^N = J and N * U = V. I^N is built only where it can equal J: at I = 1 the
  // test is J = 1, and at an odd I >= 3 with N above F's precision P, I^N > 2^P > J, so false with no
  // power built (a text's N is any Int). A zero, a negative operand, N <= 0, a NaN and a token are not
  // ruled (t522 (6)): ticketFloatPointUnread, or the operand's ticket.
  //   A degree beyond the format, decided by the same exactness test with no host call (FLOATHOST2):
  // where N > P and N > |V|, F = J * 2^V as above, only F = 1 has an exact root, and that root is F.
  // For if R = I * 2^U is a datum with R^N = F, then I^N = J and N * U = V; J is odd and below 2^P,
  // and an odd I >= 3 gives I^N >= 3^N > 2^P, so I = 1 = J; and N * U = V with N > |V| leaves U = 0 =
  // V, so F = 1 = R. Conversely at F = 1 the real root is 1, the value of F itself. So there the
  // answer is F (rule t522-root-far-one), elsewhere no datum is the root (t843's point, rule
  // t843-root-far-nearest), and the exactness test asks the host only at N <= P or N <= |V|, where a
  // root 2^(V/N) of a power of two may exist.
  rule fRoot(fVal(F), N) => fRootBy(F >Float 0.0 andBool N >=Int 1, F, N)
    requires precisionFloat(F) >=Int 1 andBool exponentBitsFloat(F) >=Int 1
  // TOTALFIX7 (a8 2026-12-04): a datum of a format with a field of 0 or less (b). The exactness test
  // reads the operand's and the root's least bits (fRootBy, fRootCmp, fUlpOf), whose formula has a
  // value at fields >= 1 alone, and t522's root is a datum of F's format, which no reading states at
  // such a format (t442 (5); t90's productions name it and no datum of it): the reader's ticket for
  // that format's literal (fFmtTk), never a value, and fUlpOf is not reached (the host's R is tested
  // only beside F of one format, fOneFmt). No text reaches the rule, so no mutant: no text gives fVal
  // a field below 1 (fFmtTk; floatDv's \dv read back by that reader; fField), as at fArith.
  rule fRoot(fVal(F), _) => hTicket(ticketFloatForm()) requires precisionFloat(F) <Int 1 orBool exponentBitsFloat(F) <Int 1
  rule fRoot(D, _) => hTicket(fTk(D)) [owise]
  // A NaN or an infinite operand, which t522 (6) and kk:t819-float-root-off-domain (9) leave unruled,
  // by kk:t844-float-root-special-operands (N1B), each point decided:
  //   - nan-operand (a NaN literal and N >= 1: rootFloat(NaN, 2), rootFloat(NaNf, 3)): registry
  //     parameter float-root-nan-operand, decided nan-propagates. There is no number to take the root
  //     of, and a value that is no number is carried on: a NaN of the operand's format whose datum no
  //     sentence names (hNaNAny; rule t844-nan-propagates). Alternative: nan-no-value
  //     (t844-nan-no-value-taken).
  //   - infinite-operand (Infinity and N >= 1, or -Infinity and an odd N >= 1): registry parameter
  //     float-root-infinite-operand, decided infinity-limit, under kk:t144-float-comparisons's decided
  //     ends (float-infinity-token-order). The Nth root is strictly increasing and unbounded on the
  //     positive reals, and at an odd N on all the reals, so its limit toward an end is that end: the
  //     infinity of the operand's sign and format (hInf; rule t844-infinite-operand-limit).
  //     Alternative: unnamed-or-none (t844-infinite-operand-rest-taken).
  // t844's silences with no reading stay as they were: a NaN at N <= 0 (FLOATNAN3, k-rust-a8's ruling
  // (a) of 2026-12-01: only the declaration constrains the application, hDeclSilent, decided by the
  // text's own one-value fact in section 9's declSilentEv; at K's declaration, function and not total
  // (1607), t468's point, decided rest, the residual; alternative t468-any-member-taken-root), and an
  // infinity at N <= 0 or -Infinity at an even N (the infinity's ticket, the owise rule above).
  rule [t844-nan-propagates]: fRoot(fNaN(P, E), N) => hNaNAny(P, E) requires N >=Int 1
  rule [t522-root-nan-declared]: fRoot(fNaN(_, _), N) => hDeclSilent requires N <Int 1
  rule [t844-infinite-operand-limit]: fRoot(fInf(Neg, P, E), N) => hInf(Neg, P, E)
    requires N >=Int 1 andBool (notBool Neg orBool N %Int 2 ==Int 1)
  // A zero operand and N >= 1 (FLOATSUP, 2026-12-03): the root of 0 is 0, the value both zeros have
  // (1638), so the one question is which zero, kk:t819-float-root-off-domain's point (readings
  // operand-sign and exact-value-sign, registry parameter float-root-zero-sign, decided
  // operand-sign): the root of a zero is the operand itself, the datum of its format with its sign
  // (rule t819-root-zero-operand-sign; rootFloat(-0.0, 3) is -0.0, rootFloat(0.0f, 2) is 0.0f), at
  // every format, since the operand is already a datum of it. Alternative: exact-value-sign, the
  // positive zero of the format whatever the operand's sign (t819-exact-value-sign-taken). A negative
  // operand and N <= 0 stay ticketFloatPointUnread (t522 (6)).
  rule fRootBy(false, F, N) => fRootZero(F ==Float 0.0 andBool N >=Int 1, F)
  rule [t819-root-zero-operand-sign]: fRootZero(true, F) => hFloat(F)
  rule fRootZero(false, _) => hTicket(ticketFloatPointUnread())
  rule fRootBy(true, F, N) => fRootFar(fOddQ(fSigAt(F, fUlpOf(F)), fUlpOf(F)), F, N)
  rule fRootFar(fq(J, _, V), F, N) => fRootFarBy(N >Int precisionFloat(F) andBool N >Int absInt(V), J ==Int 1 andBool V ==Int 0, F, N)
  rule fRootFarBy(false, _, F, N) => fRootHost(fBinFmt(F), F, N)
  // The host's root is asked at binary32 and binary64 alone; at any other format kore.k admits
  // (fFmtTk), ticketFloatFormat. That is kore.k's own limit now, not the host's: docs/FLOAT-CONTRACT.md
  // section 3.6 states FLOAT.root in the exact box (P <= 16384, E <= 17) wherever n * (P + 6) <= 131072,
  // and in the transcendental box (P <= 1024) past it, HostRefused beyond; widening fBinFmt to those
  // boxes is open work (it would turn this ticket into values at the other formats).
  rule fBinFmt(F) => (precisionFloat(F) ==Int 24 andBool exponentBitsFloat(F) ==Int 8)
                     orBool (precisionFloat(F) ==Int 53 andBool exponentBitsFloat(F) ==Int 11)
  rule fRootHost(true, F, N) => fRootChk(rootFloat(F, N), F, N)
  rule fRootHost(false, _, _) => hTicket(ticketFloatFormat())
  rule [t522-root-far-one]: fRootFarBy(true, true, F, _) => hFloat(F)
  // KDT843: the degree beyond the format at F other than 1, where the argument above shows the root
  // is the value of no datum: kk:t843-float-root-inexact's point, decided nearest-even, the datum
  // nearest the real root (not 1 in general: the 54th root of 2^53 lies between 1 and 2), which kore.k
  // takes from the host's root at binary32 and binary64: docs/FLOAT-CONTRACT.md section 3.6 states it
  // rounded once to nearest-even at every degree (the exact integer root with a sticky bit where
  // n * (P + 6) <= 131072, a provable bound near 1 for huge n, Ziv's exp(ln|x| / n) between, which
  // binary32 and binary64 are inside the transcendental box for); at another format ticketFloatFormat
  // (fBinFmt, above). Both under hNearOr, so unnamed-or-none keeps the residual
  // (nearBy, section 9). Before KDT843 the residual at every reading (t522-root-far-inexact-rest).
  rule [t843-root-far-nearest]: fRootFarBy(true, false, F, N) => fRootFarAt(fBinFmt(F), F, N)
  rule fRootFarAt(true, F, N) => hNearOr(hFloat(rootFloat(F, N)))
  rule fRootFarAt(false, _, _) => hNearOr(hTicket(ticketFloatFormat()))
  rule fRootChk(R, F, N) => fRootCmp(fOneFmt(R, F) andBool R >Float 0.0 andBool notBool fBeyond(R), R, F, N)
  rule fRootCmp(true, R, F, N)
    => fRootAt(fPowEq(fOddQ(fSigAt(R, fUlpOf(R)), fUlpOf(R)), fOddQ(fSigAt(F, fUlpOf(F)), fUlpOf(F)), N, precisionFloat(F)), R)
  rule fRootCmp(false, _, _, _) => hRest
  rule [t522-root-exact]: fRootAt(true, R) => hFloat(R)
  // KDT843 (KCore's ruling of 2026-12-05): where R^N = F fails, the real root is the value of no datum
  // (t522 (4)), and kk:t843-float-root-inexact rules the point: its decided default nearest-even
  // (registry parameter float-root-inexact-rounding) gives the datum nearest the real root, ties to
  // even, which is R, the host's root: docs/FLOAT-CONTRACT.md section 3.6 states FLOAT.root as the real
  // root rounded once to nearest-even (and, where the root is a datum, that datum, so the exact test
  // above holds exactly there). (kayo gate6's host root was binary64 powf, wrong at exact and inexact
  // roots: R18FS-01, R18FS-02, controls c12469, c12471.) No tie arises: a midpoint of two
  // adjacent data has P + 1 significant bits, an odd significand of which is no Nth root of F's,
  // which has at most P. t522's some-or-none, which this rule gave before at every reading (rule
  // t522-root-inexact-rest, rootFloat(2.0, 2) a residual), is t843's unnamed-or-none, which a
  // hypothesis keeps (hNearOr, read at nearBy, section 9). Alternatives: the consult dropped, the
  // residual at every reading (t843-unnamed-or-none-taken); the reading unread, the datum under
  // unnamed-or-none too (t522-inexact-root-accepted).
  rule encodeH(R:KoreSort, hNearOr(V)) => evHookNear(encodeH(R, V))
  rule [t843-root-inexact-nearest]: fRootAt(false, R) => hNearOr(hFloat(R))
  rule fOddQ(I, U) => fOddQ(I /Int 2, U +Int 1) requires I >Int 0 andBool I %Int 2 ==Int 0
  rule fOddQ(I, U) => fq(I, 1, U) requires notBool (I >Int 0 andBool I %Int 2 ==Int 0)
  rule fPowEq(fq(I, _, U), fq(J, _, V), N, P) => fPowSel(I ==Int 1, N <=Int P, I, U, J, V, N)
  rule fPowSel(true, _, _, U, J, V, N) => J ==Int 1 andBool N *Int U ==Int V
  rule fPowSel(false, true, I, U, J, V, N) => I ^Int N ==Int J andBool N *Int U ==Int V requires N >=Int 0
  rule fPowSel(false, false, _, _, _, _, _) => false
  // ^Float and %Float (1555-1558, 1563, 1567) and #Rat2Float (rat.md:226). kore.k applies the host's
  // ^Float inside the domain where t535 and t826 state its value (fPowAt, below; FLOATHOSTK), its
  // %Float at a nonzero remainder that is no tie (fRemNz, below; FLOATSUP5), a tie and a zero remainder
  // written in K, and its #Rat2Float inside the range (fR2f, below; FLOATSUP5). What that relies on:
  // docs/FLOAT-CONTRACT.md sections 3.7 (FLOAT.pow: an exact power by exact integer powers or exact
  // 2^k-th roots, rounded once), 3.5 (FLOAT.rem: the exact IEEE remainder) and 3.2 (FLOAT.rat2float:
  // the exact quotient rounded once), each in the exact box (section 2: P <= 16384, E <= 17), which
  // fFmtTk's admitted formats are (fHostBox). (kayo gate6's host was binary64 there: R18FS-03, -04.)
  // Inside the domain their entries rule the value is the host's: ^Float at two data of one format,
  // the exponent positive, the base positive (kk:t535-float-pow-exact) or negative at an integer
  // exponent (kk:t826-float-pow-negative-base), where the power is a datum (fPowAt), %Float at two
  // finite data of one format, the divisor nonzero, the remainder nonzero and the quotient no tie
  // (kk:t536-float-rem-non-tie), #Rat2Float at a nonzero rational below the threshold and a format the
  // host computes (kk:t537-rat2float-nearest at the pair's quotient,
  // kk:t827-rat2float-nonpositive-denominator). Elsewhere ticketFloatPointUnread (two
  // formats, which kk:t145-float-arith-two-formats's decided some-value rules at ^Float and %Float, not
  // read here yet; a value of ^Float outside the domain (%Float's there are t809's decided points,
  // below); a nonpositive field, which t442 rules at its four Int-field operations and not at
  // #Rat2Float), a format the host does not compute its ticket, a literal kore.k does not compute its own.
  rule fGap(G, fVal(X), fVal(Y)) => fGapBy(fOneFmt(X, Y) andBool fGapDom(G, X, Y), G, X, Y)
    requires precisionFloat(X) >=Int 1 andBool exponentBitsFloat(X) >=Int 1 andBool precisionFloat(Y) >=Int 1 andBool exponentBitsFloat(Y) >=Int 1
  // TOTALFIX7 (a8 2026-12-04): an operand of a format with a field of 0 or less (b). Whether f^g is a
  // datum, whether f/g is an integer or halfway, are read from the operands' least bits (fPowDatum,
  // fRemExact, fRemTieQ, fRemTwice, fUlpOf), whose formula has a value at fields >= 1 alone, and the
  // value of ^Float and %Float is a datum of the operands' format, which no reading states at such a
  // format (t442 (5); t90's productions name it and no datum of it): the reader's ticket for that
  // format's literal (fFmtTk), never a value, and fUlpOf is not reached. No text reaches the rule, so
  // no mutant: no text gives fVal a field below 1 (fFmtTk; floatDv's \dv read back by that reader;
  // fField), as at fArith.
  rule fGap(_, fVal(X), fVal(Y)) => hTicket(ticketFloatForm())
    requires precisionFloat(X) <Int 1 orBool exponentBitsFloat(X) <Int 1 orBool precisionFloat(Y) <Int 1 orBool exponentBitsFloat(Y) <Int 1
  rule fGap(G, A, B) => fGapNan(G, fNaNOne(A, B), A, B) [owise]
  // A NaN literal as either operand, the other a datum kore.k holds of the same format (fNaNOne), by
  // the operation. Each value below is a decided reading whose words name "the operands' format", so
  // each rule needs one format (k-rust-a8's ruling (2) of 2026-12-01: the format premise is what the
  // deciding sentence's words require); two formats are kk:t145-float-arith-two-formats's, not read at
  // a NaN here: the lesser ticket.
  //   - %Float: kk:t809-float-rem-special-operands's point nan-operand, decided nan-operand-nan
  //     (registry parameter float-rem-nan-operand): a NaN of the operands' format whose datum no
  //     sentence names, hNaNAny (rule t809-nan-operand-nan). Alternative: nan-operand-no-value
  //     (t809-nan-operand-no-value-taken).
  //   - ^Float: kk:t837-float-arith-nan-operand's point, decided nan-propagates (registry parameter
  //     float-arith-nan-operand; FLOATNAN4): a NaN of the operands' format whose datum no sentence
  //     names, hNaNAny (rule t837-pow-nan-propagates), the unit pairs NaN ^Float 0.0, NaN ^Float -0.0
  //     and 1.0 ^Float NaN included (t837 (4); the default's reason: no number stands in the NaN's
  //     place), dispatched apart by fPowUnit so that the reading unit-power-one, 1.0 of the format
  //     there, has a rule of its own to take (t837-unit-power-one-taken; rule
  //     t837-pow-unit-pair-nan-propagates). Alternative at every pair: the declaration reading FLOATNAN3
  //     took before t837's row (t837-pow-declaration-taken).
  // Any other pair keeps the lesser ticket.
  rule fPowUnit(A, B) => (fNaNLit(A) andBool fZeroDat(B)) orBool (fOneDat(A) andBool fNaNLit(B))
  rule fZeroDat(fVal(F)) => F ==Float 0.0
  rule fZeroDat(_) => false [owise]
  rule fOneDat(fVal(F)) => F ==Float 1.0
  rule fOneDat(_) => false [owise]
  rule [t809-nan-operand-nan]: fGapNan(fgRem, true, A, _) => hNaNAny(fDatP(A), fDatE(A))
  rule [t837-pow-nan-propagates]: fGapNan(fgPow, true, A, B) => fPowNan(fPowUnit(A, B), A)
  rule [t837-pow-unit-pair-nan-propagates]: fPowNan(true, A) => hNaNAny(fDatP(A), fDatE(A))
  rule fPowNan(false, A) => hNaNAny(fDatP(A), fDatE(A))
  // A NaN literal beside a held datum of another format: the one-format answer is a NaN (t809's
  // nan-operand-nan at %Float, t837's nan-propagates at ^Float, its unit pairs included), of a format
  // t145 leaves unnamed (FLOAT145, as rule t145-nan-two-formats-unnamed; basis (c), t145 some-value
  // with t809's or t837's row). Alternative: t145-nan-two-formats-ticket-taken.
  rule [t145-gap-nan-two-formats-unnamed]: fGapNan(_, false, A, B) => hUnnamed requires fNaNPair(A, B)
  rule fGapNan(_, false, A, B) => hTicket(tLess(fTk(A), fTk(B))) requires notBool fNaNPair(A, B)
  // ^Float's ruled domain (t535 at f > 0, t826 at f < 0 with g an integer), g > 0. Whether g is an
  // integer is read from Y's datum in K, never asked of the host: |g| = I * 2^U with I odd (fOddQ
  // over the significand at the least bit, fSigAt and fUlpOf, as fPowDatum reads it), and g is an
  // integer exactly where U >= 0 (2^U then an integer) or g is 0 (fIntDat). (NUMERIC2, B3N-F01: the
  // test was floorFloat(Y) ==Float Y, and docs/FLOAT-CONTRACT.md sections 2 and 3.3 make the host's
  // floor Symbolic at a nonzero datum whose floor is 0, every g in (0, 1); the test then stayed
  // unreduced and the run's answer was another rule's, refused(kk:t492-raw-non-ascii-literal), at
  // pow(-4.0, 0.5).) The comparisons are FLOAT.gt and FLOAT.lt, exact at every pair (section 3.4).
  rule fGapDom(fgPow, X, Y) => Y >Float 0.0 andBool (X >Float 0.0 orBool (X <Float 0.0 andBool fIntDat(Y)))
  rule fIntDat(Y) => fIntOdd(fOddQ(fSigAt(absFloat(Y), fUlpOf(Y)), fUlpOf(Y)))
  rule fIntOdd(fq(I, _, U)) => I ==Int 0 orBool U >=Int 0
  rule fGapDom(fgRem, _, Y) => Y =/=Float 0.0
  rule fGapBy(true, fgPow, X, Y) => fPowAt(fPowDatum(X, Y), X, Y)
  rule fGapBy(true, fgRem, X, Y) => fRemNz(fRemExact(X, Y), X, Y)
  rule fGapBy(false, fgPow, _, _) => hTicket(ticketFloatPointUnread())
  rule fGapBy(false, fgRem, X, Y) => fRemZd(fOneFmt(X, Y), X)
  // %Float at kk:t809-float-rem-special-operands's four points past nan-operand (FLOATSUP4,
  // 2026-12-03), each decided by the registry, applied in t809 (8)'s order: a NaN operand first (above,
  // fGapNan), then an infinite dividend, an infinite divisor, a zero divisor, and, at two finite
  // operands, a zero result. Each decided reading names "the operands' format" or the dividend at one
  // format, so each rule needs one format; two formats stay kk:t145-float-arith-two-formats's, not read
  // here (the tickets they had). The infinity points hold under kk:t144-float-comparisons's decided
  // ends (registry parameter float-infinity-token-order): the token is the end beyond every finite
  // value.
  //   - infinite-dividend (t809 (5), (8)), decided infinite-dividend-nan (parameter
  //     float-rem-infinite-dividend): no integer n makes Infinity - n*g a number, so a NaN of the
  //     operands' format whose datum no sentence names (hNaNAny), whatever the divisor of that format,
  //     a zero or an infinity included (rule t809-infinite-dividend-nan). Alternative:
  //     infinite-dividend-no-value (t809-infinite-dividend-infinite-dividend-no-value-taken).
  //   - infinite-divisor (t809 (6)), decided infinite-divisor-dividend (parameter
  //     float-rem-infinite-divisor): a finite dividend f is its own remainder at every finite divisor
  //     of magnitude past 2|f|, so at the end beyond them all the value is the dividend itself, a zero
  //     with its sign included (rule t809-infinite-divisor-dividend). Alternative:
  //     infinite-divisor-no-value (t809-infinite-divisor-infinite-divisor-no-value-taken).
  //   - zero-divisor (t809 (4)), decided zero-divisor-nan (parameter float-rem-zero-divisor): at a
  //     finite dividend, 0.0 %Float 0.0 included, the quotient has no nearest integer, and the value is a
  //     NaN of the operands' format whose datum no sentence names (rule t809-zero-divisor-nan; fGapDom
  //     keeps a zero divisor out of the domain, so fGapBy's false case at one format is exactly it).
  //     Alternative: zero-divisor-no-value (t809-zero-divisor-zero-divisor-no-value-taken).
  //   - zero-result-sign (t809 (3)), decided dividend-sign (parameter float-rem-zero-result-sign): at
  //     two finite data of one format, the divisor nonzero, f - n*g is 0 exactly where the quotient f/g
  //     is an integer (then n is that integer, no tie), and the zero is the dividend's sign, written by
  //     kore.k (fZeroOf) with no host call (rule t809-zero-result-dividend-sign). Whether f/g is an
  //     integer is decided in K, in integers (fRemExact): at f a zero, yes (n = 0); else with |f| =
  //     I * 2^U and |g| = J * 2^V, I and J odd (fOddQ), f/g = (I/J) * 2^(U-V), an integer exactly where J
  //     divides I and U >= V (J odd shares no factor 2 with the power). At a zero divisor, which the
  //     domain excludes (no caller but a mutant of fGapDom), no quotient is a number: false. A
  //     nonzero remainder is fRemNz's (below, FLOATSUP5: t146's tie in K, t536's non-tie on the host).
  //     Alternative: positive-zero (t809-zero-result-sign-positive-zero-taken).
  rule [t809-infinite-dividend-nan]: fGap(fgRem, fInf(_, P, E), B) => hNaNAny(P, E) requires fRemFmt(B, P, E)
  rule [t809-infinite-divisor-dividend]: fGap(fgRem, fVal(X), fInf(_, P, E)) => hFloat(X)
    requires precisionFloat(X) ==Int P andBool exponentBitsFloat(X) ==Int E
  rule fRemFmt(fVal(Y), P, E) => precisionFloat(Y) ==Int P andBool exponentBitsFloat(Y) ==Int E
  rule fRemFmt(fInf(_, P1, E1), P, E) => P1 ==Int P andBool E1 ==Int E
  rule fRemFmt(_, _, _) => false [owise]
  rule [t809-zero-divisor-nan]: fRemZd(true, X) => hNaNAny(precisionFloat(X), exponentBitsFloat(X))
  rule fRemZd(false, _) => hTicket(ticketFloatPointUnread())
  rule [t809-zero-result-dividend-sign]: fRemZero(true, X) => fZeroOf(signFloat(X), precisionFloat(X), exponentBitsFloat(X))
  rule fRemExact(X, Y) => fRemExactBy(Y ==Float 0.0, X ==Float 0.0, X, Y)
  rule fRemExactBy(true, _, _, _) => false
  rule fRemExactBy(false, true, _, _) => true
  rule fRemExactBy(false, false, X, Y)
    => fRemDiv(fOddQ(fSigAt(absFloat(X), fUlpOf(X)), fUlpOf(X)), fOddQ(fSigAt(absFloat(Y), fUlpOf(Y)), fUlpOf(Y)))
  rule fRemDiv(fq(I, _, U), fq(J, _, V)) => I %Int J ==Int 0 andBool U >=Int V requires J =/=Int 0
  // %Float at a nonzero remainder (FLOATSUP5, 2026-12-03; the port of T146REM by meaning): two finite
  // data X and Y of one format, of values f and g, g nonzero, f/g no integer (fRemExact false). "The
  // remainder is computed based on rounding the quotient of the two floats to the nearest integer"
  // (1557-1558): f - n*g, n the integer nearest q = f/g (kk:t536-float-rem-non-tie (2)). Which
  // integers are nearest q is a question of q alone, asked in integers before any host call, from the
  // odd forms fRemDiv reads, |f| = I * 2^U and |g| = J * 2^V, I and J odd: 2q = +-(I/J) * 2^(U-V+1),
  // and since J is odd that is an integer only where J divides I, then odd exactly where U - V + 1 = 0
  // (at U >= V q is an integer, fRemExact's case, already taken). So (fRemTieQ):
  //   - q halfway between two integers exactly where J divides I and U + 1 = V: 2q = M, odd, with
  //     M = (I/J) of the quotient's sign (negative where exactly one operand is). "The integer nearest"
  //     names neither k = (M - 1)/2 nor k + 1; kk:t146-float-rem-tie (settled) computes the remainder
  //     from the even one: k where M mod 4 = 1, else k + 1 (rule t146-rem-tie-quotient-2). At n = k the
  //     remainder is g * (q - k) = g/2, at n = k + 1 it is -g/2 (fRemEven). g/2 = J * 2^U, a datum of
  //     the format (J has no more bits than I, and 2^U is f's least bit, so g/2 lies between f's least
  //     bit and |f|), which kore.k builds from Y by the exact halving fScale makes. The tie is decided in
  //     K and not asked of the host: it is the one point inside the function its entry rules apart
  //     (HOOK-PLAN 6.2 (a)), and a host's own tie rule is never the meaning (HOOK-PLAN rule 2). So
  //     5.0 %Float 2.0 is 1.0 (q 2.5, n 2), 7.0 %Float 2.0 is -1.0 (q 3.5, n 4) and -5.0 %Float 2.0 is
  //     -1.0 (q -2.5, n -2). Probes (t146 (5), alternatives no sentence reads): the odd integer
  //     (t146-tie-odd-integer) and each interpretation's own choice, the residual (t146-tie-interpretation-rest).
  //   - otherwise one integer is nearest q, and f - n*g, nonzero, is t536's value: a datum of the format
  //     (a multiple of the lesser quantum of the two operands, at most |g|/2 and at most |f| in
  //     magnitude), so t536's "where that is a datum" holds, and the value is the host's FLOAT.rem
  //     (rule t536-rem-non-tie-host), which docs/FLOAT-CONTRACT.md section 3.5 states as the exact IEEE
  //     remainder x - n * y, n the quotient rounded to nearest-even, with exact parity at any exponent
  //     gap, inside the exact box (section 2). (kayo gate6's host formed the quotient in binary64 and
  //     answered 0.0 wherever it needed more than 53 bits: R18FS-03, controls c12467, c12468.) The
  //     host ticket unsupported:float-host-unevaluated-rem is retired.
  // At a zero divisor or a zero dividend, which no caller brings here (fGapDom, fRemExact; a mutant of
  // fGapDom does), no quotient is halfway: fRemTieQ is false there before any division.
  rule fRemNz(true, X, _) => fRemZero(true, X)
  rule fRemNz(false, X, Y) => fRemTie(fRemTieQ(X, Y), X, Y)
  rule fRemTieQ(X, Y) => fRemTieBy(Y ==Float 0.0 orBool X ==Float 0.0, X, Y)
  rule fRemTieBy(true, _, _) => false
  rule fRemTieBy(false, X, Y)
    => fRemHalfDiv(fOddQ(fSigAt(absFloat(X), fUlpOf(X)), fUlpOf(X)), fOddQ(fSigAt(absFloat(Y), fUlpOf(Y)), fUlpOf(Y)))
  rule fRemHalfDiv(fq(I, _, U), fq(J, _, V)) => I %Int J ==Int 0 andBool U +Int 1 ==Int V requires J =/=Int 0
  rule [t536-rem-non-tie-host]: fRemTie(false, X, Y) => hFloat(X %Float Y)
  rule [t146-rem-tie-quotient-2]: fRemTie(true, X, Y) => fRemEven(fRemTwice(X, Y) modInt 4 ==Int 1, Y)
  rule fRemEven(true, Y)  => hFloat(fScale(Y, -1, precisionFloat(Y), exponentBitsFloat(Y)))
  rule fRemEven(false, Y) => hFloat(--Float fScale(Y, -1, precisionFloat(Y), exponentBitsFloat(Y)))
  rule fRemTwice(X, Y)
    => fRemTwiceQ(signFloat(X) =/=Bool signFloat(Y), fOddQ(fSigAt(absFloat(X), fUlpOf(X)), fUlpOf(X)), fOddQ(fSigAt(absFloat(Y), fUlpOf(Y)), fUlpOf(Y)))
  rule fRemTwiceQ(false, fq(I, _, _), fq(J, _, _)) => I /Int J requires J =/=Int 0
  rule fRemTwiceQ(true, fq(I, _, _), fq(J, _, _)) => 0 -Int (I /Int J) requires J =/=Int 0
  // ^Float inside its ruled domain (FLOATHOSTK, 2026-12-01), two data X and Y of one format, of values
  // f and g, g > 0: kk:t535-float-pow-exact (settled) at f > 0 and kk:t826-float-pow-negative-base
  // (settled) at f < 0 with g an integer state F ^Float G, the left operand the base, where the real
  // power f^g (at f < 0 the product of g factors f) is the value of a datum D of the format: D, the
  // host's value (rule t535-pow-datum-host): docs/FLOAT-CONTRACT.md section 3.7 (FLOAT.pow, its
  // exact methods: a power-of-2 base, an exact 2^k-th root reduction, an exact integer power, each
  // rounded once; section 2 puts exact-power pow in the exact box), so a power that is a datum is
  // returned as that datum. (kayo gate6's binary64 pow was exact at every such power probed,
  // R18FS-07's j-pow-*.) Where f^g is
  // the value of no datum (irrational, as 2.0 ^Float 0.5; more significant bits than the format holds,
  // as 3.0 ^Float 40.0; past its range), both entries' reasons (5) leave it unruled:
  // ticketFloatPointUnread, and the host is not asked.
  //   Whether f^g is a datum is decided in K, in integers, before the host is asked (fPowDatum). With
  // |f| = I * 2^U and g = J * 2^V, I and J odd (fOddQ over the significands, fSigAt and fUlpOf), the
  // magnitude |f|^g is:
  //   - at V >= 0, g the integer n = J * 2^V: I^n * 2^(U*n);
  //   - at V < 0 (f > 0 here, the domain admitting no other), g = J / 2^K with K = -V: a dyadic rational,
  //     so possibly a datum, exactly where |f| has an exact 2^K-th root w * 2^c (w odd), that is where I
  //     is the 2^K-th power of an odd w and 2^K divides U, f^g then being w^J * 2^(c*J); elsewhere f^g
  //     is irrational, or of an odd I that is no square, and the value of no datum. The root is taken by
  //     K integer square roots (fPowRt, fIsqrt), each halving I's bits, so the steps end within log2 of
  //     I's bit length, or within the bits of U where I = 1.
  // Either way the magnitude is S * 2^E with S = w^n odd (w odd, n >= 1), so E is its least bit, and it is
  // a datum of (P, M) exactly where S has at most P bits, E >= minE (fMinE: the least bit of a
  // subnormal) and E + bits(S) - 1 <= emax (fEmax): a datum's significand has at most P bits, its least
  // bit at or above minE, its greatest at or below emax, and every such S * 2^E is one (fPowFits). S is
  // built only where it can fit: w^n has at least n * log2Int(w) + 1 bits, so past P no power is built
  // (fPowBig), as fPowSel does for the root. The sign is not tested: the data of a format are
  // symmetric, and the host gives the power its sign (negative at f < 0 and n odd, t826 (2)).
  // Alternative: the right operand read as the base, the reversal t535 (4) names
  // (t535-right-operand-base-taken; c4094).
  rule [t535-pow-datum-host]: fPowAt(true, X, Y) => hFloat(X ^Float Y)
  // KDT843: where f^g is the value of no datum, kk:t845-float-pow-inexact's point, decided nearest-even
  // (registry parameter float-pow-inexact-rounding), gives the datum nearest the power, overflow to the
  // infinity and underflow to the zero of its sign. kore.k does not compute it and does not ask the
  // host: docs/FLOAT-CONTRACT.md section 3.7 would give it correctly rounded inside the transcendental
  // box (P <= 1024; general irrational pow by Ziv) and HostRefused past it, so reading it is open work
  // with a box test. The ticket stays, a limit and no value (unsupported:float-point-unread).
  rule fPowAt(false, _, _) => hTicket(ticketFloatPointUnread())
  rule fPowDatum(X, Y) => fPowQ(fOddQ(fSigAt(absFloat(X), fUlpOf(X)), fUlpOf(X)), fOddQ(fSigAt(Y, fUlpOf(Y)), fUlpOf(Y)),
                                precisionFloat(X), exponentBitsFloat(X))
  rule fPowQ(fq(I, _, U), fq(J, _, V), P, M) => fPowN(I, U, J *Int (2 ^Int V), P, M) requires V >=Int 0
  rule fPowQ(fq(I, _, U), fq(J, _, V), P, M) => fPowRt(I, U, 0 -Int V, J, P, M) requires V <Int 0
  rule fPowRt(I, U, K, J, P, M) => fPowN(I, U, J, P, M) requires K <=Int 0
  rule fPowRt(I, U, K, J, P, M) => fPowN(1, 0, J, P, M) requires K >Int 0 andBool I ==Int 1 andBool U ==Int 0
  rule fPowRt(I, U, K, J, P, M) => fPowSq(I >=Int 1 andBool fIsqrt(I) *Int fIsqrt(I) ==Int I andBool U %Int 2 ==Int 0, I, U, K, J, P, M)
    requires K >Int 0 andBool notBool (I ==Int 1 andBool U ==Int 0)
  rule fPowSq(true, I, U, K, J, P, M) => fPowRt(fIsqrt(I), U /Int 2, K -Int 1, J, P, M)
  rule fPowSq(false, _, _, _, _, _, _) => false
  rule fPowN(W, C, N, P, M) => fPowW(W ==Int 1, W >Int 1, W, C *Int N, N, P, M)
  rule fPowW(true, _, _, E, _, P, M) => fPowFits(1, E, P, M)
  rule fPowW(false, true, W, E, N, P, M) => fPowBig(N *Int log2Int(W) +Int 1 >Int P, W, E, N, P, M)
  rule fPowW(false, false, _, _, _, _, _) => false
  rule fPowBig(true, _, _, _, _, _) => false
  rule fPowBig(false, W, E, N, P, M) => fPowFits(W ^Int N, E, P, M) requires N >=Int 0
  rule fPowFits(S, E, P, M) => log2Int(S) +Int 1 <=Int P andBool E >=Int fMinE(P, M) andBool E +Int log2Int(S) <=Int fEmax(M) requires S >Int 0
  // Newton's iteration for the integer square root, from 2^(floor(log2 I) / 2 + 1) > sqrt(I): each step
  // (X + I / X) / 2 is at least floor(sqrt(I)) and below X until X is floor(sqrt(I)), where it stops.
  // At I <= 0 (no caller: I is an odd significand, at least 1) 0.
  rule fIsqrt(I) => fIsqrtN(I, 2 ^Int (log2Int(I) /Int 2 +Int 1)) requires I >=Int 1
  rule fIsqrt(I) => 0 requires I <Int 1
  rule fIsqrtN(I, X) => fIsqrtN(I, (X +Int I /Int X) /Int 2) requires (X +Int I /Int X) /Int 2 <Int X
  rule fIsqrtN(I, X) => X requires notBool ((X +Int I /Int X) /Int 2 <Int X)
  // #Rat2Float(N, D, P, E) inside the range (FLOATSUP5, 2026-12-03; fR2fAt sends the quotient past the
  // range to fAboveRange first). Which entry decides what:
  //   - kk:t827-rat2float-nonpositive-denominator (settled): at every nonzero D the hook is Rat2Float
  //     at the rational N / D, a negative denominator and a pair not in lowest terms included (RAT's
  //     pair stands for the quotient of its two integers, rat.md:8-9, 100); so #Rat2Float(1, -2, 53, 11)
  //     is -0.5.
  //   - kk:t537-rat2float-nearest (3), (4) (settled but at above-range): the float of the format nearest
  //     that rational, a tie to the even significand, below the least normal float the subnormals and
  //     the zero of the rational's sign. Inside the range that is the host's value: docs/FLOAT-CONTRACT.md
  //     section 3.2 states FLOAT.rat2float as numer / denom rounded once to nearest-even by exact
  //     integer division, inside the exact box (section 2; fField's fldHost and fRatBox keep kore.k's
  //     calls inside it), underflow to the zero of the quotient's sign; kayo gate6's host divided in
  //     binary64 (R18FS-04, controls c12465, c12466). kore.k calls it at the four arguments it receives
  //     (r2fHost; rule t827-rat2float-nonzero-denominator; mutants t827-canonical-denominator-only-taken,
  //     the canonical pairs alone, and t827-denominator-sign-dropped, the host asked at |D|).
  //   - N = 0: the rational 0, which has no sign, is the positive zero (t537 (4)), at a negative D too
  //     (t827 (4): 0 / -2 is 0, the denominator's sign no sign of the rational's). kore.k writes it
  //     (hPosZero) and asks the host nothing, as t143-int2float-zero-positive does (rule
  //     t537-rat2float-zero-positive; mutants t537-zero-sign-unnamed, t827-zero-sign-from-denominator).
  // Not ruled, a ticket: D = 0, where no rational is the quotient (t827 (7)), ticketFloatPointUnread;
  // a nonpositive field (fldNone; t442 rules its four Int-field operations, not #Rat2Float) likewise; a
  // format the host does not compute (a field of 1), fField's format ticket. The three fldHost rules
  // hold at D = 0, at D =/= 0 with N = 0, and at D =/= 0 with N =/= 0, so the host is asked only at a
  // nonzero rational below the threshold. The host ticket unsupported:float-host-unevaluated-rat2float
  // is retired (native/TICKETS.toml).
  rule [t827-rat2float-nonzero-denominator]: fR2f(fldHost, N, D, P, E) => hFloat(r2fHost(N, D, P, E)) requires N =/=Int 0 andBool D =/=Int 0
  rule [t537-rat2float-zero-positive]: fR2f(fldHost, N, D, P, E) => hPosZero(P, E) requires N ==Int 0 andBool D =/=Int 0
  rule fR2f(fldHost, _, D, _, _) => hTicket(ticketFloatPointUnread()) requires D ==Int 0
  rule fR2f(fldTk(T), _, _, _, _) => hTicket(T)
  rule fR2f(fldNone, _, _, _, _) => hTicket(ticketFloatPointUnread())
endmodule
