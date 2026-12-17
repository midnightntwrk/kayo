import KoreLean.Builtins.Text

namespace KoreLean.Builtin

variable {M : Model} {s : KSort} {d : Domain}

/-- Two plugins can obtain their representations separately. On
    uniquely spelled values, the shared model forces them to agree. -/
theorem Representation.eq_of_spelling (r r' : Representation d M s)
    {x : d.Carrier} {t : String} (spell : Scalar.Spells d t x) :
    r.encode x = r'.encode x :=
  (r.literal_iff spell.valid spell.unique _).mp
    ((r'.literal_iff spell.valid spell.unique _).mpr rfl)

theorem Representation.unique (codec : Literal.Codec d) (r r' : Representation d M s) :
    r = r' := by
  have eq : r.encode = r'.encode :=
    funext fun x => r.eq_of_spelling r' (codec.written x)
  cases r
  cases r'
  cases eq
  rfl

theorem Text.Tokens.agree (r r' : Text.Tokens M s) (t : String) :
    r.encode t = r'.encode t :=
  (r.literal t _).mp ((r'.literal t _).mpr rfl)

/-- At a declared token-to-string profile, t527 and the injectivity
    of the String domain already imply separation of the tokens. -/
theorem Text.TokenOperations.distinct_of_toText {sig : Signature} {c : Choice}
    (r : Text.TokenOperations sig c M s) {h : Head} {out : KSort}
    (named : Collections.Named sig h [s] out "STRING.token2string")
    (domain : domainName? sig out = some strings.hook)
    (rep : Representation strings M out) (a b : String) (eq : r.encode a = r.encode b) :
    a = b := by
  have value := (r.toText h out named domain rep b _).mpr rfl
  rw [← eq] at value
  exact rep.injective _ _ ((r.toText h out named domain rep a _).mp value)

namespace Collections

/-- Operations on maps, sets and lists may obtain their algebras
    independently. The declared unit, element and concatenation graphs
    determine the encoding on every admissible finite presentation. -/
theorem Algebra.pack_eq {k : Kind} {r : Roles} (a b : Algebra M k r)
    {xs : Rows M.Val} (good : Usable M k xs) : a.pack xs = b.pack xs := by
  induction xs with
  | nil => exact (a.unit _).mp ((b.unit _).mpr rfl)
  | cons e xs ih =>
    obtain ⟨x,y⟩ := e
    obtain ⟨ready,valid⟩ := good
    obtain ⟨hx,hy,same⟩ := ready (x,y) (.head _)
    have first : Ready k (M.carrier item) [(x,y)] := by
      intro e he
      rw [List.mem_singleton.mp he]
      exact ⟨hx,hy,same⟩
    have rest : Ready k (M.carrier item) xs := fun e he => ready e (.tail _ he)
    have parts := Valid.parts (xs := [(x,y)]) (ys := xs) valid
    have front : a.pack [(x,y)] = b.pack [(x,y)] := by
      by_cases isMap : k = .map
      · exact (a.binding isMap x y hx hy _).mp ((b.binding isMap x y hx hy _).mpr rfl)
      · have eq : x = y := same isMap
        subst y
        exact (a.single isMap x hx _).mp ((b.single isMap x hx _).mpr rfl)
    have rel := (b.join [(x,y)] xs first rest parts.1 parts.2 _).mpr ⟨valid,rfl⟩
    rw [← front,← ih ⟨rest,parts.2⟩] at rel
    exact ((a.join [(x,y)] xs first rest parts.1 parts.2 _).mp rel).2

end Collections
end KoreLean.Builtin
