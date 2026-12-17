import KoreLean.Builtins.Text.Occurrences

/-! String operations used by the native evaluator at 1d0c55af.
    The scalar plugin already supplies equality and concatenation.
    All represented strings are finite sequences of Unicode scalars. -/

namespace KoreLean.Builtin

namespace Text

open Literal (Decoder)
open Collections.Reader (stringCodec boolCodec)

/-- A rule with its shape, so that rules of several shapes share one law. -/
structure Shaped where
  {profile : Literal.Profile}
  {domain : Domain}
  rule : Rule profile domain

inductive Extension where
  | rfind | rfindChar | findChar | count | replace | replaceAll | replaceFirst | tokenInt

def Extension.shaped : Extension → Shaped
  | .rfind => ⟨rfindRule⟩
  | .rfindChar => ⟨rfindCharRule⟩
  | .findChar => ⟨findCharRule⟩
  | .count => ⟨countRule⟩
  | .replace => ⟨replaceRule⟩
  | .replaceAll => ⟨replaceAllRule⟩
  | .replaceFirst => ⟨replaceFirstRule⟩
  | .tokenInt => ⟨tokenIntRule⟩

structure Laws (sig : Signature) (choice : Choice) (M : Model) : Prop where
  index : HookIndex sig
  texts : Interprets strings sig M
  ints : Interprets integers sig M
  bools : Interprets booleans sig M
  length : lengthRule.Law sig choice M
  find : findRule.Law sig choice M
  ord : ordRule.Law sig choice M
  chr : chrRule.Law sig choice M
  slice : sliceRule.Law sig choice M
  compare : ∀ op, (compareRule op).Law sig choice M
  toInt : stringIntRule.Law sig choice M
  ofInt : intStringRule.Law sig choice M
  extensions : ∀ op : Extension, op.shaped.rule.Law sig choice M

def textArg : Decoder str := .cons stringCodec .nil
def intArg : Decoder num := .cons Bytes.intCodec .nil
def twoTexts : Decoder pair := .cons stringCodec textArg
def sliceArgs : Decoder substring := .cons stringCodec (.cons Bytes.intCodec intArg)
def findArgs : Decoder searching := .cons stringCodec (.cons stringCodec intArg)
def threeTexts : Decoder triple := .cons stringCodec twoTexts
def replaceArgs : Decoder counted := .cons stringCodec (.cons stringCodec (.cons stringCodec intArg))

def comparisonEntry (op : Comparison) : Entry Laws :=
  (compareRule op).entry twoTexts boolCodec (compareAnswer op)
    (fun _ _ _ h => ⟨h.compare op, ⟨h.texts,h.texts,trivial⟩, h.bools⟩)

def entries : List (Entry Laws) :=
  [lengthRule.entry (T := Laws) textArg Bytes.intCodec lengthAnswer
    (fun _ _ _ h => ⟨h.length, ⟨h.texts,trivial⟩, h.ints⟩),
   findRule.entry (T := Laws) findArgs Bytes.intCodec findAnswer
    (fun _ _ _ h => ⟨h.find, ⟨h.texts,h.texts,h.ints,trivial⟩, h.ints⟩),
   ordRule.entry (T := Laws) textArg Bytes.intCodec ordAnswer
    (fun _ _ _ h => ⟨h.ord, ⟨h.texts,trivial⟩, h.ints⟩),
   chrRule.entry (T := Laws) intArg stringCodec chrAnswer
    (fun _ _ _ h => ⟨h.chr, ⟨h.ints,trivial⟩, h.texts⟩),
   sliceRule.entry (T := Laws) sliceArgs stringCodec sliceAnswer
    (fun _ _ _ h => ⟨h.slice, ⟨h.texts,h.ints,h.ints,trivial⟩, h.texts⟩),
   stringIntRule.entry (T := Laws) textArg Bytes.intCodec stringIntAnswer
    (fun _ _ _ h => ⟨h.toInt, ⟨h.texts,trivial⟩, h.ints⟩),
   intStringRule.entry (T := Laws) intArg stringCodec intStringAnswer
    (fun _ _ _ h => ⟨h.ofInt, ⟨h.ints,trivial⟩, h.texts⟩),
   rfindRule.entry (T := Laws) findArgs Bytes.intCodec rfindAnswer
    (fun _ _ _ h => ⟨h.extensions .rfind, ⟨h.texts,h.texts,h.ints,trivial⟩, h.ints⟩),
   rfindCharRule.entry (T := Laws) findArgs Bytes.intCodec rfindCharAnswer
    (fun _ _ _ h => ⟨h.extensions .rfindChar, ⟨h.texts,h.texts,h.ints,trivial⟩, h.ints⟩),
   findCharRule.entry (T := Laws) findArgs Bytes.intCodec findCharAnswer
    (fun _ _ _ h => ⟨h.extensions .findChar, ⟨h.texts,h.texts,h.ints,trivial⟩, h.ints⟩),
   countRule.entry (T := Laws) twoTexts Bytes.intCodec countAnswer
    (fun _ _ _ h => ⟨h.extensions .count, ⟨h.texts,h.texts,trivial⟩, h.ints⟩),
   replaceRule.entry (T := Laws) replaceArgs stringCodec replaceAnswer
    (fun _ _ _ h => ⟨h.extensions .replace, ⟨h.texts,h.texts,h.texts,h.ints,trivial⟩, h.texts⟩),
   replaceAllRule.entry (T := Laws) threeTexts stringCodec replaceAllAnswer
    (fun _ _ _ h => ⟨h.extensions .replaceAll, ⟨h.texts,h.texts,h.texts,trivial⟩, h.texts⟩),
   replaceFirstRule.entry (T := Laws) threeTexts stringCodec replaceFirstAnswer
    (fun _ _ _ h => ⟨h.extensions .replaceFirst, ⟨h.texts,h.texts,h.texts,trivial⟩, h.texts⟩),
   tokenIntRule.entry (T := Laws) textArg Bytes.intCodec tokenIntAnswer
    (fun _ _ _ h => ⟨h.extensions .tokenInt, ⟨h.texts,trivial⟩, h.ints⟩),
   comparisonEntry .ne, comparisonEntry .lt, comparisonEntry .le,
   comparisonEntry .gt, comparisonEntry .ge]

def operations : Plugin := ⟨Laws, dispatch entries⟩

theorem operations_sound : operations.Sound :=
  dispatch_sound (T := Laws) (fun _ _ _ h => h.index) entries

end Text

def textPlugin : Plugin := Text.tokenPlugin.combine Text.operations
def textHost : Host := textPlugin.host

theorem textPlugin_sound : textPlugin.Sound :=
  Plugin.combine_sound Text.tokenPlugin_sound Text.operations_sound

end KoreLean.Builtin
