import KoreLean.Proofs.Parser.SourceRefusal
import KoreLean.Proofs.Parser.Junction
import KoreLean.Proofs.Parser.PartialSort

/-! Scanner and parser round trips for printed strings through requests.
The syntactic guards exclude raw trees that cannot be written as distinct
KORE texts. The source grammar and surface validity are separate. An
accepted surface request entails both grammar membership and the checks
on a written associative head that can disappear during desugaring. -/
