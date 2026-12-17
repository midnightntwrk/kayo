import KoreLean.Builtins.TokenConversions
import KoreLean.Builtins.ScalarProof
import KoreLean.Builtins.Collections
import KoreLean.Builtins.Bytes
import KoreLean.Builtins.RangeMap
import KoreLean.Builtins.MInt
import KoreLean.Builtins.Float
import KoreLean.Builtins.Text

namespace KoreLean.Builtin

def extensions : Plugin :=
  Text.tokenPlugin.combine (Text.operations.combine
    (Substitution.plugin.combine TokenConversions.plugin))

theorem extensions_sound : extensions.Sound :=
  Plugin.combine_sound Text.tokenPlugin_sound (Plugin.combine_sound Text.operations_sound
    (Plugin.combine_sound Substitution.plugin_sound TokenConversions.plugin_sound))

/-- Keep the host and the model assumptions paired at the composition site.
    A plugin that recognizes an undefined call has priority over fallback. -/
def defaultPlugin : Plugin :=
  scalarPlugin.combine (bytesPlugin.combine (collectionsPlugin.combine
    (rangeMapPlugin.combine (mintPlugin.combine (floatPlugin.combine extensions)))))

def defaultHost : Host := defaultPlugin.host

theorem defaultPlugin_sound : defaultPlugin.Sound :=
  Plugin.combine_sound scalarPlugin_sound (Plugin.combine_sound bytesPlugin_sound
    (Plugin.combine_sound collectionsPlugin_sound (Plugin.combine_sound rangeMapPlugin_sound
      (Plugin.combine_sound mintPlugin_sound
        (Plugin.combine_sound floatPlugin_sound extensions_sound)))))

theorem default_scalars {sig : Signature} {choice : Choice} {M : Model}
    (h : defaultPlugin.spec sig choice M) : ScalarLaws sig M :=
  h.1

theorem default_words {sig : Signature} {choice : Choice} {M : Model}
    (h : defaultPlugin.spec sig choice M) : MInt.Laws sig choice M :=
  h.2.2.2.2.1

theorem default_floats {sig : Signature} {choice : Choice} {M : Model}
    (h : defaultPlugin.spec sig choice M) : BinaryFloat.Laws sig choice M :=
  h.2.2.2.2.2.1

theorem default_tokens {sig : Signature} {choice : Choice} {M : Model}
    (h : defaultPlugin.spec sig choice M) : Text.TokenLaws sig choice M :=
  h.2.2.2.2.2.2.1

theorem default_vars {sig : Signature} {choice : Choice} {M : Model}
    (h : defaultPlugin.spec sig choice M) : Interprets Substitution.domain sig M :=
  h.2.2.2.2.2.2.2.2.1.2.tokens

end KoreLean.Builtin
