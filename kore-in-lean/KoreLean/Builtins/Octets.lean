import KoreLean.Builtins.Octets.Conversions
import KoreLean.Builtins.Octets.Editing
import KoreLean.Builtins.Octets.Encodings

namespace KoreLean.Builtin

namespace Octets

open Collections.Reader (stringCodec)

inductive Extension where
  | memset | decode | encode

def Extension.shaped : Extension → Text.Shaped
  | .memset => ⟨Octets.memset⟩
  | .decode => ⟨Octets.decode⟩
  | .encode => ⟨Octets.encode⟩

structure Laws (sig : Signature) (c : Choice) (M : Model) : Prop where
  index : HookIndex sig
  bytes : Interprets Bytes.domain sig M
  ints : Interprets integers sig M
  texts : Interprets strings sig M
  stringOfBytes : byteString.Law sig c M
  bytesOfString : stringBytes.Law sig c M
  hexadecimal : hex.Law sig c M
  padding : ∀ side, (pad side).Law sig c M
  replaceAt : replace.Law sig c M
  extensions : ∀ op : Extension, op.shaped.rule.Law sig c M

def replaceArgs : Literal.Decoder replacement := .cons Bytes.codec (.cons Bytes.intCodec Bytes.one)
def memsetArgs : Literal.Decoder filling :=
  .cons Bytes.codec (.cons Bytes.intCodec (.cons Bytes.intCodec Text.intArg))

def padEntry (side : Side) : Text.Entry Laws :=
  (pad side).entry Bytes.range Bytes.codec (padAnswer byteLimit side)
    (fun _ _ _ h => ⟨h.padding side,⟨h.bytes,h.ints,h.ints,trivial⟩,h.bytes⟩)

def entries : List (Text.Entry Laws) :=
  [byteString.entry (T := Laws) Bytes.one stringCodec byteStringAnswer
    (fun _ _ _ h => ⟨h.stringOfBytes,⟨h.bytes,trivial⟩,h.texts⟩),
   stringBytes.entry (T := Laws) Text.textArg Bytes.codec stringBytesAnswer
    (fun _ _ _ h => ⟨h.bytesOfString,⟨h.texts,trivial⟩,h.bytes⟩),
   hex.entry (T := Laws) Bytes.one stringCodec hexAnswer
    (fun _ _ _ h => ⟨h.hexadecimal,⟨h.bytes,trivial⟩,h.texts⟩),
   padEntry .left, padEntry .right,
   replace.entry (T := Laws) replaceArgs Bytes.codec replaceAnswer
    (fun _ _ _ h => ⟨h.replaceAt,⟨h.bytes,h.ints,h.bytes,trivial⟩,h.bytes⟩),
   memset.entry (T := Laws) memsetArgs Bytes.codec memsetAnswer
    (fun _ _ _ h => ⟨h.extensions .memset,⟨h.bytes,h.ints,h.ints,h.ints,trivial⟩,h.bytes⟩),
   decode.entry (T := Laws) (.cons stringCodec Bytes.one) stringCodec decodeAnswer
    (fun _ _ _ h => ⟨h.extensions .decode,⟨h.texts,h.bytes,trivial⟩,h.texts⟩),
   encode.entry (T := Laws) Text.twoTexts Bytes.codec encodeAnswer
    (fun _ _ _ h => ⟨h.extensions .encode,⟨h.texts,h.texts,trivial⟩,h.bytes⟩)]

def operations : Plugin := ⟨Laws, Text.dispatch entries⟩

theorem operations_sound : operations.Sound :=
  Text.dispatch_sound (T := Laws) (fun _ _ _ h => h.index) entries

end Octets

def octetsPlugin : Plugin := Octets.wordsPlugin.combine Octets.operations

theorem octetsPlugin_sound : octetsPlugin.Sound :=
  Plugin.combine_sound Octets.wordsPlugin_sound Octets.operations_sound

end KoreLean.Builtin
