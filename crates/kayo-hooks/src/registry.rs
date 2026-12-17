//! Single-source builtin hook descriptor table for the Reference-K 7.1.337 hook set.

use serde::{Deserialize, Serialize};

/// Dense identifier indexing directly into [`HOOK_REGISTRY`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct HookId(pub u16);

/// High-level hook domain grouping.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum HookDomain {
    /// Arbitrary-precision integers (`INT.*`).
    Int,
    /// Booleans (`BOOL.*`).
    Bool,
    /// Arbitrary-precision IEEE floats (`FLOAT.*`).
    Float,
    /// Unicode strings and string buffers (`STRING.*`, `BUFFER.*`).
    String,
    /// Byte arrays (`BYTES.*`).
    Bytes,
    /// Collections (`LIST.*`, `SET.*`, `MAP.*`, `RANGEMAP.*`).
    Collection,
    /// Structural equality, core K sorts, and reflection (`KEQUAL.*`, `KREFLECTION.*`, `K.*`).
    Reflection,
    /// Cryptographic primitives (`KRYPTO.*`, `HASH.*`, `SECP256K1.*`).
    Crypto,
    /// JSON encoding and decoding (`JSON.*`).
    Json,
    /// Fixed-width machine integers (`MINT.*`).
    MInt,
    /// Console, file, process, and timer I/O (`IO.*`, `TIMER.*`).
    Io,
    /// Identifier and variable token sorts (`ID.*`, `KVAR.*`).
    Id,
    /// Capture-avoiding substitution and meta-unification (`SUBSTITUTION.*`, `UNIFICATION.*`).
    Substitution,
    /// Exact rational arithmetic (`RAT.*`).
    Rat,
    /// Foreign-function interface (`FFI.*`).
    Ffi,
    /// External WebAssembly guest hooks.
    GuestWasm,
}

/// Purity classification of a builtin hook.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum HookPurity {
    /// Pure, deterministic function of its arguments.
    Pure,
    /// Impure or effectful hook (I/O, randomness, UUID, environment inspection, substitution).
    Impure,
}

/// Static metadata describing one builtin hook.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct HookDescriptor {
    /// Dense table identifier matching the entry's index in [`HOOK_REGISTRY`].
    pub id: HookId,
    /// Canonical KORE hook attribute name (for example `INT.add`).
    pub canonical_name: &'static str,
    /// Domain family.
    pub domain: HookDomain,
    /// Expected number of arguments.
    pub arity: u8,
    /// Whether the hook is total over all well-sorted inputs.
    pub is_total: bool,
    /// Whether the hook is pure or impure.
    pub purity: HookPurity,
}

impl HookDescriptor {
    /// Returns `true` when this hook is pure.
    #[must_use]
    pub const fn is_pure(self) -> bool {
        matches!(self.purity, HookPurity::Pure)
    }
}

const fn entry(
    id: u16,
    canonical_name: &'static str,
    domain: HookDomain,
    arity: u8,
    is_total: bool,
    purity: HookPurity,
) -> HookDescriptor {
    HookDescriptor {
        id: HookId(id),
        canonical_name,
        domain,
        arity,
        is_total,
        purity,
    }
}

/// Complete, lexicographically sorted Reference-K 7.1.337 builtin hook descriptor table.
pub const HOOK_REGISTRY: &[HookDescriptor] = &[
    entry(0, "BOOL.Bool", HookDomain::Bool, 0, true, HookPurity::Pure),
    entry(1, "BOOL.and", HookDomain::Bool, 2, true, HookPurity::Pure),
    entry(2, "BOOL.andThen", HookDomain::Bool, 2, true, HookPurity::Pure),
    entry(3, "BOOL.eq", HookDomain::Bool, 2, true, HookPurity::Pure),
    entry(4, "BOOL.implies", HookDomain::Bool, 2, true, HookPurity::Pure),
    entry(5, "BOOL.ne", HookDomain::Bool, 2, true, HookPurity::Pure),
    entry(6, "BOOL.not", HookDomain::Bool, 1, true, HookPurity::Pure),
    entry(7, "BOOL.or", HookDomain::Bool, 2, true, HookPurity::Pure),
    entry(8, "BOOL.orElse", HookDomain::Bool, 2, true, HookPurity::Pure),
    entry(9, "BOOL.xor", HookDomain::Bool, 2, true, HookPurity::Pure),
    entry(10, "BUFFER.StringBuffer", HookDomain::String, 0, true, HookPurity::Pure),
    entry(11, "BUFFER.concat", HookDomain::String, 2, true, HookPurity::Pure),
    entry(12, "BUFFER.empty", HookDomain::String, 0, true, HookPurity::Impure),
    entry(13, "BUFFER.toString", HookDomain::String, 1, true, HookPurity::Pure),
    entry(14, "BYTES.Bytes", HookDomain::Bytes, 0, true, HookPurity::Pure),
    entry(15, "BYTES.bytes2hex", HookDomain::Bytes, 1, true, HookPurity::Pure),
    entry(16, "BYTES.bytes2int", HookDomain::Bytes, 3, true, HookPurity::Pure),
    entry(17, "BYTES.bytes2string", HookDomain::Bytes, 1, true, HookPurity::Pure),
    entry(18, "BYTES.concat", HookDomain::Bytes, 2, true, HookPurity::Pure),
    entry(19, "BYTES.decodeBytes", HookDomain::Bytes, 2, false, HookPurity::Pure),
    entry(20, "BYTES.empty", HookDomain::Bytes, 0, true, HookPurity::Pure),
    entry(21, "BYTES.encodeBytes", HookDomain::Bytes, 2, false, HookPurity::Pure),
    entry(22, "BYTES.get", HookDomain::Bytes, 2, false, HookPurity::Pure),
    entry(23, "BYTES.getMInt", HookDomain::Bytes, 2, false, HookPurity::Pure),
    entry(24, "BYTES.int2bytes", HookDomain::Bytes, 3, true, HookPurity::Pure),
    entry(25, "BYTES.length", HookDomain::Bytes, 1, true, HookPurity::Pure),
    entry(26, "BYTES.lengthMInt", HookDomain::Bytes, 1, true, HookPurity::Pure),
    entry(27, "BYTES.memset", HookDomain::Bytes, 4, false, HookPurity::Pure),
    entry(28, "BYTES.padLeft", HookDomain::Bytes, 3, false, HookPurity::Pure),
    entry(29, "BYTES.padLeftMInt", HookDomain::Bytes, 3, false, HookPurity::Pure),
    entry(30, "BYTES.padRight", HookDomain::Bytes, 3, false, HookPurity::Pure),
    entry(31, "BYTES.padRightMInt", HookDomain::Bytes, 3, false, HookPurity::Pure),
    entry(32, "BYTES.replaceAt", HookDomain::Bytes, 3, false, HookPurity::Pure),
    entry(33, "BYTES.replaceAtMInt", HookDomain::Bytes, 3, false, HookPurity::Pure),
    entry(34, "BYTES.reverse", HookDomain::Bytes, 1, true, HookPurity::Pure),
    entry(35, "BYTES.string2bytes", HookDomain::Bytes, 1, true, HookPurity::Pure),
    entry(36, "BYTES.substr", HookDomain::Bytes, 3, false, HookPurity::Pure),
    entry(37, "BYTES.substrMInt", HookDomain::Bytes, 3, false, HookPurity::Pure),
    entry(38, "BYTES.update", HookDomain::Bytes, 3, false, HookPurity::Pure),
    entry(39, "BYTES.updateMInt", HookDomain::Bytes, 3, false, HookPurity::Pure),
    entry(40, "FFI.address", HookDomain::Ffi, 1, false, HookPurity::Impure),
    entry(41, "FFI.alloc", HookDomain::Ffi, 3, false, HookPurity::Impure),
    entry(42, "FFI.bytes_address", HookDomain::Ffi, 1, false, HookPurity::Impure),
    entry(43, "FFI.call", HookDomain::Ffi, 4, false, HookPurity::Impure),
    entry(44, "FFI.call_variadic", HookDomain::Ffi, 5, false, HookPurity::Impure),
    entry(45, "FFI.free", HookDomain::Ffi, 1, false, HookPurity::Impure),
    entry(46, "FFI.read", HookDomain::Ffi, 2, false, HookPurity::Impure),
    entry(47, "FFI.write", HookDomain::Ffi, 2, false, HookPurity::Impure),
    entry(48, "FLOAT.Float", HookDomain::Float, 0, true, HookPurity::Pure),
    entry(49, "FLOAT.abs", HookDomain::Float, 1, true, HookPurity::Pure),
    entry(50, "FLOAT.acos", HookDomain::Float, 1, false, HookPurity::Pure),
    entry(51, "FLOAT.add", HookDomain::Float, 2, false, HookPurity::Pure),
    entry(52, "FLOAT.asin", HookDomain::Float, 1, false, HookPurity::Pure),
    entry(53, "FLOAT.atan", HookDomain::Float, 1, true, HookPurity::Pure),
    entry(54, "FLOAT.atan2", HookDomain::Float, 2, false, HookPurity::Pure),
    entry(55, "FLOAT.ceil", HookDomain::Float, 1, true, HookPurity::Pure),
    entry(56, "FLOAT.cos", HookDomain::Float, 1, true, HookPurity::Pure),
    entry(57, "FLOAT.div", HookDomain::Float, 2, false, HookPurity::Pure),
    entry(58, "FLOAT.eq", HookDomain::Float, 2, false, HookPurity::Pure),
    entry(59, "FLOAT.exp", HookDomain::Float, 1, true, HookPurity::Pure),
    entry(60, "FLOAT.exponent", HookDomain::Float, 1, true, HookPurity::Pure),
    entry(61, "FLOAT.exponentBits", HookDomain::Float, 1, true, HookPurity::Pure),
    entry(62, "FLOAT.float2int", HookDomain::Float, 1, true, HookPurity::Pure),
    entry(63, "FLOAT.floor", HookDomain::Float, 1, true, HookPurity::Pure),
    entry(64, "FLOAT.ge", HookDomain::Float, 2, false, HookPurity::Pure),
    entry(65, "FLOAT.gt", HookDomain::Float, 2, false, HookPurity::Pure),
    entry(66, "FLOAT.int2float", HookDomain::Float, 3, false, HookPurity::Pure),
    entry(67, "FLOAT.isNaN", HookDomain::Float, 1, true, HookPurity::Pure),
    entry(68, "FLOAT.le", HookDomain::Float, 2, false, HookPurity::Pure),
    entry(69, "FLOAT.log", HookDomain::Float, 1, false, HookPurity::Pure),
    entry(70, "FLOAT.lt", HookDomain::Float, 2, false, HookPurity::Pure),
    entry(71, "FLOAT.max", HookDomain::Float, 2, false, HookPurity::Pure),
    entry(72, "FLOAT.maxValue", HookDomain::Float, 2, false, HookPurity::Pure),
    entry(73, "FLOAT.min", HookDomain::Float, 2, false, HookPurity::Pure),
    entry(74, "FLOAT.minValue", HookDomain::Float, 2, false, HookPurity::Pure),
    entry(75, "FLOAT.mul", HookDomain::Float, 2, false, HookPurity::Pure),
    entry(76, "FLOAT.neg", HookDomain::Float, 1, true, HookPurity::Pure),
    entry(77, "FLOAT.pow", HookDomain::Float, 2, false, HookPurity::Pure),
    entry(78, "FLOAT.precision", HookDomain::Float, 1, true, HookPurity::Pure),
    entry(79, "FLOAT.rat2float", HookDomain::Float, 4, false, HookPurity::Pure),
    entry(80, "FLOAT.rem", HookDomain::Float, 2, false, HookPurity::Pure),
    entry(81, "FLOAT.root", HookDomain::Float, 2, false, HookPurity::Pure),
    entry(82, "FLOAT.round", HookDomain::Float, 3, false, HookPurity::Pure),
    entry(83, "FLOAT.sign", HookDomain::Float, 1, true, HookPurity::Pure),
    entry(84, "FLOAT.sin", HookDomain::Float, 1, true, HookPurity::Pure),
    entry(85, "FLOAT.sub", HookDomain::Float, 2, false, HookPurity::Pure),
    entry(86, "FLOAT.tan", HookDomain::Float, 1, false, HookPurity::Pure),
    entry(87, "FLOAT.trunc", HookDomain::Float, 1, true, HookPurity::Pure),
    entry(88, "HASH.keccak256", HookDomain::Crypto, 1, true, HookPurity::Pure),
    entry(89, "HASH.ripemd160", HookDomain::Crypto, 1, true, HookPurity::Pure),
    entry(90, "HASH.sha256", HookDomain::Crypto, 1, true, HookPurity::Pure),
    entry(91, "HASH.sha3_256", HookDomain::Crypto, 1, true, HookPurity::Pure),
    entry(92, "ID.Id", HookDomain::Id, 0, true, HookPurity::Pure),
    entry(93, "ID.string2token", HookDomain::Id, 1, true, HookPurity::Pure),
    entry(94, "ID.token2string", HookDomain::Id, 1, true, HookPurity::Pure),
    entry(95, "INT.Int", HookDomain::Int, 0, true, HookPurity::Pure),
    entry(96, "INT.abs", HookDomain::Int, 1, true, HookPurity::Pure),
    entry(97, "INT.add", HookDomain::Int, 2, true, HookPurity::Pure),
    entry(98, "INT.and", HookDomain::Int, 2, true, HookPurity::Pure),
    entry(99, "INT.bitRange", HookDomain::Int, 3, false, HookPurity::Pure),
    entry(100, "INT.ediv", HookDomain::Int, 2, false, HookPurity::Pure),
    entry(101, "INT.emod", HookDomain::Int, 2, false, HookPurity::Pure),
    entry(102, "INT.eq", HookDomain::Int, 2, true, HookPurity::Pure),
    entry(103, "INT.ge", HookDomain::Int, 2, true, HookPurity::Pure),
    entry(104, "INT.gt", HookDomain::Int, 2, true, HookPurity::Pure),
    entry(105, "INT.le", HookDomain::Int, 2, true, HookPurity::Pure),
    entry(106, "INT.log2", HookDomain::Int, 1, false, HookPurity::Pure),
    entry(107, "INT.lt", HookDomain::Int, 2, true, HookPurity::Pure),
    entry(108, "INT.max", HookDomain::Int, 2, true, HookPurity::Pure),
    entry(109, "INT.min", HookDomain::Int, 2, true, HookPurity::Pure),
    entry(110, "INT.mul", HookDomain::Int, 2, true, HookPurity::Pure),
    entry(111, "INT.ne", HookDomain::Int, 2, true, HookPurity::Pure),
    entry(112, "INT.not", HookDomain::Int, 1, true, HookPurity::Pure),
    entry(113, "INT.or", HookDomain::Int, 2, true, HookPurity::Pure),
    entry(114, "INT.pow", HookDomain::Int, 2, false, HookPurity::Pure),
    entry(115, "INT.powmod", HookDomain::Int, 3, false, HookPurity::Pure),
    entry(116, "INT.rand", HookDomain::Int, 1, false, HookPurity::Impure),
    entry(117, "INT.shl", HookDomain::Int, 2, false, HookPurity::Pure),
    entry(118, "INT.shr", HookDomain::Int, 2, false, HookPurity::Pure),
    entry(119, "INT.signExtendBitRange", HookDomain::Int, 3, false, HookPurity::Pure),
    entry(120, "INT.srand", HookDomain::Int, 1, false, HookPurity::Impure),
    entry(121, "INT.sub", HookDomain::Int, 2, true, HookPurity::Pure),
    entry(122, "INT.tdiv", HookDomain::Int, 2, false, HookPurity::Pure),
    entry(123, "INT.tmod", HookDomain::Int, 2, false, HookPurity::Pure),
    entry(124, "INT.xor", HookDomain::Int, 2, true, HookPurity::Pure),
    entry(125, "IO.accept", HookDomain::Io, 1, false, HookPurity::Impure),
    entry(126, "IO.close", HookDomain::Io, 1, false, HookPurity::Impure),
    entry(127, "IO.getc", HookDomain::Io, 1, false, HookPurity::Impure),
    entry(128, "IO.lock", HookDomain::Io, 2, false, HookPurity::Impure),
    entry(129, "IO.log", HookDomain::Io, 2, true, HookPurity::Impure),
    entry(130, "IO.logString", HookDomain::Io, 1, true, HookPurity::Impure),
    entry(131, "IO.mkstemp", HookDomain::Io, 1, false, HookPurity::Impure),
    entry(132, "IO.open", HookDomain::Io, 2, false, HookPurity::Impure),
    entry(133, "IO.putc", HookDomain::Io, 2, false, HookPurity::Impure),
    entry(134, "IO.read", HookDomain::Io, 2, false, HookPurity::Impure),
    entry(135, "IO.remove", HookDomain::Io, 1, true, HookPurity::Impure),
    entry(136, "IO.seek", HookDomain::Io, 2, false, HookPurity::Impure),
    entry(137, "IO.seekEnd", HookDomain::Io, 2, false, HookPurity::Impure),
    entry(138, "IO.shutdownWrite", HookDomain::Io, 1, false, HookPurity::Impure),
    entry(139, "IO.system", HookDomain::Io, 1, false, HookPurity::Impure),
    entry(140, "IO.tell", HookDomain::Io, 1, false, HookPurity::Impure),
    entry(141, "IO.time", HookDomain::Io, 0, false, HookPurity::Impure),
    entry(142, "IO.traceTerm", HookDomain::Io, 1, true, HookPurity::Impure),
    entry(143, "IO.unlock", HookDomain::Io, 2, false, HookPurity::Impure),
    entry(144, "IO.write", HookDomain::Io, 2, false, HookPurity::Impure),
    entry(145, "JSON.isValid", HookDomain::Json, 1, true, HookPurity::Pure),
    entry(146, "JSON.json2string", HookDomain::Json, 1, false, HookPurity::Pure),
    entry(147, "JSON.parse", HookDomain::Json, 1, false, HookPurity::Pure),
    entry(148, "JSON.string2json", HookDomain::Json, 1, false, HookPurity::Pure),
    entry(149, "JSON.unparse", HookDomain::Json, 1, false, HookPurity::Pure),
    entry(150, "K.K", HookDomain::Reflection, 0, true, HookPurity::Pure),
    entry(151, "K.KItem", HookDomain::Reflection, 0, true, HookPurity::Pure),
    entry(152, "KEQUAL.eq", HookDomain::Reflection, 2, true, HookPurity::Pure),
    entry(153, "KEQUAL.ite", HookDomain::Reflection, 3, true, HookPurity::Pure),
    entry(154, "KEQUAL.ne", HookDomain::Reflection, 2, true, HookPurity::Pure),
    entry(155, "KREFLECTION.argv", HookDomain::Reflection, 0, false, HookPurity::Impure),
    entry(156, "KREFLECTION.configuration", HookDomain::Reflection, 0, false, HookPurity::Impure),
    entry(157, "KREFLECTION.fresh", HookDomain::Reflection, 1, false, HookPurity::Impure),
    entry(158, "KREFLECTION.getKLabel", HookDomain::Reflection, 1, false, HookPurity::Pure),
    entry(159, "KREFLECTION.getenv", HookDomain::Reflection, 1, false, HookPurity::Impure),
    entry(160, "KREFLECTION.kompiledDir", HookDomain::Reflection, 0, false, HookPurity::Impure),
    entry(161, "KREFLECTION.printKORE", HookDomain::Reflection, 1, false, HookPurity::Pure),
    entry(162, "KREFLECTION.sort", HookDomain::Reflection, 1, false, HookPurity::Pure),
    entry(163, "KRYPTO.blake2b256", HookDomain::Crypto, 1, true, HookPurity::Pure),
    entry(164, "KRYPTO.blake2b256raw", HookDomain::Crypto, 1, true, HookPurity::Pure),
    entry(165, "KRYPTO.blake2compress", HookDomain::Crypto, 1, false, HookPurity::Pure),
    entry(166, "KRYPTO.bls12G1Add", HookDomain::Crypto, 2, false, HookPurity::Pure),
    entry(167, "KRYPTO.bls12G1InSubgroup", HookDomain::Crypto, 1, false, HookPurity::Pure),
    entry(168, "KRYPTO.bls12G1Msm", HookDomain::Crypto, 2, false, HookPurity::Pure),
    entry(169, "KRYPTO.bls12G1Mul", HookDomain::Crypto, 2, false, HookPurity::Pure),
    entry(170, "KRYPTO.bls12G1OnCurve", HookDomain::Crypto, 1, false, HookPurity::Pure),
    entry(171, "KRYPTO.bls12G2Add", HookDomain::Crypto, 2, false, HookPurity::Pure),
    entry(172, "KRYPTO.bls12G2InSubgroup", HookDomain::Crypto, 1, false, HookPurity::Pure),
    entry(173, "KRYPTO.bls12G2Msm", HookDomain::Crypto, 2, false, HookPurity::Pure),
    entry(174, "KRYPTO.bls12G2Mul", HookDomain::Crypto, 2, false, HookPurity::Pure),
    entry(175, "KRYPTO.bls12G2OnCurve", HookDomain::Crypto, 1, false, HookPurity::Pure),
    entry(176, "KRYPTO.bls12MapFp2ToG2", HookDomain::Crypto, 2, false, HookPurity::Pure),
    entry(177, "KRYPTO.bls12MapFpToG1", HookDomain::Crypto, 1, false, HookPurity::Pure),
    entry(178, "KRYPTO.bls12PairingCheck", HookDomain::Crypto, 2, false, HookPurity::Pure),
    entry(179, "KRYPTO.bn128add", HookDomain::Crypto, 2, false, HookPurity::Pure),
    entry(180, "KRYPTO.bn128ate", HookDomain::Crypto, 2, false, HookPurity::Pure),
    entry(181, "KRYPTO.bn128g2valid", HookDomain::Crypto, 1, true, HookPurity::Pure),
    entry(182, "KRYPTO.bn128mul", HookDomain::Crypto, 2, false, HookPurity::Pure),
    entry(183, "KRYPTO.bn128valid", HookDomain::Crypto, 1, true, HookPurity::Pure),
    entry(184, "KRYPTO.ecdsaPubKey", HookDomain::Crypto, 1, false, HookPurity::Pure),
    entry(185, "KRYPTO.ecdsaRecover", HookDomain::Crypto, 4, false, HookPurity::Pure),
    entry(186, "KRYPTO.ecdsaSign", HookDomain::Crypto, 2, false, HookPurity::Pure),
    entry(187, "KRYPTO.ed25519verify", HookDomain::Crypto, 3, false, HookPurity::Pure),
    entry(188, "KRYPTO.keccak256", HookDomain::Crypto, 1, true, HookPurity::Pure),
    entry(189, "KRYPTO.keccak256raw", HookDomain::Crypto, 1, true, HookPurity::Pure),
    entry(190, "KRYPTO.p256verify", HookDomain::Crypto, 1, false, HookPurity::Pure),
    entry(191, "KRYPTO.ripemd160", HookDomain::Crypto, 1, true, HookPurity::Pure),
    entry(192, "KRYPTO.ripemd160raw", HookDomain::Crypto, 1, true, HookPurity::Pure),
    entry(193, "KRYPTO.sha256", HookDomain::Crypto, 1, true, HookPurity::Pure),
    entry(194, "KRYPTO.sha256raw", HookDomain::Crypto, 1, true, HookPurity::Pure),
    entry(195, "KRYPTO.sha3", HookDomain::Crypto, 1, true, HookPurity::Pure),
    entry(196, "KRYPTO.sha3256", HookDomain::Crypto, 1, true, HookPurity::Pure),
    entry(197, "KRYPTO.sha3raw", HookDomain::Crypto, 1, true, HookPurity::Pure),
    entry(198, "KRYPTO.sha512", HookDomain::Crypto, 1, true, HookPurity::Pure),
    entry(199, "KRYPTO.sha512_256", HookDomain::Crypto, 1, true, HookPurity::Pure),
    entry(200, "KRYPTO.sha512_256raw", HookDomain::Crypto, 1, true, HookPurity::Pure),
    entry(201, "KRYPTO.sha512raw", HookDomain::Crypto, 1, true, HookPurity::Pure),
    entry(202, "KRYPTO.verifyKZGProof", HookDomain::Crypto, 4, false, HookPurity::Pure),
    entry(203, "KVAR.KVar", HookDomain::Id, 0, true, HookPurity::Pure),
    entry(204, "LIST.List", HookDomain::Collection, 0, true, HookPurity::Pure),
    entry(205, "LIST.concat", HookDomain::Collection, 2, true, HookPurity::Pure),
    entry(206, "LIST.element", HookDomain::Collection, 1, true, HookPurity::Pure),
    entry(207, "LIST.fill", HookDomain::Collection, 4, false, HookPurity::Pure),
    entry(208, "LIST.get", HookDomain::Collection, 2, false, HookPurity::Pure),
    entry(209, "LIST.getMInt", HookDomain::Collection, 2, false, HookPurity::Pure),
    entry(210, "LIST.in", HookDomain::Collection, 2, true, HookPurity::Pure),
    entry(211, "LIST.make", HookDomain::Collection, 2, false, HookPurity::Pure),
    entry(212, "LIST.push", HookDomain::Collection, 2, true, HookPurity::Pure),
    entry(213, "LIST.range", HookDomain::Collection, 3, false, HookPurity::Pure),
    entry(214, "LIST.size", HookDomain::Collection, 1, true, HookPurity::Pure),
    entry(215, "LIST.sizeMInt", HookDomain::Collection, 1, false, HookPurity::Pure),
    entry(216, "LIST.unit", HookDomain::Collection, 0, true, HookPurity::Pure),
    entry(217, "LIST.update", HookDomain::Collection, 3, false, HookPurity::Pure),
    entry(218, "LIST.updateAll", HookDomain::Collection, 3, false, HookPurity::Pure),
    entry(219, "LIST.updateMInt", HookDomain::Collection, 3, false, HookPurity::Pure),
    entry(220, "MAP.Map", HookDomain::Collection, 0, true, HookPurity::Pure),
    entry(221, "MAP.choice", HookDomain::Collection, 1, false, HookPurity::Pure),
    entry(222, "MAP.concat", HookDomain::Collection, 2, false, HookPurity::Pure),
    entry(223, "MAP.difference", HookDomain::Collection, 2, true, HookPurity::Pure),
    entry(224, "MAP.element", HookDomain::Collection, 2, true, HookPurity::Pure),
    entry(225, "MAP.in_keys", HookDomain::Collection, 2, true, HookPurity::Pure),
    entry(226, "MAP.inclusion", HookDomain::Collection, 2, true, HookPurity::Pure),
    entry(227, "MAP.keys", HookDomain::Collection, 1, true, HookPurity::Pure),
    entry(228, "MAP.keys_list", HookDomain::Collection, 1, false, HookPurity::Pure),
    entry(229, "MAP.lookup", HookDomain::Collection, 2, false, HookPurity::Pure),
    entry(230, "MAP.lookupOrDefault", HookDomain::Collection, 3, true, HookPurity::Pure),
    entry(231, "MAP.remove", HookDomain::Collection, 2, true, HookPurity::Pure),
    entry(232, "MAP.removeAll", HookDomain::Collection, 2, true, HookPurity::Pure),
    entry(233, "MAP.size", HookDomain::Collection, 1, true, HookPurity::Pure),
    entry(234, "MAP.unit", HookDomain::Collection, 0, true, HookPurity::Pure),
    entry(235, "MAP.update", HookDomain::Collection, 3, true, HookPurity::Pure),
    entry(236, "MAP.updateAll", HookDomain::Collection, 2, true, HookPurity::Pure),
    entry(237, "MAP.values", HookDomain::Collection, 1, false, HookPurity::Pure),
    entry(238, "MINT.MInt", HookDomain::MInt, 0, true, HookPurity::Pure),
    entry(239, "MINT.MInt2bytes", HookDomain::MInt, 1, true, HookPurity::Pure),
    entry(240, "MINT.add", HookDomain::MInt, 2, true, HookPurity::Pure),
    entry(241, "MINT.and", HookDomain::MInt, 2, true, HookPurity::Pure),
    entry(242, "MINT.ashr", HookDomain::MInt, 2, false, HookPurity::Pure),
    entry(243, "MINT.bitwidth", HookDomain::MInt, 1, true, HookPurity::Pure),
    entry(244, "MINT.bytes2MInt", HookDomain::MInt, 1, true, HookPurity::Pure),
    entry(245, "MINT.eq", HookDomain::MInt, 2, true, HookPurity::Pure),
    entry(246, "MINT.integer", HookDomain::MInt, 1, true, HookPurity::Pure),
    entry(247, "MINT.literal", HookDomain::MInt, 0, true, HookPurity::Pure),
    entry(248, "MINT.lshr", HookDomain::MInt, 2, false, HookPurity::Pure),
    entry(249, "MINT.mul", HookDomain::MInt, 2, true, HookPurity::Pure),
    entry(250, "MINT.ne", HookDomain::MInt, 2, true, HookPurity::Pure),
    entry(251, "MINT.neg", HookDomain::MInt, 1, true, HookPurity::Pure),
    entry(252, "MINT.not", HookDomain::MInt, 1, true, HookPurity::Pure),
    entry(253, "MINT.or", HookDomain::MInt, 2, true, HookPurity::Pure),
    entry(254, "MINT.pow", HookDomain::MInt, 2, true, HookPurity::Pure),
    entry(255, "MINT.round", HookDomain::MInt, 1, true, HookPurity::Pure),
    entry(256, "MINT.sdiv", HookDomain::MInt, 2, false, HookPurity::Pure),
    entry(257, "MINT.sext", HookDomain::MInt, 1, true, HookPurity::Pure),
    entry(258, "MINT.sge", HookDomain::MInt, 2, true, HookPurity::Pure),
    entry(259, "MINT.sgt", HookDomain::MInt, 2, true, HookPurity::Pure),
    entry(260, "MINT.shl", HookDomain::MInt, 2, false, HookPurity::Pure),
    entry(261, "MINT.sle", HookDomain::MInt, 2, true, HookPurity::Pure),
    entry(262, "MINT.slt", HookDomain::MInt, 2, true, HookPurity::Pure),
    entry(263, "MINT.smax", HookDomain::MInt, 2, true, HookPurity::Pure),
    entry(264, "MINT.smin", HookDomain::MInt, 2, true, HookPurity::Pure),
    entry(265, "MINT.srem", HookDomain::MInt, 2, false, HookPurity::Pure),
    entry(266, "MINT.sub", HookDomain::MInt, 2, true, HookPurity::Pure),
    entry(267, "MINT.svalue", HookDomain::MInt, 1, true, HookPurity::Pure),
    entry(268, "MINT.udiv", HookDomain::MInt, 2, false, HookPurity::Pure),
    entry(269, "MINT.uge", HookDomain::MInt, 2, true, HookPurity::Pure),
    entry(270, "MINT.ugt", HookDomain::MInt, 2, true, HookPurity::Pure),
    entry(271, "MINT.ule", HookDomain::MInt, 2, true, HookPurity::Pure),
    entry(272, "MINT.ult", HookDomain::MInt, 2, true, HookPurity::Pure),
    entry(273, "MINT.umax", HookDomain::MInt, 2, true, HookPurity::Pure),
    entry(274, "MINT.umin", HookDomain::MInt, 2, true, HookPurity::Pure),
    entry(275, "MINT.urem", HookDomain::MInt, 2, false, HookPurity::Pure),
    entry(276, "MINT.uvalue", HookDomain::MInt, 1, true, HookPurity::Pure),
    entry(277, "MINT.xor", HookDomain::MInt, 2, true, HookPurity::Pure),
    entry(278, "RANGEMAP.RangeMap", HookDomain::Collection, 0, true, HookPurity::Pure),
    entry(279, "RANGEMAP.choice", HookDomain::Collection, 1, false, HookPurity::Pure),
    entry(280, "RANGEMAP.concat", HookDomain::Collection, 2, false, HookPurity::Pure),
    entry(281, "RANGEMAP.difference", HookDomain::Collection, 2, true, HookPurity::Pure),
    entry(282, "RANGEMAP.elementRng", HookDomain::Collection, 2, false, HookPurity::Pure),
    entry(283, "RANGEMAP.find_range", HookDomain::Collection, 2, false, HookPurity::Pure),
    entry(284, "RANGEMAP.in_keys", HookDomain::Collection, 2, true, HookPurity::Pure),
    entry(285, "RANGEMAP.inclusion", HookDomain::Collection, 2, true, HookPurity::Pure),
    entry(286, "RANGEMAP.keys", HookDomain::Collection, 1, true, HookPurity::Pure),
    entry(287, "RANGEMAP.keys_list", HookDomain::Collection, 1, false, HookPurity::Pure),
    entry(288, "RANGEMAP.lookup", HookDomain::Collection, 2, false, HookPurity::Pure),
    entry(289, "RANGEMAP.lookupOrDefault", HookDomain::Collection, 3, true, HookPurity::Pure),
    entry(290, "RANGEMAP.removeAll", HookDomain::Collection, 2, false, HookPurity::Pure),
    entry(291, "RANGEMAP.removeRng", HookDomain::Collection, 2, false, HookPurity::Pure),
    entry(292, "RANGEMAP.size", HookDomain::Collection, 1, true, HookPurity::Pure),
    entry(293, "RANGEMAP.unit", HookDomain::Collection, 0, true, HookPurity::Pure),
    entry(294, "RANGEMAP.updateAll", HookDomain::Collection, 2, true, HookPurity::Pure),
    entry(295, "RANGEMAP.updateRng", HookDomain::Collection, 3, false, HookPurity::Pure),
    entry(296, "RANGEMAP.values", HookDomain::Collection, 1, false, HookPurity::Pure),
    entry(297, "RAT.add", HookDomain::Rat, 2, true, HookPurity::Pure),
    entry(298, "RAT.div", HookDomain::Rat, 2, false, HookPurity::Pure),
    entry(299, "RAT.eq", HookDomain::Rat, 2, true, HookPurity::Pure),
    entry(300, "RAT.ge", HookDomain::Rat, 2, true, HookPurity::Pure),
    entry(301, "RAT.gt", HookDomain::Rat, 2, true, HookPurity::Pure),
    entry(302, "RAT.le", HookDomain::Rat, 2, true, HookPurity::Pure),
    entry(303, "RAT.lt", HookDomain::Rat, 2, true, HookPurity::Pure),
    entry(304, "RAT.max", HookDomain::Rat, 2, true, HookPurity::Pure),
    entry(305, "RAT.min", HookDomain::Rat, 2, true, HookPurity::Pure),
    entry(306, "RAT.mul", HookDomain::Rat, 2, true, HookPurity::Pure),
    entry(307, "RAT.ne", HookDomain::Rat, 2, true, HookPurity::Pure),
    entry(308, "RAT.pow", HookDomain::Rat, 2, true, HookPurity::Pure),
    entry(309, "RAT.sub", HookDomain::Rat, 2, true, HookPurity::Pure),
    entry(310, "SECP256K1.ecdsaRecover", HookDomain::Crypto, 4, false, HookPurity::Pure),
    entry(311, "SET.Set", HookDomain::Collection, 0, true, HookPurity::Pure),
    entry(312, "SET.choice", HookDomain::Collection, 1, false, HookPurity::Pure),
    entry(313, "SET.concat", HookDomain::Collection, 2, false, HookPurity::Pure),
    entry(314, "SET.difference", HookDomain::Collection, 2, true, HookPurity::Pure),
    entry(315, "SET.element", HookDomain::Collection, 1, true, HookPurity::Pure),
    entry(316, "SET.in", HookDomain::Collection, 2, true, HookPurity::Pure),
    entry(317, "SET.inclusion", HookDomain::Collection, 2, true, HookPurity::Pure),
    entry(318, "SET.intersection", HookDomain::Collection, 2, true, HookPurity::Pure),
    entry(319, "SET.list2set", HookDomain::Collection, 1, true, HookPurity::Pure),
    entry(320, "SET.set2list", HookDomain::Collection, 1, true, HookPurity::Pure),
    entry(321, "SET.size", HookDomain::Collection, 1, true, HookPurity::Pure),
    entry(322, "SET.union", HookDomain::Collection, 2, true, HookPurity::Pure),
    entry(323, "SET.unit", HookDomain::Collection, 0, true, HookPurity::Pure),
    entry(324, "STRING.String", HookDomain::String, 0, true, HookPurity::Pure),
    entry(325, "STRING.base2string", HookDomain::String, 2, false, HookPurity::Pure),
    entry(326, "STRING.category", HookDomain::String, 1, false, HookPurity::Pure),
    entry(327, "STRING.chr", HookDomain::String, 1, false, HookPurity::Pure),
    entry(328, "STRING.concat", HookDomain::String, 2, true, HookPurity::Pure),
    entry(329, "STRING.countAllOccurrences", HookDomain::String, 2, true, HookPurity::Pure),
    entry(330, "STRING.directionality", HookDomain::String, 1, false, HookPurity::Pure),
    entry(331, "STRING.eq", HookDomain::String, 2, true, HookPurity::Pure),
    entry(332, "STRING.find", HookDomain::String, 3, false, HookPurity::Pure),
    entry(333, "STRING.findChar", HookDomain::String, 3, false, HookPurity::Pure),
    entry(334, "STRING.float2string", HookDomain::String, 1, true, HookPurity::Pure),
    entry(335, "STRING.floatFormat", HookDomain::String, 2, false, HookPurity::Pure),
    entry(336, "STRING.ge", HookDomain::String, 2, true, HookPurity::Pure),
    entry(337, "STRING.gt", HookDomain::String, 2, true, HookPurity::Pure),
    entry(338, "STRING.int2string", HookDomain::String, 1, true, HookPurity::Pure),
    entry(339, "STRING.le", HookDomain::String, 2, true, HookPurity::Pure),
    entry(340, "STRING.length", HookDomain::String, 1, true, HookPurity::Pure),
    entry(341, "STRING.lt", HookDomain::String, 2, true, HookPurity::Pure),
    entry(342, "STRING.ne", HookDomain::String, 2, true, HookPurity::Pure),
    entry(343, "STRING.ord", HookDomain::String, 1, false, HookPurity::Pure),
    entry(344, "STRING.replace", HookDomain::String, 4, false, HookPurity::Pure),
    entry(345, "STRING.replaceAll", HookDomain::String, 3, true, HookPurity::Pure),
    entry(346, "STRING.replaceFirst", HookDomain::String, 3, true, HookPurity::Pure),
    entry(347, "STRING.rfind", HookDomain::String, 3, false, HookPurity::Pure),
    entry(348, "STRING.rfindChar", HookDomain::String, 3, false, HookPurity::Pure),
    entry(349, "STRING.string2base", HookDomain::String, 2, false, HookPurity::Pure),
    entry(350, "STRING.string2float", HookDomain::String, 1, false, HookPurity::Pure),
    entry(351, "STRING.string2int", HookDomain::String, 1, false, HookPurity::Pure),
    entry(352, "STRING.string2token", HookDomain::String, 1, true, HookPurity::Pure),
    entry(353, "STRING.substr", HookDomain::String, 3, true, HookPurity::Pure),
    entry(354, "STRING.token2string", HookDomain::String, 1, true, HookPurity::Pure),
    entry(355, "STRING.uuid", HookDomain::String, 0, false, HookPurity::Impure),
    entry(356, "SUBSTITUTION.substMany", HookDomain::Substitution, 2, false, HookPurity::Impure),
    entry(357, "SUBSTITUTION.substOne", HookDomain::Substitution, 3, false, HookPurity::Impure),
    entry(358, "TIMER.timerStart", HookDomain::Io, 0, false, HookPurity::Impure),
    entry(359, "TIMER.timerStop", HookDomain::Io, 0, false, HookPurity::Impure),
    entry(360, "UNIFICATION.freezeVariables", HookDomain::Substitution, 2, false, HookPurity::Impure),
    entry(361, "UNIFICATION.metaVariables", HookDomain::Substitution, 1, false, HookPurity::Impure),
    entry(362, "UNIFICATION.rename", HookDomain::Substitution, 2, false, HookPurity::Impure),
    entry(363, "UNIFICATION.renameVariables", HookDomain::Substitution, 1, false, HookPurity::Impure),
    entry(364, "UNIFICATION.unifiable", HookDomain::Substitution, 2, false, HookPurity::Impure),
    entry(365, "UNIFICATION.variables", HookDomain::Substitution, 1, false, HookPurity::Impure),
    entry(366, "UNIFICATION.variablesMap", HookDomain::Substitution, 1, false, HookPurity::Impure),
];

const fn str_less_than(a: &str, b: &str) -> bool {
    let a = a.as_bytes();
    let b = b.as_bytes();
    let mut idx = 0;
    while idx < a.len() && idx < b.len() {
        if a[idx] != b[idx] {
            return a[idx] < b[idx];
        }
        idx += 1;
    }
    a.len() < b.len()
}

const _: () = {
    let mut idx = 0;
    while idx < HOOK_REGISTRY.len() {
        assert!(HOOK_REGISTRY[idx].id.0 as usize == idx);
        if idx > 0 {
            assert!(str_less_than(
                HOOK_REGISTRY[idx - 1].canonical_name,
                HOOK_REGISTRY[idx].canonical_name,
            ));
        }
        idx += 1;
    }
};

/// Resolves a hook descriptor in `O(1)` by its dense [`HookId`].
#[must_use]
pub const fn descriptor(id: HookId) -> Option<&'static HookDescriptor> {
    let idx = id.0 as usize;
    if idx < HOOK_REGISTRY.len() {
        Some(&HOOK_REGISTRY[idx])
    } else {
        None
    }
}

/// Resolves a hook descriptor in `O(log N)` by canonical KORE hook name via binary search over
/// [`HOOK_REGISTRY`], with zero runtime map initialization.
#[must_use]
pub fn lookup_hook(name: &str) -> Option<&'static HookDescriptor> {
    HOOK_REGISTRY
        .binary_search_by_key(&name, |entry| entry.canonical_name)
        .ok()
        .map(|idx| &HOOK_REGISTRY[idx])
}

/// Returns the complete static slice of builtin hook descriptors.
#[must_use]
pub const fn all_hooks() -> &'static [HookDescriptor] {
    HOOK_REGISTRY
}

#[cfg(test)]
mod tests {
    use std::collections::HashSet;

    use super::{HOOK_REGISTRY, HookDomain, HookId, HookPurity, all_hooks, descriptor, lookup_hook};

    #[test]
    fn registry_ids_are_dense_and_names_are_unique_and_sorted() {
        let hooks = all_hooks();
        assert_eq!(hooks.len(), HOOK_REGISTRY.len());
        assert!(!hooks.is_empty());

        let mut names = HashSet::with_capacity(hooks.len());
        for (idx, desc) in hooks.iter().enumerate() {
            assert_eq!(usize::from(desc.id.0), idx);
            assert!(names.insert(desc.canonical_name));
            if idx > 0 {
                assert!(hooks[idx - 1].canonical_name < desc.canonical_name);
            }
            assert_eq!(descriptor(desc.id), Some(desc));
            assert_eq!(lookup_hook(desc.canonical_name), Some(desc));
        }
        let out_of_range = u16::try_from(hooks.len()).expect("registry fits in u16");
        assert_eq!(descriptor(HookId(out_of_range)), None);
        assert_eq!(lookup_hook("NONEXISTENT.hook"), None);
    }

    #[test]
    fn core_kore_hooks_resolve_with_expected_metadata() {
        let expected = [
            ("INT.add", HookDomain::Int, 2_u8, true, HookPurity::Pure),
            ("BOOL.and", HookDomain::Bool, 2, true, HookPurity::Pure),
            ("MAP.lookup", HookDomain::Collection, 2, false, HookPurity::Pure),
            ("FLOAT.add", HookDomain::Float, 2, false, HookPurity::Pure),
            ("BYTES.concat", HookDomain::Bytes, 2, true, HookPurity::Pure),
            ("KRYPTO.keccak256", HookDomain::Crypto, 1, true, HookPurity::Pure),
            ("JSON.parse", HookDomain::Json, 1, false, HookPurity::Pure),
            ("JSON.string2json", HookDomain::Json, 1, false, HookPurity::Pure),
            ("IO.logString", HookDomain::Io, 1, true, HookPurity::Impure),
            ("SUBSTITUTION.substOne", HookDomain::Substitution, 3, false, HookPurity::Impure),
        ];
        for (name, domain, arity, is_total, purity) in expected {
            let desc = lookup_hook(name).expect("core hook must exist");
            assert_eq!(desc.canonical_name, name);
            assert_eq!(desc.domain, domain);
            assert_eq!(desc.arity, arity);
            assert_eq!(desc.is_total, is_total);
            assert_eq!(desc.purity, purity);
            assert_eq!(desc.is_pure(), purity == HookPurity::Pure);
            assert_eq!(descriptor(desc.id), Some(desc));
        }
    }
}
