pub const SEED: u64 = 0x5eed_0005_0002;
pub const PRELUDE: &str = "fn ident<T>(x: T) -> T { x }\n";
pub const COUNT: usize = 320;

fn expression(index: usize, seed: u64) -> String {
    let a = seed % 251;
    let b = (seed >> 16) % 239 + 1;
    let n = if (seed >> 48) & 1 == 0 {
        format!("(-{a})")
    } else {
        a.to_string()
    };
    let d = if (seed >> 48) & 2 == 0 {
        format!("(-{b})")
    } else {
        b.to_string()
    };
    match index % 16 {
        0 => format!("(340282366920938463463374607431768211456 + {a}) * {n}"),
        1 => format!("let x: U8 = {a}; U8::wrapping_add(x,{b})"),
        2 => format!("let x: U64 = {a}; U8::to_int(U64::to_u8(x)) + {n}"),
        3 => format!("({n} / {d}, {n} % {d})"),
        4 => format!("let x: I64 = {n}; (I64::checked_div(x,{d}), I64::checked_rem(x,{d}))"),
        5 => format!("let x = {a}; let x = x + {b}; ident(x)"),
        6 => format!("match Option::Some({n}) {{ Option::Some(x) => x + {b}, Option::None => 0 }}"),
        7 => format!("let x: U32 = {a}; U32::to_int(ident(x))"),
        8 => format!("let k: U8 = {a}; let m = Map::insert(Map::empty(),k,{b}); Map::get(m,k)"),
        9 => format!("let k: U64 = {a}; Set::contains(Set::insert(Set::empty(),k),{b})"),
        10 => format!("let a: U8 = {a}; U8::checked_mul(a,{b})"),
        11 => format!("let a: U256 = {a}; U256::to_int(a + {b})"),
        12 => format!("let x: U16 = {b}; U16::to_int(x) + {n}"),
        13 => format!("Int::checked_div({n},0)"),
        14 => format!("let x: U8 = {a}; x + 255"),
        _ => format!("({n} / {d}) * {d} + {n} % {d} == {n}"),
    }
}

pub fn expressions() -> impl Iterator<Item = String> {
    let mut seed = SEED;
    (0..COUNT).map(move |i| {
        seed = seed
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        let expr = expression(i, seed);
        if i % 32 == 31 {
            format!("!({expr})")
        } else {
            expr
        }
    })
}
