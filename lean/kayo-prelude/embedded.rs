macro_rules! sources {
    ($($name:literal),+ $(,)?) => {
        &[$((
            concat!("KayoPrelude/", $name, ".lean"),
            include_str!(concat!("KayoPrelude/", $name, ".lean")),
        )),+]
    };
}

pub(crate) const SOURCES: &[(&str, &str)] = sources!(
    "Effects",
    "Canon",
    "Arithmetic",
    "Collections",
    "Float",
    "Machine",
    "Fuel",
    "Rule",
);
