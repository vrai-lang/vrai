//! An assignment the `.cfg` makes inside one module is applied or refused, never dropped.

use spock_migrate::{MigrateOptions, migrate_str};

const SPEC: &str = r#"
---- MODULE M ----
EXTENDS Naturals
CONSTANT N
VARIABLE x
Two == 2
Small == 0..3
Picked == {0, 1}
Init == x = 1
Next == UNCHANGED x
Inv == x >= N /\ x \in Nat
====
"#;

fn import(constants: &str) -> Result<(), String> {
    let cfg = format!("CONSTANTS\n{constants}\nINIT Init\nNEXT Next\nINVARIANT Inv\n");
    migrate_str(SPEC, Some(&cfg), &MigrateOptions::default()).map(|_| ())
}

#[test]
fn a_module_assignment_that_would_be_dropped_is_refused() {
    for (constants, written) in [
        ("N = 1\nN <-[M] Two", "N <-[M] Two"),
        ("N <-[M] Two", "N <-[M] Two"),
        ("N = 1\nN = [M] 2", "N = [M] .."),
        ("N = 1\nN <- Two\nN <-[M] Small", "N <-[M] Small"),
        ("N = 1\nNat <-[M] Picked", "Nat <-[M] Picked"),
        ("N = 1\nNat <-[M] Small\nNat <-[Naturals] Picked", "Nat <-[M] Small"),
    ] {
        let refused = import(constants).expect_err(constants);
        assert!(refused.contains(written), "{constants}: {refused}");
    }
}

#[test]
fn a_module_assignment_that_loses_nothing_is_accepted() {
    for constants in ["N <- Two\nN <-[M] Two", "N = 1\nN = [M] 1", "N = 1\nNat <-[M] Small"] {
        import(constants).unwrap_or_else(|refused| panic!("{constants}: {refused}"));
    }
}
