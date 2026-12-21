//! Private B1 profile. No installed claim or public result can be constructed here.
use super::*;

#[derive(Copy, Clone, Debug, Serialize, PartialEq, Eq)]
#[serde(rename_all = "snake_case")]
pub(super) enum Challenge {
    Clean,
    Identity,
    Stale,
    Proof,
}

#[derive(Deserialize)]
#[serde(tag = "eligibility", deny_unknown_fields)]
enum Selected {
    #[serde(rename = "b1")]
    Scalar { enabled: bool, delta: u32 },
    #[serde(rename = "withhold")]
    Withheld { enabled: bool },
}

pub(super) fn decision(bytes: &[u8]) -> Result<Decision> {
    match serde_json::from_slice(bytes)? {
        Selected::Scalar { enabled, delta } => {
            ensure!(enabled && delta <= 1, "wrong B1 decision");
            Ok(Decision { enabled, eligibility: Eligibility::Scalar { delta } })
        }
        Selected::Withheld { enabled } => {
            Ok(Decision { enabled, eligibility: Eligibility::Withheld })
        }
    }
}

#[test]
fn checked_addresses() -> Result<()> {
    use spock_ir::{ConstId, Type};
    let no_bounds = [Type::Int, Type::Bool];
    assert_eq!(scalar_slot(2, generated_prefix(no_bounds.iter())?)?, 2);
    let two_bounds = [
        Type::Range { lo: ConstId(0), hi: ConstId(1) },
        Type::Range { lo: ConstId(0), hi: ConstId(2) },
    ];
    let delta = generated_prefix(two_bounds.iter())?;
    assert_eq!(scalar_slot(0, delta)?, 1);
    assert_eq!(scalar_slot(2, delta)?, 3);
    assert!(scalar_slot(u32::MAX, delta).is_err());
    assert!(scalar_slot(0, 2).is_err());
    assert!(generated_prefix([Type::Nat].iter()).is_err());
    Ok(())
}
