//! #608. This decision belongs to the executed IR, not a provider, model name,
//! source syntax, or a particular observed path. Until continuation ordering
//! agrees, even a bind whose continuation just returns the local is excluded.
use spock_ir::{Program, Step};

pub(super) fn has_continuation(program: &Program) -> bool {
    program
        .actions
        .iter()
        .any(|action| action.body.nodes().any(|node| matches!(node, Step::Bind { .. })))
}

pub(super) const UNSUPPORTED: &str =
    "unsupported: nested action continuation (Rust and IR evaluator order, #608)";
