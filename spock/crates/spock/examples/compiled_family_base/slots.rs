//! Compare the source-derived plan against independently checked observations.
//! All positions come from the same expanded model used by the v3 caller.
use crate::plan::{self, Description, Family, Label, Occurrence};
use crate::route::{Duty, Refusal};
use spock_ir::Program;
use spock_syntax::ast::File;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Binding {
    pub family: Family,
    pub labels: Vec<Label>,
    pub place: Occurrence,
    pub description: Description,
    pub duties: Vec<Duty>,
}

impl Binding {
    pub fn compare(
        &self,
        family: Family,
        description: &Description,
        place: Occurrence,
        labels: &[Label],
        duties: &[Duty],
    ) -> Result<(), Refusal> {
        if family != self.family || *description != self.description {
            return Err(Refusal::Statement);
        }
        if place != self.place || labels.len() != self.labels.len() {
            return Err(Refusal::Position);
        }
        for (l, r) in labels.iter().zip(&self.labels) {
            if l.position != r.position || l.key != r.key {
                return Err(Refusal::Position);
            }
            if l.methods != r.methods {
                return Err(Refusal::Method);
            }
        }
        if duties != self.duties {
            return Err(Refusal::Duties);
        }
        Ok(())
    }
}

pub fn derive(file: &File, model: &str, p: &Program) -> Result<Binding, Refusal> {
    bind(file, model, p, |binding, _| binding)
}

pub(crate) fn bind<T>(
    file: &File,
    model: &str,
    p: &Program,
    consume: impl FnOnce(Binding, &plan::Plan<'_>) -> T,
) -> Result<T, Refusal> {
    let plan = plan::derive(file, model, p)?;
    let binding = Binding {
        family: plan.family(),
        labels: plan.labels().to_vec(),
        place: plan.place(),
        description: plan.description().clone(),
        duties: plan.duties().to_vec(),
    };
    Ok(consume(binding, &plan))
}
