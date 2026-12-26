//! Immutable BFS levels. A single worker usually discovers a consecutive
//! run in its arena. Preserve the exact order even when that isn't true.

use crate::seen::StateId;
use std::sync::Arc;

#[derive(Clone)]
pub(crate) struct Frontier(Storage);

#[derive(Clone)]
enum Storage {
    Run { first: StateId, len: usize },
    List(Arc<[StateId]>),
}

impl Frontier {
    pub(crate) fn list(ids: Arc<[StateId]>) -> Self {
        Self(Storage::List(ids))
    }

    pub(crate) fn ordered(ids: Vec<StateId>) -> Self {
        // Check the entire sequence, not just its endpoints. A symmetry
        // replacement or a parallel discovery can interleave arena indices.
        if let Some(&first) = ids.first()
            && ids.iter().enumerate().all(|(i, id)| id.0 == first.0 + i as u64)
        {
            return Self(Storage::Run { first, len: ids.len() });
        }
        Self::list(ids.into())
    }

    pub(crate) fn len(&self) -> usize {
        match &self.0 {
            Storage::Run { len, .. } => *len,
            Storage::List(ids) => ids.len(),
        }
    }

    pub(crate) fn is_empty(&self) -> bool {
        self.len() == 0
    }

    pub(crate) fn at(&self, index: usize) -> StateId {
        match &self.0 {
            Storage::Run { first, len } => {
                // Like slice indexing, never manufacture an unpublished ID.
                assert!(index < *len);
                StateId(first.0 + index as u64)
            }
            Storage::List(ids) => ids[index],
        }
    }

    pub(crate) fn iter(&self) -> impl ExactSizeIterator<Item = StateId> + '_ {
        (0..self.len()).map(|i| self.at(i))
    }

    /// Raw seed consumers need a slice of the initial IDs.
    pub(crate) fn ids(&self) -> Arc<[StateId]> {
        match &self.0 {
            Storage::List(ids) => ids.clone(),
            Storage::Run { .. } => self.iter().collect(),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn consecutive_states_share_one_range_across_arena_chunks() {
        let start = (1_usize << 16) - 2;
        let ids: Vec<_> = (start..start + 5).map(|i| StateId::new(3, i)).collect();
        let frontier = Frontier::ordered(ids.clone());
        assert!(matches!(frontier.0, Storage::Run { .. }));
        assert_eq!(frontier.iter().collect::<Vec<_>>(), ids);
        assert_eq!(frontier.at(3), ids[3]);
    }

    #[test]
    fn preserve_gaps_reordering_and_worker_boundaries() {
        let a = StateId::new(0, 3);
        let b = StateId::new(0, 4);
        let c = StateId::new(0, 5);
        let d = StateId::new(1, 4);
        for ids in [vec![], vec![b], vec![a, c], vec![a, d, c], vec![b, a, c], vec![a, a, c]] {
            let frontier = Frontier::ordered(ids.clone());
            assert_eq!(frontier.iter().collect::<Vec<_>>(), ids);
            assert_eq!(&*frontier.ids(), ids);
        }
    }
}
