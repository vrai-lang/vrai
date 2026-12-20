/- Reviewed reference statements (#577) for the SI-05 gate at 26314a8c1,
written apart from the endpoints. Names resolve as in the gate's namespaces. -/
namespace Independence.Selector
open Surface Cases Source F0029.Raw.Provider.Controls

def _root_.StatementReference.«Independence.Selector.source» : Prop :=
  ∀ f : Family, (original f).batch (args f) = f.batch

def _root_.StatementReference.«Independence.Selector.inferred» : Prop :=
  ∀ (f : Family) (a : Bool), (original f).profile (args f a) = some (f.profiles a)

def _root_.StatementReference.«Independence.Selector.originalRecorded» : Prop :=
  ∀ f : Family, Recorded (original f) (args f)

def _root_.StatementReference.«Independence.Selector.ofReduction» : Prop :=
  ∀ {d : Decl} {args : Bool → Arg}, (∀ log, reducePair d args log) → Recorded d args

def _root_.StatementReference.«Independence.Selector.Recorded.stable» : Prop :=
  ∀ {α : Type} [DecidableEq α] {d : Decl} {args : α → Arg}, Recorded d args →
    ∀ {xs ys : List α} {a}, Fits xs → Fits ys → a ∈ xs → a ∈ ys → ∀ fuel : Nat,
      (d.batch args).code xs (d.key (args a)) fuel = (d.batch args).code ys (d.key (args a)) fuel

def _root_.StatementReference.«Independence.Selector.heldRecorded» : Prop :=
  ∀ (flag : Bool) (span : Span), Recorded (held flag span) mixed

def _root_.StatementReference.«Independence.Selector.heldObservations» : Prop :=
  ∀ (flag : Bool) (span : Surface.Span) {xs ys : List Bool} {a : Bool}, a ∈ xs → a ∈ ys →
    ∀ (fuel : Nat) (ρ : TypedTLA.ValEnv) (plug : TypedTLA.Expr → Pipeline.Model),
      let d := held flag span
      observeCode ρ plug ((d.batch mixed).code xs (d.key (mixed a)) fuel) =
      observeCode ρ plug ((d.batch mixed).code ys (d.key (mixed a)) fuel)

def _root_.StatementReference.«Independence.Selector.collision» : Prop :=
  mismatch aliased true

def _root_.StatementReference.«Independence.Selector.rejectAlias» : Prop :=
  ¬ Recorded aliased mixed

end Independence.Selector

namespace Independence.Discovery
open Surface Check General Selector
open F0029.Raw.Provider (bareName Location)

def _root_.StatementReference.«Independence.Discovery.independence» : Prop :=
  ∀ {g name n i r}, assess g name n = .ok (.accepted i r) →
    ∀ {hit : Hit}, hit ∈ i.hits →
    ∀ xs ys : List Hit, xs ⊆ i.hits → ys ⊆ i.hits → hit ∈ xs → hit ∈ ys →
    ∀ fuel ρ (plug : TypedTLA.Expr → Pipeline.Model),
      let k := hit.key i.defs
      translate r.recording k fuel = i.c.batch.code (schedule xs) k fuel ∧
      observeCode ρ plug (translate r.recording k fuel) =
        observeCode ρ plug (i.c.batch.code (schedule ys) k fuel)

end Independence.Discovery
