import ReadBackIndependent
import ReadBackBoundary
import ReadBackPackets

/- Equality with the separately quoted SourceSem graph, including paths,
   spans and all three implementations. The Rust request inventory lives
   outside Surface.Graph and remains a distinct receipt obligation. -/
namespace F0029.RustSearch.ReadBack.Tests
open SourceSem.Fixtures

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

structure Identity (p : Packet) (m i h : String) (id : Nat) where
  exactGraph : p.graph = writeRead
  model : p.id.model = m
  entry : p.id.entry = writeRead.entry
  admitted : Admission p
  checked : admit p = some admitted
  iface : admitted.layout.iface = i
  handler : admitted.layout.handler = h
  tag : admitted.tags.handlerId = id
  declaration : admitted.layout.binding.struct.name.text = h

theorem Identity.pinned {p m i h id} (x : Identity p m i h id) :
    SourceSem.readFrame writeRead m = .ok x.admitted.layout.frame ∧
    SourceSem.load writeRead m = .ready x.admitted.ctx [x.admitted.initial] ∧
    route writeRead m = some (.keyed i h) := by
  obtain ⟨pick,read,_⟩ := source_checked x.admitted.selected
  rw [x.iface,x.handler] at pick
  have hm := x.model
  subst m
  rw [← x.exactGraph]
  exact ⟨read,x.admitted.loaded,pick⟩

def tailInput : Identity tail "tail" "Log" "Tail" 2 where
  exactGraph := by kernel_rfl
  model := by kernel_rfl
  entry := by kernel_rfl
  admitted := (admit tail).get (by decide +kernel)
  checked := by kernel_rfl
  iface := by kernel_rfl
  handler := by kernel_rfl
  tag := by kernel_rfl
  declaration := by kernel_rfl

def zeroInput : Identity zero "zero" "Log" "Zero" 3 where
  exactGraph := by kernel_rfl
  model := by kernel_rfl
  entry := by kernel_rfl
  admitted := (admit zero).get (by decide +kernel)
  checked := by kernel_rfl
  iface := by kernel_rfl
  handler := by kernel_rfl
  tag := by kernel_rfl
  declaration := by kernel_rfl

end F0029.RustSearch.ReadBack.Tests
