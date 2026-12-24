import SpecializationGeneralCapacity

/-! Fresh declarations for the reusable source check. The proof below
supplies no typed tree, events, signatures or specialization keys. -/
namespace Independence.General
open Surface Check Selector F0029.Raw.Provider.Controls

set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option pp.maxSteps 300

namespace Fresh

/-- Three immediate guards. Local names and positions are deliberately
shared between units. Only the east-side first choice can narrow. -/
def route (first : Annotation) : Decl :=
  {method := "route"
   params := [("online",.fixed .bool),("warm",.fixed .bool),("queued",.fixed .bool),
              ("live",first),("saved",.var),("fallback",.var)]
   tail := Chain.chain
     [⟨refAt "online" 4,refAt "live" 8,atPos 6,atPos 2⟩,
      ⟨refAt "warm" 14,refAt "saved" 18,atPos 16,atPos 12⟩,
      ⟨refAt "queued" 24,refAt "fallback" 28,atPos 26,atPos 22⟩]
     (.mk (.block (.mk [] (refAt "saved" 38) (atPos 36))) (atPos 32))}

def retain : Decl :=
  {method := "retain",params := [("live",.var)]
   tail := .mk (.block (.mk [] (refAt "live" 8) (atPos 6))) (atPos 2)}

def west : Owner :=
  ⟨"west","west::","Relay",[route .var,retain],true⟩

def east : Owner :=
  ⟨"east","east::","Relay",[retain,route (.fixed .int)],true⟩

def catalog : Catalog := ⟨2,fun i => if i = 0 then west else east⟩

def interval (lo hi : Int) (offset : Nat) (exclusive := false) : Extra :=
  .interval lo (atPos offset) ⟨hi,atPos (offset+3),exclusive⟩

def closed : Call := ⟨1,1,.nat,some (interval 0 1 100),atPos 98⟩
def opened : Call := ⟨0,1,.nat,some (interval 0 2 120 true),atPos 118⟩
def signed : Call := ⟨1,1,.int,some (interval 0 1 140),atPos 138⟩
def shifted : Call := ⟨1,1,.nat,some (interval (-2) 1 160),atPos 158⟩

def peer : Call := ⟨0,0,.nat,some (interval 0 1 180),atPos 178⟩
def flag : Call := ⟨1,0,.bool,some (.other .int),atPos 198⟩
def series : Call := ⟨0,0,.seqInt,some (.other .bool),atPos 218⟩

def vocabulary := [closed,opened,signed,shifted,peer,flag,series]

/-- The proof is independent of the number of modules, methods, arguments,
paths, guards, and positions of conversions in the example above. -/
theorem accepted : Accepted catalog vocabulary :=
  Infer.certify (by decide +kernel)

def left := [closed,opened,closed,shifted,peer,flag,signed,series,signed]
def right := [opened,series,flag,shifted,opened,peer,signed]

/-- Six distinct owners with arguments, two jobs apiece and one empty
poll. Sharing a bound does not coalesce different qualified owners. -/
theorem counts :
    catalog.rounds [closed,opened,closed] = 3 ∧
    catalog.rounds [closed,peer] = 5 ∧
    catalog.rounds [closed,shifted] = 5 ∧
    catalog.rounds vocabulary = 13 ∧ catalog.rounds left = 13 ∧ catalog.rounds right = 13 := by
  decide +kernel

end Fresh

end Independence.General
