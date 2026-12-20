import DerivedTerms
namespace F0029.Induction.Run
open _root_.Surface Family.Decl Pipeline.Surface Pipeline.Surface.Tr TypedTLA

set_option maxRecDepth 32768
set_option maxHeartbeats 3000000
set_option Elab.async false

variable {s : Check.St} {n d : Nat} {cx : Cx} {Γ : TyEnv}

theorem carrierLayout (xs : List Ident) :
    Front.lay (declared xs) Front.layDepth (.def_ carrierId) = some .atom := by
  unfold declared
  rw [Methods.frame]
  kernel_rfl

theorem noOps (xs : List Ident) : (declared xs).fxOps = [] := by
  unfold declared
  rw [Methods.frame,(typedAt _).frame]
  rfl

def refAt (m : Ident) := {syntaxHeader.next with member := m}

theorem callGlobal {p q} {m : Ident} {f : _root_.Surface.FnItem} {u : Ta .empty Γ stateShape}
    (r : Ready cx (labels n))
    (sig : signature schema.names stateId methods (refAt m) =
      some (.action [.def_ stateId] (.def_ stateId)))
    (res : (annotations (labels n)).res (slot m.span) = some (.fn (key (refAt m))))
    (defn : (source methods (refAt m)).map (fun h => (h.2,0)) = some (f,0))
    (kind : f.kind = .action) (self : f.selfParam.isSome = true) (params : f.params = [])
    (stack : cx.stack.contains (key (refAt m)) = false)
    (recv : cx.self = some "self") (state : Γ "self" = some stateShape)
    (body : BlockAct (inside cx (key (refAt m)) f.name.text "self") d f.body u) :
    Act cx (d+3) (send p m [] q) u := by
  have hits := (tablesAt (labels n)).hit sig
  refine global_call (r.use res) ?_ kind ?_ self params ?_ stack
    (same_layout r.tables (layoutAt _)) (r.no _) recv state body
  · rw [r.tables.definitions,hits.2,defn]
  · rw [r.tables.calls,hits.1]
  · rw [r.tables.ops,noOps]; rfl

def inMethod (cx : Cx) (m : Ident) (f : _root_.Surface.FnItem) :=
  inside cx (key (refAt m)) f.name.text "self"

theorem callActor {p q w z ty sp} {m a x : Ident} {f : _root_.Surface.FnItem} {v}
    {u : Ta .empty (Γ.extend ((inMethod cx m f).name x.text) .atom) stateShape}
    (r : Ready cx (labels n))
    (sig : signature schema.names stateId methods (refAt m) =
      some (.action [.def_ stateId,.def_ carrierId] (.def_ stateId)))
    (res : (annotations (labels n)).res (slot m.span) = some (.fn (key (refAt m))))
    (defn : (source methods (refAt m)).map (fun h => (h.2,0)) = some (f,0))
    (kind : f.kind = .action) (self : f.selfParam.isSome = true)
    (params : f.params = [.mk x ty sp])
    (stack : cx.stack.contains (key (refAt m)) = false)
    (arg : (annotations (labels n)).res (slot w) = some (.local_ a.text))
    (recv : cx.self = some "self") (state : Γ "self" = some stateShape)
    (loc : cx.locals.lookup a.text = some v) (var : Γ v = some .atom)
    (body : BlockAct ((inMethod cx m f).bind x.text) (d+3) f.body u) :
    Act cx (d+7) (send p m [.mk none (localExpr a w z)] q)
      (Ta.letAct ((inMethod cx m f).name x.text) (variableAt var) u) := by
  have hits := (tablesAt (labels n)).hit sig
  have hit : ActionLookup cx ⟨p,m,a,w,z,q⟩ (key (refAt m)) f stateId carrierId stateShape := by
    refine ⟨r.use res,?_,kind,?_,self,?_,stack,same_layout r.tables (layoutAt _),
      same_layout r.tables (carrierLayout _)⟩
    · rw [r.tables.definitions,hits.2,defn]
    · rw [r.tables.calls,hits.1]
    · rw [r.tables.ops,noOps]; rfl
  exact actor_call hit r.plain r.unit (r.use arg) recv state loc var params rfl _ body

theorem chooseActor {x : Ident} {p q te z e w b}
    {u : Ta .empty (Γ.extend (cx.name x.text) .atom) stateShape}
    (r : Ready cx (labels n))
    (bound : (annotations (labels n)).pat (slot p) = some (.def_ carrierId))
    (body : Act (cx.bind x.text) (d+1) e u) :
    Act cx (d+5) (.mk (.any [varBinder x q p te z] (.block (.mk [] e w))) b)
      (Ta.oneOf (cx.name x.text) (actorSet n) u) := by
  have atoms := declared_atoms (labels n)
  rw [← r.tables.types] at atoms
  exact nested_choice ⟨x,q,p,te,z,e,w,b,b⟩ atoms r.plain.bases
    (by rw [r.unit,(ordinary_reads r.plain r.book _).2.2.1,bound]) (by simp [labels]) body

def branches := match nextHeader.2.body with
  | .mk [] (.mk (.any [] (.arms es)) _) _ => es
  | _ => []

#print axioms callGlobal
#print axioms callActor
#print axioms chooseActor
run_cmd audit ``callGlobal
run_cmd audit ``callActor
run_cmd audit ``chooseActor
end F0029.Induction.Run
