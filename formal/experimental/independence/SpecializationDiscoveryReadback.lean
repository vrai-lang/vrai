import SpecializationDiscoveryQueues

/-! Read the real signature, body and all selector dependencies in the declaring unit. Header and outer block spans are irrelevant to translate. -/
namespace Independence.Discovery
open Surface Check General Selector
open F0029.Raw.Provider (bareName Location)

set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

open Pipeline.Surface.Tr

private def pos (s : Span) := (s.lo,s.hi)
private theorem pos_eq {a b} : pos a = pos b ↔ a = b := by
  cases a; cases b; simp [pos]

private def samePath (a b : Path) : Bool :=
  match a.segments,b.segments with
  | [x],[y] => x.text == y.text && pos x.span == pos y.span && pos a.span == pos b.span
  | _,_ => false

private theorem path_eq {a b} (h : samePath a b = true) : a = b := by
  rcases a with ⟨xs,s⟩
  rcases b with ⟨ys,t⟩
  unfold samePath at h
  simp only at h
  split at h <;> try contradiction
  simp only [Bool.and_eq_true,beq_iff_eq,pos_eq] at h
  grind [Ident]

def sameTail : {e : Expr} → Sites e → Expr → Bool
  | .mk (.path p) sp,.path .. => fun
    | .mk (.path q) sq => samePath p q && pos sp == pos sq
    | _ => false
  | .mk (.bool b) sp,.flag => fun
    | .mk (.bool c) sq => b == c && pos sp == pos sq
    | _ => false
  | .mk (.block (.mk [] _ bs)) sp,.block e => fun
    | .mk (.block (.mk [] v bt)) sq =>
      pos sp == pos sq && pos bs == pos bt && sameTail e v
    | _ => false
  | .mk (.if_ _ (.mk [] _ bs) _) sp,.branch _ _ c a b => fun
    | .mk (.if_ d (.mk [] l bt) (some r)) sq =>
      pos sp == pos sq && pos bs == pos bt && sameTail c d && sameTail a l && sameTail b r
    | _ => false

theorem tail_eq {e v : Expr} {d : Sites e} (h : sameTail d v = true) : e = v := by
  induction d generalizing v with
  | path =>
    simp only [sameTail] at h
    split at h <;> try contradiction
    simp only [Bool.and_eq_true,beq_iff_eq,pos_eq] at h
    rw [path_eq h.1,h.2]
  | flag =>
    simp only [sameTail] at h
    split at h <;> try contradiction
    simp only [Bool.and_eq_true,beq_iff_eq,pos_eq] at h
    rw [h.1,h.2]
  | block _ ih =>
    simp only [sameTail] at h
    split at h <;> try contradiction
    simp only [Bool.and_eq_true,beq_iff_eq,pos_eq] at h
    rw [h.1.1,h.1.2,ih h.2]
  | branch _ _ _ _ _ ic ia ib =>
    simp only [sameTail] at h
    split at h <;> try contradiction
    simp only [Bool.and_eq_true,beq_iff_eq,pos_eq] at h
    rw [h.1.1.1.1,h.1.1.1.2,ic h.1.1.2,ia h.1.2,ib h.2]

def wantOK (x : Cx) (sp : Span) (w : Option Check.Ty) : Bool :=
  x.st.monoWant.get? (x.key,x.unit,sp.lo,sp.hi) == w &&
    (x.st.wantAt.get? (x.unit,sp.lo,sp.hi)).isNone

def readsOK (x : Cx) : {e : Expr} → Sites e → Bool
  | .mk (.path p) sp,.path name t w _ =>
    Infer.localRead name (x.st.monoRes.get? (x.key,x.unit,p.span.lo,p.span.hi)) &&
    x.st.monoTy.get? (x.key,x.unit,sp.lo,sp.hi) == some t && wantOK x sp w
  | .mk _ sp,.flag => wantOK x sp none
  | .mk _ sp,.block e => wantOK x sp none && readsOK x e
  | .mk _ sp,.branch t _ c a b =>
    x.st.monoTy.get? (x.key,x.unit,sp.lo,sp.hi) == some t &&
    wantOK x sp none && readsOK x c && readsOK x a && readsOK x b

theorem reads_sound {e x} {d : Sites e} (h : readsOK x d = true) : d.recorded x := by
  have want {sp w} : wantOK x sp w = true ↔ wants x sp w := by simp [wantOK,wants]
  induction d with
  | path =>
    simp only [readsOK,Bool.and_eq_true,beq_iff_eq,want] at h
    exact ⟨Infer.localRead_sound _ h.1.1,h.1.2,h.2⟩
  | flag => exact want.mp h
  | block _ ih =>
    simp only [readsOK,Bool.and_eq_true,want] at h
    exact ⟨h.1,ih h.2⟩
  | branch _ _ _ _ _ ic ia ib =>
    simp only [readsOK,Bool.and_eq_true,beq_iff_eq,want] at h
    exact ⟨h.1.1.1.1,h.1.1.1.2,ic h.1.1.2,ia h.1.2,ib h.2⟩

structure Installed (s : St) (p : Profile) (u : Nat) (f : FnItem) : Prop where
  source : s.fnDefs.get? p.key = some (f,u)
  signature : s.callables.get? p.key = some (.fn p.params p.result)
  method : p.fn.name.text = f.name.text
  locals : names p.fn = names f
  body : ∃ span, f.body = .mk [] p.tail span
  writes : p.sites.recorded (context s p.key u f)

def installed (s : St) (p : Profile) (u : Nat) : Bool :=
  match s.fnDefs.get? p.key,s.callables.get? p.key with
  | some (f,v),some (.fn ts ret) =>
    match f.body with
    | .mk [] e _ => u == v && ts == p.params && ret == p.result && p.fn.name.text == f.name.text &&
        names p.fn == names f &&
        sameTail p.sites e && readsOK (context s p.key u f) p.sites
    | _ => false
  | _,_ => false

theorem installed_sound {s p u} (ok : installed s p u = true) : ∃ f, Installed s p u f := by
  unfold installed at ok
  split at ok <;> try contradiction
  rename_i _ _ f v ts ret defn sig
  split at ok <;> try contradiction
  rename_i _ e sp b
  simp only [Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,method⟩,locals⟩,same⟩,reads⟩ := ok
  exact ⟨f,defn,sig,method,locals,⟨sp,by rw [tail_eq same]; exact b⟩,reads_sound reads⟩

def jobOK (i : Inventory) (s : St) (j : Job) : Bool :=
  match i.defs[j.spec.unit]?,sites (j.decl.env j.spec.arg) checkDepth j.spec.arg j.decl.tail with
  | some d,some tree => installed s (General.profile j.spec j.decl tree) d.unit
  | _,_ => false

def RecordedJobs (i : Inventory) (s : St) : Prop :=
  ∀ j ∈ i.work.jobs, ∃ d tree f, i.defs[j.spec.unit]? = some d ∧
    sites (j.decl.env j.spec.arg) checkDepth j.spec.arg j.decl.tail = some tree ∧
    Installed s (General.profile j.spec j.decl tree) d.unit f

theorem jobs_sound {i s} (h : i.work.jobs.all (jobOK i s) = true) : RecordedJobs i s := by
  intro j m
  have ok := List.all_eq_true.mp h j m
  unfold jobOK at ok
  split at ok <;> try contradiction
  obtain ⟨f,proof⟩ := installed_sound ok
  exact ⟨_,_,f,by assumption,by assumption,proof⟩

end Independence.Discovery
