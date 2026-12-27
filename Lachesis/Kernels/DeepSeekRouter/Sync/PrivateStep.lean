import Kernels.DeepSeekRouter.Sync.PrivatePlace
import Kernels.DeepSeekRouter.Sync.RoundEvents

/-! # Local instructions issue to one address space

The condition is applied to an isolated byte, including records with
a trailing failure stage. No instruction that writes such a byte also
issues an ordinary local read. -/

namespace Lachesis.Router.PrivatePlace
open Front

variable {gate : Gate} {S : Launches} {A B : Launched} {t : S.Thread} {r : Record}
    {s z : TState Reg}

def NoRead (r : Record) : Prop :=
  ∀ st ∈ r.own, ∀ ls v, Ev.acc ⟨ls,.read .weak .ret v⟩ ∉ st

def DataOp : Op Empty .thread → Prop
  | .read .weak .ret _ | .write .weak _ | .rmw _ (.atom ..) .. => True
  | _ => False

def Kind (t : S.Thread) (r : Record) (a : Access Location Empty .thread) : Prop :=
  (Placed (S:=S) t a.fp ∧ DataOp a.op ∧ a.op.blocks = false ∧ (a.op.writes → NoRead r) ∧
    (a.op.scope?.isSome → ∀ l ∈ a.fp, ∃ al n, (S.prog.env t).locate (.sp .shared) al n = some l)) ∨
  (∃ l o ins, r.own[0]?.bind (·[0]?) = some (.meet l o ins)) ∧
  (a.fp = [(S.prog.env t).bar 0] ∨ (∃ μ m, a.fp = [(S.prog.env t).meet μ m]) ∨
    ∃ d, a.fp = [(S.prog.env t).round d])

def Shape (t : S.Thread) (r : Record) : Prop :=
  ∀ st ∈ r.own, ∀ a, Ev.acc a ∈ st → Kind (S:=S) t r a

theorem Kind.local_byte {a : Access Location Empty .thread}
    (h : Kind (S:=S) t r a) {κ name c i b}
    (hit : (some κ,Loc.byte name (some (c,some i)) b) ∈ a.fp) :
    Placed (S:=S) t a.fp ∧ (∀ n, a.op ≠ .nc n) ∧ (a.op.writes → NoRead r) := by
  rcases h with ⟨p,d,_,n,_⟩|⟨_,hs|⟨_,_,hs⟩|⟨_,hs⟩⟩
  · refine ⟨p,?_,n⟩
    intro n he
    rw [he] at d
    exact d
  · simp [hs,History.bar] at hit
  · simp [hs,History.meet] at hit
  · simp [hs,History.round_loc] at hit

private theorem failed (h : Shape (S:=S) t r) : Shape (S:=S) t r.fail := by
  intro st hs a ha
  rcases List.mem_append.mp hs with hs|hs
  · rcases h st hs a ha with ⟨hw,hp,nb,hn,hr⟩|⟨⟨l,o,ins,h0⟩,other⟩
    · refine .inl ⟨hw,hp,nb,?_,hr⟩
      intro wr st' hs' ls v
      rcases List.mem_append.mp hs' with h'|h'
      · exact hn wr st' h' ls v
      obtain rfl := List.mem_singleton.mp h'
      simp
    obtain ⟨_,slot,_⟩ := Option.bind_eq_some_iff.mp (id h0)
    refine .inr ⟨⟨l,o,ins,?_⟩,other⟩
    rwa [StepOut.fail,List.getElem?_append_left (List.getElem?_eq_some_iff.mp slot).1]
  obtain rfl := List.mem_singleton.mp hs
  cases List.mem_singleton.mp ha

private theorem bytes {w al n x fp} (h : (S.prog.env t).bytes w al n x = some fp) :
    ∀ l ∈ fp, ∃ a n, (S.prog.env t).locate w a n = some l := by
  intro l he
  simp only [Env.bytes,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
  obtain ⟨_,_,hi⟩ := h
  obtain ⟨_,_,hl⟩ := mapM_mem hi _ he
  exact ⟨_,_,hl⟩

private theorem elems {w k n x fps fp} (h : (S.prog.env t).elems w k n x = some fps)
    (hw : allowed S.launches[t.1].d w) (hx : fp ∈ fps) : Placed (S:=S) t fp := by
  refine ⟨w,hw,?_⟩
  intro l he
  simp only [Env.elems,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
  obtain ⟨_,_,hs⟩ := h
  obtain ⟨_,_,hi⟩ := mapM_mem hs _ hx
  obtain ⟨_,_,hl⟩ := mapM_mem hi _ he
  exact ⟨_,_,hl⟩

private theorem warp {i v y p so ord}
    (h : meetStep (S.prog.env t) s i v ord y p [] so = some (r,z)) :
    Shape (S:=S) t r := by
  simp only [meetStep,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq] at h
  obtain ⟨_,_,_,_,_,_,h⟩ := h
  split at h <;> split at h <;> cases h <;>
    simp [Shape,StepOut.fail,syncEvs,meetEv]
  all_goals exact ⟨.inr ⟨⟨_,_,_,rfl⟩,.inr (.inl ⟨_,_,rfl⟩)⟩,.inr ⟨⟨_,_,_,rfl⟩,.inr (.inl ⟨_,_,rfl⟩)⟩⟩

private theorem source {i : Instr Reg} {y : Told} {p : Pick}
    (hi : Dispatch.Bar.ordinary i) (hc : check S.launches[t.1].d i)
    (h : Instr.step (S.prog.env t) s y p i = some (r,z)) : Shape (S:=S) t r := by
  cases i <;> cases hi
  case ld =>
    simp only [check,Bool.and_eq_true,beq_iff_eq] at hc
    obtain ⟨rfl,hc⟩ := hc
    simp only [Instr.step,loadStep,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq,Prod.mk.injEq] at h
    obtain ⟨_,_,_,he,rfl,_⟩ := h
    intro st hs a ha
    obtain rfl := List.mem_singleton.mp hs
    obtain ⟨p,hp,eq⟩ := List.mem_map.mp ha
    cases eq
    exact .inl ⟨elems he hc (List.fst_mem_of_mem_zipIdx hp),trivial,rfl,by simp [Op.writes],nofun⟩
  case st =>
    simp only [check,Bool.and_eq_true,beq_iff_eq] at hc
    obtain ⟨rfl,hc⟩ := hc
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq,Prod.mk.injEq] at h
    obtain ⟨_,_,_,he,_,_,rfl,_⟩ := h
    intro st hs a ha
    obtain rfl := List.mem_singleton.mp hs
    obtain ⟨p,hp,eq⟩ := List.mem_map.mp ha
    cases eq
    refine .inl ⟨elems he hc (List.of_mem_zip hp).1,trivial,rfl,?_,nofun⟩
    intro _ ls hls fp v hmem
    obtain rfl := List.mem_singleton.mp hls
    obtain ⟨_,_,eq⟩ := List.mem_map.mp hmem
    cases eq
  case atom =>
    simp only [check,beq_iff_eq] at hc
    subst_vars
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq,Prod.mk.injEq] at h
    obtain ⟨_,_,_,he,_,_,_,_,rfl,_⟩ := h
    intro st hs a ha
    obtain rfl := List.mem_singleton.mp hs
    cases List.mem_singleton.mp ha
    exact .inl ⟨⟨_,rfl,bytes he⟩,trivial,rfl,by simp [NoRead],fun _ => bytes he⟩
  case spin => cases hc
  case shfl =>
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨_,_,_,_,_,_,h⟩ := h
    exact warp h
  case vote =>
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨_,_,h⟩ := h
    exact warp h
  case barWarp =>
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨_,_,_,_,h⟩ := h
    exact warp h
  all_goals
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq,Prod.mk.injEq] at h
    cases_type* Exists And
    subst_vars
    simp [Shape]

private theorem extra {i : Instr Reg} {y : Told} {p : Pick} (hi : Meet.extra i)
    (h : Instr.step (S.prog.env t) s y p i = some (r,z)) : Shape (S:=S) t r := by
  cases i <;> cases hi
  case redux =>
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨_,_,h⟩ := h
    exact warp h
  case elect =>
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨_,_,_,_,h⟩ := h
    exact warp h
  case cluArrive | cluWait =>
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨_,_,h⟩ := h
    rcases meetStep_cases h with ⟨_,rfl,_⟩|⟨_,rfl,_⟩ <;>
      simp [Shape,syncEvs,meetEv]
    exact ⟨.inr ⟨⟨_,_,_,rfl⟩,.inr (.inl ⟨_,_,rfl⟩)⟩,.inr ⟨⟨_,_,_,rfl⟩,.inr (.inl ⟨_,_,rfl⟩)⟩,
      .inr ⟨⟨_,_,_,rfl⟩,.inr (.inr ⟨_,rfl⟩)⟩⟩
  all_goals
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq,Prod.mk.injEq] at h
    cases_type* Exists And
    subst_vars
    simp [Shape]

variable (H : History gate S A B)
include H

private theorem valid (hv : Valid (S.prog.env t) s r z) : Shape (S:=S) t r := by
  unfold Valid at hv
  split at hv
  next g i hl =>
    rcases post_of_step hv with ⟨_,y,p,h⟩|⟨_,rfl,_⟩
    · rcases Meet.line H hl with hbar|other|other
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj hbar
        rw [Dispatch.Bar.step] at h
        split at h <;> cases h <;>
          simp [Shape,Dispatch.Bar.arrival,Dispatch.Bar.failed,barEvs,syncEvs,meetEv]
        exact ⟨.inr ⟨⟨_,_,_,rfl⟩,.inr (.inl ⟨_,_,rfl⟩)⟩,.inr ⟨⟨_,_,_,rfl⟩,.inr (.inl ⟨_,_,rfl⟩)⟩,.inr ⟨⟨_,_,_,rfl⟩,.inl rfl⟩,.inr ⟨⟨_,_,_,rfl⟩,.inl rfl⟩⟩
      · exact source other (line H hl) h
      · exact extra other h
    simp [Shape]
  next => contradiction

theorem record {i : Nat} (hr : (H.runs t)[i]? = some r) : Shape (S:=S) t r := by
  obtain ⟨_,hz⟩ := H.issued.1 t
  obtain ⟨_,_,_,step,_⟩ := issues_at hz hr
  rcases step with v|f
  · exact valid H v
  cases f with
  | error => simp [Shape,StepOut.fail]
  | unset _ _ _ v _ => exact failed (valid H v)

end Lachesis.Router.PrivatePlace
