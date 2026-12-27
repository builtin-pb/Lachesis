import Kernels.DeepSeekRouter.Origin
import Kernels.DeepSeekRouter.Cluster.Barrier
import Proofs.Exist.SingleLine

/-! # The cluster word can occur only at its own round

The classifier is independent of reached program counters. In particular,
it applies to the records after an unset-register failure. Cluster
instructions have an immediate full mask and an unguarded site. -/

namespace Lachesis.Router.ClusterWord
open Front

variable {gate : Gate} {S : Launches} {A B : Launched} {t : S.Thread}
    {s z : TState Reg} {r : Record}

def Quiet (r : Record) : Prop :=
  ∀ st ∈ r.own, ∀ x ∈ st, ∀ κ c d, (some κ,Loc.cround c d) ∉ x.fp

theorem Quiet.failed (h : Quiet r) : Quiet r.fail := by
  intro st hs x hx
  rcases List.mem_append.mp hs with hs | hs
  · exact h st hs x hx
  obtain rfl := List.mem_singleton.mp hs
  obtain rfl := List.mem_singleton.mp hx
  simp [Ev.fp]

private theorem placed (h : Dispatch.Bar.Located (S := S) t r) : Quiet r := by
  intro st hs x hx κ c d he
  obtain ⟨sp,b,n,loc⟩ := h.2 st hs x hx _ he
  rw [History.locate] at loc
  obtain ⟨l,hl,he'⟩ := Option.map_eq_some_iff.mp loc
  obtain rfl : l = .cround c d := (Prod.mk.inj he').2
  have h := Realizable.Layout.locate hl
  simp [Realizable.Layout.Data,Realizable.Cell,Realizable.Byte] at h

private theorem warp {i v y p so ord}
    (h : meetStep (S.prog.env t) s i v ord y p [] so = some (r,z)) : Quiet r := by
  simp only [meetStep,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq] at h
  obtain ⟨_,_,_,_,_,_,h⟩ := h
  split at h <;> split at h <;> cases h <;>
    simp [Quiet,StepOut.fail,syncEvs,meetEv,Ev.fp,History.meet]

private theorem warp_clock {i v y p so ord}
    (h : meetStep (S.prog.env t) s i v ord y p [] so = some (r,z))
    (hz : ∀ a : TState Reg, so = some a → a.clu = s.clu) : z.clu = s.clu := by
  cases so with
  | none =>
    simp only [meetStep,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq] at h
    obtain ⟨_,_,_,_,_,_,h⟩ := h
    split at h <;> cases h <;> rfl
  | some a =>
    rcases meetStep_cases h with ⟨_,_,rfl⟩|⟨_,_,rfl⟩
    · exact hz a rfl
    · rfl

def plain : Instr Reg → Bool
  | .spin .. => false
  | .redux .. | .elect .. | .mapa .. | .approx .. => true
  | i => Dispatch.Bar.ordinary i

private def check : Guard Reg × Instr Reg → Bool
  | (none,.bar (.imm 0) (.imm 0) .sync)
  | (none,.cluArrive .release)
  | (none,.cluWait) => true
  | (_,i) => plain i

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
private theorem body (g : Gate) : ∀ d ∈ programs g, d.body.all check = true := by
  cases g <;> decide +kernel

theorem line (H : History gate S A B) {n : Nat} {g i}
    (hl : (S.prog.env t).code[n]? = some (g,i)) :
    (g,i) = (none,.bar (.imm 0) (.imm 0) .sync) ∨ (g,i) = (none,.cluArrive .release) ∨
    (g,i) = (none,.cluWait) ∨ plain i = true := by
  have mem : (g,i) ∈ S.launches[t.1].d.body ∨ i = .asyncWait .start ∨ i = .bra 0 := by
    have h := List.mem_of_getElem? hl
    obtain ⟨κ,c,u⟩ := t
    simp only [Launches.prog] at h
    split at h
    · exact .inl h
    simp only [startAfter,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
    tauto
  rcases mem with hm|rfl|rfl
  · have hi := List.all_eq_true.mp (body gate _ (H.accepts.2.1 _ (List.getElem_mem t.1.isLt)).1) (g,i) hm
    unfold check at hi
    split at hi <;> grind only
  · exact .inr (.inr (.inr rfl))
  · exact .inr (.inr (.inr rfl))

private theorem plain_quiet {i : Instr Reg} {y : Told} {p : Pick} (hi : plain i)
    (h : Instr.step (S.prog.env t) s y p i = some (r,z)) : Quiet r := by
  cases i <;> cases hi
  case redux =>
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨_,_,h⟩ := h
    exact warp h
  case elect =>
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨_,_,_,_,h⟩ := h
    exact warp h
  case mapa | approx =>
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq,Prod.mk.injEq] at h
    cases_type* Exists And
    subst_vars
    simp [Quiet,Ev.fp]
  all_goals
    rcases Dispatch.Bar.source (by rfl) h with loc|⟨_,_,_,h⟩
    · exact placed loc
    · exact warp h

set_option maxHeartbeats 800000 in
private theorem plain_clock {i : Instr Reg} {y : Told} {p : Pick} (hi : plain i)
    (h : Instr.step (S.prog.env t) s y p i = some (r,z)) : z.clu = s.clu := by
  cases i <;> cases hi
  case shfl =>
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨_,_,_,_,_,_,h⟩ := h
    apply warp_clock h
    intro a he
    obtain ⟨x,_,rfl⟩ := Option.map_eq_some_iff.mp he
    rfl
  case redux | vote =>
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨_,_,h⟩ := h
    exact warp_clock h (by intro a he; cases he; rfl)
  case elect | barWarp =>
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨_,_,_,_,h⟩ := h
    exact warp_clock h (by intro a he; cases he; rfl)
  all_goals
    simp only [Instr.step,loadStep,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq,Prod.mk.injEq] at h
    cases_type* Exists And
    subst_vars
    first | rfl | exact (Exist.Single.registerClocks Prod.fst _ _ _).2

theorem ordinary {i : Instr Reg} {y : Told} {p : Pick} (hi : plain i)
    (h : Instr.step (S.prog.env t) s y p i = some (r,z)) : Quiet r ∧ z.clu = s.clu :=
  ⟨plain_quiet hi h,plain_clock hi h⟩

end Lachesis.Router.ClusterWord
