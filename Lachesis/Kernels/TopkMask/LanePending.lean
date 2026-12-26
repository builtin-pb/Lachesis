import Kernels.TopkMask.LaneBarrier
import Kernels.TopkMask.Stream
import Proofs.Kit.Warp.Later

/-! # A pending wait has already started its instruction

The leader's polling read follows a test. Both waits at a barrier
and the wait at a shuffle follow a warp offer. All other lines have
no blocking access, even when the step has an appended failure.
-/

namespace Lachesis.TopkMask.History
open Front Exec
variable {S : Launches} {t : S.Thread} {r : Record} {s z : TState Reg}
    {L : Type}

def OpensWait (y : Ev L) : Prop :=
  (∃ l o v, y = .meet l o v) ∨ (∃ addr order c v, y = .acc ⟨addr,.read order (.test c) v⟩)

private def Started (r : StepOut L) : Prop :=
  ∀ (k j : Nat) (a : Access L Empty .thread),
    (r.own[k]?).bind (·[j]?) = some (.acc a) → a.op.blocks →
      0 < k ∧ ∃ y, (r.own[0]?).bind (·[0]?) = some y ∧ OpensWait y

private theorem early {xs : List (Ev L)} {ys : List (List (Ev L))}
    (no : ∀ a, Ev.acc a ∈ xs → a.op.blocks = false)
    (head : (∃ y, xs[0]? = some y ∧ OpensWait y) ∨ ys = []) :
    Started ⟨xs :: ys,[]⟩ := by
  intro k j a ha hb
  cases k with
  | zero =>
    have h : xs[j]? = some (.acc a) := ha
    exact (Bool.false_ne_true ((no a (List.mem_of_getElem? h)).symm.trans hb)).elim
  | succ k =>
    rcases head with ⟨y,h,o⟩|rfl
    · exact ⟨by omega,y,h,o⟩
    · simp at ha

private theorem Started.failed {r : StepOut L} [DecidableEq L] (h : Started r) :
    Started r.fail := by
  intro k j a ha hb
  obtain hx | ⟨_,_,bad⟩ := Warp.fail_at.mp ha
  · obtain ⟨lt,y,hy,o⟩ := h k j a hx hb
    exact ⟨lt,y,Warp.fail_at.mpr (.inl hy),o⟩
  · cases bad

private theorem warp_first {i v y p so}
    (h : meetStep (S.prog.env t) s i v false y p [] so = some (r,z)) :
    Started r := by
  simp only [meetStep,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq] at h
  obtain ⟨_,_,_,_,_,_,h⟩ := h
  split at h <;> split at h <;> cases h <;>
    refine early ?_ (.inl ⟨_,rfl,.inl ⟨_,_,_,rfl⟩⟩)
  all_goals simp [Op.blocks,meetEv]

private theorem ordinary_first {i : Instr Reg} {y : Told} {p : Pick} (hi : Bar.ordinary i)
    (h : Instr.step (S.prog.env t) s y p i = some (r,z)) : Started r := by
  cases i <;> cases hi
  case shfl =>
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨_,_,_,_,_,_,h⟩ := h
    exact warp_first h
  all_goals
    simp only [Instr.step,loadStep,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq,Prod.mk.injEq] at h
    cases_type* Exists And
    subst_vars
  case ld | st | red =>
    refine early ?_ (.inr rfl)
    intro a ha
    obtain ⟨_,_,eq⟩ := List.mem_map.mp ha
    obtain rfl := (Ev.acc.inj eq).symm
    rfl
  case spin =>
    refine early ?_ (.inl ⟨_,rfl,.inr ⟨_,_,_,_,rfl⟩⟩)
    simp [Op.blocks]
  all_goals first
    | simp [Started]; done
    | refine early ?_ (.inr rfl); simp [Op.blocks]

private theorem valid_started (H : History S) (h : Valid (S.prog.env t) s r z) : Started r := by
  unfold Valid at h
  split at h
  next g i hl =>
    rcases post_of_step h with ⟨_,_,_,step⟩|⟨_,rfl,_⟩
    · rcases Bar.line H hl with hbar|other
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj hbar
        rw [Bar.step (H.barCount t) (H.peers t)] at step
        split at step <;> cases step <;> refine early ?_ (.inl ⟨_,rfl,.inl ⟨_,_,_,rfl⟩⟩)
        all_goals simp [meetEv,Op.blocks]
      · exact ordinary_first other step
    · simp [Started]
  next => contradiction

theorem stage_zero (H : History S) {E : Type}
    {X : Exec (ids S.Thread (Nat × Nat) (Nat × Nat) (Option Nat × Loc) S.host) E}
    {b : E} {i k j : Nat} {x}
    (he : X.ev b = .own t (t,i) k x) (ho : ownAt H.runs t i k j = some x)
    (hb : X.blocks b) : 0 < k ∧ ∃ y, ownAt H.runs t i 0 0 = some y ∧ OpensWait y := by
  obtain ⟨r,hr,hx⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨_,hz⟩ := H.issued.1 t
  obtain ⟨s,z,h⟩ := issued_at hz hr
  have started : Started r := by
    rcases h with h|h
    · exact H.valid_started h
    cases h with
    | error => exact Started.failed (by simp [Started])
    | unset _ _ _ hv _ => exact (H.valid_started hv).failed
  cases x with
  | acc a =>
    have block : a.op.blocks := by
      obtain ⟨_,op⟩ := a
      cases op
      case' read => cases ‹Use .thread›
      case' rmw =>
        cases ‹Option (Use .thread)›
        case' some => cases ‹Use .thread›
      all_goals simp [blocks,acc?,he,Op.mapR,Op.blocks] at hb ⊢
    obtain ⟨hk,y,hy,o⟩ := started _ _ _ hx block
    exact ⟨hk,y,by rw [ownAt,hr]; exact hy,o⟩
  | _ => simp [blocks,acc?,he] at hb

end Lachesis.TopkMask.History
#print axioms Lachesis.TopkMask.History.stage_zero
