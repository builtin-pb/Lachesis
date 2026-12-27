import Kernels.MegaMoeEightGpus.LoadU
import Kernels.MegaMoeEightGpus.StageS

/-! # The lane that takes from the stages is the one that commits

A warp that elects chooses the same lane each time. So what the matrix unit's lane takes in a step is over with any later commit of its warp. -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

/-- The elections before the commits. -/
def commitE : List Nat := [2248, 2345]
def commitT : List (Nat × Nat × Int) := [(0, 286, 0), (1088, 1090, 0), (1102, 1104, 0), (1952, 1954, 0), (1959, 2182, 0), (2182, 2249, 1), (2249, 2281, 0), (2281, 2346, 1), (2346, 2377, 0)]
theorem commit_pot : ∀ q < tlen, potOk (tab commitT) [(2181, 1), (2280, 1), (2248, -1), (2345, -1)] q = true := tab_ok (by decide +kernel)
theorem take_lines : (takeL.all fun x => soleOk (2186 + 99 * x.2) x.1 && Nat.blt x.1 tlen && decide (tab commitT x.1 = some 1)) = true := by decide +kernel
/-- The commits, and the elections before them. -/
def commitL : List (Nat × Nat) := [(2255, 2248), (2352, 2345), (2364, 2358)]
theorem commit_lines : (commitL.all fun x => soleOk x.2 x.1 && Nat.blt x.1 tlen && decide (tab commitT x.1 = some 0)) = true := by decide +kernel

variable {k : Job} {C : Calls} {W : World k C}
namespace World

/-- **It is one lane**, and it takes before it commits. -/
theorem taker_lane {t u : Thread k} (hm : Mate t u) (hw : wp t = 6 ∧ rk t = 0) {i iu δ K : Nat} (hx : (W.pc t i, δ) ∈ takeL) (hy : (W.pc u iu, K) ∈ commitL) (hi : i < (W.runs t).length) (hiu : iu < (W.runs u).length) (hp : W.Past t i) (hp' : W.Past u iu) (h : stp W t i ≤ stp W u iu) : t = u ∧ i < iu := by
  have h1 := List.all_eq_true.1 take_lines _ hx
  have h2 := List.all_eq_true.1 commit_lines _ hy
  simp only [Bool.and_eq_true, decide_eq_true_eq, blt_dec] at h1 h2
  obtain ⟨⟨s1, l1⟩, a1⟩ := h1
  obtain ⟨⟨s2, l2⟩, a2⟩ := h2
  obtain rfl := soles hm hi hiu rfl rfl (W.clean hp) (W.clean hp') s1 s2
  refine ⟨rfl, ?_⟩
  have split : ∀ n, weigh (W.st t) [(2181, 1), (2280, 1), (2248, -1), (2345, -1)] n = (stp W t n : Int) - (cntL commitE (W.st t) n : Int) := fun n => by
    have two : ∀ {K K' : Nat}, K ≠ K' → ∀ n, cntL [K, K'] (W.st t) n = cnt (W.st t) K n + cnt (W.st t) K' n := fun {K K'} h n => by
      induction n with
      | zero => rfl
      | succ n ih =>
        simp only [cntL, cnt, ih, List.mem_cons, List.not_mem_nil, or_false]
        split_ifs <;> omega
    unfold stp; rw [hw.1, hw.2, show stLs 6 0 = [2181, 2280] from rfl, show commitE = [2248, 2345] from rfl, two (by decide), two (by decide)]
    simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; omega
  have ta := (W.way t).pot commit_pot hi.le l1 a1
  have ub := (W.way t).pot commit_pot hiu.le l2 a2
  rw [split] at ta ub
  by_contra hc
  have g1 := cntL_mono (L := stLs (wp t) (rk t)) (st := W.st t) (show iu ≤ i by omega)
  have g2 := cntL_mono (L := commitE) (st := W.st t) (show iu ≤ i by omega)
  unfold stp at h ta ub
  omega

/-- **What the matrix unit takes is over with a commit** of that step or of a later one. -/
theorem take_done {c g : Nat} {e i0 s is : W.E} {t u : Thread k} {i δ iu j K : Nat} {b : Access Loc W.E .unit} {a : AsyncOp} (T : Takes W c g e t i δ i0 b a) (hs : W.H.issueOf s = some is) (hi : W.H.ev is = .own u (u, iu) j (.issue .commit)) (hy : (W.pc u iu, K) ∈ commitL) (hu : wp u = 6 ∧ rk u = 0 ∧ ld u.1 = ld t.1) (h : g < stp W u iu) : W.H.CompletedBy e s := by
  have hm : Mate t u := ⟨block_eq (T.who.2.1.trans hu.2.1.symm) hu.2.2.symm, T.who.1.trans hu.1.symm⟩
  obtain ⟨rfl, hlt⟩ := taker_lane hm ⟨T.who.1, T.who.2.1⟩ T.line hy (ev_lt T.issue) (ev_lt hi) (past_of T.issue) (past_of hi) (by rw [T.step]; exact h)
  have hob : W.H.obj e = false := by obtain ⟨o, v, h, -⟩ := T.op; simp [Exec.obj, Exec.acc?, T.ev, h, Op.obj]
  obtain ⟨b', hb'⟩ := issue_unit hs
  refine ⟨hob, .inr ⟨i0, a, ⟨by simp [Exec.issueOf, T.ev], by simp [Exec.asyncOp, T.issue]⟩, ?_⟩⟩
  unfold Exec.TrackedByArm
  rw [hb']
  refine ⟨po T.issue hi (.inl hlt), .inl ⟨by simp [Exec.asyncOp, hi], ?_⟩⟩
  rcases T.kind with ⟨x, y, ws, h⟩ | ⟨x, h⟩ <;> rw [h] <;> rfl
end World
end Lachesis.MegaMoeEightGpus
