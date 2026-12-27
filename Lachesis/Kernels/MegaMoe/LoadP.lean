import Kernels.MegaMoe.LoadU
import Kernels.MegaMoe.StageE

/-! # The lane that takes from the stages is the one that commits

A warp that elects chooses the same lane each time. So what the matrix unit's lane takes in a step is over with any later commit of its warp. -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World

set_option maxRecDepth 100000

/-- The elections behind a step's wait, for the lane that takes. -/
def askLs : List Nat := [2140, 2239]
def askT : List (Nat × Nat × Int) := [(0, 248, 0), (1170, 1172, 0), (1184, 1186, 0), (1921, 1923, 0), (1928, 2136, 0), (2136, 2141, 1), (2141, 2235, 0), (2235, 2240, 1), (2240, 2331, 0)]
theorem ask_pot : ∀ q < len, potOk (tab askT) ((stLs 6 0).map (·, 1) ++ askLs.map (·, -1)) q = true := tab_ok (by decide +kernel)
theorem com_pot : ∀ q < len, potOk (tab (elT 6 0)) (elW 6 0) q = true := tab_ok (by decide +kernel)
theorem ask_lines : (takeL.all fun x => soleOk (2140 + 99 * x.2) x.1 && decide (tab askT x.1 = some 0) && decide (tab (elT 6 0) x.1 = some 1)) = true := by decide +kernel
/-- The commits, and the elections before them. -/
def comL : List (Nat × Nat) := [(2209, 2202), (2306, 2299), (2318, 2312)]
theorem com_lines : (comL.all fun x => soleOk x.2 x.1 && decide (tab askT x.1 = some 0) && decide (tab (elT 6 0) x.1 = some 0)) = true := by decide +kernel

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {N : Nat → Nat}
namespace World

/-- **It is one lane**, and it takes before it commits. -/
theorem takes_first {t u : Thread k} (hm : Mate t u) (hw : wp t = 6 ∧ rk t = 0) {i iu δ K : Nat} (hx : (W.pc t i, δ) ∈ takeL) (hy : (W.pc u iu, K) ∈ comL) (hi : i < (W.runs t).length) (hiu : iu < (W.runs u).length) (hp : W.Past t i) (hp' : W.Past u iu) (h : stp W t i ≤ stp W u iu) : t = u ∧ i < iu := by
  have h1 := List.all_eq_true.1 ask_lines _ hx
  have h2 := List.all_eq_true.1 com_lines _ hy
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1 h2
  obtain ⟨⟨s1, a1⟩, b1⟩ := h1
  obtain ⟨⟨s2, a2⟩, b2⟩ := h2
  have hw' : wp u = 6 ∧ rk u = 0 := ⟨hm.2 ▸ hw.1, by rw [← hw.2]; unfold rk; rw [hm.1]⟩
  have split : ∀ {v : Thread k} {n : Nat} {L : List Nat}, wp v = 6 ∧ rk v = 0 → L.Nodup → weigh (W.st v) ((stLs 6 0).map (·, 1) ++ L.map (·, -1)) n = (stp W v n : Int) - (cntL L (W.st v) n : Int) := fun {v n L} hv hL => by
    rw [weigh_app, cntL_weigh (by decide), cntL_weigh hL]
    unfold stp; rw [hv.1, hv.2]; ring
  have ta := (W.way t).pot ask_pot hi.le ((W.way t).pc_lt hi) a1
  have tb := (W.way t).pot com_pot hi.le ((W.way t).pc_lt hi) b1
  have ua := (W.way u).pot ask_pot hiu.le ((W.way u).pc_lt hiu) a2
  have ub := (W.way u).pot com_pot hiu.le ((W.way u).pc_lt hiu) b2
  rw [split hw (by decide)] at ta
  rw [split hw' (by decide)] at ua
  unfold elW at tb ub
  rw [split hw (by decide)] at tb
  rw [split hw' (by decide)] at ub
  obtain rfl : t = u := W.same_lane hm (sole_led hi rfl (W.clean hp) s1) (sole_led hiu rfl (W.clean hp') s2)
  refine ⟨rfl, ?_⟩
  by_contra hc
  have g1 := cntL_mono (L := stLs (wp t) (rk t)) (st := W.st t) (show iu ≤ i by omega)
  have g2 := cntL_mono (L := elLs 6 0) (st := W.st t) (show iu ≤ i by omega)
  unfold stp at h tb ub
  omega

/-- **What the matrix unit takes is over with a commit** of that step or of a later one. -/
theorem take_done {c g : Nat} {e i0 s is : W.E} {t u : Thread k} {i δ iu j K : Nat} {b : Access Loc W.E .unit} {a : AsyncOp} (T : Takes W c g e t i δ i0 b a) (hs : W.H.issueOf s = some is) (hi : W.H.ev is = .own u (u, iu) j (.issue .commit)) (hy : (W.pc u iu, K) ∈ comL) (hu : wp u = 6 ∧ rk u = 0 ∧ ld u.1 = ld t.1) (h : g < stp W u iu) : W.H.CompletedBy e s := by
  have hm : Mate t u := ⟨block_eq (T.who.2.1.trans hu.2.1.symm) hu.2.2.symm, T.who.1.trans hu.1.symm⟩
  obtain ⟨rfl, hlt⟩ := takes_first hm ⟨T.who.1, T.who.2.1⟩ T.line hy (ev_lt T.issue) (ev_lt hi) (past_of T.issue) (past_of hi) (by rw [T.step]; exact h)
  have hob : W.H.obj e = false := by obtain ⟨o, v, h, -⟩ := T.op; simp [Exec.obj, Exec.acc?, T.ev, h, Op.obj]
  obtain ⟨b', hb'⟩ := issue_unit hs
  refine ⟨hob, .inr ⟨i0, a, ⟨by simp [Exec.issueOf, T.ev], by simp [Exec.asyncOp, T.issue]⟩, ?_⟩⟩
  unfold Exec.TrackedByArm
  rw [hb']
  refine ⟨po T.issue hi (.inl hlt), .inl ⟨by simp [Exec.asyncOp, hi], ?_⟩⟩
  rcases T.kind with ⟨x, y, ws, h⟩ | ⟨x, h⟩ <;> rw [h] <;> rfl
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.take_done
