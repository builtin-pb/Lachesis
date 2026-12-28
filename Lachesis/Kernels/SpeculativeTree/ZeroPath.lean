import Kernels.SpeculativeTree.Walk
import Kernels.SpeculativeTree.ZeroDraw
import Kernels.SpeculativeTree.ZeroSum

/-! A zero-weight prediction cannot be at an accepted edge. At the last
position it also has zero residual, since the max cannot create mass. -/

namespace Lachesis.SpeculativeTree.Zero
open Lachesis.Float
variable {x : Batch} {b K i z : Nat} {δ : ℝ} {u : Coins}

theorem last_prediction (ht : (x.tree b).Valid x.nodes x.vocab)
    (h0 : 0 < x.nodes) (hs : Sampling x b K δ) (h : zeroAt x b u i z) :
    let t := x.tree b
    let w := walk t x.single x.acc u (x.depth - 1) 0
    let r := residual t w x.vocab
    i + 1 = (emitted x b u).length ∧ z = x.vocab-1 ∧
    let m := x.chunks
    let s := ((List.range m).scanl (fun a c => fp .add a (chunkSum r c)) 0)[m]?.getD 0
    (¬below (u.scale s) 0) → ∀ j, r j = 0 := by
  let t := x.tree b
  let w := walk t x.single x.acc u (x.depth - 1) 0
  let r := residual t w x.vocab
  obtain ⟨hz,p,hp,hq⟩ := h
  change (w.accepted.map t.token ++ [draw r x.vocab u])[i]? = some z at hz
  change (0 :: w.accepted)[i]? = some p at hp
  by_cases hi : i < w.accepted.length
  · rw [List.getElem?_append_left (by simpa), List.getElem?_map,
      List.getElem?_eq_getElem hi, Option.map_some, Option.some.injEq] at hz
    subst z
    obtain ⟨hpn, hv, hb⟩ := walk_edge (u := u) (single := x.single) (acc := x.acc)
      (d := x.depth-1) ht h0 hp (List.getElem?_eq_getElem hi)
    exact ((below_zero_iff (hs.probabilities p hpn _ hv).1).mp hb).ne' hq |>.elim
  have hil : i < (0 :: w.accepted).length := (List.getElem?_eq_some_iff.mp hp).choose
  rw [List.length_cons] at hil
  obtain rfl : i = w.accepted.length := by omega
  rw [List.getElem?_append_right (by simp), List.length_map, Nat.sub_self] at hz
  have he : draw r x.vocab u = z := Option.some.inj hz
  have ep : p = w.stop := Option.some.inj (hp.symm.trans walk_last)
  subst p
  have hs' : w.stop < x.nodes := by
    obtain ⟨rank, hr⟩ := ht.acyclic
    exact (walk_stop (u := u) (single := x.single) (acc := x.acc) (d := x.depth-1) hr h0).1
  have hpr := hs.probabilities _ hs'
  have hzero : r z = 0 := by
    by_cases hv : z < x.vocab
    · unfold r residual
      rw [ite_eq_left hv]
      dsimp only
      split
      · exact pick_sub_self (hpr z hv)
      · exact (pick_sub_zero (hpr z hv)).2.2.mpr hq
    · simp [r, residual, hv]
  have hr : ∀ j, (¬below 0 (r j)) → r j = 0 := by
    intro j hn
    rcases residual_nonneg (w := w) hpr j with hj | ⟨hf, hp⟩
    · exact hj
    · exact (hn ((below_zero_iff hf).mpr hp)).elim
  have hnot : ¬below 0 (r (draw r x.vocab u)) := by
    rw [he,hzero]
    decide
  obtain ⟨hfinal, hempty⟩ := draw_zero hr (fun j hj => by simp [r, residual, hj.not_gt]) hnot
  exact ⟨by simp [emitted, w, t], he.symm.trans hfinal, hempty⟩

end Lachesis.SpeculativeTree.Zero
