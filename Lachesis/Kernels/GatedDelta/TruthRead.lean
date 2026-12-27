import Kernels.GatedDelta.TruthCross
import Proofs.Kit.Value.Observe

/-! # A read whose bytes are known, wherever each comes from -/

namespace Lachesis.GatedDelta
open Front Flow Warp

theorem bytes_ext : ∀ {n x y : Nat}, x < 256 ^ n → y < 256 ^ n → (∀ i < n, bits x (8 * i) 8 = bits y (8 * i) 8) → x = y
  | 0, x, y, hx, hy, _ => by rw [pow_zero] at hx hy; omega
  | n + 1, x, y, hx, hy, h => by
    have h0 := h 0 (by omega)
    simp only [bits, Nat.mul_zero, pow_zero, Nat.div_one] at h0
    have ih := bytes_ext (n := n) (x := x / 256) (y := y / 256) (by rw [pow_succ] at hx; omega) (by rw [pow_succ] at hy; omega) fun i hi => by
      have := h (i + 1) (by omega)
      simp only [bits] at this ⊢
      rwa [show 8 * (i + 1) = 8 + 8 * i by omega, pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at this
    have e : (2 : Nat) ^ 8 = 256 := by decide
    rw [e] at h0
    omega

theorem read_bytes {I : Ids} {E : Type} {G : Exec I E} (wf : G.WF) {r : E} (hr : G.Reads r) {ls : List I.Loc} (hf : G.fp r = ls)
    (h8 : ∀ l ∈ ls, (G.space l).bits = 8) (h0 : ls ≠ []) {y : Nat} (hy : y < 256 ^ ls.length)
    (src : ∀ i l w, ls[i]? = some l → G.rf w l r → ∃ n p, G.wv w = .num n ∧ (G.fp w)[p]? = some l ∧ bits n (8 * p) 8 = bits y (8 * i) 8) : G.rv r = .num y := by
  have ret := wf.rv_wf r hr
  rw [hf] at ret
  have from_ : ∀ i l, ls[i]? = some l → ∃ w, G.rf w l r := fun i l hi => wf.rf_total r l hr (by rw [Exec.In, hf]; exact List.mem_of_getElem? hi)
  rcases ret with ⟨ho, w, l, hw, e⟩ | ⟨⟨x, hx, hb⟩, sl⟩
  · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 (hf ▸ (wf.rf_wf _ _ _ hw).2.2.2 : l ∈ ls)
    obtain ⟨n, _, hn, -⟩ := src i l w hi hw
    rw [e, hn] at ho; cases ho
  rw [hx]
  have hb : x < 256 ^ ls.length := by
    have : ∀ (l : List I.Loc), (∀ a ∈ l, (G.space a).bits = 8) → (l.map fun a => (G.space a).bits).sum = 8 * l.length := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons a l ih => intro h; simp [h a (by simp), ih fun b hb => h b (by simp [hb])]; omega
    rw [this ls h8, pow_mul] at hb; exact hb
  congr 1
  refine bytes_ext hb hy fun i hi => ?_
  have hi' := List.getElem?_eq_getElem hi
  obtain ⟨w, hw⟩ := from_ i _ hi'
  obtain ⟨n, p, hn, hp, e⟩ := src i _ w hi' hw
  have := (sl w _ hw).2 i p (bits n (8 * p) 8) hi' hp (by rw [h8 _ (List.getElem_mem hi), hn]; rfl)
  rw [hx, h8 _ (List.getElem_mem hi)] at this
  rw [← e]; exact Option.some.inj this

end Lachesis.GatedDelta
