import Kernels.TopK.M7i

/-! # A middle row's ties, all of them -/

namespace Lachesis.TopK
open Front
variable {k : KLaunch} {d : KDecoded}

/-- The ties as candidates: the pool, with their keys. -/
theorem Ties.cand {ρ a n : Nat} {f I V : Nat → Nat} (h : Ties k d ρ a n f I V) (hn : n ≤ 2048) :
    Pool k d ρ a f (fun j => j < 2048 ∧ (cand0 n I V).ac j = 1) (cand0 n I V).id ∧ ∀ j, j < 2048 ∧ (cand0 n I V).ac j = 1 → (cand0 n I V).ke j = ek (sco k d ρ ((cand0 n I V).id j)) := by
  have act {j : Nat} : (j < 2048 ∧ (cand0 n I V).ac j = 1) ↔ j < n := by simp only [cand0]; split <;> omega
  have hid {j : Nat} (hj : j < n) : (cand0 n I V).id j = I j := by simp only [cand0]; rw [ite_eq_left hj]
  refine ⟨⟨fun j hj => ?_, fun i j hi hj e => ?_, fun i hi j hj => ?_, fun p hp h1 h2 j hj => ?_⟩, fun j hj => ?_⟩
  · have hj := act.1 hj; rw [hid hj]; exact h.lt j hj
  · have hi := act.1 hi; have hj := act.1 hj; rw [hid hi, hid hj] at e; exact h.inj i hi j hj e
  · have hj := act.1 hj; rw [hid hj]; exact h.off i hi j hj
  · have hj := act.1 hj; rw [hid hj]; exact h.low p hp h1 (fun j' hj' e => h2 j' (act.2 hj') (by rw [hid hj', e])) j hj
  · have hj := act.1 hj; rw [hid hj]; simp only [cand0]; rw [ite_eq_left hj, h.val j hj, tk_ek (sco_lt ..)]

section
variable (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k)
include h hρ

theorem ties_done {n F B ab hb : Nat} {M : Mem} {Ts : Nat → Tree} {I V : Nat → Nat} (hF : 6 ≤ F) (hab : ab ≤ 2047) (hhb : hb ≤ 2048) (htot : 2048 < hb + ab) (hlen : 2048 ≤ len k ρ) (hM : Tied k d ρ (blk h hρ 0) ab hb I V M)
    (hT : ∀ q < 1024, Ts q = (T1327 (t := th h (blk h hρ 0) q) F ab hb (hb + ab)).next []) : Solo h hρ (B + 46) (n + 32) 5 M Ts := by
  have e (q : Nat) := T1327_next (t := th h (blk h hρ 0) q) F ab hb (tot := hb + ab) (by omega) htot
  have g32 : gtU hb 32 = ind (32 < hb) := by rw [gtU, a_gtu, Nat.mod_eq_of_lt (show hb < 2 ^ 32 by omega)]; rfl
  have g64 : gtU hb 64 = ind (64 < hb) := by rw [gtU, a_gtu, Nat.mod_eq_of_lt (show hb < 2 ^ 32 by omega)]; rfl
  by_cases h32 : 32 < hb
  · by_cases h64 : 64 < hb
    · refine many0 h hρ (n := n + 31) h64 hhb hM (fun q hq => by rw [hT q hq, e, g32, br_pos (ind_ne.2 h32), g64, br_pos (ind_ne.2 h64)]) fun M1 T1 e1 hM1 hz1 hD1 hT1 => ?_
      refine many1 h hρ (n := n + 30) hM1 hz1 hT1 fun M2 T2 X hM2 hz2 hX hXe hT2 => ?_
      obtain ⟨f, hld, hts⟩ := hM.lead
      obtain ⟨hPl, hK⟩ := hts.cand hhb
      refine many2 h hρ hF (fun f l => ⟨fun j _ => ?_, fun j _ => ?_, ?_, ?_, ?_⟩) hld hPl hK hM2 hz2 hX (fun b hb32 h0 i j hi hj => ?_) hT2
      · simp only [cand0]; split <;> omega
      · simp only [cand0]; split
        · have := (hM.small j ‹_›).1; omega
        · decide
      · change ab + sb 2048 ab = 2048; rw [sb_eq (by omega) (by decide)]; omega
      · change 0 < sb 2048 ab; rw [sb_eq (by omega) (by decide)]; omega
      · rw [cand0_all hhb]; change sb 2048 ab ≤ _; rw [sb_eq (by omega) (by decide)]; omega
      · have key {i : Nat} (hi : i < 2048 ∧ (cand0 hb I V).ac i = 1) : ((cand0 hb I V).ke i).testBit b = (tk (V 0)).testBit b := by
          have hi' : i < hb := by obtain ⟨_, h⟩ := hi; simp only [cand0] at h; split at h <;> omega
          simp only [cand0]; rw [ite_eq_left hi']
          exact hD1 (i % 1024) (by omega) b hb32 (hXe _ (by omega) b hb32 (h0 _ (by omega))) i (by omega) hi'
        rw [key hi, key hj]
    · exact mid6_64 h hρ (n := n + 31) h32 (by omega) hab (by omega) hlen hM fun q hq => by rw [hT q hq, e, g32, br_pos (ind_ne.2 h32), g64, br_zero (ind_eq.2 h64)]
  · exact mid6_32 h hρ (n := n + 31) (by omega) hab (by omega) hlen hM fun q hq => by rw [hT q hq, e, g32, br_zero (ind_eq.2 h32)]
end
end Lachesis.TopK
#print axioms Lachesis.TopK.ties_done
