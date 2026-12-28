import Kernels.TopK.N8
import Kernels.TopK.E9

/-! # A long row with a probed bin, from the third step to the end -/

namespace Lachesis.TopK
open Front
noncomputable section
variable {k : KLaunch} {d : KDecoded}
variable [Behind]

section
variable {ρ L : Nat}
/-- Before any round: all of the row, and 2,048 wanted. -/
theorem among_all (hL2 : 16384 < L) : Among k d ρ L (fun _ => True) (fun _ => False) 2048 := by
  have h0 : Cn k d ρ L (fun _ => False) = 0 := by by_contra hn; obtain ⟨_, _, h⟩ := Cn_ex (Nat.pos_of_ne_zero hn); exact h
  have h1 : Cn k d ρ L (fun _ => True) = L := by
    have e := cs3_all (k := k) (d := d) (ρ := ρ) hL2
    rw [cs3_hb, show ((List.range 8).map fun R => num (ln L R) fun p => kb k d ρ L R p < 1024).sum = pre (fun R => num (ln L R) fun p => kb k d ρ L R p < 1024) 8 from rfl, pre_sm8] at e
    exact (congrArg sm8 (funext fun R => num_congr fun p _ => ⟨fun _ => kb_lt, fun _ => trivial⟩)).trans e
  exact ⟨by omega, by omega, by omega, fun u _ v _ _ => ⟨False.elim, fun h => h.1 trivial⟩⟩
/-- After the first ten bits: the scores of the margin's bin. -/
theorem among_bin (hL2 : 16384 < L) {b0 : Nat} (hb0 : b0 < 1024) (hbin : IsBin3 k d ρ L b0) : Among k d ρ L (fun u => sbn u = b0) (fun u => b0 < sbn u) (2048 - abv3 k d ρ L b0) := by
  have cs (n : Nat) : cs3 k d ρ L n = Cn k d ρ L fun u => sbn u < n := by
    rw [cs3_hb, show ((List.range 8).map fun R => num (ln L R) fun p => kb k d ρ L R p < n).sum = pre (fun R => num (ln L R) fun p => kb k d ρ L R p < n) 8 from rfl, pre_sm8]
    exact congrArg sm8 (funext fun R => num_congr fun p _ => by rw [kb_sbn])
  have e0 : Cn k d ρ L (fun _ => True) = L := by
    have e := cs3_all (k := k) (d := d) (ρ := ρ) hL2; rw [cs] at e
    exact (Cn_congr fun u hu => ⟨fun _ => sbn_lt hu, fun _ => trivial⟩).trans e
  have e1 : Cn k d ρ L (fun _ => True) = Cn k d ρ L (fun u => sbn u < b0 + 1) + Cn k d ρ L fun u => b0 < sbn u := Cn_add (fun u => ⟨fun _ => by omega, fun _ => trivial⟩) fun u h => by omega
  have e2 : Cn k d ρ L (fun u => sbn u < b0 + 1) = Cn k d ρ L (fun u => sbn u < b0) + Cn k d ρ L fun u => sbn u = b0 := Cn_add (fun u => by omega) fun u h => by omega
  have h1 := hbin.1; have h2 := hbin.2
  rw [cs] at h1 h2
  have h3 : abv3 k d ρ L b0 = L - Cn k d ρ L fun u => sbn u < b0 + 1 := by unfold abv3; rw [cs]
  rw [h3]
  exact ⟨by omega, by omega, by omega, fun u hu v hv s => ⟨fun g => ⟨by omega, ek_lt_of_sbn hu hv (by omega)⟩, fun ⟨h4, h5⟩ => by have := sbn_mono hu hv (Nat.le_of_lt h5); omega⟩⟩
omit [Behind] in
theorem ek_hi {u : Nat} (hu : u < 65536) : ek u + 65536 ≤ 2 ^ 32 := by unfold ek; split <;> [omega; (split <;> omega)]
end

section
variable (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k)

/-- **What is asked of the text for the steps after the third**: whatever its threads are told, a block stores in its own memory, its counts in the others' and at last its row's output; its threads meet at known lines. -/
structure Wide6 (k : KLaunch) (d : KDecoded) (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k) (F : Nat) (G G' : Nat → Nat → Option (List Nat)) : Prop where
  probe : ∀ r < 8, ∀ q < 1024, ∀ L s n b0 rm g bz, Stay (eb h hρ r q) (mem0 k d) (Given k) (fun l => Shr (blk h hρ r) l ∨ Y6 k d h hρ r l) (G (q / 32)) [] (((T11446 (t := tb h hρ r q) F L s n b0 rm g bz).next []).next [])
  round : ∀ r < 8, ∀ q < 1024, ∀ m c i p rm c1 c2, c.nl ≠ 0 → Stay (eb h hρ r q) (mem0 k d) (Given k) (fun l => Shr (blk h hρ r) l ∨ Y6 k d h hρ r l) (G (q / 32)) [] (((rsS (tb h hρ r q) F m c i p rm c1 c2).next []).next [])
  single : ∀ r < 8, ∀ q < 1024, ∀ s n b0 bz pp rd lo rm g ab lg bs, Stay (eb h hρ r q) (mem0 k d) (Given k) (fun l => Shr (blk h hρ r) l ∨ Y6 k d h hρ r l) (G (q / 32)) [] (((T12156 (t := tb h hρ r q) F s n b0 bz pp rd lo rm g ab lg bs).next []).next [])
  last : ∀ r < 8, ∀ q < 1024, ∀ s rm na ne, Stay (eb h hρ r q) (mem0 k d) (Given k) (fun l => Shr (blk h hρ r) l ∨ Mine k ρ l) (G' (q / 32)) [] (((T15759 (t := tb h hρ r q) F s rm na ne).next []).next [])
  last1 : ∀ r < 8, ∀ q < 1024, ∀ s rm na ne, Stay (eb h hρ r q) (mem0 k d) (Given k) (fun l => Shr (blk h hρ r) l ∨ Mine k ρ l) (G' (q / 32)) [] (((T12662 (t := tb h hρ r q) F s rm na ne).next []).next [])
include h hρ

omit h hρ [Behind] in
theorem or_dig {a b s : Nat} (hb : b < 2 ^ s) (h2 : a * 2 ^ s + b < 2 ^ 32) : AluOp.apply (.or 32) [AluOp.apply (.shl 32) [b, 0], a * 2 ^ s] = a * 2 ^ s + b := by
  rw [a_shl, show Nat.min (0 % 2 ^ 32) 32 = 0 from rfl, Nat.pow_zero, Nat.mul_one, a_or, Nat.mod_eq_of_lt (show b < 2 ^ 32 by omega), Nat.or_comm, or_add hb, Nat.mod_eq_of_lt h2]

omit h hρ in
theorem pv_probe {b x y : Nat} (hy : y < 2048) (h1 : b + 2048 * x + 65536 ≤ 2 ^ 32) : (AluOp.add 32).apply [(AluOp.or 32).apply [(AluOp.shl 32).apply [y, shT 1 1], 2048 * x], AluOp.selp.apply [b, 0, 1]] = b + 2048 * x + y := by
  have e : AluOp.selp.apply [b, 0, 1] = b := rfl
  have e2 : shT 1 1 = 0 := by decide +kernel
  rw [e2, show 2048 * x = x * 2 ^ 11 by omega, or_dig (show y < 2 ^ 11 by omega) (by omega), e, a_add]; omega

/-- **A long row whose bin is probed**, of less than 131,072 scores. -/
theorem row_probe {F L N B n b0 : Nat} {M : Mem} {Ts : Nat → Nat → Tree} {G G' : Nat → Nat → Option (List Nat)} (W : Wide6 k d h hρ F G G') (hF : 6 ≤ F) (hL3 : L = len k ρ) (hL2 : 16384 < L ∧ L ≤ 2 ^ 19) (hL1 : L < 131072) (hb0 : b0 < 1024) (hbin : IsBin3 k d ρ L b0) (htot : 2048 < tot k d ρ L b0) (hp : probed b0) (hM : Grp k d h hρ L M)
    (hh : ∀ R < 8, ∀ b < 1024, Holds4 M (blk h hρ R) (528 + 4 * b) (tot k d ρ L b)) (hT : ∀ r < 8, ∀ q < 1024, Ts r q = ((T2123 (t := tb h hρ r q) F L (st L r) (ln L r) (sg L r)).next []).next []) :
    Row h hρ (N + 10) (B + 428) false (n + 7) M Ts := by
  have hf1 {u : Nat} (hu : u < 65536) (s : sbn u = b0) := bs_in hu s hp
  refine clu_cast (by omega) (by omega) (step3b h hρ (N := N + 6) (B := B + 100) (n := n + 6) (by omega) hL3 hL2 hb0 hbin htot hp hM hh hT fun M1 T1 hM1 hH1 hT1 => ?_)
  refine clu_cast (by omega) (by omega) (prb_sum_row h hρ (N := N + 9) (B := B + 414) (n := n + 5) hL2.2 (fun R _ => (num_le _ _).trans (ln_le hL2.2)) hM1 hH1 hT1 fun M2 T2 hM2 hH2 _ hT2 => ?_)
  -- the sub-bin
  generalize hH0 : (fun t => sm8 fun R => num (ln L R) fun p => kb k d ρ L R p = b0 ∧ sb1 k d ρ L R b0 p = t) = H at *
  have hH2 : ∀ R < 8, ∀ t < 2048, Holds4 M2 (blk h hρ R) (148096 + 4 * t) (H t) := fun R hR t ht => by rw [← hH0]; exact hH2 R hR t ht
  obtain ⟨a1, a2, ⟨x, hx, hb⟩, a4⟩ := (among_bin (k := k) (d := d) (ρ := ρ) hL2.1 hb0 hbin).round hL2.2 (f := fun u => (ek u - bs b0) / 2048) (H := H) (fun u hu s => by have := hf1 hu s; omega)
    (fun u hu v hv s s' he => Nat.div_le_div_right (by omega)) fun t _ => by rw [← hH0]; exact congrArg sm8 (funext fun R => num_congr fun p _ => by rw [kb_sbn]; rfl)
  have hA := a4 x hx hb
  generalize 2048 - abv3 k d ρ L b0 = rm at *
  have hlo : bs b0 + 2048 * x + 65536 ≤ 2 ^ 32 := by
    obtain ⟨u, hu, s, s'⟩ := Cn_ex (Nat.lt_of_lt_of_le hA.pos hA.le); have := hf1 hu s; have := ek_hi hu; omega
  refine clu_cast (by omega) (by omega) (probe_row h hρ (N := N + 3) (B := B + 99) (n := n + 4) (x := x) (by omega) hL2 hL1 hb0 hp a1 (by omega) hx hb hM2 hH2 (fun r hr q hq => by rw [hT2 r hr q hq]; exact W.probe r hr q hq _ _ _ _ _ _ _) hT2 fun M3 T3 hM3 hH3 hT3 => ?_)
  generalize rm - (cuH H 2048 - cuH H (x + 1)) = rm1 at *
  simp only [show nlP L = 1 by rw [nlP_eq hL2.2, show ind (L < 131072) = 1 from ite_eq_left hL1]] at hT3
  refine clu_cast (by omega) (by omega) (rs_sum_row h hρ (N := N + 9) (B := B + 414) (n := n + 3) (bz := fun _ _ => bs b0) (c1 := fun _ => 0) (c2 := fun _ => 0) hL2.2 (fun R _ => (num_le _ _).trans (ln_le hL2.2)) hM3 hH3 hT3 fun M4 T4 hM4 hH4 _ hT4 => ?_)
  -- the pivot
  generalize hH0' : (fun t => sm8 fun R => H1t k d ρ L R b0 x t) = H' at *
  have hH4 : ∀ R < 8, ∀ t < 2048, Holds4 M4 (blk h hρ R) (528 + 4 * t) (H' t) := fun R hR t ht => by rw [← hH0']; exact hH4 R hR t ht
  obtain ⟨b1, b2, ⟨y, hy, hby⟩, b4⟩ := hA.round hL2.2 (f := fun u => ek u - bs b0 - 2048 * x) (H := H') (fun u hu ⟨s, s'⟩ => by have := hf1 hu s; omega)
    (fun u hu v hv _ _ he => by omega) fun t _ => by
      rw [← hH0']; exact congrArg sm8 (funext fun R => num_congr fun p _ => ⟨fun ⟨s, s'⟩ => ⟨⟨s, by omega⟩, by omega⟩, fun ⟨⟨s, s'⟩, s''⟩ => ⟨s, by have := hf1 val_lt s; omega⟩⟩)
  obtain ⟨p1, p2, p3, p4, p5⟩ := (b4 y hy hby).pivot (pv := bs b0 + 2048 * x + y) fun u hu ⟨⟨s, s'⟩, s''⟩ => by have := hf1 hu s; omega
  refine clu_cast (by omega) (by omega) (last_row h hρ (N := N + 4) (B := B + 80) (n := n + 2) (x := y) (bz := fun _ _ => bs b0) (c1 := fun _ => 0) (c2 := fun _ => 0) (by omega) hL2 (by omega) rfl b1 (by omega) hy hby (pv := bs b0 + 2048 * x + y) (fun _ _ _ _ => pv_probe hy hlo) p4 rfl p2 p1 hM4 hH4 (fun r hr q hq => by rw [hT4 r hr q hq]; exact W.round r hr q hq _ _ _ _ _ _ _ Nat.one_ne_zero) hT4 fun M5 T5 hE hT5 => ?_)
  exact clu_cast (by omega) (by omega) (end409_row h hρ (N := N + 8) (B := B + 402) (n := n + 1) (by omega) hL2 p2 p1 hL3 p3 p5 hE (fun r hr q hq => by rw [hT5 r hr q hq]; exact W.last r hr q hq _ _ _ _) hT5)
end
end
end Lachesis.TopK
#print axioms Lachesis.TopK.row_probe
