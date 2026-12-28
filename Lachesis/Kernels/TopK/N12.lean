import Kernels.TopK.N9
import Kernels.TopK.L7
import Kernels.TopK.R11
import Kernels.TopK.S10

/-! # The longest rows whose bin is probed, from the third step to the end -/

namespace Lachesis.TopK
open Front
noncomputable section
variable {k : KLaunch} {d : KDecoded}
variable [Behind]

section
variable (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k)
include h hρ

/-- **The longest rows whose bin is probed.** -/
theorem row_listed {F L N B n b0 : Nat} {M : Mem} {Ts : Nat → Nat → Tree} (hF : 6 ≤ F) (hL3 : L = len k ρ) (hL2 : 16384 < L ∧ L ≤ 2 ^ 19) (hL1 : 131072 ≤ L) (hb0 : b0 < 1024) (hbin : IsBin3 k d ρ L b0) (htot : 2048 < tot k d ρ L b0) (hp : probed b0) (hM : Grp k d h hρ L M)
    (hh : ∀ R < 8, ∀ b < 1024, Holds4 M (blk h hρ R) (528 + 4 * b) (tot k d ρ L b)) (hT : ∀ r < 8, ∀ q < 1024, Ts r q = ((T2123 (t := tb h hρ r q) F L (st L r) (ln L r) (sg L r)).next []).next []) :
    Row h hρ (N + 10) (B + 428) false (n + 7) M Ts := by
  have W := wide6 (F := F) h hρ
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
  refine clu_cast (by omega) (by omega) (probe_row2 h hρ (N := N + 1) (B := B + 30) (n := n + 4) (x := x) (G := fun _ => G5 false) (by omega) hL2 hL1 hb0 hp a1 (by omega) hx hb (by omega) hM2 hH2 (fun r hr q hq => by rw [hT2 r hr q hq]; exact W.probe r hr q hq _ _ _ _ _ _ _) hT2 fun M3 T3 hM3 hH3 hE3 hT3 => ?_)
  generalize rm - (cuH H 2048 - cuH H (x + 1)) = rm1 at *
  refine clu_cast (by omega) (by omega) (rs_sum_row h hρ (N := N + 9) (B := B + 414) (n := n + 3) (c1 := fun r => eN k d ρ L (bs b0 + 2048 * x) r) (c2 := fun r => aN k d ρ L (bs b0 + 2048 * x) r) (bz := fun _ _ => bs b0) hL2.2 (fun R _ => (num_le _ _).trans (ln_le hL2.2)) hM3 hH3 hT3 fun M4 T4 hM4 hH4 hk4 hT4 => ?_)
  have hE4 : ∀ R < 8, Ex2 (blk h hρ R) (ln L R) (kp k d ρ L R) (bs b0 + 2048 * x) M4 := fun R hR => by
    have own {o v : Nat} (ho : o + 4 ≤ 528 ∨ 8720 ≤ o) (hv : Holds4 M3 (blk h hρ R) o v) : Holds4 M4 (blk h hρ R) o v := hv.eq_of fun l hl hp => hk4 l (fun r hr hx => by
      obtain ⟨_, _, i, g1, g2, e⟩ := xsT_shr h hρ hr hx; obtain ⟨j, hj, e'⟩ := wd_mem.1 hl; rw [e'] at e; simp only [sr, Loc.byte.injEq] at e; have := e.2.2; omega) hp
    have hE := hE3 R hR
    refine ⟨own (by omega) hE.a, own (by omega) hE.e, fun y hy => let ⟨v, a, b⟩ := hE.slot y hy; ⟨v, a, own (by omega) b⟩, fun hn => ?_, fun hn => ?_⟩
    · obtain ⟨f, a, b⟩ := hE.front hn; exact ⟨f, fun y hy => ⟨(a y hy).1, (a y hy).2.1, own (by omega) (a y hy).2.2⟩, b⟩
    · obtain ⟨f, a, b⟩ := hE.back hn; exact ⟨f, fun y hy => ⟨(a y hy).1, (a y hy).2.1, own (by omega) (a y hy).2.2⟩, b⟩
  -- the pivot
  generalize hH0' : (fun t => sm8 fun R => H1t k d ρ L R b0 x t) = H' at *
  have hH4 : ∀ R < 8, ∀ t < 2048, Holds4 M4 (blk h hρ R) (528 + 4 * t) (H' t) := fun R hR t ht => by rw [← hH0']; exact hH4 R hR t ht
  obtain ⟨b1, b2, ⟨y, hy, hby⟩, b4⟩ := hA.round hL2.2 (f := fun u => ek u - bs b0 - 2048 * x) (H := H') (fun u hu ⟨s, s'⟩ => by have := hf1 hu s; omega)
    (fun u hu v hv _ _ he => by omega) fun t _ => by
      rw [← hH0']; exact congrArg sm8 (funext fun R => num_congr fun p _ => ⟨fun ⟨s, s'⟩ => ⟨⟨s, by omega⟩, by omega⟩, fun ⟨⟨s, s'⟩, s''⟩ => ⟨s, by have := hf1 val_lt s; omega⟩⟩)
  obtain ⟨p1, p2, p3, p4, p5⟩ := (b4 y hy hby).pivot (pv := bs b0 + 2048 * x + y) fun u hu ⟨⟨s, s'⟩, s''⟩ => by have := hf1 hu s; omega
  refine clu_cast (by omega) (by omega) (flags_row h hρ (N := N + 6) (B := B + 419) (n := n + 2) (x := y) (G := fun _ => G5 true) hL2 hL1 b1 (by omega) hy hby (pv_probe hy hlo) rfl hM4 hH4 hE4 (fun r hr q hq => by rw [hT4 r hr q hq]; exact list1_stay h hρ (fun R hR l hl => ⟨R, hR, hl⟩) hr hq rfl ((nlP_eq hL2.2).trans (ite_eq_right (by omega)))) hT4 fun M5 T5 hM5 hfl hB5 hT5 => ?_)
  generalize bs b0 + 2048 * x = lo at *
  by_cases hw : ∀ r < 8, aN k d ρ L lo r + eN k d ρ L lo r ≤ 2048
  · refine clu_cast (by omega) (by omega) (counts_row h hρ (N := N + 6) (B := B + 417) (n := n + 1) (pv := lo + y) (lo := lo) (G := fun _ => G5 false) (by omega) hL3 hL2 (by omega) p4 p2 hw hM5 (fun r hr j hj => ?_) (fun r hr => hB5 r hr (hw r hr))
      (fun r hr q hq => by rw [hT5 r hr q hq]; exact list2_stay h hρ hr hq _ _ _ _ _ _ _) hT5 fun M6 T6 hM6 hc6 hB6 hT6 => ?_)
    · have := hfl j hj r hr; have e : fl1 (eN k d ρ L lo j) (aN k d ρ L lo j) = 1 := ite_eq_left (by have := hw j hj; omega)
      rwa [e] at this
    · exact clu_cast (by omega) (by omega) (endL_row h hρ (N := N + 7) (B := B + 388) (n := n) (pv := lo + y) (lo := lo) (G := fun _ => G5 false) (by omega) hL3 hL2 (by omega) p4 p2 p3 p5 hw p1 hM6 hc6 hB6 (fun r hr q hq => by rw [hT6 r hr q hq]; exact list3_stay h hρ _ _ _ _ _) hT6)
  · push Not at hw
    obtain ⟨r0, hr0, hw⟩ := hw
    refine clu_cast (by omega) (by omega) (back_row h hρ (N := N + 6) (B := B + 80) (n := n + 1) (f := fun r => fl1 (eN k d ρ L lo r) (aN k d ρ L lo r)) (by omega) hL2 hM5 (fun r hr j hj => hfl j hj r hr) (fun j _ => by unfold fl1; split <;> decide) ⟨r0, hr0, ite_eq_right (by omega)⟩ p4 p2 p1 hT5 fun M6 T6 hE hT6 => ?_)
    exact clu_cast (by omega) (by omega) (end409_row h hρ (N := N + 8) (B := B + 402) (n := n) (G := fun _ => G5 false) (by omega) hL2 p2 p1 hL3 p3 p5 hE (fun r hr q hq => by rw [hT6 r hr q hq]; exact W.last r hr q hq _ _ _ _) hT6)
end
end
end Lachesis.TopK
#print axioms Lachesis.TopK.row_listed
