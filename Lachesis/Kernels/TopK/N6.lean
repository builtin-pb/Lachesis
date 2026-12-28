import Kernels.TopK.N5
import Kernels.TopK.P3

/-! # The sums' steps, and the last round's -/

namespace Lachesis.TopK
open Front
noncomputable section
variable {k : KLaunch} {d : KDecoded}
variable [Behind]

section
variable (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k)
include h hρ

/-- **PROBE1's sum.** -/
theorem prb_sum_row {F L N B n b0 rm bz : Nat} {H : Nat → Nat → Nat} {M : Mem} {Ts : Nat → Nat → Tree} (hL2 : L ≤ 2 ^ 19) (hb : ∀ R b, H R b ≤ 65536) (hM : Grp k d h hρ L M) (hH : ∀ R < 8, ∀ t < 2048, Holds4 M (blk h hρ R) (148096 + 4 * t) (H R t))
    (hT : ∀ r < 8, ∀ q < 1024, Ts r q = (((T11372 (t := tb h hρ r q) F L (st L r) (ln L r) b0 rm (sg L r) bz).next []).next []).next [])
    (next : ∀ M' Ts', Grp k d h hρ L M' → (∀ R < 8, ∀ t < 2048, Holds4 M' (blk h hρ R) (148096 + 4 * t) (sm8 fun R => H R t)) → (∀ l, (∀ r < 8, ¬XsT k d h hρ 148096 r l) → (M l).plain → M' l = M l) →
      (∀ r < 8, ∀ q < 1024, Ts' r q = ((T11446 (t := tb h hρ r q) F L (st L r) (ln L r) b0 rm (sg L r) bz).next []).next []) → Row h hρ (N + 1) (B + 14) false n M' Ts') :
    Row h hρ (N + 1) (B + 14) false (n + 1) M Ts :=
  sum_row h hρ (o := 148096) (s1 := 4453) (s2 := 4490) (s := 4497) (End := fun r q => T11446 (t := tb h hρ r q) F L (st L r) (ln L r) b0 rm (sg L r) bz) (U := fun r q => prU (t := tb h hρ r q) F L (st L r) (ln L r) b0 rm (sg L r) bz)
    (by omega) (.inr (by omega)) hL2 (by omega) hb hM hH (fun _ _ _ _ => T11446_arr) (fun r hr q hq => by rw [hT r hr q hq]; exact (prb_sum h hρ hr hq).1) (fun r hr q hq => (prb_sum h hρ hr hq).2) next

/-- **A round's sum.** -/
theorem rs_sum_row {F m L N B n b0 pb nl i p rm : Nat} {c1 c2 : Nat → Nat} {bz bs : Nat → Nat → Nat} {H : Nat → Nat → Nat} {M : Mem} {Ts : Nat → Nat → Tree} (hL2 : L ≤ 2 ^ 19) (hb : ∀ R b, H R b ≤ 65536) (hM : Grp k d h hρ L M) (hH : ∀ R < 8, ∀ t < 2048, Holds4 M (blk h hρ R) (528 + 4 * t) (H R t))
    (hT : ∀ r < 8, ∀ q < 1024, Ts r q = (((rsA (tb h hρ r q) (rsc r q (st L r) (ln L r) b0 (bz r q) pb (sg L r) (bs r q) nl) i p rm (c1 r) (c2 r) (T14632 (t := tb h hρ r q) F (T12956 (t := tb h hρ r q) F m)) nl).next []).next []).next [])
    (next : ∀ M' Ts', Grp k d h hρ L M' → (∀ R < 8, ∀ t < 2048, Holds4 M' (blk h hρ R) (528 + 4 * t) (sm8 fun R => H R t)) → (∀ l, (∀ r < 8, ¬XsT k d h hρ 528 r l) → (M l).plain → M' l = M l) →
      (∀ r < 8, ∀ q < 1024, Ts' r q = ((rsS (tb h hρ r q) F m (rsc r q (st L r) (ln L r) b0 (bz r q) pb (sg L r) (bs r q) nl) i p rm (c1 r) (c2 r)).next []).next []) → Row h hρ (N + 1) (B + 14) false n M' Ts') :
    Row h hρ (N + 1) (B + 14) false (n + 1) M Ts :=
  sum_row h hρ (o := 528) (s1 := 7788) (s2 := 7796) (s := 7803) (End := fun r q => rsS (tb h hρ r q) F m (rsc r q (st L r) (ln L r) b0 (bz r q) pb (sg L r) (bs r q) nl) i p rm (c1 r) (c2 r)) (U := fun r q => rsU (tb h hρ r q) F m (rsc r q (st L r) (ln L r) b0 (bz r q) pb (sg L r) (bs r q) nl) i p rm (c1 r) (c2 r))
    (by omega) (.inl (by omega)) hL2 (by omega) hb hM hH (fun _ _ _ _ => rsS_arr) (fun r hr q hq => by rw [hT r hr q hq]; exact (rs_sum h hρ hr hq).1) (fun r hr q hq => (rs_sum h hρ hr hq).2) next

theorem fr6 {r o : Nat} (hr : r < 8) (h1 : 528 ≤ o) (h2 : o + 8192 ≤ 156416) (h3 : o % 8 = 0) : Fr2 (blk h hρ r) o (Rd6 k d h hρ r) (O6 k d h hρ r) where
  own := fun i h1 _ => ⟨.inl ⟨i, by omega, rfl⟩, rd6_sr h hρ hr i⟩
  tab := fun t _ l hl => by obtain ⟨_, _, rfl⟩ := wd_mem.1 hl; exact rd6_sr h hρ hr _
  lo := h1
  hi := h2
  al := h3
/-- What the prefix sums and the finder leave as it was. -/
theorem S3.off2 {L r : Nat} {M M' : Mem} (hr : r < 8) (hL : L ≤ 2 ^ 19) (hS : S3 k d h hρ L r M) (hp : ∀ l, O6 k d h hρ r l → (M' l).plain) (hs : Off2 (blk h hρ r) M M') : S3 k d h hρ L r M' := by
  refine ⟨fun l hl => ?_, fun l hl => ?_, fun p hp' j hj => ?_⟩
  · rw [hs l fun i _ _ e => ?_]; exact hS.given l hl
    subst e; exact not_given h (ρ := ρ) (.inl ⟨_, _, _, rfl⟩) hl
  · by_cases hx : ∃ i, 384 ≤ i ∧ i < 528 ∧ l = sr (blk h hρ r) i
    · obtain ⟨i, h1, _, rfl⟩ := hx; exact hp _ (.inl ⟨i, by omega, rfl⟩)
    · rw [hs l fun i h1 h2 e => hx ⟨i, h1, h2, e⟩]; exact hS.plain l hl
  · rw [hs _ fun i h1 h2 e => by have := sr_inj e; omega]; exact hS.score p hp' j hj

/-- **The step of the last round**: the sums, the finder, the staged scores once more, the counts sent round. -/
theorem last_row {F m L N B n b0 pb i p rm x pv rm' : Nat} {c1 c2 : Nat → Nat} {bz bs : Nat → Nat → Nat} {H : Nat → Nat} {M : Mem} {Ts : Nat → Nat → Tree} {G : Nat → Nat → Option (List Nat)} (hF : 4 ≤ F) (hL2 : 16384 < L ∧ L ≤ 2 ^ 19) (hpb : pb < 2) (hi : i + 1 = if pb = 1 then 2 else 3)
    (hs : cuH H 2048 ≤ 2 ^ 20) (hrm : rm ≤ 2 ^ 20) (hx : x < 2048) (hbin : IsBin (cuH H) rm x) (hpv : ∀ r < 8, ∀ q < 1024, (AluOp.add 32).apply [(AluOp.or 32).apply [(AluOp.shl 32).apply [x, shT pb i], p], AluOp.selp.apply [bz r q, 0, pb]] = pv) (hpv2 : pv < 2 ^ 32) (hrm' : rm' = rm - (cuH H 2048 - cuH H (x + 1))) (hrm2 : rm' ≤ 2048) (htot : pre (nA k d ρ L pv) 8 ≤ 2047)
    (hM : Grp k d h hρ L M) (hH : ∀ R < 8, ∀ t < 2048, Holds4 M (blk h hρ R) (528 + 4 * t) (H t))
    (hst : ∀ r < 8, ∀ q < 1024, Stay (eb h hρ r q) (mem0 k d) (Given k) (fun l => Shr (blk h hρ r) l ∨ Y6 k d h hρ r l) (G (q / 32)) [] (Ts r q))
    (hT : ∀ r < 8, ∀ q < 1024, Ts r q = ((rsS (tb h hρ r q) F m (rsc r q (st L r) (ln L r) b0 (bz r q) pb (sg L r) (bs r q) 1) i p rm (c1 r) (c2 r)).next []).next [])
    (next : ∀ M' Ts', En k d h hρ L pv rm' M' → (∀ r < 8, ∀ q < 1024, Ts' r q = ((T15759 (t := tb h hρ r q) F (st L r) rm' (nA k d ρ L pv r) (tE k d ρ L pv rm' r)).next []).next []) → Row h hρ (N + 6) (B + 348) false n M' Ts') :
    Row h hρ (N + 6) (B + 348) false (n + 1) M Ts := by
  refine own_row h hρ (fun r M' T' => Sn k d h hρ L r pv rm' M' ∧ ∀ q < 1024, T' q = T15759 (t := tb h hρ r q) F (st L r) rm' (nA k d ρ L pv r) (tE k d ρ L pv rm' r)) hM hst (fun r hr => ?_)
    (fun r hr M' T' hF => ⟨8892, fun q hq => by rw [hF.2 q hq]; exact arrX⟩) fun Ms Ts' M' hFn h1 h2 Ts'' hT'' => ?_
  · refine rnd2 h hρ (B := B + 339) (m := N + 3) (x := x) (cf := fun q => rsc r q (st L r) (ln L r) b0 (bz r q) pb (sg L r) (bs r q) 1) hr (fr6 h hρ hr (by omega) (by omega) (by omega)) (hM.o6 h hρ hr) hs hrm hx hbin (hH r hr) (hT r hr) fun M1 T1 hp1 hs1 hG hT1 => ?_
    refine Cta.end409 h hρ (B := B) (N := N) (x := x) (c := fun q => rsc r q (st L r) (ln L r) b0 (bz r q) pb (sg L r) (bs r q) 1) (s := st L r) hF hr hL2 (fun q hq => ⟨hpb, rfl, rfl, rfl, rfl, hi, hpv r hr q hq⟩) (by split at hi <;> omega) hx hs hrm hbin hG ((hM.s3 h hρ hr).off2 h hρ hr hL2.2 hp1 hs1) hpv2 hrm' hrm2 ?_ hp1
      (fun o ho => ⟨.inl ⟨o, ho, rfl⟩, rd6_sr h hρ hr o⟩) (fun R hR l hl => .inr ⟨R, hR, hl⟩) hT1 fun M' T' hp _ hS hT' => ⟨hp, hS, hT'⟩
    have : nA k d ρ L pv r ≤ pre (nA k d ρ L pv) 8 := by have h1 := pre_succ (f := nA k d ρ L pv) (n := r); have := pre_mono (f := nA k d ρ L pv) (show r + 1 ≤ 8 by omega); omega
    exact Nat.le_trans this htot
  · exact next M' Ts'' (sn_en h hρ (fun r hr => (hFn r hr).1) (fun r hr l hl => (h1 r hr l hl).2) fun l hl => glued h1 h2 (hM.last h hρ l hl)) fun r hr q hq => by rw [hT'' r hr q hq, (hFn r hr).2 q hq]
end
end
end Lachesis.TopK
#print axioms Lachesis.TopK.last_row
#print axioms Lachesis.TopK.prb_sum_row
