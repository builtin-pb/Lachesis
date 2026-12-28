import Kernels.TopK.N6
import Kernels.TopK.R3

/-! # The steps of the rounds between, and PROBE1's after its sum -/

namespace Lachesis.TopK
open Front
noncomputable section
variable {k : KLaunch} {d : KDecoded}
variable [Behind]

/-- Whether the bin's keys are not to be listed, when PROBE1 answered: the row is short. -/
def nlP (L : Nat) : Nat := AluOp.apply (.not 1) [lgA L 1 1]
omit [Behind] in
theorem nlP_eq {L : Nat} (hL : L ≤ 2 ^ 19) : nlP L = ind (L < 131072) := by
  unfold nlP lgA
  have t {x : Nat} (hx : x < 2 ^ 31) : toInt 32 x = x := by unfold toInt; omega
  rw [a_gts, t (by omega), t (x := L) (by omega)]
  by_cases h : L < 131072
  · rw [show ind ((131071 : Nat) < (L : Int)) = 0 from ind_eq.2 (by omega), show ind (L < 131072) = 1 from ite_eq_left h]; decide +kernel
  · rw [show ind ((131071 : Nat) < (L : Int)) = 1 from ite_eq_left (by omega), show ind (L < 131072) = 0 from ite_eq_right h]; decide +kernel
theorem big1_eq {c : RsP} {L : Nat} (hL : L ≤ 2 ^ 19) (hc : c.nl = nlP L) : big1 c 1 = 0 ↔ 131072 ≤ L := by
  unfold big1
  rw [hc, nlP_eq hL, show (AluOp.setp .ne 32 false).apply [1, 1] = 0 by decide +kernel, or1_zero, ind_mod]; omega

section
variable (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k)
include h hρ

theorem tab6 {r : Nat} : ∀ t < 2048, ∀ l ∈ wd (blk h hρ r) (528 + 4 * t), O6 k d h hρ r l := fun t _ l hl => own_wd h hρ (by omega) hl

/-- **The step of a round that another follows**, for a bin that is not probed. -/
theorem mid_row {F m L N B n b0 nl i p rm x : Nat} {c1 c2 : Nat → Nat} {bz : Nat → Nat → Nat} {H : Nat → Nat} {M : Mem} {Ts : Nat → Nat → Tree} {G : Nat → Nat → Option (List Nat)} (hF : 9 ≤ F) (hL : L = len k ρ) (hL2 : 16384 < L ∧ L ≤ 2 ^ 19) (hi : i < 2)
    (hs : cuH H 2048 ≤ 2 ^ 20) (hrm : rm ≤ 2 ^ 20) (hx : x < 2048) (hbin : IsBin (cuH H) rm x) (hpv2 : AluOp.apply (.or 32) [AluOp.apply (.shl 32) [x, shT 0 i], p] < 2 ^ 32)
    (hM : Grp k d h hρ L M) (hH : ∀ R < 8, ∀ t < 2048, Holds4 M (blk h hρ R) (528 + 4 * t) (H t))
    (hst : ∀ r < 8, ∀ q < 1024, Stay (eb h hρ r q) (mem0 k d) (Given k) (fun l => Shr (blk h hρ r) l ∨ Y6 k d h hρ r l) (G (q / 32)) [] (Ts r q))
    (hT : ∀ r < 8, ∀ q < 1024, Ts r q = ((rsS (tb h hρ r q) F (m + 1) (rsc r q (st L r) (ln L r) b0 (bz r q) 0 (sg L r) (bsA (tb h hρ r q) (st L r)) nl) i p rm (c1 r) (c2 r)).next []).next [])
    (next : ∀ M' Ts', Grp k d h hρ L M' → (∀ R < 8, ∀ t < 2048, Holds4 M' (blk h hρ R) (528 + 4 * t) (H3t k d ρ L R (i + 1) (AluOp.apply (.or 32) [AluOp.apply (.shl 32) [x, shT 0 i], p]) t)) →
      (∀ r < 8, ∀ q < 1024, Ts' r q = (((rsA (tb h hρ r q) (rsc r q (st L r) (ln L r) b0 (bz r q) 0 (sg L r) (bsA (tb h hρ r q) (st L r)) nl) (i + 1) (AluOp.apply (.or 32) [AluOp.apply (.shl 32) [x, shT 0 i], p]) (rm - (cuH H 2048 - cuH H (x + 1))) (c1 r) (c2 r) (T14632 (t := tb h hρ r q) F (T12956 (t := tb h hρ r q) F m)) nl).next []).next []).next []) → Row h hρ (N + 6) (B + 91) false n M' Ts') :
    Row h hρ (N + 6) (B + 91) false (n + 1) M Ts := by
  generalize hpv : AluOp.apply (.or 32) [AluOp.apply (.shl 32) [x, shT 0 i], p] = pv at hpv2 next
  generalize hr' : rm - (cuH H 2048 - cuH H (x + 1)) = rm' at next
  refine own_row h hρ (fun r M' T' => S3 k d h hρ L r M' ∧ (∀ t < 2048, Holds4 M' (blk h hρ r) (528 + 4 * t) (H3t k d ρ L r (i + 1) pv t)) ∧ ∀ q < 1024, T' q = (rsA (tb h hρ r q) (rsc r q (st L r) (ln L r) b0 (bz r q) 0 (sg L r) (bsA (tb h hρ r q) (st L r)) nl) (i + 1) pv rm' (c1 r) (c2 r) (T14632 (t := tb h hρ r q) F (T12956 (t := tb h hρ r q) F m)) nl).next []) hM hst (fun r hr => ?_)
    (fun r hr M' T' hF => ⟨7785, fun q hq => by rw [hF.2.2 q hq]; exact rs_arr⟩) fun Ms Ts' M' hFn h1 h2 Ts'' hT'' => ?_
  · refine rnd2 h hρ (B := B + 82) (m := N + 3) (x := x) (cf := fun q => rsc r q (st L r) (ln L r) b0 (bz r q) 0 (sg L r) (bsA (tb h hρ r q) (st L r)) nl) hr (fr6 h hρ hr (by omega) (by omega) (by omega)) (hM.o6 h hρ hr) hs hrm hx hbin (hH r hr) (hT r hr) fun M1 T1 hp1 hs1 hG hT1 => ?_
    have hS1 := (hM.s3 h hρ hr).off2 h hρ hr hL2.2 hp1 hs1
    refine clr3 h hρ (B := B + 84) (n := N + 2) (cf := fun q => rsc r q (st L r) (ln L r) b0 (bz r q) 0 (sg L r) (bsA (tb h hρ r q) (st L r)) nl) (by omega) hr hi (fun _ _ => rfl) hx hs hrm hbin hG hp1 (tab6 h hρ) (fun l hl => by rcases hl with hl | hl <;> (obtain ⟨_, _, rfl⟩ := wd_mem.1 hl; exact rd6_sr h hρ hr _)) hT1 fun M2 T2 hp2 hs2 h0 hT2 => ?_
    have hS2 := hS1.tab h hρ (fun t ht l hl => hp2 l (tab6 h hρ t ht l hl)) hs2
    rw [hpv, hr'] at hT2
    refine cnt3 h hρ (B := B) (n := N + 1) (cf := fun q => rsc r q (st L r) (ln L r) b0 (bz r q) 0 (sg L r) (bsA (tb h hρ r q) (st L r)) nl) hF hr hL hL2 (by omega) hpv2 (fun _ _ => ⟨rfl, bsA_val h hρ hr hL hL2, rfl⟩) hS2.given hp2 (fun t ht l hl => ⟨tab6 h hρ t ht l hl, by obtain ⟨_, _, rfl⟩ := wd_mem.1 hl; exact rd6_sr h hρ hr _⟩) (fun l hl => rd6_given h hρ l hl) h0 hT2 fun M3 T3 hp3 hs3 hH3 hT3 => ?_
    have hS3 := hS2.tab h hρ (fun t ht l hl => hp3 l (tab6 h hρ t ht l hl)) hs3
    have hA {q : Nat} (hq : q < 1024) : ∃ K K', T3 q = .act (.arr 7785) K ∧ K [] = .act (.await 7786) K' := by rw [hT3 q hq]; exact rs_arr
    refine Cta.idle (B := B + 90) hp3 (fun _ h => by cases h) (fun q hq => by obtain ⟨K, _, e, _⟩ := hA hq; rw [e]; exact ⟨rfl, rfl, .inl rfl⟩) fun M4 T4 hs4 hT4 => .inl ⟨.inr ⟨7785, fun q hq => by rw [hT4 q hq]; exact hA hq⟩, ?_⟩
    obtain rfl : M4 = M3 := funext hs4
    exact ⟨hp3, hS3, hH3, fun q hq => by rw [hT4 q hq, hT3 q hq]; rfl⟩
  · refine next M' Ts'' (hM.own h hρ hL2.2 (fun r hr => (hFn r hr).1.score) h1 h2) (fun r hr t ht j hj => ?_) fun r hr q hq => by rw [hT'' r hr q hq, (hFn r hr).2.2 q hq]
    rw [(h1 r hr _ (.inl ⟨_, by omega, rfl⟩)).2]; exact (hFn r hr).2.1 t ht j hj

/-- **PROBE1's step after its sum**: the finder, the pivot's sub-bin; every staged score of it counted by its place there. -/
theorem probe_row {F L N B n b0 rm x : Nat} {H : Nat → Nat} {M : Mem} {Ts : Nat → Nat → Tree} {G : Nat → Nat → Option (List Nat)} (hF : 5 ≤ F) (hL2 : 16384 < L ∧ L ≤ 2 ^ 19) (hL1 : L < 131072) (hb0 : b0 < 1024) (hp : probed b0)
    (hs : cuH H 2048 ≤ 2 ^ 20) (hrm : rm ≤ 2 ^ 20) (hx : x < 2048) (hbin : IsBin (cuH H) rm x) (hM : Grp k d h hρ L M) (hH : ∀ R < 8, ∀ t < 2048, Holds4 M (blk h hρ R) (148096 + 4 * t) (H t))
    (hst : ∀ r < 8, ∀ q < 1024, Stay (eb h hρ r q) (mem0 k d) (Given k) (fun l => Shr (blk h hρ r) l ∨ Y6 k d h hρ r l) (G (q / 32)) [] (Ts r q))
    (hT : ∀ r < 8, ∀ q < 1024, Ts r q = ((T11446 (t := tb h hρ r q) F L (st L r) (ln L r) b0 rm (sg L r) (bs b0)).next []).next [])
    (next : ∀ M' Ts', Grp k d h hρ L M' → (∀ R < 8, ∀ t < 2048, Holds4 M' (blk h hρ R) (528 + 4 * t) (H1t k d ρ L R b0 x t)) →
      (∀ r < 8, ∀ q < 1024, Ts' r q = (((rsA (tb h hρ r q) (rsc r q (st L r) (ln L r) b0 (bs b0) 1 (sg L r) (bsA (tb h hρ r q) (st L r)) (nlP L)) 1 (2048 * x) (rm - (cuH H 2048 - cuH H (x + 1))) 0 0 (T14632 (t := tb h hρ r q) F (T12956 (t := tb h hρ r q) F (F - 1))) (nlP L)).next []).next []).next []) → Row h hρ (N + 7) (B + 329) false n M' Ts') :
    Row h hρ (N + 7) (B + 329) false (n + 1) M Ts := by
  generalize hr' : rm - (cuH H 2048 - cuH H (x + 1)) = rm' at next
  have hrm2 : rm' < 2 ^ 32 := by omega
  let cf (r q : Nat) : RsP := rsc r q (st L r) (ln L r) b0 (bs b0) 1 (sg L r) (bsA (tb h hρ r q) (st L r)) (nlP L)
  refine own_row h hρ (fun r M' T' => S3 k d h hρ L r M' ∧ (∀ t < 2048, Holds4 M' (blk h hρ r) (528 + 4 * t) (H1t k d ρ L r b0 x t)) ∧ ∀ q < 1024, T' q = (rsA (tb h hρ r q) (cf r q) 1 (2048 * x) rm' 0 0 (T14632 (t := tb h hρ r q) F (T12956 (t := tb h hρ r q) F (F - 1))) (nlP L)).next []) hM hst (fun r hr => ?_)
    (fun r hr M' T' hF => ⟨7785, fun q hq => by rw [hF.2.2 q hq]; exact rs_arr⟩) fun Ms Ts' M' hFn h1 h2 Ts'' hT'' => ?_
  · have hstl := st_le hr hL2.1
    refine prb2 h hρ (B := B + 320) (m := N + 3) (x := x) hr (fr6 h hρ hr (by omega) (by omega) (by omega)) (hM.o6 h hρ hr) hs hrm hx hbin (hH r hr) (hT r hr) fun M1 T1 hp1 hs1 hG hT1 => ?_
    have hS1 := (hM.s3 h hρ hr).off2 h hρ hr hL2.2 hp1 hs1
    have hG1 := hG.w1; rw [hr'] at hG1
    refine clr1 h hρ (B := B + 317) (n := N + 2) (x := x) (rm := rm') (by omega) hr hL2 hp (by omega) hrm2 hp1 (tab6 h hρ) (fun l hl => by rcases hl with hl | hl <;> (obtain ⟨_, _, rfl⟩ := wd_mem.1 hl; exact rd6_sr h hρ hr _)) hG.w0 hG1 hT1 fun M2 T2 hp2 hs2 h0 hT2 => ?_
    have hS2 := hS1.tab h hρ (fun t ht l hl => hp2 l (tab6 h hρ t ht l hl)) hs2
    refine cnt1 h hρ (B := B) (n := N + 1) (cf := cf r) hF hr hL2 (fun q _ => ⟨rfl, rfl, hb0, rfl, rfl, rfl, fun e => ?_⟩) hp (by omega) hS2 hp2 (fun t ht l hl => ⟨tab6 h hρ t ht l hl, by obtain ⟨_, _, rfl⟩ := wd_mem.1 hl; exact rd6_sr h hρ hr _⟩) (fun l hl => by obtain ⟨_, _, _, _, rfl⟩ := hl; exact rd6_sr h hρ hr _) h0 hT2 fun M3 T3 hS3 hp3 hs3 hH3 hT3 => ?_
    · have := (big1_eq (c := cf r q) hL2.2 rfl).1 e
      omega
    have hA {q : Nat} (hq : q < 1024) : ∃ K K', T3 q = .act (.arr 7785) K ∧ K [] = .act (.await 7786) K' := by rw [hT3 q hq]; exact rs_arr
    refine Cta.idle (B := B + 328) hp3 (fun _ h => by cases h) (fun q hq => by obtain ⟨K, _, e, _⟩ := hA hq; rw [e]; exact ⟨rfl, rfl, .inl rfl⟩) fun M4 T4 hs4 hT4 => .inl ⟨.inr ⟨7785, fun q hq => by rw [hT4 q hq]; exact hA hq⟩, ?_⟩
    obtain rfl : M4 = M3 := funext hs4
    exact ⟨hp3, hS3, hH3, fun q hq => by rw [hT4 q hq, hT3 q hq]; rfl⟩
  · refine next M' Ts'' (hM.own h hρ hL2.2 (fun r hr => (hFn r hr).1.score) h1 h2) (fun r hr t ht j hj => ?_) fun r hr q hq => by rw [hT'' r hr q hq, (hFn r hr).2.2 q hq]
    rw [(h1 r hr _ (.inl ⟨_, by omega, rfl⟩)).2]; exact (hFn r hr).2.1 t ht j hj

/-- **PROBE1's step after its sum, for the longest rows**: with the counts, the lists of the scores above the pivot's sub-bin and in it. -/
theorem probe_row2 {F L N B n b0 rm x : Nat} {H : Nat → Nat} {M : Mem} {Ts : Nat → Nat → Tree} {G : Nat → Nat → Option (List Nat)} (hF : 5 ≤ F) (hL2 : 16384 < L ∧ L ≤ 2 ^ 19) (hL1 : 131072 ≤ L) (hb0 : b0 < 1024) (hp : probed b0)
    (hs : cuH H 2048 ≤ 2 ^ 20) (hrm : rm ≤ 2 ^ 20) (hx : x < 2048) (hbin : IsBin (cuH H) rm x) (hlo : bs b0 + 2048 * x + 2047 < 2 ^ 32) (hM : Grp k d h hρ L M) (hH : ∀ R < 8, ∀ t < 2048, Holds4 M (blk h hρ R) (148096 + 4 * t) (H t))
    (hst : ∀ r < 8, ∀ q < 1024, Stay (eb h hρ r q) (mem0 k d) (Given k) (fun l => Shr (blk h hρ r) l ∨ Y6 k d h hρ r l) (G (q / 32)) [] (Ts r q))
    (hT : ∀ r < 8, ∀ q < 1024, Ts r q = ((T11446 (t := tb h hρ r q) F L (st L r) (ln L r) b0 rm (sg L r) (bs b0)).next []).next [])
    (next : ∀ M' Ts', Grp k d h hρ L M' → (∀ R < 8, ∀ t < 2048, Holds4 M' (blk h hρ R) (528 + 4 * t) (H1t k d ρ L R b0 x t)) → (∀ R < 8, Ex2 (blk h hρ R) (ln L R) (kp k d ρ L R) (bs b0 + 2048 * x) M') → 
      (∀ r < 8, ∀ q < 1024, Ts' r q = (((rsA (tb h hρ r q) (rsc r q (st L r) (ln L r) b0 (bs b0) 1 (sg L r) (bsA (tb h hρ r q) (st L r)) (nlP L)) 1 (2048 * x) (rm - (cuH H 2048 - cuH H (x + 1))) (num (ln L r) fun p => bs b0 + 2048 * x ≤ kp k d ρ L r p ∧ kp k d ρ L r p ≤ bs b0 + 2048 * x + 2047) (num (ln L r) fun p => bs b0 + 2048 * x + 2047 < kp k d ρ L r p) (T14632 (t := tb h hρ r q) F (T12956 (t := tb h hρ r q) F (F - 1))) (nlP L)).next []).next []).next []) → Row h hρ (N + 9) (B + 398) false n M' Ts') :
    Row h hρ (N + 9) (B + 398) false (n + 1) M Ts := by
  generalize hr' : rm - (cuH H 2048 - cuH H (x + 1)) = rm' at next
  have hrm2 : rm' < 2 ^ 32 := by omega
  let cf (r q : Nat) : RsP := rsc r q (st L r) (ln L r) b0 (bs b0) 1 (sg L r) (bsA (tb h hρ r q) (st L r)) (nlP L)
  refine own_row h hρ (fun r M' T' => S3 k d h hρ L r M' ∧ (∀ t < 2048, Holds4 M' (blk h hρ r) (528 + 4 * t) (H1t k d ρ L r b0 x t)) ∧ Ex2 (blk h hρ r) (ln L r) (kp k d ρ L r) (bs b0 + 2048 * x) M' ∧ ∀ q < 1024, T' q = (rsA (tb h hρ r q) (cf r q) 1 (2048 * x) rm' (num (ln L r) fun p => bs b0 + 2048 * x ≤ kp k d ρ L r p ∧ kp k d ρ L r p ≤ bs b0 + 2048 * x + 2047) (num (ln L r) fun p => bs b0 + 2048 * x + 2047 < kp k d ρ L r p) (T14632 (t := tb h hρ r q) F (T12956 (t := tb h hρ r q) F (F - 1))) (nlP L)).next []) hM hst (fun r hr => ?_)
    (fun r hr M' T' hF => ⟨7785, fun q hq => by rw [hF.2.2.2 q hq]; exact rs_arr⟩) fun Ms Ts' M' hFn h1 h2 Ts'' hT'' => ?_
  · have hstl := st_le hr hL2.1
    refine prb2 h hρ (B := B + 389) (m := N + 5) (x := x) hr (fr6 h hρ hr (by omega) (by omega) (by omega)) (hM.o6 h hρ hr) hs hrm hx hbin (hH r hr) (hT r hr) fun M1 T1 hp1 hs1 hG hT1 => ?_
    have hS1 := (hM.s3 h hρ hr).off2 h hρ hr hL2.2 hp1 hs1
    have hG1 := hG.w1; rw [hr'] at hG1
    refine clr1 h hρ (B := B + 386) (n := N + 4) (x := x) (rm := rm') (by omega) hr hL2 hp (by omega) hrm2 hp1 (tab6 h hρ) (fun l hl => by rcases hl with hl | hl <;> (obtain ⟨_, _, rfl⟩ := wd_mem.1 hl; exact rd6_sr h hρ hr _)) hG.w0 hG1 hT1 fun M2 T2 hp2 hs2 h0 hT2 => ?_
    have hS2 := hS1.tab h hρ (fun t ht l hl => hp2 l (tab6 h hρ t ht l hl)) hs2
    have hbig (q : Nat) : big1 (cf r q) 1 = 0 := (big1_eq (c := cf r q) hL2.2 rfl).2 hL1
    have hO2 {o : Nat} (h1 : 32 ≤ o) : ∀ l ∈ wd (blk h hρ r) o, O6 k d h hρ r l ∧ Rd6 k d h hρ r l := fun l hl => ⟨own_wd h hρ h1 hl, by obtain ⟨_, _, rfl⟩ := wd_mem.1 hl; exact rd6_sr h hρ hr _⟩
    refine ctr2 h hρ (B := B + 394) (n := N + 3) (cf := cf r) hr (fun q _ => ⟨rfl, hbig q⟩) hp2 (fun l hl => by rcases hl with hl | hl <;> exact (hO2 (by omega) l hl).1) hT2 fun M5 T5 hp5 hs5 hz1 hz2 hT5 => ?_
    have far {o o' : Nat} (hne : o + 4 ≤ o' ∨ o' + 4 ≤ o) {l : Loc} (hl : l ∈ wd (blk h hρ r) o) : l ∉ wd (blk h hρ r) o' := fun h' => wd_disj hne l hl h'
    have k5 {o v : Nat} (ho : 260 ≤ o) (hv : Holds4 M2 (blk h hρ r) o v) : Holds4 M5 (blk h hρ r) o v := hv.eq_of fun l hl _ => hs5 l (far (by omega) hl) (far (by omega) hl)
    have hS5 : S3 k d h hρ L r M5 := by
      have hk {o : Nat} (ho : 260 ≤ o) : M5 (sr (blk h hρ r) o) = M2 (sr (blk h hρ r) o) := hs5 _ (fun hl => by obtain ⟨_, _, e⟩ := wd_mem.1 hl; have := sr_inj e; omega) fun hl => by obtain ⟨_, _, e⟩ := wd_mem.1 hl; have := sr_inj e; omega
      refine ⟨fun l hl => ?_, fun l hl => ?_, fun p hp j hj => by rw [hk (by omega)]; exact hS2.score p hp j hj⟩
      · rw [hs5 l (fun h' => ?_) fun h' => ?_]
        · exact hS2.given l hl
        all_goals obtain ⟨_, _, rfl⟩ := wd_mem.1 h'; exact not_given h (ρ := ρ) (.inl ⟨_, _, _, rfl⟩) hl
      · by_cases h1 : l ∈ wd (blk h hρ r) 128
        · exact hp5 l (hO2 (by omega) l h1).1
        by_cases h2 : l ∈ wd (blk h hρ r) 256
        · exact hp5 l (hO2 (by omega) l h2).1
        rw [hs5 l h1 h2]; exact hS2.plain l hl
    refine cnt2 h hρ (B := B) (n := N + 2) (cf := cf r) (b0 := b0) hF hr hL2 (fun _ _ => ⟨rfl, rfl, rfl⟩) hlo hS5 hp5 (fun o ho => hO2 (by rcases ho.2 with h | h | h | h <;> omega)) (fun l hl => by obtain ⟨_, _, _, _, rfl⟩ := hl; exact rd6_sr h hρ hr _) hz1 hz2 (fun t ht => k5 (by omega) (h0 t ht)) (fun y hy => ⟨H y, ?_, k5 (by omega) (Holds4.eq_of (hs1.keep (.inr (by omega)) (hH r hr y hy)) fun l hl _ => hs2 l fun t ht => far (by omega) hl)⟩) hT5 fun M6 T6 hS6 hp6 hs6 hE6 hH6 hT6 => ?_
    · have h1 := cuH_mono H (show y + 1 ≤ 2048 by omega); rw [cuH_succ] at h1; omega
    refine zer2 h hρ (B := B + 385) (n := N + 1) (cf := cf r) (by omega) hr hL2 (fun _ _ => rfl) hb0 hlo hS6 hp6 (tab6 h hρ) (fun l hl => by rcases hl with hl | hl <;> exact (hO2 (by omega) l hl).2) hE6 hH6 hT6 fun M3 T3 hS3 hp3 hs3 hE3 hH3 hT3 => ?_
    have hA {q : Nat} (hq : q < 1024) : ∃ K K', T3 q = .act (.arr 7785) K ∧ K [] = .act (.await 7786) K' := by rw [hT3 q hq]; exact rs_arr
    refine Cta.idle (B := B + 397) hp3 (fun _ h => by cases h) (fun q hq => by obtain ⟨K, _, e, _⟩ := hA hq; rw [e]; exact ⟨rfl, rfl, .inl rfl⟩) fun M4 T4 hs4 hT4 => .inl ⟨.inr ⟨7785, fun q hq => by rw [hT4 q hq]; exact hA hq⟩, ?_⟩
    obtain rfl : M4 = M3 := funext hs4
    exact ⟨hp3, hS3, hH3, hE3, fun q hq => by rw [hT4 q hq, hT3 q hq]; rfl⟩
  · have own {r o v : Nat} (hr : r < 8) (ho : 32 ≤ o) (hv : Holds4 (Ms r) (blk h hρ r) o v) : Holds4 M' (blk h hρ r) o v := fun j hj => by rw [(h1 r hr _ (.inl ⟨_, by omega, rfl⟩)).2]; exact hv j hj
    refine next M' Ts'' (hM.own h hρ hL2.2 (fun r hr => (hFn r hr).1.score) h1 h2) (fun r hr t ht => own hr (by omega) ((hFn r hr).2.1 t ht)) (fun r hr => ?_) fun r hr q hq => by rw [hT'' r hr q hq, (hFn r hr).2.2.2 q hq]
    have hE := (hFn r hr).2.2.1
    refine ⟨own hr (by omega) hE.a, own hr (by omega) hE.e, fun y hy => let ⟨v, a, b⟩ := hE.slot y hy; ⟨v, a, own hr (by omega) b⟩, fun hn => ?_, fun hn => ?_⟩
    · obtain ⟨f, a, b⟩ := hE.front hn; exact ⟨f, fun y hy => ⟨(a y hy).1, (a y hy).2.1, own hr (by omega) (a y hy).2.2⟩, b⟩
    · obtain ⟨f, a, b⟩ := hE.back hn; exact ⟨f, fun y hy => ⟨(a y hy).1, (a y hy).2.1, own hr (by omega) (a y hy).2.2⟩, b⟩
end
end
end Lachesis.TopK
#print axioms Lachesis.TopK.mid_row
#print axioms Lachesis.TopK.probe_row
#print axioms Lachesis.TopK.probe_row2
