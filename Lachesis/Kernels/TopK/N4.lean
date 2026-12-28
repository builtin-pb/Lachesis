import Kernels.TopK.N3
import Kernels.TopK.K8
import Kernels.TopK.L5

/-! # The two endings' last steps -/

namespace Lachesis.TopK
open Front
noncomputable section
variable {k : KLaunch} {d : KDecoded}
variable [Behind]

section
variable {t : Thread k}
omit [Behind] in
set_option maxRecDepth 100000 in
theorem gd15878 {F s rm na ne hi tot : Nat} : ∀ {m g p c : Nat}, GlobD (T15878 (t := t) F m s rm na ne hi tot g p c)
  | 0, _, _, _ => trivial
  | m + 1, g, p, c => by
    have st {w a sp' w' n' a'} {v : List Nat → List Nat} {Y : Tree} (hY : GlobD Y) : GlobD (br w (.act (.ld sp' w' n' a') fun x => .act (.st (.sp .global) 4 a (v x)) fun _ => Y) Y) := GlobD.br' ⟨trivial, fun _ => ⟨trivial, fun _ => hY⟩⟩ hY
    have h0 : GlobD (T15916 (t := t) F s rm ne hi tot) := by rw [tyX]; exact gd_ty trivial
    exact st (st (st (st (GlobD.br' h0 gd15878))))
set_option maxRecDepth 100000 in
theorem gd15870 {F s rm na ne lo hi tot cn i : Nat} : GlobD (T15870 (t := t) F s rm na ne lo hi tot cn i) := by
  unfold T15870; exact GlobD.br' gd15878 (by rw [tyX]; exact gd_ty trivial)
end

/-- How many of block `r`'s scores are above the pivot, and how many at it go round. -/
noncomputable def nA (k : KLaunch) (d : KDecoded) (ρ L pv r : Nat) : Nat := num (ln L r) fun p => pv < ek (val k d ρ L (st L r + p))
noncomputable def tE (k : KLaunch) (d : KDecoded) (ρ L pv rm r : Nat) : Nat := min (num (ln L r) fun p => ek (val k d ρ L (st L r + p)) = pv) rm

/-- **What the endings write makes a won row**: of the pivot `pv`, block after block all scores above it, then as many at it as there is room for. -/
theorem won_pivot {ρ L pv rm : Nat} {na te : Nat → Nat} {I J : Nat → Nat → Nat} {M : Mem} (hL3 : L = len k ρ) (hL2 : 16384 < L) (hna : ∀ r < 8, na r = nA k d ρ L pv r)
    (hI : ∀ r < 8, (∀ y < na r, I r y < ln L r ∧ pv < ek (val k d ρ L (st L r + I r y))) ∧ ∀ y < na r, ∀ y' < na r, I r y = I r y' → y = y')
    (hJ : ∀ r < 8, (∀ y < te r, J r y < ln L r ∧ ek (val k d ρ L (st L r + J r y)) = pv) ∧ ∀ y < te r, ∀ y' < te r, J r y = J r y' → y = y')
    (hsum : pre na 8 + rm = 2048) (hge : rm ≤ pre te 8) (hM : ∀ r < 8, Out5 k ρ na te rm (st L r) r (I r) (J r) M) : Won k d ρ M := by
  have hv {r p : Nat} (hp : p < ln L r) : val k d ρ L (st L r + p) = sco k d ρ (st L r + p) := by unfold val; rw [ite_eq_left (part_lt hp)]
  have : ∀ i, ∃ x, i < 2048 → (i < pre na 8 ∧ ∃ r < 8, ∃ y < na r, i = pre na r + y ∧ x = st L r + I r y) ∨ (pre na 8 ≤ i ∧ ∃ r < 8, ∃ y < te r, i = pre na 8 + pre te r + y ∧ x = st L r + J r y) := fun i => by
    by_cases hi : i < 2048
    swap
    · exact ⟨0, fun h => (hi h).elim⟩
    by_cases h1 : i < pre na 8
    · obtain ⟨r, hr, y, hy, e⟩ := pre_find h1; exact ⟨_, fun _ => .inl ⟨h1, r, hr, y, hy, e, rfl⟩⟩
    · obtain ⟨r, hr, y, hy, e⟩ := pre_find (f := te) (n := 8) (g := i - pre na 8) (by omega); exact ⟨_, fun _ => .inr ⟨by omega, r, hr, y, hy, by omega, rfl⟩⟩
  choose f hf using this
  have up : ∀ i < 2048, i < pre na 8 → pv < ek (sco k d ρ (f i)) := fun i hi h1 => by
    rcases hf i hi with ⟨_, r, hr, y, hy, -, e⟩ | ⟨h2, -⟩
    · obtain ⟨g1, g2⟩ := (hI r hr).1 y hy; rwa [e, ← hv g1]
    · omega
  have eq : ∀ i < 2048, pre na 8 ≤ i → ek (sco k d ρ (f i)) = pv := fun i hi h1 => by
    rcases hf i hi with ⟨h2, -⟩ | ⟨_, r, hr, y, hy, -, e⟩
    · omega
    · obtain ⟨g1, g2⟩ := (hJ r hr).1 y hy; rwa [e, ← hv g1]
  refine Lead.won (f := f) (by omega) (.of_pivot (A := pre na 8) (pv := pv) (fun i hi => ?_) (fun i hi => ?_) (fun i hi j hj e => ?_) ?_ (by omega) (fun i hi => up i (by omega) hi) eq)
  · rcases hf i hi with ⟨h1, r, hr, y, hy, e1, e⟩ | ⟨h1, r, hr, y, hy, e1, e⟩
    · rw [e, e1, Nat.add_comm (st L r)]; exact (hM r hr).1 y hy
    · rw [e, e1, Nat.add_comm (st L r)]; exact (hM r hr).2 y hy (by omega) hsum
  · rw [← hL3]
    rcases hf i hi with ⟨h1, r, hr, y, hy, e1, e⟩ | ⟨h1, r, hr, y, hy, e1, e⟩
    · rw [e]; exact part_lt ((hI r hr).1 y hy).1
    · rw [e]; exact part_lt ((hJ r hr).1 y hy).1
  · by_cases h1 : i < pre na 8 <;> by_cases h2 : j < pre na 8
    · rcases hf i hi with ⟨_, r, hr, y, hy, e1, e2⟩ | ⟨h, -⟩ <;> rcases hf j hj with ⟨_, r', hr', y', hy', e1', e2'⟩ | ⟨h', -⟩ <;> try omega
      obtain ⟨rfl, e3⟩ := part_inj ((hI r hr).1 y hy).1 ((hI r' hr').1 y' hy').1 (e2.symm.trans (e.trans e2'))
      have := (hI r hr).2 y hy y' hy' e3; omega
    · have := up i hi h1; have := eq j hj (by omega); rw [e] at *; omega
    · have := up j hj h2; have := eq i hi (by omega); rw [e] at *; omega
    · rcases hf i hi with ⟨h, -⟩ | ⟨_, r, hr, y, hy, e1, e2⟩ <;> rcases hf j hj with ⟨h', -⟩ | ⟨_, r', hr', y', hy', e1', e2'⟩ <;> try omega
      obtain ⟨rfl, e3⟩ := part_inj ((hJ r hr).1 y hy).1 ((hJ r' hr').1 y' hy').1 (e2.symm.trans (e.trans e2'))
      have := (hJ r hr).2 y hy y' hy' e3; omega
  · -- every score above the pivot is listed
    have hs : ((List.range (len k ρ)).filter fun p => pv < ek (sco k d ρ p)) ⊆ (List.range (pre na 8)).map f := fun p hp => by
      obtain ⟨h1, h2⟩ := List.mem_filter.1 hp
      obtain ⟨r, hr, q, hq, rfl⟩ := part_find (L := L) (by rw [hL3]; exact List.mem_range.1 h1)
      have hn := hna r hr
      obtain ⟨y, hy, rfl⟩ := all_of (n := ln L r) (P := fun p => pv < ek (val k d ρ L (st L r + p))) (f := I r) (by change ∀ y < nA k d ρ L pv r, _; rw [← hn]; exact (hI r hr).1) (by change ∀ y < nA k d ρ L pv r, ∀ y' < nA k d ρ L pv r, _; rw [← hn]; exact (hI r hr).2) hq (by rw [hv hq]; exact of_decide_eq_true h2)
      have hy : y < na r := by rw [hn]; exact hy
      have h8 : pre na r + na r ≤ pre na 8 := by rw [← pre_succ]; exact pre_mono hr
      refine List.mem_map.2 ⟨pre na r + y, List.mem_range.2 (by omega), ?_⟩
      rcases hf (pre na r + y) (by omega) with ⟨_, r', hr', y', hy', e1, e2⟩ | ⟨h, -⟩
      · obtain ⟨rfl, rfl⟩ := pre_inj hy hy' e1; exact e2
      · omega
    have := (((List.nodup_range (n := len k ρ)).filter _).subperm hs).length_le
    simpa using this

omit [Behind] in
theorem cn_lt {na q : Nat} (h1 : na ≤ 2047) (h2 : q < na) : (AluOp.add 32).apply [na, (AluOp.not 32).apply [q]] < 3072 := by
  have ey : (AluOp.add 32).apply [na, (AluOp.not 32).apply [q]] = na - 1 - q := by
    simp only [AluOp.apply]; rw [Nat.mod_eq_of_lt (show q < 2 ^ 32 by omega)]
    change (na + (2 ^ 32 - 1 - q)) % 2 ^ 32 = _; omega
  omega

omit [Behind] in
/-- The address of a list's place, from the thread's. -/
theorem v10822_eq (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k) {r q off : Nat} (hr : r < 8) (hq : q < 1024) (ho : off < 150000) : (AluOp.add 32).apply [v10822 k (tb h hρ r q), off] = win k (tb h hρ r q) + (1280 + (off + 4 * q)) := by
  have hw := win_r h hρ (q := q) hr
  rw [v10822, v54, show v2 k (tb h hρ r q) = q from th_val h hq, show v50 k (tb h hρ r q) = win k (tb h hρ r q) + 1280 from rfl, a_shl, show Nat.min (2 % 2 ^ 32) 32 = 2 from rfl, a_add, a_add]; omega

section
variable (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k)

/-- What the row holds before the last step: each block's lists by tickets, and all counts in every block. -/
structure En (k : KLaunch) (d : KDecoded) (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k) (L pv rm : Nat) (M : Mem) : Prop where
  pk : ∀ r < 8, Pk k d (blk h hρ r) (ln L r) rm (fun p => pv < ek (val k d ρ L (st L r + p))) (fun p => ek (val k d ρ L (st L r + p)) = pv) M
  cn : ∀ r < 8, ∀ j < 8, HoldsV M (blk h hρ r) nmK (4 * j) (nA k d ρ L pv j + 65536 * tE k d ρ L pv rm j)
  plain : ∀ l, (∃ r < 8, l ∈ wv (blk h hρ r) nmQ 0 ∨ l ∈ wv (blk h hρ r) nmT 0) ∨ Mine k ρ l → (M l).plain
include h hρ

/-- The last step, for either ending's trees. -/
theorem En.row {L pv rm F N B n sb : Nat} {M : Mem} {Ts Bt : Nat → Nat → Tree} {Md : Nat → Nat → Nat → Nat → Nat → Tree} {G : Nat → Nat → Option (List Nat)} (hF : 2 ≤ F) (hL2 : 16384 < L ∧ L ≤ 2 ^ 19) (hrm : rm ≤ 2048) (htot : pre (nA k d ρ L pv) 8 ≤ 2047) (hL3 : L = len k ρ) (hsum : pre (nA k d ρ L pv) 8 + rm = 2048) (hge : rm ≤ pre (tE k d ρ L pv rm) 8) (hM : En k d h hρ L pv rm M)
    (hst : ∀ r < 8, ∀ q < 1024, Stay (eb h hρ r q) (mem0 k d) (Given k) (fun l => Shr (blk h hρ r) l ∨ Mine k ρ l) (G (q / 32)) [] (Ts r q))
    (hT : ∀ r < 8, ∀ q < 1024, Ts r q = br ((AluOp.setp Cmp.ne 32 false).apply [q, 0]) (TopK.pfN (win k (tb h hρ r q)) (v0 k (tb h hρ r q)) (Bt r q)) (Bt r q)) (hB : ∀ r q, ∃ K, Bt r q = .act (.bar sb) K)
    (hBn : ∀ r < 8, ∀ q < 1024, (Bt r q).next [] = .act (.ld (.sp .shared) 4 1 (win k (tb h hρ r q) + 1056)) fun a => .act (.ld (.sp .shared) 4 1 (win k (tb h hρ r q) + 1060)) fun a1 =>
      TopK.emN F (obase k (tb h hρ r q)) (st L r) (nA k d ρ L pv r) q (win k (tb h hρ r q) + (1280 + (148096 + 4 * q))) ((AluOp.and 32).apply [a.getD 0 0, 65535]) (Md r q (a.getD 0 0) (a1.getD 0 0)) (TopK.tyN F (obase k (tb h hρ r q)) (st L r) rm q (win k (tb h hρ r q) + (1280 + (528 + 4 * q))) (tE k d ρ L pv rm r) ((AluOp.shr 32 false).apply [a.getD 0 0, 16]) (a1.getD 0 0) .done))
    (hMd : ∀ r < 8, ∀ q < 1024, (AluOp.add 32).apply [nA k d ρ L pv r, (AluOp.not 32).apply [q]] < 3072 → ∀ a a1 i, Md r q a a1 i = TopK.tyN F (obase k (tb h hρ r q)) (st L r) rm q (win k (tb h hρ r q) + (1280 + (528 + 4 * q))) (tE k d ρ L pv rm r) ((AluOp.shr 32 false).apply [a, 16]) a1 .done)
    (hW : ∀ r < 8, ∀ q < 1024, Whole (eb h hρ r q) (Rg k (tb h hρ r q)) ((Bt r q).next [])) (hG : ∀ r q a a1 i, GlobD (Md r q a a1 i)) :
    Row h hρ (N + 2) (B + 26) false (n + 1) M Ts := by
  have hs {r p : Nat} (hr : r < 8) (hp : p < ln L r) : p + st L r < 2 ^ 32 := by have := ln_le (L := L) (r := r) hL2.2; have := st_le hr hL2.1; omega
  choose! I hI using fun r hr => (hM.pk r hr).chosen
  choose! J hJ using fun r hr => (hM.pk r hr).tied
  refine end_row h hρ (na := nA k d ρ L pv) (te := tE k d ρ L pv rm) (s := st L) (I := I) (J := J) hF hrm htot (fun j _ => (Nat.min_le_right _ _).trans hrm) hM.plain hM.cn (fun r hr i hi => ?_) (fun r hr i hi => ?_)
    (fun M' hM' => won_pivot hL3 hL2.1 (fun _ _ => rfl) (fun r hr => ⟨fun y hy => ⟨((hI r hr).1 y hy).1, ((hI r hr).1 y hy).2.1⟩, (hI r hr).2⟩) (fun r hr => ⟨fun y hy => ⟨((hJ r hr).1 y hy).1, ((hJ r hr).1 y hy).2.1⟩, (hJ r hr).2⟩) hsum hge hM')
    hst hT hB hBn (fun r hr q hq1 hq => hMd r hr q hq1 ?_) hW hG
  · obtain ⟨g1, -, g2⟩ := (hI r hr).1 i hi; exact ⟨g2, hs hr g1⟩
  · obtain ⟨g1, -, g2⟩ := (hJ r hr).1 i hi; exact ⟨g2, hs hr g1⟩
  · have : nA k d ρ L pv r ≤ pre (nA k d ρ L pv) 8 := by have h1 := pre_succ (f := nA k d ρ L pv) (n := r); have := pre_mono (f := nA k d ρ L pv) (show r + 1 ≤ 8 by omega); omega
    exact cn_lt (by omega) (by omega)

set_option maxRecDepth 100000 in
/-- **The last step after the rounds.** -/
theorem end409_row {L pv rm F N B n : Nat} {M : Mem} {Ts : Nat → Nat → Tree} {G : Nat → Nat → Option (List Nat)} (hF : 2 ≤ F) (hL2 : 16384 < L ∧ L ≤ 2 ^ 19) (hrm : rm ≤ 2048) (htot : pre (nA k d ρ L pv) 8 ≤ 2047) (hL3 : L = len k ρ) (hsum : pre (nA k d ρ L pv) 8 + rm = 2048) (hge : rm ≤ pre (tE k d ρ L pv rm) 8) (hM : En k d h hρ L pv rm M)
    (hst : ∀ r < 8, ∀ q < 1024, Stay (eb h hρ r q) (mem0 k d) (Given k) (fun l => Shr (blk h hρ r) l ∨ Mine k ρ l) (G (q / 32)) [] (Ts r q))
    (hT : ∀ r < 8, ∀ q < 1024, Ts r q = ((T15759 (t := tb h hρ r q) F (st L r) rm (nA k d ρ L pv r) (tE k d ρ L pv rm r)).next []).next []) :
    Row h hρ (N + 2) (B + 26) false (n + 1) M Ts := by
  refine En.row h hρ (Bt := fun r q => T15835 (t := tb h hρ r q) F (st L r) rm (nA k d ρ L pv r) (tE k d ρ L pv rm r)) (sb := 8967)
    (Md := fun r q a a1 i => T15870 (t := tb h hρ r q) F (st L r) rm (nA k d ρ L pv r) (tE k d ρ L pv rm r) ((AluOp.and 32).apply [a, 65535]) ((AluOp.shr 32 false).apply [a, 16]) a1 ((AluOp.add 32).apply [nA k d ρ L pv r, v2152 k (tb h hρ r q)]) i)
    hF hL2 hrm htot hL3 hsum hge hM hst (fun r hr q hq => (hT r hr q hq).trans (pfX.trans (by rw [show v2 k (tb h hρ r q) = q from th_val h hq]))) (fun _ _ => barX) (fun r hr q hq => ?_) (fun r hr q hq hc a a1 i => ?_) (fun r hr q hq => (wh15835 h F _ _ _ _).2.2 [] rfl) fun _ _ _ _ _ => gd15870
  · rw [emX, v10822_eq h hρ hr hq (by omega), v10822_eq h hρ hr hq (by omega), s41 h, show v2 k (tb h hρ r q) = q from th_val h hq]
  · have : nA k d ρ L pv r ≤ pre (nA k d ρ L pv) 8 := by have h1 := pre_succ (f := nA k d ρ L pv) (n := r); have := pre_mono (f := nA k d ρ L pv) (show r + 1 ≤ 8 by omega); omega
    beta_reduce
    have h2 : v2 k (tb h hρ r q) = q := th_val h hq
    have e : v2152 k (tb h hρ r q) = (AluOp.not 32).apply [q] := (show v2152 k (tb h hρ r q) = (AluOp.not 32).apply [v2 k (tb h hρ r q)] from rfl).trans (by rw [h2])
    rw [midX (by rw [e]; exact hc), tyX, v10822_eq h hρ hr hq (by omega), s41 h, h2]

set_option maxRecDepth 100000 in
/-- **The last step after SINGLE1's one key.** -/
theorem end204_row {L pv rm F N B n : Nat} {M : Mem} {Ts : Nat → Nat → Tree} {G : Nat → Nat → Option (List Nat)} (hF : 2 ≤ F) (hL2 : 16384 < L ∧ L ≤ 2 ^ 19) (hrm : rm ≤ 2048) (htot : pre (nA k d ρ L pv) 8 ≤ 2047) (hL3 : L = len k ρ) (hsum : pre (nA k d ρ L pv) 8 + rm = 2048) (hge : rm ≤ pre (tE k d ρ L pv rm) 8) (hM : En k d h hρ L pv rm M)
    (hst : ∀ r < 8, ∀ q < 1024, Stay (eb h hρ r q) (mem0 k d) (Given k) (fun l => Shr (blk h hρ r) l ∨ Mine k ρ l) (G (q / 32)) [] (Ts r q))
    (hT : ∀ r < 8, ∀ q < 1024, Ts r q = ((T12662 (t := tb h hρ r q) F (st L r) rm (nA k d ρ L pv r) (tE k d ρ L pv rm r)).next []).next []) :
    Row h hρ (N + 2) (B + 26) false (n + 1) M Ts :=
  En.row h hρ (Bt := fun r q => T12738 (t := tb h hρ r q) F (st L r) rm (nA k d ρ L pv r) (tE k d ρ L pv rm r)) (sb := 5891)
    (Md := fun r q a a1 _ => tyN F (obase k (tb h hρ r q)) (st L r) rm q (win k (tb h hρ r q) + (1280 + (528 + 4 * q))) (tE k d ρ L pv rm r) ((AluOp.shr 32 false).apply [a, 16]) a1 .done)
    hF hL2 hrm htot hL3 hsum hge hM hst (fun r hr q hq => (hT r hr q hq).trans (pfY.trans (by rw [show v2 k (tb h hρ r q) = q from th_val h hq]))) (fun _ _ => barY) (fun r hr q hq => by
      have : nA k d ρ L pv r ≤ pre (nA k d ρ L pv) 8 := by have h1 := pre_succ (f := nA k d ρ L pv) (n := r); have := pre_mono (f := nA k d ρ L pv) (show r + 1 ≤ 8 by omega); omega
      have h2 : v2 k (tb h hρ r q) = q := th_val h hq
      rw [emY (by omega) (by omega), v10822_eq h hρ hr hq (by omega), v10822_eq h hρ hr hq (by omega), s41 h, h2]) (fun _ _ _ _ _ _ _ _ => rfl) (fun r hr q hq => (wh12738 h F _ _ _ _).2.2 [] rfl) fun _ _ _ _ _ => gd_ty trivial
end

end
end Lachesis.TopK
#print axioms Lachesis.TopK.gd15870
