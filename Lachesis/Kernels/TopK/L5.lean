import Kernels.TopK.L4

/-! # SINGLE1's ending, where the pivot's part holds one key: up to the counts sent round -/

namespace Lachesis.TopK
open Front
noncomputable section
variable {k : KLaunch} {d : KDecoded}
variable [Behind]

section
variable (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k) {M : Mem} {r : Nat}
include h hρ

/-- The last loop's rounds. -/
def l204 (k : KLaunch) (d : KDecoded) (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k) (r q F L s pv rm m i : Nat) : Tree := T12204 (t := tb h hρ r q) F m s (ln L r) pv rm (sg L r) i
omit [Behind] in
set_option maxRecDepth 100000 in
theorem l204_eq {L q F s rm pv m i : Nat} (hr : r < 8) (hq : q < 1024) (hL2 : 16384 < L ∧ L ≤ 2 ^ 19) (hpv : pv < 2 ^ 32) (hi : i < sg L r) : l204 k d h hρ r q F L s pv rm (m + 1) i =
    .tau (TopK.vT (fun j u K => TopK.t2 (·.getD 0 0) (win k (tb h hρ r q) + 1280) pv rm (16384 * i + 1024 * j + q) u K) (fun j => win k (tb h hρ r q) + (1280 + (17024 + 2 * (16384 * i + q))) + 2048 * j) q (min (ln L r - 16384 * i) 16384)
      (if i + 1 = sg L r then T12648 (t := tb h hρ r q) F s rm else l204 k d h hρ r q F L s pv rm m (i + 1)) 16 0) := by
  have hw := win_r h hρ (q := q) hr
  have h4 := sg_le (r := r) hL2.2
  have hn := ln_le (r := r) hL2.2
  have hsg : sg L r = (ln L r + 16383) / 16384 := rfl
  unfold l204
  refine (T12204_eq (t := tb h hρ r q) (F := F) (m := m) (s := s) (n := ln L r) (q := q) (rm := rm) (g := sg L r) (pv := pv) (i := i) (th_val h hq) hq hn (by omega) hpv (by omega) rfl).trans (congrArg Tree.tau (congrArg (fun X => TopK.vT _ _ _ _ X 16 0) ?_))
  have e : (AluOp.add 32).apply [i, 1] = i + 1 := by rw [a_add]; omega
  have e1 : (AluOp.setp Cmp.ne 32 false).apply [(AluOp.add 32).apply [i, 1], sg L r] = ind (¬i + 1 = sg L r) := by rw [e, a_ne]; exact ind_iff (by omega)
  unfold T12645
  rw [e1]
  split
  · exact br_not (not_not.2 ‹_›) _ _
  · rw [br_yes ‹_›, e]

set_option maxRecDepth 100000 in
/-- **One key in the pivot's part**: from the cluster's barrier to the counts sent round. -/
theorem Cta.same {L F B N b s rm : Nat} {a : Nat → SgA} {lo hi : Nat → Nat} (hF : 4 ≤ F) (hr : r < 8) (hL2 : 16384 < L ∧ L ≤ 2 ^ 19) (hlo : ∀ j < 8, Holds4 M (blk h hρ r) (148352 + 4 * j) (lo j) ∧ lo j < 2 ^ 32) (hhi : ∀ j < 8, Holds4 M (blk h hρ r) (148384 + 4 * j) (hi j) ∧ hi j < 2 ^ 32) (heq : m8 min lo = m8 max hi)
    (ha : ∀ q < 1024, (a q).s = s ∧ (a q).n = ln L r ∧ (a q).ab = rm ∧ (a q).g = sg L r ∧ (a q).pb = 0 ∧ (a q).i = 0) (hrm : rm ≤ 2048) (hM : S3 k d h hρ L r M) (hN : num (ln L r) (fun p => m8 min lo < ek (val k d ρ L (st L r + p))) ≤ 2047)
    {rdU O D : Loc → Prop} {Fin : Mem → (Nat → Tree) → Prop} {Ts : Nat → Tree} (hO : ∀ l, O l → (M l).plain) (hOw : ∀ o, 32 ≤ o → O (sr (blk h hρ r) o) ∧ rdU (sr (blk h hρ r) o)) (hOk : ∀ R < 8, ∀ l ∈ wv (blk h hρ R) nmK (4 * r), O l)
    (hT : ∀ q < 1024, Ts q = sg0 k d h hρ r F q (a q))
    (fin : ∀ M' Ts', (∀ l, O l → (M' l).plain) → (∀ l, (∀ o, 32 ≤ o → l ≠ sr (blk h hρ r) o) → (∀ R < 8, l ∉ wv (blk h hρ R) nmK (4 * r)) → M' l = M l) → Sn k d h hρ L r (m8 min lo) rm M' →
      (∀ q < 1024, Ts' q = T12662 (t := tb h hρ r q) F s rm (num (ln L r) fun p => m8 min lo < ek (val k d ρ L (st L r + p))) (min (num (ln L r) fun p => ek (val k d ρ L (st L r + p)) = m8 min lo) rm)) → Fin M' Ts') :
    Cta (eb h hρ r) (mem0 k d) (Given k) rdU O D false (B + 348) Fin (N + 3) b M Ts := by
  have hn := ln_le (r := r) hL2.2
  have hsg : sg L r = (ln L r + 16383) / 16384 := rfl
  have hpos := (sg_pos hr hL2.1).1
  have hpv : m8 min lo < 2 ^ 32 := by obtain ⟨j, hj, e⟩ := (m8_min lo).2; rw [e]; exact (hlo j hj).2
  generalize hPV : m8 min lo = pv at heq hN fin hpv
  let Z (q : Nat) : Tree := T12184 (t := tb h hρ r q) F s (ln L r) pv rm (sg L r)
  have hZ (q : Nat) : ∃ K, Z q = .act (.bar 5341) K := ⟨_, rfl⟩
  let lg (q : Nat) : List Eff := if q = 0 then [.put (wd (blk h hρ r) 128) 0, .put (wd (blk h hρ r) 256) 0] else []
  have mem {q : Nat} {e : Eff} (he : e ∈ lg q) : q = 0 ∧ ∃ o, (o = 128 ∨ o = 256) ∧ e = .put (wd (blk h hρ r) o) 0 := by
    simp only [lg] at he; split at he
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      exact ⟨‹_›, he.elim (fun h => ⟨_, .inl rfl, h⟩) fun h => ⟨_, .inr rfl, h⟩⟩
    · cases he
  have hZr {q : Nat} : (Z q).rests ∧ (Z q).halts := by obtain ⟨K, e⟩ := hZ q; rw [e]; exact ⟨rfl, rfl⟩
  have hwo {o : Nat} (ho : 32 ≤ o) {l : Loc} (hl : l ∈ wd (blk h hρ r) o) : O l ∧ rdU l := by obtain ⟨j, _, rfl⟩ := wd_mem.1 hl; exact hOw _ (by omega)
  refine Cta.fixed (Z := Z) (lg := lg) (B := B + 347) (fun q l => q = 0 ∧ (l ∈ wd (blk h hρ r) 128 ∨ l ∈ wd (blk h hρ r) 256)) hO (fun _ h => by cases h) (fun q hq x hx' => ?_) (fun q hq q' hq' x hx' y hy => ?_) (fun q _ => hZr.2) (fun q hq => ?_) (fun q hq => ?_) fun M1 hpl1 hs1 hput1 Ts1 hT1 => .inr ⟨⟨5341, fun q hq => by rw [hT1 q hq]; exact hZ q⟩, fun Ts2 hT2 => ?_⟩
  · obtain ⟨_, o, ho, rfl⟩ := mem hx'; exact ⟨_, _, rfl, wd_nodup, fun l hl => (hwo (by omega) hl).1⟩
  · obtain ⟨_, o, ho, rfl⟩ := mem hx'; obtain ⟨_, o', ho', rfl⟩ := mem hy
    by_cases e : o = o'
    · rw [e]; exact .inr ⟨rfl, rfl⟩
    · exact .inl (wd_disj (by omega))
  · rw [hT q hq]; obtain ⟨a1, a2, a3, a4, a5⟩ := ha q hq
    exact Free.sg0 h hρ hr hq (by omega) a5 fun h0 l hl => ⟨h0, hl⟩
  · rw [hT q hq]; unfold sg0; rw [T12156_next]
    refine (Lw.sg8 h hρ (n := 2) (lo := lo) (hi := hi) hlo hhi (fun o h1 h2 => ⟨(hOw o (by omega)).2, (fun h => by cases h), id, by simp, fun t' _ _ h' => by rcases h'.2 with h' | h' <;> · obtain ⟨_, _, e⟩ := wd_mem.1 h'; have := sr_inj e; omega⟩) (G := sgG (tb h hρ r q) F (a q)) ?_).mono (by omega)
    obtain ⟨a1, a2, a3, a4, -⟩ := ha q hq
    rw [sgG, a_ne, hPV, br_not (by omega), a1, a2, a3, a4, show v2 k (tb h hρ r q) = q from th_val h hq, a_ne]
    refine Lw.br' (fun hc => ?_) fun hc => ?_
    · have h0 : q = 0 := by have := not_not.1 (ind_eq.1 hc); omega
      refine Lw.stR h hρ (n := 1) (o := 128) (by omega) (by simp) (by simp) (by simp) (Lw.stR h hρ (n := 0) (o := 256) (by omega) (by simp) (by simp) (by simp) (.stop ⟨?_, rfl⟩ rfl))
      simp only [lg]; rw [ite_eq_left h0]; rfl
    · exact .stop ⟨by simp only [lg]; rw [ite_eq_right (by have := ind_ne.1 hc; omega)], rfl⟩ rfl
  -- the counters are clear
  have hz1 {o : Nat} (ho : o = 128 ∨ o = 256) : Holds4 M1 (blk h hρ r) o 0 := fun j hj => hput1 0 (by omega) (wd (blk h hρ r) o) 0 (by rcases ho with rfl | rfl <;> simp [lg]) j _ (by simp [wd, hj])
  have hk1 {l : Loc} (h1 : l ∉ wd (blk h hρ r) 128) (h2 : l ∉ wd (blk h hρ r) 256) : M1 l = M l := hs1 l fun q hq y hy hl => by
    obtain ⟨_, o, ho, rfl⟩ := mem hy
    rcases ho with rfl | rfl
    · exact h1 hl
    · exact h2 hl
  have hoff {o o' j : Nat} (ho : o' + 4 ≤ o ∨ o + j < o') (hj : j < 4) : sr (blk h hρ r) (o + j) ∉ wd (blk h hρ r) o' := fun hl => by obtain ⟨_, _, e⟩ := wd_mem.1 hl; have := sr_inj e; omega
  have hS1 : S3 k d h hρ L r M1 := by
    refine ⟨fun l hl => ?_, fun l hl => ?_, fun p hp j hj => ?_⟩
    · rw [hk1 (fun h' => ?_) fun h' => ?_]
      · exact hM.given l hl
      · obtain ⟨_, _, rfl⟩ := wd_mem.1 h'; exact not_given h (ρ := ρ) (.inl ⟨_, _, _, rfl⟩) hl
      · obtain ⟨_, _, rfl⟩ := wd_mem.1 h'; exact not_given h (ρ := ρ) (.inl ⟨_, _, _, rfl⟩) hl
    · by_cases h1 : l ∈ wd (blk h hρ r) 128
      · obtain ⟨j, hj, rfl⟩ := wd_mem.1 h1; rw [hz1 (.inl rfl) j hj]; trivial
      by_cases h2 : l ∈ wd (blk h hρ r) 256
      · obtain ⟨j, hj, rfl⟩ := wd_mem.1 h2; rw [hz1 (.inr rfl) j hj]; trivial
      rw [hk1 h1 h2]; exact hM.plain l hl
    · rw [hk1 (fun h' => ?_) fun h' => ?_]
      · exact hM.score p hp j hj
      · obtain ⟨_, _, e⟩ := wd_mem.1 h'; have := sr_inj e; omega
      · obtain ⟨_, _, e⟩ := wd_mem.1 h'; have := sr_inj e; omega
  -- the last loop
  refine Cta.pick2 h hρ (L := L) (pv := pv) (rm := rm) (F := F) (B := B) hr hL2 hrm hF hS1 (hz1 (.inl rfl)) (hz1 (.inr rfl)) (by omega) hpl1 (fun _ h => by cases h) hOw
    (lp := fun q m i => l204 k d h hρ r q F L s pv rm m i) (Z := fun q => T12648 (t := tb h hρ r q) F s rm)
    (fun q => .inl ⟨5802, _, rfl⟩) (fun _ _ => rfl) (fun q hq m i hi => l204_eq h hρ hr hq hL2 hpv hi) (fun q hq => ?_) fun M3 Ts3 hpl3 hs3 _ hpk hT3 => .inr ⟨⟨5802, fun q hq => by rw [hT3 q hq]; exact ⟨_, rfl⟩⟩, fun Ts4 hT4 => ?_⟩
  · rw [hT2 q hq, hT1 q hq]
    refine T12184_next.trans ?_
    rw [a_eq, br_not (by have := sg_le (r := r) hL2.2; omega)]; rfl
  -- the send
  refine (?_ : Cta (eb h hρ r) (mem0 k d) (Given k) rdU O D false (B + 342 + 6) Fin (N + 1) (b + 1 + 1) M3 Ts4)
  have hne : (num (ln L r) fun p => ek (val k d ρ L (st L r + p)) = pv) < 2 ^ 32 := by have := num_le (ln L r) fun p => ek (val k d ρ L (st L r + p)) = pv; omega
  refine Cta.send h hρ (s := 5816) hr hN hne hrm hpk.na hpk.ne hpl3 (fun _ h => by cases h) hOk (fun o ho => (hOw o ho).2) (X := fun q na ne => T12662 (t := tb h hρ r q) F s rm na ne) (fun q a b => arrY) (fun q hq => by rw [hT4 q hq, hT3 q hq]; exact snY.trans (by rw [show v2 k (tb h hρ r q) = q from th_val h hq])) fun M5 Ts5 hpl5 hs5 hcn hT5 => fin M5 Ts5 hpl5 (fun l h1 h2 => ?_) ⟨?_, hcn⟩ hT5
  · rw [hs5 l h2, hs3 l fun o ho => h1 o (by omega), hk1 (fun h' => ?_) fun h' => ?_]
    · obtain ⟨j, _, e⟩ := wd_mem.1 h'; exact h1 _ (by omega) e
    · obtain ⟨j, _, e⟩ := wd_mem.1 h'; exact h1 _ (by omega) e
  · have keep {o v : Nat} (hv : Holds4 M3 (blk h hρ r) o v) : Holds4 M5 (blk h hρ r) o v := fun j hj => by
      rw [hs5 _ fun R _ hl => ?_]
      · exact hv j hj
      · obtain ⟨_, _, e⟩ := wv_mem.1 hl
        simp only [sr, Loc.byte.injEq] at e
        have nn := namesK; simp only [List.nodup_cons, List.mem_cons, not_or] at nn; exact nn.1.2.2.2.2.2.2.2.2.1 e.1.symm
    exact ⟨keep hpk.na, keep hpk.ne, hpk.chosen.keep fun _ _ _ => keep, hpk.tied.keep fun _ _ _ => keep⟩
end
end
end Lachesis.TopK

#print axioms Lachesis.TopK.Cta.same
