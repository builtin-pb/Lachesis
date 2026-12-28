import Kernels.TopK.K7
import Kernels.TopK.P3

/-! # After the last round, the staged scores gone through once more: up to the counts sent round -/

namespace Lachesis.TopK
open Front
noncomputable section
variable {k : KLaunch} {d : KDecoded}
variable [Behind]

section
variable {t : Thread k} {c : RsP}
omit [Behind] in
/-- The way that lists nothing beforehand. -/
theorem rsX_409 {F p rm c1 c2 : Nat} (hnl : c.nl = 1) : rsX t F c p rm c1 c2 = T15295 (t := t) F c.s c.n rm c.g ((AluOp.add 32).apply [p, AluOp.selp.apply [c.bz, 0, c.pb]]) := by
  unfold rsX; dsimp only; rw [hnl]; exact br_pos (by decide) _ _
end

section
variable (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k) {M : Mem} {r : Nat}
include h hρ

/-- What a block holds when it has sent its counts: the lists by tickets, and its counts in every block. -/
structure Sn (k : KLaunch) (d : KDecoded) (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k) (L r pv rm : Nat) (M : Mem) : Prop where
  pk : Pk k d (blk h hρ r) (ln L r) rm (fun p => pv < ek (val k d ρ L (st L r + p))) (fun p => ek (val k d ρ L (st L r + p)) = pv) M
  cn : ∀ R < 8, HoldsV M (blk h hρ R) nmK (4 * r) (num (ln L r) (fun p => pv < ek (val k d ρ L (st L r + p))) + 65536 * min (num (ln L r) fun p => ek (val k d ρ L (st L r + p)) = pv) rm)

/-- The last loop's rounds after the rounds of the pivot. -/
def l409 (k : KLaunch) (d : KDecoded) (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k) (L r q F s rm pv m i : Nat) : Tree := T15303 (t := tb h hρ r q) F m s (ln L r) rm (sg L r) pv i
omit [Behind] in
set_option maxRecDepth 100000 in
theorem l409_eq {L q F s rm pv m i : Nat} (hr : r < 8) (hq : q < 1024) (hL2 : 16384 < L ∧ L ≤ 2 ^ 19) (hpv : pv < 2 ^ 32) (hi : i < sg L r) : l409 k d h hρ L r q F s rm pv (m + 1) i =
    .tau (TopK.vT (fun j u K => TopK.t2 (·.getD 0 0) (win k (tb h hρ r q) + 1280) pv rm (16384 * i + 1024 * j + q) u K) (fun j => win k (tb h hρ r q) + (1280 + (17024 + 2 * (16384 * i + q))) + 2048 * j) q (min (ln L r - 16384 * i) 16384)
      (if i + 1 = sg L r then T15746 (t := tb h hρ r q) F s rm else l409 k d h hρ L r q F s rm pv m (i + 1)) 16 0) := by
  have hw := win_r h hρ (q := q) hr
  have h4 := sg_le (r := r) hL2.2
  have hn := ln_le (r := r) hL2.2
  have hsg : sg L r = (ln L r + 16383) / 16384 := rfl
  have key := T15303_eq (t := tb h hρ r q) (F := F) (m := m) (s := s) (n := ln L r) (q := q) (rm := rm) (g := sg L r) (pv := pv) (i := i) (th_val h hq) hq hn (by omega) hpv (by omega) rfl
  refine key.trans (congrArg Tree.tau (congrArg (fun X => TopK.vT _ _ _ _ X 16 0) ?_))
  have e : (AluOp.add 32).apply [i, 1] = i + 1 := by rw [a_add]; omega
  have e1 : (AluOp.setp Cmp.ne 32 false).apply [(AluOp.add 32).apply [i, 1], sg L r] = ind (¬i + 1 = sg L r) := by rw [e, a_ne]; exact ind_iff (by omega)
  unfold T15743
  rw [e1]
  split
  · exact br_not (not_not.2 ‹_›) _ _
  · rw [br_yes ‹_›, e]; rfl

omit h hρ in
omit [Behind] in
/-- The two counters' zeroing. -/
theorem T15295_z {t : Thread k} {F s n rm g pv : Nat} : T15295 (t := t) F s n rm g pv =
    br ((AluOp.setp Cmp.ne 32 false).apply [v2 k t, 0]) (.act (.st (.sp .shared) 4 (win k t + 1408) [0]) fun _ => .act (.st (.sp .shared) 4 (win k t + 1536) [0]) fun _ => T15299 (t := t) F s n rm g pv) (T15299 (t := t) F s n rm g pv) := rfl
omit h hρ [Behind] in
theorem T15299_bar {t : Thread k} {F s n rm g pv : Nat} : ∃ K, T15299 (t := t) F s n rm g pv = .act (.bar 8432) K := ⟨_, rfl⟩
omit h hρ [Behind] in
set_option maxRecDepth 100000 in
theorem T15299_next {t : Thread k} {F s n rm g pv : Nat} : (T15299 (t := t) F s n rm g pv).next [] = br ((AluOp.setp Cmp.eq 32 false).apply [g, 0]) (T15303 (t := t) F F s n rm g pv 0) (T15746 (t := t) F s rm) := by
  unfold T15299 Tree.next
  with_reducible rfl

set_option maxRecDepth 100000 in
/-- **The ending's way through the staged scores**, from the two counters cleared to the counts sent round. -/
theorem Cta.tail409 {L F B N b pv rm s : Nat} (hF : 4 ≤ F) (hr : r < 8) (hL2 : 16384 < L ∧ L ≤ 2 ^ 19) (hM : S3 k d h hρ L r M) (h1 : Holds4 M (blk h hρ r) 128 0) (h2 : Holds4 M (blk h hρ r) 256 0) (hpv : pv < 2 ^ 32) (hrm : rm ≤ 2048)
    (hN : num (ln L r) (fun p => pv < ek (val k d ρ L (st L r + p))) ≤ 2047)
    {rdU O D : Loc → Prop} {Fin : Mem → (Nat → Tree) → Prop} {Ts : Nat → Tree} (hO : ∀ l, O l → (M l).plain) (hOw : ∀ o, 32 ≤ o → O (sr (blk h hρ r) o) ∧ rdU (sr (blk h hρ r) o)) (hOk : ∀ R < 8, ∀ l ∈ wv (blk h hρ R) nmK (4 * r), O l)
    (hT : ∀ q < 1024, Ts q = (T15299 (t := tb h hρ r q) F s (ln L r) rm (sg L r) pv).next [])
    (fin : ∀ M' Ts', (∀ l, O l → (M' l).plain) → (∀ l, (∀ o, 32 ≤ o → l ≠ sr (blk h hρ r) o) → (∀ R < 8, l ∉ wv (blk h hρ R) nmK (4 * r)) → M' l = M l) → Sn k d h hρ L r pv rm M' →
      (∀ q < 1024, Ts' q = T15759 (t := tb h hρ r q) F s rm (num (ln L r) fun p => pv < ek (val k d ρ L (st L r + p))) (min (num (ln L r) fun p => ek (val k d ρ L (st L r + p)) = pv) rm)) → Fin M' Ts') :
    Cta (eb h hρ r) (mem0 k d) (Given k) rdU O D false (B + 348) Fin (N + 2) b M Ts := by
  have hn := ln_le (r := r) hL2.2
  have hsg : sg L r = (ln L r + 16383) / 16384 := rfl
  have hpos := (sg_pos hr hL2.1).1
  -- the last loop
  refine Cta.pick2 h hρ (L := L) (pv := pv) (rm := rm) (F := F) (B := B) hr hL2 hrm hF hM h1 h2 (by omega) hO (fun _ h => by cases h) hOw
    (lp := fun q m i => l409 k d h hρ L r q F s rm pv m i) (Z := fun q => T15746 (t := tb h hρ r q) F s rm)
    (fun q => .inl ⟨8878, _, rfl⟩) (fun _ _ => rfl) (fun q hq m i hi => l409_eq h hρ hr hq hL2 hpv hi) (fun q hq => ?_) fun M3 Ts3 hpl3 hs3 _ hpk hT3 => .inr ⟨⟨8878, fun q hq => by rw [hT3 q hq]; exact ⟨_, rfl⟩⟩, fun Ts4 hT4 => ?_⟩
  · rw [hT q hq]
    refine T15299_next.trans ?_
    rw [show (AluOp.setp Cmp.eq 32 false).apply [sg L r, 0] = 0 by rw [a_eq, ind_eq]; have := sg_le (r := r) hL2.2; omega, br_zero rfl]; rfl
  -- the send
  refine (?_ : Cta (eb h hρ r) (mem0 k d) (Given k) rdU O D false (B + 342 + 6) Fin (N + 1) (b + 1) M3 Ts4)
  have hne : (num (ln L r) fun p => ek (val k d ρ L (st L r + p)) = pv) < 2 ^ 32 := by have := num_le (ln L r) fun p => ek (val k d ρ L (st L r + p)) = pv; omega
  refine Cta.send h hρ (s := 8892) hr hN hne hrm hpk.na hpk.ne hpl3 (fun _ h => by cases h) hOk (fun o ho => (hOw o ho).2) (X := fun q na ne => T15759 (t := tb h hρ r q) F s rm na ne) (fun q a b => arrX) (fun q hq => by rw [hT4 q hq, hT3 q hq]; exact snX.trans (by rw [show v2 k (tb h hρ r q) = q from th_val h hq])) fun M5 Ts5 hpl5 hs5 hcn hT5 => fin M5 Ts5 hpl5 (fun l h1 h2 => ?_) ⟨?_, hcn⟩ hT5
  · rw [hs5 l h2, hs3 l fun o ho => h1 o (by omega)]
  · have keep {o v : Nat} (hv : Holds4 M3 (blk h hρ r) o v) : Holds4 M5 (blk h hρ r) o v := fun j hj => by
      rw [hs5 _ fun R _ hl => ?_]
      · exact hv j hj
      · obtain ⟨_, _, e⟩ := wv_mem.1 hl
        simp only [sr, Loc.byte.injEq] at e
        have nn := namesK; simp only [List.nodup_cons, List.mem_cons, not_or] at nn; exact nn.1.2.2.2.2.2.2.2.2.1 e.1.symm
    exact ⟨keep hpk.na, keep hpk.ne, hpk.chosen.keep fun _ _ _ => keep, hpk.tied.keep fun _ _ _ => keep⟩

set_option maxRecDepth 100000 in
/-- **From the last round to the counts sent round**, on the way that goes through the staged scores once more. -/
theorem Cta.end409 {L F B N b m i p rm c1 c2 x pv rm' : Nat} {H : Nat → Nat} {c : Nat → RsP} {s : Nat} (hF : 4 ≤ F) (hr : r < 8) (hL2 : 16384 < L ∧ L ≤ 2 ^ 19)
    (hcq : ∀ q < 1024, (c q).pb < 2 ∧ (c q).nl = 1 ∧ (c q).s = s ∧ (c q).n = ln L r ∧ (c q).g = sg L r ∧ (i + 1 = if (c q).pb = 1 then 2 else 3) ∧
      (AluOp.add 32).apply [(AluOp.or 32).apply [(AluOp.shl 32).apply [x, shT (c q).pb i], p], AluOp.selp.apply [(c q).bz, 0, (c q).pb]] = pv)
    (hi : i < 3) (hx : x < 2048) (hs : cuH H 2048 ≤ 2 ^ 20) (hrm : rm ≤ 2 ^ 20) (hbin : IsBin (cuH H) rm x) (hG : Mg2 (blk h hρ r) H x M) (hM : S3 k d h hρ L r M) (hpv : pv < 2 ^ 32) (hrm' : rm' = rm - (cuH H 2048 - cuH H (x + 1))) (hrm2 : rm' ≤ 2048)
    (hN : num (ln L r) (fun p => pv < ek (val k d ρ L (st L r + p))) ≤ 2047)
    {rdU O D : Loc → Prop} {Fin : Mem → (Nat → Tree) → Prop} {Ts : Nat → Tree} (hO : ∀ l, O l → (M l).plain) (hOw : ∀ o, 32 ≤ o → O (sr (blk h hρ r) o) ∧ rdU (sr (blk h hρ r) o)) (hOk : ∀ R < 8, ∀ l ∈ wv (blk h hρ R) nmK (4 * r), O l)
    (hT : ∀ q < 1024, Ts q = (rsA (tb h hρ r q) (c q) i p rm c1 c2 (T14731 (t := tb h hρ r q) F (T12956 (t := tb h hρ r q) F m)) (c q).nl).next [])
    (fin : ∀ M' Ts', (∀ l, O l → (M' l).plain) → (∀ l, (∀ o, 32 ≤ o → l ≠ sr (blk h hρ r) o) → (∀ R < 8, l ∉ wv (blk h hρ R) nmK (4 * r)) → M' l = M l) → Sn k d h hρ L r pv rm' M' →
      (∀ q < 1024, Ts' q = T15759 (t := tb h hρ r q) F s rm' (num (ln L r) fun p => pv < ek (val k d ρ L (st L r + p))) (min (num (ln L r) fun p => ek (val k d ρ L (st L r + p)) = pv) rm')) → Fin M' Ts') :
    Cta (eb h hρ r) (mem0 k d) (Given k) rdU O D false (B + 348) Fin (N + 3) b M Ts := by
  have hn := ln_le (r := r) hL2.2
  have hsg : sg L r = (ln L r + 16383) / 16384 := rfl
  have hpos := (sg_pos hr hL2.1).1
  have hw {q : Nat} : win k (tb h hρ r q) = r * 2 ^ 24 := win_r h hρ hr
  let Z (q : Nat) : Tree := T15299 (t := tb h hρ r q) F s (ln L r) rm' (sg L r) pv
  have hN' {q : Nat} (hq : q < 1024) (p' r' : Nat) : rsN (tb h hρ r q) F m (c q) i p' r' c1 c2 = br ((AluOp.setp Cmp.ne 32 false).apply [v2 k (tb h hρ r q), 0]) (.act (.st (.sp .shared) 4 (win k (tb h hρ r q) + 1408) [0]) fun _ => .act (.st (.sp .shared) 4 (win k (tb h hρ r q) + 1536) [0]) fun _ =>
      T15299 (t := tb h hρ r q) F s (ln L r) r' (sg L r) ((AluOp.add 32).apply [p', AluOp.selp.apply [(c q).bz, 0, (c q).pb]])) (T15299 (t := tb h hρ r q) F s (ln L r) r' (sg L r) ((AluOp.add 32).apply [p', AluOp.selp.apply [(c q).bz, 0, (c q).pb]])) := by
    obtain ⟨h1, h2, h5, h6, h7, h8, -⟩ := hcq q hq
    unfold rsN
    rw [ite_eq_left h8, rsX_409 h2, h5, h6, h7]
    exact T15295_z
  let lg (q : Nat) : List Eff := if q = 0 then [.put (wd (blk h hρ r) 128) 0, .put (wd (blk h hρ r) 256) 0] else []
  have mem {q : Nat} {e : Eff} (he : e ∈ lg q) : q = 0 ∧ ∃ o, (o = 128 ∨ o = 256) ∧ e = .put (wd (blk h hρ r) o) 0 := by
    simp only [lg] at he; split at he
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      exact ⟨‹_›, he.elim (fun h => ⟨_, .inl rfl, h⟩) fun h => ⟨_, .inr rfl, h⟩⟩
    · cases he
  have hZr {q : Nat} : (Z q).rests ∧ (Z q).halts := by obtain ⟨K, e⟩ := T15299_bar (t := tb h hρ r q) (F := F) (s := s) (n := ln L r) (rm := rm') (g := sg L r) (pv := pv); simp only [Z]; rw [e]; exact ⟨rfl, rfl⟩
  have hne0 {q : Nat} (hq : q < 1024) : (AluOp.setp Cmp.ne 32 false).apply [v2 k (tb h hρ r q), 0] = ind (¬q = 0) := by rw [show v2 k (tb h hρ r q) = q from th_val h hq, a_ne]; exact ind_iff (by omega)
  have hwo {o : Nat} (ho : 32 ≤ o) {l : Loc} (hl : l ∈ wd (blk h hρ r) o) : O l ∧ rdU l := by obtain ⟨j, _, rfl⟩ := wd_mem.1 hl; exact hOw _ (by omega)
  have hro : ∀ l, l ∈ wd (blk h hρ r) 384 ∨ l ∈ wd (blk h hρ r) 388 → l ∈ wd (blk h hρ r) 128 ∨ l ∈ wd (blk h hρ r) 256 → False := fun l hl h' => by
    rcases hl with hl | hl <;> rcases h' with h' | h' <;> exact wd_disj (by omega) l hl h'
  refine Cta.fixed (Z := Z) (lg := lg) (B := B + 347) (fun q l => q = 0 ∧ (l ∈ wd (blk h hρ r) 128 ∨ l ∈ wd (blk h hρ r) 256)) hO (fun _ h => by cases h) (fun q hq x hx' => ?_) (fun q hq q' hq' x hx' y hy => ?_) (fun q _ => hZr.2) (fun q hq => ?_) (fun q hq => ?_) fun M1 hpl1 hs1 hput1 Ts1 hT1 => .inr ⟨⟨8432, fun q hq => by rw [hT1 q hq]; exact T15299_bar⟩, fun Ts2 hT2 => ?_⟩
  · obtain ⟨_, o, ho, rfl⟩ := mem hx'; exact ⟨_, _, rfl, wd_nodup, fun l hl => (hwo (by omega) hl).1⟩
  · obtain ⟨_, o, ho, rfl⟩ := mem hx'; obtain ⟨_, o', ho', rfl⟩ := mem hy
    by_cases e : o = o'
    · rw [e]; exact .inr ⟨rfl, rfl⟩
    · exact .inl (wd_disj (by omega))
  · rw [hT q hq]
    refine Free.rsE (hcq q hq).1 hi fun p' r' => ?_
    rw [hN' hq, hne0 hq]
    have hz {a b' : Nat} : Free (eb h hρ r q) (mem0 k d) (Given k) (fun l => q = 0 ∧ (l ∈ wd (blk h hρ r) 128 ∨ l ∈ wd (blk h hρ r) 256)) (fun _ => False) [] (0 + 1024 * 0) 0 (T15299 (t := tb h hρ r q) F s (ln L r) a (sg L r) b') := by
      obtain ⟨K, e⟩ := T15299_bar (t := tb h hρ r q) (F := F) (s := s) (n := ln L r) (rm := a) (g := sg L r) (pv := b'); rw [e]; exact .inl rfl
    refine Free.br' (fun hc => ?_) fun _ => hz
    have h0 := not_not.1 (ind_eq.1 hc)
    exact .inr (.inl ⟨st_intoR h hρ (o := 128) (by omega) (by simp) (by simp) (by simp) fun j hj l hl => ⟨h0, .inl (by simpa [Nat.lt_one_iff.1 hj] using hl)⟩, fun _ _ => .inr (.inl ⟨st_intoR h hρ (o := 256) (by omega) (by simp) (by simp) (by simp) fun j hj l hl => ⟨h0, .inr (by simpa [Nat.lt_one_iff.1 hj] using hl)⟩, fun _ _ => hz⟩)⟩)
  · rw [hT q hq]
    refine (Lw.rsE h hρ (n := 3) (H := H) (x := x) hr (hcq q hq).1 hi hx hs hrm hbin hG (fun l hl => ⟨⟨hl.elim (fun h1 => (hwo (by omega) h1).2) fun h1 => (hwo (by omega) h1).2, (fun h => by cases h), id, by simp, fun _ _ _ h' => hro l hl h'.2⟩, by simp⟩) ?_).mono (by omega)
    rw [hN' hq, hne0 hq, (hcq q hq).2.2.2.2.2.2, ← hrm']
    refine Lw.br' (fun hc => ?_) fun hc => ?_
    · have h0 := not_not.1 (ind_eq.1 hc)
      refine Lw.stR h hρ (n := 2) (o := 128) (by omega) (by simp) (by simp) (by simp) (Lw.stR h hρ (n := 1) (o := 256) (by omega) (by simp) (by simp) (by simp) (.stop ⟨?_, rfl⟩ hZr.1))
      simp only [lg]; rw [ite_eq_left h0]; rfl
    · exact .stop ⟨by simp only [lg]; rw [ite_eq_right (ind_ne.1 hc)], rfl⟩ hZr.1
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
  -- the last loop, and the send
  exact Cta.tail409 h hρ (B := B) (N := N) hF hr hL2 hS1 (hz1 (.inl rfl)) (hz1 (.inr rfl)) hpv hrm2 hN hpl1 hOw hOk (fun q hq => by rw [hT2 q hq, hT1 q hq]) fun M5 T5 hp5 hs5 hS5 hT5 => fin M5 T5 hp5 (fun l h1 h2 => by
    rw [hs5 l h1 h2, hk1 (fun h' => ?_) fun h' => ?_]
    all_goals obtain ⟨j, _, e⟩ := wd_mem.1 h'; exact h1 _ (by omega) e) hS5 hT5
end
end
end Lachesis.TopK
#print axioms Lachesis.TopK.Cta.end409
#print axioms Lachesis.TopK.rsX_409
