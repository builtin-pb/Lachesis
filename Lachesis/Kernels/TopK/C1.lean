import Kernels.TopK.C0

/-! # A long row in eight parts -/

namespace Lachesis.TopK
open Front
variable {k : KLaunch} {d : KDecoded}

/-- A row's vectors of eight scores; block `r`'s first score, how many it has, and in how many stages it holds them. -/
def vL (L : Nat) : Nat := (L + 7) / 8
def st (L r : Nat) : Nat := 8 * (vL L / 8 * r + min r (vL L % 8))
def ln (L r : Nat) : Nat := min (st L (r + 1)) L - st L r
def sg (L r : Nat) : Nat := (ln L r + 16383) / 16384

theorem st_zero (L : Nat) : st L 0 = 0 := by simp [st]
theorem st_succ (L r : Nat) : st L (r + 1) = st L r + 8 * (vL L / 8 + if r < vL L % 8 then 1 else 0) := by
  unfold st; have := Nat.mul_succ (vL L / 8) r; rw [Nat.succ_eq_add_one] at this; split <;> omega
theorem st_end (L : Nat) : L ≤ st L 8 := by unfold st vL; omega
theorem st_mono (L r : Nat) : st L r ≤ st L (r + 1) := by rw [st_succ]; omega
theorem st_le {L r : Nat} (hr : r < 8) (hL : 16384 < L) : st L r ≤ L := by
  have h1 : st L r ≤ 8 * (vL L / 8 * 7 + vL L % 8) := by unfold st; have := Nat.mul_le_mul_left (vL L / 8) (show r ≤ 7 by omega); omega
  have : vL L = (L + 7) / 8 := rfl
  omega
theorem ln_le {L r : Nat} (hL : L ≤ 2 ^ 19) : ln L r ≤ 65536 := by
  unfold ln; rw [st_succ]
  have : vL L = (L + 7) / 8 := rfl
  split <;> omega
theorem sg_le {L r : Nat} (hL : L ≤ 2 ^ 19) : sg L r ≤ 4 := by have := ln_le (r := r) hL; unfold sg; omega
theorem sg_pos {L r : Nat} (hr : r < 8) (hL : 16384 < L) : 0 < sg L r ∧ 1024 ≤ ln L r := by
  have h1 := st_le hr hL
  have h2 : vL L = (L + 7) / 8 := rfl
  have h3 : st L r + 1024 ≤ L := by
    have h1 : st L r ≤ 8 * (vL L / 8 * 7 + vL L % 8) := by unfold st; have := Nat.mul_le_mul_left (vL L / 8) (show r ≤ 7 by omega); omega
    omega
  have : 1024 ≤ ln L r := by unfold ln; rw [st_succ]; split <;> omega
  unfold sg; omega
/-- As many mbarriers as any block's stages need. -/
theorem sg_mb {L r : Nat} (hL : 16384 < L) : sg L r ≤ (vL L + 16383) / 16384 := by
  unfold sg ln; rw [st_succ]
  have : vL L = (L + 7) / 8 := rfl
  split <;> omega
/-- Only the row's last part may end within a vector. -/
theorem ln_mod {L r : Nat} (h : ln L r % 8 ≠ 0) : st L r + ln L r = L := by
  unfold ln at h ⊢
  have h1 : st L (r + 1) % 8 = 0 := by unfold st; omega
  have h2 : st L r % 8 = 0 := by unfold st; omega
  have := st_mono L r
  omega
theorem ln_end {L r : Nat} (hr : r < 8) (hL : 16384 < L) : st L r + ln L r = min (st L (r + 1)) L := by
  have := st_mono L r; have := st_le hr hL; unfold ln; omega

/-- The place of mbarrier `i`. -/
def mbp (c i : Nat) : Fp := (List.range 8).map fun j => sr c (8 * i + j)
theorem mbp_mem {c i : Nat} {l : Loc} : l ∈ mbp c i ↔ ∃ j < 8, l = sr c (8 * i + j) := by
  unfold mbp; simp only [List.mem_map, List.mem_range, eq_comm]
theorem mbp_disj {c i i' : Nat} (hi : i ≠ i') : Disj (mbp c i) (mbp c i') := fun l h1 h2 => by
  obtain ⟨_, _, rfl⟩ := mbp_mem.1 h1; obtain ⟨_, _, e⟩ := mbp_mem.1 h2
  have := sr_inj e; omega

/-- How many scores stage `i` has, how many bytes are copied for them, which is whole vectors of eight, and where they go. -/
def lm (L r i : Nat) : Nat := min (ln L r - 16384 * i) 16384
def cpn (L r i : Nat) : Nat := 16 * ((lm L r i + 7) / 8)
def dsts (c L r i : Nat) : Fp := (List.range (cpn L r i)).map fun j => sr c (17024 + 32768 * i + j)
/-- Where the copies of block `c` go, and their arrivals, if its row is long. -/
def Dl (k : KLaunch) (c : Nat) (l : Loc) : Prop := (16384 : Int) < toInt 32 (length k (rw_ k c)) ∧ ∃ i < sg (length k (rw_ k c)) (rk k c), l ∈ mbp c i ∨ l ∈ dsts c (length k (rw_ k c)) (rk k c) i
theorem Dl.sr {c : Nat} {l : Loc} (hl : Dl k c l) : ∃ o, l = sr c o := by
  obtain ⟨_, i, _, hl | hl⟩ := hl
  · obtain ⟨_, _, rfl⟩ := mbp_mem.1 hl; exact ⟨_, rfl⟩
  · obtain ⟨_, _, rfl⟩ := List.mem_map.1 hl; exact ⟨_, rfl⟩

section
variable (h : Setup k d)
include h

/-- A word of a thread's local array. -/
def lw (c u j : Nat) : Fp := (List.range 4).map fun i => .byte depot.name (some (c, some u)) (16 + 4 * j + i)

theorem locate_lo (t : Thread k) {al o : Nat} (ho : o < 48) (hal : 16 % al = 0) (ha : o % al = 0) : (env k d t).locate (.sp .local) al (524288 + o) = some (.byte depot.name (some (t.1, some t.2)) o) := by
  change (d.vars k.dyn).locateIn k.clusters t.1 t.2 (.sp .local) al _ = _
  have hf : (d.vars k.dyn).vars.filter (·.space == .local) = [depot] := by rw [h.varsD]; decide +kernel
  simp only [Vars.locateIn, Vars.locate, hf]
  refine one ?_
  rw [ite_eq_left (by simp only [depot, var, hal, ha, Nat.le_add_right, decide_true, Nat.add_sub_cancel_left, beq_self_eq_true, Bool.and_true, Bool.true_and]; exact decide_eq_true (by omega))]
  simp [depot, var]

theorem elems_lo (t : Thread k) {a m j : Nat} (ha : a = 524304 + 4 * j) (hj : j < 4) (hm : m = 1 ∨ m = 4 ∧ j = 0) : (env k d t).elems (.sp .local) 4 m a = some ((List.range m).map fun i => lw t.1 t.2 (j + i)) := by
  subst ha
  unfold Env.elems
  rw [show 524304 + 4 * j = 524288 + (16 + 4 * j) by omega, locate_lo h t (by omega) (by rcases hm with rfl | ⟨rfl, -⟩ <;> rfl) (by rcases hm with rfl | ⟨rfl, rfl⟩ <;> omega)]
  simp only [Option.isSome_some, guard, Option.pure_def, ite_true, Option.bind_eq_bind, Option.bind_some]
  refine mapM_some fun i hi => mapM_some fun i' hi' => ?_
  have := List.mem_range.1 hi; have := List.mem_range.1 hi'
  rw [show 524288 + (16 + 4 * j) + i * 4 + i' = 524288 + (16 + 4 * (j + i) + i') by omega, locate_lo h t (by omega) (Nat.mod_one _) (Nat.mod_one _)]

variable {ρ : Nat} (hρ : ρ < rows k)
include hρ

theorem win_r {r q : Nat} (hr : r < 8) : win k (tb h hρ r q) = r * 2 ^ 24 := by change rk k (blk h hρ r) * W24 = _; rw [blk_rk h hρ hr]

/-- What a thread of a long row's block does first. -/
theorem long0 {r q F L : Nat} (hr : r < 8) (hq : q < 1024) (hL : L = length k ρ) (hL2 : 16384 < L ∧ L ≤ 2 ^ 19) :
    ∃ K, T0 (k := k) (t := tb h hρ r q) F = .act (.ld (.sp .global) 4 1 (dis 64 (v21 k (tb h hρ r q)) 0)) K ∧
      K [L] = br (ind ((vL L + 16383) / 16384 ≤ q)) (.act (.mbInit (win k (tb h hρ r q) + (1280 + 8 * q)) 1) fun _ => T1698 (t := tb h hρ r q) F L (L + 7) (vL L) L) (T1698 (t := tb h hρ r q) F L (L + 7) (vL L) L) := by
  have hv : (tb h hρ r q).2.val = q := th_val h hq
  have hw := win_r h hρ (q := q) hr
  unfold T0
  refine ⟨_, rfl, ?_⟩
  have h19 : v2 k (tb h hρ r q) = q := hv
  have e74 : dis 32 (v1274 k (tb h hρ r q)) 0 = win k (tb h hρ r q) + (1280 + 8 * q) := by
    rw [v1274, v50, v1090, h19, a_shl, a_add, show Nat.min (3 % 2 ^ 32) 32 = 3 from rfl, hw]
    exact (dis0 (by omega)).trans (by omega)
  have hm : AluOp.apply (.max 32 true) [L, 0] = L := by
    simp only [AluOp.apply, Cmp.on, Cmp.test]
    rw [toInt_small (by omega)]; simp [toInt]; split <;> omega
  have e1 : AluOp.apply (.add 32) [L, 7] = L + 7 := ad_eq (by omega)
  have e2 : AluOp.apply (.shr 32 false) [L + 7, 3] = vL L := by rw [a_shr, Nat.mod_eq_of_lt (by omega), show Nat.min (3 % 2 ^ 32) 32 = 3 from rfl, Nat.shiftRight_eq_div_pow]; rfl
  have e3 : AluOp.apply (.add 32) [vL L, 16383] = vL L + 16383 := ad_eq (by unfold vL; omega)
  have e4 : AluOp.apply (.shr 32 false) [vL L + 16383, 14] = (vL L + 16383) / 16384 := by rw [a_shr, Nat.mod_eq_of_lt (by unfold vL; omega), show Nat.min (14 % 2 ^ 32) 32 = 14 from rfl, Nat.shiftRight_eq_div_pow]
  simp only [List.getD_cons_zero, hm, e1, e2, e3, e4, h19, e74]
  rw [c_gt (by omega) (by decide), c_gt (by omega) (by decide), c_gt (by omega) (by decide), br_yes (by omega), br_yes (by omega), br_not (by omega), a_geu, Nat.mod_eq_of_lt (by unfold vL; omega), Nat.mod_eq_of_lt (by omega)]
  rfl

/-- The registers of a block's part: its first score, how many, and in how many stages. -/
theorem part_regs {r q L : Nat} (hr : r < 8) (hL2 : 16384 < L ∧ L ≤ 2 ^ 19) :
    let a := AluOp.apply (.shl 32) [AluOp.apply (.madLo 32) [AluOp.apply (.shr 32 false) [L + 7, 6], v0 k (tb h hρ r q), AluOp.apply (.min 32 false) [v0 k (tb h hρ r q), AluOp.apply (.and 32) [vL L, 7]]], 3]
    a = st L r ∧ AluOp.apply (.sub 32) [AluOp.apply (.min 32 false) [AluOp.apply (.add 32) [a, AluOp.apply (.shl 32) [AluOp.apply (.add 32) [AluOp.apply (.shr 32 false) [L + 7, 6], AluOp.apply .selp [1, 0, AluOp.apply (.setp .lt 32 false) [v0 k (tb h hρ r q), AluOp.apply (.and 32) [vL L, 7]]]], 3]], L], a] = ln L r := by
  have h17 : v0 k (tb h hρ r q) = r := blk_rk h hρ hr
  have hvL : vL L = (L + 7) / 8 := rfl
  have e6 : AluOp.apply (.shr 32 false) [L + 7, 6] = vL L / 8 := by rw [a_shr, Nat.mod_eq_of_lt (by omega), show Nat.min (6 % 2 ^ 32) 32 = 6 from rfl, Nat.shiftRight_eq_div_pow]; omega
  have e7 : AluOp.apply (.and 32) [vL L, 7] = vL L % 8 := by rw [a_and, show 7 = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
  have hq8 : vL L / 8 * r ≤ vL L / 8 * 7 := Nat.mul_le_mul_left _ (by omega)
  have h1 := st_le hr hL2.1
  have ea : AluOp.apply (.shl 32) [AluOp.apply (.madLo 32) [AluOp.apply (.shr 32 false) [L + 7, 6], v0 k (tb h hρ r q), AluOp.apply (.min 32 false) [v0 k (tb h hρ r q), AluOp.apply (.and 32) [vL L, 7]]], 3] = st L r := by
    rw [h17, e6, e7, min_eq h hρ (by omega) (by omega), a_mad, a_shl, show Nat.min (3 % 2 ^ 32) 32 = 3 from rfl]; unfold st; omega
  refine ⟨ea, ?_⟩
  rw [ea, h17, e6, e7, a_ltu, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), a_sel_ind, show AluOp.apply (.add 32) [vL L / 8, if r < vL L % 8 then 1 else 0] = _ from ad_eq (by split <;> omega), a_shl, show Nat.min (3 % 2 ^ 32) 32 = 3 from rfl]
  rw [show (vL L / 8 + if r < vL L % 8 then 1 else 0) * 2 ^ 3 % 2 ^ 32 = 8 * (vL L / 8 + if r < vL L % 8 then 1 else 0) by split <;> omega, show AluOp.apply (.add 32) [st L r, 8 * (vL L / 8 + if r < vL L % 8 then 1 else 0)] = st L (r + 1) by rw [st_succ]; exact ad_eq (by split <;> omega)]
  have h2 := st_mono L r
  rw [min_eq h hρ (by rw [st_succ]; split <;> omega) (by omega)]
  exact sb_eq (by omega) (by omega)

/-! ## The first phase: the mbarriers -/

/-- A block's own shared and local memory. -/
def Shr (c : Nat) (l : Loc) : Prop := ∃ v u o, l = .byte v (some (c, u)) o
/-- What the threads of block `r` may read in the first step. -/
def RdF (k : KLaunch) (d : KDecoded) (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k) (r : Nat) (l : Loc) : Prop := ¬Aw k ρ l ∧ (∀ r' < 8, r' ≠ r → ¬Shr (blk h hρ r') l) ∧ (false = true ∨ Home (blk h hρ r) l)

omit h hρ in
theorem rdF_own (h : Setup k d) (hρ : ρ < rows k) {r : Nat} (hr : r < 8) {l : Loc} (hl : Shr (blk h hρ r) l) : RdF k d h hρ r l := by
  obtain ⟨v, u, o, rfl⟩ := hl
  refine ⟨fun ⟨i, _, hm⟩ => ?_, fun r' hr' hne ⟨v', u', o', e⟩ => ?_, .inr fun _ _ _ _ e => ?_⟩
  · obtain ⟨_, _, e⟩ := mine_heap h hm; cases e
  · simp only [Loc.byte.injEq, Option.some.injEq, Prod.mk.injEq] at e
    have h1 := blk_rk h hρ hr; have h2 := blk_rk h hρ hr'
    rw [e.2.1.1] at h1
    omega
  · cases e; rfl
omit h hρ in
theorem rdF_given (h : Setup k d) (hρ : ρ < rows k) {r : Nat} {l : Loc} (hl : Given k l) : RdF k d h hρ r l := by
  have h1 := rd0_given (ρ := ρ) (c := blk h hρ r) h hl
  refine ⟨h1.1, fun r' _ _ ⟨v, u, o, e⟩ => ?_, .inr (h1.2.2.resolve_left (by simp))⟩
  exact not_given h (ρ := ρ) (c := blk h hρ r') (.inl ⟨v, u, o, e⟩) hl

/-- The steps still to do of block `r` before the cluster's first barrier. -/
abbrev Fst (r B n b : Nat) (Fin : Mem → (Nat → Tree) → Prop) (M : Mem) (Ts : Nat → Tree) : Prop :=
  Cta (eb h hρ r) (mem0 k d) (Given k) (RdF k d h hρ r) (Shr (blk h hρ r)) (Dl k (blk h hρ r)) true B Fin n b M Ts

end
/-- The memory after the block's first barrier: `n` mbarriers, and else what was there. -/
structure Mb0 (k : KLaunch) (d : KDecoded) (c n : Nat) (M : Mem) : Prop where
  mb : ∀ i < n, ∀ l ∈ mbp c i, M l = .mb (mbp c i) 1
  rest : ∀ l, (∀ i < n, l ∉ mbp c i) → M l = mem0 k d l

section
variable (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k)
include h hρ

theorem mem0_shr {c : Nat} {l : Loc} (hl : Shr c l) : (mem0 k d l).plain := by
  have hn := not_given h (ρ := ρ) (c := c) (.inl hl)
  obtain ⟨v, u, o, rfl⟩ := hl
  unfold mem0
  rw [ite_eq_left (by trivial), ite_eq_right hn]; trivial

theorem mbar_at {r q a i : Nat} (ha : a = win k (tb h hρ r q) + (1280 + 8 * i)) (hi : i < 4) : (eb h hρ r q).mbar (.sp .shared) a = some (mbp (blk h hρ r) i) :=
  h.bytes_sr _ (o := 8 * i) ha (by omega) rfl (by omega) (by omega)

theorem long1 {r F L B n : Nat} {Fin : Mem → (Nat → Tree) → Prop} (hr : r < 8) (hL : L = length k ρ) (hL2 : 16384 < L ∧ L ≤ 2 ^ 19)
    (next : ∀ M Ts, Mb0 k d (blk h hρ r) ((vL L + 16383) / 16384) M → (∀ q < 1024, Ts q = (T1698 (t := tb h hρ r q) F L (L + 7) (vL L) L).next []) → Fst h hρ r (B + 4) n 1 Fin M Ts) :
    Fst h hρ r (B + 4) (n + 1) 0 Fin (mem0 k d) (fun q => T0 (t := tb h hρ r q) F) := by
  have hN : (vL L + 16383) / 16384 ≤ 4 := by unfold vL; omega
  have l0 (q : Nat) (hq : q < 1024) := long0 h hρ (F := F) hr hq hL hL2
  generalize (vL L + 16383) / 16384 = N at *
  have hsh {q : Nat} {l : Loc} (hl : l ∈ mbp (blk h hρ r) q) : Shr (blk h hρ r) l := by obtain ⟨_, _, rfl⟩ := mbp_mem.1 hl; exact ⟨_, _, _, rfl⟩
  let Te (q : Nat) : Tree := T1698 (t := tb h hρ r q) F L (L + 7) (vL L) L
  let lg (q : Nat) : List Eff := if N ≤ q then [] else [.mbI (mbp (blk h hρ r) q) 1]
  have mem {q : Nat} {e : Eff} (he : e ∈ lg q) : q < N ∧ e = .mbI (mbp (blk h hρ r) q) 1 := by
    simp only [lg] at he; split at he
    · cases he
    · exact ⟨by omega, List.mem_singleton.1 he⟩
  have hrw {q : Nat} : rw_ k (tb h hρ r q).1 = ρ := blk_row h hρ r
  refine .inr ⟨fun q l => q < N ∧ l ∈ mbp (blk h hρ r) q, fun _ => False, [], 0, 0, _, Phase.lanes (B := B + 3) (P := fun q es T => es = lg q ∧ T = Te q) (fun q hq => ?_) (fun q hq => ?_) (fun q es T hP => by rw [hP.2]; exact rfl) (fun es Ts' hP => ?_) fun es fin Ts' hP => ?_⟩
  · obtain ⟨K, h1, h2⟩ := l0 q hq
    beta_reduce
    rw [h1]
    refine .inr (.inl ⟨trivial, fun as ha => ?_⟩)
    rw [told_len h _ ha, hrw, ← hL, h2]
    refine Free.br' (fun hc => .inr (.inl ⟨fun fp he l hl => ?_, fun _ _ => .inl rfl⟩)) fun _ => .inl rfl
    have hc := ind_eq.1 hc
    have : (eb h hρ r q).mbar (.sp .shared) _ = some fp := he
    rw [mbar_at h hρ rfl (by omega)] at this
    cases this
    exact ⟨by omega, hl⟩
  · obtain ⟨K, h1, h2⟩ := l0 q hq
    obtain ⟨fps, g1, g2, g3⟩ := h.load_len (tb h hρ r q) hrw.symm
    beta_reduce
    rw [h1]
    refine .ld (n := B + 2) (vs := [length k ρ]) g1 g2 (fun fp hf l hl => ⟨⟨rdF_given h hρ (g3 fp hf l hl), fun _ _ hD => ?_, id, by simp, fun t' _ _ ⟨_, h'⟩ => ?_⟩, by simp⟩) ?_
    · obtain ⟨o, rfl⟩ := hD.sr; exact not_given h (ρ := ρ) (c := blk h hρ r) (.inl ⟨_, _, _, rfl⟩) (g3 fp hf _ hl)
    · exact not_given h (ρ := ρ) (.inl (hsh h')) (g3 fp hf _ hl)
    rw [← hL, h2]
    refine Lw.br' (fun hc => ?_) fun hc => ?_
    · have hc := ind_eq.1 hc
      exact .mbInit (n := B + 1) (mbar_at h hρ rfl (by omega)) ⟨by decide, by decide⟩ (fun l hl => mem0_shr h hρ (hsh hl)) (.stop ⟨by simp only [lg]; rw [ite_eq_right hc]; rfl, rfl⟩ rfl)
    · have hc := ind_ne.1 hc
      exact .stop ⟨by simp only [lg]; rw [ite_eq_left hc], rfl⟩ rfl
  · have at' {t : Nat} (ht : t < 1024) {y : Eff} (hy : y ∈ es t) : t < N ∧ y = .mbI (mbp (blk h hρ r) t) 1 := by rw [(hP t ht).1] at hy; exact mem hy
    refine ⟨⟨fun t ht t' ht' hne x hx y hy => ?_, fun t ht => ?_⟩, fun l ⟨t, ht, y, hy, hl⟩ => ?_, fun t ht fp v hy => ?_, fun t ht _ _ _ hy => ?_, fun t ht _ _ _ => ⟨rfl, rfl⟩, fun t ht _ _ hy => ?_⟩
    · rw [(at' ht hx).2, (at' ht' hy).2]; exact mbp_disj hne
    · rw [(hP t ht).1]; simp only [lg]; split
      · exact .nil
      · exact List.pairwise_singleton _ _
    · rw [(at' ht hy).2] at hl; exact hsh hl
    · cases (at' ht hy).2
    · cases (at' ht hy).2
    · cases (at' ht hy).2
  · classical
    have at' {t : Nat} (ht : t < 1024) {y : Eff} (hy : y ∈ es t) : t < N ∧ y = .mbI (mbp (blk h hρ r) t) 1 := by rw [(hP t ht).1] at hy; exact mem hy
    have is' {t : Nat} (ht : t < N) : .mbI (mbp (blk h hρ r) t) 1 ∈ es t := by rw [(hP t (by omega)).1]; simp only [lg]; rw [ite_eq_right (by omega)]; exact .head _
    refine ⟨fun l => if hi : ∃ i < N, l ∈ mbp (blk h hρ r) i then .mb (mbp (blk h hρ r) hi.choose) 1 else mem0 k d l, fun l => ?_, .inr ⟨⟨3399, fun q hq => ?_⟩, fun Ts'' hT => next _ _ ⟨fun i hi l hl => ?_, fun l hl => ?_⟩ fun q hq => by rw [hT q hq, (hP q hq).2]⟩⟩
    · beta_reduce
      split
      · rename_i hi
        obtain ⟨h1, h2⟩ := hi.choose_spec
        refine .mbar ⟨_, by omega, _, is' h1, h2⟩ fun t ht x hx hl => ?_
        obtain ⟨h3, rfl⟩ := at' ht hx
        by_cases he : t = hi.choose
        · rw [← he]
        · exact (mbp_disj he l hl h2).elim
      · rename_i hi
        refine .same fun ⟨t, ht, x, hx, hl⟩ => hi ?_
        obtain ⟨h3, rfl⟩ := at' ht hx
        exact ⟨t, h3, hl⟩
    · rw [(hP q hq).2]; exact ⟨_, rfl⟩
    · have hi' : ∃ i < N, l ∈ mbp (blk h hρ r) i := ⟨i, hi, hl⟩
      rw [dite_eq_left hi']
      by_cases he : hi'.choose = i
      · rw [he]
      · exact (mbp_disj he l hi'.choose_spec.2 hl).elim
    · rw [dite_eq_right fun ⟨i, hi, hl'⟩ => hl i hi hl']
end
end Lachesis.TopK
#print axioms Lachesis.TopK.long1
