import Kernels.TopK.Settle
import Kernels.TopK.Won
import Kernels.TopK.Walk

/-! # A row of at most 2,048 scores: every index, then -1 -/

namespace Lachesis.TopK
open Front Classical

variable {k : KLaunch} {d : KDecoded}


namespace Setup
variable (h : Setup k d) (t : Thread k)
include h

omit t in
theorem arr_lt (x : Arr) : x.addr k + x.size k ≤ 2 ^ 64 := by
  obtain ⟨-, A, hA, h1, h2⟩ := h.host.arrays x
  have := (h.admits.below A hA).le
  omega

theorem row33 : rw_ k t.1 < rows k ∧ rows k ≤ 33 := ⟨h.rw_lt _, h.host.rows_.2⟩

theorem s21 : v21 k t = Arr.lengths.addr k + 4 * rw_ k t.1 := by
  have h1 := h.row33 t; have h2 := h.arr_lt .lengths
  simp only [Arr.size] at h2
  simp only [v21, v20, v1, v7, a_add64, a_mulWide]
  change (par k 16 8 + _) % _ = par k 16 8 + _
  change par k 16 8 + _ ≤ _ at h2
  rw [Nat.mod_eq_of_lt (show rw_ k t.1 < 2 ^ 32 by omega)]
  omega

theorem s34 : AluOp.apply (.add 64) [v8 k t, v34 k t] = Arr.output.addr k + 8192 * rw_ k t.1 + 4 * t.2.val := by
  have h1 := h.row33 t; have h2 := h.arr_lt .output; have h3 := h.tid t
  simp only [Arr.size] at h2
  simp only [v8, v34, v33, v70030, v24, v2, v1, a_add64, a_mulWide, a_shl]
  show _ = par k 8 8 + 8192 * _ + 4 * _
  change par k 8 8 + _ ≤ _ at h2
  norm_num
  omega

/-- A row's length is what its threads load first. -/
theorem load_len {x : Nat} (hx : x = rw_ k t.1) : ∃ fps, (env k d t).elems (.sp .global) 4 1 (dis 64 (v21 k t) 0) = some fps ∧ fps.mapM ((mem0 k d).word []) = some [length k x] ∧ ∀ fp ∈ fps, ∀ l ∈ fp, Given k l := by
  have h1 := h.row33 t; have h2 := h.arr_lt .lengths
  obtain ⟨h3, h4⟩ := h.host.arrays .lengths
  simp only [Arr.size] at h2 h4
  have h5 : 4 ∣ Arr.lengths.addr k := h3
  rw [h.s21, dis0 (by omega)]
  refine ⟨_, h.elems_gl t h4 (by omega) (by omega) (by omega) (by omega), ?_, ?_⟩
  · have := (mem0_length h h1.1).1
    subst hx
    simp only [List.range_one, List.map_cons, List.map_nil, Nat.zero_mul, Nat.add_zero, List.mapM_cons, List.mapM_nil, this]; rfl
  · intro fp hf l hl
    simp only [List.range_one, List.map_cons, List.map_nil, List.mem_singleton] at hf
    subst hf
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hl
    have := List.mem_range.1 hj
    exact ⟨_, .inl ⟨by omega, by omega⟩, rfl⟩
end Setup

theorem or_high {x n m : Nat} (hx : x < 2 ^ n) : x ||| 2 ^ n * m = x + 2 ^ n * m := by
  rw [Nat.or_comm, ← Nat.two_pow_add_eq_or_of_lt hx, Nat.add_comm]

/-- What a thread of the short path stores as word `i`. -/
def shortv (n i : Nat) : Nat := if (i : Int) < toInt 32 n then i else 4294967295

theorem br_pos {w : Nat} (h : w ≠ 0) (T0 T1 : Tree) : br w T0 T1 = T1 := by unfold br; rw [ite_eq_right h]
theorem br_zero {w : Nat} (h : w = 0) (T0 T1 : Tree) : br w T0 T1 = T0 := by unfold br; rw [ite_eq_left h]

section
variable (h : Setup k d) {M : Mem} {rd : Nat → Loc → Prop} {e : Nat → Env Reg Loc}
include h

/-- A store to the output. -/
theorem out_elems (t : Thread k) {ρ i a : Nat} (hρ : ρ < rows k) (hi : i < 2048) (ha : a = Arr.output.addr k + 8192 * ρ + 4 * i) : (env k d t).elems (.sp .global) 4 1 a = some [outw k ρ i] := by
  subst ha
  obtain ⟨h1, h2⟩ := h.host.arrays .output
  have h3 : 4 ∣ Arr.output.addr k := h1
  simp only [Arr.size] at h2
  have : (ρ + 1) * 8192 ≤ rows k * 8192 := Nat.mul_le_mul_right _ hρ
  rw [h.elems_gl t h2 (by omega) (by omega) (by omega) (by omega)]
  simp only [List.range_one, List.map_cons, List.map_nil, Nat.zero_mul, Nat.add_zero]; rfl

end

/-- What thread `q` of the first block does on the short path. -/
def shortLog (k : KLaunch) (ρ q : Nat) : List Eff := [.put (outw k ρ q) (shortv (length k ρ) q), .put (outw k ρ (q + 1024)) (shortv (length k ρ) (q + 1024))]

section
variable (h : Setup k d) {M : Mem} {rd : Nat → Loc → Prop} {e : Nat → Env Reg Loc}
include h

theorem told_len (t : Thread k) {as : List Nat} (ha : Act.told (env k d t) (mem0 k d) (Given k) (.ld (.sp .global) 4 1 (dis 64 (v21 k t) 0)) as) : as = [length k (rw_ k t.1)] := by
  obtain ⟨fps, g1, g2, g3⟩ := h.load_len t rfl
  have := ha.2 fps g1 g3
  rw [g2] at this; exact (Option.some.inj this).symm

theorem outw_mine {ρ i : Nat} (hρ : ρ < rows k) (hi : i < 2048) : ∀ l ∈ outw k ρ i, Mine k ρ l := fun l hl => by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hl
  have := List.mem_range.1 hj
  exact ⟨_, .inl ⟨by omega, by omega⟩, hρ, rfl⟩

/-- The short path's tree, once the length is told. -/
def shortTree (k : KLaunch) (ρ q : Nat) (hd : Bool) : Tree := if hd then
  .tau (.act (.st (.sp .global) 4 (Arr.output.addr k + 8192 * ρ + 4 * q) [shortv (length k ρ) q]) fun _ =>
    .tau (.act (.st (.sp .global) 4 (Arr.output.addr k + 8192 * ρ + 4 * (q + 1024)) [shortv (length k ρ) (q + 1024)]) fun _ => .done)) else .done

theorem round34 {t : Thread k} {F r a i len : Nat} {rec : Nat → Nat → Nat → Tree} (hi : i < 2048) (hr : (r + 1024) % 2 ^ 32 = i) (ha : a = Arr.output.addr k + 8192 * rw_ k t.1 + 4 * i) (hrlt : r < 2 ^ 32) :
    B34 (k := k) (t := t) F rec len r a = .act (.st (.sp .global) 4 (Arr.output.addr k + 8192 * rw_ k t.1 + 4 * i) [shortv len i]) fun _ => if i < r then rec len i ((a + 4096) % 2 ^ 64) else .done := by
  have h1 := h.row33 t; have h2 := h.arr_lt .output
  simp only [Arr.size] at h2
  have hv : AluOp.apply (.add 32) [r, 1024] = i := hr
  unfold B34
  simp only [hv, a_gts, a_sel_ind, a_ltu, a_add64, br_ind]
  rw [Nat.mod_eq_of_lt (show i < 2 ^ 32 by omega), Nat.mod_eq_of_lt hrlt, dis0 (by omega), ha, toInt_small (show i < 2 ^ 31 by omega)]
  rfl

theorem T0_short (t : Thread k) {F : Nat} (hlen : ¬(2048 : Int) < toInt 32 (length k (rw_ k t.1))) :
    ∃ K, T0 (k := k) (t := t) (F + 2) = .act (.ld (.sp .global) 4 1 (dis 64 (v21 k t) 0)) K ∧ K [length k (rw_ k t.1)] = shortTree k (rw_ k t.1) t.2.val (rk k t.1 == 0) := by
  have hq2 := h.tid t
  have h1 := h.row33 t; have h2 := h.arr_lt .output
  simp only [Arr.size] at h2
  unfold T0
  refine ⟨_, rfl, ?_⟩
  simp only [List.getD_cons_zero, a_gts]
  rw [br_not (by rwa [show toInt 32 2048 = 2048 from rfl])]
  have hv : v31 k t = ind (¬rk k t.1 = 0) := by
    have := h.rk_lt t
    simp only [v31, v0, a_ne]
    congr 1; simp; omega
  rw [hv, br_ind]
  by_cases hr : rk k t.1 = 0
  swap
  · rw [ite_eq_left hr]; simp [shortTree, hr]; rfl
  rw [ite_eq_right (not_not.2 hr)]
  have hor : AluOp.apply (.or 32) [v2 k t, 4294966272] = t.2.val + 4294966272 := by
    rw [a_or, v2, show (4294966272 : Nat) = 2 ^ 10 * 4194303 by norm_num, or_high (by omega)]; omega
  rw [hor, h.s34]
  change Tree.tau (B34 (F + 2) (T34 (F + 2) (F + 1)) _ _ _) = _
  rw [round34 h (i := t.2.val) (by omega) (by omega) rfl (by omega)]
  simp only [show t.2.val < t.2.val + 4294966272 by omega, ↓reduceIte]
  change Tree.tau (.act _ fun _ => .tau (B34 (F + 2) (T34 (F + 2) F) _ _ _)) = _
  rw [round34 h (i := t.2.val + 1024) (by omega) (by omega) (by omega) (by omega)]
  simp [shortTree, hr]

theorem outw_disj {ρ i j : Nat} (hρ : ρ < rows k) (hi : i < 2048) (hj : j < 2048) (hij : i ≠ j) : Disj (outw k ρ i) (outw k ρ j) := fun l h1 h2 => by
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 h1
  obtain ⟨b, hb, he⟩ := List.mem_map.1 h2
  have ha := List.mem_range.1 ha; have hb := List.mem_range.1 hb
  have := h.gb_inj (buf_out h hρ) (buf_out h hρ) (a := Arr.output.addr k + 8192 * ρ + 4 * j + b) (b := Arr.output.addr k + 8192 * ρ + 4 * i + a) (by omega) (by omega) he
  omega

theorem outw_nodup {ρ : Nat} (hρ : ρ < rows k) {i : Nat} (hi : i < 2048) : (outw k ρ i).Nodup := by
  unfold outw
  refine List.Nodup.map_on (fun a ha b hb hab => ?_) List.nodup_range
  have ha := List.mem_range.1 ha; have hb := List.mem_range.1 hb
  have := h.gb_inj (buf_out h hρ) (buf_out h hρ) (by omega) (by omega) hab
  omega

/-- **A short row's steps**: one, of one phase. -/
theorem clu_short {ρ : Nat} (hρ : ρ < rows k) (hlen : ¬(2048 : Int) < toInt 32 (length k ρ)) {away : Loc → Prop} (haway : ∀ l, Given k l → ¬away l) {D : Nat → Loc → Prop} (hD : ∀ r l, D r l → ∃ c o, l = sr c o) {F N N' B : Nat} :
    Clu (fun r q => env k d (th h (blk h hρ r) q)) (mem0 k d) (Given k) away D (fun r => Home (blk h hρ r)) (Won k d ρ) (N' + 1) (B + 7) true (N + 1) (mem0 k d) (fun r q => T0 (t := th h (blk h hρ r) q) (F + 2)) := by
  have hv {q : Nat} (hq : q < 1024) {r : Nat} : (th h (blk h hρ r) q).2.val = q := th_val h hq
  have hrw {q r : Nat} : rw_ k (th h (blk h hρ r) q).1 = ρ := blk_row h hρ r
  have hrk {q r : Nat} (hr : r < 8) : rk k (th h (blk h hρ r) q).1 = r := blk_rk h hρ hr
  have hT {q r : Nat} (hq : q < 1024) (hr : r < 8) := T0_short h (th h (blk h hρ r) q) (F := F) (by rw [hrw]; exact hlen)
  have hmem : ∀ i < 2048, ∀ l ∈ outw k ρ i, Mine k ρ l := fun i hi => outw_mine h hρ hi
  have hnd : ∀ l, Mine k ρ l → ∀ r, ¬D r l := fun l hl r hd => by
    obtain ⟨c, o, h2⟩ := hD r l hd
    obtain ⟨_, _, h3⟩ := mine_heap h hl
    rw [h2] at h3; cases h3
  have hel {q r i : Nat} (hi : i < 2048) := out_elems h (th h (blk h hρ r) q) hρ hi rfl
  refine ⟨fun _ => Mine k ρ, fun r l => r = 0 ∧ Mine k ρ l, fun _ _ _ => none, fun _ _ => [], false, fun r M Ts => (∀ t < 1024, Ts t = .done) ∧ (r = 0 → ∀ i < 2048, M.Has (outw k ρ i) (shortv (length k ρ) i)), ?_⟩
  -- what a tree does, once told the length
  have stores {r q : Nat} (hq : q < 1024) (hr : r < 8) {P : Tree → Prop} (hdone : P .done) (htau : ∀ T, P T → P (.tau T)) (hst : r = 0 → ∀ i v T, (i = q ∨ i = q + 1024) → P T → P (.act (.st (.sp .global) 4 (Arr.output.addr k + 8192 * ρ + 4 * i) [v]) fun _ => T)) : P (shortTree k ρ q (r == 0)) := by
    unfold shortTree
    by_cases h0 : r = 0
    · rw [ite_eq_left (by simpa using h0)]
      exact htau _ (hst h0 _ _ _ (.inl rfl) (htau _ (hst h0 _ _ _ (.inr rfl) hdone)))
    · rw [ite_eq_right (by simpa using h0)]; exact hdone
  have into {r q i v : Nat} (hq : q < 1024) (hi : i = q ∨ i = q + 1024) {R : Loc → Prop} (hR : ∀ l ∈ outw k ρ i, R l) : Act.into (env k d (th h (blk h hρ r) q)) R (.st (.sp .global) 4 (Arr.output.addr k + 8192 * ρ + 4 * i) [v]) := by
    intro fps he fp hf l hl
    rw [show [v].length = 1 from rfl, hel (by omega)] at he; cases he
    rw [List.mem_singleton.1 hf] at hl; exact hR l hl
  constructor
  · -- whatever they are told
    refine ⟨_, fun r hr q hq => ?_, .inl fun _ _ _ h => h⟩
    obtain ⟨K, h1, h2⟩ := hT hq hr
    rw [hrw, hrk hr, hv hq] at h2
    rw [h1]
    refine ⟨trivial, fun as ha => ?_⟩
    rw [told_len h _ ha, hrw, h2]
    refine stores (P := Stay _ _ _ _ _ _) hq hr trivial (fun _ h => h) fun _ i v T hi hT => ⟨into hq hi (hmem i (by omega)), fun _ _ => hT⟩
  · right
    rintro r hr l ⟨-, hl⟩ v c' u o h1
    obtain ⟨_, _, h3⟩ := mine_heap h hl
    rw [h1] at h3; cases h3
  · intro r hr
    right
    refine ⟨fun q l => r = 0 ∧ ∃ i, (i = q ∨ i = q + 1024) ∧ l ∈ outw k ρ i, fun _ => False, [], 0, 0, _, Phase.lanes (B := B + 6) (P := fun q es T => es = (if r = 0 then shortLog k ρ q else []) ∧ T = .done) ?_ ?_ ?_ ?_ ?_⟩
    · intro q hq
      obtain ⟨K, h1, h2⟩ := hT hq hr
      rw [hrw, hrk hr, hv hq] at h2
      beta_reduce
      rw [h1]
      refine .inr (.inl ⟨trivial, fun as ha => ?_⟩)
      rw [told_len h _ ha, hrw, h2]
      exact stores (P := Free _ _ _ _ _ _ _ _) hq hr trivial (fun _ h => h) fun h0 i v T hi hT => .inr (.inl ⟨into hq hi fun l hl => ⟨h0, i, hi, hl⟩, fun _ _ => hT⟩)
    · intro q hq
      obtain ⟨K, h1, h2⟩ := hT hq hr
      rw [hrw, hrk hr, hv hq] at h2
      obtain ⟨fps, g1, g2, g3⟩ := h.load_len (th h (blk h hρ r) q) hrw.symm
      beta_reduce
      rw [h1]
      refine .ld (vs := [length k ρ]) g1 g2 (fun fp hf l hl => ⟨?_, by simp⟩) ?_
      · have hg := g3 fp hf l hl
        have hm := given_mine h hg (i := ρ)
        obtain ⟨x, a, -, -, -, -, h3⟩ := given_at h hg
        obtain ⟨_, _, _, _, e⟩ := KLaunch.allocLoc_heap h3
        refine ⟨⟨haway l hg, fun _ _ _ => hm, .inr fun _ _ _ _ h' => by rw [e] at h'; cases h'⟩, fun _ _ hd => ?_, id, by simp, fun t' ht' _ => ?_⟩
        · obtain ⟨_, _, h4⟩ := hD r l hd; rw [e] at h4; cases h4
        · rintro ⟨-, i, hi, h'⟩; exact hm (hmem i (by omega) l h')
      rw [h2]
      have hb (i : Nat) (hi : i < 2048) : shortv (length k ρ) i % 2 ^ (8 * 4) = shortv (length k ρ) i := by unfold shortv; split <;> omega
      by_cases h0 : r = 0
      · subst h0
        change Lw _ _ _ _ _ _ _ (.tau (.act _ fun _ => .tau (.act _ fun _ => .done)))
        refine .tau (.st (hel (q := q) (r := 0) (i := q) (by omega)) (by simp) (.tau (.st (hel (q := q) (r := 0) (i := q + 1024) (by omega)) (by simp) (.stop ?_ trivial))))
        refine ⟨?_, rfl⟩
        simp only [↓reduceIte, shortLog, List.zip_cons_cons, List.zip_nil_right, List.map_cons, List.map_nil, List.nil_append, List.cons_append, hb q (by omega), hb (q + 1024) (by omega)]
      · rw [show (r == 0) = false by simpa using h0]
        exact .stop ⟨by simp [h0], rfl⟩ trivial
    · rintro t es T ⟨-, rfl⟩; trivial
    · intro es Ts' hP
      -- each store is a word of its own
      have each {t : Nat} (ht : t < 1024) {y : Eff} (hy : y ∈ es t) : r = 0 ∧ ∃ i, (i = t ∨ i = t + 1024) ∧ y = .put (outw k ρ i) (shortv (length k ρ) i) := by
        rw [(hP t ht).1] at hy
        split at hy
        · rename_i h0
          rcases List.mem_cons.1 hy with rfl | hy
          · exact ⟨h0, _, .inl rfl, rfl⟩
          · exact ⟨h0, _, .inr rfl, List.mem_singleton.1 hy⟩
        · cases hy
      refine ⟨⟨fun t ht t' ht' hne y hy z hz => ?_, fun t ht => ?_⟩, ?_, fun t ht fp v hy => ?_, fun t ht _ _ _ hy => ?_, fun t ht _ _ hy => ?_, fun t ht _ _ hy => ?_⟩
      · obtain ⟨-, i, hi, rfl⟩ := each ht hy
        obtain ⟨-, j, hj, rfl⟩ := each ht' hz
        exact .inl (outw_disj h hρ (by omega) (by omega) (by omega))
      · refine List.pairwise_iff_forall_sublist.2 fun {y z} hs => ?_
        obtain ⟨-, i, hi, rfl⟩ := each ht (hs.subset (.head _))
        obtain ⟨-, j, hj, rfl⟩ := each ht (hs.subset (.tail _ (.head _)))
        trivial
      · rintro l ⟨t, ht, y, hy, hl⟩
        obtain ⟨h0, i, hi, rfl⟩ := each ht hy
        exact ⟨h0, hmem i (by omega) l hl⟩
      · obtain ⟨h0, i, hi, he⟩ := each ht hy
        cases he
        exact ⟨fun l hl => by rw [mem0_mine h (hmem i (by omega) l hl)]; trivial, fun _ _ l hl => hnd l (hmem i (by omega) l hl) r⟩
      all_goals obtain ⟨-, i, hi, he⟩ := each ht hy; cases he
    · intro es fin Ts' hP
      have each {t : Nat} (ht : t < 1024) {y : Eff} (hy : y ∈ es t) : r = 0 ∧ ∃ i, (i = t ∨ i = t + 1024) ∧ y = .put (outw k ρ i) (shortv (length k ρ) i) := by
        rw [(hP t ht).1] at hy
        split at hy
        · rename_i h0
          rcases List.mem_cons.1 hy with rfl | hy
          · exact ⟨h0, _, .inl rfl, rfl⟩
          · exact ⟨h0, _, .inr rfl, List.mem_singleton.1 hy⟩
        · cases hy
      have agree {t t' : Nat} (ht : t < 1024) (ht' : t' < 1024) {y z : Eff} (hy : y ∈ es t) (hz : z ∈ es t') : Agree y z := by
        obtain ⟨-, i, hi, rfl⟩ := each ht hy
        obtain ⟨-, j, hj, rfl⟩ := each ht' hz
        by_cases hij : i = j
        · subst hij; exact .inr ⟨rfl, rfl⟩
        · exact .inl (outw_disj h hρ (by omega) (by omega) hij)
      obtain ⟨M', g1, -, g2, -⟩ := settle (M := mem0 k d) (es := es) fin (fun t ht y hy => by obtain ⟨-, i, hi, rfl⟩ := each ht hy; exact outw_nodup h hρ (by omega))
        (fun t ht t' ht' _ y hy z hz => agree ht ht' hy hz) fun t ht => List.pairwise_of_forall_mem_list fun y hy z hz => agree ht ht hy hz
      refine ⟨M', g1, .inl ⟨.inl fun t ht => (hP t ht).2, fun t ht => (hP t ht).2, fun h0 i hi => ?_⟩⟩
      rcases Nat.lt_or_ge i 1024 with h1 | h1
      · exact g2 i h1 _ _ (by rw [(hP i h1).1, ite_eq_left h0]; exact .head _)
      · exact g2 (i - 1024) (by omega) _ _ (by rw [(hP _ (by omega)).1, ite_eq_left h0, shortLog, show i - 1024 + 1024 = i by omega]; exact .tail _ (.head _))
  · rintro r hr r' hr' hne l ⟨h1, -⟩ ⟨h2, -⟩; omega
  · intro Ms Ts' hF
    refine .inl ⟨rfl, fun r hr => (hF r hr).1, _, joined_ok _ Ms _, ?_⟩
    have has {i v : Nat} (hi : i < 2048) (hv : (Ms 0).Has (outw k ρ i) v) : (joined (fun r l => r = 0 ∧ Mine k ρ l) Ms).Has (outw k ρ i) v := fun j l hl =>
      joined_eq (fun r hr r' hr' hne l ⟨h1, _⟩ ⟨h2, _⟩ => hne (h2.trans h1.symm)) (r := 0) (by omega) ⟨rfl, hmem i hi l (List.mem_of_getElem? hl)⟩ (hv j l hl)
    have hs {i : Nat} (hi : i < 2048) : shortv (length k ρ) i = if i < len k ρ then i else 2 ^ 32 - 1 := by
      unfold shortv len toInt
      have := Nat.mod_eq_of_lt (mem0_length h hρ).2
      split_ifs <;> omega
    have hl : len k ρ ≤ 2048 := by
      have := Nat.mod_eq_of_lt (mem0_length h hρ).2
      unfold toInt at hlen; unfold len; split <;> split at hlen <;> omega
    have h0 := (hF 0 (by omega)).2 rfl
    refine ⟨⟨fun i => i, fun i hi => ?_, fun i hi => by omega, fun i _ j _ e => e, fun i hi p hp hn => ?_⟩, fun i hi h' => ?_⟩
    · have := h0 i (by omega); rw [hs (by omega), ite_eq_left (by omega)] at this; exact has (by omega) this
    · exact (hn p (by omega) rfl).elim
    · have := h0 i hi; rw [hs hi, ite_eq_right (by omega)] at this; exact has hi this
end
end Lachesis.TopK
#print axioms Lachesis.TopK.clu_short
