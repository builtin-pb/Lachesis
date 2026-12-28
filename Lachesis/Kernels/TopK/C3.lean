import Kernels.TopK.C2

/-! # What the second phase does: zeros and copies -/

namespace Lachesis.TopK
open Front
variable {k : KLaunch} {d : KDecoded}

/-- A score's place among the staged ones: two bytes. -/
def hw (c o : Nat) : Fp := (List.range 2).map fun j => sr c (o + j)
theorem hw_mem {c o : Nat} {l : Loc} : l ∈ hw c o ↔ ∃ j < 2, l = sr c (o + j) := by
  unfold hw; simp only [List.mem_map, List.mem_range, eq_comm]
/-- What lies behind the rows' ends in the scores' buffer: a copy of whole vectors brings it too, whatever it is. -/
class Behind where
  byte : Nat → Nat
/-- What block `r` holds of the row at place `p`: a score, or what lies behind the last. -/
noncomputable def val [Behind] (k : KLaunch) (d : KDecoded) (ρ L p : Nat) : Nat :=
  if p < L then sco k d ρ p else Behind.byte (sbase k ρ + 2 * p) % 256 + 256 * (Behind.byte (sbase k ρ + 2 * p + 1) % 256)
theorem val_lt [Behind] {ρ L p : Nat} : val k d ρ L p < 65536 := by unfold val; split; exacts [sco_lt _ _ _ _, by omega]
theorem val_sco [Behind] {ρ L p : Nat} (hp : p < L) : val k d ρ L p = sco k d ρ p := by unfold val; rw [ite_eq_left hp]

/-- The copy of stage `i`: from the scores into shared memory. -/
def srcs (k : KLaunch) (ρ L r i : Nat) : Fp := (List.range (cpn L r i)).map fun j => gb k (sbase k ρ + 2 * (st L r + 16384 * i) + j)
/-- The log of stage `i`. -/
def lgS (k : KLaunch) (ρ c L r i : Nat) : List Eff := [.cpy (srcs k ρ L r i) (dsts c L r i) (mbp c i), .exp (mbp c i) (cpn L r i)]

section
variable (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k) {M : Mem} {rd : Nat → Loc → Prop} {Q : List Eff → Tree → Prop} {r q n : Nat} {es : List Eff}
include h hρ

set_option maxRecDepth 100000 in
theorem T1698_next {F L : Nat} (hr : r < 8) (hq : q < 1024) (hL : L = len k ρ) (hL2 : 16384 < L ∧ L ≤ 2 ^ 19) :
    (T1698 (t := tb h hρ r q) F L (L + 7) (vL L) L).next [] = .act (.st (.sp .local) 4 524304 [0, 0, 0, 0]) fun _ => .act (.st (.sp .shared) 4 (win k (tb h hρ r q) + (1280 + (528 + 4 * q))) [0]) fun _ => br (ind (¬q = 0))
      (.act (.st (.sp .shared) 4 (win k (tb h hρ r q) + (1280 + 128)) [0]) fun _ => .act (.st (.sp .shared) 4 (win k (tb h hρ r q) + (1280 + 256)) [0]) fun _ => tS h hρ r q F L)
      (T1804 (t := tb h hρ r q) F L (st L r) (ln L r) (sg L r)) := by
  have hw := win_r h hρ (q := q) hr
  have h19 : v2 k (tb h hρ r q) = q := th_val h hq
  obtain ⟨p1, p2⟩ := part_regs h hρ (r := r) (q := q) hr hL2
  have hn := ln_le (r := r) hL2.2
  have hp := (sg_pos hr hL2.1).1
  have h4 := sg_le (r := r) hL2.2
  have g1 : dis 64 (v11 k (tb h hρ r q)) 0 = 524304 := rfl
  have g2 : dis 32 (v1291 k (tb h hρ r q)) 528 = win k (tb h hρ r q) + (1280 + (528 + 4 * q)) := by
    rw [v1291, v1274, v50, v1090, v54, h19, a_shl, a_shl, a_add, show Nat.min (3 % 2 ^ 32) 32 = 3 from rfl, show Nat.min (2 % 2 ^ 32) 32 = 2 from rfl]
    rw [show AluOp.apply (.sub 32) [(win k (tb h hρ r q) + 1280 + q * 2 ^ 3 % 2 ^ 32) % 2 ^ 32, q * 2 ^ 2 % 2 ^ 32] = win k (tb h hρ r q) + 1280 + 4 * q from (sb_eq (by omega) (by omega)).trans (by omega)]
    exact (disp (j := 528) (by omega)).trans (by omega)
  have g3 : v52 k (tb h hρ r q) = ind (¬q = 0) := by rw [v52, h19, a_ne]; exact ind_iff (by omega)
  have g4 : AluOp.apply (.shr 32 false) [AluOp.apply (.add 32) [ln L r, 16383], 14] = sg L r := by
    rw [a_add, a_shr, show Nat.min (14 % 2 ^ 32) 32 = 14 from rfl, Nat.shiftRight_eq_div_pow]; unfold sg; omega
  have g5 : AluOp.apply (.setp .eq 32 false) [sg L r, 0] = 0 := by rw [a_eq, ind_eq]; omega
  have g6 : AluOp.apply (.setp .lt 32 false) [AluOp.apply (.add 32) [ln L r, 16383], 65536] = ind (ln L r + 16383 < 65536) := by rw [a_ltu, a_add]; exact ind_iff (by omega)
  rw [p1] at p2
  unfold T1698
  simp only [Tree.next, p1, p2, g1, g2, g3, g4, g5, g6, br_zero rfl]
  rfl

/-! ## Its loads, stores and copies -/

theorem Lw.half {a o v : Nat} {K : List Nat → Tree} (ha : a = win k (tb h hρ r q) + (1280 + o)) (h2 : o + 2 ≤ 156416) (h4 : o % 2 = 0)
    (hK : Lw (eb h hρ r) M rd q Q n (es ++ [.put (hw (blk h hρ r) o) (v % 2 ^ 16)]) (K [])) : Lw (eb h hρ r) M rd q Q (n + 1) es (.act (.st (.sp .shared) 2 a [v]) K) := by
  refine .st (h.elems_sr _ (o := o) ha (by simpa using h2) (by simp) (by simpa using h4) (by simp)) (List.pairwise_singleton _ _) ?_
  have : hw (blk h hρ r) o = (List.range 2).map fun j => sr (tb h hρ r q).1 (o + 0 * 2 + j) := rfl
  rw [this] at hK
  exact hK

theorem bytes_gl {p n q a : Nat} {t : Thread k} (hb : k.Buffer p n) (h1 : p ≤ a) (h2 : a + q ≤ p + n) (h3 : a % 16 = 0) (h4 : 0 < q) : (env k d t).bytes (.sp .global) 16 q a = some ((List.range q).map fun j => gb k (a + j)) := by
  have hg : ((env k d t).locate (.sp .global) 16 a).isSome = true := by
    rw [h.locate_gl]
    obtain ⟨A, hA, h5, h6⟩ := hb
    obtain ⟨l, hl⟩ := alloc_in (al := 16) hA (h5.trans h1) (by omega) h3
    rw [hl]; rfl
  simp only [Env.bytes, hg, guard, ↓reduceIte, Option.bind_eq_bind, Option.pure_def, Option.bind_some]
  refine mapM_some fun j hj => ?_
  have hj := List.mem_range.1 hj
  rw [h.locate_gl]
  exact h.gb_in hb (by omega) (by omega)

/-- A stage's bytes are at most 32 KiB, within the row's room. -/
theorem cpn_le {L i : Nat} (hr : r < 8) (hL : L = len k ρ) (hL2 : 16384 < L ∧ L ≤ 2 ^ 19) (hi : i < sg L r) : 0 < cpn L r i ∧ cpn L r i ≤ 32768 ∧ cpn L r i % 16 = 0 ∧ 2 * (st L r + 16384 * i) + cpn L r i ≤ 2 * stride k ∧ 2 * lm L r i ≤ cpn L r i ∧ cpn L r i ≤ 2 * lm L r i + 14 := by
  have h1 := ln_end hr hL2.1
  have h2 := (len_le h hρ).1
  have h3 := h.host.stride_.1
  have h4 : st L r % 8 = 0 := by unfold st; omega
  have hsg : sg L r = (ln L r + 16383) / 16384 := rfl
  have hlm : lm L r i = min (ln L r - 16384 * i) 16384 := rfl
  have hc : cpn L r i = 16 * ((lm L r i + 7) / 8) := rfl
  omega

/-- Where a scores' copy comes from is the input's. -/
theorem srcs_given {L i : Nat} (hr : r < 8) (hL : L = len k ρ) (hL2 : 16384 < L ∧ L ≤ 2 ^ 19) (hi : i < sg L r) : ∀ l ∈ srcs k ρ L r i, Given k l := fun l hl => by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hl
  have hj := List.mem_range.1 hj
  have := cpn_le h hρ hr hL hL2 hi
  exact ⟨_, .inr ⟨ρ, hρ, by unfold sbase; omega, by unfold sbase; omega⟩, rfl⟩

/-- One stage. -/
theorem Lw.stage {i L N : Nat} {X : Tree} (hr : r < 8) (hL : L = len k ρ) (hL2 : 16384 < L ∧ L ≤ 2 ^ 19) (hi : i < sg L r) (hN : sg L r ≤ N ∧ N ≤ 4) (hM : Mb0 k d (blk h hρ r) N M) (hrd : ∀ l, Given k l → rd q l)
    (hX : Lw (eb h hρ r) M rd q Q n (es ++ lgS k ρ (blk h hρ r) L r i) X) : Lw (eb h hρ r) M rd q Q (n + 2) es (stg h hρ r q L i X) := by
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := cpn_le h hρ hr hL hL2 hi
  have hs8 : TopK.st L r % 8 = 0 := by unfold TopK.st; omega
  have hgiv : ∀ l, Given k l → M l = mem0 k d l := fun l hl => hM.rest l fun i _ hl' => by
    obtain ⟨_, _, rfl⟩ := mbp_mem.1 hl'
    exact not_given h (ρ := ρ) (.inl ⟨_, _, _, rfl⟩) hl
  have hb := (h.row57 (tb h hρ r q)).2
  rw [show rw_ k (tb h hρ r q).1 = ρ from blk_row h hρ r] at hb
  have hmb := mbar_at h hρ (r := r) (q := q) (i := i) rfl (by omega)
  have hall : M.all (· = .mb (mbp (blk h hρ r) i) 1) (mbp (blk h hρ r) i) := fun l hl => hM.mb i (by omega) l hl
  have hbuf := (h.host.arrays .scores).2
  have hrow : (ρ + 1) * (2 * stride k) ≤ rows k * (2 * stride k) := Nat.mul_le_mul_right _ hρ
  rw [Nat.succ_mul] at hrow
  refine .copy (n := n + 1) (ls := srcs k ρ L r i) (ld := dsts (blk h hρ r) L r i) ?_ ?_ hmb (by omega) hall (fun l hl => ?_) (fun l hl => hrd l (srcs_given h hρ hr hL hL2 hi l hl)) (fun l hl => ?_) (.expect hmb hall (by omega) fun x => ?_)
  · exact bytes_gl h hρ hbuf (by unfold sbase; omega) (by unfold sbase; simp only [Arr.size]; omega) (by omega) c1
  · exact h.bytes_sr _ (o := 17024 + 32768 * i) rfl (by omega) rfl (by omega) (by omega)
  · have hg := srcs_given h hρ hr hL hL2 hi l hl
    rw [hgiv l hg]; exact mem0_plain h hg
  · obtain ⟨j, _, rfl⟩ := List.mem_map.1 hl
    rw [hM.rest _ fun i' hi' hl' => ?_]
    · exact mem0_shr h hρ ⟨_, _, _, rfl⟩
    · obtain ⟨_, _, e⟩ := mbp_mem.1 hl'
      have := sr_inj e; omega
  · simpa [lgS] using hX
end
end Lachesis.TopK
#print axioms Lachesis.TopK.Lw.stage
