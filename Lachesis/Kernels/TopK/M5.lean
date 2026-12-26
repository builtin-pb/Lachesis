import Kernels.TopK.M4
import Kernels.TopK.G3
import Kernels.TopK.Flt

/-! # A middle row's scatter -/

namespace Lachesis.TopK
open Front
variable {k : KLaunch} {d : KDecoded}

/-! ## One score's turn -/

abbrev leS (x y : Nat) : Nat := AluOp.apply (.setp .le 32 true) [x, y]
abbrev gtU (x y : Nat) : Nat := AluOp.apply (.setp .gt 32 false) [x, y]
abbrev neU (x y : Nat) : Nat := AluOp.apply (.setp .ne 32 false) [x, y]
abbrev leU (x y : Nat) : Nat := AluOp.apply (.setp .le 32 false) [x, y]

/-- The index `c` goes to place `g` of the output, if there is one. -/
def outS (b c g : Nat) (X : Tree) : Tree := br (gtU g 2047) (.act (.st (.sp .global) 4 (dis 64 (AluOp.apply (.add 64) [b, AluOp.apply (.mulWide 32 false) [g, 4]]) 0) [c]) fun _ => X) X
/-- A tied score is kept with its index. -/
def tieS (b c v x : Nat) (X : Tree) : Tree := br (gtU x 2047) (.act (.st (.sp .shared) 4 (dis 32 (AluOp.apply (.add 32) [b, AluOp.apply (.shl 32) [x, 3]]) 288) [c, v]) fun _ => X) X
/-- A score's turn: in a higher bin it is chosen, in the threshold's it is tied (`E`), in a lower one it is dropped. -/
def slotT (E : Nat → Tree → Tree) (b z L c bn thr : Nat) (X D : Tree) : Tree :=
  br (leS L c) (br (gtU bn thr) (br (neU bn thr) (.act (.atom (.alu (.add 32)) (z + 1408) 1) fun a => E (a.getD 0 0) X) X) (.act (.atom (.alu (.add 32)) (z + 1280) 1) fun a => outS b c (a.getD 0 0) X)) D

/-- The bin of score `p` of the row, by its place in the exact order. -/
noncomputable def bin12 (k : KLaunch) (d : KDecoded) (ρ p : Nat) : Nat := hkr (rk16 (sco k d ρ p)) / 16
theorem ek_lt_of_bin12 {ρ p q : Nat} (h : bin12 k d ρ p < bin12 k d ρ q) : ek (sco k d ρ p) < ek (sco k d ρ q) := by
  by_contra hn; have := hk_mono (sco_lt k d ρ q) (sco_lt k d ρ p) (Nat.le_of_not_lt hn); unfold bin12 at h; omega
/-- Below the last bin there is no NaN, and a bin's scores have one sign. -/
theorem bin12_num {ρ p : Nat} (h : bin12 k d ρ p < 4095) : Num (sco k d ρ p * 65536) ∧ (sco k d ρ p < 32768 ↔ 2048 ≤ bin12 k d ρ p) := by
  have h0 := sco_lt k d ρ p
  unfold bin12 at h ⊢
  generalize sco k d ρ p = x at *
  unfold hkr rk16 at *
  unfold Num
  split_ifs at h ⊢ <;> omega

/-- A score's bin follows its place in the exact order. -/
theorem Halves.bn {ρ L q i : Nat} {R : Nat → Nat} (h : Halves k d ρ L q R) (hi : i < 16) (hL : ix q i < L) : bn R i = bin12 k d ρ (ix q i) := by
  obtain ⟨v0, h0, v1, h1, e, g0, g1⟩ := h (i / 2) (by omega)
  have hk := key_lt (R (i / 2)); rw [e] at hk
  unfold TopK.bn bin12; rw [e]
  split
  · rw [← show ix q (2 * (i / 2)) = ix q i by unfold ix; omega] at hL ⊢; have := key_half h0 h1 0 (by decide); simp only [↓reduceIte, pow_zero, Nat.div_one] at this; rw [← g0 hL, ← this]; unfold lo; omega
  · rw [← show ix q (2 * (i / 2)) + 1 = ix q i by unfold ix; omega] at hL ⊢; have := key_half h0 h1 1 (by decide); simp only [one_ne_zero, ↓reduceIte, pow_one] at this; rw [← g1 hL, ← this]; unfold TopK.hi; omega

/-- What a thread does in its `i`-th score's turn, told the ticket `x`. -/
noncomputable def ev (k : KLaunch) (ρ c thr ab : Nat) (tie : Bool) (R : Nat → Nat) (q i x : Nat) : List Eff :=
  if thr < bn R i then .tick (wd c 0) (.alu (.add 32)) 1 x :: if x < 2048 then [.put (outw k ρ x) (ix q i)] else []
  else if bn R i = thr then .tick (wd c 128) (.alu (.add 32)) 1 x ::
    if tie then if x < 2048 then [.put (wd c (288 + 8 * x)) (ix q i), .put (wd c (288 + 8 * x + 4)) (sv R i)] else [] else if (x + ab) % 2 ^ 32 < 2048 then [.put (outw k ρ ((x + ab) % 2 ^ 32)) (ix q i)] else []
  else []

/-- The log after `m` scores. -/
def Sc (k : KLaunch) (ρ c L thr ab : Nat) (tie : Bool) (R : Nat → Nat) (q m : Nat) (es : List Eff) : Prop :=
  (∀ i < m, ix q i < L) ∧ ∃ x : Nat → Nat, (∀ i, x i < 2 ^ 32) ∧ es = (List.range m).flatMap fun i => ev k ρ c thr ab tie R q i (x i)
theorem Sc.step {ρ c L thr ab : Nat} {tie : Bool} {R : Nat → Nat} {q m x : Nat} {es : List Eff} (h : Sc k ρ c L thr ab tie R q m es) (hL : ix q m < L) (hx : x < 2 ^ 32) : Sc k ρ c L thr ab tie R q (m + 1) (es ++ ev k ρ c thr ab tie R q m x) := by
  obtain ⟨h1, x', h2, rfl⟩ := h
  refine ⟨fun i hi => ?_, fun i => if i < m then x' i else x, fun i => by beta_reduce; split; exacts [h2 i, hx], ?_⟩
  · by_cases he : i = m
    · rw [he]; exact hL
    · exact h1 i (by omega)
  · rw [List.range_succ, List.flatMap_append]
    congr 1
    · exact List.flatMap_congr fun i hi => by beta_reduce; rw [ite_eq_left (List.mem_range.1 hi)]
    · simp

section
variable (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k)
include h hρ

theorem out_adr {q g b : Nat} (hb : b = v41 k (th h (blk h hρ 0) q)) (hg : g < 2048) : dis 64 (AluOp.apply (.add 64) [b, AluOp.apply (.mulWide 32 false) [g, 4]]) 0 = Arr.output.addr k + 8192 * ρ + 4 * g := by
  have h2 := h.arr_lt .output; have h3 := (h.row33 (th h (blk h hρ 0) q)).2
  simp only [Arr.size] at h2
  rw [hb, s41 h, a_add64, a_mulWide]
  unfold obase
  rw [show rw_ k (th h (blk h hρ 0) q).1 = ρ from blk_row h hρ 0]
  norm_num
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), dis0 (by omega)]; omega

variable {M : Mem} {rd : Nat → Loc → Prop} {Q : List Eff → Tree → Prop} {q n : Nat} {es : List Eff}

theorem Lw.out {b c g : Nat} {X : Tree} (hb : b = v41 k (th h (blk h hρ 0) q)) (hc : c < 2 ^ 32) (hg : g < 2 ^ 32)
    (hX : Lw (fun q => env k d (th h (blk h hρ 0) q)) M rd q Q n (es ++ if g < 2048 then [.put (outw k ρ g) c] else []) X) :
    Lw (fun q => env k d (th h (blk h hρ 0) q)) M rd q Q (n + 1) es (outS b c g X) := by
  refine Lw.br' (fun hg' => ?_) fun hg' => ?_
  all_goals rw [gtU, a_gtu, Nat.mod_eq_of_lt hg, show 2047 % 2 ^ 32 = 2047 from rfl] at hg'
  · rw [ind_eq] at hg'
    rw [ite_eq_left (by omega)] at hX
    refine .st (n := n) (fps := [outw k ρ g]) ?_ (by simp) ?_
    · rw [out_adr h hρ hb (by omega)]; exact out_elems h _ hρ (by omega) rfl
    · change Lw _ _ _ _ _ _ (es ++ [.put (outw k ρ g) (c % 2 ^ (8 * 4))]) _
      rw [show (2 : Nat) ^ (8 * 4) = 2 ^ 32 from rfl, Nat.mod_eq_of_lt hc]; exact hX
  · rw [ind_ne] at hg'
    rw [ite_eq_right (by omega), List.append_nil] at hX
    exact hX.mono (by omega)

theorem tie_adr {q x b : Nat} (hb : b = win k (th h (blk h hρ 0) q) + 1280) (hx : x < 2048) : dis 32 (AluOp.apply (.add 32) [b, AluOp.apply (.shl 32) [x, 3]]) 288 = 1280 + (288 + 8 * x) := by
  rw [hb, win0 h _ (rk0 h hρ), a_shl, a_add, show Nat.min (3 % 2 ^ 32) 32 = 3 from rfl, show (0 + 1280 + x * 2 ^ 3 % 2 ^ 32) % 2 ^ 32 = 1280 + 8 * x by omega]
  exact (disp (j := 288) (by omega)).trans (by omega)

theorem Lw.tie {b c v x : Nat} {X : Tree} (hb : b = win k (th h (blk h hρ 0) q) + 1280) (hc : c < 2 ^ 32) (hv : v < 2 ^ 32) (hx : x < 2 ^ 32)
    (hX : Lw (fun q => env k d (th h (blk h hρ 0) q)) M rd q Q n (es ++ if x < 2048 then [.put (wd (blk h hρ 0) (288 + 8 * x)) c, .put (wd (blk h hρ 0) (288 + 8 * x + 4)) v] else []) X) :
    Lw (fun q => env k d (th h (blk h hρ 0) q)) M rd q Q (n + 1) es (tieS b c v x X) := by
  refine Lw.br' (fun hg' => ?_) fun hg' => ?_
  all_goals rw [gtU, a_gtu, Nat.mod_eq_of_lt hx, show 2047 % 2 ^ 32 = 2047 from rfl] at hg'
  · rw [ind_eq] at hg'
    rw [ite_eq_left (by omega)] at hX
    refine Lw.stS h hρ (n := n) (o := 288 + 8 * x) (tie_adr h hρ hb (by omega)) (by simp; omega) (by simp) (by simp <;> omega) ?_
    simpa only [List.length_cons, List.length_nil, show List.range (0 + 1 + 1) = [0, 1] from rfl, List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ, Nat.mul_zero, Nat.mul_one, Nat.add_zero, Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt hv] using hX
  · rw [ind_ne] at hg'
    rw [ite_eq_right (by omega), List.append_nil] at hX
    exact hX.mono (by omega)

/-- What becomes of a tied score. -/
def tied (tie : Bool) (b bt c v ab x : Nat) (X : Tree) : Tree := match tie with | true => tieS bt c v x X | false => outS b c (AluOp.apply (.add 32) [x, ab]) X

theorem Lw.slot {b bt z L c bn' v thr ab i : Nat} {tie : Bool} {R : Nat → Nat} {X D : Tree} (hq : q < 1024) (hi : i < 16) (hL : L ≤ 16384) (hb : b = v41 k (th h (blk h hρ 0) q)) (hbt : tie = true → bt = win k (th h (blk h hρ 0) q) + 1280) (hz : z = win k (th h (blk h hρ 0) q))
    (hc : c = ix q i) (hbn : bn' = bn R i) (hv : v = sv R i) (hthr : thr < 4096) (hab : ab ≤ 16384)
    (h0 : ∃ x < 2 ^ 32, Holds4 M (blk h hρ 0) 0 x) (h1 : ∃ x < 2 ^ 32, Holds4 M (blk h hρ 0) 128 x) (hes : Sc k ρ (blk h hρ 0) L thr ab tie R q i es)
    (hX : ∀ es, Sc k ρ (blk h hρ 0) L thr ab tie R q (i + 1) es → Lw (fun q => env k d (th h (blk h hρ 0) q)) M rd q Q n es X) (hD : L ≤ ix q i → Lw (fun q => env k d (th h (blk h hρ 0) q)) M rd q Q n es D) :
    Lw (fun q => env k d (th h (blk h hρ 0) q)) M rd q Q (n + 2) es (slotT (tied tie b bt c v ab) b z L c bn' thr X D) := by
  have hix : ix q i < 16384 := by unfold ix; omega
  have hz' : z = 0 := by rw [hz, win0 h _ (rk0 h hρ)]
  have hbl := bn_lt R i
  subst hc hbn hv hz'
  refine Lw.br' (fun hb1 => ?_) fun hb1 => ?_
  all_goals rw [leS, c_le (by omega) (by omega)] at hb1
  swap
  · exact (hD (ind_ne.1 hb1)).mono (by omega)
  have hlt : ix q i < L := by have := ind_eq.1 hb1; omega
  refine Lw.br' (fun hb2 => ?_) fun hb2 => ?_
  all_goals rw [gtU, a_gtu, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hb2
  · replace hb2 := ind_eq.1 hb2
    refine Lw.br' (fun hb3 => ?_) fun hb3 => ?_
    all_goals rw [neU, a_ne, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hb3
    · replace hb3 : bn R i = thr := not_not.1 (ind_eq.1 hb3)
      refine Lw.atomS h hρ (n := n + 1) (o := 128) (by omega) (by omega) (by omega) h1 fun x hx => ?_
      have hs := hes.step hlt hx
      unfold ev at hs
      rw [ite_eq_right hb2, ite_eq_left hb3] at hs
      unfold tied
      cases tie
      · simp only [Bool.false_eq_true, ↓reduceIte, List.getD_cons_zero] at hs ⊢
        refine Lw.out h hρ (n := n) hb (by omega) (by rw [a_add]; exact Nat.mod_lt _ (by decide)) (hX _ ?_)
        rw [a_add]
        simpa using hs
      · simp only [↓reduceIte, List.getD_cons_zero] at hs ⊢
        refine Lw.tie h hρ (n := n) (hbt rfl) (by omega) (by unfold sv; split; exacts [by rw [a_shl]; exact Nat.mod_lt _ (by decide), by rw [a_and]; exact Nat.mod_lt _ (by decide)]) hx (hX _ ?_)
        simpa using hs
    · replace hb3 := ind_ne.1 hb3
      have hs := hes.step hlt (x := 0) (by decide)
      unfold ev at hs
      rw [ite_eq_right hb2, ite_eq_right hb3, List.append_nil] at hs
      exact (hX _ hs).mono (by omega)
  · replace hb2 := ind_ne.1 hb2
    refine Lw.atomS h hρ (n := n + 1) (o := 0) (by omega) (by omega) (by omega) h0 fun x hx => Lw.out h hρ (n := n) hb (by omega) hx (hX _ ?_)
    have hs := hes.step hlt hx
    unfold ev at hs
    rw [ite_eq_left hb2] at hs
    simpa using hs
end
end Lachesis.TopK
