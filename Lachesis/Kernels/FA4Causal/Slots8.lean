import Kernels.FA4Causal.Slim

/-! # What a thread of warps 8 to 11 reckons from its number: its row's places in Tensor Memory, among the scales and in the staging of the output -/

namespace Lachesis.FA4Causal
open Front Flow

section
variable {w x a b c e o n R u i z s1 s2 s3 s4 s5 : Nat}

theorem row_lt (w : Nat) (hl : n < 32) : rowOf w n < 128 := by unfold rowOf; omega

/-! ## Before the tiles -/

theorem row8 (hx : 256 ≤ x ∧ x < 384) (e1 : a = AluOp.apply (.and 32) [x, 127]) : a = rowOf (x / 32) (x % 32) := by
  subst e1
  obtain ⟨h1, h2⟩ := hx; revert h1; revert h2; revert x; decide +kernel
theorem bar8 (hw : 8 ≤ w ∧ w < 12) (e1 : a = AluOp.apply (.and 32) [w, 3]) : AluOp.apply (.add 32) [a, 3] = (bar_ (w - 8)).val ∧ AluOp.apply (.add 32) [a, 7] = (bar_ (w - 8 + 4)).val := by
  subst e1
  exact (by decide +kernel : ∀ w < 12, 8 ≤ w → AluOp.apply (.add 32) [AluOp.apply (.and 32) [w, 3], 3] = (bar_ (w - 8)).val ∧ AluOp.apply (.add 32) [AluOp.apply (.and 32) [w, 3], 7] = (bar_ (w - 8 + 4)).val) w hw.2 hw.1
theorem slot8 (hx : 256 ≤ x ∧ x < 384) (e1 : s1 = AluOp.apply (.shl 32) [x, 2]) (e2 : s2 = AluOp.apply (.and 32) [s1, 508]) (e3 : o = AluOp.apply (.add 32) [adr 0, s2]) : o = adr (4 * rowOf (x / 32) (x % 32)) := by
  subst e1 e2 e3; unfold adr
  obtain ⟨h1, h2⟩ := hx; revert h1; revert h2; revert x; decide +kernel
theorem tmem8 (hx : 256 ≤ x ∧ x < 384) (h0 : a = rowOf (x / 32) (x % 32)) (e1 : s1 = AluOp.apply (.shr 32 false) [a, 5]) (e2 : s2 = AluOp.apply (.shl 32) [s1, 21]) (e3 : o = AluOp.apply (.or 32) [s2, 256]) : o = Act.tcAdr (x / 32) 256 := by
  rw [e3, e2, e1, h0]; clear e1 e2 e3 h0
  obtain ⟨h1, h2⟩ := hx; revert h1; revert h2; revert x; decide +kernel
/-- The row's bytes: 128 for each row. -/
theorem line8 (hx : 256 ≤ x ∧ x < 384) (h0 : a = rowOf (x / 32) (x % 32)) (e1 : s1 = AluOp.apply (.shr 32 false) [a, 5]) (e2 : s2 = AluOp.apply (.shl 32) [x, 7]) (e3 : s3 = AluOp.apply (.and 32) [s2, 3968]) (e4 : s4 = AluOp.apply (.shl 32) [s1, 12])
    (e5 : s5 = AluOp.apply (.or 32) [s4, s3]) (e6 : o = AluOp.apply (.add 32) [adr 0, s5]) : o = adr (128 * rowOf (x / 32) (x % 32)) := by
  rw [e6, e5, e4, e3, e2, e1, h0]; clear e1 e2 e3 e4 e5 e6 h0; unfold adr
  obtain ⟨h1, h2⟩ := hx; revert h1; revert h2; revert x; decide +kernel
/-- The row's first piece. -/
theorem first8 (hR : R < 128) (hu : u < 2) (h0 : a = adr (128 * R)) (e1 : s1 = AluOp.apply (.add 32) [a, 3072 + 32768 * u]) (e2 : s2 = AluOp.apply (.shr 32 false) [s1, 3]) (e3 : s3 = AluOp.apply (.and 32) [s2, 112]) (e4 : o = AluOp.apply (.xor 32) [s3, s1]) :
    o = adr (pieceAt u R 0) := by
  subst h0 e1 e2 e3 e4; unfold adr
  exact (by decide +kernel : ∀ u < 2, ∀ R < 128, AluOp.apply (.xor 32) [AluOp.apply (.and 32) [AluOp.apply (.shr 32 false) [AluOp.apply (.add 32) [1024 + 128 * R, 3072 + 32768 * u], 3], 112], AluOp.apply (.add 32) [1024 + 128 * R, 3072 + 32768 * u]] = 1024 + pieceAt u R 0) u hu R hR
theorem low8 (hx : 256 ≤ x ∧ x < 384) : AluOp.apply (.and 32) [x, 1] = rowOf (x / 32) (x % 32) % 2 ∧ AluOp.apply (.and 32) [x, 2] = 2 * (rowOf (x / 32) (x % 32) / 2 % 2) ∧ AluOp.apply (.and 32) [x, 4] = 4 * (rowOf (x / 32) (x % 32) / 4 % 2) :=
  (by decide +kernel : ∀ x < 384, 256 ≤ x → AluOp.apply (.and 32) [x, 1] = rowOf (x / 32) (x % 32) % 2 ∧ AluOp.apply (.and 32) [x, 2] = 2 * (rowOf (x / 32) (x % 32) / 2 % 2) ∧ AluOp.apply (.and 32) [x, 4] = 4 * (rowOf (x / 32) (x % 32) / 4 % 2)) x hx.2 hx.1
/-- The bytes from a piece to the next, to the second next and to the fourth next, as the bits of the row say. -/
def hop1 (x : Nat) : Nat := AluOp.apply .selp [4294967280, 16, AluOp.apply (.setp .ne 32 false) [AluOp.apply (.and 32) [x, 1], 0]]
def hop2 (x : Nat) : Nat := AluOp.apply .selp [32, 4294967264, AluOp.apply (.setp .eq 32 false) [AluOp.apply (.and 32) [x, 2], 0]]
def hop4 (x : Nat) : Nat := AluOp.apply .selp [64, 4294967232, AluOp.apply (.setp .eq 32 false) [AluOp.apply (.and 32) [x, 4], 0]]
theorem hop1_ (e1 : s1 = AluOp.apply (.and 32) [x, 1]) (e2 : s2 = AluOp.apply (.setp .ne 32 false) [s1, 0]) (e3 : s3 = AluOp.apply .selp [4294967280, 16, s2]) : s3 = hop1 x := by rw [e3, e2, e1]; rfl
theorem hop2_ (e1 : s1 = AluOp.apply (.and 32) [x, 2]) (e2 : s2 = AluOp.apply (.setp .eq 32 false) [s1, 0]) (e3 : s3 = AluOp.apply .selp [32, 4294967264, s2]) : s3 = hop2 x := by rw [e3, e2, e1]; rfl
theorem hop4_ (e1 : s1 = AluOp.apply (.and 32) [x, 4]) (e2 : s2 = AluOp.apply (.setp .eq 32 false) [s1, 0]) (e3 : s3 = AluOp.apply .selp [64, 4294967232, s2]) : s3 = hop4 x := by rw [e3, e2, e1]; rfl
/-- From a piece to the next, the second next and the fourth next: 16, 32 or 64 bytes on or back, as the row's bit says. -/
theorem on1 (hx : 256 ≤ x ∧ x < 384) (hu : u < 2) (hi : i ∈ [0, 2, 4, 6]) (h0 : a = adr (pieceAt u (rowOf (x / 32) (x % 32)) i))
    (e4 : o = AluOp.apply (.add 32) [a, hop1 x]) : o = adr (pieceAt u (rowOf (x / 32) (x % 32)) (i + 1)) := by
  unfold hop1 at e4; rw [(low8 hx).1] at e4
  have hR := row_lt (x / 32) (Nat.mod_lt x (by decide : 0 < 32))
  generalize rowOf (x / 32) (x % 32) = R at *
  subst h0 e4; unfold adr
  exact (by decide +kernel : ∀ u < 2, ∀ i ∈ [0, 2, 4, 6], ∀ R < 128, AluOp.apply (.add 32) [1024 + pieceAt u R i, AluOp.apply .selp [4294967280, 16, AluOp.apply (.setp .ne 32 false) [R % 2, 0]]] = 1024 + pieceAt u R (i + 1)) u hu i hi R hR
theorem on2 (hx : 256 ≤ x ∧ x < 384) (hu : u < 2) (hi : i ∈ [0, 1, 4, 5]) (h0 : a = adr (pieceAt u (rowOf (x / 32) (x % 32)) i))
    (e4 : o = AluOp.apply (.add 32) [a, hop2 x]) : o = adr (pieceAt u (rowOf (x / 32) (x % 32)) (i + 2)) := by
  unfold hop2 at e4; rw [(low8 hx).2.1] at e4
  have hR := row_lt (x / 32) (Nat.mod_lt x (by decide : 0 < 32))
  generalize rowOf (x / 32) (x % 32) = R at *
  subst h0 e4; unfold adr
  exact (by decide +kernel : ∀ u < 2, ∀ i ∈ [0, 1, 4, 5], ∀ R < 128, AluOp.apply (.add 32) [1024 + pieceAt u R i, AluOp.apply .selp [32, 4294967264, AluOp.apply (.setp .eq 32 false) [2 * (R / 2 % 2), 0]]] = 1024 + pieceAt u R (i + 2)) u hu i hi R hR
theorem on4 (hx : 256 ≤ x ∧ x < 384) (hu : u < 2) (hi : i ∈ [0, 1, 2, 3]) (h0 : a = adr (pieceAt u (rowOf (x / 32) (x % 32)) i))
    (e4 : o = AluOp.apply (.add 32) [a, hop4 x]) : o = adr (pieceAt u (rowOf (x / 32) (x % 32)) (i + 4)) := by
  unfold hop4 at e4; rw [(low8 hx).2.2] at e4
  have hR := row_lt (x / 32) (Nat.mod_lt x (by decide : 0 < 32))
  generalize rowOf (x / 32) (x % 32) = R at *
  subst h0 e4; unfold adr
  exact (by decide +kernel : ∀ u < 2, ∀ i ∈ [0, 1, 2, 3], ∀ R < 128, AluOp.apply (.add 32) [1024 + pieceAt u R i, AluOp.apply .selp [64, 4294967232, AluOp.apply (.setp .eq 32 false) [4 * (R / 4 % 2), 0]]] = 1024 + pieceAt u R (i + 4)) u hu i hi R hR
theorem cvt_row (hR : R < 128) (e1 : o = AluOp.apply (.cvt 64 32 false) [R]) : o = R := by subst e1; rw [a_cvt]; omega
theorem cvt_row' (hR : R < 128) (e1 : o = AluOp.apply (.cvt 32 64 false) [R]) : o = R := by subst e1; rw [a_cvt]; omega

/-! ## In a tile -/

theorem col8 (hw : w < 16) (h0 : a = Act.tcAdr w 256) (hn : n < 256) (e1 : o = AluOp.apply (.add 32) [a, n]) : o = Act.tcAdr w (256 + n) := by
  subst h0 e1; rw [a_add]; unfold Act.tcAdr; omega
theorem piece_ok (hu : u < 2) (hR : R < 128) (hi : i < 16) : pieceAt u R i + 16 ≤ 68608 ∧ pieceAt u R i % 16 = 0 := by
  have : (i % 8 ^^^ R % 8) < 2 ^ 3 := Nat.xor_lt_two_pow (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
  unfold pieceAt outAt_; omega
/-- Eight pieces on, the second 64 columns. -/
theorem piece_up (u R i : Nat) : pieceAt u R (i + 8) = pieceAt u R i + 16384 := by
  unfold pieceAt; rw [Nat.add_mod_right, show (i + 8) / 8 = i / 8 + 1 by omega]; omega
end

/-! ## The log-sum-exp's address -/

section
variable {k : KLaunch} {d : KDecoded} {q : Call} {L R : Nat}

/-- Where row `r` of the head `H` of sequence `B` has its number. -/
def lseW (q : Call) (B H r : Nat) : Nat := q.lse + 4 * ((B * q.heads + H) * q.queries + r)

theorem lse_fits (h : Setup k d q) {B H r : Nat} (hr : r < q.queries ∧ H < q.heads ∧ B < q.batches) : lseW q B H r < 2 ^ 64 := by
  obtain ⟨-, ⟨A, hA, h1, h2⟩, h4, -⟩ := h.host.outputs
  have le : 4 * ((B * q.heads + H) * q.queries + r) + 4 ≤ q.lseSize := by
    have e1 : (B + 1) * q.heads ≤ q.batches * q.heads := Nat.mul_le_mul_right _ hr.2.2
    have e2 : (B * q.heads + H + 1) * q.queries ≤ q.batches * q.heads * q.queries := Nat.mul_le_mul_right _ (by rw [Nat.add_one_mul] at e1; omega)
    rw [Nat.add_one_mul] at e2
    rw [show q.lseSize = 4 * (q.batches * q.heads * q.queries) by unfold Call.lseSize; ring]; omega
  have := h.admits.below A hA
  unfold lseW; omega

/-- As at lines 5750-5755 and 5765-5768. -/
theorem lse_ (h : Setup k d q) (hR : R < 128) (hB : q.tileB L < 2 ^ 31) {s1 s2 s3 s4 s5 s6 s7 s8 s9 o : Nat} (e1 : s1 = AluOp.apply (.cvt 64 32 true) [q.tileH L]) (e2 : s2 = AluOp.apply (.mulLo 64) [q.queries, s1]) (e3 : s3 = AluOp.apply (.cvt 64 32 true) [q.tileB L])
    (e4 : s4 = AluOp.apply (.madLo 64) [q.queries * q.heads, s3, s2]) (e5 : s5 = AluOp.apply (.shl 64) [s4, 2]) (e6 : s6 = AluOp.apply (.add 64) [q.lse, s5]) (h7 : s7 = q.row0 L) (e7 : s8 = AluOp.apply (.cvt 64 32 true) [s7])
    (e8 : s9 = AluOp.apply (.or 64) [s8, R]) {s10 : Nat} (e9 : s10 = AluOp.apply (.shl 64) [s9, 2]) (e10 : o = AluOp.apply (.add 64) [s6, s10]) : o = lseW q (q.tileB L) (q.tileH L) (q.row0 L + R) % 2 ^ 64 := by
  have small : ∀ {v : Nat}, v < 2 ^ 31 → AluOp.apply (.cvt 64 32 true) [v] = v := fun {v} hv => by
    change ofInt 64 (toInt 32 v) = v
    rw [toInt_small hv]; exact ofInt_nat (by omega)
  have hH : q.tileH L < 2 ^ 31 := lt_of_lt_of_le (tileH_lt h) (by have := pairs_small h; have := Nat.le_mul_of_pos_left q.heads h.host.sizes.1; unfold Call.pairs at *; omega)
  have hr := row0_lt (L := L) h
  have hq := h.host.words.1
  rw [small hH] at e1
  rw [small hB] at e3
  rw [h7, small (by omega)] at e7
  have or_ : AluOp.apply (.or 64) [q.row0 L, R] = q.row0 L + R := by
    change (q.row0 L ||| R) % 2 ^ 64 = _
    have : q.row0 L = 2 ^ 8 * (q.blocks - 1 - q.tileX L) := rfl
    rw [this, ← Nat.two_pow_add_eq_or_of_lt (by omega), ← this]; omega
  subst e1 e2 e3 e7 e8
  rw [or_] at e9
  subst e4 e5 e6 e9 e10
  have sh : ∀ v, AluOp.apply (.shl 64) [v, 2] = v * 4 % 2 ^ 64 := fun v => a_shl rfl
  rw [sh, sh, a_mul, a_mad, a_add, a_add]
  unfold lseW
  have e : q.queries * q.heads * q.tileB L + q.queries * q.tileH L = (q.tileB L * q.heads + q.tileH L) * q.queries := by ring
  have e' : (q.queries * q.heads * q.tileB L + q.queries * q.tileH L % 2 ^ 64) % 2 ^ 64 = (q.tileB L * q.heads + q.tileH L) * q.queries % 2 ^ 64 := by rw [← e, Nat.add_mod_mod]
  rw [e']
  generalize (q.tileB L * q.heads + q.tileH L) * q.queries = D
  omega
/-- The second row's is 512 bytes on. -/
theorem lse_on {B H r : Nat} : ofInt 64 ((lseW q B H r % 2 ^ 64 : Nat) + (512 : Int)) = lseW q B H (r + 128) % 2 ^ 64 := by
  unfold lseW ofInt; generalize (B * q.heads + H) * q.queries = D; omega

theorem keys_some (h : Setup k d q) : AluOp.apply (.setp .eq 32 false) [q.keys, 0] = 0 := by
  have := h.host.words.2.1
  have := h.host.sizes.2.2.2.1
  rw [a_eq]; exact ind_zero (by omega)
theorem tileB_small (h : Setup k d q) (hL : L < q.nblocks) : q.tileB L < 2 ^ 31 := by
  have h1 := tileB_lt h hL
  have h2 := pairs_small h
  have h3 := Nat.le_mul_of_pos_right q.batches h.host.sizes.2.1
  unfold Call.pairs at h2; omega

/-- Whether a row lies behind the last. -/
theorem out_ (h : Setup k d q) (hR : R < 128) {s1 s2 s3 o : Nat} (h1 : s1 = q.row0 L) (e1 : s2 = AluOp.apply (.sub 32) [q.queries, s1]) (h3 : s3 = R) (e2 : o = AluOp.apply (.setp .le 32 true) [s2, s3]) : o = ind (¬q.row0 L + R < q.queries) := by
  have hr := row0_lt (L := L) h
  have hq := h.host.words.1
  subst h1 h3 e1
  rw [a_sub_nat (by omega) (by omega)] at e2
  subst e2
  have := wd_le (a := ((q.queries - q.row0 L : Nat) : Int)) (b := (s3 : Nat)) (by constructor <;> omega) (by constructor <;> omega)
  rw [wd_nat (by omega), wd_nat (by omega)] at this
  rw [this]; congr 1; apply propext; omega
theorem out2_ (h : Setup k d q) (hR : R < 128) {s1 s2 s3 s4 o : Nat} (h1 : s1 = q.row0 L) (e1 : s2 = AluOp.apply (.sub 32) [q.queries, s1]) (e2 : s4 = AluOp.apply (.add 32) [s2, 4294967168]) (h3 : s3 = R) (e3 : o = AluOp.apply (.setp .le 32 true) [s4, s3]) :
    o = ind (¬q.row0 L + R + 128 < q.queries) := by
  have hr := row0_lt (L := L) h
  have hq := h.host.words.1
  subst h1 h3 e1
  rw [a_sub_nat (by omega) (by omega)] at e2
  have e4 : s4 = wd ((q.queries : Int) - q.row0 L - 128) := by
    rw [e2, a_add]; unfold wd ofInt; omega
  subst e4 e3
  have := wd_le (a := (q.queries : Int) - q.row0 L - 128) (b := (s3 : Nat)) (by constructor <;> omega) (by constructor <;> omega)
  rw [wd_nat (n := s3) (by omega)] at this
  rw [this]; congr 1; apply propext; omega
end
end Lachesis.FA4Causal
