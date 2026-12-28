import Kernels.GemmListener.OpenLines

/-! # The opening

Written by `scripts/opening.py`. -/

namespace Lachesis.GemmListener
open Front Flow

section
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {a : Nat → Nat} {n m : Nat} {q : St} {F : List Entry}

theorem inits0_eq (k : KLaunch) (c : Nat) : inits0 k c = [(74, fullAt 0, 2 - rk k c % 2), (76, emptyAt 0, 2 + 2 * (rk k c % 2)), (78, fullAt 1, 2 - rk k c % 2), (80, emptyAt 1, 2 + 2 * (rk k c % 2)), (82, fullAt 2, 2 - rk k c % 2), (84, emptyAt 2, 2 + 2 * (rk k c % 2)), (86, fullAt 3, 2 - rk k c % 2), (88, emptyAt 3, 2 + 2 * (rk k c % 2)), (90, fullAt 4, 2 - rk k c % 2), (92, emptyAt 4, 2 + 2 * (rk k c % 2)), (94, fullAt 5, 2 - rk k c % 2), (96, emptyAt 5, 2 + 2 * (rk k c % 2)), (98, fullAt 6, 2 - rk k c % 2), (100, emptyAt 6, 2 + 2 * (rk k c % 2)), (102, fullAt 7, 2 - rk k c % 2), (104, emptyAt 7, 2 + 2 * (rk k c % 2))] := rfl

/-- The registers before the cluster's barrier; `x`: whether the thread is the loading warp's elected lane; `y`: whether it is its warp's. -/
abbrev oAt (k : KLaunch) (t : Thread k) (x y : Nat) : Regs :=
  [(2, (cx k t.1)), (3, (cx k t.1 % 2)), (4, (cy k t.1 % 2)), (5, 0), (6, (cy k t.1)), (7, 0), (8, k.grid.1), (9, k.grid.2.1), (10, 262144), (11, (field k 4 4)), (12, (field k 8 4)), (13, (field k 12 4)), (14, t.2.val), (16, (wp t)), (20, y), (23, (rk k t.1)), (24, ((rk k t.1) % 2)), (25, (mate (rk k t.1))), (27, (field k 1280 8)), (28, (field k 1288 1)), (30, (field k 1296 8)), (31, (field k 1304 1)), (52, x), (133, (ln t)), (193, (ind (wp t = 2)))]

/-- From the cluster's barrier on: the masks, by the rank, and the thread's own square. -/
theorem open_tail (h : Setup k d) {x y : Nat} (hx : x = if wp t = 2 ∧ ln t = el t then 1 else 0) (hy : y = ind (ln t = el t)) (cont : Go k d t a n 363 (m + 2) 2 q (regsOpen k t) F) :
    Go k d t a (n + 120) 252 m 0 q (oAt k t x y) (⟨0, 0, 252, m, .clu true, false⟩ :: ⟨0, 0, 362, m + 1, .clu false, false⟩ :: F) := by
  have hrk := h.rk_lt t.1
  have hpl := (h.place t.1.isLt).2.2.2
  have square {x8 x9 x11 x12 x13 x14 x20 x23 x24 x25 x27 x28 x30 x31 x52 x133 x196 x197 x198 x200 x201 : Nat} (hs : Keeps [(8, x8), (9, x9), (10, 262144), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (20, x20), (23, x23), (24, x24), (25, x25), (27, x27), (28, x28), (30, x30), (31, x31), (52, x52), (133, x133), (194, (cx k t.1)), (196, x196), (197, x197), (198, x198), (200, x200), (201, x201), (220, (across2 k t.1 (fun _ => 0) 0)), (221, 0), (222, 0), (224, (down2 k t.1 (fun _ => 0) 0)), (281, (field k 1968 4)), (299, (ind (¬wp t = 2)))] (regsOpen k t)) :=
    show Go k d t a (n + 40) 283 (m + 1) 1 q _ _ from
    dite (turned k) (fun ht => (open_k1 h ht (Go.sel hs cont)).mono (by omega)) (fun ht => (open_k0 h ht (Go.sel hs cont)).mono (by omega))
  subst hx hy
  obtain hr | hr | hr | hr : rk k t.1 = 0 ∨ rk k t.1 = 1 ∨ rk k t.1 = 2 ∨ rk k t.1 = 3 := by omega
  · obtain hw | hw | hw : wp t = 0 ∨ wp t ≠ 0 ∧ wp t ≠ 2 ∨ wp t = 2 := by omega
    · exact (open_j00 h hw hr (by omega) (by omega) (square (by simp [Keeps, regsOpen, hw, hr, List.lookup, mate, ind, M, N, K, Arr.addr]))).mono (by omega)
    · exact (open_j10 h hw hr (by omega) (by omega) (square (by simp [Keeps, regsOpen, hw, hr, List.lookup, mate, ind, M, N, K, Arr.addr]))).mono (by omega)
    · exact (open_j20 h hw hr (by omega) (by omega) (square (by simp [Keeps, regsOpen, hw, hr, List.lookup, mate, ind, M, N, K, Arr.addr]))).mono (by omega)
  · obtain hw | hw | hw : wp t = 0 ∨ wp t ≠ 0 ∧ wp t ≠ 2 ∨ wp t = 2 := by omega
    · exact (open_j01 h hw hr (by omega) (by omega) (square (by simp [Keeps, regsOpen, hw, hr, List.lookup, mate, ind, M, N, K, Arr.addr]))).mono (by omega)
    · exact (open_j11 h hw hr (by omega) (by omega) (square (by simp [Keeps, regsOpen, hw, hr, List.lookup, mate, ind, M, N, K, Arr.addr]))).mono (by omega)
    · exact (open_j21 h hw hr (by omega) (by omega) (square (by simp [Keeps, regsOpen, hw, hr, List.lookup, mate, ind, M, N, K, Arr.addr]))).mono (by omega)
  · obtain hw | hw | hw : wp t = 0 ∨ wp t ≠ 0 ∧ wp t ≠ 2 ∨ wp t = 2 := by omega
    · exact (open_j02 h hw hr (by omega) (by omega) (square (by simp [Keeps, regsOpen, hw, hr, List.lookup, mate, ind, M, N, K, Arr.addr]))).mono (by omega)
    · exact (open_j12 h hw hr (by omega) (by omega) (square (by simp [Keeps, regsOpen, hw, hr, List.lookup, mate, ind, M, N, K, Arr.addr]))).mono (by omega)
    · exact (open_j22 h hw hr (by omega) (by omega) (square (by simp [Keeps, regsOpen, hw, hr, List.lookup, mate, ind, M, N, K, Arr.addr]))).mono (by omega)
  · obtain hw | hw | hw : wp t = 0 ∨ wp t ≠ 0 ∧ wp t ≠ 2 ∨ wp t = 2 := by omega
    · exact (open_j03 h hw hr (by omega) (by omega) (square (by simp [Keeps, regsOpen, hw, hr, List.lookup, mate, ind, M, N, K, Arr.addr]))).mono (by omega)
    · exact (open_j13 h hw hr (by omega) (by omega) (square (by simp [Keeps, regsOpen, hw, hr, List.lookup, mate, ind, M, N, K, Arr.addr]))).mono (by omega)
    · exact (open_j23 h hw hr (by omega) (by omega) (square (by simp [Keeps, regsOpen, hw, hr, List.lookup, mate, ind, M, N, K, Arr.addr]))).mono (by omega)

theorem open_w01 (h : Setup k d) (hw : wp t = 0) (hl : ln t = el t) (cont : Go k d t a n 363 (m0 0) 2 { fl := decide (ln t = el t) } (regsOpen k t) F) :
    Go k d t a (n + 1000) 0 0 0 {} (regs0 k t) (opening k t.1 0 (ln t) (el t) ++ F) := by
  have e : opening k t.1 0 (ln t) (el t) = [⟨0, 0, 5, 0, .shfl, false⟩, ⟨0, 0, 9, 1, .elect, false⟩, ⟨0, 0, 48, 2, .shfl, false⟩, ⟨0, 0, 52, 3, .elect, false⟩, ⟨0, 0, 55, 4, .shfl, false⟩, ⟨0, 0, 63, 5, .elect, false⟩, ⟨0, 0, 74, 6, .init (fullAt 0) (2 - rk k t.1 % 2), true⟩, ⟨0, 0, 76, 6, .init (emptyAt 0) (2 + 2 * (rk k t.1 % 2)), true⟩, ⟨0, 0, 78, 6, .init (fullAt 1) (2 - rk k t.1 % 2), true⟩, ⟨0, 0, 80, 6, .init (emptyAt 1) (2 + 2 * (rk k t.1 % 2)), true⟩, ⟨0, 0, 82, 6, .init (fullAt 2) (2 - rk k t.1 % 2), true⟩, ⟨0, 0, 84, 6, .init (emptyAt 2) (2 + 2 * (rk k t.1 % 2)), true⟩, ⟨0, 0, 86, 6, .init (fullAt 3) (2 - rk k t.1 % 2), true⟩, ⟨0, 0, 88, 6, .init (emptyAt 3) (2 + 2 * (rk k t.1 % 2)), true⟩, ⟨0, 0, 90, 6, .init (fullAt 4) (2 - rk k t.1 % 2), true⟩, ⟨0, 0, 92, 6, .init (emptyAt 4) (2 + 2 * (rk k t.1 % 2)), true⟩, ⟨0, 0, 94, 6, .init (fullAt 5) (2 - rk k t.1 % 2), true⟩, ⟨0, 0, 96, 6, .init (emptyAt 5) (2 + 2 * (rk k t.1 % 2)), true⟩, ⟨0, 0, 98, 6, .init (fullAt 6) (2 - rk k t.1 % 2), true⟩, ⟨0, 0, 100, 6, .init (emptyAt 6) (2 + 2 * (rk k t.1 % 2)), true⟩, ⟨0, 0, 102, 6, .init (fullAt 7) (2 - rk k t.1 % 2), true⟩, ⟨0, 0, 104, 6, .init (emptyAt 7) (2 + 2 * (rk k t.1 % 2)), true⟩, ⟨0, 0, 105, 6, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 107, 6, .shfl, false⟩, ⟨0, 0, 111, 7, .elect, false⟩, ⟨0, 0, 114, 8, .shfl, false⟩, ⟨0, 0, 144, 9, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 145, 9, .shfl, false⟩, ⟨0, 0, 162, 10, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 164, 10, .shfl, false⟩, ⟨0, 0, 186, 11, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 188, 11, .shfl, false⟩, ⟨0, 0, 218, 12, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 220, 12, .shfl, false⟩, ⟨0, 0, 243, 13, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 249, 13, .init doneAt 32, false⟩, ⟨0, 0, 251, 13, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 252, 13, .clu true, false⟩, ⟨0, 0, 362, 14, .clu false, false⟩] := by
    simp only [opening, show (ln t = el t) = True by simp [hl], and_true, ite_true]
    rw [inits0_eq]; simp only [setUp, List.map_cons, List.map_nil]
    rfl
  rw [e]
  exact Go.mono (open_a10 h hl (by omega) (open_b10 h (by omega) (open_c11 h hw hl (open_d01 h (by omega) hl (open_e0 h (by omega) (open_f0 h (by omega) (open_g0 h (by omega) (open_h0 h (by omega) (open_i11 h hw (open_tail (m := m0 0 - 2) h (by simp [hw, hl]) (by simp [hl, ind]) cont)))))))))) (by omega)

theorem open_w00 (h : Setup k d) (hw : wp t = 0) (hl : ¬ln t = el t) (cont : Go k d t a n 363 (m0 0) 2 { fl := decide (ln t = el t) } (regsOpen k t) F) :
    Go k d t a (n + 1000) 0 0 0 {} (regs0 k t) (opening k t.1 0 (ln t) (el t) ++ F) := by
  have e : opening k t.1 0 (ln t) (el t) = [⟨0, 0, 5, 0, .shfl, false⟩, ⟨0, 0, 9, 1, .elect, false⟩, ⟨0, 0, 48, 2, .shfl, false⟩, ⟨0, 0, 52, 3, .elect, false⟩, ⟨0, 0, 55, 4, .shfl, false⟩, ⟨0, 0, 63, 5, .elect, false⟩, ⟨0, 0, 74, 6, .init (fullAt 0) (2 - rk k t.1 % 2), true⟩, ⟨0, 0, 76, 6, .init (emptyAt 0) (2 + 2 * (rk k t.1 % 2)), true⟩, ⟨0, 0, 78, 6, .init (fullAt 1) (2 - rk k t.1 % 2), true⟩, ⟨0, 0, 80, 6, .init (emptyAt 1) (2 + 2 * (rk k t.1 % 2)), true⟩, ⟨0, 0, 82, 6, .init (fullAt 2) (2 - rk k t.1 % 2), true⟩, ⟨0, 0, 84, 6, .init (emptyAt 2) (2 + 2 * (rk k t.1 % 2)), true⟩, ⟨0, 0, 86, 6, .init (fullAt 3) (2 - rk k t.1 % 2), true⟩, ⟨0, 0, 88, 6, .init (emptyAt 3) (2 + 2 * (rk k t.1 % 2)), true⟩, ⟨0, 0, 90, 6, .init (fullAt 4) (2 - rk k t.1 % 2), true⟩, ⟨0, 0, 92, 6, .init (emptyAt 4) (2 + 2 * (rk k t.1 % 2)), true⟩, ⟨0, 0, 94, 6, .init (fullAt 5) (2 - rk k t.1 % 2), true⟩, ⟨0, 0, 96, 6, .init (emptyAt 5) (2 + 2 * (rk k t.1 % 2)), true⟩, ⟨0, 0, 98, 6, .init (fullAt 6) (2 - rk k t.1 % 2), true⟩, ⟨0, 0, 100, 6, .init (emptyAt 6) (2 + 2 * (rk k t.1 % 2)), true⟩, ⟨0, 0, 102, 6, .init (fullAt 7) (2 - rk k t.1 % 2), true⟩, ⟨0, 0, 104, 6, .init (emptyAt 7) (2 + 2 * (rk k t.1 % 2)), true⟩, ⟨0, 0, 105, 6, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 107, 6, .shfl, false⟩, ⟨0, 0, 111, 7, .elect, false⟩, ⟨0, 0, 114, 8, .shfl, false⟩, ⟨0, 0, 144, 9, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 145, 9, .shfl, false⟩, ⟨0, 0, 162, 10, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 164, 10, .shfl, false⟩, ⟨0, 0, 186, 11, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 188, 11, .shfl, false⟩, ⟨0, 0, 218, 12, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 220, 12, .shfl, false⟩, ⟨0, 0, 243, 13, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 251, 13, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 252, 13, .clu true, false⟩, ⟨0, 0, 362, 14, .clu false, false⟩] := by
    simp only [opening, show (ln t = el t) = False by simp [hl], and_false, ite_false]
    rw [inits0_eq]; simp only [setUp, List.map_cons, List.map_nil]
    rfl
  rw [e]
  exact Go.mono (open_a0 h hl (open_b0 h (open_c10 h hw hl (open_d00 h (by omega) hl (open_e0 h (by omega) (open_f0 h (by omega) (open_g0 h (by omega) (open_h0 h (by omega) (open_i10 h hw (open_tail (m := m0 0 - 2) h (by simp [hw, hl]) (by simp [hl, ind]) cont)))))))))) (by omega)

theorem open_w11 (h : Setup k d) (hw : wp t = 1) (hl : ln t = el t) (cont : Go k d t a n 363 (m0 1) 2 { fl := decide (ln t = el t) } (regsOpen k t) F) :
    Go k d t a (n + 1000) 0 0 0 {} (regs0 k t) (opening k t.1 1 (ln t) (el t) ++ F) := by
  have e : opening k t.1 1 (ln t) (el t) = [⟨0, 0, 5, 0, .shfl, false⟩, ⟨0, 0, 9, 1, .elect, false⟩, ⟨0, 0, 48, 2, .shfl, false⟩, ⟨0, 0, 52, 3, .elect, false⟩, ⟨0, 0, 55, 4, .shfl, false⟩, ⟨0, 0, 105, 5, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 107, 5, .shfl, false⟩, ⟨0, 0, 111, 6, .elect, false⟩, ⟨0, 0, 114, 7, .shfl, false⟩, ⟨0, 0, 120, 8, .elect, false⟩, ⟨0, 0, 128, 9, .init 128 32, true⟩, ⟨0, 0, 131, 9, .init 160 128, true⟩, ⟨0, 0, 133, 9, .init 136 32, true⟩, ⟨0, 0, 135, 9, .init 168 128, true⟩, ⟨0, 0, 137, 9, .init 144 32, true⟩, ⟨0, 0, 139, 9, .init 176 128, true⟩, ⟨0, 0, 141, 9, .init 152 32, true⟩, ⟨0, 0, 143, 9, .init 184 128, true⟩, ⟨0, 0, 144, 9, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 145, 9, .shfl, false⟩, ⟨0, 0, 162, 10, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 164, 10, .shfl, false⟩, ⟨0, 0, 186, 11, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 188, 11, .shfl, false⟩, ⟨0, 0, 218, 12, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 220, 12, .shfl, false⟩, ⟨0, 0, 243, 13, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 251, 13, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 252, 13, .clu true, false⟩, ⟨0, 0, 362, 14, .clu false, false⟩] := by
    rfl
  rw [e]
  exact Go.mono (open_a11 h hl hw (open_b10 h (by omega) (open_c01 h (by omega) hl (open_d11 h hw hl (open_e0 h (by omega) (open_f0 h (by omega) (open_g0 h (by omega) (open_h0 h (by omega) (open_i01 h (by omega) (open_tail (m := m0 1 - 2) h (by simp [hw, hl]) (by simp [hl, ind]) cont)))))))))) (by omega)

theorem open_w10 (h : Setup k d) (hw : wp t = 1) (hl : ¬ln t = el t) (cont : Go k d t a n 363 (m0 1) 2 { fl := decide (ln t = el t) } (regsOpen k t) F) :
    Go k d t a (n + 1000) 0 0 0 {} (regs0 k t) (opening k t.1 1 (ln t) (el t) ++ F) := by
  have e : opening k t.1 1 (ln t) (el t) = [⟨0, 0, 5, 0, .shfl, false⟩, ⟨0, 0, 9, 1, .elect, false⟩, ⟨0, 0, 48, 2, .shfl, false⟩, ⟨0, 0, 52, 3, .elect, false⟩, ⟨0, 0, 55, 4, .shfl, false⟩, ⟨0, 0, 105, 5, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 107, 5, .shfl, false⟩, ⟨0, 0, 111, 6, .elect, false⟩, ⟨0, 0, 114, 7, .shfl, false⟩, ⟨0, 0, 120, 8, .elect, false⟩, ⟨0, 0, 128, 9, .init 128 32, true⟩, ⟨0, 0, 131, 9, .init 160 128, true⟩, ⟨0, 0, 133, 9, .init 136 32, true⟩, ⟨0, 0, 135, 9, .init 168 128, true⟩, ⟨0, 0, 137, 9, .init 144 32, true⟩, ⟨0, 0, 139, 9, .init 176 128, true⟩, ⟨0, 0, 141, 9, .init 152 32, true⟩, ⟨0, 0, 143, 9, .init 184 128, true⟩, ⟨0, 0, 144, 9, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 145, 9, .shfl, false⟩, ⟨0, 0, 162, 10, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 164, 10, .shfl, false⟩, ⟨0, 0, 186, 11, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 188, 11, .shfl, false⟩, ⟨0, 0, 218, 12, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 220, 12, .shfl, false⟩, ⟨0, 0, 243, 13, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 251, 13, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 252, 13, .clu true, false⟩, ⟨0, 0, 362, 14, .clu false, false⟩] := by
    rfl
  rw [e]
  exact Go.mono (open_a0 h hl (open_b0 h (open_c00 h (by omega) hl (open_d10 h hw hl (open_e0 h (by omega) (open_f0 h (by omega) (open_g0 h (by omega) (open_h0 h (by omega) (open_i00 h (by omega) (open_tail (m := m0 1 - 2) h (by simp [hw, hl]) (by simp [hl, ind]) cont)))))))))) (by omega)

theorem open_w21 (h : Setup k d) (hw : wp t = 2) (hl : ln t = el t) (cont : Go k d t a n 363 (m0 2) 2 { fl := decide (ln t = el t) } (regsOpen k t) F) :
    Go k d t a (n + 1000) 0 0 0 {} (regs0 k t) (opening k t.1 2 (ln t) (el t) ++ F) := by
  have e : opening k t.1 2 (ln t) (el t) = [⟨0, 0, 5, 0, .shfl, false⟩, ⟨0, 0, 9, 1, .elect, false⟩, ⟨0, 0, 48, 2, .shfl, false⟩, ⟨0, 0, 52, 3, .elect, false⟩, ⟨0, 0, 55, 4, .shfl, false⟩, ⟨0, 0, 105, 5, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 107, 5, .shfl, false⟩, ⟨0, 0, 111, 6, .elect, false⟩, ⟨0, 0, 114, 7, .shfl, false⟩, ⟨0, 0, 144, 8, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 145, 8, .shfl, false⟩, ⟨0, 0, 162, 9, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 164, 9, .shfl, false⟩, ⟨0, 0, 186, 10, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 188, 10, .shfl, false⟩, ⟨0, 0, 218, 11, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 220, 11, .shfl, false⟩, ⟨0, 0, 243, 12, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 251, 12, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 252, 12, .clu true, false⟩, ⟨0, 0, 362, 13, .clu false, false⟩] := by
    rfl
  rw [e]
  exact Go.mono (open_a10 h hl (by omega) (open_b10 h (by omega) (open_c01 h (by omega) hl (open_d01 h (by omega) hl (open_e0 h (by omega) (open_f0 h (by omega) (open_g0 h (by omega) (open_h0 h (by omega) (open_i01 h (by omega) (open_tail (m := m0 2 - 2) h (by simp [hw, hl, ind]) (by simp [hl, ind]) cont)))))))))) (by omega)

theorem open_w20 (h : Setup k d) (hw : wp t = 2) (hl : ¬ln t = el t) (cont : Go k d t a n 363 (m0 2) 2 { fl := decide (ln t = el t) } (regsOpen k t) F) :
    Go k d t a (n + 1000) 0 0 0 {} (regs0 k t) (opening k t.1 2 (ln t) (el t) ++ F) := by
  have e : opening k t.1 2 (ln t) (el t) = [⟨0, 0, 5, 0, .shfl, false⟩, ⟨0, 0, 9, 1, .elect, false⟩, ⟨0, 0, 48, 2, .shfl, false⟩, ⟨0, 0, 52, 3, .elect, false⟩, ⟨0, 0, 55, 4, .shfl, false⟩, ⟨0, 0, 105, 5, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 107, 5, .shfl, false⟩, ⟨0, 0, 111, 6, .elect, false⟩, ⟨0, 0, 114, 7, .shfl, false⟩, ⟨0, 0, 144, 8, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 145, 8, .shfl, false⟩, ⟨0, 0, 162, 9, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 164, 9, .shfl, false⟩, ⟨0, 0, 186, 10, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 188, 10, .shfl, false⟩, ⟨0, 0, 218, 11, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 220, 11, .shfl, false⟩, ⟨0, 0, 243, 12, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 251, 12, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 252, 12, .clu true, false⟩, ⟨0, 0, 362, 13, .clu false, false⟩] := by
    rfl
  rw [e]
  exact Go.mono (open_a0 h hl (open_b0 h (open_c00 h (by omega) hl (open_d00 h (by omega) hl (open_e0 h (by omega) (open_f0 h (by omega) (open_g0 h (by omega) (open_h0 h (by omega) (open_i00 h (by omega) (open_tail (m := m0 2 - 2) h (by simp [hw, hl, ind]) (by simp [hl, ind]) cont)))))))))) (by omega)

theorem open_w31 (h : Setup k d) (hw : wp t = 3) (hl : ln t = el t) (cont : Go k d t a n 363 (m0 3) 2 { fl := decide (ln t = el t) } (regsOpen k t) F) :
    Go k d t a (n + 1000) 0 0 0 {} (regs0 k t) (opening k t.1 3 (ln t) (el t) ++ F) := by
  have e : opening k t.1 3 (ln t) (el t) = [⟨0, 0, 5, 0, .shfl, false⟩, ⟨0, 0, 9, 1, .elect, false⟩, ⟨0, 0, 48, 2, .shfl, false⟩, ⟨0, 0, 52, 3, .elect, false⟩, ⟨0, 0, 55, 4, .shfl, false⟩, ⟨0, 0, 105, 5, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 107, 5, .shfl, false⟩, ⟨0, 0, 111, 6, .elect, false⟩, ⟨0, 0, 114, 7, .shfl, false⟩, ⟨0, 0, 144, 8, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 145, 8, .shfl, false⟩, ⟨0, 0, 151, 9, .elect, false⟩, ⟨0, 0, 159, 10, .init 192 32, true⟩, ⟨0, 0, 161, 10, .init 200 32, true⟩, ⟨0, 0, 162, 10, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 164, 10, .shfl, false⟩, ⟨0, 0, 186, 11, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 188, 11, .shfl, false⟩, ⟨0, 0, 218, 12, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 220, 12, .shfl, false⟩, ⟨0, 0, 226, 13, .elect, false⟩, ⟨0, 0, 234, 14, .init (goAt 0) 32, true⟩, ⟨0, 0, 236, 14, .init (askedAt 0) 32, true⟩, ⟨0, 0, 238, 14, .init (goAt 1) 32, true⟩, ⟨0, 0, 240, 14, .init (askedAt 1) 32, true⟩, ⟨0, 0, 243, 14, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 251, 14, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 252, 14, .clu true, false⟩, ⟨0, 0, 362, 15, .clu false, false⟩] := by
    rfl
  rw [e]
  exact Go.mono (open_a10 h hl (by omega) (open_b11 h hw (open_c01 h (by omega) hl (open_d01 h (by omega) hl (open_e11 h hw hl (open_f0 h (by omega) (open_g0 h (by omega) (open_h11 h hw hl (open_i01 h (by omega) (open_tail (m := m0 3 - 2) h (by simp [hw, hl]) (by simp [hl, ind]) cont)))))))))) (by omega)

theorem open_w30 (h : Setup k d) (hw : wp t = 3) (hl : ¬ln t = el t) (cont : Go k d t a n 363 (m0 3) 2 { fl := decide (ln t = el t) } (regsOpen k t) F) :
    Go k d t a (n + 1000) 0 0 0 {} (regs0 k t) (opening k t.1 3 (ln t) (el t) ++ F) := by
  have e : opening k t.1 3 (ln t) (el t) = [⟨0, 0, 5, 0, .shfl, false⟩, ⟨0, 0, 9, 1, .elect, false⟩, ⟨0, 0, 48, 2, .shfl, false⟩, ⟨0, 0, 52, 3, .elect, false⟩, ⟨0, 0, 55, 4, .shfl, false⟩, ⟨0, 0, 105, 5, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 107, 5, .shfl, false⟩, ⟨0, 0, 111, 6, .elect, false⟩, ⟨0, 0, 114, 7, .shfl, false⟩, ⟨0, 0, 144, 8, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 145, 8, .shfl, false⟩, ⟨0, 0, 151, 9, .elect, false⟩, ⟨0, 0, 159, 10, .init 192 32, true⟩, ⟨0, 0, 161, 10, .init 200 32, true⟩, ⟨0, 0, 162, 10, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 164, 10, .shfl, false⟩, ⟨0, 0, 186, 11, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 188, 11, .shfl, false⟩, ⟨0, 0, 218, 12, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 220, 12, .shfl, false⟩, ⟨0, 0, 226, 13, .elect, false⟩, ⟨0, 0, 234, 14, .init (goAt 0) 32, true⟩, ⟨0, 0, 236, 14, .init (askedAt 0) 32, true⟩, ⟨0, 0, 238, 14, .init (goAt 1) 32, true⟩, ⟨0, 0, 240, 14, .init (askedAt 1) 32, true⟩, ⟨0, 0, 243, 14, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 251, 14, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 252, 14, .clu true, false⟩, ⟨0, 0, 362, 15, .clu false, false⟩] := by
    rfl
  rw [e]
  exact Go.mono (open_a0 h hl (open_b0 h (open_c00 h (by omega) hl (open_d00 h (by omega) hl (open_e10 h hw hl (open_f0 h (by omega) (open_g0 h (by omega) (open_h10 h hw hl (open_i00 h (by omega) (open_tail (m := m0 3 - 2) h (by simp [hw, hl]) (by simp [hl, ind]) cont)))))))))) (by omega)

theorem open_w41 (h : Setup k d) (hw : wp t = 4) (hl : ln t = el t) (cont : Go k d t a n 363 (m0 4) 2 { fl := decide (ln t = el t) } (regsOpen k t) F) :
    Go k d t a (n + 1000) 0 0 0 {} (regs0 k t) (opening k t.1 4 (ln t) (el t) ++ F) := by
  have e : opening k t.1 4 (ln t) (el t) = [⟨0, 0, 5, 0, .shfl, false⟩, ⟨0, 0, 9, 1, .elect, false⟩, ⟨0, 0, 48, 2, .shfl, false⟩, ⟨0, 0, 52, 3, .elect, false⟩, ⟨0, 0, 55, 4, .shfl, false⟩, ⟨0, 0, 105, 5, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 107, 5, .shfl, false⟩, ⟨0, 0, 111, 6, .elect, false⟩, ⟨0, 0, 114, 7, .shfl, false⟩, ⟨0, 0, 144, 8, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 145, 8, .shfl, false⟩, ⟨0, 0, 162, 9, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 164, 9, .shfl, false⟩, ⟨0, 0, 170, 10, .elect, false⟩, ⟨0, 0, 178, 11, .init (ansAt 0) 1, true⟩, ⟨0, 0, 181, 11, .init (backAt 0) 802, true⟩, ⟨0, 0, 183, 11, .init (ansAt 1) 1, true⟩, ⟨0, 0, 185, 11, .init (backAt 1) 802, true⟩, ⟨0, 0, 186, 11, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 188, 11, .shfl, false⟩, ⟨0, 0, 218, 12, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 220, 12, .shfl, false⟩, ⟨0, 0, 243, 13, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 251, 13, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 252, 13, .clu true, false⟩, ⟨0, 0, 362, 14, .clu false, false⟩] := by
    rfl
  rw [e]
  exact Go.mono (open_a10 h hl (by omega) (open_b10 h (by omega) (open_c01 h (by omega) hl (open_d01 h (by omega) hl (open_e0 h (by omega) (open_f11 h hw hl (open_g0 h (by omega) (open_h0 h (by omega) (open_i01 h (by omega) (open_tail (m := m0 4 - 2) h (by simp [hw, hl]) (by simp [hl, ind]) cont)))))))))) (by omega)

theorem open_w40 (h : Setup k d) (hw : wp t = 4) (hl : ¬ln t = el t) (cont : Go k d t a n 363 (m0 4) 2 { fl := decide (ln t = el t) } (regsOpen k t) F) :
    Go k d t a (n + 1000) 0 0 0 {} (regs0 k t) (opening k t.1 4 (ln t) (el t) ++ F) := by
  have e : opening k t.1 4 (ln t) (el t) = [⟨0, 0, 5, 0, .shfl, false⟩, ⟨0, 0, 9, 1, .elect, false⟩, ⟨0, 0, 48, 2, .shfl, false⟩, ⟨0, 0, 52, 3, .elect, false⟩, ⟨0, 0, 55, 4, .shfl, false⟩, ⟨0, 0, 105, 5, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 107, 5, .shfl, false⟩, ⟨0, 0, 111, 6, .elect, false⟩, ⟨0, 0, 114, 7, .shfl, false⟩, ⟨0, 0, 144, 8, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 145, 8, .shfl, false⟩, ⟨0, 0, 162, 9, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 164, 9, .shfl, false⟩, ⟨0, 0, 170, 10, .elect, false⟩, ⟨0, 0, 178, 11, .init (ansAt 0) 1, true⟩, ⟨0, 0, 181, 11, .init (backAt 0) 802, true⟩, ⟨0, 0, 183, 11, .init (ansAt 1) 1, true⟩, ⟨0, 0, 185, 11, .init (backAt 1) 802, true⟩, ⟨0, 0, 186, 11, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 188, 11, .shfl, false⟩, ⟨0, 0, 218, 12, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 220, 12, .shfl, false⟩, ⟨0, 0, 243, 13, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 251, 13, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 252, 13, .clu true, false⟩, ⟨0, 0, 362, 14, .clu false, false⟩] := by
    rfl
  rw [e]
  exact Go.mono (open_a0 h hl (open_b0 h (open_c00 h (by omega) hl (open_d00 h (by omega) hl (open_e0 h (by omega) (open_f10 h hw hl (open_g0 h (by omega) (open_h0 h (by omega) (open_i00 h (by omega) (open_tail (m := m0 4 - 2) h (by simp [hw, hl]) (by simp [hl, ind]) cont)))))))))) (by omega)

theorem open_w51 (h : Setup k d) (hw : wp t = 5) (hl : ln t = el t) (cont : Go k d t a n 363 (m0 5) 2 { fl := decide (ln t = el t) } (regsOpen k t) F) :
    Go k d t a (n + 1000) 0 0 0 {} (regs0 k t) (opening k t.1 5 (ln t) (el t) ++ F) := by
  have e : opening k t.1 5 (ln t) (el t) = [⟨0, 0, 5, 0, .shfl, false⟩, ⟨0, 0, 9, 1, .elect, false⟩, ⟨0, 0, 48, 2, .shfl, false⟩, ⟨0, 0, 52, 3, .elect, false⟩, ⟨0, 0, 55, 4, .shfl, false⟩, ⟨0, 0, 105, 5, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 107, 5, .shfl, false⟩, ⟨0, 0, 111, 6, .elect, false⟩, ⟨0, 0, 114, 7, .shfl, false⟩, ⟨0, 0, 144, 8, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 145, 8, .shfl, false⟩, ⟨0, 0, 162, 9, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 164, 9, .shfl, false⟩, ⟨0, 0, 186, 10, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 188, 10, .shfl, false⟩, ⟨0, 0, 194, 11, .elect, false⟩, ⟨0, 0, 202, 12, .init (tfullAt 0) 1, true⟩, ⟨0, 0, 205, 12, .init (temptyAt 0) 256, true⟩, ⟨0, 0, 207, 12, .init (tfullAt 1) 1, true⟩, ⟨0, 0, 209, 12, .init (temptyAt 1) 256, true⟩, ⟨0, 0, 211, 12, .init (tfullAt 2) 1, true⟩, ⟨0, 0, 213, 12, .init (temptyAt 2) 256, true⟩, ⟨0, 0, 215, 12, .init (tfullAt 3) 1, true⟩, ⟨0, 0, 217, 12, .init (temptyAt 3) 256, true⟩, ⟨0, 0, 218, 12, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 220, 12, .shfl, false⟩, ⟨0, 0, 243, 13, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 251, 13, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 252, 13, .clu true, false⟩, ⟨0, 0, 362, 14, .clu false, false⟩] := by
    rfl
  rw [e]
  exact Go.mono (open_a10 h hl (by omega) (open_b10 h (by omega) (open_c01 h (by omega) hl (open_d01 h (by omega) hl (open_e0 h (by omega) (open_f0 h (by omega) (open_g11 h hw hl (open_h0 h (by omega) (open_i01 h (by omega) (open_tail (m := m0 5 - 2) h (by simp [hw, hl]) (by simp [hl, ind]) cont)))))))))) (by omega)

theorem open_w50 (h : Setup k d) (hw : wp t = 5) (hl : ¬ln t = el t) (cont : Go k d t a n 363 (m0 5) 2 { fl := decide (ln t = el t) } (regsOpen k t) F) :
    Go k d t a (n + 1000) 0 0 0 {} (regs0 k t) (opening k t.1 5 (ln t) (el t) ++ F) := by
  have e : opening k t.1 5 (ln t) (el t) = [⟨0, 0, 5, 0, .shfl, false⟩, ⟨0, 0, 9, 1, .elect, false⟩, ⟨0, 0, 48, 2, .shfl, false⟩, ⟨0, 0, 52, 3, .elect, false⟩, ⟨0, 0, 55, 4, .shfl, false⟩, ⟨0, 0, 105, 5, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 107, 5, .shfl, false⟩, ⟨0, 0, 111, 6, .elect, false⟩, ⟨0, 0, 114, 7, .shfl, false⟩, ⟨0, 0, 144, 8, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 145, 8, .shfl, false⟩, ⟨0, 0, 162, 9, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 164, 9, .shfl, false⟩, ⟨0, 0, 186, 10, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 188, 10, .shfl, false⟩, ⟨0, 0, 194, 11, .elect, false⟩, ⟨0, 0, 202, 12, .init (tfullAt 0) 1, true⟩, ⟨0, 0, 205, 12, .init (temptyAt 0) 256, true⟩, ⟨0, 0, 207, 12, .init (tfullAt 1) 1, true⟩, ⟨0, 0, 209, 12, .init (temptyAt 1) 256, true⟩, ⟨0, 0, 211, 12, .init (tfullAt 2) 1, true⟩, ⟨0, 0, 213, 12, .init (temptyAt 2) 256, true⟩, ⟨0, 0, 215, 12, .init (tfullAt 3) 1, true⟩, ⟨0, 0, 217, 12, .init (temptyAt 3) 256, true⟩, ⟨0, 0, 218, 12, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 220, 12, .shfl, false⟩, ⟨0, 0, 243, 13, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 251, 13, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 252, 13, .clu true, false⟩, ⟨0, 0, 362, 14, .clu false, false⟩] := by
    rfl
  rw [e]
  exact Go.mono (open_a0 h hl (open_b0 h (open_c00 h (by omega) hl (open_d00 h (by omega) hl (open_e0 h (by omega) (open_f0 h (by omega) (open_g10 h hw hl (open_h0 h (by omega) (open_i00 h (by omega) (open_tail (m := m0 5 - 2) h (by simp [hw, hl]) (by simp [hl, ind]) cont)))))))))) (by omega)

theorem open_w61 (h : Setup k d) (hw : wp t = 6) (hl : ln t = el t) (cont : Go k d t a n 363 (m0 6) 2 { fl := decide (ln t = el t) } (regsOpen k t) F) :
    Go k d t a (n + 1000) 0 0 0 {} (regs0 k t) (opening k t.1 6 (ln t) (el t) ++ F) := by
  have e : opening k t.1 6 (ln t) (el t) = [⟨0, 0, 5, 0, .shfl, false⟩, ⟨0, 0, 9, 1, .elect, false⟩, ⟨0, 0, 48, 2, .shfl, false⟩, ⟨0, 0, 52, 3, .elect, false⟩, ⟨0, 0, 55, 4, .shfl, false⟩, ⟨0, 0, 105, 5, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 107, 5, .shfl, false⟩, ⟨0, 0, 111, 6, .elect, false⟩, ⟨0, 0, 114, 7, .shfl, false⟩, ⟨0, 0, 144, 8, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 145, 8, .shfl, false⟩, ⟨0, 0, 162, 9, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 164, 9, .shfl, false⟩, ⟨0, 0, 186, 10, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 188, 10, .shfl, false⟩, ⟨0, 0, 218, 11, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 220, 11, .shfl, false⟩, ⟨0, 0, 243, 12, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 251, 12, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 252, 12, .clu true, false⟩, ⟨0, 0, 362, 13, .clu false, false⟩] := by
    rfl
  rw [e]
  exact Go.mono (open_a10 h hl (by omega) (open_b10 h (by omega) (open_c01 h (by omega) hl (open_d01 h (by omega) hl (open_e0 h (by omega) (open_f0 h (by omega) (open_g0 h (by omega) (open_h0 h (by omega) (open_i01 h (by omega) (open_tail (m := m0 6 - 2) h (by simp [hw, hl]) (by simp [hl, ind]) cont)))))))))) (by omega)

theorem open_w60 (h : Setup k d) (hw : wp t = 6) (hl : ¬ln t = el t) (cont : Go k d t a n 363 (m0 6) 2 { fl := decide (ln t = el t) } (regsOpen k t) F) :
    Go k d t a (n + 1000) 0 0 0 {} (regs0 k t) (opening k t.1 6 (ln t) (el t) ++ F) := by
  have e : opening k t.1 6 (ln t) (el t) = [⟨0, 0, 5, 0, .shfl, false⟩, ⟨0, 0, 9, 1, .elect, false⟩, ⟨0, 0, 48, 2, .shfl, false⟩, ⟨0, 0, 52, 3, .elect, false⟩, ⟨0, 0, 55, 4, .shfl, false⟩, ⟨0, 0, 105, 5, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 107, 5, .shfl, false⟩, ⟨0, 0, 111, 6, .elect, false⟩, ⟨0, 0, 114, 7, .shfl, false⟩, ⟨0, 0, 144, 8, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 145, 8, .shfl, false⟩, ⟨0, 0, 162, 9, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 164, 9, .shfl, false⟩, ⟨0, 0, 186, 10, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 188, 10, .shfl, false⟩, ⟨0, 0, 218, 11, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 220, 11, .shfl, false⟩, ⟨0, 0, 243, 12, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 251, 12, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 252, 12, .clu true, false⟩, ⟨0, 0, 362, 13, .clu false, false⟩] := by
    rfl
  rw [e]
  exact Go.mono (open_a0 h hl (open_b0 h (open_c00 h (by omega) hl (open_d00 h (by omega) hl (open_e0 h (by omega) (open_f0 h (by omega) (open_g0 h (by omega) (open_h0 h (by omega) (open_i00 h (by omega) (open_tail (m := m0 6 - 2) h (by simp [hw, hl]) (by simp [hl, ind]) cont)))))))))) (by omega)

theorem open_w71 (h : Setup k d) (hw : wp t = 7) (hl : ln t = el t) (cont : Go k d t a n 363 (m0 7) 2 { fl := decide (ln t = el t) } (regsOpen k t) F) :
    Go k d t a (n + 1000) 0 0 0 {} (regs0 k t) (opening k t.1 7 (ln t) (el t) ++ F) := by
  have e : opening k t.1 7 (ln t) (el t) = [⟨0, 0, 5, 0, .shfl, false⟩, ⟨0, 0, 9, 1, .elect, false⟩, ⟨0, 0, 48, 2, .shfl, false⟩, ⟨0, 0, 52, 3, .elect, false⟩, ⟨0, 0, 55, 4, .shfl, false⟩, ⟨0, 0, 105, 5, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 107, 5, .shfl, false⟩, ⟨0, 0, 111, 6, .elect, false⟩, ⟨0, 0, 114, 7, .shfl, false⟩, ⟨0, 0, 144, 8, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 145, 8, .shfl, false⟩, ⟨0, 0, 162, 9, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 164, 9, .shfl, false⟩, ⟨0, 0, 186, 10, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 188, 10, .shfl, false⟩, ⟨0, 0, 218, 11, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 220, 11, .shfl, false⟩, ⟨0, 0, 243, 12, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 251, 12, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 252, 12, .clu true, false⟩, ⟨0, 0, 362, 13, .clu false, false⟩] := by
    rfl
  rw [e]
  exact Go.mono (open_a10 h hl (by omega) (open_b10 h (by omega) (open_c01 h (by omega) hl (open_d01 h (by omega) hl (open_e0 h (by omega) (open_f0 h (by omega) (open_g0 h (by omega) (open_h0 h (by omega) (open_i01 h (by omega) (open_tail (m := m0 7 - 2) h (by simp [hw, hl]) (by simp [hl, ind]) cont)))))))))) (by omega)

theorem open_w70 (h : Setup k d) (hw : wp t = 7) (hl : ¬ln t = el t) (cont : Go k d t a n 363 (m0 7) 2 { fl := decide (ln t = el t) } (regsOpen k t) F) :
    Go k d t a (n + 1000) 0 0 0 {} (regs0 k t) (opening k t.1 7 (ln t) (el t) ++ F) := by
  have e : opening k t.1 7 (ln t) (el t) = [⟨0, 0, 5, 0, .shfl, false⟩, ⟨0, 0, 9, 1, .elect, false⟩, ⟨0, 0, 48, 2, .shfl, false⟩, ⟨0, 0, 52, 3, .elect, false⟩, ⟨0, 0, 55, 4, .shfl, false⟩, ⟨0, 0, 105, 5, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 107, 5, .shfl, false⟩, ⟨0, 0, 111, 6, .elect, false⟩, ⟨0, 0, 114, 7, .shfl, false⟩, ⟨0, 0, 144, 8, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 145, 8, .shfl, false⟩, ⟨0, 0, 162, 9, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 164, 9, .shfl, false⟩, ⟨0, 0, 186, 10, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 188, 10, .shfl, false⟩, ⟨0, 0, 218, 11, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 220, 11, .shfl, false⟩, ⟨0, 0, 243, 12, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 251, 12, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 252, 12, .clu true, false⟩, ⟨0, 0, 362, 13, .clu false, false⟩] := by
    rfl
  rw [e]
  exact Go.mono (open_a0 h hl (open_b0 h (open_c00 h (by omega) hl (open_d00 h (by omega) hl (open_e0 h (by omega) (open_f0 h (by omega) (open_g0 h (by omega) (open_h0 h (by omega) (open_i00 h (by omega) (open_tail (m := m0 7 - 2) h (by simp [hw, hl]) (by simp [hl, ind]) cont)))))))))) (by omega)

/-- **The opening.** -/
theorem open_walk (h : Setup k d) : ∃ n0, ∀ (a : Nat → Nat) (n : Nat) (F : List Entry), (∀ f : Bool, Go k d t a n 363 (m0 (wp t)) 2 { fl := f } (regsOpen k t) F) →
    Go k d t a (n + n0) 0 0 0 {} (regs0 k t) (opening k t.1 (wp t) (ln t) (el t) ++ F) := by
  refine ⟨1000, fun a n F cont => ?_⟩
  have ht := h.tid t
  have hw8 : wp t < 8 := by change t.2.val / 32 < 8; omega
  replace cont := cont (decide (ln t = el t))
  have cases8 : wp t = 0 ∨ wp t = 1 ∨ wp t = 2 ∨ wp t = 3 ∨ wp t = 4 ∨ wp t = 5 ∨ wp t = 6 ∨ wp t = 7 := by omega
  rcases cases8 with hw | hw | hw | hw | hw | hw | hw | hw
  · rw [hw] at cont ⊢
    by_cases hl : ln t = el t
    · exact open_w01 h hw hl cont
    · exact open_w00 h hw hl cont
  · rw [hw] at cont ⊢
    by_cases hl : ln t = el t
    · exact open_w11 h hw hl cont
    · exact open_w10 h hw hl cont
  · rw [hw] at cont ⊢
    by_cases hl : ln t = el t
    · exact open_w21 h hw hl cont
    · exact open_w20 h hw hl cont
  · rw [hw] at cont ⊢
    by_cases hl : ln t = el t
    · exact open_w31 h hw hl cont
    · exact open_w30 h hw hl cont
  · rw [hw] at cont ⊢
    by_cases hl : ln t = el t
    · exact open_w41 h hw hl cont
    · exact open_w40 h hw hl cont
  · rw [hw] at cont ⊢
    by_cases hl : ln t = el t
    · exact open_w51 h hw hl cont
    · exact open_w50 h hw hl cont
  · rw [hw] at cont ⊢
    by_cases hl : ln t = el t
    · exact open_w61 h hw hl cont
    · exact open_w60 h hw hl cont
  · rw [hw] at cont ⊢
    by_cases hl : ln t = el t
    · exact open_w71 h hw hl cont
    · exact open_w70 h hw hl cont

theorem idle1 (h : Setup k d) (hr : rk k t.1 ≠ 0) :
    Go k d t a 17 363 m 2 q [(16, 1), (20, (ind (ln t = el t))), (23, (rk k t.1)), (24, ((rk k t.1) % 2)), (299, 1)] [] := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  refine Go.taken (pc := 363) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 714) (ns := [1, 1]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 715) (ns := [(rk k t.1), 0]) (w := 1) h rfl rfl rfl rfl rfl ((a_ne ..).trans (ind_one (by omega))) ?_
  refine Go.alu (pc := 716) (ns := [0, 1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 717) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 813) (ns := [1, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 814) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1090) (ns := [1, 4]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 1091) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1876) (ns := [1, 3]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 1877) (ns := [(ind (ln t = el t)), 0]) (w := (ind (¬(ln t = el t)))) h rfl rfl rfl rfl rfl indEq0 ?_
  refine Go.alu (pc := 1878) (ns := [((rk k t.1) % 2), 0]) (w := (ind ((rk k t.1) % 2 = 0))) h rfl rfl rfl rfl rfl (eqInd (by omega)) ?_
  refine Go.alu (pc := 1879) (ns := [(ind ((rk k t.1) % 2 = 0)), (ind (¬(ln t = el t)))]) (w := (ind (((rk k t.1) % 2 = 0) ∨ (¬(ln t = el t))))) h rfl rfl rfl rfl rfl ind_or ?_
  refine Go.alu (pc := 1880) (ns := [(ind (((rk k t.1) % 2 = 0) ∨ (¬(ln t = el t)))), 1]) (w := 1) h rfl rfl rfl rfl rfl indOr1 ?_
  refine Go.taken (pc := 1881) h rfl rfl rfl (by decide) ?_
  exact Go.mono (Go.exit (n := 0) (pc := 1956) h rfl rfl) (by omega)


/-- The asking warp of a cluster's other blocks exits. -/
theorem idle_walk (h : Setup k d) (hw : wp t = 1) (hr : rk k t.1 ≠ 0) : Role k d t := by
  intro V
  refine ⟨40, fun a _ f => ?_⟩
  rw [hw]
  simp only [before, visit, closing, show ¬(1 : Nat) = 0 by decide, show ¬(1 : Nat) = 2 by decide, show ¬(1 : Nat) = 3 by decide, show ¬4 ≤ (1 : Nat) by decide, hr, and_false, false_and, ite_false, loop_none, List.append_nil]
  exact (Go.sel (by simp [Keeps, regsOpen, hw, ind, List.lookup]) (idle1 (m := m0 1) h hr)).mono (by omega)


end
end Lachesis.GemmListener
