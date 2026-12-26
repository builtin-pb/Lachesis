import Kernels.GemmSgl.OpenLines

/-! # The opening

Written by `scripts/opening.py`. -/

namespace Lachesis.GemmSgl
open Front Flow

section
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {a : Nat → Nat} {n m : Nat} {q : St} {F : List Entry}

theorem inits0_eq (k : KLaunch) (c : Nat) : inits0 k c = [(67, fullAt 0, 2 - rk k c % 2), (70, emptyAt 0, 4), (72, fullAt 1, 2 - rk k c % 2), (74, emptyAt 1, 4), (76, fullAt 2, 2 - rk k c % 2), (78, emptyAt 2, 4), (80, fullAt 3, 2 - rk k c % 2), (82, emptyAt 3, 4), (84, fullAt 4, 2 - rk k c % 2), (86, emptyAt 4, 4), (88, fullAt 5, 2 - rk k c % 2), (90, emptyAt 5, 4), (92, fullAt 6, 2 - rk k c % 2), (94, emptyAt 6, 4), (96, fullAt 7, 2 - rk k c % 2), (98, emptyAt 7, 4)] := rfl

/-- The registers before the cluster's barrier; `x`: whether the thread is the loading warp's elected lane. -/
abbrev oAt (k : KLaunch) (t : Thread k) (x : Nat) : Regs :=
  [(2, (cx k t.1)), (3, (cx k t.1 % 2)), (4, (cy k t.1 % 2)), (5, 0), (6, (cy k t.1)), (7, 0), (8, k.grid.1), (9, k.grid.2.1), (10, 262144), (11, (field k 4 4)), (12, (field k 8 4)), (13, (field k 12 4)), (14, t.2.val), (16, (wp t)), (23, (rk k t.1)), (24, ((rk k t.1) % 2)), (25, (mate (rk k t.1))), (26, (field k 1280 8)), (27, (field k 1288 4)), (28, (field k 1296 8)), (29, (field k 1304 4)), (49, x), (127, (ln t)), (186, (ind (wp t = 2)))]

/-- From the cluster's barrier on: the masks, by the rank, and the thread's own square. -/
theorem open_tail (h : Setup k d) {x : Nat} (hx : x = if wp t = 2 ∧ ln t = el t then 1 else 0) (cont : Go k d t a n 346 (m + 2) 2 q (regsOpen k t) F) :
    Go k d t a (n + 120) 245 m 0 q (oAt k t x) (⟨0, 0, 245, m, .clu true, false⟩ :: ⟨0, 0, 345, m + 1, .clu false, false⟩ :: F) := by
  have hrk := h.rk_lt t.1
  have hpl := (h.place t.1.isLt).2.2.2
  have square {x8 x9 x11 x12 x13 x14 x23 x24 x25 x26 x27 x28 x29 x49 x127 x189 x191 x192 x193 x195 : Nat} (hs : Keeps [(8, x8), (9, x9), (10, 262144), (11, x11), (12, x12), (13, x13), (14, x14), (16, (wp t)), (23, x23), (24, x24), (25, x25), (26, x26), (27, x27), (28, x28), (29, x29), (49, x49), (127, x127), (187, (cx k t.1)), (189, x189), (191, x191), (192, x192), (193, x193), (195, x195), (208, (across2 k t.1 (fun _ => 0) 0)), (209, 0), (210, 0), (211, 1), (212, (down2 k t.1 (fun _ => 0) 0)), (265, (ind (¬turned k))), (283, (ind (¬wp t = 2)))] (regsOpen k t)) :=
    show Go k d t a (n + 40) 269 (m + 1) 1 q _ _ from
    dite (turned k) (fun ht => (open_k1 h ht (Go.sel hs cont)).mono (by omega)) (fun ht => (open_k0 h ht (Go.sel hs cont)).mono (by omega))
  subst hx
  obtain hr | hr | hr | hr : rk k t.1 = 0 ∨ rk k t.1 = 1 ∨ rk k t.1 = 2 ∨ rk k t.1 = 3 := by omega
  · obtain hw | hw : wp t ≠ 2 ∨ wp t = 2 := by omega
    · exact (open_j00 h hw hr (by omega) (by omega) (square (by simp [Keeps, regsOpen, hw, hr, List.lookup, mate, ind, M, N, K, Arr.addr]))).mono (by omega)
    · exact (open_j10 h hw hr (by omega) (by omega) (square (by simp [Keeps, regsOpen, hw, hr, List.lookup, mate, ind, M, N, K, Arr.addr]))).mono (by omega)
  · obtain hw | hw : wp t ≠ 2 ∨ wp t = 2 := by omega
    · exact (open_j01 h hw hr (by omega) (by omega) (square (by simp [Keeps, regsOpen, hw, hr, List.lookup, mate, ind, M, N, K, Arr.addr]))).mono (by omega)
    · exact (open_j11 h hw hr (by omega) (by omega) (square (by simp [Keeps, regsOpen, hw, hr, List.lookup, mate, ind, M, N, K, Arr.addr]))).mono (by omega)
  · obtain hw | hw : wp t ≠ 2 ∨ wp t = 2 := by omega
    · exact (open_j02 h hw hr (by omega) (by omega) (square (by simp [Keeps, regsOpen, hw, hr, List.lookup, mate, ind, M, N, K, Arr.addr]))).mono (by omega)
    · exact (open_j12 h hw hr (by omega) (by omega) (square (by simp [Keeps, regsOpen, hw, hr, List.lookup, mate, ind, M, N, K, Arr.addr]))).mono (by omega)
  · obtain hw | hw : wp t ≠ 2 ∨ wp t = 2 := by omega
    · exact (open_j03 h hw hr (by omega) (by omega) (square (by simp [Keeps, regsOpen, hw, hr, List.lookup, mate, ind, M, N, K, Arr.addr]))).mono (by omega)
    · exact (open_j13 h hw hr (by omega) (by omega) (square (by simp [Keeps, regsOpen, hw, hr, List.lookup, mate, ind, M, N, K, Arr.addr]))).mono (by omega)

theorem open_w01 (h : Setup k d) (hw : wp t = 0) (hl : ln t = el t) (cont : Go k d t a n 346 (m0 0) 2 { fl := decide (ln t = el t) } (regsOpen k t) F) :
    Go k d t a (n + 1000) 0 0 0 {} (regs0 k t) (opening k t.1 0 (ln t) (el t) ++ F) := by
  have e : opening k t.1 0 (ln t) (el t) = [⟨0, 0, 5, 0, .shfl, false⟩, ⟨0, 0, 9, 1, .elect, false⟩, ⟨0, 0, 45, 2, .shfl, false⟩, ⟨0, 0, 49, 3, .elect, false⟩, ⟨0, 0, 52, 4, .shfl, false⟩, ⟨0, 0, 59, 5, .elect, false⟩, ⟨0, 0, 67, 6, .init (fullAt 0) (2 - rk k t.1 % 2), true⟩, ⟨0, 0, 70, 6, .init (emptyAt 0) 4, true⟩, ⟨0, 0, 72, 6, .init (fullAt 1) (2 - rk k t.1 % 2), true⟩, ⟨0, 0, 74, 6, .init (emptyAt 1) 4, true⟩, ⟨0, 0, 76, 6, .init (fullAt 2) (2 - rk k t.1 % 2), true⟩, ⟨0, 0, 78, 6, .init (emptyAt 2) 4, true⟩, ⟨0, 0, 80, 6, .init (fullAt 3) (2 - rk k t.1 % 2), true⟩, ⟨0, 0, 82, 6, .init (emptyAt 3) 4, true⟩, ⟨0, 0, 84, 6, .init (fullAt 4) (2 - rk k t.1 % 2), true⟩, ⟨0, 0, 86, 6, .init (emptyAt 4) 4, true⟩, ⟨0, 0, 88, 6, .init (fullAt 5) (2 - rk k t.1 % 2), true⟩, ⟨0, 0, 90, 6, .init (emptyAt 5) 4, true⟩, ⟨0, 0, 92, 6, .init (fullAt 6) (2 - rk k t.1 % 2), true⟩, ⟨0, 0, 94, 6, .init (emptyAt 6) 4, true⟩, ⟨0, 0, 96, 6, .init (fullAt 7) (2 - rk k t.1 % 2), true⟩, ⟨0, 0, 98, 6, .init (emptyAt 7) 4, true⟩, ⟨0, 0, 99, 6, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 101, 6, .shfl, false⟩, ⟨0, 0, 105, 7, .elect, false⟩, ⟨0, 0, 108, 8, .shfl, false⟩, ⟨0, 0, 138, 9, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 139, 9, .shfl, false⟩, ⟨0, 0, 156, 10, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 158, 10, .shfl, false⟩, ⟨0, 0, 180, 11, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 182, 11, .shfl, false⟩, ⟨0, 0, 212, 12, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 214, 12, .shfl, false⟩, ⟨0, 0, 236, 13, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 242, 13, .init doneAt 32, false⟩, ⟨0, 0, 244, 13, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 245, 13, .clu true, false⟩, ⟨0, 0, 345, 14, .clu false, false⟩] := by
    simp only [opening, show (ln t = el t) = True by simp [hl], and_true, ite_true]
    rw [inits0_eq]; simp only [setUp, List.map_cons, List.map_nil]
    rfl
  rw [e]
  exact Go.mono (open_a10 h hl (by omega) (open_b10 h (by omega) (open_c11 h hw hl (open_d01 h (by omega) hl (open_e0 h (by omega) (open_f0 h (by omega) (open_g0 h (by omega) (open_h0 h (by omega) (open_i11 h hw (open_tail (m := m0 0 - 2) h (by simp [hw, hl]) cont)))))))))) (by omega)

theorem open_w00 (h : Setup k d) (hw : wp t = 0) (hl : ¬ln t = el t) (cont : Go k d t a n 346 (m0 0) 2 { fl := decide (ln t = el t) } (regsOpen k t) F) :
    Go k d t a (n + 1000) 0 0 0 {} (regs0 k t) (opening k t.1 0 (ln t) (el t) ++ F) := by
  have e : opening k t.1 0 (ln t) (el t) = [⟨0, 0, 5, 0, .shfl, false⟩, ⟨0, 0, 9, 1, .elect, false⟩, ⟨0, 0, 45, 2, .shfl, false⟩, ⟨0, 0, 49, 3, .elect, false⟩, ⟨0, 0, 52, 4, .shfl, false⟩, ⟨0, 0, 59, 5, .elect, false⟩, ⟨0, 0, 67, 6, .init (fullAt 0) (2 - rk k t.1 % 2), true⟩, ⟨0, 0, 70, 6, .init (emptyAt 0) 4, true⟩, ⟨0, 0, 72, 6, .init (fullAt 1) (2 - rk k t.1 % 2), true⟩, ⟨0, 0, 74, 6, .init (emptyAt 1) 4, true⟩, ⟨0, 0, 76, 6, .init (fullAt 2) (2 - rk k t.1 % 2), true⟩, ⟨0, 0, 78, 6, .init (emptyAt 2) 4, true⟩, ⟨0, 0, 80, 6, .init (fullAt 3) (2 - rk k t.1 % 2), true⟩, ⟨0, 0, 82, 6, .init (emptyAt 3) 4, true⟩, ⟨0, 0, 84, 6, .init (fullAt 4) (2 - rk k t.1 % 2), true⟩, ⟨0, 0, 86, 6, .init (emptyAt 4) 4, true⟩, ⟨0, 0, 88, 6, .init (fullAt 5) (2 - rk k t.1 % 2), true⟩, ⟨0, 0, 90, 6, .init (emptyAt 5) 4, true⟩, ⟨0, 0, 92, 6, .init (fullAt 6) (2 - rk k t.1 % 2), true⟩, ⟨0, 0, 94, 6, .init (emptyAt 6) 4, true⟩, ⟨0, 0, 96, 6, .init (fullAt 7) (2 - rk k t.1 % 2), true⟩, ⟨0, 0, 98, 6, .init (emptyAt 7) 4, true⟩, ⟨0, 0, 99, 6, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 101, 6, .shfl, false⟩, ⟨0, 0, 105, 7, .elect, false⟩, ⟨0, 0, 108, 8, .shfl, false⟩, ⟨0, 0, 138, 9, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 139, 9, .shfl, false⟩, ⟨0, 0, 156, 10, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 158, 10, .shfl, false⟩, ⟨0, 0, 180, 11, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 182, 11, .shfl, false⟩, ⟨0, 0, 212, 12, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 214, 12, .shfl, false⟩, ⟨0, 0, 236, 13, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 244, 13, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 245, 13, .clu true, false⟩, ⟨0, 0, 345, 14, .clu false, false⟩] := by
    simp only [opening, show (ln t = el t) = False by simp [hl], and_false, ite_false]
    rw [inits0_eq]; simp only [setUp, List.map_cons, List.map_nil]
    rfl
  rw [e]
  exact Go.mono (open_a0 h hl (open_b0 h (open_c10 h hw hl (open_d00 h (by omega) hl (open_e0 h (by omega) (open_f0 h (by omega) (open_g0 h (by omega) (open_h0 h (by omega) (open_i10 h hw (open_tail (m := m0 0 - 2) h (by simp [hw, hl]) cont)))))))))) (by omega)

theorem open_w11 (h : Setup k d) (hw : wp t = 1) (hl : ln t = el t) (cont : Go k d t a n 346 (m0 1) 2 { fl := decide (ln t = el t) } (regsOpen k t) F) :
    Go k d t a (n + 1000) 0 0 0 {} (regs0 k t) (opening k t.1 1 (ln t) (el t) ++ F) := by
  have e : opening k t.1 1 (ln t) (el t) = [⟨0, 0, 5, 0, .shfl, false⟩, ⟨0, 0, 9, 1, .elect, false⟩, ⟨0, 0, 45, 2, .shfl, false⟩, ⟨0, 0, 49, 3, .elect, false⟩, ⟨0, 0, 52, 4, .shfl, false⟩, ⟨0, 0, 99, 5, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 101, 5, .shfl, false⟩, ⟨0, 0, 105, 6, .elect, false⟩, ⟨0, 0, 108, 7, .shfl, false⟩, ⟨0, 0, 114, 8, .elect, false⟩, ⟨0, 0, 122, 9, .init 128 32, true⟩, ⟨0, 0, 125, 9, .init 160 128, true⟩, ⟨0, 0, 127, 9, .init 136 32, true⟩, ⟨0, 0, 129, 9, .init 168 128, true⟩, ⟨0, 0, 131, 9, .init 144 32, true⟩, ⟨0, 0, 133, 9, .init 176 128, true⟩, ⟨0, 0, 135, 9, .init 152 32, true⟩, ⟨0, 0, 137, 9, .init 184 128, true⟩, ⟨0, 0, 138, 9, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 139, 9, .shfl, false⟩, ⟨0, 0, 156, 10, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 158, 10, .shfl, false⟩, ⟨0, 0, 180, 11, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 182, 11, .shfl, false⟩, ⟨0, 0, 212, 12, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 214, 12, .shfl, false⟩, ⟨0, 0, 236, 13, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 244, 13, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 245, 13, .clu true, false⟩, ⟨0, 0, 345, 14, .clu false, false⟩] := by
    rfl
  rw [e]
  exact Go.mono (open_a11 h hl hw (open_b10 h (by omega) (open_c01 h (by omega) hl (open_d11 h hw hl (open_e0 h (by omega) (open_f0 h (by omega) (open_g0 h (by omega) (open_h0 h (by omega) (open_i01 h (by omega) (open_tail (m := m0 1 - 2) h (by simp [hw, hl]) cont)))))))))) (by omega)

theorem open_w10 (h : Setup k d) (hw : wp t = 1) (hl : ¬ln t = el t) (cont : Go k d t a n 346 (m0 1) 2 { fl := decide (ln t = el t) } (regsOpen k t) F) :
    Go k d t a (n + 1000) 0 0 0 {} (regs0 k t) (opening k t.1 1 (ln t) (el t) ++ F) := by
  have e : opening k t.1 1 (ln t) (el t) = [⟨0, 0, 5, 0, .shfl, false⟩, ⟨0, 0, 9, 1, .elect, false⟩, ⟨0, 0, 45, 2, .shfl, false⟩, ⟨0, 0, 49, 3, .elect, false⟩, ⟨0, 0, 52, 4, .shfl, false⟩, ⟨0, 0, 99, 5, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 101, 5, .shfl, false⟩, ⟨0, 0, 105, 6, .elect, false⟩, ⟨0, 0, 108, 7, .shfl, false⟩, ⟨0, 0, 114, 8, .elect, false⟩, ⟨0, 0, 122, 9, .init 128 32, true⟩, ⟨0, 0, 125, 9, .init 160 128, true⟩, ⟨0, 0, 127, 9, .init 136 32, true⟩, ⟨0, 0, 129, 9, .init 168 128, true⟩, ⟨0, 0, 131, 9, .init 144 32, true⟩, ⟨0, 0, 133, 9, .init 176 128, true⟩, ⟨0, 0, 135, 9, .init 152 32, true⟩, ⟨0, 0, 137, 9, .init 184 128, true⟩, ⟨0, 0, 138, 9, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 139, 9, .shfl, false⟩, ⟨0, 0, 156, 10, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 158, 10, .shfl, false⟩, ⟨0, 0, 180, 11, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 182, 11, .shfl, false⟩, ⟨0, 0, 212, 12, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 214, 12, .shfl, false⟩, ⟨0, 0, 236, 13, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 244, 13, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 245, 13, .clu true, false⟩, ⟨0, 0, 345, 14, .clu false, false⟩] := by
    rfl
  rw [e]
  exact Go.mono (open_a0 h hl (open_b0 h (open_c00 h (by omega) hl (open_d10 h hw hl (open_e0 h (by omega) (open_f0 h (by omega) (open_g0 h (by omega) (open_h0 h (by omega) (open_i00 h (by omega) (open_tail (m := m0 1 - 2) h (by simp [hw, hl]) cont)))))))))) (by omega)

theorem open_w21 (h : Setup k d) (hw : wp t = 2) (hl : ln t = el t) (cont : Go k d t a n 346 (m0 2) 2 { fl := decide (ln t = el t) } (regsOpen k t) F) :
    Go k d t a (n + 1000) 0 0 0 {} (regs0 k t) (opening k t.1 2 (ln t) (el t) ++ F) := by
  have e : opening k t.1 2 (ln t) (el t) = [⟨0, 0, 5, 0, .shfl, false⟩, ⟨0, 0, 9, 1, .elect, false⟩, ⟨0, 0, 45, 2, .shfl, false⟩, ⟨0, 0, 49, 3, .elect, false⟩, ⟨0, 0, 52, 4, .shfl, false⟩, ⟨0, 0, 99, 5, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 101, 5, .shfl, false⟩, ⟨0, 0, 105, 6, .elect, false⟩, ⟨0, 0, 108, 7, .shfl, false⟩, ⟨0, 0, 138, 8, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 139, 8, .shfl, false⟩, ⟨0, 0, 156, 9, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 158, 9, .shfl, false⟩, ⟨0, 0, 180, 10, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 182, 10, .shfl, false⟩, ⟨0, 0, 212, 11, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 214, 11, .shfl, false⟩, ⟨0, 0, 236, 12, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 244, 12, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 245, 12, .clu true, false⟩, ⟨0, 0, 345, 13, .clu false, false⟩] := by
    rfl
  rw [e]
  exact Go.mono (open_a10 h hl (by omega) (open_b10 h (by omega) (open_c01 h (by omega) hl (open_d01 h (by omega) hl (open_e0 h (by omega) (open_f0 h (by omega) (open_g0 h (by omega) (open_h0 h (by omega) (open_i01 h (by omega) (open_tail (m := m0 2 - 2) h (by simp [hw, hl, ind]) cont)))))))))) (by omega)

theorem open_w20 (h : Setup k d) (hw : wp t = 2) (hl : ¬ln t = el t) (cont : Go k d t a n 346 (m0 2) 2 { fl := decide (ln t = el t) } (regsOpen k t) F) :
    Go k d t a (n + 1000) 0 0 0 {} (regs0 k t) (opening k t.1 2 (ln t) (el t) ++ F) := by
  have e : opening k t.1 2 (ln t) (el t) = [⟨0, 0, 5, 0, .shfl, false⟩, ⟨0, 0, 9, 1, .elect, false⟩, ⟨0, 0, 45, 2, .shfl, false⟩, ⟨0, 0, 49, 3, .elect, false⟩, ⟨0, 0, 52, 4, .shfl, false⟩, ⟨0, 0, 99, 5, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 101, 5, .shfl, false⟩, ⟨0, 0, 105, 6, .elect, false⟩, ⟨0, 0, 108, 7, .shfl, false⟩, ⟨0, 0, 138, 8, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 139, 8, .shfl, false⟩, ⟨0, 0, 156, 9, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 158, 9, .shfl, false⟩, ⟨0, 0, 180, 10, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 182, 10, .shfl, false⟩, ⟨0, 0, 212, 11, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 214, 11, .shfl, false⟩, ⟨0, 0, 236, 12, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 244, 12, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 245, 12, .clu true, false⟩, ⟨0, 0, 345, 13, .clu false, false⟩] := by
    rfl
  rw [e]
  exact Go.mono (open_a0 h hl (open_b0 h (open_c00 h (by omega) hl (open_d00 h (by omega) hl (open_e0 h (by omega) (open_f0 h (by omega) (open_g0 h (by omega) (open_h0 h (by omega) (open_i00 h (by omega) (open_tail (m := m0 2 - 2) h (by simp [hw, hl, ind]) cont)))))))))) (by omega)

theorem open_w31 (h : Setup k d) (hw : wp t = 3) (hl : ln t = el t) (cont : Go k d t a n 346 (m0 3) 2 { fl := decide (ln t = el t) } (regsOpen k t) F) :
    Go k d t a (n + 1000) 0 0 0 {} (regs0 k t) (opening k t.1 3 (ln t) (el t) ++ F) := by
  have e : opening k t.1 3 (ln t) (el t) = [⟨0, 0, 5, 0, .shfl, false⟩, ⟨0, 0, 9, 1, .elect, false⟩, ⟨0, 0, 45, 2, .shfl, false⟩, ⟨0, 0, 49, 3, .elect, false⟩, ⟨0, 0, 52, 4, .shfl, false⟩, ⟨0, 0, 99, 5, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 101, 5, .shfl, false⟩, ⟨0, 0, 105, 6, .elect, false⟩, ⟨0, 0, 108, 7, .shfl, false⟩, ⟨0, 0, 138, 8, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 139, 8, .shfl, false⟩, ⟨0, 0, 145, 9, .elect, false⟩, ⟨0, 0, 153, 10, .init 192 32, true⟩, ⟨0, 0, 155, 10, .init 200 32, true⟩, ⟨0, 0, 156, 10, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 158, 10, .shfl, false⟩, ⟨0, 0, 180, 11, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 182, 11, .shfl, false⟩, ⟨0, 0, 212, 12, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 214, 12, .shfl, false⟩, ⟨0, 0, 220, 13, .elect, false⟩, ⟨0, 0, 228, 14, .init (goAt 0) 32, true⟩, ⟨0, 0, 230, 14, .init (askedAt 0) 32, true⟩, ⟨0, 0, 232, 14, .init (goAt 1) 32, true⟩, ⟨0, 0, 234, 14, .init (askedAt 1) 32, true⟩, ⟨0, 0, 236, 14, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 244, 14, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 245, 14, .clu true, false⟩, ⟨0, 0, 345, 15, .clu false, false⟩] := by
    rfl
  rw [e]
  exact Go.mono (open_a10 h hl (by omega) (open_b11 h hw (open_c01 h (by omega) hl (open_d01 h (by omega) hl (open_e11 h hw hl (open_f0 h (by omega) (open_g0 h (by omega) (open_h11 h hw hl (open_i01 h (by omega) (open_tail (m := m0 3 - 2) h (by simp [hw, hl]) cont)))))))))) (by omega)

theorem open_w30 (h : Setup k d) (hw : wp t = 3) (hl : ¬ln t = el t) (cont : Go k d t a n 346 (m0 3) 2 { fl := decide (ln t = el t) } (regsOpen k t) F) :
    Go k d t a (n + 1000) 0 0 0 {} (regs0 k t) (opening k t.1 3 (ln t) (el t) ++ F) := by
  have e : opening k t.1 3 (ln t) (el t) = [⟨0, 0, 5, 0, .shfl, false⟩, ⟨0, 0, 9, 1, .elect, false⟩, ⟨0, 0, 45, 2, .shfl, false⟩, ⟨0, 0, 49, 3, .elect, false⟩, ⟨0, 0, 52, 4, .shfl, false⟩, ⟨0, 0, 99, 5, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 101, 5, .shfl, false⟩, ⟨0, 0, 105, 6, .elect, false⟩, ⟨0, 0, 108, 7, .shfl, false⟩, ⟨0, 0, 138, 8, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 139, 8, .shfl, false⟩, ⟨0, 0, 145, 9, .elect, false⟩, ⟨0, 0, 153, 10, .init 192 32, true⟩, ⟨0, 0, 155, 10, .init 200 32, true⟩, ⟨0, 0, 156, 10, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 158, 10, .shfl, false⟩, ⟨0, 0, 180, 11, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 182, 11, .shfl, false⟩, ⟨0, 0, 212, 12, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 214, 12, .shfl, false⟩, ⟨0, 0, 220, 13, .elect, false⟩, ⟨0, 0, 228, 14, .init (goAt 0) 32, true⟩, ⟨0, 0, 230, 14, .init (askedAt 0) 32, true⟩, ⟨0, 0, 232, 14, .init (goAt 1) 32, true⟩, ⟨0, 0, 234, 14, .init (askedAt 1) 32, true⟩, ⟨0, 0, 236, 14, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 244, 14, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 245, 14, .clu true, false⟩, ⟨0, 0, 345, 15, .clu false, false⟩] := by
    rfl
  rw [e]
  exact Go.mono (open_a0 h hl (open_b0 h (open_c00 h (by omega) hl (open_d00 h (by omega) hl (open_e10 h hw hl (open_f0 h (by omega) (open_g0 h (by omega) (open_h10 h hw hl (open_i00 h (by omega) (open_tail (m := m0 3 - 2) h (by simp [hw, hl]) cont)))))))))) (by omega)

theorem open_w41 (h : Setup k d) (hw : wp t = 4) (hl : ln t = el t) (cont : Go k d t a n 346 (m0 4) 2 { fl := decide (ln t = el t) } (regsOpen k t) F) :
    Go k d t a (n + 1000) 0 0 0 {} (regs0 k t) (opening k t.1 4 (ln t) (el t) ++ F) := by
  have e : opening k t.1 4 (ln t) (el t) = [⟨0, 0, 5, 0, .shfl, false⟩, ⟨0, 0, 9, 1, .elect, false⟩, ⟨0, 0, 45, 2, .shfl, false⟩, ⟨0, 0, 49, 3, .elect, false⟩, ⟨0, 0, 52, 4, .shfl, false⟩, ⟨0, 0, 99, 5, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 101, 5, .shfl, false⟩, ⟨0, 0, 105, 6, .elect, false⟩, ⟨0, 0, 108, 7, .shfl, false⟩, ⟨0, 0, 138, 8, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 139, 8, .shfl, false⟩, ⟨0, 0, 156, 9, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 158, 9, .shfl, false⟩, ⟨0, 0, 164, 10, .elect, false⟩, ⟨0, 0, 172, 11, .init (ansAt 0) 1, true⟩, ⟨0, 0, 175, 11, .init (backAt 0) 928, true⟩, ⟨0, 0, 177, 11, .init (ansAt 1) 1, true⟩, ⟨0, 0, 179, 11, .init (backAt 1) 928, true⟩, ⟨0, 0, 180, 11, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 182, 11, .shfl, false⟩, ⟨0, 0, 212, 12, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 214, 12, .shfl, false⟩, ⟨0, 0, 236, 13, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 244, 13, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 245, 13, .clu true, false⟩, ⟨0, 0, 345, 14, .clu false, false⟩] := by
    rfl
  rw [e]
  exact Go.mono (open_a10 h hl (by omega) (open_b10 h (by omega) (open_c01 h (by omega) hl (open_d01 h (by omega) hl (open_e0 h (by omega) (open_f11 h hw hl (open_g0 h (by omega) (open_h0 h (by omega) (open_i01 h (by omega) (open_tail (m := m0 4 - 2) h (by simp [hw, hl]) cont)))))))))) (by omega)

theorem open_w40 (h : Setup k d) (hw : wp t = 4) (hl : ¬ln t = el t) (cont : Go k d t a n 346 (m0 4) 2 { fl := decide (ln t = el t) } (regsOpen k t) F) :
    Go k d t a (n + 1000) 0 0 0 {} (regs0 k t) (opening k t.1 4 (ln t) (el t) ++ F) := by
  have e : opening k t.1 4 (ln t) (el t) = [⟨0, 0, 5, 0, .shfl, false⟩, ⟨0, 0, 9, 1, .elect, false⟩, ⟨0, 0, 45, 2, .shfl, false⟩, ⟨0, 0, 49, 3, .elect, false⟩, ⟨0, 0, 52, 4, .shfl, false⟩, ⟨0, 0, 99, 5, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 101, 5, .shfl, false⟩, ⟨0, 0, 105, 6, .elect, false⟩, ⟨0, 0, 108, 7, .shfl, false⟩, ⟨0, 0, 138, 8, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 139, 8, .shfl, false⟩, ⟨0, 0, 156, 9, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 158, 9, .shfl, false⟩, ⟨0, 0, 164, 10, .elect, false⟩, ⟨0, 0, 172, 11, .init (ansAt 0) 1, true⟩, ⟨0, 0, 175, 11, .init (backAt 0) 928, true⟩, ⟨0, 0, 177, 11, .init (ansAt 1) 1, true⟩, ⟨0, 0, 179, 11, .init (backAt 1) 928, true⟩, ⟨0, 0, 180, 11, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 182, 11, .shfl, false⟩, ⟨0, 0, 212, 12, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 214, 12, .shfl, false⟩, ⟨0, 0, 236, 13, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 244, 13, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 245, 13, .clu true, false⟩, ⟨0, 0, 345, 14, .clu false, false⟩] := by
    rfl
  rw [e]
  exact Go.mono (open_a0 h hl (open_b0 h (open_c00 h (by omega) hl (open_d00 h (by omega) hl (open_e0 h (by omega) (open_f10 h hw hl (open_g0 h (by omega) (open_h0 h (by omega) (open_i00 h (by omega) (open_tail (m := m0 4 - 2) h (by simp [hw, hl]) cont)))))))))) (by omega)

theorem open_w51 (h : Setup k d) (hw : wp t = 5) (hl : ln t = el t) (cont : Go k d t a n 346 (m0 5) 2 { fl := decide (ln t = el t) } (regsOpen k t) F) :
    Go k d t a (n + 1000) 0 0 0 {} (regs0 k t) (opening k t.1 5 (ln t) (el t) ++ F) := by
  have e : opening k t.1 5 (ln t) (el t) = [⟨0, 0, 5, 0, .shfl, false⟩, ⟨0, 0, 9, 1, .elect, false⟩, ⟨0, 0, 45, 2, .shfl, false⟩, ⟨0, 0, 49, 3, .elect, false⟩, ⟨0, 0, 52, 4, .shfl, false⟩, ⟨0, 0, 99, 5, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 101, 5, .shfl, false⟩, ⟨0, 0, 105, 6, .elect, false⟩, ⟨0, 0, 108, 7, .shfl, false⟩, ⟨0, 0, 138, 8, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 139, 8, .shfl, false⟩, ⟨0, 0, 156, 9, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 158, 9, .shfl, false⟩, ⟨0, 0, 180, 10, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 182, 10, .shfl, false⟩, ⟨0, 0, 188, 11, .elect, false⟩, ⟨0, 0, 196, 12, .init (tfullAt 0) 1, true⟩, ⟨0, 0, 199, 12, .init (temptyAt 0) 256, true⟩, ⟨0, 0, 201, 12, .init (tfullAt 1) 1, true⟩, ⟨0, 0, 203, 12, .init (temptyAt 1) 256, true⟩, ⟨0, 0, 205, 12, .init (tfullAt 2) 1, true⟩, ⟨0, 0, 207, 12, .init (temptyAt 2) 256, true⟩, ⟨0, 0, 209, 12, .init (tfullAt 3) 1, true⟩, ⟨0, 0, 211, 12, .init (temptyAt 3) 256, true⟩, ⟨0, 0, 212, 12, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 214, 12, .shfl, false⟩, ⟨0, 0, 236, 13, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 244, 13, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 245, 13, .clu true, false⟩, ⟨0, 0, 345, 14, .clu false, false⟩] := by
    rfl
  rw [e]
  exact Go.mono (open_a10 h hl (by omega) (open_b10 h (by omega) (open_c01 h (by omega) hl (open_d01 h (by omega) hl (open_e0 h (by omega) (open_f0 h (by omega) (open_g11 h hw hl (open_h0 h (by omega) (open_i01 h (by omega) (open_tail (m := m0 5 - 2) h (by simp [hw, hl]) cont)))))))))) (by omega)

theorem open_w50 (h : Setup k d) (hw : wp t = 5) (hl : ¬ln t = el t) (cont : Go k d t a n 346 (m0 5) 2 { fl := decide (ln t = el t) } (regsOpen k t) F) :
    Go k d t a (n + 1000) 0 0 0 {} (regs0 k t) (opening k t.1 5 (ln t) (el t) ++ F) := by
  have e : opening k t.1 5 (ln t) (el t) = [⟨0, 0, 5, 0, .shfl, false⟩, ⟨0, 0, 9, 1, .elect, false⟩, ⟨0, 0, 45, 2, .shfl, false⟩, ⟨0, 0, 49, 3, .elect, false⟩, ⟨0, 0, 52, 4, .shfl, false⟩, ⟨0, 0, 99, 5, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 101, 5, .shfl, false⟩, ⟨0, 0, 105, 6, .elect, false⟩, ⟨0, 0, 108, 7, .shfl, false⟩, ⟨0, 0, 138, 8, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 139, 8, .shfl, false⟩, ⟨0, 0, 156, 9, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 158, 9, .shfl, false⟩, ⟨0, 0, 180, 10, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 182, 10, .shfl, false⟩, ⟨0, 0, 188, 11, .elect, false⟩, ⟨0, 0, 196, 12, .init (tfullAt 0) 1, true⟩, ⟨0, 0, 199, 12, .init (temptyAt 0) 256, true⟩, ⟨0, 0, 201, 12, .init (tfullAt 1) 1, true⟩, ⟨0, 0, 203, 12, .init (temptyAt 1) 256, true⟩, ⟨0, 0, 205, 12, .init (tfullAt 2) 1, true⟩, ⟨0, 0, 207, 12, .init (temptyAt 2) 256, true⟩, ⟨0, 0, 209, 12, .init (tfullAt 3) 1, true⟩, ⟨0, 0, 211, 12, .init (temptyAt 3) 256, true⟩, ⟨0, 0, 212, 12, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 214, 12, .shfl, false⟩, ⟨0, 0, 236, 13, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 244, 13, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 245, 13, .clu true, false⟩, ⟨0, 0, 345, 14, .clu false, false⟩] := by
    rfl
  rw [e]
  exact Go.mono (open_a0 h hl (open_b0 h (open_c00 h (by omega) hl (open_d00 h (by omega) hl (open_e0 h (by omega) (open_f0 h (by omega) (open_g10 h hw hl (open_h0 h (by omega) (open_i00 h (by omega) (open_tail (m := m0 5 - 2) h (by simp [hw, hl]) cont)))))))))) (by omega)

theorem open_w61 (h : Setup k d) (hw : wp t = 6) (hl : ln t = el t) (cont : Go k d t a n 346 (m0 6) 2 { fl := decide (ln t = el t) } (regsOpen k t) F) :
    Go k d t a (n + 1000) 0 0 0 {} (regs0 k t) (opening k t.1 6 (ln t) (el t) ++ F) := by
  have e : opening k t.1 6 (ln t) (el t) = [⟨0, 0, 5, 0, .shfl, false⟩, ⟨0, 0, 9, 1, .elect, false⟩, ⟨0, 0, 45, 2, .shfl, false⟩, ⟨0, 0, 49, 3, .elect, false⟩, ⟨0, 0, 52, 4, .shfl, false⟩, ⟨0, 0, 99, 5, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 101, 5, .shfl, false⟩, ⟨0, 0, 105, 6, .elect, false⟩, ⟨0, 0, 108, 7, .shfl, false⟩, ⟨0, 0, 138, 8, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 139, 8, .shfl, false⟩, ⟨0, 0, 156, 9, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 158, 9, .shfl, false⟩, ⟨0, 0, 180, 10, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 182, 10, .shfl, false⟩, ⟨0, 0, 212, 11, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 214, 11, .shfl, false⟩, ⟨0, 0, 236, 12, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 244, 12, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 245, 12, .clu true, false⟩, ⟨0, 0, 345, 13, .clu false, false⟩] := by
    rfl
  rw [e]
  exact Go.mono (open_a10 h hl (by omega) (open_b10 h (by omega) (open_c01 h (by omega) hl (open_d01 h (by omega) hl (open_e0 h (by omega) (open_f0 h (by omega) (open_g0 h (by omega) (open_h0 h (by omega) (open_i01 h (by omega) (open_tail (m := m0 6 - 2) h (by simp [hw, hl]) cont)))))))))) (by omega)

theorem open_w60 (h : Setup k d) (hw : wp t = 6) (hl : ¬ln t = el t) (cont : Go k d t a n 346 (m0 6) 2 { fl := decide (ln t = el t) } (regsOpen k t) F) :
    Go k d t a (n + 1000) 0 0 0 {} (regs0 k t) (opening k t.1 6 (ln t) (el t) ++ F) := by
  have e : opening k t.1 6 (ln t) (el t) = [⟨0, 0, 5, 0, .shfl, false⟩, ⟨0, 0, 9, 1, .elect, false⟩, ⟨0, 0, 45, 2, .shfl, false⟩, ⟨0, 0, 49, 3, .elect, false⟩, ⟨0, 0, 52, 4, .shfl, false⟩, ⟨0, 0, 99, 5, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 101, 5, .shfl, false⟩, ⟨0, 0, 105, 6, .elect, false⟩, ⟨0, 0, 108, 7, .shfl, false⟩, ⟨0, 0, 138, 8, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 139, 8, .shfl, false⟩, ⟨0, 0, 156, 9, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 158, 9, .shfl, false⟩, ⟨0, 0, 180, 10, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 182, 10, .shfl, false⟩, ⟨0, 0, 212, 11, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 214, 11, .shfl, false⟩, ⟨0, 0, 236, 12, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 244, 12, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 245, 12, .clu true, false⟩, ⟨0, 0, 345, 13, .clu false, false⟩] := by
    rfl
  rw [e]
  exact Go.mono (open_a0 h hl (open_b0 h (open_c00 h (by omega) hl (open_d00 h (by omega) hl (open_e0 h (by omega) (open_f0 h (by omega) (open_g0 h (by omega) (open_h0 h (by omega) (open_i00 h (by omega) (open_tail (m := m0 6 - 2) h (by simp [hw, hl]) cont)))))))))) (by omega)

theorem open_w71 (h : Setup k d) (hw : wp t = 7) (hl : ln t = el t) (cont : Go k d t a n 346 (m0 7) 2 { fl := decide (ln t = el t) } (regsOpen k t) F) :
    Go k d t a (n + 1000) 0 0 0 {} (regs0 k t) (opening k t.1 7 (ln t) (el t) ++ F) := by
  have e : opening k t.1 7 (ln t) (el t) = [⟨0, 0, 5, 0, .shfl, false⟩, ⟨0, 0, 9, 1, .elect, false⟩, ⟨0, 0, 45, 2, .shfl, false⟩, ⟨0, 0, 49, 3, .elect, false⟩, ⟨0, 0, 52, 4, .shfl, false⟩, ⟨0, 0, 99, 5, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 101, 5, .shfl, false⟩, ⟨0, 0, 105, 6, .elect, false⟩, ⟨0, 0, 108, 7, .shfl, false⟩, ⟨0, 0, 138, 8, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 139, 8, .shfl, false⟩, ⟨0, 0, 156, 9, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 158, 9, .shfl, false⟩, ⟨0, 0, 180, 10, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 182, 10, .shfl, false⟩, ⟨0, 0, 212, 11, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 214, 11, .shfl, false⟩, ⟨0, 0, 236, 12, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 244, 12, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 245, 12, .clu true, false⟩, ⟨0, 0, 345, 13, .clu false, false⟩] := by
    rfl
  rw [e]
  exact Go.mono (open_a10 h hl (by omega) (open_b10 h (by omega) (open_c01 h (by omega) hl (open_d01 h (by omega) hl (open_e0 h (by omega) (open_f0 h (by omega) (open_g0 h (by omega) (open_h0 h (by omega) (open_i01 h (by omega) (open_tail (m := m0 7 - 2) h (by simp [hw, hl]) cont)))))))))) (by omega)

theorem open_w70 (h : Setup k d) (hw : wp t = 7) (hl : ¬ln t = el t) (cont : Go k d t a n 346 (m0 7) 2 { fl := decide (ln t = el t) } (regsOpen k t) F) :
    Go k d t a (n + 1000) 0 0 0 {} (regs0 k t) (opening k t.1 7 (ln t) (el t) ++ F) := by
  have e : opening k t.1 7 (ln t) (el t) = [⟨0, 0, 5, 0, .shfl, false⟩, ⟨0, 0, 9, 1, .elect, false⟩, ⟨0, 0, 45, 2, .shfl, false⟩, ⟨0, 0, 49, 3, .elect, false⟩, ⟨0, 0, 52, 4, .shfl, false⟩, ⟨0, 0, 99, 5, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 101, 5, .shfl, false⟩, ⟨0, 0, 105, 6, .elect, false⟩, ⟨0, 0, 108, 7, .shfl, false⟩, ⟨0, 0, 138, 8, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 139, 8, .shfl, false⟩, ⟨0, 0, 156, 9, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 158, 9, .shfl, false⟩, ⟨0, 0, 180, 10, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 182, 10, .shfl, false⟩, ⟨0, 0, 212, 11, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 214, 11, .shfl, false⟩, ⟨0, 0, 236, 12, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 244, 12, .fence (.restricted .mbarInit), false⟩, ⟨0, 0, 245, 12, .clu true, false⟩, ⟨0, 0, 345, 13, .clu false, false⟩] := by
    rfl
  rw [e]
  exact Go.mono (open_a0 h hl (open_b0 h (open_c00 h (by omega) hl (open_d00 h (by omega) hl (open_e0 h (by omega) (open_f0 h (by omega) (open_g0 h (by omega) (open_h0 h (by omega) (open_i00 h (by omega) (open_tail (m := m0 7 - 2) h (by simp [hw, hl]) cont)))))))))) (by omega)

/-- **The opening.** -/
theorem open_walk (h : Setup k d) : ∃ n0, ∀ (a : Nat → Nat) (n : Nat) (F : List Entry), (∀ f : Bool, Go k d t a n 346 (m0 (wp t)) 2 { fl := f } (regsOpen k t) F) →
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
    Go k d t a 13 346 m 2 q [(16, 1), (23, (rk k t.1)), (283, 1)] [] := by
  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  refine Go.taken (pc := 346) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 666) (ns := [1, 1]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 667) (ns := [(rk k t.1), 0]) (w := 1) h rfl rfl rfl rfl rfl ((a_ne ..).trans (ind_one (by omega))) ?_
  refine Go.alu (pc := 668) (ns := [0, 1]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 669) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 765) (ns := [1, 0]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 766) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1030) (ns := [1, 4]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 1031) h rfl rfl rfl (by decide) ?_
  refine Go.alu (pc := 1660) (ns := [1, 3]) (w := 1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc := 1661) h rfl rfl rfl (by decide) ?_
  exact Go.mono (Go.exit (n := 0) (pc := 1781) h rfl rfl) (by omega)


theorem loop_none {f g : Nat} : loop (fun _ => ([] : List Entry)) f g = [] := by
  induction f generalizing g with
  | zero => rfl
  | succ f ih => rw [loop, ih]; rfl

/-- The asking warp of a cluster's other blocks exits. -/
theorem idle_walk (h : Setup k d) (hw : wp t = 1) (hr : rk k t.1 ≠ 0) : Role k d t := by
  intro V
  refine ⟨40, fun a _ f => ?_⟩
  rw [hw]
  simp only [before, visit, closing, show ¬(1 : Nat) = 0 by decide, show ¬(1 : Nat) = 2 by decide, show ¬(1 : Nat) = 3 by decide, show ¬4 ≤ (1 : Nat) by decide, hr, and_false, ite_false, loop_none, List.append_nil]
  exact (Go.sel (by simp [Keeps, regsOpen, hw, List.lookup]) (idle1 (m := m0 1) h hr)).mono (by omega)


end
end Lachesis.GemmSgl
