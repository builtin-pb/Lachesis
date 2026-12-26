import Kernels.TopK.X4

/-! # The exact rounds' trees -/

namespace Lachesis.TopK
open Front
variable {k : KLaunch} {d : KDecoded}

/-- What the rescan keeps: the length, the whole fours, the thread's last score, and how far the thread's first score is from the last of the whole fours, in scores and in its vectors. -/
structure Ck where
  (F L mm tl e f : Nat)

/-- One vector's way, its address at hand. -/
def quadA (E : Nat → Nat → Tree → Tree) (A i : Nat) (X : Tree) : Tree := .act (.ld (.sp .global) 4 2 A) fun v =>
  E i (tk (AluOp.apply (.shl 32) [v.getD 0 0, 16])) (E (i + 1) (tk (AluOp.apply (.and 32) [v.getD 0 0, 4294901760])) (E (i + 2) (tk (AluOp.apply (.shl 32) [v.getD 1 0, 16])) (E (i + 3) (tk (AluOp.apply (.and 32) [v.getD 1 0, 4294901760])) X)))

section
variable {t : Thread k}
abbrev ha1 (K : Nat) : Nat := AluOp.apply (.and 32) [AluOp.apply (.shr 32 false) [K, 19], 8188]
abbrev ha2 (K : Nat) : Nat := AluOp.apply (.and 32) [AluOp.apply (.shr 32 false) [K, 8], 8188]
abbrev ha3 (K : Nat) : Nat := AluOp.apply (.and 32) [AluOp.apply (.shl 32) [K, 2], 4092]
abbrev adr0 (b x : Nat) : Nat := dis 32 (AluOp.apply (.add 32) [b, x]) 0
noncomputable abbrev z4 (t : Thread k) : Nat := AluOp.apply (.add 32) [v50 k t, v54 k t]

/-- The pointer of the loop by twos, a vector ahead of score `i`. -/
noncomputable def ptr2 (t : Thread k) (i : Nat) : Nat := AluOp.apply (.add 64) [AluOp.apply (.add 64) [AluOp.apply (.add 64) [AluOp.apply (.mulWide 32 false) [i, 2], v42 k t], v9 k t], 8192]
/-- A thread's vectors: the first by itself if their number is odd, then the loop `R` by twos. -/
noncomputable def runT (t : Thread k) (E : Nat → Nat → Tree → Tree) (c : Ck) (R : Nat → Nat → Tree) (X : Tree) : Tree :=
  let two (i : Nat) : Tree := br (AluOp.apply (.setp .eq 32 false) [c.f, 0]) (R i (ptr2 t i)) X
  br (AluOp.apply (.setp .ge 32 false) [v54 k t, c.mm]) (br (neU (AluOp.apply (.and 32) [c.e, 4096]) 0) (quadA E (dis 64 (v57 k t) 0) (v54 k t) (two (v76 k t))) (two (v54 k t))) X

theorem two_br {c a b : Nat} (X : Tree) : br c (bump a (bump b X)) X = br c (bump a (br c (bump b X) X)) (br c (bump b X) X) := by
  unfold br; split <;> rfl

/-! ## The first round -/

noncomputable def r20995 (t : Thread k) (c : Ck) (p : Nat) : Tree := T20995 (t := t) c.F c.L c.L c.mm c.tl c.e c.f 1023 1 1 1 0 p
noncomputable def r20748 (t : Thread k) (c : Ck) (p : Nat) : Tree := T20748 (t := t) c.F c.L c.L c.mm c.tl c.e c.f 1023 1 1 1 0 p
noncomputable def r20650 (t : Thread k) (c : Ck) (p n i b : Nat) : Tree := T20650 (t := t) c.F n c.L c.L c.mm c.tl c.e c.f 1023 1 1 1 0 p i b
noncomputable def r21052 (t : Thread k) (c : Ck) : Tree := T21052 (t := t) c.F c.L c.L c.mm c.tl c.e c.f 1023 1 1 1 0
theorem r20650_step (c : Ck) (p n i b : Nat) : r20650 t c p (n + 1) i b = .tau (quadA (cntT (fun _ => neU p 0) fun K => adr0 (win k t + 1280) (ha1 K)) (dis 64 b (-8192)) i (quadA (cntT (fun _ => neU p 0) fun K => adr0 (win k t + 1280) (ha1 K)) (dis 64 b 0) (i + 4096)
    (br (AluOp.apply (.setp .lt 32 false) [ad i 8192, c.mm]) (r20748 t c p) (r20650 t c p n (ad i 8192) (AluOp.apply (.add 64) [b, 16384]))))) := by
  unfold quadA cntT
  simp only [← two_br]
  rfl
theorem r20580 (c : Ck) (n a i : Nat) : T20580 (t := t) c.F (n + 1) c.L c.L c.mm c.tl c.e c.f 1023 1 1 1 0 a i = .tau (.act (.st (.sp .shared) 4 (dis 32 a 0) [0]) fun _ => br (AluOp.apply (.setp .lt 32 false) [i, 1024])
    (.act (.bar 535) fun _ => .act (.ld (.sp .shared) 4 1 (win k t + 9600)) fun a => runT t (cntT (fun _ => neU (a.getD 0 0) 0) fun K => adr0 (win k t + 1280) (ha1 K)) c (r20650 t c (a.getD 0 0) c.F) (r20748 t c (a.getD 0 0)))
    (T20580 (t := t) c.F n c.L c.L c.mm c.tl c.e c.f 1023 1 1 1 0 (ad a 4096) (ad i 1024))) := by
  unfold runT quadA cntT
  simp only [← two_br]
  rfl
theorem r20748_eq (c : Ck) (p s : Nat) (hs : v43 k t = s) (h1 : c.tl < 2 ^ 31) (h2 : c.L < 2 ^ 31) (hb : c.tl < c.L → s + 2 * c.tl < 2 ^ 64) : r20748 t c p = if c.tl < c.L then .act (.ld (.sp .global) 2 1 (s + 2 * c.tl)) fun a => cntT (fun _ => neU p 0) (fun K => adr0 (win k t + 1280) (ha1 K)) c.tl (tk (AluOp.apply (.shl 32) [a.getD 0 0, 16])) (r20995 t c p) else r20995 t c p := by
  have e2 (h : c.tl < c.L) : dis 64 (AluOp.apply (.add 64) [v43 k t, AluOp.apply (.mulWide 32 false) [c.tl, 2]]) 0 = s + 2 * c.tl := by
    have := hb h; rw [hs, a_add64, a_mulWide, Nat.mod_eq_of_lt (show c.tl < 2 ^ 32 by omega), dis0 (Nat.mod_lt _ (by decide))]; omega
  unfold r20748 T20748
  rw [c_le h2 h1, br_ind]
  by_cases h : c.tl < c.L
  · rw [ite_eq_right (by omega), ite_eq_left h, br_pos (w := AluOp.apply (.setp .lt 32 false) [1023, 7168]) (by decide)]
    unfold T20879
    rw [br_pos (w := AluOp.apply (.setp .lt 32 false) [1, 4]) (by decide)]
    unfold T20942
    rw [br_pos (w := AluOp.apply (.setp .eq 32 false) [0, 0]) (by decide)]
    unfold T20979
    rw [e2 h]; rfl
  · rw [ite_eq_left (by omega), ite_eq_right h]; rfl
theorem r20995_next (c : Ck) (p : Nat) : (r20995 t c p).next [] = sumT t 956 959 962 965 968 (v393 k t) (v398 k t) (v403 k t) (v408 k t) (v413 k t) (v416 k t) fun a0 a1 r x5 => T21025 (t := t) c.F c.L c.L c.mm c.tl c.e c.f 1023 1 1 1 0 p a0 a1 r x5 := by
  unfold r20995 T20995; rfl
theorem T21025_next (c : Ck) (p a0 a1 r x5 : Nat) : (T21025 (t := t) c.F c.L c.L c.mm c.tl c.e c.f 1023 1 1 1 0 p a0 a1 r x5).next [] = pivT t 977 978 (v70898 k t) (AluOp.apply (.or 32) [AluOp.apply (.or 32) [v70911 k t, p], 2097152]) (AluOp.apply (.or 32) [v70911 k t, p]) a0 a1 r x5 (r21052 t c) := by
  unfold T21025; rfl

/-! ## The second round -/

noncomputable def r21513 (t : Thread k) (c : Ck) (p : Nat) : Tree := T21513 (t := t) c.F c.L c.L c.mm c.tl c.e c.f 1023 1 1 1 0 p
noncomputable def r21251 (t : Thread k) (c : Ck) (p : Nat) : Tree := T21251 (t := t) c.F c.L c.L c.mm c.tl c.e c.f 1023 1 1 1 0 p
noncomputable def r21133 (t : Thread k) (c : Ck) (p n i b : Nat) : Tree := T21133 (t := t) c.F n c.L c.L c.mm c.tl c.e c.f 1023 1 1 1 0 p i b
noncomputable def r21567 (t : Thread k) (c : Ck) : Tree := T21567 (t := t) c.F c.L c.L c.mm c.tl c.e c.f 1023 1 1 1 0
theorem r21133_step (c : Ck) (p n i b : Nat) : r21133 t c p (n + 1) i b = .tau (quadA (cntT (fun K => neU (AluOp.apply (.and 32) [K, 4292870144]) p) fun K => adr0 (win k t + 1280) (ha2 K)) (dis 64 b (-8192)) i (quadA (cntT (fun K => neU (AluOp.apply (.and 32) [K, 4292870144]) p) fun K => adr0 (win k t + 1280) (ha2 K)) (dis 64 b 0) (i + 4096)
    (br (AluOp.apply (.setp .lt 32 false) [ad i 8192, c.mm]) (r21251 t c p) (r21133 t c p n (ad i 8192) (AluOp.apply (.add 64) [b, 16384]))))) := by
  unfold quadA cntT
  rfl
theorem r21052_next (c : Ck) : (r21052 t c).next [] = T21055 (t := t) c.F c.F c.L c.L c.mm c.tl c.e c.f 1023 1 1 1 0 (z4 t) (v2 k t) := by unfold r21052 T21052; rfl
theorem r21055 (c : Ck) (n a i : Nat) : T21055 (t := t) c.F (n + 1) c.L c.L c.mm c.tl c.e c.f 1023 1 1 1 0 a i = .tau (.act (.st (.sp .shared) 4 (dis 32 a 0) [0]) fun _ => br (AluOp.apply (.setp .lt 32 false) [i, 1024])
    (.act (.bar 1010) fun _ => .act (.ld (.sp .shared) 4 1 (win k t + 9600)) fun a => runT t (cntT (fun K => neU (AluOp.apply (.and 32) [K, 4292870144]) (a.getD 0 0)) fun K => adr0 (win k t + 1280) (ha2 K)) c (r21133 t c (a.getD 0 0) c.F) (r21251 t c (a.getD 0 0)))
    (T21055 (t := t) c.F n c.L c.L c.mm c.tl c.e c.f 1023 1 1 1 0 (ad a 4096) (ad i 1024))) := by
  unfold runT quadA cntT
  rfl
theorem r21251_eq (c : Ck) (p s : Nat) (hs : v43 k t = s) (h1 : c.tl < 2 ^ 31) (h2 : c.L < 2 ^ 31) (hb : c.tl < c.L → s + 2 * c.tl < 2 ^ 64) : r21251 t c p = if c.tl < c.L then .act (.ld (.sp .global) 2 1 (s + 2 * c.tl)) fun a => cntT (fun K => neU (AluOp.apply (.and 32) [K, 4292870144]) p) (fun K => adr0 (win k t + 1280) (ha2 K)) c.tl (tk (AluOp.apply (.shl 32) [a.getD 0 0, 16])) (r21513 t c p) else r21513 t c p := by
  have e2 (h : c.tl < c.L) : dis 64 (AluOp.apply (.add 64) [v43 k t, AluOp.apply (.mulWide 32 false) [c.tl, 2]]) 0 = s + 2 * c.tl := by
    have := hb h; rw [hs, a_add64, a_mulWide, Nat.mod_eq_of_lt (show c.tl < 2 ^ 32 by omega), dis0 (Nat.mod_lt _ (by decide))]; omega
  unfold r21251 T21251
  rw [c_le h2 h1, br_ind]
  by_cases h : c.tl < c.L
  · rw [ite_eq_right (by omega), ite_eq_left h, br_pos (w := AluOp.apply (.setp .lt 32 false) [1023, 7168]) (by decide)]
    unfold T21390
    rw [br_pos (w := AluOp.apply (.setp .lt 32 false) [1, 4]) (by decide)]
    unfold T21457
    rw [br_pos (w := AluOp.apply (.setp .eq 32 false) [0, 0]) (by decide)]
    unfold T21496
    rw [e2 h]; rfl
  · rw [ite_eq_left (by omega), ite_eq_right h]; rfl
theorem r21513_next (c : Ck) (p : Nat) : (r21513 t c p).next [] = sumT t 1471 1474 1477 1480 1483 (v393 k t) (v398 k t) (v403 k t) (v408 k t) (v413 k t) (v416 k t) fun a0 a1 r x5 => T21540 (t := t) c.F c.L c.L c.mm c.tl c.e c.f 1023 1 1 1 0 p a0 a1 r x5 := by
  unfold r21513 T21513; rfl
theorem T21540_next (c : Ck) (p a0 a1 r x5 : Nat) : (T21540 (t := t) c.F c.L c.L c.mm c.tl c.e c.f 1023 1 1 1 0 p a0 a1 r x5).next [] = pivT t 1492 1493 (v70898 k t) (AluOp.apply (.or 32) [AluOp.apply (.or 32) [v71374 k t, p], 1024]) (AluOp.apply (.or 32) [v71374 k t, p]) a0 a1 r x5 (r21567 t c) := by
  unfold T21540; rfl

/-! ## The third round -/

noncomputable def r22027 (t : Thread k) (c : Ck) (p : Nat) : Tree := T22027 (t := t) c.F c.L c.L c.mm c.tl 1023 1 p
noncomputable def r21765 (t : Thread k) (c : Ck) (p : Nat) : Tree := T21765 (t := t) c.F c.L c.L c.mm c.tl 1023 1 1 1 0 p
noncomputable def r21647 (t : Thread k) (c : Ck) (p n i b : Nat) : Tree := T21647 (t := t) c.F n c.L c.L c.mm c.tl 1023 1 1 1 0 p i b
noncomputable def r22079 (t : Thread k) (c : Ck) : Tree := T22079 (t := t) c.F c.L c.L c.mm c.tl 1023 1
theorem r21647_step (c : Ck) (p n i b : Nat) : r21647 t c p (n + 1) i b = .tau (quadA (cntT (fun K => neU (AluOp.apply (.and 32) [K, 4294966272]) p) fun K => adr0 (win k t + 1280) (ha3 K)) (dis 64 b (-8192)) i (quadA (cntT (fun K => neU (AluOp.apply (.and 32) [K, 4294966272]) p) fun K => adr0 (win k t + 1280) (ha3 K)) (dis 64 b 0) (i + 4096)
    (br (AluOp.apply (.setp .lt 32 false) [ad i 8192, c.mm]) (r21765 t c p) (r21647 t c p n (ad i 8192) (AluOp.apply (.add 64) [b, 16384]))))) := by
  unfold quadA cntT
  rfl
theorem r21567_next (c : Ck) : (r21567 t c).next [] = T21569 (t := t) c.F c.F c.L c.L c.mm c.tl c.e c.f 1023 1 1 1 0 (z4 t) (v2 k t) := by unfold r21567 T21567; rfl
theorem r21569 (c : Ck) (n a i : Nat) : T21569 (t := t) c.F (n + 1) c.L c.L c.mm c.tl c.e c.f 1023 1 1 1 0 a i = .tau (.act (.st (.sp .shared) 4 (dis 32 a 0) [0]) fun _ => br (AluOp.apply (.setp .lt 32 false) [i, 1024])
    (.act (.bar 1524) fun _ => .act (.ld (.sp .shared) 4 1 (win k t + 9600)) fun a => runT t (cntT (fun K => neU (AluOp.apply (.and 32) [K, 4294966272]) (a.getD 0 0)) fun K => adr0 (win k t + 1280) (ha3 K)) c (r21647 t c (a.getD 0 0) c.F) (r21765 t c (a.getD 0 0)))
    (T21569 (t := t) c.F n c.L c.L c.mm c.tl c.e c.f 1023 1 1 1 0 (ad a 4096) (ad i 1024))) := by
  unfold runT quadA cntT
  rfl
theorem r21765_eq (c : Ck) (p s : Nat) (hs : v43 k t = s) (h1 : c.tl < 2 ^ 31) (h2 : c.L < 2 ^ 31) (hb : c.tl < c.L → s + 2 * c.tl < 2 ^ 64) : r21765 t c p = if c.tl < c.L then .act (.ld (.sp .global) 2 1 (s + 2 * c.tl)) fun a => cntT (fun K => neU (AluOp.apply (.and 32) [K, 4294966272]) p) (fun K => adr0 (win k t + 1280) (ha3 K)) c.tl (tk (AluOp.apply (.shl 32) [a.getD 0 0, 16])) (r22027 t c p) else r22027 t c p := by
  have e2 (h : c.tl < c.L) : dis 64 (AluOp.apply (.add 64) [v43 k t, AluOp.apply (.mulWide 32 false) [c.tl, 2]]) 0 = s + 2 * c.tl := by
    have := hb h; rw [hs, a_add64, a_mulWide, Nat.mod_eq_of_lt (show c.tl < 2 ^ 32 by omega), dis0 (Nat.mod_lt _ (by decide))]; omega
  unfold r21765 T21765
  rw [c_le h2 h1, br_ind]
  by_cases h : c.tl < c.L
  · rw [ite_eq_right (by omega), ite_eq_left h, br_pos (w := AluOp.apply (.setp .lt 32 false) [1023, 7168]) (by decide)]
    unfold T21904
    rw [br_pos (w := AluOp.apply (.setp .lt 32 false) [1, 4]) (by decide)]
    unfold T21971
    rw [br_pos (w := AluOp.apply (.setp .eq 32 false) [0, 0]) (by decide)]
    unfold T22010
    rw [e2 h]; rfl
  · rw [ite_eq_left (by omega), ite_eq_right h]; rfl
theorem r22027_next (c : Ck) (p : Nat) : (r22027 t c p).next [] = sumT t 1985 1988 1991 1994 1997 (v393 k t) (v398 k t) (v403 k t) (v408 k t) (v413 k t) (v416 k t) fun a0 a1 r x5 => T22054 (t := t) c.F c.L c.L c.mm c.tl 1023 1 p a0 a1 r x5 := by
  unfold r22027 T22027; rfl
theorem T22054_next (c : Ck) (p a0 a1 r x5 : Nat) : (T22054 (t := t) c.F c.L c.L c.mm c.tl 1023 1 p a0 a1 r x5).next [] = pivT t 2006 2007 (v70898 k t) (AluOp.apply (.or 32) [v3587 k t, p]) (AluOp.apply (.or 32) [v1342 k t, p]) a0 a1 r x5 (r22079 t c) := by
  unfold T22054; rfl
end
end Lachesis.TopK
