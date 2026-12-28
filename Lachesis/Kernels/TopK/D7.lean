import Kernels.TopK.D6

/-! # The scatter of a long row's block: the trees -/

namespace Lachesis.TopK
open Front
variable {k : KLaunch} {d : KDecoded}

/-- A score's turn in the scatter: in a higher bin it is chosen, its place stored at the ticket, which nothing in the text bounds; in the bin at the margin it is kept with its bits, if there is room. `f` bends the first ticket. -/
def sT (f : Nat → Nat) (z b0 bn p v : Nat) (X : Tree) : Tree :=
  br (ind (bn ≤ b0)) (.act (.atom (.alu (.add 32)) (z + 128) 1) fun y => .act (.st (.sp .shared) 4 (dis 32 (AluOp.apply (.add 32) [z, AluOp.apply (.shl 32) [f (y.getD 0 0), 2]]) 148096) [p]) fun _ => X)
    (br (ind (¬bn = b0)) (.act (.atom (.alu (.add 32)) (z + 256) 1) fun y => br (gtU (y.getD 0 0) 2047) (.act (.st (.sp .shared) 4 (dis 32 (AluOp.apply (.add 32) [z, AluOp.apply (.shl 32) [y.getD 0 0, 3]]) 528) [p, v]) fun _ => X) X) X)
/-- The bits kept of the `e`-th score of a word. -/
def sv3 (e u : Nat) : Nat := if e = 0 then AluOp.apply (.shl 32) [u, 16] else AluOp.apply (.and 32) [u, 4294901760]
/-- The turn as the visits of a stage have it: `s0` is the stage's first place. -/
def sE (f : Nat → Nat) (z b0 s0 q e j u K : Nat) (X : Tree) : Tree := sT f z b0 (cb e K) (s0 + 2048 * j + 2 * q + e) (sv3 e u) X

theorem and_lt32 (x y : Nat) : AluOp.apply (.and 32) [x, y] < 2 ^ 32 := by rw [a_and]; exact Nat.mod_lt _ (by decide)
theorem shr_lt32 (x y : Nat) : AluOp.apply (.shr 32 false) [x, y] < 2 ^ 32 := by
  rw [a_shr, Nat.shiftRight_eq_div_pow]; exact (Nat.div_le_self _ _).trans_lt (Nat.mod_lt _ (by decide))

section
variable {t : Thread k}
theorem turn_le {bn b0 p v : Nat} {X : Tree} (h1 : bn < 2 ^ 32) :
    br (AluOp.apply (.setp .le 32 false) [bn, b0]) (.act (.atom (.alu (.add 32)) (win k t + 1408) 1) fun y => .act (.st (.sp .shared) 4 (dis 32 (AluOp.apply (.add 32) [win k t + 1280, AluOp.apply (.shl 32) [y.getD 0 0, 2]]) 148096) [p]) fun _ => X)
      (br (AluOp.apply (.setp .ne 32 false) [bn, b0]) (.act (.atom (.alu (.add 32)) (win k t + 1536) 1) fun y => br (AluOp.apply (.setp .gt 32 false) [y.getD 0 0, 2047]) (.act (.st (.sp .shared) 4 (dis 32 (AluOp.apply (.add 32) [win k t + 1280, AluOp.apply (.shl 32) [y.getD 0 0, 3]]) 528) [p, v]) fun _ => X) X) X) = sT id (win k t + 1280) (b0 % 2 ^ 32) bn p v X := by
  rw [a_leu, a_ne, Nat.mod_eq_of_lt h1]; rfl
theorem turn_gt {bn b0 p v : Nat} {X : Tree} (h1 : bn < 2 ^ 32) :
    br (AluOp.apply (.setp .gt 32 false) [bn, b0]) (br (AluOp.apply (.setp .ne 32 false) [bn, b0]) (.act (.atom (.alu (.add 32)) (win k t + 1536) 1) fun y => br (AluOp.apply (.setp .gt 32 false) [y.getD 0 0, 2047]) (.act (.st (.sp .shared) 4 (dis 32 (AluOp.apply (.add 32) [win k t + 1280, AluOp.apply (.shl 32) [y.getD 0 0, 3]]) 528) [p, v]) fun _ => X) X) X)
      (.act (.atom (.alu (.add 32)) (win k t + 1408) 1) fun y => .act (.st (.sp .shared) 4 (dis 32 (AluOp.apply (.add 32) [win k t + 1280, AluOp.apply (.shl 32) [y.getD 0 0, 2]]) 148096) [p]) fun _ => X) = sT id (win k t + 1280) (b0 % 2 ^ 32) bn p v X := by
  rw [← turn_le h1]; exact (br_flip _ _).symm

set_option maxRecDepth 100000 in
theorem T2195_eq {F m L n g b0 i : Nat} : T2195 (t := t) F (m + 1) L n g b0 i = .tau (br (AluOp.apply (.setp .ge 32 false) [v1342 k t, (AluOp.apply (.min 32 false) [AluOp.apply (.sub 32) [n, AluOp.apply (.shl 32) [i, 14]], 16384])]) (.act (.ld (.sp .shared) 4 1 (dis 32 (AluOp.apply (.add 32) [AluOp.apply (.add 32) [v50 k t, AluOp.apply (.shl 32) [i, 15]], v54 k t]) 17024)) fun u => kT (u.getD 0 0) fun K =>
    sT id (win k t + 1280) (b0 % 2 ^ 32) (AluOp.apply (.and 32) [AluOp.apply (.shr 32 false) [K, 6], 1023]) (AluOp.apply (.add 32) [v1342 k t, AluOp.apply (.shl 32) [i, 14]]) (AluOp.apply (.shl 32) [u.getD 0 0, 16]) (T2243 (t := t) F (T2195 (t := t) F m) L n g b0 i (AluOp.apply (.min 32 false) [AluOp.apply (.sub 32) [n, AluOp.apply (.shl 32) [i, 14]], 16384]) (AluOp.apply (.add 32) [AluOp.apply (.add 32) [v50 k t, AluOp.apply (.shl 32) [i, 15]], v54 k t]) (AluOp.apply (.and 32) [u.getD 0 0, 4294901760]) (AluOp.apply (.shr 32 false) [K, 22]) (AluOp.apply (.add 32) [v1342 k t, AluOp.apply (.shl 32) [i, 14]]))) (T2683 (t := t) F (T2195 (t := t) F m) L n g b0 i)) :=
  congrArg Tree.tau (congrArg₂ (br _) (congrArg (Tree.act _) (funext fun u => congrArg (Tree.act _) (funext fun _ => congrArg (Tree.act _) (funext fun _ => congrArg (Tree.act _) (funext fun _ => congrArg (Tree.act _) (funext fun _ => turn_le (and_lt32 _ _))))))) rfl)

set_option maxRecDepth 100000 in
theorem T2243_eq {rc : Nat → Nat → Nat → Nat → Nat → Tree} {F L n g b0 i r1711 r1717 r1720 r1737 r1738 : Nat} (hbn : r1737 < 2 ^ 32) : T2243 (t := t) F rc L n g b0 i r1711 r1717 r1720 r1737 r1738 = br (AluOp.apply (.setp .ge 32 false) [v1693 k t, r1711]) (sT id (win k t + 1280) (b0 % 2 ^ 32) r1737 (AluOp.apply (.add 32) [r1738, 1]) r1720 (T2263 (t := t) F rc L n g b0 i r1711 r1717 r1738)) (T2263 (t := t) F rc L n g b0 i r1711 r1717 r1738) :=
  congrArg₂ (br _) (turn_le hbn) rfl

set_option maxRecDepth 100000 in
theorem T2263_eq {rc : Nat → Nat → Nat → Nat → Nat → Tree} {F L n g b0 i r1711 r1717 r1738 : Nat} : T2263 (t := t) F rc L n g b0 i r1711 r1717 r1738 = br (AluOp.apply (.setp .ge 32 false) [v1343 k t, r1711]) (.act (.ld (.sp .shared) 4 1 (dis 32 r1717 21120)) fun u => kT (u.getD 0 0) fun K =>
    sT id (win k t + 1280) (b0 % 2 ^ 32) (AluOp.apply (.and 32) [AluOp.apply (.shr 32 false) [K, 6], 1023]) (AluOp.apply (.add 32) [r1738, 2048]) (AluOp.apply (.shl 32) [u.getD 0 0, 16]) (T2303 (t := t) F rc L n g b0 i r1711 r1717 (AluOp.apply (.and 32) [u.getD 0 0, 4294901760]) (AluOp.apply (.shr 32 false) [K, 22]) (AluOp.apply (.add 32) [r1738, 2048]))) (T2683 (t := t) F rc L n g b0 i) :=
  congrArg₂ (br _) (congrArg (Tree.act _) (funext fun u => congrArg (Tree.act _) (funext fun _ => congrArg (Tree.act _) (funext fun _ => congrArg (Tree.act _) (funext fun _ => congrArg (Tree.act _) (funext fun _ => turn_gt (and_lt32 _ _))))))) rfl

set_option maxRecDepth 100000 in
theorem T2303_eq {rc : Nat → Nat → Nat → Nat → Nat → Tree} {F L n g b0 i r1711 r1717 r1766 r1783 r1784 : Nat} (hbn : r1783 < 2 ^ 32) : T2303 (t := t) F rc L n g b0 i r1711 r1717 r1766 r1783 r1784 = br (AluOp.apply (.setp .ge 32 false) [v1695 k t, r1711]) (sT id (win k t + 1280) (b0 % 2 ^ 32) r1783 (AluOp.apply (.add 32) [r1784, 1]) r1766 (T2323 (t := t) F rc L n g b0 i r1711 r1717 r1784)) (T2323 (t := t) F rc L n g b0 i r1711 r1717 r1784) :=
  congrArg₂ (br _) (turn_gt hbn) rfl

set_option maxRecDepth 100000 in
theorem T2323_eq {rc : Nat → Nat → Nat → Nat → Nat → Tree} {F L n g b0 i r1711 r1717 r1784 : Nat} : T2323 (t := t) F rc L n g b0 i r1711 r1717 r1784 = br (AluOp.apply (.setp .ge 32 false) [v1344 k t, r1711]) (.act (.ld (.sp .shared) 4 1 (dis 32 r1717 25216)) fun u => kT (u.getD 0 0) fun K =>
    sT id (win k t + 1280) (b0 % 2 ^ 32) (AluOp.apply (.and 32) [AluOp.apply (.shr 32 false) [K, 6], 1023]) (AluOp.apply (.add 32) [r1784, 2048]) (AluOp.apply (.shl 32) [u.getD 0 0, 16]) (T2363 (t := t) F rc L n g b0 i r1711 r1717 r1784 (AluOp.apply (.and 32) [u.getD 0 0, 4294901760]) (AluOp.apply (.shr 32 false) [K, 22]))) (T2683 (t := t) F rc L n g b0 i) :=
  congrArg₂ (br _) (congrArg (Tree.act _) (funext fun u => congrArg (Tree.act _) (funext fun _ => congrArg (Tree.act _) (funext fun _ => congrArg (Tree.act _) (funext fun _ => congrArg (Tree.act _) (funext fun _ => turn_gt (and_lt32 _ _))))))) rfl

set_option maxRecDepth 100000 in
theorem T2363_eq {rc : Nat → Nat → Nat → Nat → Nat → Tree} {F L n g b0 i r1711 r1717 r1784 r1812 r1829 : Nat} (hbn : r1829 < 2 ^ 32) : T2363 (t := t) F rc L n g b0 i r1711 r1717 r1784 r1812 r1829 = br (AluOp.apply (.setp .ge 32 false) [v1697 k t, r1711]) (sT id (win k t + 1280) (b0 % 2 ^ 32) r1829 (AluOp.apply (.add 32) [r1784, 2049]) r1812 (T2383 (t := t) F rc L n g b0 i r1711 r1717 r1784)) (T2383 (t := t) F rc L n g b0 i r1711 r1717 r1784) :=
  congrArg₂ (br _) (turn_gt hbn) rfl

set_option maxRecDepth 100000 in
theorem T2383_eq {rc : Nat → Nat → Nat → Nat → Nat → Tree} {F L n g b0 i r1711 r1717 r1784 : Nat} : T2383 (t := t) F rc L n g b0 i r1711 r1717 r1784 = br (AluOp.apply (.setp .ge 32 false) [v1345 k t, r1711]) (.act (.ld (.sp .shared) 4 1 (dis 32 r1717 29312)) fun u => kT (u.getD 0 0) fun K =>
    sT id (win k t + 1280) (b0 % 2 ^ 32) (AluOp.apply (.and 32) [AluOp.apply (.shr 32 false) [K, 6], 1023]) (AluOp.apply (.add 32) [r1784, 4096]) (AluOp.apply (.shl 32) [u.getD 0 0, 16]) (T2423 (t := t) F rc L n g b0 i r1711 r1717 r1784 (AluOp.apply (.and 32) [u.getD 0 0, 4294901760]) (AluOp.apply (.shr 32 false) [K, 22]))) (T2683 (t := t) F rc L n g b0 i) :=
  congrArg₂ (br _) (congrArg (Tree.act _) (funext fun u => congrArg (Tree.act _) (funext fun _ => congrArg (Tree.act _) (funext fun _ => congrArg (Tree.act _) (funext fun _ => congrArg (Tree.act _) (funext fun _ => turn_gt (and_lt32 _ _))))))) rfl

set_option maxRecDepth 100000 in
theorem T2423_eq {rc : Nat → Nat → Nat → Nat → Nat → Tree} {F L n g b0 i r1711 r1717 r1784 r1858 r1875 : Nat} (hbn : r1875 < 2 ^ 32) : T2423 (t := t) F rc L n g b0 i r1711 r1717 r1784 r1858 r1875 = br (AluOp.apply (.setp .ge 32 false) [v1699 k t, r1711]) (sT id (win k t + 1280) (b0 % 2 ^ 32) r1875 (AluOp.apply (.add 32) [r1784, 4097]) r1858 (T2443 (t := t) F rc L n g b0 i r1711 r1717 r1784)) (T2443 (t := t) F rc L n g b0 i r1711 r1717 r1784) :=
  congrArg₂ (br _) (turn_gt hbn) rfl

set_option maxRecDepth 100000 in
theorem T2443_eq {rc : Nat → Nat → Nat → Nat → Nat → Tree} {F L n g b0 i r1711 r1717 r1784 : Nat} : T2443 (t := t) F rc L n g b0 i r1711 r1717 r1784 = br (AluOp.apply (.setp .ge 32 false) [v1346 k t, r1711]) (.act (.ld (.sp .shared) 4 1 (dis 32 r1717 33408)) fun u => kT (u.getD 0 0) fun K =>
    sT id (win k t + 1280) (b0 % 2 ^ 32) (AluOp.apply (.and 32) [AluOp.apply (.shr 32 false) [K, 6], 1023]) (AluOp.apply (.add 32) [r1784, 6144]) (AluOp.apply (.shl 32) [u.getD 0 0, 16]) (T2483 (t := t) F rc L n g b0 i r1711 r1717 r1784 (AluOp.apply (.and 32) [u.getD 0 0, 4294901760]) (AluOp.apply (.shr 32 false) [K, 22]))) (T2683 (t := t) F rc L n g b0 i) :=
  congrArg₂ (br _) (congrArg (Tree.act _) (funext fun u => congrArg (Tree.act _) (funext fun _ => congrArg (Tree.act _) (funext fun _ => congrArg (Tree.act _) (funext fun _ => congrArg (Tree.act _) (funext fun _ => turn_gt (and_lt32 _ _))))))) rfl

set_option maxRecDepth 100000 in
theorem T2483_eq {rc : Nat → Nat → Nat → Nat → Nat → Tree} {F L n g b0 i r1711 r1717 r1784 r1904 r1921 : Nat} (hbn : r1921 < 2 ^ 32) : T2483 (t := t) F rc L n g b0 i r1711 r1717 r1784 r1904 r1921 = br (AluOp.apply (.setp .ge 32 false) [v1701 k t, r1711]) (sT id (win k t + 1280) (b0 % 2 ^ 32) r1921 (AluOp.apply (.add 32) [r1784, 6145]) r1904 (T2503 (t := t) F rc L n g b0 i r1711 r1717 r1784)) (T2503 (t := t) F rc L n g b0 i r1711 r1717 r1784) :=
  congrArg₂ (br _) (turn_gt hbn) rfl

set_option maxRecDepth 100000 in
theorem T2503_eq {rc : Nat → Nat → Nat → Nat → Nat → Tree} {F L n g b0 i r1711 r1717 r1784 : Nat} : T2503 (t := t) F rc L n g b0 i r1711 r1717 r1784 = br (AluOp.apply (.setp .ge 32 false) [v1347 k t, r1711]) (.act (.ld (.sp .shared) 4 1 (dis 32 r1717 37504)) fun u => kT (u.getD 0 0) fun K =>
    sT id (win k t + 1280) (b0 % 2 ^ 32) (AluOp.apply (.and 32) [AluOp.apply (.shr 32 false) [K, 6], 1023]) (AluOp.apply (.add 32) [r1784, 8192]) (AluOp.apply (.shl 32) [u.getD 0 0, 16]) (T2543 (t := t) F rc L n g b0 i r1711 r1717 r1784 (AluOp.apply (.and 32) [u.getD 0 0, 4294901760]) (AluOp.apply (.shr 32 false) [K, 22]))) (T2683 (t := t) F rc L n g b0 i) :=
  congrArg₂ (br _) (congrArg (Tree.act _) (funext fun u => congrArg (Tree.act _) (funext fun _ => congrArg (Tree.act _) (funext fun _ => congrArg (Tree.act _) (funext fun _ => congrArg (Tree.act _) (funext fun _ => turn_gt (and_lt32 _ _))))))) rfl

set_option maxRecDepth 100000 in
theorem T2543_eq {rc : Nat → Nat → Nat → Nat → Nat → Tree} {F L n g b0 i r1711 r1717 r1784 r1950 r1967 : Nat} (hbn : r1967 < 2 ^ 32) : T2543 (t := t) F rc L n g b0 i r1711 r1717 r1784 r1950 r1967 = br (AluOp.apply (.setp .ge 32 false) [v1703 k t, r1711]) (sT id (win k t + 1280) (b0 % 2 ^ 32) r1967 (AluOp.apply (.add 32) [r1784, 8193]) r1950 (T2563 (t := t) F rc L n g b0 i r1711 r1717 r1784)) (T2563 (t := t) F rc L n g b0 i r1711 r1717 r1784) :=
  congrArg₂ (br _) (turn_gt hbn) rfl

set_option maxRecDepth 100000 in
theorem T2563_eq {rc : Nat → Nat → Nat → Nat → Nat → Tree} {F L n g b0 i r1711 r1717 r1784 : Nat} : T2563 (t := t) F rc L n g b0 i r1711 r1717 r1784 = br (AluOp.apply (.setp .ge 32 false) [v1348 k t, r1711]) (.act (.ld (.sp .shared) 4 1 (dis 32 r1717 41600)) fun u => kT (u.getD 0 0) fun K =>
    sT id (win k t + 1280) (b0 % 2 ^ 32) (AluOp.apply (.and 32) [AluOp.apply (.shr 32 false) [K, 6], 1023]) (AluOp.apply (.add 32) [r1784, 10240]) (AluOp.apply (.shl 32) [u.getD 0 0, 16]) (T2603 (t := t) F rc L n g b0 i r1711 r1717 r1784 (AluOp.apply (.and 32) [u.getD 0 0, 4294901760]) (AluOp.apply (.shr 32 false) [K, 22]))) (T2683 (t := t) F rc L n g b0 i) :=
  congrArg₂ (br _) (congrArg (Tree.act _) (funext fun u => congrArg (Tree.act _) (funext fun _ => congrArg (Tree.act _) (funext fun _ => congrArg (Tree.act _) (funext fun _ => congrArg (Tree.act _) (funext fun _ => turn_gt (and_lt32 _ _))))))) rfl

set_option maxRecDepth 100000 in
theorem T2603_eq {rc : Nat → Nat → Nat → Nat → Nat → Tree} {F L n g b0 i r1711 r1717 r1784 r1996 r2013 : Nat} (hbn : r2013 < 2 ^ 32) : T2603 (t := t) F rc L n g b0 i r1711 r1717 r1784 r1996 r2013 = br (AluOp.apply (.setp .ge 32 false) [v1705 k t, r1711]) (sT id (win k t + 1280) (b0 % 2 ^ 32) r2013 (AluOp.apply (.add 32) [r1784, 10241]) r1996 (T2623 (t := t) F rc L n g b0 i r1711 r1717 r1784)) (T2623 (t := t) F rc L n g b0 i r1711 r1717 r1784) :=
  congrArg₂ (br _) (turn_gt hbn) rfl

set_option maxRecDepth 100000 in
theorem T2623_eq {rc : Nat → Nat → Nat → Nat → Nat → Tree} {F L n g b0 i r1711 r1717 r1784 : Nat} : T2623 (t := t) F rc L n g b0 i r1711 r1717 r1784 = br (AluOp.apply (.setp .ge 32 false) [v1349 k t, r1711]) (.act (.ld (.sp .shared) 4 1 (dis 32 r1717 45696)) fun u => kT (u.getD 0 0) fun K =>
    sT id (win k t + 1280) (b0 % 2 ^ 32) (AluOp.apply (.and 32) [AluOp.apply (.shr 32 false) [K, 6], 1023]) (AluOp.apply (.add 32) [r1784, 12288]) (AluOp.apply (.shl 32) [u.getD 0 0, 16]) (T2663 (t := t) F rc L n g b0 i r1711 r1784 (AluOp.apply (.and 32) [u.getD 0 0, 4294901760]) (AluOp.apply (.shr 32 false) [K, 22]))) (T2683 (t := t) F rc L n g b0 i) :=
  congrArg₂ (br _) (congrArg (Tree.act _) (funext fun u => congrArg (Tree.act _) (funext fun _ => congrArg (Tree.act _) (funext fun _ => congrArg (Tree.act _) (funext fun _ => congrArg (Tree.act _) (funext fun _ => turn_gt (and_lt32 _ _))))))) rfl

set_option maxRecDepth 100000 in
theorem T2663_eq {rc : Nat → Nat → Nat → Nat → Nat → Tree} {F L n g b0 i r1711 r1784 r2042 r2059 : Nat} (hbn : r2059 < 2 ^ 32) : T2663 (t := t) F rc L n g b0 i r1711 r1784 r2042 r2059 = br (AluOp.apply (.setp .ge 32 false) [v1707 k t, r1711]) (sT id (win k t + 1280) (b0 % 2 ^ 32) r2059 (AluOp.apply (.add 32) [r1784, 12289]) r2042 (T2683 (t := t) F rc L n g b0 i )) (T2683 (t := t) F rc L n g b0 i ) :=
  congrArg₂ (br _) (turn_gt hbn) rfl

theorem T2683_eq {rc : Nat → Nat → Nat → Nat → Nat → Tree} {F L n g b0 i : Nat} : T2683 (t := t) F rc L n g b0 i = br (AluOp.apply (.setp .ne 32 false) [AluOp.apply (.add 32) [i, 1], g]) (T2686 (t := t) F L) (rc L n g b0 (AluOp.apply (.add 32) [i, 1])) := rfl
end

/-- Two turns of a word, plainly. -/
theorem pair_eq {q r1 r2 z z' a0 a m off j n b0 s0 p0 p1 : Nat} {N1 : List Nat → Nat → Tree} {f : Nat → Nat} {X Y : Tree} (h1 : r1 = 2 * q + 2048 * j) (h2 : r2 = 2 * q + 2048 * j + 1) (hq : q < 1024) (hj : j < 8) (hm : m ≤ 16384) (hz : z' = z) (ho : dis 32 a off = a0 + 4096 * j) (hp0 : p0 = s0 + 2048 * j + 2 * q) (hp1 : p1 = p0 + 1)
    (hN : ∀ u K, N1 u K = br (AluOp.apply (.setp .ge 32 false) [r2, m]) (sT f z' b0 (AluOp.apply (.shr 32 false) [K, 22]) p1 (AluOp.apply (.and 32) [u.getD 0 0, 4294901760]) X) X) (hX : X = v8G (sE f z b0 s0 q) a0 q m Y n (j + 1)) :
    br (AluOp.apply (.setp .ge 32 false) [r1, m]) (.act (.ld (.sp .shared) 4 1 (dis 32 a off)) fun u => kT (u.getD 0 0) fun K => sT f z' b0 (AluOp.apply (.and 32) [AluOp.apply (.shr 32 false) [K, 6], 1023]) p0 (AluOp.apply (.shl 32) [u.getD 0 0, 16]) (N1 u K)) Y = v8G (sE f z b0 s0 q) a0 q m Y (n + 1) j := by
  subst hX hz
  rw [v8G, ho, a_geu, Nat.mod_eq_of_lt (show m < 2 ^ 32 by omega), Nat.mod_eq_of_lt (show r1 < 2 ^ 32 by omega), h1]
  refine congrArg₂ (br _) (congrArg (Tree.act _) (funext fun u => kT_congr fun K hK => ?_)) rfl
  have e1 : AluOp.apply (.and 32) [AluOp.apply (.shr 32 false) [K, 6], 1023] = cb 0 (K) := by
    rw [a_shr, Nat.mod_eq_of_lt hK, show Nat.min (6 % 2 ^ 32) 32 = 6 from rfl, Nat.shiftRight_eq_div_pow, a_and, show 1023 = 2 ^ 10 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    unfold cb cl; rw [ite_eq_left rfl]; omega
  have e2 : AluOp.apply (.shr 32 false) [K, 22] = cb 1 (K) := by
    rw [a_shr, Nat.mod_eq_of_lt hK, show Nat.min (22 % 2 ^ 32) 32 = 22 from rfl, Nat.shiftRight_eq_div_pow]; rfl
  rw [hN, e1, e2, a_geu, Nat.mod_eq_of_lt (show m < 2 ^ 32 by omega), Nat.mod_eq_of_lt (show r2 < 2 ^ 32 by omega), h2, hp1, hp0]
  rfl
end Lachesis.TopK
