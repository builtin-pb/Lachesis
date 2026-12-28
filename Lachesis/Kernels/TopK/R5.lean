import Kernels.TopK.R4
import Kernels.TopK.K8

/-! # The listed way: its trees -/

namespace Lachesis.TopK
open Front
noncomputable section
variable {k : KLaunch} {d : KDecoded}

/-- What the listed way needs of a thread's arguments: `E` places from the back of the list and `A` from its front, the pivot `pv`, `rm` wanted at it. -/
structure LsP where
  (s ob sb rm E A pv : Nat)

/-- A turn over the back list: the place at `a`, its score's key `K`; one is added to the count of those above the pivot, or of those at it. -/
def ctE (w : Nat) (c : LsP) (a : Nat) (X : Tree) : Tree := .act (.ld (.sp .shared) 4 1 (dis 32 a 0)) fun u => .act (.ld (.sp .global) 2 1 (dis 64 (AluOp.apply (.add 64) [c.sb, AluOp.apply (.mulWide 32 false) [AluOp.apply (.add 32) [c.s, u.getD 0 0], 2]]) 0)) fun v =>
  br (AluOp.apply (.setp .gt 32 false) [k16 (v.getD 0 0), c.pv]) (br (AluOp.apply (.setp .ne 32 false) [k16 (v.getD 0 0), c.pv]) (.act (.atom (.alu (.add 32)) (w + 1536) 1) fun _ => X) X) (.act (.atom (.alu (.add 32)) (w + 1408) 1) fun _ => X)
/-- The same turn at the end: the place goes to the output, after the block's front list, or after all that are above, by the ticket. -/
def tkE (w : Nat) (c : LsP) (H hb lb : Nat) (a : Nat) (X : Tree) : Tree := .act (.ld (.sp .shared) 4 1 (dis 32 a 0)) fun u => .act (.ld (.sp .global) 2 1 (dis 64 (AluOp.apply (.add 64) [c.sb, AluOp.apply (.mulWide 32 false) [AluOp.apply (.add 32) [u.getD 0 0, c.s], 2]]) 0)) fun v =>
  br (AluOp.apply (.setp .gt 32 false) [k16 (v.getD 0 0), c.pv]) (br (AluOp.apply (.setp .ne 32 false) [k16 (v.getD 0 0), c.pv]) (.act (.atom (.alu (.add 32)) (w + 1536) 1) fun y =>
      br (AluOp.apply (.or 1) [AluOp.apply (.setp .ge 32 false) [AluOp.apply (.add 32) [y.getD 0 0, H], c.rm], AluOp.apply (.setp .gt 32 false) [AluOp.apply (.add 32) [hb, y.getD 0 0], 2047]])
        (.act (.st (.sp .global) 4 (dis 64 (AluOp.apply (.add 64) [c.ob, AluOp.apply (.mulWide 32 false) [AluOp.apply (.add 32) [hb, y.getD 0 0], 4]]) 0) [AluOp.apply (.add 32) [u.getD 0 0, c.s]]) fun _ => X) X) X)
    (.act (.atom (.alu (.add 32)) (w + 1408) 1) fun y => br (AluOp.apply (.setp .gt 32 false) [AluOp.apply (.add 32) [lb, y.getD 0 0], 2047])
        (.act (.st (.sp .global) 4 (dis 64 (AluOp.apply (.add 64) [c.ob, AluOp.apply (.mulWide 32 false) [AluOp.apply (.add 32) [lb, y.getD 0 0], 4]]) 0) [AluOp.apply (.add 32) [u.getD 0 0, c.s]]) fun _ => X) X)
/-- A loop down the back list, a turn `E1` at each place. -/
def lpB (E1 : Nat → Tree → Tree) (X : Tree) : Nat → Nat → Nat → Tree
  | 0, _, _ => .more
  | m + 1, a, c => .tau (E1 a (br (AluOp.apply (.setp .ne 32 false) [AluOp.apply (.add 32) [c, 1], 0]) X (lpB E1 X m (AluOp.apply (.add 32) [a, 4294963200]) (AluOp.apply (.add 32) [c, 1]))))
/-- A thread's way over the back list of `E` places; `Md` is what follows its first loop, or takes its place. -/
def bkN (F w q E : Nat) (E1 : Nat → Tree → Tree) (Md : Nat → Tree) (X : Tree) : Tree :=
  let cn := AluOp.apply (.add 32) [E, AluOp.apply (.not 32) [q]]
  br (AluOp.apply (.setp .ge 32 false) [q, E]) (br (AluOp.apply (.setp .eq 32 false) [AluOp.apply (.and 32) [cn, 3072], 3072])
    (lpB E1 (Md (AluOp.apply (.or 32) [q, AluOp.apply (.and 32) [AluOp.apply (.shl 32) [AluOp.apply (.add 32) [AluOp.apply (.shr 32 false) [cn, 10], 1], 10], 3072]])) F (AluOp.apply (.add 32) [AluOp.apply (.sub 32) [w + 1280, AluOp.apply (.shl 32) [q, 2]], 156284]) (AluOp.apply (.neg 32) [AluOp.apply (.and 32) [AluOp.apply (.add 32) [AluOp.apply (.shr 32 false) [cn, 10], 1], 3]])) (Md q)) X

section
variable {t : Thread k}
/-- The trees by their lines. -/
def ls0 (t : Thread k) (F n g : Nat) (c : LsP) : Tree := T14770 (t := t) F c.s n c.rm g c.E c.A c.pv
def ls1 (t : Thread k) (F n g : Nat) (c : LsP) : Tree := T14791 (t := t) F c.s n c.rm g c.E c.A c.pv
def ls2 (t : Thread k) (F : Nat) (c : LsP) : Tree := T14799 (t := t) F c.s c.rm c.E c.A c.pv
def ls3 (t : Thread k) (F : Nat) (c : LsP) : Tree := T14921 (t := t) F c.s c.rm c.E c.A c.pv
def ls4 (t : Thread k) (F : Nat) (c : LsP) : Tree := T14935 (t := t) F c.s c.rm c.E c.A c.pv
def ls5 (t : Thread k) (F : Nat) (c : LsP) : Tree := T15011 (t := t) F c.s c.rm c.E c.A c.pv
def ls6 (t : Thread k) (F : Nat) (c : LsP) (lo hi tot : Nat) : Tree := T15092 (t := t) F c.s c.rm c.E c.A c.pv lo hi tot
def ls7 (t : Thread k) (F : Nat) (c : LsP) (lo hi tot : Nat) : Tree := T15096 (t := t) F c.s c.rm c.E c.A c.pv lo hi tot
/-- The two counters are cleared by the first thread. -/
def cl2 (w q : Nat) (X : Tree) : Tree := br ((AluOp.setp Cmp.ne 32 false).apply [q, 0]) (.act (.st (.sp .shared) 4 (w + 1408) [0]) fun _ => .act (.st (.sp .shared) 4 (w + 1536) [0]) fun _ => X) X

set_option maxRecDepth 100000 in
theorem ls1_next (F n g : Nat) (c : LsP) : (ls1 t F n g c).next [] = .act (.ld (.sp .shared) 4 1 (win k t + 1096)) fun a => br ((AluOp.setp Cmp.eq 32 false).apply [a.getD 0 0, 0]) (cl2 (win k t) (v2 k t) (ls2 t F c)) (T15295 (t := t) F c.s n c.rm g c.pv) := rfl
theorem ls6_eq (F : Nat) (c : LsP) (lo hi tot : Nat) : ls6 t F c lo hi tot = cl2 (win k t) (v2 k t) (ls7 t F c lo hi tot) := rfl
theorem ls1_bar (F n g : Nat) (c : LsP) : ∃ K, ls1 t F n g c = .act (.bar 7923) K := ⟨_, rfl⟩
theorem ls2_bar (F : Nat) (c : LsP) : ∃ K, ls2 t F c = .act (.bar 7931) K := ⟨_, rfl⟩
theorem ls3_bar (F : Nat) (c : LsP) : ∃ K, ls3 t F c = .act (.bar 8054) K := ⟨_, rfl⟩
theorem ls4_arr (F : Nat) (c : LsP) : ∃ K K', ls4 t F c = .act (.arr 8068) K ∧ K [] = .act (.await (8068 + 1)) K' := ⟨_, _, rfl, rfl⟩
theorem ls0_arr (F n g : Nat) (c : LsP) : ∃ K K', ls0 t F n g c = .act (.arr 7903) K ∧ K [] = .act (.await (7903 + 1)) K' := ⟨_, _, rfl, rfl⟩
theorem ls5_bar (F : Nat) (c : LsP) : ∃ K, ls5 t F c = .act (.bar 8143) K := ⟨_, rfl⟩
theorem ls7_bar (F : Nat) (c : LsP) (lo hi tot : Nat) : ∃ K, ls7 t F c lo hi tot = .act (.bar 8229) K := ⟨_, rfl⟩
/-- The first thread takes the `and` of the eight words. -/
def an8 (w : Nat) (X : Tree) : Tree := .act (.ld (.sp .shared) 4 1 (w + 1064)) fun a => .act (.ld (.sp .shared) 4 1 (w + 1068)) fun a1 => .act (.ld (.sp .shared) 4 1 (w + 1072)) fun a2 => .act (.ld (.sp .shared) 4 1 (w + 1076)) fun a3 => .act (.ld (.sp .shared) 4 1 (w + 1080)) fun a4 => .act (.ld (.sp .shared) 4 1 (w + 1084)) fun a5 =>
  .act (.ld (.sp .shared) 4 1 (w + 1088)) fun a6 => .act (.ld (.sp .shared) 4 1 (w + 1092)) fun a7 => .act (.st (.sp .shared) 4 (w + 1096) [AluOp.apply (.and 32) [AluOp.apply (.and 32) [AluOp.apply (.and 32) [AluOp.apply (.and 32) [AluOp.apply (.and 32) [AluOp.apply (.and 32) [AluOp.apply (.and 32) [AluOp.apply (.and 32) [a.getD 0 0, a1.getD 0 0], a2.getD 0 0], a3.getD 0 0], a4.getD 0 0], a5.getD 0 0], a6.getD 0 0], a7.getD 0 0], 1]]) fun _ => X
set_option maxRecDepth 100000 in
theorem ls0_next (F n g : Nat) (c : LsP) : ((ls0 t F n g c).next []).next [] = br ((AluOp.setp Cmp.ne 32 false).apply [v2 k t, 0]) (an8 (win k t) (ls1 t F n g c)) (ls1 t F n g c) := rfl
set_option maxRecDepth 100000 in
theorem ls4_next (F : Nat) (c : LsP) : ((ls4 t F c).next []).next [] = br ((AluOp.setp Cmp.ne 32 false).apply [v2 k t, 0]) (pfN (win k t) (v0 k t) (ls5 t F c)) (ls5 t F c) := rfl
/-- The send of the block's two counts, those of the front list added. -/
def snL (w q ro : Nat) (c : LsP) (X : Tree) : Tree := br ((AluOp.setp Cmp.gt 32 false).apply [q, 7]) (.act (.ld (.sp .shared) 4 1 (w + 1408)) fun a => .act (.ld (.sp .shared) 4 1 (w + 1536)) fun a1 => .act (.mapa (w + 1024) q) fun a2 =>
  .act (.st .cluster 4 (dis 32 ((AluOp.add 32).apply [a2.getD 0 0, (AluOp.shl 32).apply [ro, 2]]) 0) [(AluOp.or 32).apply [(AluOp.shl 32).apply [(AluOp.min 32 false).apply [a1.getD 0 0, c.rm], 16], (AluOp.add 32).apply [a.getD 0 0, c.A]]]) fun _ => X) X
set_option maxRecDepth 100000 in
theorem ls3_next (F : Nat) (c : LsP) : (ls3 t F c).next [] = snL (win k t) (v2 k t) (v0 k t) c (ls4 t F c) := rfl

/-! ## The loops -/
/-- The loop's own turn is the turn. -/
theorem lp14 {F s ob rm E A pv cn i : Nat} : ∀ {m a c : Nat}, T14817 (t := t) F m s rm E A pv cn i a c = lpB (ctE (win k t) ⟨s, ob, v43 k t, rm, E, A, pv⟩) (T14839 (t := t) F s rm E A pv cn i) m a c
  | 0, _, _ => rfl
  | m + 1, a, c => by rw [lpB, ← lp14]; rfl
set_option maxRecDepth 100000 in
theorem ls2_next (F : Nat) (c : LsP) (hb : c.sb = v43 k t) : (ls2 t F c).next [] = bkN F (win k t) (v2 k t) c.E (ctE (win k t) c) (fun i => T14839 (t := t) F c.s c.rm c.E c.A c.pv (AluOp.apply (.add 32) [c.E, AluOp.apply (.not 32) [v2 k t]]) i) (ls3 t F c) := by
  unfold bkN
  refine congrArg₂ (br _) (congrArg₂ (br _) ?_ rfl) rfl
  obtain ⟨s, ob, sb, rm, E, A, pv⟩ := c
  subst hb
  exact lp14
theorem md14 (F : Nat) (c : LsP) {cn i : Nat} (hc : cn < 3072) : T14839 (t := t) F c.s c.rm c.E c.A c.pv cn i = ls3 t F c := by
  unfold T14839; rw [a_ltu, br_yes (by omega)]; rfl
set_option maxRecDepth 100000 in
theorem lp15 {F s q rm E pv H hb lb cn : Nat} (A : Nat) : ∀ {m a c : Nat}, T15115 (t := t) F m s q rm E pv H hb lb cn a c = lpB (tkE (win k t) ⟨s, v41 k t, v43 k t, rm, E, A, pv⟩ H hb lb) (T15152 (t := t) F s q rm E pv H hb lb cn) m a c
  | 0, _, _ => rfl
  | m + 1, a, c => by rw [lpB, ← lp15 A]; rfl
set_option maxRecDepth 100000 in
theorem ls7_next (F : Nat) (c : LsP) (lo hi tot : Nat) (ho : c.ob = v41 k t) (hb : c.sb = v43 k t) : (ls7 t F c lo hi tot).next [] = bkN F (win k t) (v2 k t) c.E (tkE (win k t) c hi (AluOp.apply (.add 32) [tot, hi]) (AluOp.apply (.add 32) [lo, c.A])) (fun i => T15152 (t := t) F c.s i c.rm c.E c.pv hi (AluOp.apply (.add 32) [tot, hi]) (AluOp.apply (.add 32) [lo, c.A]) (AluOp.apply (.add 32) [c.E, AluOp.apply (.not 32) [v2 k t]])) (T9460 (t := t) F) := by
  unfold bkN
  refine congrArg₂ (br _) (congrArg₂ (br _) ?_ rfl) rfl
  obtain ⟨s, ob, sb, rm, E, A, pv⟩ := c
  subst ho hb
  exact lp15 A
theorem md15 (F i : Nat) (c : LsP) {H hb lb cn : Nat} (hc : cn < 3072) : T15152 (t := t) F c.s i c.rm c.E c.pv H hb lb cn = .done := by
  unfold T15152; rw [a_ltu, br_yes (by omega)]; rfl
set_option maxRecDepth 100000 in
theorem ch15 {F s rm E A pv lo hi tot cn i : Nat} : ∀ {m a g c : Nat}, T15034 (t := t) F m s rm E A pv lo hi tot cn i a g c = chT (v41 k t) s (T15046 (t := t) F s rm E A pv lo hi tot cn i) m a g c
  | 0, _, _, _ => rfl
  | m + 1, a, g, c => by rw [chT_eq, ← ch15]; rfl
set_option maxRecDepth 100000 in
theorem ls5_next (F : Nat) (c : LsP) (ho : c.ob = v41 k t) : (ls5 t F c).next [] = .act (.ld (.sp .shared) 4 1 (win k t + 1056)) fun a => .act (.ld (.sp .shared) 4 1 (win k t + 1060)) fun a1 =>
    emN F c.ob c.s c.A (v2 k t) ((AluOp.add 32).apply [(AluOp.add 32).apply [(AluOp.shl 32).apply [v2 k t, 2], win k t + 1280], 148096]) ((AluOp.and 32).apply [a.getD 0 0, 65535])
      (fun i => T15046 (t := t) F c.s c.rm c.E c.A c.pv ((AluOp.and 32).apply [a.getD 0 0, 65535]) ((AluOp.shr 32 false).apply [a.getD 0 0, 16]) (a1.getD 0 0) ((AluOp.add 32).apply [c.A, (AluOp.not 32).apply [v2 k t]]) i)
      (ls6 t F c ((AluOp.and 32).apply [a.getD 0 0, 65535]) ((AluOp.shr 32 false).apply [a.getD 0 0, 16]) (a1.getD 0 0)) := by
  refine congrArg (Tree.act _) (funext fun a => congrArg (Tree.act _) (funext fun a1 => ?_))
  unfold emN
  refine congrArg₂ (br _) (congrArg₂ (br _) ?_ rfl) rfl
  rw [ho]
  exact ch15
theorem md16 (F : Nat) (c : LsP) {lo hi tot cn i : Nat} (hc : cn < 3072) : T15046 (t := t) F c.s c.rm c.E c.A c.pv lo hi tot cn i = ls6 t F c lo hi tot := by
  unfold T15046; rw [a_ltu, br_yes (by omega)]; rfl
end
end
end Lachesis.TopK
