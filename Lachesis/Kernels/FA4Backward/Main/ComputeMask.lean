import Kernels.FA4Backward.Main.ComputeFrame
import Kernels.FA4Backward.Main.Equations

/-! # Two valuations for the causal mask

An unpack names its results with fresh registers. The repacks
overwrite the original 32 score pairs, so retain the first valuation
only for their 64 sources and the loop invariants. -/

namespace Lachesis.Backward.Main.Compute
open Front Setup Script Lachesis.Flow

variable {S : Launches} {D : Setup S} {t u : S.Thread}
  {i n m k : Nat} {f : List Act} {done : List Record → Prop} {log : List Record}
set_option maxRecDepth 24576
set_option maxHeartbeats 2400000

open Segment
open Final (group)

def pairs : List Nat := List.range' 1326 16 ++ List.range' 1374 16

def selected : List Nat := (List.range 2).flatMap fun g =>
  (List.range 16).flatMap fun i =>
    let j := 1431+130*g+8*i
    [j,j+(if i=15 then 2 else 3)]

def values (l : List Nat) (f : Nat → Nat) := l.map fun r => (r,f r)

theorem hit {l : List Nat} {x : Nat} (mem : x ∈ l) (u : Nat → Nat) (b : Regs) :
    (values l u ++ b).lookup x = some (u x) := by
  induction l with
  | nil => cases mem
  | cons y ys ih =>
    rw [values,List.map_cons,List.cons_append,List.lookup_cons]
    by_cases eq : x = y
    · subst y; simp
    simp only [beq_eq_false_iff_ne.mpr eq]
    exact ih ((List.mem_cons.mp mem).resolve_left eq)

theorem value_eq {l : List Nat} {u : Nat → Nat} {z : State} {b : Regs}
    (hz : Knows z (values l u ++ b)) (r : Nat) (hr : r ∈ l) :
    word z r = u r := word_eq hz (hit hr u b)

/-- Columns in the first and second score transfer, in packed order. -/
theorem pair_in {g j : Nat} (a : g < 2) (b : j < 16) : 1341+48*g-j ∈ pairs := by
  simp only [pairs,List.mem_append,List.mem_range'_1]
  omega

private theorem sources (p : Nat) (a : 2017 ≤ p) (b : p < 2049) {d x y : Reg}
    (hc : backward.line p = (none,.alu (.pack 32) d [.reg x,.reg y])) :
    x ∈ selected ∧ y ∈ selected := by
  have all : (List.range' 2017 32).all (fun p =>
      match backward.line p with
      | (none,.alu (.pack 32) _ [.reg x,.reg y]) => selected.contains x && selected.contains y
      | _ => false) = true := by decide +kernel
  have z := List.all_eq_true.mp all p (List.mem_range'_1.mpr (by omega))
  simpa [hc] using z

def masked (D : Setup S) (t : S.Thread) (i : Nat) (x y : Nat → Nat) : Prop :=
  ∀ g < 2, ∀ b < 32,
    let a := 1341+48*g-b/2
    bits (y a) (32*(b%2)) 32 =
      if keep D.c (Mask.token (firstTile D t+i) (group t) g b) (key D t)
      then bits (x a) (32*(b%2)) 32 else FA4Causal.negInf

/-- Only the second and following iterations issue the delayed
release at 1759. From that point the parity for dS empty always
matches the next iteration. -/
def middle (D : Setup S) (t : S.Thread) (i : Nat) : Regs :=
  (frame D t i).take 5 ++ (1277,(i+1)%2) :: (frame D t i).drop 6

def rest (D : Setup S) (t : S.Thread) (i : Nat) : Regs :=
  (1398,128*(firstTile D t+i+1)) :: middle D t i

def raw (D : Setup S) (t : S.Thread) (i : Nat) (x : Nat → Nat) : Regs :=
  values pairs x ++ rest D t i

theorem tile_lt (hi : i < work D t) : firstTile D t+i < D.c.tiles := by
  unfold work at hi
  omega

def skipAll (D : Setup S) (t : S.Thread) (i : Nat) : Prop :=
  256*pairX D t+256 ≤ D.c.keys ∧
  256*pairX D t+255+D.c.queries ≤ 32*(firstTile D t+i)+D.c.keys

private theorem masked_of_values (h : Active D t) (hi : i < work D t)
    (test : ¬skipAll D t i) {x : Nat → Nat} {y z : State}
    (hy : Knows y (raw D t i x)) (ay : Values (S.prog.env t) y 1773 2017)
    (hz : Knows z (values selected (word y) ++ rest D t i))
    (az : Values (S.prog.env t) z 2017 2049) :
    masked D t i x (word z) := by
  have pair := key_bounds h
  have left : word y 1264 = FA4Causal.wd ((D.c.keys : ℤ)-key D t) := word_eq hy rfl
  have dist : word y 1276 = FA4Causal.wd (distance D.c (firstTile D t+i) (key D t) (group t)) :=
    word_eq hy rfl
  have all := Mask.decoded D.inv.sizes (tile_lt hi) pair.1 (group_bound t) (u:=word z)
    left dist (ay.alu (by decide) (by decide)) ay.unpack
  have packed : ∀ p, 2017 ≤ p → p < 2049 → ∀ d a b,
      backward.line p = (none,.alu (.pack 32) d [.reg a,.reg b]) →
      AluOp.gives (.pack 32) [word y a,word y b] (word z d) = true := by
    intro p l r d a b line
    have src := sources p l r line
    rw [← value_eq hz _ src.1,← value_eq hz _ src.2]
    exact az.alu (by decide) (by decide) p l r _ _ _ line
  specialize all packed
  intro g hg b hb
  apply Mask.entry (take:=0) pair.2 hb
  · exact iff_of_false (by decide) test
  · exact fun h => (h rfl).elim
  intro _ lim
  have rawEq := value_eq (l:=pairs) (u:=x) (b:=rest D t i) hy _ (pair_in hg lim)
  rw [← rawEq]
  exact all g hg (b/2) lim

private theorem discard {x y : Nat → Nat} :
    Keeps (values selected y ++ raw D t i x) (values selected y ++ rest D t i) := by
  trivial

private theorem repacked {x y : Nat → Nat} :
    Keeps (values pairs y ++ (values selected x ++ rest D t i)) (raw D t i y) := by
  trivial

theorem s1793 (h : Active D t) (hi : i < work D t) (test : ¬skipAll D t i)
    {x : Nat → Nat}
    (cont : ∀ y, masked D t i x y → (script t done).Walk t (round 2) n 2049 m
      (raw D t i y) f log) :
    (script t done).Walk t (round 2) (n+276) 1773 m (raw D t i x) f log := by
  refine Segment.run (n:=n+32) h 244 (pairs ++ 1398::frameKeys) selected rfl
    (by decide +kernel) ?_
  intro y hy ay
  refine Go.sel (discard (D:=D) (t:=t) (i:=i) (x:=x) (y:=word y)) ?_
  refine Segment.run (n:=n) h 32 (selected ++ 1398::frameKeys) pairs rfl
    (by decide +kernel) ?_
  intro z hz az
  exact Go.sel (repacked (D:=D) (t:=t) (i:=i) (x:=word y) (y:=word z))
    (cont (word z) (masked_of_values h hi test hy ay hz az))

end Lachesis.Backward.Main.Compute
#print axioms Lachesis.Backward.Main.Compute.s1793
