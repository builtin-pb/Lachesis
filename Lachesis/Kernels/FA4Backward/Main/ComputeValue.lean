import Kernels.FA4Backward.Main.ComputeValueLink
import Kernels.FA4Backward.Accounting

/-! # A single query and key in one compute turn

The same EX2 answer supplies the rounded probability and the dS
multiplication. A masked score becomes minus infinity before the
FMA. The derivative still uses the actual dP and dot words. No
finiteness assumption enters the arithmetic trace. -/

namespace Lachesis.Backward.Main.Compute
open Front Setup
open Segment (word)
open FA4Causal (G Half Eight negInf)
open FA4Causal.V (halfOf cellOf)

set_option maxRecDepth 16384
set_option maxHeartbeats 1200000

variable {S : Launches} {D : Setup S} {t : S.Thread} {i g j : Nat} {r : Transfer}

/-- Half `g` contains columns `32*group+64*g+j` with the four
query heads as the fast coordinate. -/
def element (D : Setup S) (t : S.Thread) (i g j : Nat) : Term :=
  ⟨4*Load.pack D t+j%4,Mask.token (firstTile D t+i) (Final.group t) g j,key D t⟩

namespace Transfer

def score (r : Transfer) (g j : Nat) := r.scores.fragment.raw (32*g+j) % 2^32
def delta (r : Transfer) (g : Nat) := if g=0 then r.lo.a else r.hi.a
def gv (r : Transfer) (g j : Nat) :=
  Reduce.word (r.delta g).read (r.delta g).choice j % 2^32

def lse (r : Transfer) (g j : Nat) :=
  Stats.raw false (if g=0 then r.scores.p.a else r.scores.p.b) j

def dot (r : Transfer) (g : Nat) := cellOf (Stats.raw true (r.delta g).dot)

/-- Packed register words passed to the tensor and shared stores. -/
def pWords (r : Transfer) (g k : Nat) :=
  if g=0 then word r.scores.p.y (1855+k) else word r.scores.p.z (2031+k)

def dWords (r : Transfer) (g : Nat) :=
  if g=0 then words 2187 r.lo.a.s else words 2359 r.hi.a.s

theorem Valid.mask (h : r.Valid D t i) (hg : g < 2) (hj : j < 32) :
    bits (r.scores.x (1341+48*g-j/2)) (32*(j%2)) 32 =
      if keep D.c (element D t i g j).i (element D t i g j).j then r.score g j else negInf := by
  have masked := h.1.2.2.1 g hg j hj
  dsimp only at masked
  have read : bits (xPair r.scores.fragment (1341+48*g-j/2)) (32*(j%2)) 32 = r.score g j := by
    rw [pair_val _ _ _ hg (by omega),score]
    rcases (show j%2=0 ∨ j%2=1 by omega) with a|a
    · rw [a,show 32*g+j = 32*g+2*(j/2) by omega]
      exact (r.scores.fragment.unpack _).1
    · rw [a,show 32*g+j = 32*g+2*(j/2)+1 by omega]
      exact (r.scores.fragment.unpack _).2
  rw [read] at masked
  exact masked

/-- All operations between the two MMA answers and the three stores
(P once, dS twice). Each product uses the same unrounded probability
that was converted to bf16 for P. -/
theorem Valid.operations (h : r.Valid D t i) (hg : g < 2) (hj : j < 32) :
    let e := element D t i g j
    ∃ neg arg p diff d,
      G .neg [r.lse g j] neg ∧
      G .fma [if keep D.c e.i e.j then r.score g j else negInf,0x3e0293ee,neg] arg ∧
      Float.Holds .ex2 true [arg] p ∧ Half p (halfOf (r.pWords g) j) ∧
      G .sub [r.gv g j,r.dot g j] diff ∧ G .mul [p,diff] d ∧ Half d (halfOf (r.dWords g) j) := by
  have mask := h.mask hg hj
  have prob := h.1.2.2.2.1
  rcases (show g=0 ∨ g=1 by omega) with rfl|rfl
  · obtain ⟨neg,arg,hn,hf,he,hh⟩ := prob.first hj
    obtain ⟨diff,d,hs,hm,hc⟩ := h.2.1.derivative hj he.1
    rw [show 1341+48*0 = 1341 by rfl] at mask
    rw [mask] at hf
    exact ⟨neg,arg,_,diff,d,hn,hf,he,hh,hs,hm,hc⟩
  · obtain ⟨neg,arg,hn,hf,he,hh⟩ := prob.second hj
    obtain ⟨diff,d,hs,hm,hc⟩ := h.2.2.1.derivative hj he.1
    rw [show 1341+48*1 = 1389 by rfl] at mask
    rw [mask] at hf
    exact ⟨neg,arg,_,diff,d,hn,hf,he,hh,hs,hm,hc⟩

/-- Apply after linking the score and dP reads to the paired
multiplies and the two shared reads to the statistics from launch 0.
Only the last two equalities choose the output entries of the table. -/
theorem Valid.pair (h : r.Valid D t i) (hg : g < 2) (hj : j < 32) {T : Table} :
    let b := Load.batch D t
    let e := element D t i g j
    Eight (input D.c D.A.ℓ .k b (e.h/8) e.j) (input D.c D.A.ℓ .q b e.h e.i) 0 (r.score g j) →
    Eight (input D.c D.A.ℓ .v b (e.h/8) e.j) (input D.c D.A.ℓ .g b e.h e.i) 0 (r.gv g j) →
    r.lse g j = T.log₂ b e.h e.i → r.dot g j = T.dot b e.h e.i →
    halfOf (r.pWords g) j = T.prob b e.h e.i e.j →
    halfOf (r.dWords g) j = T.ds b e.h e.i e.j →
    Backward.Pair D.c D.A.ℓ T b e.h e.i e.j := by
  intro b e kq vg lse dot prob ds
  obtain ⟨neg,arg,p,diff,d,hn,hf,he,hh,hs,hm,hc⟩ := h.operations hg hj
  rw [lse] at hn
  rw [dot] at hs
  rw [prob] at hh
  rw [ds] at hc
  exact ⟨_,_,neg,arg,p,diff,d,kq,vg,hn,hf,he,hh,hs,hm,hc⟩

end Transfer
end Lachesis.Backward.Main.Compute
#print axioms Lachesis.Backward.Main.Compute.Transfer.Valid.pair
