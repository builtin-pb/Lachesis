import Kernels.SparseAttention.MmaProfile

/-! # Positions of all query copies and matrix issues -/

namespace Lachesis.SparseAttention.Mma
open Front Lachesis.SparseAttention.Tree

def queryAt (rot : Bool) (i : Nat) := (if rot then 1 else 3)+i
def copyAt (i : Nat) := (if i < 2 then 15 else 20)+i
def first (j : Nat) := if j = 0 then 1 else 0
def halfAt (j u : Nat) := 9+first j+11*u
def qkAt (j i : Nat) :=
  scoreAt j + if i < 2 then 6+i else halfAt j ((i-2)/8)+3+(i-2)%8
def pvAt (N j u i : Nat) := valueAt N j+(3+2*i+u)

namespace Profile

variable {k : KLaunch} {t : Thread k} {rs : List Rec} {r p I i j u z : Nat} {q : Tree}
    (w : Profile t rs r p I)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option pp.maxSteps 180

theorem scoreSite (hj : j < tiles k r) (hz : z < 32+first j)
    (atZ : ∀ tail, node (scores t.1 p (I+j) j tail) z = q) :
    Soft.Site w.items (scoreAt j+z) w.m q := by
  have ht := w.sites (scoreAt j+z) (by unfold scoreAt size; unfold first at hz; split_ifs at * <;> omega)
  obtain ⟨tail,h⟩ := scoreNode (c := t.1) (p := p) (I := I) (q := w.tail) hj z
  rwa [h,atZ] at ht

theorem valueSite (hj : j < tiles k r) (hz : z < 12)
    (atZ : ∀ tail, node (valuesTile t.1 ((I+j)%3) (I+j) (j != 0) tail) z = q) :
    Soft.Site w.items (valueAt (tiles k r) j+z) w.m q := by
  have ht := w.sites (valueAt (tiles k r) j+z)
    (by unfold valueAt scoreAt size; split_ifs <;> omega)
  obtain ⟨tail,h⟩ := valueNode (c := t.1) (p := p) (I := I) (q := w.tail) hj z
  rwa [h,atZ] at ht

theorem query (rot : Bool) (hi : i < (if rot then 2 else 8)) :
    Soft.Site w.items (queryAt rot i) w.m (qLoad k t.1 r ((I+1)%3) rot i p .done) := by
  have h := w.sites (queryAt rot i) (by
    unfold size queryAt
    cases rot <;> simp only [Bool.false_eq_true,↓reduceIte] at * <;> omega)
  cases rot <;> simp only [Bool.false_eq_true,↓reduceIte] at hi <;> interval_cases i <;> exact h

theorem copy (hi : i < 18) :
    Soft.Site w.items (copyAt i) w.m (cp t.1 ((I+1)%3) i .done) := by
  have h := w.sites (copyAt i) (by unfold size copyAt; split <;> omega)
  interval_cases i <;> exact h

theorem qk (hj : j < tiles k r) (hi : i < 18) :
    Soft.Site w.items (qkAt j i) w.m (Tree.qk t.1 (if i < 2 then 0 else (I+j)%3) i .done) := by
  unfold qkAt
  refine w.scoreSite hj ?_ ?_
  · unfold halfAt
    split <;> omega
  · intro tail
    cases j <;> interval_cases i <;> rfl

theorem pv (hj : j < tiles k r) (hu : u < 2) (hi : i < 4) :
    Soft.Site w.items (pvAt (tiles k r) j u i) w.m
      (Tree.pv t.1 ((I+j)%3) u i (j != 0 || i != 0) .done) := by
  unfold pvAt
  refine w.valueSite hj (by omega) ?_
  intro tail
  cases (j != 0) <;> interval_cases i <;> interval_cases u <;> rfl

end Profile
end Lachesis.SparseAttention.Mma
