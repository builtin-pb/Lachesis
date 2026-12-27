import Kernels.GatedDelta.Descriptor

/-! # The four instances of the map edit

The two narrow descriptors reuse the last two temporary registers.
The fourth instance contains the two instructions clamping the end.
The continuation needs no values of the temporaries.
-/

namespace Lachesis.GatedDelta
open Front Flow

namespace Site
def changeMap (j : Fin 4) : Nat := [5420,5439,5458,6508][j.val]
end Site

namespace Walk
def mapSteps (j : Fin 4) : Nat := [16,16,18,20][j.val]

def mapArgs (k : KLaunch) (j : Fin 4) (a endRow : Nat) : Regs :=
  if j.val = 3 then [(7345,a), (92,Arr.out.addr k), (7363,endRow), (91,T k)]
  else [(2303,a), (88+j.val,(tensor j).addr k), (6487,endRow)]

def mapTemps (j : Fin 4) : List Nat :=
  let start := [6507,6516,6525,7383][j.val]
  ((List.range (mapSteps j - 10)).map (start + ·)).reverse

def height (k : KLaunch) (j : Fin 4) (endRow : Nat) : Nat :=
  if j.val = 3 then clipped k endRow else endRow

private theorem discharge {e : Env Nat Loc} {b b' : Regs} {pc n m : Nat}
    {q : Tree} {temps : List Nat}
    (h : ∀ extra : Regs, extra.map Prod.fst = temps → Walk e n pc m (extra ++ b) q)
    (top : (b'.take temps.length).map Prod.fst = temps)
    (tail : b'.drop temps.length = b) :
    Walk e n pc m b' q := by
  have w := h _ top
  rw [← tail, List.take_append_drop] at w
  exact w

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem editMap {e : Env Nat Loc} (h : OfText e line Site.length 0)
    {k : KLaunch} (j : Fin 4) {a endRow n m : Nat} {b : Regs} {q : Tree} {ls : List Loc}
    (hb : e.bytes (.sp .global) 128 128
      (ofInt 64 (a + (if j.val = 3 then 0 else (128 * j.val : Nat) : Int))) = some ls)
    (cont : ∀ extra : Regs, extra.map Prod.fst = mapTemps j →
      Walk e n (Site.changeMap j + mapSteps j) m (extra ++ (mapArgs k j a endRow ++ b)) q) :
    Walk e (n + mapSteps j) (Site.changeMap j) m (mapArgs k j a endRow ++ b)
      (changes e ls (fields k j (height k j endRow)) q) := by
  fin_cases j
  all_goals
    repeat' first
      | refine Walk.replace h rfl rfl rfl rfl hb ?_
      | refine Go.alu h rfl rfl rfl rfl rfl rfl ?_
    exact discharge cont rfl rfl

end Walk
end Lachesis.GatedDelta
#print axioms Lachesis.GatedDelta.Walk.editMap
