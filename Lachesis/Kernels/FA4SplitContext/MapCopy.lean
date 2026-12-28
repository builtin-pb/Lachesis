import Kernels.FA4SplitContext.MapSeed

/-! # Copy parameter 11 in the order F902–914 uses it -/

namespace Lachesis.FA4SplitContext.Tile
open Front Lachesis.Flow Prepare

variable {L : Type} {e : Env Reg L} {a n m pc j : Nat} {P D : Nat → List L} {ls : List L}
  {rs : Regs} {tail : List (Entry L)}
  (text : OfText e forward.line 5309 0) (slot : Slot e a P D ls)

def inPair (pc : Nat) (P : Nat → List L) (b j : Nat) : Entry L :=
  twins pc (P (2*j)) (P (2*j+1)) (word b (2*j)) (word b (2*j+1))

include text slot in
theorem two (b : Nat) {x y} (hj : j < 8)
    (hp : Nat.blt pc 5309 = true)
    (hc : forward.line pc = (none,.ld .weak (.sp .param) 8 [x,y] (.disp 32 64 (16*j : Nat))))
    (base : rs.lookup 32 = some (2^18*12))
    (next : Walk e n (pc+1) m ((y,word b (2*j+1))::(x,word b (2*j))::rs) tail) :
    Walk e (n+1) pc m rs (inPair pc P b j :: tail) := by
  have addr : opd 0 rs (.disp 32 64 (16*j : Nat)) = some (2^18*12+16*j) := by
    rw [opd,base]
    change some (ofInt 64 (((2^18*12 : Nat) : Int) + ((16*j : Nat) : Int))) = _
    rw [ofInt_add (b:=2^18*12+16*j) (by omega) (by omega)]
  exact get2From text hp hc addr (slot.param j hj)
    (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) next

def copyMap (P D : Nat → List L) (b : Nat) : List (Entry L) :=
  [inPair 761 P b 4,inPair 762 P b 5,inPair 763 P b 6,inPair 764 P b 7,
   seed 765 D b 8,seed 766 D b 12,
   inPair 767 P b 0,inPair 768 P b 1,inPair 769 P b 2,inPair 770 P b 3,
   seed 771 D b 0,seed 772 D b 4]

include text slot in
set_option maxRecDepth 16384 in
set_option maxHeartbeats 900000 in
theorem copy_map (b : Nat)
    (src : rs.lookup 32 = some (2^18*12)) (dst : rs.lookup 659 = some a)
    (next : Walk e n 773 m rs tail)
    (live : ∀ k v, rs.lookup k = some v → k < 663) :
    Walk e (n+12) 761 m rs (copyMap P D b ++ tail) := by
  refine two (pc:=761) (j:=4) text slot b (by decide) rfl rfl src ?_
  refine two (pc:=762) (j:=5) text slot b (by decide) rfl rfl src ?_
  refine two (pc:=763) (j:=6) text slot b (by decide) rfl rfl src ?_
  refine two (pc:=764) (j:=7) text slot b (by decide) rfl rfl src ?_
  refine four (pc:=765) (j:=2) text slot b (by decide) rfl rfl rfl dst rfl ?_
  refine four (pc:=766) (j:=3) text slot b (by decide) rfl rfl rfl dst rfl ?_
  refine two (pc:=767) (j:=0) text slot b (by decide) rfl rfl src ?_
  refine two (pc:=768) (j:=1) text slot b (by decide) rfl rfl src ?_
  refine two (pc:=769) (j:=2) text slot b (by decide) rfl rfl src ?_
  refine two (pc:=770) (j:=3) text slot b (by decide) rfl rfl src ?_
  refine four (pc:=771) (j:=0) text slot b (by decide) rfl rfl rfl dst rfl ?_
  refine four (pc:=772) (j:=1) text slot b (by decide) rfl rfl rfl dst rfl ?_
  intro s hs
  apply next s
  refine ⟨hs.pc,hs.mt,?_,trivial⟩
  intro k v hk
  have lt := live _ _ hk
  apply hs.kn
  have skip (j : Nat) (hj : 663 ≤ j) : (k == j) = false := by simp; omega
  simp (disch := omega) only [List.lookup_cons, skip, hk]

#print axioms copy_map
end Lachesis.FA4SplitContext.Tile
