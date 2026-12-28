import Kernels.FA4SplitContext.CorrTarget

/-! # The two correction writers for one output component
The lane that reduced the row writes its log. After transposition the
row's 32 vectors are distributed over eight lanes, four vectors each. -/
namespace Lachesis.FA4SplitContext.Corr.Fix
open Front Flow Rows

def logThread (i : Nat) := 256+i%128
def vecThread (i e : Nat) := 256+8*(i%16)+(e/4)%8

theorem corrLanes (i e : Nat) : logThread i / 128 = 2 ∧ vecThread i e / 128 = 2 := by
  unfold logThread vecThread
  omega

variable {c : FA4SplitContext.Call} {p f a : Launched} {b i h s e : Nat}

namespace Block

def forRow (K : Host c p f a) (hb : b<c.batch) (hi : i<c.nq b) (hh : h<16)
    (hs : s<c.count b) : Block c :=
  ⟨b,i/256,h,s,hb,by omega,hh,hs,(K.count_bounds b).2,K.splits_bounds.2⟩

theorem hits (i e : Nat) :
    bank (vecThread i e)+16*(i/16%8) = logThread i%128 ∧
    (vecThread i e%8+8*(e/32))/2 = e/8 ∧ (vecThread i e%8+8*(e/32))%2 = e/4%2 := by
  unfold bank vecThread logThread
  omega

variable (B : Block c) (K : Host c p f a)

theorem row_of (tile : B.m = i/256) (e : Nat) :
    B.laneRow (logThread i) (i/128%2) = i ∧ B.row (vecThread i e) (i/128%2) (i/16%8) = i := by
  unfold laneRow row bank vecThread logThread
  omega

include K

theorem log_owner (tile : B.m = i/256) (hi : i<c.nq B.b) :
    let u := i/128%2
    B.live (logThread i) u ∧
      B.logOff (logThread i) u = 4*c.logIndex (c.q B.b+i) B.h B.s :=
  ⟨by unfold live; rwa [(B.row_of tile 0).1],by rw [B.log_eq K,(B.row_of tile 0).1]⟩

theorem vec_owner (tile : B.m = i/256) (hi : i<c.nq B.b) (he : e<128) :
    let u := i/128%2
    let j := i/16%8
    let t := vecThread i e
    B.has t u j ∧ B.out t u j (e/32) + 8*(e/2%2) + 4*(e%2) =
      4*c.vector (c.q B.b+i) B.h e B.s := by
  have eq := (B.row_of tile e).2
  refine ⟨?_,?_⟩
  · unfold has
    rwa [eq]
  rw [B.out_eq K,eq]
  unfold Call.vector col vecThread
  omega

variable {B : Block c} {t pc k off n : Nat} {x : Buffer}

theorem Target.used (P : B.Target t x off n pc k) :
    ∃ i < c.nq B.b,
      (x = .part ∧ 4*c.vector (c.q B.b+i) B.h 0 B.s ≤ off ∧
        off+n ≤ 4*c.vector (c.q B.b+i) B.h 0 B.s + 512) ∨
      (x = .logs ∧ off = 4*c.logIndex (c.q B.b+i) B.h B.s ∧ n = 4) := by
  cases P with
  | log _ live => exact ⟨_,live,.inr ⟨rfl,B.log_eq K _ _,rfl⟩⟩
  | part _ _ hv hd ok =>
    refine ⟨_,ok,.inl ⟨rfl,?_⟩⟩
    rw [B.out_eq K]
    unfold Call.vector col
    omega

end Block
end Lachesis.FA4SplitContext.Corr.Fix

#print axioms Lachesis.FA4SplitContext.Corr.Fix.Block.vec_owner
