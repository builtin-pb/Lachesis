import Kernels.FA4SplitContext.CombineTranspose
import Kernels.FA4SplitContext.CombineSums

/-! # Publication of the decisions to the vector loop

Every lane stores its own normalized weight over its old log. Lane zero
publishes the last split at the warp's separate word and the LSE in the
output tensor. Then all eight warps meet at C377.
-/

namespace Lachesis.FA4SplitContext.Combine
open Front Flow Prepare

variable {L : Type} {e : Env Reg L} {n m W : Nat} {tail : List (Entry L)}
  {c : Call} {t r h sh : Nat} {l w live x : Nat} {dst idx out : List L}
  {ok : Nat → Prop}

def leader (t : Nat) (x : Entry L) := if t%32 = 0 then [x] else []

def to_barrier (c : Call) (t sh r h : Nat) : Regs :=
  (295,sh+4*(t/32))::working c t sh r h

variable (code : OfText e combine.line 567 W)
include code

set_option maxHeartbeats 1200000 in
theorem publish_weight (ht : t < 256) (room : sh+17536 ≤ 2^32)
    (weight : e.bytes (.sp .shared) 4 4 (sh+4*slot (producer t)) = some dst)
    (index : e.bytes (.sp .shared) 4 4 (sh+4*(t/32)+1024) = some idx)
    (allowed : ok w)
    (next : Walk e n 305 m ((288,l)::to_barrier c t sh r h) tail) :
    Walk e (n+6) 299 m ((292,w)::(288,l)::(264,live)::logs_loaded c t sh r h x)
      (store 299 dst ok :: (leader t (write 304 idx live) ++ tail)) := by
  have address_lt : sh+4*slot (producer t) < 2^32 := by
    have := slot_lt (t:=producer t) (by unfold producer; omega)
    omega
  refine put_value (pc:=299) code rfl rfl
    (address (x:=sh+4*slot (producer t)) rfl (Int.add_zero _) address_lt) rfl weight allowed ?_
  refine Go.alu (ns:=[t%32,0]) (w:=ind (t%32 ≠ 0)) code rfl rfl rfl rfl rfl ?_ ?_
  · rw [a_ne,Nat.mod_eq_of_lt (show t%32 < 2^32 by omega)]
    rfl
  refine Go.alu (ns:=[t/32,2]) (w:=4*(t/32)) code rfl rfl rfl rfl rfl ?_ ?_
  · rw [a_shl (P:=4) (by decide),Nat.mod_eq_of_lt (by omega),Nat.mul_comm]
  refine Go.alu (ns:=[sh,4*(t/32)]) (w:=sh+4*(t/32)) code rfl rfl rfl rfl rfl
    ((a_add ..).trans (Nat.mod_eq_of_lt (by omega))) ?_
  by_cases lead : t%32 = 0
  · rw [leader,if_pos lead,List.singleton_append]
    refine Go.past (w:=ind (t%32 ≠ 0)) code rfl rfl rfl (ind_zero (by omega)) ?_
    refine Prepare.put (pc:=304) code rfl rfl
      (address (x:=sh+4*(t/32)) rfl (by omega) (by omega)) rfl index (Go.sel ?_ next)
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  · rw [leader,if_neg lead,List.nil_append]
    refine Go.taken (w:=ind (t%32 ≠ 0)) code rfl rfl rfl (ind_ne.mpr lead)
      (Go.mono (Go.sel ?_ next) (by omega))
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

set_option maxHeartbeats 1400000 in
theorem publish_lse (hr : r < c.queries) (hh : h < 16) (small : c.queries ≤ 1024)
    (fit : c.base .lse+4*c.logIndex r h 0 < 2^64)
    (mem : e.bytes (.sp .global) 4 4 (c.base .lse+4*c.logIndex r h 0) = some out)
    (allowed : ok l) (next : Walk e n 323 m (to_barrier c t sh r h) tail) :
    Walk e (n+18) 305 m ((288,l)::to_barrier c t sh r h)
      (leader t (store 322 out ok) ++ tail) := by
  have small64 (x : Nat) (hx : x ≤ 1024) : toInt 64 x = x := by
    unfold toInt
    rw [Nat.mod_eq_of_lt (by omega),if_pos (by omega)]
  have eq : 4*c.logIndex r h 0 = (c.queries*h+r)*4 := by
    unfold Call.logIndex
    rw [Nat.mul_zero,Nat.zero_add,Nat.mul_comm h,Nat.mul_comm 4]
  rw [eq] at mem fit
  refine Go.alu (ns:=[0,t%32]) (w:=t%32) code rfl rfl rfl rfl rfl ?_ ?_
  · change (0 ||| (t%32)) % 2^32 = _
    rw [Nat.zero_or,Nat.mod_eq_of_lt (by omega)]
  refine Go.alu (ns:=[t%32,0]) (w:=ind (t%32 ≠ 0)) code rfl rfl rfl rfl rfl ?_ ?_
  · rw [a_ne,Nat.mod_eq_of_lt (show t%32 < 2^32 by omega)]
    rfl
  refine Go.alu (ns:=[ind (t%32 ≠ 0),0]) (w:=ind (t%32 ≠ 0)) code rfl rfl rfl rfl rfl ?_ ?_
  · unfold ind; split <;> rfl
  by_cases lead : t%32 = 0
  · rw [leader,if_pos lead,List.singleton_append]
    refine Go.past (w:=ind (t%32 ≠ 0)) code rfl rfl rfl (ind_zero (by omega)) ?_
    refine Go.alu (ns:=[r,0]) (w:=0) code rfl rfl rfl rfl rfl ?_ ?_
    · rw [a_lts,small64 _ (by omega),small64 _ (by omega),ind_zero (by omega)]
    refine Go.alu (ns:=[c.queries]) code rfl rfl rfl rfl rfl (cvt_s (by omega)) ?_
    refine Go.alu (ns:=[r,c.queries]) (w:=0) code rfl rfl rfl rfl rfl ?_ ?_
    · rw [a_ges,small64 _ (by omega),small64 _ (by omega),ind_zero (by omega)]
    refine Go.alu (ns:=[h,0]) (w:=0) code rfl rfl rfl rfl rfl ?_ ?_
    · rw [a_lts,toInt_small (by omega),toInt_small (by decide),ind_zero (by omega)]
    iterate 2 refine Go.alu (ns:=[0,0]) (w:=0) code rfl rfl rfl rfl rfl rfl ?_
    refine Go.alu (ns:=[h,16]) (w:=0) code rfl rfl rfl rfl rfl ?_ ?_
    · rw [a_ges,toInt_small (by decide),toInt_small (by omega),ind_zero (by omega)]
    refine Go.alu (ns:=[0,0]) (w:=0) code rfl rfl rfl rfl rfl rfl ?_
    refine Go.past (w:=0) code rfl rfl rfl rfl ?_
    refine Go.alu (ns:=[h]) (w:=h) code rfl rfl rfl rfl rfl ?_ ?_
    · rw [a_cvt]; omega
    refine Go.alu (ns:=[c.queries,h,r]) (w:=c.queries*h+r) code rfl rfl rfl rfl rfl
      ((a_mad ..).trans (Nat.mod_eq_of_lt (by omega))) ?_
    refine Go.alu (ns:=[c.queries*h+r,2]) (w:=(c.queries*h+r)*4) code rfl rfl rfl rfl rfl ?_ ?_
    · rw [a_shl (P:=4) (by decide),Nat.mod_eq_of_lt (by omega)]
    refine Go.alu (ns:=[c.base .lse,(c.queries*h+r)*4]) (w:=c.base .lse+(c.queries*h+r)*4) code
      rfl rfl rfl rfl rfl ((a_add ..).trans (Nat.mod_eq_of_lt fit)) ?_
    refine put_value (pc:=322) code rfl rfl
      (address (x:=c.base .lse+(c.queries*h+r)*4) rfl (Int.add_zero _) fit)
      rfl mem allowed (Go.sel ?_ next)
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  · rw [leader,if_neg lead,List.nil_append]
    refine Go.taken (w:=ind (t%32 ≠ 0)) code rfl rfl rfl (ind_ne.mpr lead)
      (Go.mono (Go.sel ?_ next) (by omega))
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

end Lachesis.FA4SplitContext.Combine
