import Kernels.FA4Backward.Main.ComputeValueSites

/-! # Query iteration and dynamic position of each product

Warmup and drain are on opposite sides of an intervening turn.
The turn for tile s produces dK and dQ of s, but scores, dP
and dV for tile s+1. -/

namespace Lachesis.Backward.Main.Issuer
open Front Setup

set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

variable {S : Launches} {D : Setup S} {t : S.Thread} {s i q k : Nat} {x : Act}

private theorem warm_at (hit : (warm D t)[k]? = some x) : (products D t)[k]? = some x := by
  rw [products,List.getElem?_append_left (List.getElem?_eq_some_iff.mp hit).1]
  exact hit

private theorem skip_warm (elect : lane t = leader D t) (k : Nat) :
    (products D t)[53+k]? = (turns D t 0 (more D t) ++ a1446 D t (more D t))[k]? := by
  have len := (warm_sites elect).1
  rw [products,List.getElem?_append_right (by omega),show 53+k-(warm D t).length = k+1 by omega,
    List.getElem?_cons_succ]

private theorem turn_at (elect : lane t = leader D t) (hs : s < more D t)
    (hit : (turn D t s)[k]? = some x) :
    (products D t)[53+98*s+k]? = some x := by
  have hk := (List.getElem?_eq_some_iff.mp hit).1
  rw [(turn_sites elect s).1] at hk
  have localAt : (turns D t 0 (more D t))[98*s+k]? = some x := by
    rw [turns,← List.range_eq_range',List.flatMap_def,flatten_getElem? (n:=98)
      (fun l hl => by
        obtain ⟨j,_,rfl⟩ := List.mem_map.mp hl
        exact (turn_sites elect j).1) hk,
      List.getElem?_map,List.getElem?_range hs,Option.map_some,Option.bind_some]
    exact hit
  rw [Nat.add_assoc,skip_warm elect,List.getElem?_append_left
    (List.getElem?_eq_some_iff.mp localAt).1]
  exact localAt

private theorem drain_at (elect : lane t = leader D t) (last : s = more D t)
    (hit : (a1446 D t s)[k]? = some x) :
    (products D t)[53+98*s+k]? = some x := by
  have count (j : Nat) : (turn D t j).length = 98 := (turn_sites elect j).1
  have len : (turns D t 0 (more D t)).length = 98*s := by
    simp [turns,List.length_flatMap,count,last,Nat.mul_comm]
  rw [Nat.add_assoc,skip_warm elect,List.getElem?_append_right (by omega),len,
    Nat.add_sub_cancel_left,← last]
  exact hit

def scoreAt (s i : Nat) :=
  if s=0 then 7+i else 53+98*(s-1)+(4+i)

def gvAt (s i : Nat) :=
  if s=0 then 26+i else 53+98*(s-1)+(36+i)

def dvAt (s i : Nat) :=
  if s=0 then 42+i else 53+98*(s-1)+(88+i)

def dkAt (D : Setup S) (t : S.Thread) (s i : Nat) :=
  53+98*s+((if s=more D t then 9 else 23)+i)

def dqAt (D : Setup S) (t : S.Thread) (s q i : Nat) :=
  53+98*s+((if s=more D t then 26 else 50)+16*q+2*i)

theorem score_at (elect : lane t = leader D t) (hs : s < work D t) (hi : i < 8) :
    (products D t)[scoreAt s i]? = some (.mma (.score t 17408 1024 0 i)) := by
  cases s with
  | zero => exact warm_at ((warm_sites elect).2 i hi).1
  | succ s => exact turn_at elect (by unfold more; omega) (((turn_sites elect s).2.1 i hi).1)

theorem gv_at (elect : lane t = leader D t) (hs : s < work D t) (hi : i < 8) :
    (products D t)[gvAt s i]? = some (.mma (.score t 50176 115712 256 i)) := by
  cases s with
  | zero => exact warm_at ((warm_sites elect).2 i hi).2.1
  | succ s => exact turn_at elect (by unfold more; omega) (((turn_sites elect s).2.1 i hi).2.2.1)

theorem dv_at (elect : lane t = leader D t) (hs : s < work D t) (hi : i < 8) :
    (products D t)[dvAt s i]? =
      some (.mma (.kv t 0 82944 i (if i=0 then s != 0 else true))) := by
  cases s with
  | zero =>
    rw [show (if i=0 then (0:Nat) != 0 else true) = (i != 0) by cases i <;> rfl]
    exact warm_at ((warm_sites elect).2 i hi).2.2
  | succ s =>
    rw [show (if i=0 then s+1 != 0 else true) = true by split <;> rfl]
    exact turn_at elect (by unfold more; omega) (((turn_sites elect s).2.1 i hi).2.2.2)

theorem dk_at (elect : lane t = leader D t) (hs : s < work D t) (hi : i < 8) :
    (products D t)[dkAt D t s i]? =
      some (.mma (.kv t 256 99328 i (if i=0 then s != 0 else true))) := by
  unfold dkAt
  split
  next last => exact drain_at elect last ((drain_sites elect s).1 i hi)
  next ne =>
    exact turn_at elect (by unfold more at ne ⊢; omega) (((turn_sites elect s).2.1 i hi).2.1)

theorem dq_at (elect : lane t = leader D t) (hs : s < work D t) (hq : q < 2) (hi : i < 8) :
    (products D t)[dqAt D t s q i]? =
      some (.mma (.dq t q i (if i=0 then q != 0 else true))) := by
  unfold dqAt
  split
  next last => exact drain_at elect last ((drain_sites elect s).2 q hq i hi)
  next ne =>
    exact turn_at elect (by unfold more at ne ⊢; omega) ((turn_sites elect s).2.2 q hq i hi)

end Lachesis.Backward.Main.Issuer
#print axioms Lachesis.Backward.Main.Issuer.score_at
#print axioms Lachesis.Backward.Main.Issuer.gv_at
#print axioms Lachesis.Backward.Main.Issuer.dv_at
#print axioms Lachesis.Backward.Main.Issuer.dk_at
#print axioms Lachesis.Backward.Main.Issuer.dq_at
