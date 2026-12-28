import Kernels.FA4SplitContext.FVisitGive
import Kernels.FA4SplitContext.FVisitSites
import Kernels.FA4SplitContext.FVisitRegions

/-! # Advancing the lane's position through the actual trace -/
namespace Lachesis.FA4SplitContext.Tile.Visit
open Front Flow W15
open Dispatch (Record Location)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {s z : State} {r : Record} {H : History c S p f a} {i : Nat}

structure Position (H : History c S p f a) (t : S.Thread) (i : Nat) (s : State) : Prop where
  body : Tile.body s.pc
  guards : Live.Known gates (t.2.2.val/32) s
  ok : allowed (t.2.2.val/32) (decide (0 < ord H t i)) (region s.pc)
  parity : Live.Known bits (bit s.pc (ord H t i)) s
  base : Live.Known fixed 0 s
  past : Prior H t i (phase s.pc)

structure Current (H : History c S p f a) (t : S.Thread) (i : Nat) (s : State) (r : Record) : Prop where
  pos : Position H t i s
  at_ : (H.runs t)[i]? = some r
  check : Verified t s.pc r
  other : ¬scheduler s.pc
  wait : first.contains s.pc →
    (observe s.pc (shared t.2.1.val 2368 8) ((ord H t i+1)%2 == 0)).shape 0 r
  give : last.contains s.pc → (release s.pc (shared t.2.1.val 2376 8)).shape 0 r

theorem Current.advance (C : Current H t i s r) (vis : H.Visible t i r)
    (move : change s.pc z.pc) :
    ord H t (i+1) = bump s.pc (ord H t i) ∧ Prior H t (i+1) (phase z.pc) := by
  have p := C.pos.past
  simp only [change] at move
  by_cases release : last.contains s.pc
  · have sep : last.all (fun pc => !first.contains pc) = true := by decide
    have before := List.all_eq_true.mp sep s.pc (by simpa using release)
    rw [Bool.not_eq_true'] at before
    rw [before,release] at move
    simp only [Bool.false_eq_true,↓reduceIte,Bool.and_eq_true,Nat.beq_eq] at move
    rw [move.1] at p
    rw [move.2,bump,if_pos release]
    have yes : ∃ e, Giving H t i e := by
      obtain ⟨v,rfl⟩ := C.give release
      obtain ⟨e,h⟩ := vis (k:=0) (j:=0) rfl
      exact ⟨e,v,h⟩
    exact ⟨next yes,p.give yes⟩
  have no : ¬∃ e, Giving H t i e :=
    fun ⟨_,h⟩ => release (at_give C.at_ C.check C.other h)
  rw [bump,if_neg release]
  refine ⟨skip no,?_⟩
  by_cases heard : first.contains s.pc
  · rw [if_pos heard] at move
    simp only [Bool.and_eq_true,Nat.beq_eq] at move
    rw [move.1] at p
    rw [move.2]
    apply p.take _ no
    obtain ⟨_,v,rfl⟩ := C.wait heard
    obtain ⟨e,h⟩ := vis (k:=1) (j:=0) rfl
    exact ⟨_,e,v,h⟩
  rw [if_neg heard,if_neg release] at move
  apply p.silent (fun _ _ h => heard (at_wait C.at_ C.check C.other h)) no
  simpa only [Bool.or_eq_true,Bool.and_eq_true,Nat.beq_eq,Nat.blt_eq,Nat.ble_eq,
    and_assoc] using move

theorem Current.proceed (C : Current H t i s r) (vis : H.Visible t i r)
    (ht : t.1.val = 1) (step : Next (S.prog.env t) s r z)
    (lt : z.pc < 5309) : Position H t (i+1) z := by
  have b := C.pos.body
  have le : s.pc < 5309 := by
    have := (decoded_step H ht step).1
    simp only [Tile.body,Bool.or_eq_true,Bool.and_eq_true,Nat.blt_eq,Nat.beq_eq] at b
    omega
  have hw : t.2.2.val/32 < 16 := by have := (limits H ht).2; omega
  obtain ⟨count,past⟩ := C.advance vis (motion H ht step le lt).1
  refine ⟨inside H ht step b,Live.propagate H ht closed (births hw) b C.pos.guards step,?_,?_,
    Live.propagate H ht fixedClosed fixedBirth b C.pos.base step,past⟩
  · rw [count,used]
    exact move H ht C.pos.guards step le lt C.pos.ok
  rw [count]
  exact bits_step H ht step b le lt hw C.pos.ok C.pos.parity

end Lachesis.FA4SplitContext.Tile.Visit
