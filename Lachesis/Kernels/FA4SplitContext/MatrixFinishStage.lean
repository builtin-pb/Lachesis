import Kernels.FA4SplitContext.MatrixFinishOpening
import Kernels.FA4SplitContext.MatrixFinishConsumers
import Kernels.FA4SplitContext.SoftRank

/-! # Meeting numbers on the way to the release gate -/
namespace Lachesis.FA4SplitContext.Tile.Matrix
open Front Flow Prepare Exec
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {t : S.Thread} {H : History c S p f a} {σ : Stall c S p f a} {b : σ.E}
  {r : Record} {pc i j k l m n u x : Nat} {o : Access Location Empty .thread}
  {xs : List (Entry Location)} {y : Entry Location}


namespace Finish
open Soft (Pulse Prefix)

noncomputable def gateIndex (c : Call) (t : S.Thread) (xs : List (Entry Location)) :=
  (beforeRead c t ++ xs).length+1

noncomputable def gate (t : S.Thread) := named (S.prog.env t) 2160 2 416 true

theorem at_gate : (cmds c t xs)[gateIndex c t xs]?=some (gate t) := by
  rw [cmds,gateIndex,List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left]
  rfl

theorem gate_count :
    meetings ((cmds c t xs).take (gateIndex c t xs))+2 = meetings (cmds c t xs) := by
  rw [cmds,gateIndex,List.take_add_one,W15.meetings_append,W15.meetings_append,
    List.take_append_of_le_length le_rfl,List.take_length,List.getElem?_append_right le_rfl,
    Nat.sub_self]
  change meetings (beforeRead c t ++ xs)+1+2 = meetings (beforeRead c t ++ xs)+3
  rfl

theorem started_count (H : History c S p f a) (ht : t.1.val=1) :
    meetings ((cmds c t xs).take (beforeRead c t).length)=8 := by
  rw [cmds,List.append_assoc,List.take_append_of_le_length le_rfl,List.take_length]
  simpa using (before_read (accept:=fun _ => True) ht H).total

theorem past (pulse : ∀ y ∈ xs, Pulse (S.prog.env t) y)
    (lo : (beforeRead c t).length ≤ j) (get : (cmds c t xs)[j]?=some y) :
    Pulse (S.prog.env t) y ∨ j=gateIndex c t xs ∧ y=gate t := by
  rw [cmds] at get
  by_cases mid : j<(beforeRead c t ++ xs).length
  · rw [List.getElem?_append_left mid,List.getElem?_append_right lo] at get
    exact .inl (pulse _ (List.mem_of_getElem? get))
  have high := (List.getElem?_eq_some_iff.mp get).1
  rw [List.length_append] at high
  change j < (beforeRead c t ++ xs).length + 4 at high
  let d := (beforeRead c t ++ xs).length
  have choices : j=d ∨ j=d+1 ∨ j=d+2 ∨ j=d+3 := by unfold d;omega
  rw [List.getElem?_append_right (Nat.le_of_not_lt mid)] at get
  rcases choices with rfl|rfl|rfl|rfl
  · rw [show d-(beforeRead c t ++ xs).length=0 from Nat.sub_self _] at get
    cases Option.some.inj get
    exact .inl before
  · rw [Nat.add_sub_cancel_left] at get
    cases Option.some.inj get
    exact .inr ⟨rfl,rfl⟩
  · rw [Nat.add_sub_cancel_left] at get
    cases Option.some.inj get
    exact .inl after
  rw [Nat.add_sub_cancel_left] at get
  cases Option.some.inj get
  exact .inl .endStep

def Ahead (H : History c S p f a) (t : S.Thread) (n : Nat) :=
  ∀ m, 8≤ m → m< n → W15.Joined H t m

theorem progress (pulse : ∀ y ∈ xs, Pulse (S.prog.env t) y)
    (ht : t.1.val=1) (lo : (beforeRead c t).length ≤ j)
    (pre : Prefix σ.H t (cmds c t xs) j) :
    Ahead σ.H t (meetings ((cmds c t xs).take j)) := by
  intro m low lt
  let d := (beforeRead c t).length
  let ys := cmds c t xs
  change m < meetings (ys.take j) at lt
  have count : meetings (ys.take d)=8 := started_count σ.H ht
  rw [← Nat.add_sub_of_le lo,List.take_add,W15.meetings_append] at lt
  have diff : m-meetings (ys.take d) < meetings ((ys.drop d).take (j-d)) := by unfold d at *; omega
  obtain ⟨k,y,hx,eq,one⟩ := W15.ordinal (fun y h => by
    obtain ⟨k,get⟩ := List.mem_iff_getElem?.mp (List.mem_of_mem_take h)
    rw [List.getElem?_drop] at get
    rcases past pulse (Nat.le_add_right _ _) get with p|⟨_,rfl⟩
    · exact p.unit
    exact le_rfl) diff
  have small : k < j-d := (List.getElem?_eq_some_iff.mp hx).1.trans_le (by simp [List.length_take])
  rw [List.getElem?_take_of_lt small,List.getElem?_drop] at hx
  rw [List.take_take,Nat.min_eq_left small.le] at eq
  obtain ⟨_,_,_,_,_,_,hr,shape,ok,vis⟩ := pre.entry (by omega) hx
  change y.shape (meetings (ys.take (d+k))) _ at shape
  rw [List.take_add,W15.meetings_append,eq,Nat.add_sub_of_le (count.trans_le low)] at shape
  rcases past pulse (Nat.le_add_right _ _) hx with p|⟨_,rfl⟩
  · exact p.joined σ.clean shape one vis
  obtain ⟨s,v,_,rfl,rfl⟩ := named_done shape ok
  obtain ⟨a,ha⟩ := vis (k:=0) (j:=1) rfl
  exact ⟨a,_,_,_,_,ha⟩

end Finish
end Lachesis.FA4SplitContext.Tile.Matrix
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.Finish.progress
