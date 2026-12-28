import Kernels.FA4SplitContext.MatrixSlots

/-! # No other matrix issue occurs in the visit -/
namespace Lachesis.FA4SplitContext.Tile.Matrix.Index
open Front Flow Prepare
open Dispatch (Location)
variable {e : Env Reg Location} {x u n j k d i : Nat}

open Slots

set_option maxHeartbeats 900000
set_option maxRecDepth 4096

private theorem first :
    Slots (initialScores e e.lane x 0 0 ++ nextScores e e.lane x 0 0) 0 (Chosen n) := by
  simp only [initialScores,nextScores,give,scores,only,if_pos rfl,
    Slots.append,Slots.cons,Slots.nil,Slots.swap,Slots.test,Slots.fence,Slots.commit,if_true,false_implies,true_and,and_true,
    List.length_cons,List.length_append,List.length_nil,run_length]
  constructor
  · apply run
    intro d hd
    exact ⟨0,by decide,0,Nat.zero_le _,.inl ⟨d,hd,rfl⟩⟩
  apply run
  intro d hd
  exact ⟨1,by decide,0,Nat.zero_le _,.inl ⟨d,hd,rfl⟩⟩

private theorem regular (lt : j<n) :
    Slots (lower e e.lane x j j ++ upper e e.lane x j j) (40+62*j) (Chosen n) := by
  simp only [lower,upper,give,sums,scores,only,if_pos rfl,
    Slots.append,Slots.cons,Slots.nil,Slots.swap,Slots.test,Slots.fence,Slots.commit,if_true,false_implies,true_and,and_true,
    List.length_cons,List.length_append,List.length_nil,run_length]
  have value (u d : Nat) (hu : u<2) (hd : d<4) {i : Nat}
      (eq : i=40+62*j+(5+29*u+(if d<2 then 2+d else 4+d))) : Chosen n i := by
    exact ⟨u,hu,j,lt.le,.inr ⟨d,hd,by rw [v,start,if_neg lt.ne]; exact eq⟩⟩
  have score (u : Nat) (hu : u<2) {i d : Nat} (hd : d<12)
      (eq : i=40+62*j+17+29*u+d) : Chosen n i := by
    exact ⟨u,hu,j+1,lt,.inl ⟨d,hd,by rw [q,if_neg (by omega),Nat.add_sub_cancel]; exact eq⟩⟩
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · refine ⟨⟨⟨fun _ => value 0 0 (by decide) (by decide) ?_,
      fun _ => value 0 1 (by decide) (by decide) ?_⟩,
      fun _ => value 0 2 (by decide) (by decide) ?_⟩,
      fun _ => value 0 3 (by decide) (by decide) ?_⟩ <;> norm_num <;> omega
  · apply run
    exact fun _ hd => score 0 (by decide) hd (by omega)
  · refine ⟨⟨⟨fun _ => value 1 0 (by decide) (by decide) ?_,
      fun _ => value 1 1 (by decide) (by decide) ?_⟩,
      fun _ => value 1 2 (by decide) (by decide) ?_⟩,
      fun _ => value 1 3 (by decide) (by decide) ?_⟩ <;> norm_num <;> omega
  apply run
  exact fun _ hd => score 1 (by decide) hd (by omega)

private theorem last :
    Slots (lastPair e e.lane x n n) (40+62*n) (Chosen n) := by
  simp only [lastPair,give,sums,only,if_pos rfl,
    Slots.append,Slots.cons,Slots.nil,Slots.swap,Slots.test,Slots.fence,Slots.commit,if_true,false_implies,true_and,and_true,
    List.length_cons,List.length_append,List.length_nil]
  have value (u d : Nat) (hu : u<2) (hd : d<4) {i : Nat}
      (eq : i=40+62*n+(10+13*u+(if d<2 then 2+d else 4+d))) : Chosen n i := by
    exact ⟨u,hu,n,le_rfl,.inr ⟨d,hd,by rw [v,start,if_pos rfl]; exact eq⟩⟩
  refine ⟨?_,?_⟩
  · refine ⟨⟨⟨fun _ => value 0 0 (by decide) (by decide) ?_,
      fun _ => value 0 1 (by decide) (by decide) ?_⟩,
      fun _ => value 0 2 (by decide) (by decide) ?_⟩,
      fun _ => value 0 3 (by decide) (by decide) ?_⟩ <;> norm_num <;> omega
  · refine ⟨⟨⟨fun _ => value 1 0 (by decide) (by decide) ?_,
      fun _ => value 1 1 (by decide) (by decide) ?_⟩,
      fun _ => value 1 2 (by decide) (by decide) ?_⟩,
      fun _ => value 1 3 (by decide) (by decide) ?_⟩ <;> norm_num <;> omega

private theorem all_rounds :
    Slots (rounds e e.lane x j j n) (40+62*j) (Chosen (j+n)) := by
  induction n generalizing j with
  | zero => exact last
  | succ n ih =>
    rw [rounds,Slots.append]
    have len : (lower e e.lane x j j ++ upper e e.lane x j j).length = 62 := by
      simp only [lower,upper,give,sums,scores,only,if_pos rfl,
        List.length_cons,List.length_append,List.length_nil,run_length]
      try rfl
    rw [len,show 40+62*j+62=40+62*(j+1) by omega]
    exact ⟨regular (by omega),by rw [show j+(n+1)=j+1+n by omega]; exact ih (j:=j+1)⟩

theorem all_slots : Slots (visit e e.lane x 0 0 n) 0 (Chosen n) := by
  rw [visit,Slots.append]
  refine ⟨first,?_⟩
  have len : (initialScores e e.lane x 0 0 ++ nextScores e e.lane x 0 0).length=40 := by
    simp only [initialScores,nextScores,give,scores,only,if_pos rfl,
      List.length_cons,List.length_append,List.length_nil,run_length]
    try rfl
  rw [len]
  simpa only [Nat.zero_add] using (all_rounds (j:=0) (e:=e) (x:=x) (n:=n))

end Lachesis.FA4SplitContext.Tile.Matrix.Index
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.Index.all_slots
