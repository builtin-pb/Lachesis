import Kernels.FA4SplitContext.MatrixReserveJoin
import Kernels.FA4SplitContext.SoftCollectives

/-! # Candidate waits of the matrix warp after allocation -/
namespace Lachesis.FA4SplitContext.Tile.Matrix
open Front Flow Prepare Exec
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {t : S.Thread} {H : History c S p f a} {σ : Stall c S p f a} {b : σ.E}
  {r : Record} {pc i j k l m n u x : Nat} {o : Access Location Empty .thread}
  {xs : List (Entry Location)} {y : Entry Location}


namespace Finish

open Soft (Pulse)
variable {e : Env Reg Location} {winner : Fin 32} {off : Nat}

private theorem product {op : Mma} {a b : List Location} : Pulse e (multiply pc x op a b) :=
  .quiet rfl (by rintro _ _ ⟨_,_,_,_,rfl⟩ a h; simp at h)

private theorem commit : Pulse e (signal pc x off) :=
  .quiet rfl (by rintro _ _ ⟨_,rfl⟩ a h; simp at h)

private theorem elected : (∀ z ∈ only e winner y, Pulse e z) ↔ (winner = e.lane → Pulse e y) := by
  unfold only
  split <;> simp [*]

private theorem slices {u st : Nat} : ∀ y ∈ products e winner pc x u st, Pulse e y := by
  intro a ha
  obtain ⟨i,_,inSlice⟩ := List.mem_flatMap.mp ha
  exact (elected.mpr (fun _ => product)) _ inSlice

theorem body : ∀ y ∈ visit e winner x i k n, Pulse e y := by
  have remaining (j : Nat) : ∀ y ∈ rounds e winner x k j n, Pulse e y := by
    induction n generalizing k j with
    | zero =>
      simp only [rounds,lastPair,give,sums,sum,List.forall_mem_cons,List.forall_mem_append,
        List.not_mem_nil,false_implies,implies_true,true_and,and_true,Pulse.meeting,
        Pulse.observe,Pulse.fence,elected,commit,product]
    | succ n ih =>
      rw [rounds]
      refine List.forall_mem_append.mpr ⟨?_,ih (k:=k+1) (j+1)⟩
      simp only [lower,upper,give,sums,sum,scores,List.forall_mem_cons,List.forall_mem_append,
        List.not_mem_nil,false_implies,implies_true,true_and,and_true,Pulse.meeting,
        Pulse.observe,Pulse.fence,elected,commit,product]
      exact ⟨slices,slices⟩
  rw [visit]
  refine List.forall_mem_append.mpr ⟨?_,remaining 0⟩
  simp only [initialScores,nextScores,give,scores,List.forall_mem_cons,List.forall_mem_append,
    List.not_mem_nil,false_implies,implies_true,true_and,and_true,Pulse.meeting,
    Pulse.observe,Pulse.fence,elected,commit]
  exact ⟨slices,slices⟩

theorem before : Pulse (S.prog.env t)
    (collective (S.prog.env t) 2159 0 (relinquish (S.prog.env t) t.2.1.val)) := by
  apply Pulse.one rfl
  rintro _ _ ⟨s,u,d,rest,_,rfl,step,rfl|⟨rfl,_⟩⟩
  · apply Soft.Joint.sync rfl
    unfold relinquish at step
    cases h : (S.prog.env t).leads <;> rw [h] at step <;> cases step
    · simp
    rintro (_|k) st h b hb block <;> cases h <;> cases List.mem_singleton.mp hb
    cases block
  exact Soft.Joint.refused (u:=u)

set_option maxRecDepth 8192 in
theorem after : Pulse (S.prog.env t)
    (collective (S.prog.env t) 2162 (Nat.pair 512 0) (Matrix.free (S.prog.env t) t.2.1.val)) := by
  apply Pulse.one rfl
  rintro _ _ ⟨s,u,d,rest,_,rfl,step,rfl|⟨rfl,_⟩⟩
  · apply Soft.Joint.sync rfl
    unfold Matrix.free at step
    cases h : (S.prog.env t).leads <;> rw [h] at step <;> cases step
    · simp
    rintro (_|k) st h b hb block <;> cases h
    rcases List.mem_cons.mp hb with eq|eq
    · cases eq; cases block
    cases List.mem_singleton.mp eq
    cases block
  exact Soft.Joint.refused (u:=u)

noncomputable def reads (c : FA4SplitContext.Call) (p : Launched) (t : S.Thread) :=
  read 1364 (shared t.2.1.val 312 4) 0 :: exchange (S.prog.env t) 1369 (fun _ => loQ 1 0) ::
    scan (S.prog.env t) (words c p.ℓ) (params t) c

theorem reads_pulse : ∀ y ∈ reads c p t, Pulse (S.prog.env t) y := by
  unfold reads scan inputs fetch countRead
  split_ifs <;> simp only [Tile.rounds,List.forall_mem_cons,List.forall_mem_append,
    List.not_mem_nil,false_implies,implies_true,true_and,and_true,Pulse.load,Pulse.meeting]

theorem chosen {b : Nat} :
    ∀ y ∈ choices (S.prog.env t) c (params t) b, Pulse (S.prog.env t) y := by
  unfold choices prior
  split <;> simp only [List.forall_mem_cons,List.forall_mem_append,
    List.not_mem_nil,false_implies,implies_true,true_and,and_true,Pulse.load,Pulse.meeting]

end Finish
end Lachesis.FA4SplitContext.Tile.Matrix
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.Finish.body
