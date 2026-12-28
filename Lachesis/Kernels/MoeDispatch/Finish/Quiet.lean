import Kernels.MoeDispatch.Send.Plan
import Kernels.MoeDispatch.Observed

/-! # The route and transfer records that cannot block

Check quietness once for each preload and each column,
even for a malformed pointer leading to an explicit failure. -/

namespace Lachesis.Dispatch.Finish
open Front Send

variable {S : Launches} {C : Calls} {t : S.Thread}
    {i j r u n z m : Nat}

def Quiet (rc : Record) : Prop :=
  ∀ st ∈ rc.own, ∀ a : Lachesis.Access Location Empty .thread, .acc a ∈ st → a.op.blocks = false

namespace Quiet

theorem parameter (κ : Fin S.launches.length) (p : Var) (o k : Nat) (v : Val) :
    Quiet (argumentRead (S:=S) κ p o k v) := by simp [Quiet,argumentRead,Op.blocks]

theorem load (ls : List (List Location)) (s : Strength Rd) (v : Told) :
    Quiet (readVec ls s v) := by
  intro st hs a ha
  obtain rfl := List.mem_singleton.mp hs
  obtain ⟨⟨p,q⟩,_,h⟩ := List.mem_map.mp ha
  cases h
  rfl

theorem store (ls : List (List Location)) (s : Strength Wr) (k : Nat) (xs : List Nat) :
    Quiet (writeVec ls s k xs) := by
  intro st hs a ha
  obtain rfl := List.mem_singleton.mp hs
  obtain ⟨⟨p,q⟩,_,h⟩ := List.mem_map.mp ha
  cases h
  rfl

theorem vector (e : Env Reg Location) (v : Nat) (xs : List Nat) :
    Quiet (vectorStore e v xs) := by
  unfold vectorStore; split
  · exact store _ _ _ _
  · simp [Quiet,StepOut.fail]

theorem ticket (a b o : Nat) (w : Wr) (v : AllReduce.VectorRead) :
    Quiet (increment a b o w v) := by simp [Quiet,increment,Op.blocks]

theorem fence (f : Fence) : Quiet ⟨[[.fence f]],[]⟩ := by simp [Quiet]

private theorem branches {p : Prop} [Decidable p] {a b : Actions} :
    (∀ e ∈ (if p then a else b), Quiet e.2) ↔
      (p → ∀ e ∈ a, Quiet e.2) ∧ (¬p → ∀ e ∈ b, Quiet e.2) := by split <;> simp_all

theorem widths (κ : Fin S.launches.length) :
    ∀ e ∈ widthReads (S:=S) κ i, Quiet e.2 := by
  simp [widthReads,Quiet,Router.pairRead,Op.blocks]

theorem inputs (κ : Fin S.launches.length) (x : Inputs) :
    ∀ e ∈ preload (S:=S) κ C i j r z u x, Quiet e.2 := by
  unfold preload
  split_ifs <;> simp [sourceRead,field,parameter,load]

theorem columns (x : Inputs) (ds : Nat → VectorRead) :
    ∀ e ∈ fan (S:=S) t i u x ds, Quiet e.2 := by
  unfold fan
  split
  · simp
  rintro ⟨idx,rc⟩ mem
  obtain ⟨a,_,h⟩ := (Loop.mem _ _ _ _).mp mem
  suffices ∀ a i d, ∀ e ∈ forward (S:=S) t u x a i d, Quiet e.2 from this _ _ _ _ h
  intro a i d
  unfold forward
  split_ifs <;> simp [destRead,load,vector]

theorem publish (a : Lane) :
    ∀ e ∈ a.publishAt (S:=S) t C i j r z u, Quiet e.2 := by
  simp only [Lane.publishAt,allocation,maps,cells,liveCells,nullCells,destWrite,cellFields,
    List.forall_mem_append,List.forall_mem_cons,branches,
    field,parameter,ticket,store]
  simp

theorem enter :
    ∀ e ∈ admission t.1.val ++ beginGrid (S:=S) t.1 (entry t.1.val) n, Quiet e.2 := by
  simp only [admission,beginGrid,arguments,scalar,List.forall_mem_append,List.forall_mem_cons,
    branches,parameter]
  simp [Quiet]

theorem counts (a : Count) :
    ∀ e ∈ a.records (S:=S) t.1 C i r u, Quiet e.2 := by
  simp only [Count.records,branches,List.forall_mem_cons,field,parameter,load,store]
  simp

end Quiet
end Lachesis.Dispatch.Finish
#print axioms Lachesis.Dispatch.Finish.Quiet.columns
