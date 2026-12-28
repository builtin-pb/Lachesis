import Kernels.SpeculativeTree.LoopCore

/-! State and store list for a single row of siblings. The record
characterization is by membership, so identical writes may repeat. -/

namespace Lachesis.SpeculativeTree.Loop
open Front Flow

def ready (x : Batch) (b p j a : Nat) : List Nat → Nat × Regs
  | [] => (106, stopped x b p j)
  | i::_ => (59, scan x b p j i a)

def nextRow (x : Batch) (b p j : Nat) : Option Nat → Nat × Regs
  | none => (110, afterLoop x b p j)
  | some i => (if j+2 < x.depth then 51 else 110, beforeLoop x b i (j+1))

def rowWrites (x : Batch) (b p j : Nat) (r : List Nat × Option Nat) :
    List (Tensor × Nat × Nat) :=
  r.1.map (fun z => (Tensor.draft,x.cell b p z,(x.tree b).prob p z)) ++
    match r.2 with
    | none => []
    | some i => [(Tensor.predict,x.row b p,(x.tree b).token i),
                 (Tensor.path,b*x.depth+j+1,x.row b i)]

variable {S : Launches} {x : Batch} {t : S.Thread} {b p j i : Nat}
  {rs : List (Nat × Record)} {zs : List Nat} {w : Walk}

theorem no_child (h : Effects (S:=S) x t rs (rowWrites x b p j (zs,none))) :
    Effects (S:=S) x t rs (loopWrites x b p j ⟨[],zs.map (p,·),p⟩) := by
  simpa [loopWrites,rowWrites,List.map_map,Function.comp_def] using h

set_option maxHeartbeats 800000 in
theorem accepted (h : Effects (S:=S) x t rs
    (rowWrites x b p j (zs,some i) ++ loopWrites x b i (j+1) w)) :
    Effects (S:=S) x t rs
      (loopWrites x b p j ⟨i::w.accepted,zs.map (p,·) ++ w.rejected,w.stop⟩) := by
  refine h.regroup fun a z v => ?_
  have idx : ((i::w.accepted).zipIdx.map fun (q,h) =>
      (Tensor.path, b*x.depth+j+1+h, x.row b q)) =
      (Tensor.path,b*x.depth+j+1,x.row b i) ::
      (w.accepted.zipIdx.map fun (q,h) => (Tensor.path,b*x.depth+(j+1)+1+h,x.row b q)) := by
    rw [List.zipIdx_cons,List.zipIdx_succ,List.map_cons,List.map_map]
    refine congrArg (List.cons _) (List.map_congr_left ?_)
    rintro ⟨q,h⟩ _
    dsimp only [Function.comp_def]
    congr 2
    omega
  simp only [rowWrites,loopWrites,idx,List.zip_cons_cons,List.map_append,List.map_cons,
    List.map_map,Function.comp_def,List.mem_append,List.mem_cons,List.not_mem_nil,or_false]
  tauto

theorem last_child (h : Effects (S:=S) x t rs (rowWrites x b p j (zs,some i))) :
    Effects (S:=S) x t rs (loopWrites x b p j ⟨[i],zs.map (p,·),i⟩) := by
  have e : loopWrites x b i (j+1) ⟨[],[],i⟩ = [] := rfl
  have h' := h.append (Effects.nil (t:=t))
  rw [List.append_nil,← e] at h'
  simpa only [List.append_nil] using accepted h'

end Lachesis.SpeculativeTree.Loop
