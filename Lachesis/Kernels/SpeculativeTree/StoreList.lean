import Kernels.SpeculativeTree.WalkWord
import Kernels.SpeculativeTree.FineResult

/-! # Regroup the specification by the three producing grids -/
namespace Lachesis.SpeculativeTree
open Front Chunk CoarseStage
variable {x : Batch} {b : Nat} {w : Store}

private def put (b : Nat) (y : Tensor × Nat × Nat) :=
  Store.mk 0 (b/32) (b%32) y.1 y.2.1 y.2.2

private theorem preds (x : Batch) (b p z last k : Nat) (a : List Nat)
    (hl : (p :: a)[a.length]? = some last) :
    ((((p::a).map (x.row b)).zip (a.map (x.tree b).token ++ [z])).zipIdx k).map
      (fun ((i,y),j) => if j = k+a.length then Store.mk 2 b 0 .predict i y
                         else put b (.predict,i,y)) =
    ((p::a).zip a).map (fun (q,i) => put b (.predict,x.row b q,(x.tree b).token i)) ++
      [Store.mk 2 b 0 .predict (x.row b last) z] := by
  induction a generalizing p k with
  | nil =>
    simp at hl
    subst last
    simp
  | cons i is ih =>
    rw [List.map_cons,List.map_cons (f:=(x.tree b).token),List.cons_append,
      List.zip_cons_cons,List.zip_cons_cons,List.zipIdx_cons,List.map_cons,List.map_cons,
      List.map_cons,List.cons_append,List.length_cons]
    have ne : k ≠ k+(is.length+1) := by omega
    simp only [ne,↓reduceIte]
    rw [show k+(is.length+1) = k+1+is.length by omega]
    exact congrArg (List.cons _) (ih i (k+1) (by simpa using hl))

private theorem ids (x : Batch) (b : Nat) (a : List Nat) :
    (((0 :: a).map (x.row b)).zipIdx.map (fun (i,j) => put b (.path,b*x.depth+j,i))) =
    put b (.path,b*x.depth,x.row b 0) ::
      (a.zipIdx.map (fun (i,j) => put b (.path,b*x.depth+1+j,x.row b i))) := by
  rw [List.map_cons,List.zipIdx_cons,List.zipIdx_succ,List.map_cons,List.map_map,
    List.zipIdx_map,List.map_map]
  refine congrArg (List.cons _) (List.map_congr_left ?_)
  rintro ⟨q,h⟩ _
  simp only [Function.comp_def,Prod.map,id_eq]
  rw [show b*x.depth+(h+1) = b*x.depth+1+h by omega]

private theorem plane_mem (x : Batch) (b c : Nat) :
    let i := b*x.chunks+c
    let v := chunkSum (weights x b) c
    w ∈ [Store.mk 1 i 0 .sums i v, Store.mk 1 i 0 .sums (x.size*x.chunks+i) v,
      Store.mk 1 i 0 .valid i (chunkMax (weights x b) c)] ↔
    ∃ s < 3, w = Store.mk 1 i 0 (if s < 2 then .sums else .valid) (slot x b s c) (plane x b s c) := by
  intro i v
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · rintro (rfl|rfl|rfl)
    · exact ⟨0,by decide,rfl⟩
    · exact ⟨1,by decide,rfl⟩
    · exact ⟨2,by decide,rfl⟩
  rintro ⟨s,hs,rfl⟩
  interval_cases s
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr rfl)

set_option maxHeartbeats 500000 in
theorem mem_stores (hv : x.vocab ≤ 2097152) :
    w ∈ stores x b ↔
      (∃ a i v, (a,i,v) ∈ walkWrites x b ∧ w = Store.mk 0 (b/32) (b%32) a i v) ∨
      (∃ c < x.chunks, ∃ s < 3, w = Store.mk 1 (b*x.chunks+c) 0
        (if s < 2 then .sums else .valid) (slot x b s c) (plane x b s c)) ∨
      w = Store.mk 2 b 0 .predict (row x b) (Fine.result x b) := by
  have h : (∃ a i v, (a,i,v) ∈ walkWrites x b ∧ w = Store.mk 0 (b/32) (b%32) a i v) ↔
      w ∈ (walkWrites x b).map (put b) := by
    rw [List.mem_map]
    constructor
    · rintro ⟨a,i,v,hm,rfl⟩
      exact ⟨(a,i,v),hm,rfl⟩
    rintro ⟨⟨a,i,v⟩,hm,rfl⟩
    exact ⟨a,i,v,hm,rfl⟩
  rw [h,Fine.result_draw hv]
  have last : (0::(path x b).accepted)[(path x b).accepted.length]? = some (path x b).stop :=
    walk_last
  have hp := preds x b 0 (draw (weights x b) x.vocab (supplied x b))
    (path x b).stop 0 _ last
  simp only [Nat.zero_add] at hp
  let a := (path x b).accepted
  let v := draw (weights x b) x.vocab (supplied x b)
  change w ∈ (((((0::a).map (x.row b)).zip (a.map (x.tree b).token ++ [v])).zipIdx).map
      (fun ((i,y),j) => if j = a.length then Store.mk 2 b 0 .predict i y
                         else put b (.predict,i,y)) ++
    (((0 :: a).map (x.row b)).zipIdx.map fun (i,j) => put b (.path,b*x.depth+j,i)) ++
    ((path x b).rejected.map fun (p,z) => put b (.draft,x.cell b p z,(x.tree b).prob p z)) ++
    (published x b (path x b).stop a.length).map (put b) ++
    (List.range x.chunks).flatMap (fun c =>
      let i := b*x.chunks+c
      let z := chunkSum (weights x b) c
      [Store.mk 1 i 0 .sums i z,Store.mk 1 i 0 .sums (x.size*x.chunks+i) z,
        Store.mk 1 i 0 .valid i (chunkMax (weights x b) c)])) ↔ _
  unfold a v
  rw [hp,ids]
  simp only [List.mem_append,List.mem_flatMap,List.mem_range,plane_mem]
  simp only [walkWrites,loopWrites,List.map_append,List.map_map,Function.comp_def,
    List.mem_append,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false,
    Nat.add_zero,row]
  exact (show ∀ a b c d e f g : Prop, (((((a ∨ b) ∨ c ∨ d) ∨ e) ∨ f) ∨ g) ↔
      ((c ∨ (a ∨ d) ∨ e) ∨ f) ∨ g ∨ b from by intros; tauto) _ _ _ _ _ _ _

end Lachesis.SpeculativeTree
