import Kernels.SpeculativeTree.WalkTrace

/-! # A walk position determines its request

In a marked cell, the request, parent and token can all be recovered
from the index. Repeated rejections of that pair store the same bits. -/
namespace Lachesis.SpeculativeTree
open Front Chunk

def Batch.owner (x : Batch) (a : Tensor) (i : Nat) : Nat :=
  match a with
  | .predict => i/x.nodes
  | .path => i/x.depth
  | .draft => i/x.vocab/x.nodes
  | .metadata => i/3
  | _ => i

theorem major {b n i : Nat} (hi : i < n) : (b*n+i)/n = b := by
  rw [Nat.mul_comm b,Nat.mul_add_div (by omega),Nat.div_eq_of_lt hi,Nat.add_zero]

variable {x : Batch} {k : KLaunch} {a : Tensor} {i b v : Nat}

theorem Batch.pathFacts (h : x.Inputs k) (hb : b < x.size) :
    PathFacts 0 x.nodes x.vocab (x.depth-1) (path x b) :=
  Lachesis.SpeculativeTree.pathFacts (h.trees _ hb) h.sizes.2.2.1

theorem walk_word (h : x.Inputs k) (hb : b < x.size) (hw : (a,i,v) ∈ walkWrites x b) :
    i < x.length a ∧ x.owner a i = b := by
  have f := Batch.pathFacts h hb
  have hd := h.depth.1
  have size := h.sizes.2.1
  simp only [walkWrites,loopWrites,published,List.mem_append,List.mem_singleton,
    List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hw
  rcases hw with ((⟨rfl,rfl,_⟩|((p|q)|d))|⟨rfl,rfl,_⟩|⟨rfl,rfl,_⟩|⟨rfl,rfl,_⟩|⟨rfl,rfl,_⟩)
  · exact ⟨by simpa [Batch.length] using (h.path_lt hb hd h.sizes.2.2.1).1,
      by simpa [Batch.owner] using (major (b:=b) hd)⟩
  · obtain ⟨⟨n,z⟩,hm,eq⟩ := List.mem_map.mp p
    cases eq
    have hn : n < x.nodes := by
      rcases List.mem_cons.mp (List.of_mem_zip hm).1 with rfl|g
      · exact h.sizes.2.2.1
      · exact f.inside _ g
    exact ⟨Batch.row_lt hb hn,major hn⟩
  · obtain ⟨⟨n,z⟩,hm,eq⟩ := List.mem_map.mp q
    cases eq
    have hz : z < (path x b).accepted.length := by simpa using (List.mem_zipIdx' hm).1
    have hdz : 1+z < x.depth := by have := f.cap; omega
    have lo := Nat.mul_le_mul_right x.depth hb
    rw [Nat.succ_mul] at lo
    rw [Nat.add_assoc]
    exact ⟨by change _ < x.size*x.depth; omega,major hdz⟩
  · obtain ⟨⟨n,z⟩,hm,eq⟩ := List.mem_map.mp d
    cases eq
    obtain ⟨hn,hz,_⟩ := f.marks _ _ hm
    exact ⟨Batch.cell_lt hb hn hz,by simp only [Batch.owner,Batch.cell,Batch.row,major hz,major hn]⟩
  · exact ⟨hb,rfl⟩
  all_goals simp only [Batch.length,Batch.owner]; omega

def metaValue (x : Batch) (b i : Nat) :=
  if i = 0 then row x b * x.vocab else if i = 1 then (path x b).accepted.length else row x b

theorem walk_metadata {c : Nat} (hc : c < 3) :
    (Tensor.metadata,3*b+c,v) ∈ walkWrites x b ↔ v = metaValue x b c := by
  simp only [walkWrites,loopWrites,published,List.mem_append,List.mem_singleton,List.mem_cons,
    List.mem_map,List.not_mem_nil,Prod.mk.injEq,reduceCtorEq,false_and,and_false,
    exists_false,or_false,false_or,true_and]
  unfold metaValue row
  interval_cases c <;> simp <;> omega

theorem walk_draft (h : x.Inputs k) (hb : b < x.size) {p z : Nat}
    (hz : z < x.vocab) :
    (Tensor.draft,x.cell b p z,v) ∈ walkWrites x b ↔
      (p,z) ∈ (path x b).rejected ∧ v = (x.tree b).prob p z := by
  simp only [walkWrites,loopWrites,published,List.mem_append,List.mem_singleton,List.mem_cons,
    List.mem_map,List.not_mem_nil,Prod.mk.injEq,reduceCtorEq,false_and,and_false,
    exists_false,or_false,false_or,true_and]
  constructor
  · rintro ⟨⟨q,y⟩,hm,eq,val⟩
    have hy := ((Batch.pathFacts h hb).marks _ _ hm).2.1
    have er := congrArg (·/x.vocab) eq
    simp only [Batch.cell,major hz,major hy,Batch.row,Nat.add_right_inj] at er
    subst q
    have ey : y = z := Nat.add_left_cancel eq
    subst y
    exact ⟨hm,val.symm⟩
  · rintro ⟨hm,rfl⟩
    exact ⟨⟨p,z⟩,hm,rfl,rfl⟩

end Lachesis.SpeculativeTree
