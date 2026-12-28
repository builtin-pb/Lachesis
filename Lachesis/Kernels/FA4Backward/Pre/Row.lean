import Kernels.FA4Backward.Pre.Received

/-! # One packed query row

The logarithm is written by thread r. Its dot uses sixteen adjacent
threads, starting at 16*(r%16), and their (r/16)-th vector pair.
Record these witnesses with the actual writes for the main kernel. -/

namespace Lachesis.Backward.Pre
open Front Setup Script
open AllReduce (writeVec)
open FA4Causal (G negInf)
open Lachesis.Float (f32)
variable {S : Launches} {H : History S} {D : Setup S} {t : S.Thread}
  {c : Calculation} {x : Buffer} {b h i j z : Nat}

def packedRow (h i : Nat) := 4*(i%32) + h%4

structure AtRow (D : Setup S) (b h i : Nat) (t : S.Thread) : Prop extends Active D t where
  group : block t = linearIndex (D.c.tiles,D.c.packs,D.c.batch) (i/32,h/4,b)
  by_batch : batch D t = b
  by_head : head D t (packedRow h i) = h
  by_token : token D t (packedRow h i) = i

theorem pick (D : Setup S) (hb : b < D.c.batch) (hh : h < D.c.channels .q) (hi : i < D.c.queries)
    {n : Nat} (hn : n < 256) : ∃ t, AtRow D b h i t ∧ tid t = n := by
  have ht : i/32 < D.c.tiles := by
    have full := D.inv.sizes.full
    unfold Call.tiles; omega
  have hp : h/4 < D.c.packs := by
    simp only [Call.channels,Call.packs] at hh ⊢; omega
  obtain ⟨v,⟨hv,idx,eq⟩,_⟩ := D.pre_thread ht hp hb hn
  obtain ⟨m,a,q⟩ := xyz_coords v ht hp idx
  refine ⟨v,⟨⟨hv⟩,idx,q,?_,?_⟩,eq⟩
  · unfold head pack packedRow
    omega
  unfold token tile packedRow
  omega

def Saved (D : Setup S) (H : History S) (b h i : Nat) (x : Buffer) (w : Nat) :=
  ∃ t, AtRow D b h i t ∧ ∃ k : Nat, (H.runs t)[k]? =
    some (writeVec (D.vector t (statistic D.c x b h i) 4 1) .weak 4 [w])

theorem AtRow.log (a : AtRow D b h i t) (p : tid t = packedRow h i)
    (r : Computed D H t c) (all : ∀ k, H.Covered t k) (cf : Confined D.c D.A.ℓ H.X) :
    ∃ w u q, Saved D H b h i .log₂ w ∧
      G .mul [savedLog D.c D.A.ℓ b h i,0x3fb8aa3b] u ∧
      (AluOp.fsetp ⟨true,false,true,true⟩ f32 false 1).gives
        [savedLog D.c D.A.ℓ b h i,negInf] q = true ∧ AluOp.selp.gives [u,0,q] w = true := by
  have lt : tid t < 128 := by unfold packedRow at p; omega
  have load := r.log a.toActive all cf lt
  rw [p,a.by_batch,a.by_head,a.by_token] at load
  have out := r.1.2.2.2
  rw [LogStore,ite_eq_left lt,load] at out
  obtain ⟨u,q,w,store,op⟩ := out
  obtain ⟨k,hr⟩ := r.record (r:=logRecord D t w) (by
    exact .tail _ (List.mem_append_left _ (by rw [store]; exact .head _)))
  rw [logRecord,stat,p,a.by_batch,a.by_head,a.by_token] at hr
  exact ⟨w,u,q,⟨t,a,k,hr⟩,op⟩

theorem AtRow.dot (a : AtRow D b h i t) (p : tid t = 16 * (packedRow h i%16))
    (r : Computed D H t c) : Saved D H b h i .dot (stage c (i%32/4) 4) := by
  have eq : part t (i%32/4) = packedRow h i := by unfold packedRow at p; unfold part packedRow; omega
  have zero : tid t%16 = 0 := by omega
  have mem : dotRecord D t (i%32/4) (sums c.steps (i%32/4)) ∈ dotLog D t (sums c.steps) := by
    rw [dotLog,ite_eq_left zero]
    exact List.mem_reverse.mpr (List.mem_map.mpr ⟨i%32/4,List.mem_range.mpr (by omega),rfl⟩)
  obtain ⟨k,hr⟩ := r.record (.tail _ (List.mem_append_right _ (List.mem_append_right _
    (List.mem_append_left _ mem))))
  rw [dotRecord,dotPtr,stat,eq,a.by_batch,a.by_head,a.by_token] at hr
  refine ⟨t,a,k,?_⟩
  rw [stage,ite_eq_right (by decide : (4 : Nat) ≠ 0),
    show 4*(i%32/4)+4-1 = 4*(i%32/4)+3 by omega]
  exact hr

end Lachesis.Backward.Pre
#print axioms Lachesis.Backward.Pre.AtRow.log
#print axioms Lachesis.Backward.Pre.AtRow.dot
