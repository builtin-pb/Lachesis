import Kernels.SpeculativeTree.WalkWrite
import Kernels.SpeculativeTree.ChunkWrite
import Kernels.SpeculativeTree.FinalWrite
import Kernels.SpeculativeTree.Arrival
import Kernels.SpeculativeTree.BufferInitial

/-! # Classify each global write without assumptions about any load response -/
namespace Lachesis.SpeculativeTree
open Front Exec

def CanWrite (g : Nat) (a : Tensor) : Prop :=
  (g%3 = 0 ∧ a ∈ [Tensor.path,.predict,.draft,.metadata,.count]) ∨
  (g%3 = 1 ∧ (a = .sums ∨ a = .valid)) ∨ (g%3 = 2 ∧ a = .predict)

namespace History
variable {S : Launches} {n : Nat} {calls : Nat → Batch}
  (H : History S programs n calls) {e f : H.E} {t : S.Thread} {a : Tensor} {i o m : Nat}

theorem noninit_write (hw : H.X.Writes f) (hi : ¬H.X.IsInit f) :
    ∃ u q k ls op, H.X.ev f = .own u q k (.acc ⟨ls,op⟩) ∧ op.writes := by
  cases hf : H.X.ev f with
  | init => exact (hi ⟨_,_,hf⟩).elim
  | unit =>
    obtain ⟨_,_,_,hn,_⟩ := H.graph
    obtain ⟨u,i,d,j,r,x,_,hr,hx,_⟩ := Prog.unit_name hn hf
    rw [H.noUnits u i r hr] at hx
    simp at hx
  | own u q k y =>
    cases y <;> simp only [Exec.Writes,acc?,hf,Option.any_none,Bool.false_eq_true] at hw
    exact ⟨u,q,k,_,_,rfl,by simpa only [Option.any_some,Warp.writes_mapR] using hw⟩

theorem writer (hw : H.X.Writes f) (hi : ¬H.X.IsInit f)
    (hg : ∃ l ∈ H.X.fp f, H.X.space l = .global) :
    ∃ (u : S.Thread) (q : S.Thread × Nat) (k : Nat) (op : Op Empty .thread) (a : Tensor) (i : Nat), CanWrite u.1.val a ∧
      i < (calls (u.1.val/3)).length a ∧
      H.X.ev f = .own u q k (.acc ⟨arrayBytes (S:=S) S.launches[u.1].ℓ
        (calls (u.1.val/3)) u a (a.width*i) a.width,op⟩) := by
  obtain ⟨u,q,k,ls,op,hf,w⟩ := H.noninit_write hw hi
  have g : u.1.val%3 = 0 ∨ u.1.val%3 = 1 ∨ u.1.val%3 = 2 := by omega
  rcases g with g|g|g
  · obtain ⟨a,i,ha,hb,rfl⟩ := H.walk_write g hf w
    exact ⟨u,q,k,op,a,i,.inl ⟨g,ha⟩,hb,hf⟩
  · obtain ⟨a,i,ha,hb,rfl⟩ := Chunk.write H g hf w hg
    exact ⟨u,q,k,op,a,i,.inr (.inl ⟨g,ha⟩),hb,hf⟩
  · obtain ⟨a,i,ha,hb,rfl⟩ := Last.write H g hf w hg
    exact ⟨u,q,k,op,a,i,.inr (.inr ⟨g,ha⟩),hb,hf⟩

theorem writer_overlapping {q k op}
    (he : H.X.ev e = .own t q k (.acc ⟨arrayBytes (S:=S) S.launches[t.1].ℓ
      (calls (t.1.val/3)) t a o m,op⟩))
    (hb : o+m ≤ (calls (t.1.val/3)).bytes a)
    (hw : H.X.Writes f) (hi : ¬H.X.IsInit f) (ov : H.X.Overlap e f) :
    ∃ (u : S.Thread) (q' : S.Thread × Nat) (k' : Nat) (op' : Op Empty .thread) (j : Nat), CanWrite u.1.val a ∧
      j < (calls (u.1.val/3)).length a ∧ o < a.width*j+a.width ∧ a.width*j < o+m ∧
      (t.1.val/3 = u.1.val/3 ∨ a ∈ [Tensor.metadata,.sums,.valid]) ∧
      H.X.ev f = .own u q' k' (.acc ⟨arrayBytes (S:=S) S.launches[u.1].ℓ
        (calls (u.1.val/3)) u a (a.width*j) a.width,op'⟩) := by
  obtain ⟨l,hl,hf⟩ := ov
  obtain ⟨u,q',k',op',b,j,hg,hj,hy⟩ := H.writer hw hi ⟨l,hf,H.array_space he hb _ hl⟩
  have bound : b.width*j+b.width ≤ (calls (u.1.val/3)).bytes b := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hj
  obtain ⟨rfl,h₁,h₂,h₃,_⟩ := H.overlap hb bound he hy ⟨l,hl,hf⟩
  exact ⟨u,q',k',op',j,hg,hj,h₁,h₂,h₃,hy⟩

end History
end Lachesis.SpeculativeTree
#print axioms Lachesis.SpeculativeTree.History.writer
