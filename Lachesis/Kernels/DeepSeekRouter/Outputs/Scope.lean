import Kernels.DeepSeekRouter.Handoff
import Kernels.DeepSeekRouter.Exclusive
import Kernels.DeepSeekRouter.Cluster.Collision

/-! # Every modified global byte belongs to a live output

In particular the cluster cannot modify packed records or scratch,
and writes to tokenAt end at the padding of the last expert with any
tiles. The proof follows the cell occupied by the actual event,
including its index within a vector store.
-/

namespace Lachesis.Router.Cluster.Watch
open Front Exec

variable {g : Gate} {S : Launches} {A B : Launched} {H : History g S A B}
    {T : Producer.Tracks H} {E : Producer.Election T} {V : Values A.ℓ} {weight : Nat → Nat}
    {t : S.Thread} {i k o n v : Nat} {a : Access Location Empty .thread} {e : H.E}
    {l : Location} {x : Arr} (D : Watch H)
    (seen : ∀ t : S.Thread, t.1.val = 1 → ∃ R : Trace t V weight, Seen H t R.events)

include D seen

private theorem cluster_byte (ht : t.1.val=1) (ev : H.X.ev e = .own t (t,i) k (.acc a))
    (no : a.op.obj = false) (wr : H.X.Writes e) (hit : H.X.In e l) (space : H.X.space l = .global) :
    ∃ x : Arr, x ≠ .packed ∧ x ≠ .scratch ∧ x ≠ .logits ∧ x ≠ .bias ∧
      ∃ b < x.width g * written A.ℓ V x, l = (none,arrayLoc A.ℓ x b) := by
  obtain ⟨rfl,ls,sem,z,rfl⟩ := D.global_write ht ev no wr hit space
  obtain ⟨j,at_⟩ := H.own_at ev
  obtain ⟨R,h⟩ := seen t ht
  obtain ⟨_,_,y,p,src,_,fp⟩ := Trace.origin ht h ev at_ ⟨_,hit,space⟩
  rw [In,fp] at hit
  obtain ⟨b,hb,rfl⟩ := mem_span.mp hit
  obtain ⟨gate,bias,live⟩ := src.bounds H ht
  refine ⟨y,by cases src <;> decide,by cases src <;> decide,gate,bias,_,?_,rfl⟩
  have less := Nat.add_lt_add_left hb (y.width g * p)
  rw [← Nat.mul_succ] at less
  exact less.trans_le (Nat.mul_le_mul_left _ live)

theorem preserved (post : E.Wrote x o n v) (which : x = .scratch ∨ x = .packed) :
    H.Stored x o n v := by
  have bound : o+n ≤ x.bytes g A.ℓ := by
    obtain ⟨_,ht,_,_,dst,_⟩ := post
    exact dst.bound H ht
  apply post.final D.frame
  intro u j m a f l hu hf no wr hit there
  obtain ⟨y,p,s,_,_,b,lt,rfl⟩ := D.cluster_byte seen hu hf no wr hit (Producer.global_of_mem H there)
  have size : b < y.bytes g A.ℓ :=
    lt.trans_le (Nat.mul_le_mul_left _ (written_le A.ℓ V y))
  obtain ⟨j,hj,eq⟩ := mem_span.mp there
  obtain ⟨same,_⟩ := H.byte_inj (x:=x) (o:=o+j) (by omega) size (Prod.mk.inj eq).2
  exact which.elim (fun h => s (same.symm.trans h)) (fun h => p (same.symm.trans h))

theorem confined (E : Producer.Election T) :
    Confined A.ℓ H.X g (upTo A.ℓ V.expert 256) := by
  intro e l wr ni hit space
  obtain ⟨t,i,k,a,ev,no,_⟩ := H.payload ni (.inr wr) hit (.inl (by rw [space];decide))
  suffices ∃ x : Arr, x ≠ .logits ∧ x ≠ .bias ∧
      ∃ b < x.width g * written A.ℓ V x, l = (none,arrayLoc A.ℓ x b) by
    obtain ⟨x,nl,nb,b,hb,rfl⟩ := this
    exact ⟨x,nl,nb,b,by cases x <;> exact hb,_,H.array_loc x _
      (hb.trans_le (Nat.mul_le_mul_left _ (written_le A.ℓ V x))),rfl⟩
  by_cases ht : t.1.val = 0
  · obtain ⟨_,mem⟩ := E.data_at D.frame ht ev no hit
    rw [space] at mem
    cases mem with
    | input => simp [Writes,acc?,ev,Op.writes] at wr
    | @emit _ x o n v dst =>
      have h := dst.bound H ht
      rw [In,H.array_fp h ev] at hit
      obtain ⟨b,hb,rfl⟩ := mem_span.mp hit
      have le : o+b < x.bytes g A.ℓ := by omega
      rcases dst.output with rfl|rfl|rfl <;> exact ⟨_,by decide,by decide,_,le,rfl⟩
  have lt := (H.coords t).1
  obtain ⟨x,_,_,rest⟩ := D.cluster_byte seen (by omega) ev no wr hit space
  exact ⟨x,rest⟩

end Lachesis.Router.Cluster.Watch
