import Kernels.FA4Backward.Main.LoadReadStamp
import Kernels.FA4Backward.Main.LoadReadShared
import Kernels.FA4Backward.Main.Prime
import Kernels.FA4Backward.Embedding

/-! # A role event touching an mbarrier

Keep the actual issuing event, including the case of an access
performed by its unit. A test is a read of this word, although it
does not block. Only the successful acquiring step needs a wait
label. The fence condition is the one used by Init.before. -/

namespace Lachesis.Backward.Main
open Front Setup Exec

variable {S : Launches}

def AtIssue (H : History S) (t : S.Thread) (n : Nat) (e : H.E) : Prop :=
  ∃ o k x, H.X.ev o = .own t (t,n) k x ∧ (e = o ∨ H.X.issueOf e = some o)

structure Receipt (D : Setup S) (H : History S) (pos : S.Thread → Nat → Nat)
    (t : S.Thread) (j : Nat) (e : H.E) (c p : Nat)
    (arr : Word → Nat → Nat → H.E → Prop)
    (wait : Word → Nat → H.E → Prop) : Prop where
  active : Active D t
  owner : c-c%2 = block t-block t%2
  fp : H.X.fp e = sharedBytes c p 8
  obj : H.X.obj e
  reads : H.X.Reads e
  scope : (H.X.scope? e = some .cta ∧ H.X.ctaOf e = (1,c)) ∨ H.X.scope? e = some .cluster
  placed : H.X.ctaOf e = (1,c) ∨ H.X.ctaOf e = (1,block t)
  root : ∃ o k x, H.X.ev o = .own t (t,pos t j) k x ∧
    (e = o ∨ H.X.issueOf e = some o) ∧
    (Cluster.pair D pos t 0).wait < pos t j ∧
    (H.X.tcgen05 o = true → ∃ f, (Cluster.pair D pos t 0).wait < f ∧ f < pos t j ∧
      (H.runs t)[f]? = some ⟨[[.fence .tcAfter]],[]⟩)
  foreign : block t ≠ c → H.X.Writes e
  update : H.X.Writes e → ∃ i k, arr (.mb c p) i k e
  blocking : H.X.blocks e → ∃ i, wait (.mb c p) i e

namespace Receipt

set_option maxHeartbeats 950000
set_option maxRecDepth 8192

variable {D : Setup S} {H : History S} {pos : S.Thread → Nat → Nat}
  {t : S.Thread} {j c p n : Nat} {e o : H.E}
  {arr : Word → Nat → Nat → H.E → Prop} {wait : Word → Nat → H.E → Prop}

theorem map {arr' : Word → Nat → Nat → H.E → Prop} {wait' : Word → Nat → H.E → Prop}
    (h : Receipt D H pos t j e c p arr wait)
    (pa : ∀ ⦃w i k a⦄, arr w i k a → arr' w i k a)
    (pw : ∀ ⦃w i q⦄, wait w i q → wait' w i q) :
    Receipt D H pos t j e c p arr' wait' := by
  refine ⟨h.active,h.owner,h.fp,h.obj,h.reads,h.scope,h.placed,h.root,h.foreign,?_,?_⟩
  · intro wr
    obtain ⟨i,k,atK⟩ := h.update wr
    exact ⟨i,k,pa atK⟩
  intro b
  obtain ⟨i,ok⟩ := h.blocking b
  exact ⟨i,pw ok⟩

theorem later (emb : (schedule (actions D) (finish D) t).Embedding H t (actions D t) (pos t))
    (role : (prologue D t).length ≤ j) : (Cluster.pair D pos t 0).wait < pos t j :=
  emb.mono (lt_of_lt_of_le Init.take_lt role)

end Receipt
end Lachesis.Backward.Main
#print axioms Lachesis.Backward.Main.Receipt.map
