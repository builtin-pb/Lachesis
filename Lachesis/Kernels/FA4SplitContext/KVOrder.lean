import Kernels.FA4SplitContext.KVExchange
import Kernels.FA4SplitContext.KVMatch
import Kernels.FA4SplitContext.MatrixRingProduct
import Kernels.FA4SplitContext.MatrixRingPath

/-! # The lifetime of data between the full and empty signals -/
namespace Lachesis.FA4SplitContext.Tile.KV
open Front Flow Exec Ring2
open Corr.Fix (Block)
open Loader (Runner)
open Matrix (Reader)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t u : S.Thread} {B : Block c}
  {R : Runner H B t} {M : Reader H B u} {s i j k m n d p' : Nat}
  {e w q : H.E} {full : Bool}

structure Use (M : Reader H B u) (k : Nat) (q : H.E) : Prop where
  bound : k<2*Soft.size B
  begin_ : ∃ r, M.Took k r ∧ H.X.BasePath r q
  end_ : ∀ ⦃e⦄, M.Gave k e → H.X.CompletedBy q e

structure Fill (R : Runner H B t) (k d : Nat) (w : H.E) : Prop where
  bound : k<2*Soft.size B
  fit : d<Loader.Index.parts k
  at_ : R.StripWrite (Runner.payAt k (d+1)) w

theorem Fill.issue (h : Fill R k d w) :
    ∃ i z, R.Point i (Runner.payAt k (d+1)) ∧ H.X.ev z=.own t (t,i) 0 (.issue .bulkMb) ∧
      H.X.IssueEdge z w := by
  obtain ⟨i,z,_,pt,ev,⟨_,unit⟩|unit⟩ := h.at_ <;>
    exact ⟨i,z,pt,ev,by rw [IssueEdge,obj,acc?,issueOf,unit];exact ⟨rfl,rfl⟩⟩

theorem Fill.paid (h : Fill R k d w) (signal : R.Payment k (d+1) e) :
    H.X.CompletedBy w e := by
  obtain ⟨_,z,pt,ev,nw,link⟩ := h.issue
  obtain ⟨end_,ob⟩ := signal.issuer pt ev
  exact ⟨nw,.inl ⟨⟨z,link,end_⟩,ob⟩⟩

theorem Fill.tests (h : Fill R k d w) (b : Bool) :
    ∃ r, R.Asked k b r ∧ H.X.BasePath r w := by
  obtain ⟨_,z,pt,ev,edge⟩ := h.issue
  obtain ⟨r,test,po,_⟩ := Runner.earlier_test pt ev h.bound (sel:=b)
    (by unfold Runner.payAt;cases b <;> simp <;> omega)
  refine ⟨r,test,Relation.TransGen.trans ?_ edge.base⟩
  obtain ⟨_,_,_,_,stage⟩ := test
  exact CausalPo.base ⟨po,not_allocator (by rw [tcgen05,stage.event];rfl),
    .inl (by rw [tcgen05,tcgen05,stage.event,ev];rfl)⟩

variable (law : Exchange R M)
include law

theorem before_use (load : Fill R k d w) (read : Use M j q)
    (le : k≤j) (slot : k%4=j%4) : H.X.BaseCause w q := by
  obtain ⟨r,take,path⟩ := read.begin_
  have wait : Wait R M (k%4) true (j/4+1) r := by
    rw [slot]; exact .use (by rw [number];exact read.bound) (by rwa [number])
  obtain ⟨e,paid,_,link⟩ := collected law wait (by omega) load.fit
  exact (load.paid paid).reach.path (link.trans path)

theorem before_fill (read : Use M k q) (load : Fill R j d w)
    (lt : k<j) (slot : k%4=j%4) : H.X.BaseCause q w := by
  obtain ⟨r,test,path⟩ := load.tests false
  obtain ⟨e,gave,_,link⟩ := freed law lt slot test
  exact (read.end_ gave).reach.path (link.trans path)

theorem before_refill (first : Fill R k d w) (second : Fill R j i q)
    (lt : k<j) (slot : k%4=j%4) : H.X.BaseCause w q := by
  obtain ⟨r,test,path⟩ := second.tests true
  have wait : Wait R M (k%4) true (j/4) r := .test (by rwa [slot,number])
  obtain ⟨e,paid,_,link⟩ := collected law wait (by omega) first.fit
  exact (first.paid paid).reach.path (link.trans path)

end Lachesis.FA4SplitContext.Tile.KV
#print axioms Lachesis.FA4SplitContext.Tile.KV.before_refill
