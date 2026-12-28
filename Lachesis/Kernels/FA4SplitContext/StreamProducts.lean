import Kernels.FA4SplitContext.MatrixWriteSource
import Kernels.FA4SplitContext.MatrixRow
import Kernels.FA4SplitContext.SoftValueReady
import Kernels.FA4SplitContext.CorrProductResult
import Kernels.FA4SplitContext.MatrixLifetimeProof
import Kernels.FA4SplitContext.StreamCompleted

/-! # Joining the forward arithmetic at its three shared inputs -/
namespace Lachesis.FA4SplitContext
open Front Flow Tile.Matrix Corr.Fix
variable {c : Call} {S : Launches} {p f a : Launched} {H : History c S p f a}

/-- The source words of the shared-memory operands. The probabilities
and running sums, including all accumulator reads, are internal. -/
def ForwardInputs (H : History c S p f a) : Prop :=
  ∀ {B : Block c} {t : S.Thread} {i : Nat} {g : Groups H} {L : Leader H B t},
    c.owner B.b (256*B.m) B.h B.s=t.2.1.val → B.m=i/256 → i<c.nq B.b →
      IssuedGroups L (i/128%2) g → RowInputs H B i g

theorem History.partial_words (F : Frame H) (D : W15.Domains H) (G : W15.Setup H)
    (R : ∀ t : S.Thread, t.1.val=1 → Corr.Receipt H t) (U : H.Units)
    (C : Soft.Certified H) (K : Certified H) (E : W15.Election H)
    (all : ∀ t, H.Present t) (supply : Combine.Supply H) (done : S.prog.Complete H.runs)
    (data : ForwardInputs H) :
    ∀ b < c.batch, ∀ i < c.nq b, ∀ h < 16, ∀ e < 128, ∀ s < c.count b, ∃ owner x l,
      Once f.ℓ H.X (1,owner) (c.base .part + 4*c.vector (c.q b+i) h e s) 4 x ∧
      Once f.ℓ H.X (1,owner) (c.base .logs + 4*c.logIndex (c.q b+i) h s) 4 l ∧
      Partial.Observed c f.ℓ b i h e s x l := by
  have exit := History.forward_exits U all supply done
  have life : Tensor.Lifetime H := Tensor.lifetime F E U K
  have groups {B : Block c} {t : S.Thread} {i : Nat} (ht : t.1.val=1)
      (own : t.2.1.val=c.owner B.b (256*B.m) B.h B.s) (tile : B.m=i/256)
      (valid : i<c.nq B.b) :
      ∃ l : S.Thread, ∃ L : Leader H B l, ∃ g,
        t.2.1.val=l.2.1.val ∧ IssuedGroups L (i/128%2) g ∧ RowInputs H B i g ∧
        Recorded H B t.2.1.val (i/128%2) g ∧ Sources H B t.2.1.val (i/128%2) g ∧
        Soft.Order.Readback H B l.2.1.val (i/128%2) g := by
    have hu : i/128%2<2 := by omega
    obtain ⟨l,cta,⟨L⟩⟩ := leader F D G R exit ht own.symm
    have eq := own.symm.trans cta.symm
    obtain ⟨g,M⟩ := L.groups U (all l) hu
    have recd := M.recorded U (all l) hu
    have writers := M.sources F D G R U K C (all l) eq hu
    have back := Soft.Order.readback F D G R C K U exit all life eq hu recd writers
    exact ⟨l,L,g,cta.symm,M,data eq tile valid M,cta ▸ recd,cta ▸ writers,back⟩
  refine K.observed F D G R U C exit all ?_ ?_
  · intro B s i hs own tid tile valid j hj m hm key good
    obtain ⟨l,L,g,cta,M,I,_,_,O⟩ := groups hs own tile valid
    exact M.scores O I ⟨hs,cta,by omega⟩ tid hj hm good
  intro B s t i e hs ht own cta tid thread tile valid he
  obtain ⟨l,L,g,where_,M,I,recd,writers,O⟩ := groups ht own tile valid
  have lane : Soft.Link.Lane l.2.1.val (i/128%2) s := ⟨hs,cta.symm.trans where_,by omega⟩
  exact K.values F D G R U C life exit B s t i e ht own thread he g recd writers
    (M.values O I lane tid he)

end Lachesis.FA4SplitContext
#print axioms Lachesis.FA4SplitContext.History.partial_words
