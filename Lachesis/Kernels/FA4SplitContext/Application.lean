import Kernels.FA4SplitContext.CombineAttention
import Kernels.FA4SplitContext.PrepareHealth
import Kernels.FA4SplitContext.PartialAccurate
import Kernels.FA4SplitContext.MapProtectDomains

/-! # Using the same published partials for accuracy and unique ownership -/
namespace Lachesis.FA4SplitContext
open Front
variable {S : Launches} {c : Call} {p f a : Launched} (H : History c S p f a)

theorem History.output (full : S.prog.Executes H.runs H.X)
    (access : Accesses c f.ℓ H.X c.count)
    (supply : Combine.Supply H)
    (done : S.prog.Complete H.runs)
    (pub : ∀ b < c.batch, ∀ i < c.nq b, ∀ h < 16, ∀ e < 128, ∀ s < c.count b, ∃ owner x l,
      Once f.ℓ H.X (1,owner) (c.base .part + 4*c.vector (c.q b+i) h e s) 4 x ∧
      Once f.ℓ H.X (1,owner) (c.base .logs + 4*c.logIndex (c.q b+i) h s) 4 l ∧
      Partial.Observed c f.ℓ b i h e s x l) :
    Output c f.ℓ H.X c.count := by
  have all : ∀ t, H.Present t := fun _ _ _ _ _ h => full.own_event h
  have only : ∀ b < c.batch, Prepare.Private H .counts b := by
    intro b hb w l wr ni hit mem
    have bound : 4*b+4 ≤ c.bytes .counts := by change _ ≤ 4*c.batch; omega
    obtain ⟨j,hj,atJ⟩ := W15.belongs H bound mem
    obtain ⟨x,k,hk,atK,owner⟩ := access.confined w _ wr ni hit (by rw [H.graph.space]; rfl)
    obtain rfl := (atK.same H.contract hk hj atJ).1
    exact owner
  refine ⟨Prepare.schedule all done only,fun _ hb => H.contract.partition hb,?_,
    Combine.attention (Frame.whole all) supply (H.units full) all access done (Partial.accurate (H:=H) pub)⟩
  intro b hb i hi h hh s hs e he
  obtain ⟨owner,v,l,writes,log,_⟩ := pub b hb i hi h hh e he s hs
  exact ⟨owner,v,l,writes,log⟩

end Lachesis.FA4SplitContext
#print axioms Lachesis.FA4SplitContext.History.output
