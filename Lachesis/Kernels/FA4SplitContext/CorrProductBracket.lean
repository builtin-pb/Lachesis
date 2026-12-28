import Kernels.FA4SplitContext.CorrProductSerial
import Kernels.FA4SplitContext.CorrChainOrder
import Kernels.FA4SplitContext.CorrTimeline

/-! # Matrix products on the two sides of a correction
A correction after key tile j follows all products up to and including j.
It precedes every product of the same half on later tiles. At the terminal
read, the final commit takes the place of the next score commit. -/
namespace Lachesis.FA4SplitContext.Corr.Fix.Block
open Front Flow Prepare Tile Matrix Exec
open Soft.Feed (Received Commit)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {B : Block c} {t : S.Thread} {g : Groups H}
  {i j k d u x : Nat} {w r z : H.E} {L : Lane H B t} {store : Bool}

def Bracket (H : History c S p f a) (B : Block c) (x u : Nat)
    (g : Groups H) (j : Nat) (r : H.E) :=
  ∀ k < Soft.size B, ∀ i < 4, ∀ e, H.X.IssueEdge (g.pv k i).issue e →
    (k≤j → H.X.BaseCause e r) ∧ (j<k → H.X.BaseCause r e)

private theorem bracket (A : Recorded H B x u g) (hj : j<turns c B.b B.s)
    (guards : (∃ e, Commit H x u (j+1) e ∧ H.X.BasePath e r) ∧
      ∀ ⦃k q⦄, j<k → Received H x u .lower k q → H.X.BaseCause r q) :
    Bracket H B x u g j r := by
  intro k hk i hi e edge
  constructor
  · intro le
    obtain ⟨⟨a,sent,path⟩,_⟩ := guards
    obtain ⟨b,q,post,who,_,order⟩ := A.posted (j+1) (by change j<Soft.size B-1 at hj;omega)
    obtain rfl := sent.unique post
    exact ((A.value k hk i hi).reported edge post who
      (order k (Nat.lt_succ_of_le le) i hi)).reach.path path
  intro lt
  obtain ⟨q,seen,path,_⟩ := A.lower k hk
  exact (guards.2 lt seen).path ((path i hi).trans edge.base)

private theorem terminal (A : Recorded H B x u g) (done : FinishedProducts H x u r) :
    Bracket H B x u g (turns c B.b B.s) r := by
  intro k hk i hi e edge
  refine ⟨fun _ => ?_,fun late => ?_⟩
  · obtain ⟨s,n,⟨hs,hx,hw⟩,issue⟩ := (A.value k hk i hi).issued
    obtain ⟨b,event⟩ := unitOf_some edge.2
    exact done hs hx hw issue event (by
      have h := edge.1
      rw [obj,acc?,event] at h
      exact h)
  change Soft.size B-1<k at late
  omega

theorem Transfer.bracket (F : Frame H) (D : W15.Domains H) (G : W15.Setup H)
    (R : ∀ t : S.Thread, t.1.val=1 → Corr.Receipt H t)
    (C : Certified H) (K : Soft.Certified H)
    (A : Recorded H B t.2.1.val u g) (hu : u<2) (hd : d<128)
    (T : Transfer L u d j store r) :
    Bracket H B t.2.1.val u g j r := by
  have law := Soft.Feed.protocol (x:=t.2.1.val) F D G R K C hu
  cases T with
  | load hj run pos ev unit =>
    exact Block.bracket A hj (between F K C L.checked L.owner L.launch L.warp hj hu law
      run ev (.inl rfl) unit rfl pos (by unfold sliceAt;omega) (by unfold sliceAt;omega))
  | store hj run pos ev unit =>
    exact Block.bracket A hj (between F K C L.checked L.owner L.launch L.warp hj hu law
      run ev (.inr rfl) unit rfl pos (by unfold sliceAt;omega) (by unfold sliceAt;omega))
  | last pos ev unit =>
    exact terminal A (final_order F D G R L.owner hu ev unit rfl pos)

structure Chain (L : Lane H B t) (u : Nat) (g : Groups H) : Prop where
  half : u<2
  records : Recorded H B t.2.1.val u g
  sources : Sources H B t.2.1.val u g
  life : Tensor.Lifetime H
  cert : Certified H
  order : ∀ {d j store r}, d<128 → Transfer L u d j store r →
    Bracket H B t.2.1.val u g j r

end Lachesis.FA4SplitContext.Corr.Fix.Block
#print axioms Lachesis.FA4SplitContext.Corr.Fix.Block.Transfer.bracket
