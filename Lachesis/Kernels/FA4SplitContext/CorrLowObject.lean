import Kernels.FA4SplitContext.CorrLowRead
import Kernels.FA4SplitContext.CorrLowScope
import Kernels.FA4SplitContext.FBarriers

/-! # A low mbarrier is an object of the admitted execution -/
namespace Lachesis.FA4SplitContext.Corr.Fix.Overlay
open Front Exec Tile Tile.Low Classical
open Dispatch (Location Record)
variable {S : Launches} {c : FA4SplitContext.Call} {p f a : Launched}
  {H : History c S p f a} {e z : H.E} {x o : Nat}

noncomputable def traffic (H : History c S p f a) (x o : Nat) : Finset H.E :=
  (show {e | Sender H x o e}.Finite from H.graph.finite_noninitial.subset
    fun _ (h : Sender H x o _) => h.reading.1.not_init).toFinset

theorem traffic_iff : e ∈ traffic H x o ↔ Sender H x o e := by
  simp [traffic]

variable (F : Frame H) (D : W15.Domains H) (G : W15.Setup H)
  (R : ∀ t : S.Thread, t.1.val=1 → Corr.Receipt H t)
  (ok : Low.slot o) (fresh : Initial H x o z)

include F D G R ok fresh

private theorem accesses (rd : H.X.Reads e) (same : H.X.SameFp e z) :
    H.X.strong e ∧ H.X.proxy e = .generic ∧ H.X.ctaOf e = (1,x) := by
  have hit := (same _).mpr fresh.first_byte
  exact local_scope F ok rd (read_kind F D G R (j:=o) (by have := ok.small; omega) rd hit).1 hit

theorem object : H.X.MbObj (traffic H x o) z (Low.site o).2 := by
  refine ⟨?_,?_,⟨_,fresh.first_byte⟩,?_,?_,?_⟩
  · rintro w wr ⟨l,hw,hl⟩
    by_cases ni : H.X.IsInit w
    · exact .inl ni
    rw [In,fresh.fp] at hl
    exact .inr ((Low.write F ok wr ni hl hw).imp
      (fun h => Low.unique F h fresh) traffic_iff.mpr)
  · obtain ⟨_,_,_,_,ev⟩ := fresh
    exact ⟨_,_,_,_,ev⟩
  · intro b rd fp ni
    have hit := (fp _).mpr fresh.first_byte
    have ob := (read_kind F D G R (j:=o) (by have := ok.small; omega) rd hit).1
    obtain ⟨_,z',hz',cause⟩ := Low.read F (barriers F) ok rd (.inl ob)
      (x:=x) (List.mem_map.mpr ⟨0,by simp,rfl⟩) hit
    rwa [Low.unique F fresh hz']
  · intro a ha b rd fp ni
    obtain ⟨ra,_,fa⟩ := (traffic_iff.mp ha).reading
    have same : H.X.SameFp a z := fun _ => by rw [In,In,fa,fresh.fp]
    obtain ⟨sa,pa,ca⟩ := accesses F D G R ok fresh ra same
    obtain ⟨sb,pb,cb⟩ := accesses F D G R ok fresh rd fp
    have both := ca.trans cb.symm
    exact ⟨.inr ⟨ScopeIncludes.of_cta both sa,ScopeIncludes.of_cta both.symm sb⟩,
      pa.trans pb.symm,fun _ _ => ⟨fun l => (same l).trans (fp l).symm,
        .inl ((fresh.address same ra.not_init).trans (fresh.address fp ni).symm)⟩⟩
  intro a b ha hb na nb
  rw [fresh.address ha na,fresh.address hb nb]

end Lachesis.FA4SplitContext.Corr.Fix.Overlay
#print axioms Lachesis.FA4SplitContext.Corr.Fix.Overlay.object
