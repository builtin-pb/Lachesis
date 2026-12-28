import Kernels.FA4SplitContext.CorrPosted
import Kernels.FA4SplitContext.CorrCertified
import Kernels.FA4SplitContext.CombineSupply
import Kernels.FA4SplitContext.MapProtectDomains
import Kernels.FA4SplitContext.PreparePublish

/-! # The inputs of combine, including when only its first thread has started -/
namespace Lachesis.FA4SplitContext
open Front Exec
variable {S : Launches} {c : Call} {p f a : Launched} {H : History c S p f a}

theorem History.supplied (F : Frame H) (D : W15.Domains H)
    (R : ∀ t : S.Thread, t.1.val=1 → Corr.Receipt H t) (C : Corr.Fix.Certified H) :
    Combine.Supply H where
  clean i hi l at_ w wr hit := by
    by_contra ni
    obtain ⟨m,ha,rfl⟩ := at_
    have loc : AtByte f.ℓ (c.base .cuQ+i) (none,m) := ⟨_,ha,rfl⟩
    have first : (H.X.ctaOf w).1 = 0 := by
      by_contra late
      have h := W15.laterWrite F R wr ni hit hi loc late
      simp at h
    obtain ⟨t,who,cta⟩ := H.by_thread ni
    obtain ⟨_,_,x,hx,j,hj,atX⟩ := Prepare.confined F (cta.symm.trans first) who wr hit
      (by rw [H.graph.space]; rfl)
    rw [← (loc.same H.contract hi hj atX).1] at hx
    simp at hx
  control i hi l at_ w wr ni hit := by
    obtain ⟨m,ha,rfl⟩ := at_
    have first : (H.X.ctaOf w).1 = 0 := by
      by_contra late
      have h := W15.laterWrite F R wr ni hit hi ⟨_,ha,rfl⟩ late
      simp at h
    obtain ⟨t,who,cta⟩ := H.by_thread ni
    obtain ⟨_,_,_,ev,_⟩ := Prepare.writer F (cta.symm.trans first) who wr
    exact ⟨_,_,_,_,ev⟩
  counts {t} ht e ev b hb := by
    have ended : Prepare.Ended H := fun u hu =>
      H.exited (w:=e) ⟨t,by simp [thOf,ev],.inl ⟨⟨_,_,_,ev⟩,H.prereq (by omega)⟩⟩
    exact (Prepare.publication_of F ended hb .counts (.inr rfl) (D.counts b hb)).1
  store x hx i hi l at_ w wr ni hit := by
    obtain ⟨_,_,_,_,_,_,_,ev⟩ := Corr.Fix.origin F hx hi at_ wr ni hit
    exact ⟨_,_,_,_,ev⟩
  posted ht e ev b hb i hi h hh s hs d hd :=
    (C.replay (fun _ hu _ => Corr.Fix.correction_exit ht ev hu)).posted F ht ev hb hi hh hs hd

end Lachesis.FA4SplitContext
#print axioms Lachesis.FA4SplitContext.History.supplied
