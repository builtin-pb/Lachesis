import Kernels.FA4SplitContext.StreamSupply
import Kernels.FA4SplitContext.StreamTag
import Kernels.FA4SplitContext.CorrUnused
import Kernels.FA4SplitContext.CombineInitialized
import Kernels.FA4SplitContext.PrepareInitialized

/-! # Isolation of all three launches on partial executions -/
namespace Lachesis.FA4SplitContext
open Front Flow Exec
open Dispatch (Location Record)
variable {S : Launches} {c : Call} {p f a : Launched} {H : History c S p f a}
  {t : S.Thread} {l : Location} {w : H.E}

namespace History

theorem three (H : History c S p f a) (t : S.Thread) :
    t.1.val = 0 ∨ t.1.val = 1 ∨ t.1.val = 2 := by
  have := t.1.isLt
  have len : S.launches.length = 3 := by rw [H.launches]; rfl
  omega

theorem access (F : Frame H) (U : H.Units) (all : ∀ t, H.Present t)
    (R : ∀ t : S.Thread, t.1.val=1 → Corr.Receipt H t)
    (C : Corr.Fix.Certified H) (G : Combine.Supply H)
    (initialized : ∀ {t : S.Thread}, t.1.val=1 → ∀ {w l r}, H.X.thOf r = some t →
      H.X.rf w l r → H.X.obj r = false → H.X.wv w ≠ .leftover)
    (parts : ∀ {t : S.Thread}, t.1.val=1 → ∀ {r l}, H.X.thOf r = some t → H.X.In r l →
      ∀ x ∈ [Buffer.part,.logs], ∀ j < c.bytes x, AtByte f.ℓ (c.base x+j) l →
        H.X.Writes r ∧ ¬H.X.Reads r)
    (counts : ∀ {t : S.Thread}, t.1.val=1 → ∀ {r l}, H.X.thOf r = some t → H.X.Reads r →
      H.X.In r l → ∀ j < c.bytes .counts, AtByte f.ℓ (c.base .counts+j) l →
        ∃ w, H.X.rf w l r ∧ ¬H.X.IsInit w ∧ H.X.ctaOf w = (0,0)) :
    Accesses c f.ℓ H.X c.count where
  initialized w l r rf plain := by
    obtain ⟨t,who,_⟩ := H.by_thread (H.ok.wf.rf_wf _ _ _ rf).2.1.not_init
    rcases H.three t with ht|ht|ht
    · exact Prepare.initialized F ht who rf plain
    · exact initialized ht who rf plain
    exact Combine.initialized F G U ht (all t) who rf plain
  confined w l wr ni hit sp := by
    obtain ⟨t,who,cta⟩ := H.by_thread ni
    rcases H.three t with ht|ht|ht
    · obtain ⟨_,zero,x,hx,j,hj,addr⟩ := Prepare.confined F ht who wr hit sp
      refine ⟨x,j,hj,addr,?_⟩
      simp at hx
      rcases hx with rfl|rfl|rfl <;> simp [zero]
    · obtain ⟨κ,l⟩ := l
      obtain rfl : κ = none := Tile.Effect.heap_tag ht who wr hit sp
      have owner := cta.trans ht
      rcases Tile.forwardWrite F (R t ht) ht who wr hit with
        ⟨_,_,_,ev⟩|⟨⟨j,hj,atM⟩,_⟩|⟨x,hx,j,hj,addr⟩
      · have fp : H.X.fp w = (arrayBytes c p.ℓ .counter 0 4).map (none,·) := by
          rw [fp_own ev]
          exact H.heap_names (i:=1) (by simp [H.launches])
            (fun _ => bytesAt.heap (H.bytes .counter (off:=0) (n:=4) (le_refl 4)))
        rw [In,fp] at hit
        obtain ⟨j,hj,addr⟩ := W15.belongs H (x:=.counter) (i:=0) (j:=4)
          (le_refl 4) (by simpa using hit)
        exact ⟨.counter,j,hj,addr,owner.le⟩
      · exact ⟨.maps,j,hj,atM,owner⟩
      refine ⟨x,j,hj,addr,?_⟩
      simp at hx
      rcases hx with rfl|rfl <;> exact owner
    obtain ⟨_,two,x,hx,j,hj,addr⟩ := H.combine_confined ht who wr hit sp
    refine ⟨x,j,hj,addr,?_⟩
    simp at hx
    rcases hx with rfl|rfl <;> exact two
  published := Prepare.published F
  unused b hb i hi h hh s hs skip r l ni hit := by
    obtain ⟨t,who,_⟩ := H.by_thread ni
    rcases H.three t with ht|ht|ht
    · exact Prepare.unused F ht who hit hb hi hh hs
    · by_cases wr : H.X.Writes r
      · exact C.unused F wr ni hit hb hi hh hs skip
      have hr := H.contract.query_lt hb hi
      constructor
      · intro j hj addr
        rw [Nat.add_assoc] at addr
        have room := Call.vector_bound hr hh (show 127 < 128 by decide) hs
        exact wr (parts ht who hit .part (by simp) _
          (by unfold Call.vector at room ⊢; omega) addr).1
      intro j hj addr
      rw [Nat.add_assoc] at addr
      have room := Call.logIndex_bound hr hh hs
      exact wr (parts ht who hit .logs (by simp) _ (by omega) addr).1
    exact Combine.unused F G U ht (all t) who hit hb hi hh hs skip
  counts r l rd hit j hj addr := by
    obtain ⟨t,who,cta⟩ := H.by_thread rd.not_init
    rcases H.three t with ht|ht|ht
    · have h := Prepare.reads F ht who rd hit hj addr
      simp at h
    · exact ⟨by simp [cta,ht],counts ht who rd hit j hj addr⟩
    exact Combine.counts F G U ht (all t) who rd hit hj addr
  handoff r l rd hit x hx j hj addr := by
    obtain ⟨t,who,_⟩ := H.by_thread rd.not_init
    rcases H.three t with ht|ht|ht
    · have h := Prepare.reads F ht who rd hit hj addr
      simp at hx
      rcases hx with rfl|rfl <;> simp at h
    · exact ((parts ht who hit x hx j hj addr).2 rd).elim
    exact (Combine.handoff F G U ht (all t) who hit hx hj addr).1

end History
end Lachesis.FA4SplitContext
#print axioms Lachesis.FA4SplitContext.History.access
