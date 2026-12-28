import Kernels.FA4SplitContext.PrepareAcross
import Kernels.FA4SplitContext.PrepareConflict
import Kernels.FA4SplitContext.PrepareSound
import Kernels.FA4SplitContext.PrepareHalt

/-! # Prepare's safety obligations for the three-launch proof

There is no object stored on a word overwritten blindly in prepare.
The heap case uses only the other launches' corresponding exclusion
of object writes on global memory. A blind write to the scalar word
can have no predecessor in another launch. -/

namespace Lachesis.FA4SplitContext.Prepare
open Front Flow Exec
open Dispatch (Location)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t u : S.Thread} {w d : H.E}
  {i k : Nat} {y : Ev Location} {l : Location}

theorem no_blind (F : Frame H) (ht : t.1.val=0) (who : H.X.thOf w = some t)
    (co : H.X.co d w) (obj : (H.X.wv d).obj)
    (other : ∀ (u : S.Thread), 0 < u.1.val → H.X.thOf d = some u → H.X.Writes d →
      ∀ l, H.X.In d l → H.X.space l = .global → (H.X.wv d).obj = false) :
    H.X.Reads w := by
  by_contra nr
  obtain ⟨wd,ww,l,hd,hw⟩ := H.ok.wf.co_wf _ _ co
  have tag := (sound F ht who).blind ww nr hw
  by_cases init : H.X.IsInit d
  · obtain ⟨x,v,ev⟩ := init
    rw [In,fp,ev,List.mem_singleton] at hd
    subst x
    rw [wv,ev,H.graph.initial_value ev] at obj
    rcases tag with sp|hl
    · obtain ⟨_,_,_,_,_,_,b,hb,rfl⟩ := confined F ht who ww hw sp
      obtain ⟨_,_,_,_,rfl⟩ := KLaunch.allocLoc_heap hb
      change (match S.init _ _ with | some n => Val.num n.val | none => .leftover).obj = true at obj
      split at obj <;> cases obj
    · obtain ⟨j,_,rfl⟩ := List.mem_map.mp hl
      simp only [Launches.prog,Option.bind_some,H.launches] at obj
      cases obj
  obtain ⟨u,hd',_⟩ := H.by_thread init
  rcases Nat.eq_zero_or_pos u.1.val with hu|hu
  · have sp := (sound F hu hd').object wd obj hd
    rcases tag with g|hl
    · cases sp.symm.trans g
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hl
    simp only [H.graph.space,Launches.prog,Option.bind_some,H.launches] at sp
    cases sp
  have sp := H.overlap_global (show u.1.val ≠ t.1.val by omega) hd' who hd hw
  cases obj.symm.trans (other u hu hd' wd _ hd sp)

end Lachesis.FA4SplitContext.Prepare
#print axioms Lachesis.FA4SplitContext.Prepare.no_blind
