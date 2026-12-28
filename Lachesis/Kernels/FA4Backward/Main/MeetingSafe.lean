import Kernels.FA4Backward.Main.MeetingSafeCases
import Kernels.FA4Backward.Private
import Proofs.Kit.Warp.Valid
import Proofs.Kit.Warp.Protect

/-! # Counting all main-grid warp words, including later iterations

An access identifies its own offer by Slots.named and hence its
instruction by the script. No other lane has to have reached the
instruction for this inference. -/

namespace Lachesis.Backward.Main.Meeting
open Front Setup Script Warp Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1100000

variable {S : Launches} {D : Setup S} {H : History S} {t : S.Thread}
  {c w μ m : Nat}

theorem counted (D : Setup S) (ok : H.Sound) (c w μ m : Nat) :
    H.X.Counted (some 1,.meet c w μ m) where
  init e hi hl := by
    obtain ⟨l,v,he⟩ := hi
    simp only [In,fp,he,List.mem_singleton] at hl
    subst l
    simp only [wv,he,H.graph.initial_value he]
    exact Launches.init_word (S:=S) ⟨1,by simp [D.ls]⟩ (l:=.meet c w μ m) nofun
  acc e hl ni := by
    obtain ⟨t,ht,i,k,j,y,ev,hj,hit⟩ := H.local_event
      (fun t _ _ _ hr _ => (Slots.named D H t _ (List.mem_of_getElem? hr)).2) hl ni
    cases y <;> try contradiction
    case meet =>
      cases List.mem_singleton.mp hit
      exact .inr (.inl ⟨_,_,_,_,_,ev⟩)
    case acc b =>
      obtain ⟨r,hr,hy⟩ := Option.bind_eq_some_iff.mp hj
      obtain ⟨st,hs,hb⟩ := Option.bind_eq_some_iff.mp hy
      have hs' := List.mem_of_getElem? hs
      have hb' := List.mem_of_getElem? hb
      obtain ⟨_,_,met⟩ := (Slots.named D H t r (List.mem_of_getElem? hr)).1 st hs' b hb' hit
      obtain ⟨m',eq,shape⟩ := observed (D:=D) ⟨ht⟩ ok hr ⟨_,_,_,ev⟩ met
      rw [eq] at hit
      rcases shape.any st hs' b hb' hit with ⟨_,_,rfl⟩|⟨_,_,_,rfl,_⟩
      · rw [← eq] at ev
        exact .inl ⟨_,_,_,_,_,ev⟩
      rw [← eq] at ev
      exact .inr (.inr ⟨_,_,_,_,_,_,ev⟩)

theorem protect {done : Prop} (D : Setup S) (ok : H.Sound) (c w μ m : Nat) :
    H.X.Protected (some 1,.meet c w μ m) done := by
  have count := counted D ok c w μ m
  have hs : H.X.space (some 1,.meet c w μ m) = .res := by
    have one : 1 < S.launches.length := by simp [D.ls]
    obtain ⟨_,_,_,_,_,_,_,sp,_⟩ := H.graph
    rw [sp]
    simp only [Launches.prog,Option.bind_some,List.getElem?_eq_getElem one]
    rfl
  exact .resource hs count.reads count.atomic
    (fun _ hl _ h => count.defined H.graph H.ok hl h)
    (fun _ _ hw _ hl _ => count.owed H.graph H.ok hw hl)

end Lachesis.Backward.Main.Meeting
#print axioms Lachesis.Backward.Main.Meeting.counted
#print axioms Lachesis.Backward.Main.Meeting.protect
