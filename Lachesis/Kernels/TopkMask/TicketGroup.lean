import Kernels.TopkMask.Tickets
import Kernels.TopkMask.LaneReset
import Kernels.TopkMask.RangeGlobal
import Kernels.TopkMask.RangeCounter

/-! # The coherence interval at offset 3080

Membership comes from the issued record at the position of the mark.
A write outside this set is necessarily a final release. A mark
after phase zero has the previous spin's wait in program order. -/

namespace Lachesis.TopkMask.History
open Front Exec
set_option Elab.async false
variable {S : Launches} {H : History S} {T : ∀ t, H.Trace t} {F : ∀ t, (T t).Finish}
    {κ : Fin S.launches.length} {g i u : Nat} {t : S.Thread} {e : H.E}

theorem raw_eq (hk : t.1 = κ) (hg : t.2.1.val/3 = g) :
    stateWord t 3080 = rawCounter κ.val g := by
  rw [stateWord,rawCounter,hg,congrArg Fin.val hk]

theorem Trace.Post.polls {U : H.Trace t} {a : U.Post i u} (p : a.Polled e)
    (hk : t.1 = κ) (hg : t.2.1.val/3 = g) :
    H.Polls κ (rawCounter κ.val g) (counter g) a.phase e := by
  have lo := a.before_exit
  have hi := U.small
  unfold Polled pollEvent at p
  refine ⟨by have : a.phase < U.finishPhase := lo; omega,?_,t,hk,(t,U.path.pos (a.index+2)),1,a.read,?_⟩
  · rw [state_fp p,hg]; rfl
  · rw [←raw_eq hk hg]; exact p

namespace Tickets
variable (C : Tickets T F κ g)

theorem releases : H.Releases κ g T F C.marks := by
  intro t e hk h outside
  obtain ⟨group,_,n,k,op,he⟩ := state_event (H := H) (p := 3104*g+3080)
    h.thread (.inr h.writes) h.footprint
  rw [show (3104*g+3080)%3104 = 3080 by omega] at he
  have hg : t.2.1.val/3 = g := by omega
  obtain ⟨lead,⟨i,u,a,case'⟩|⟨rfl,case'⟩⟩ := (T t).counter_pos (F t) he
  · rcases case' with ⟨rfl,rfl⟩|⟨rfl,hk'⟩
    · have mark : a.Marked e := he.trans (congrArg _ (a.mark_at he).2)
      exact (outside (C.tag hk hg (.row a mark)).1).elim
    · have w := h.writes
      rcases hk' with rfl | rfl
      · rw [Writes,acc?,he,(a.test_at he).2] at w; cases w
      · rw [Writes,acc?,he,(a.poll_at he).2] at w; cases w
  · rcases case' with ⟨rfl,_⟩|⟨rfl,yes,rfl⟩
    · have eq := ((T t).exact_at (y := (F t).markEvent) he
        ((T t).reset_get ((F t).mark_get lead)) rfl).2
      rw [eq] at he
      exact (outside (C.tag hk hg (.exit lead he)).1).elim
    · exact ⟨hg,lead,yes,he⟩

theorem group (clean : ¬H.X.Failed) (ready : ∀ j < κ.val, Ready H.X j) :
    H.Group κ (rawCounter κ.val g) (counter g) C.marks C.phase C.cta (C.last+1) where
  ready := ready
  length := rfl
  loc := by
    intro l hl
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hl
    have bound := C.valid
    unfold groups at bound
    have := List.mem_range.mp hb
    exact ⟨_,by omega,rfl⟩
  small := C.small
  mark := by
    intro e he
    obtain ⟨t,hk,hg,stamp,_⟩ := C.mem e he
    obtain ⟨fp,m⟩ := stamp.mark
    rw [hg] at fp
    rw [raw_eq hk hg] at m
    exact ⟨fp,t,hk,m⟩
  tag := by
    intro e he
    obtain ⟨t,hk,hg,stamp,hc⟩ := C.mem e he
    exact ⟨Nat.lt_succ_of_le (stamp.bound.trans_eq (C.last_eq hk hg)),by omega⟩
  once := fun _ a _ b h k => C.once a b h k
  reset := FinalMarks.reset C.final clean C.releases C.small rfl rfl
  prev := by
    intro e he pos
    obtain ⟨t,hk,hg,stamp,_⟩ := C.mem e he
    obtain ⟨_,_,a,phase,r,poll,po⟩ := stamp.previous pos
    exact ⟨r,phase ▸ Trace.Post.polls poll hk hg,po⟩

end Tickets
end Lachesis.TopkMask.History
#print axioms Lachesis.TopkMask.History.Tickets.group
