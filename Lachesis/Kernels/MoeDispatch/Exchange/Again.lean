import Kernels.MoeDispatch.Exchange.Tick
import Kernels.MoeDispatch.Exchange.Last

/-! # The phase and both flag arrays in the restart image -/

namespace Lachesis.Dispatch.Exchange
open Front Exec

variable {S : Launches} {C : Calls} {H : History S C}
    {j r : Nat} {w : H.E}

theorem Clock.leaves (K : Clock H) (hr : r < 8) (hw : K.tick (2*j+1) r w) :
    Dispatch.leaves H.X j r 0 (tag C.before (2*j+1)) := by
  obtain ⟨ww,ni,fw,kw⟩ := K.post hr hw
  rw [stage_at] at kw
  intro b hb
  have nth := AllReduce.globalBytes.get (m:=r) (off:=0) hb
  refine ⟨w,⟨ww,b,by rw [fw]; exact nth,by rw [K.advance hr hw]; rfl⟩,
    .inr (by unfold launch at kw; omega),?_⟩
  intro e hit bound co
  have wr := (H.ok.wf.co_wf _ _ co).2.1
  by_cases init : H.X.IsInit e
  · have wl : H.X.In w (byte r (0+b)) := by rw [In,fw]; exact List.mem_of_getElem? nth
    exact H.ok.co_cycle co (H.ok.wf.co_init _ _ init ww ⟨_,hit,wl⟩ (fun h => ni (h ▸ init)))
  obtain ⟨i,he⟩ := K.writes hr (List.mem_of_getElem? nth) wr init hit
  have ke := (K.post hr he).2.2.2
  have before := bound.resolve_left init
  have le : i ≤ 2*j+1 := by unfold updater launch at ke; omega
  rcases le.eq_or_lt with eq|lt
  · subst i
    exact H.ok.wf.co_irrefl _ ((K.once he hw) ▸ co)
  exact H.ok.co_cycle co (K.co hr he hw lt)

theorem again (F : Flags H) (K : Clock H)
    (finished : ∀ t : S.Thread, ∃ q k e, H.X.ev e = .own t q k .exit)
    (hj : j < C.count) (hr : r < 8)
    (clear : ∀ s < 8, Dispatch.leaves H.X j r (At.received (C.before+j+1) s) (2^32-1)) :
    ∀ w ∈ ready C.capacity (C.before+j+1), Dispatch.leaves H.X j r w.1 w.2 := by
  intro w mem
  rcases List.mem_cons.mp mem with rfl|tail
  · obtain ⟨e,he⟩ := K.finished (i:=2*j+1) (by omega) hr (fun t _ => finished t)
    have eq : tag C.before (2*j+1) = 2*(C.before+j+1)%2^32 := by unfold tag; omega
    exact eq ▸ K.leaves hr he
  obtain ⟨s,hs,m⟩ := List.mem_flatMap.mp tail
  have small := List.mem_range.mp hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl
  · exact clear s small
  · obtain ⟨e,he⟩ := F.finished (i:=2*j) (by omega) small hr (fun t _ => finished t)
    obtain ⟨a,ha,_⟩ := F.answer small hr he
    have h := F.leaves small hr ha
    rw [dispatch_offset,show 2*j/2 = j by omega,
      show tag C.before (2*j) = (2*(C.before+j+1)-1)%2^32 by unfold tag; omega] at h
    exact h
  obtain ⟨e,he⟩ := F.finished (i:=2*j+1) (by omega) small hr (fun t _ => finished t)
  obtain ⟨a,ha,_⟩ := F.answer small hr he
  have h := F.leaves small hr ha
  rw [combine_offset,show (2*j+1)/2 = j by omega,
    show tag C.before (2*j+1) = 2*(C.before+j+1)%2^32 by unfold tag; omega] at h
  exact h

end Lachesis.Dispatch.Exchange
#print axioms Lachesis.Dispatch.Exchange.again
