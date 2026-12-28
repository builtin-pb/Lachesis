import Kernels.FA4Backward.Main.MeetingSafeForm

/-! # The shape at each of the main kernel's warp instructions -/

namespace Lachesis.Backward.Main.Meeting
open Front Setup Script Warp

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {S : Launches} {D : Setup S} {t : S.Thread} {r : Record} {m pc i : Nat}
  {a : Act} {l : Place} {o : Offer} {ins : Offers} {H : History S}

private theorem basic (h : Active D t) (act : Basic D t a) (sh : shape t a m r)
    (met : MeetR r l o ins) : RecordOK t m r := by
  cases act with
  | start | exit | fence | seed | poll | signal | report | store4 | stats | peer | commit
  | wait | score | kv | dq | tile | bulk => exact (sh.2 _ _ _ met).elim
  | elect | warpBarrier | tcWait =>
    obtain ⟨⟨_,rfl⟩,_⟩ := sh
    exact synced (by simp [Allowed])
  | bar => exact bar sh
  | broadcast =>
    obtain ⟨_,rfl⟩ := sh
    exact shuffled
  | send | recv =>
    obtain ⟨⟨_,rfl⟩,_⟩ := sh
    apply synced
    simp [Allowed,Main.send,Main.recv,Cluster.round_word h,Cluster.word,shuffle_slot]
  | first =>
    obtain ⟨⟨_,rfl⟩,_⟩ := sh
    exact synced (by simp [Allowed,regJoin,shuffle_slot])
  | tcLoad =>
    obtain ⟨⟨_,rfl⟩,_⟩ := sh
    exact issued
  | tcStore =>
    obtain ⟨⟨_,_,rfl⟩,_⟩ := sh
    exact issued

private theorem other (h : Active D t) (act : Reduction.Other D t a)
    (sh : shape t a m r) (met : MeetR r l o ins) : RecordOK t m r := by
  cases act with
  | basic h' => exact basic h h' sh met
  | gate => exact bar sh
  | take => exact take sh
  | stop => exact stop sh
  | give => exact give sh
  | load =>
    obtain ⟨_,rfl⟩ := sh
    obtain ⟨st,hs,he⟩ := met.mem
    obtain rfl := List.mem_singleton.mp hs
    simp at he

theorem location (sh : shape t a m r) (met : MeetR r l o ins) :
    l = (S.prog.env t).meet full m := by
  cases a with
  | localStep => exact (sh.2 _ _ _ met).elim
  | handle =>
    obtain ⟨_,rfl⟩ := sh
    obtain ⟨st,hs,he⟩ := met.mem
    obtain rfl := List.mem_singleton.mp hs
    simp at he
  | broadcast =>
    obtain ⟨_,rfl⟩ := sh
    exact (Slots.offer met).1
  | check => exact (Checks.offer sh.2 met).1

theorem observed (h : Active D t) (ok : H.Sound)
    (hr : (H.runs t)[i]? = some r) (pres : H.Present t i)
    (met : MeetR r l o ins) :
    ∃ m, l = (S.prog.env t).meet full m ∧ RecordOK t m r := by
  obtain ⟨_,path⟩ := Reduction.classify h ok
  rcases path hr pres with quiet | ⟨a,m,act,sh⟩ | ⟨z,a,m,_,act,sh⟩
  · exact (quiet.noMeet met).elim
  · exact ⟨m,location sh met,other h act sh met⟩
  cases act <;> exact (sh.2 _ _ _ met).elim

/-- Also covers an instruction just beyond the admitted prefix. -/
theorem scheduled (h : Active D t) (ha : a ∈ actions D t)
    (sh : shape t a m r) (met : MeetR r l o ins) : RecordOK t m r := by
  obtain ⟨_,path⟩ := Reduction.index h
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp ha
  rcases path j a hj with act|⟨z,_,_,act⟩
  · exact other h act sh met
  cases act <;> exact (sh.2 _ _ _ met).elim

end Lachesis.Backward.Main.Meeting
#print axioms Lachesis.Backward.Main.Meeting.observed
#print axioms Lachesis.Backward.Main.Meeting.scheduled
