import Kernels.SparseAttention.BankPulse

/-! # Selecting the lane that owes a particular mbarrier credit -/

namespace Lachesis.SparseAttention.Progress
open Front

variable {k : KLaunch} {d : KDecoded} {H : History k d} {c : Fin k.nctas}
  {n o phase seat w x : Nat} {z : Job}

def Ahead (H : History k d) (c : Fin k.nctas) (n o phase seat : Nat) : Prop :=
  ∃ (u : Thread k) (a : Nat) (z : Job), u.1 = c ∧ a < n ∧ z ∈ work k H.runs c ∧
    Pulse u z (give a o phase seat)

def Supplied (H : History k d) (c : Fin k.nctas) (n o phase : Nat) : Prop :=
  ∀ seat, Required k H.runs c o (phase-1) seat → phase ≠ 0 → Ahead H c n o (phase-1) seat

theorem at_lane (H : History k d) (c : Fin k.nctas) (hx : x < 384) :
    ∃ u : Thread k, u.1 = c ∧ u.2.val = x := by
  exact ⟨(c,⟨x,by rw [H.setup.nthreads]; exact hx⟩),rfl,rfl⟩

theorem leader_at (H : History k d) (c : Fin k.nctas) (hw : w < 12) :
    ∃ u : Thread k, u.1 = c ∧ wp u = w ∧ elected u := by
  obtain ⟨u,hc,hu⟩ := at_lane H c (x := 32*w+k.leader c w full%32) (by omega)
  have warp : wp u = w := by unfold wp; omega
  refine ⟨u,hc,warp,?_⟩
  unfold elected ln
  rw [hc,warp]
  omega

theorem issuing (H : History k d) (c : Fin k.nctas) : ∃ u : Thread k, u.1 = c ∧ Issuer u := by
  exact leader_at H c (by decide : 8 < 12)

theorem group (H : History k d) (c : Fin k.nctas) (hx : x < 4) :
    ∃ u : Thread k, u.1 = c ∧ Gatherer u ∧ wp u-4 = x := by
  obtain ⟨u,hc,hw,he⟩ := leader_at H c (w := x+4) (by omega)
  exact ⟨u,hc,⟨by omega,by omega,he⟩,by omega⟩

theorem response_seat (H : History k d) (c : Fin k.nctas) (hs : seat < 330) :
    ∃ u : Thread k, u.1 = c ∧ Shield.Reader u ∧ CLC.chair u = seat := by
  by_cases h : seat < 256
  · obtain ⟨u,hc,hu⟩ := at_lane H c (x := seat) (by omega)
    have hw : wp u < 8 := by unfold wp; omega
    exact ⟨u,hc,.inl hw,by simp [CLC.chair,hw,hu]⟩
  by_cases e : seat = 256
  · obtain ⟨u,hc,hw,he⟩ := issuing H c
    exact ⟨u,hc,.inr (.inl ⟨hw,he⟩),by simp [CLC.chair,hw,e]⟩

  by_cases g : seat < 266
  · obtain ⟨u,hc,hu⟩ := at_lane H c (x := 288+(seat-257)) (by omega)
    have hw : wp u = 9 := by unfold wp; omega
    have hl : ln u ≤ 8 := by unfold ln; omega
    refine ⟨u,hc,.inr (.inr (.inl ⟨hw,hl⟩)),?_⟩
    simp [CLC.chair,hw,ln]; omega
  obtain ⟨u,hc,hu⟩ := at_lane H c (x := 320+(seat-266)) (by omega)
  have hw : 10 ≤ wp u ∧ wp u < 12 := by unfold wp; omega
  refine ⟨u,hc,.inr (.inr (.inr hw)),?_⟩
  unfold CLC.chair
  split_ifs <;> omega

theorem simple_required (h : Required k H.runs c o phase seat)
    (outside : o < 229488 ∨ 229536 ≤ o) : seat < baseSeats o := by
  rcases h with h|⟨_,_,_⟩
  · exact h
  · omega

theorem on_job (h : z ∈ work k H.runs c) : Visit k c 0 0 (tasks k H.runs c) z.r z.p z.I :=
  visit (H.setup.tasks_jobs H.issued.2.2 c) h

end Lachesis.SparseAttention.Progress
#print axioms Lachesis.SparseAttention.Progress.response_seat
