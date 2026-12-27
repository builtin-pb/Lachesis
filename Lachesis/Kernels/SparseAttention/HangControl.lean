import Kernels.SparseAttention.HangSeats

/-! # Credits for the row and query barriers -/

namespace Lachesis.SparseAttention.Progress
open Front

variable {k : KLaunch} {d : KDecoded} {H : History k d} {c : Fin k.nctas}
  {n : Nat} {z : Job}

theorem responseSupply (hz : z ∈ work k H.runs c) :
    Supplied H c (time (z.endTile k)+40) 229624 (z.p+1) := by
  intro seat hs _
  have lt : seat < 2 := simple_required hs (by decide)
  obtain ⟨u,hc,hu⟩ := at_lane H c (by decide : 296 < 384)
  have hw : wp u = 9 := by unfold wp; omega
  have hl : ln u = 8 := by unfold ln; omega
  have := two_le_tiles k z.r
  rcases show seat = 0 ∨ seat = 1 by omega with rfl|rfl
  · exact ⟨u,_,z,hc,by unfold Job.endTile time; omega,hz,.announce hw hl⟩
  · exact ⟨u,_,z,hc,by unfold Job.endTile time; omega,hz,.issue hw hl⟩

theorem acceptSupply (hz : z ∈ work k H.runs c) : Supplied H c (time z.I+70) 229632 z.p := by
  intro seat hs hp
  have lt : seat < 330 := simple_required hs (by decide)
  obtain ⟨u,hc,rd,eq⟩ := response_seat H c lt
  obtain ⟨r,I,v,he⟩ := consecutive (on_job hz) (by omega)
  rw [← eq]
  refine ⟨u,_,⟨r,z.p-1,I⟩,hc,?_,on_route v,.ack rd⟩
  simp [Job.endTile,he]

theorem ropeSupply (hz : z ∈ work k H.runs c) :
    Supplied H c (time z.I+91) 229408 (z.p+1) := by
  intro seat hs _
  have lt : seat < 3 := simple_required hs (by decide)
  obtain ⟨u,hc,h⟩ := issuing H c
  rcases show seat = 0 ∨ seat = 1 ∨ seat = 2 by omega with rfl|rfl|rfl
  · exact ⟨u,_,z,hc,by omega,hz,.ropeAnn h⟩
  · exact ⟨u,_,z,hc,by omega,hz,.rope1 h⟩
  · exact ⟨u,_,z,hc,by omega,hz,.rope2 h⟩

theorem qSupply (hz : z ∈ work k H.runs c) : Supplied H c (time z.I+94) 229400 (z.p+1) := by
  intro seat hs _
  have lt : seat < 9 := simple_required hs (by decide)
  obtain ⟨u,hc,h⟩ := issuing H c
  cases seat with
  | zero => exact ⟨u,_,z,hc,by omega,hz,.qAnn h⟩
  | succ x =>
    rw [show x+1 = 1+x by omega]
    exact ⟨u,_,z,hc,by omega,hz,.qLoad h (by omega)⟩

theorem qDoneSupply (hz : z ∈ work k H.runs c) (le : time z.I+95 < n) :
    Supplied H c n 229416 (z.p+1) := by
  intro seat hs _
  have lt : seat < 1 := simple_required hs (by decide)
  obtain ⟨u,hc,h⟩ := issuing H c
  obtain rfl : seat = 0 := by omega
  exact ⟨u,_,z,hc,le,hz,.qDone h⟩

theorem ropeDoneSupply (hz : z ∈ work k H.runs c) (le : time z.I+92 < n) :
    Supplied H c n 229424 (z.p+1) := by
  intro seat hs _
  have lt : seat < 1 := simple_required hs (by decide)
  obtain ⟨u,hc,h⟩ := issuing H c
  obtain rfl : seat = 0 := by omega
  exact ⟨u,_,z,hc,le,hz,.ropeDone h⟩

theorem storeSupply (hz : z ∈ work k H.runs c) (le : time z.I+75 < n) :
    Supplied H c n 229560 (z.p+1) := by
  intro seat hs _
  have lt : seat < 128 := simple_required hs (by decide)
  obtain ⟨u,hc,hu⟩ := at_lane H c (x := seat) (by omega)
  rw [← hu]
  exact ⟨u,_,z,hc,le,hz,.drain (by unfold wp; omega)⟩

theorem finishedSupply (hz : z ∈ work k H.runs c) :
    Supplied H c (time (z.endTile k)+15) 229568 (z.p+1) := by
  intro seat hs _
  have lt : seat < 4 := simple_required hs (by decide)
  obtain ⟨u,hc,hg,eq⟩ := group H c lt
  rw [← eq]
  exact ⟨u,_,z,hc,by omega,hz,.finish hg⟩

end Lachesis.SparseAttention.Progress
#print axioms Lachesis.SparseAttention.Progress.acceptSupply
