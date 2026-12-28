import Kernels.SpeculativeTree.FinePhaseCoverage
import Kernels.SpeculativeTree.FinePhaseFinish
import Kernels.SpeculativeTree.ChunkCompare

/-! # A meeting number identifies its exact transmission -/

namespace Lachesis.SpeculativeTree.Fine
open Front Warp

variable {S : Launches} {t : S.Thread} {x : Batch} {n : Nat} {calls : Nat → Batch}
  {H : History S programs n calls} {i m pc : Nat} {f : Option (Nat → Nat)}
  {o : Offer} {a : Offers} {y : Told} {l : Location}

def sent (t : S.Thread) (pc : Nat) (f : Option (Nat → Nat)) : Offer :=
  ⟨pc, match f with | none => 0 | some g => g (t.2.2.val%32)⟩

theorem transmission.posts :
    MeetR (transmission (S:=S) t m pc f y) ((S.prog.env t).meet full m) (sent t pc f) y.ins := by
  cases f <;> exact ⟨0,0,rfl⟩

theorem transmission.inv (h : MeetR (transmission (S:=S) t m pc f y) l o a) :
    l = (S.prog.env t).meet full m ∧ o = sent t pc f ∧ a = y.ins := by
  obtain ⟨s,hs,hx⟩ := h.mem
  cases f with
  | none =>
    simp [transmission,Dispatch.barrier,Dispatch.rendezvous,barEvs] at hs
    rcases hs with rfl|rfl|rfl|rfl <;> simp at hx
    obtain ⟨rfl,rfl,rfl⟩ := hx
    exact ⟨rfl,rfl,rfl⟩
  | some g =>
    simp [transmission,Dispatch.ballot,Dispatch.rendezvous] at hs
    rcases hs with rfl|rfl <;> simp at hx
    obtain ⟨rfl,rfl,rfl⟩ := hx
    exact ⟨rfl,rfl,rfl⟩

namespace Follow
variable (Q : Follow H t)

theorem atSlot (h : Slot (S:=S) t (Q.d.plan (calls (t.1.val/3)) t) i m pc f) :
    ∃ y, Q.lane.recd i = transmission (S:=S) t m pc f y := by
  obtain ⟨y,h⟩ := h.at_i
  exact ⟨y,(Q.walk.path.record h).2.2⟩

theorem offered (h : Slot (S:=S) t (Q.d.plan (calls (t.1.val/3)) t) i m pc f) :
    ∃ a, MeetR (Q.lane.recd i) ((S.prog.env t).meet full m) (sent t pc f) a := by
  obtain ⟨y,eq⟩ := Q.atSlot h
  rw [eq]
  exact ⟨_,transmission.posts⟩

theorem number (h : Slot (S:=S) t (Q.d.plan (calls (t.1.val/3)) t) i m pc f) :
    (Q.lane.state i).meets = m := by
  obtain ⟨_,v⟩ := Q.offered h
  exact Meet.ordinal Q.walk h.lt v

theorem scheduled (hi : i < (Q.d.plan (calls (t.1.val/3)) t).count)
    (off : MeetR (Q.lane.recd i) l o a) :
    let x := calls (t.1.val/3)
    let b := t.2.1.val
    let w := t.2.2.val/32
    let m := (Q.lane.state i).meets
    m < lastMeet x t + 1 ∧ Slot (S:=S) t (Q.d.plan x t) i m
      (meetingPC x b w m) (sends x b w m) := by
  intro x b w m
  have live j hj := (Q.walk.path.at_step (Nat.zero_le j) hj).1
  have lo := Meet.bound (T:=Q.lane.toTrack) (fun j _ hj => live j hj)
    (show i+1 ≤ (Q.d.plan x t).count from hi)
  rw [Q.walk.here.mt,Meet.increment (live i hi) off] at lo
  have hm : m < lastMeet x t + 1 := lo
  obtain ⟨j,s⟩ := coverage Q.fit hm
  obtain ⟨_,eq,_⟩ := AllReduce.Meet.advance (Q.lane.next i (live i hi)) off
  obtain ⟨_,other⟩ := Q.offered s
  subst l
  have same := Meet.equal Q.walk hi off s.lt other
  exact ⟨hm,same.symm ▸ s⟩

theorem describes (hi : i < (Q.d.plan (calls (t.1.val/3)) t).count)
    (off : MeetR (Q.lane.recd i) l o a) :
    let x := calls (t.1.val/3)
    let b := t.2.1.val
    let w := t.2.2.val/32
    let m := (Q.lane.state i).meets
    l = (S.prog.env t).meet full m ∧ o = sent t (meetingPC x b w m) (sends x b w m) := by
  obtain ⟨y,e⟩ := Q.atSlot (Q.scheduled hi off).2
  rw [e] at off
  exact ⟨(transmission.inv off).1,(transmission.inv off).2.1⟩

end Follow
end Lachesis.SpeculativeTree.Fine
