import Kernels.MoeDispatch.Finish.Data
import Kernels.MoeDispatch.Meet.Index

/-! # The dispatch meetings after the dependent-launch hint

Only warp zero offers a candidate, and only a winning warp
performs the barrier. Both use the complete warp mask. -/

namespace Lachesis.Dispatch.Finish
open Front Warp Meet

variable {S : Launches} {C : Calls} {H : History S C} {t : S.Thread}
    {allow : Record → Prop} {P : H.Prefix t allow} {sites : Sites}
    {i j k m n r u d : Nat} {a : Data} {rs : Actions}

theorem shuffle_mem (a : Data) (hu : u < 32) :
    (shuffleAt i n u,shuffle (S:=S) t m (vote n u a.bid.done) a.bid.offers) ∈
      a.records (S:=S) t C i j r n u m := by
  rw [Data.records,Data.body,ite_eq_left hu,Bid.records]
  exact List.mem_append_left _ (List.mem_append_right _
    (List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _))))

theorem pass_mem (a : Data) (hu : u < 32) (yes : a.bid.chosen) :
    (passAt i n u,pass (S:=S) t (m+1) a.warp) ∈
      a.records (S:=S) t C i j r n u m := by
  rw [Data.records,Data.body,ite_eq_left hu,ite_eq_left yes,handoff]
  exact List.mem_append_left _ (List.mem_append_right _
    (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ (List.mem_singleton_self _))))))

theorem shuffle_slot {v : Told} {x : Nat} (hk : t.1.val/8%6 = 1)
    (eq : P.recd i = shuffle (S:=S) t m x v)
    (pos : sites t.1.val (t.2.2.val/32) m = Site.lastWarp) : Slot sites P m i := by
  have free : ¬IsBar (S:=S) t Site.lastWarp := by
    intro hb
    rw [IsBar,(H.kernel_text t hk).code (pc:=Site.lastWarp) rfl] at hb
    cases hb
  rw [shuffle] at eq
  split at eq
  · exact ballot_slot eq pos free
  constructor <;> rw [eq]
  · intro l o ins off
    obtain ⟨s,hs,hx⟩ := off.mem
    simp [StepOut.fail,ballot,rendezvous] at hs
    rcases hs with rfl|rfl|rfl <;> simp at hx
    obtain ⟨rfl,rfl,rfl⟩ := hx
    refine ⟨(by intro h; cases h),m,rfl,?_⟩
    rw [pos]
    exact ⟨rfl,fun hb => (free hb).elim⟩
  · exact ⟨_,_,0,0,rfl⟩

theorem pass_slot {v : Told} (eq : P.recd i = pass (S:=S) t m v)
    (pos : sites t.1.val (t.2.2.val/32) m = Site.passCount) : Slot sites P m i := by
  constructor <;> rw [eq]
  · intro l o ins off
    obtain ⟨s,hs,hx⟩ := off.mem
    simp [pass,rendezvous] at hs
    rcases hs with rfl|rfl <;> simp at hx
    obtain ⟨rfl,rfl,rfl⟩ := hx
    exact ⟨(by intro h; cases h),m,rfl,pos.symm,fun _ => rfl⟩
  · exact ⟨_,_,0,0,rfl⟩

theorem found (hk : t.1.val/8%6 = 1) (path : P.toTrack.Path d k rs)
    (incl : a.records (S:=S) t C i j r n u m ⊆ rs)
    (sh : u < 32 → sites t.1.val (t.2.2.val/32) m = Site.lastWarp)
    (ba : u < 32 → sites t.1.val (t.2.2.val/32) (m+1) = Site.passCount) :
    ∀ x, m ≤ x → x < a.meetings m u → Meet.Found sites P k x := by
  intro x lo hi
  rw [Data.meetings] at hi
  split at hi
  case isFalse => omega
  rename_i hw
  rcases lo.eq_or_lt with rfl|lt
  · obtain ⟨-,lt,eq⟩ := path.record (incl (shuffle_mem a hw))
    exact ⟨_,lt,shuffle_slot hk eq (sh hw)⟩
  split at hi
  case isFalse => omega
  rename_i yes
  obtain rfl : x = m+1 := by omega
  obtain ⟨-,lt,eq⟩ := path.record (incl (pass_mem a hw yes))
  exact ⟨_,lt,pass_slot eq (ba hw)⟩

end Lachesis.Dispatch.Finish
#print axioms Lachesis.Dispatch.Finish.found
