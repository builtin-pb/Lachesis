import Kernels.MoeDispatch.Finish.Choice

/-! # Dispatch shuffle failures

The one possible failure records a missing source after a completed
shuffle wait. Even in an unfinished graph, an actual failure stage
would already imply that lane zero was present. -/

namespace Lachesis.Dispatch
open Front Exec Finish

variable {S : Launches} {C : Calls} {t : S.Thread}

namespace Finish

private theorem clean_of_all {idx : Nat} {rc : Record} {rs : Actions}
    (mem : (idx,rc) ∈ rs) (all : rs.all (fun e => !e.2.fails)) : rc.fails = false :=
  by simpa using (List.all_eq_true.mp all _ mem)

set_option maxRecDepth 6000 in
theorem Data.clean (a : Data) {i j r n u m idx : Nat} {rc : Record}
    (mem : (idx,rc) ∈ a.records (S:=S) t C i j r n u m)
    (ok : u < 32 → idx = shuffleAt i n u → (a.bid.offers.ins 0).isSome) :
    rc.fails = false := by
  simp only [Data.records,List.mem_append] at mem
  rcases mem with (start|body)|exit
  · exact clean_of_all start rfl
  case inr => exact clean_of_all exit rfl
  rw [Data.body] at body
  split at body
  case isFalse => contradiction
  rename_i hu
  rcases List.mem_append.mp body with bid|win
  · rw [Bid.records] at bid
    rcases List.mem_append.mp bid with ticket|pick
    · exact clean_of_all ticket (by unfold arrival; split <;> rfl)
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp pick)
    rw [shuffle,ite_eq_left (ok hu rfl)]
    rfl
  split at win
  case isFalse => contradiction
  simp only [List.mem_append] at win
  rcases win with (pass|count)|flag
  · exact clean_of_all pass (by unfold handoff; split <;> rfl)
  · exact clean_of_all count (by unfold Count.records; split <;> rfl)
  exact clean_of_all flag (by unfold Flag.records; split <;> rfl)

end Finish

namespace History.Sends
variable {H : History S C} (D : H.Sends) {hk : t.1.val/8%6 = 1} {idx k : Nat} {e : H.E}

theorem clean_step (fail : H.X.ev e = .own t (t,idx) k .fail)
    (hu : t.2.2.val < 32)
    (pos : idx = shuffleAt (D.plan t hk).triggerAt (C.rows (t.1.val/48) (t.1.val%8)) t.2.2.val) :
    ((D.plan t hk).last.bid.offers.ins 0).isSome := by
  subst idx
  have step := (D.path t).own (D.aligned t hk) fail
  have gt : 1 < k := by
    obtain ⟨j,hj⟩ := step
    rw [Send.Plan.triggerAt,shuffle_at (D.plan t hk).post.path hu,shuffle] at hj
    rcases k with _|_|k
    · rcases j with _|_|j <;> split at hj <;> simp [ballot,rendezvous,StepOut.fail] at hj
    · rcases j with _|j <;> split at hj <;> simp [ballot,rendezvous,StepOut.fail] at hj
    omega
  obtain ⟨_,_,_,_,_,eq,_⟩ := D.source (hk:=hk) hu fail (.inr ⟨rfl,gt⟩)
  rw [eq]
  rfl

theorem shuffle_ok (present : H.Present t) (lt : idx < (D.path t).cut)
    (hu : t.2.2.val < 32)
    (pos : idx = shuffleAt (D.plan t hk).triggerAt (C.rows (t.1.val/48) (t.1.val%8)) t.2.2.val) :
    ((D.plan t hk).last.bid.offers.ins 0).isSome := by
  by_contra absent
  have err : ownAt H.runs t idx 2 0 = some .fail := by
    rw [ownAt,(D.path t).agree _ lt,pos,Send.Plan.triggerAt,
      shuffle_at (D.plan t hk).post.path hu,shuffle,ite_eq_right absent]
    rfl
  obtain ⟨e,he⟩ := present err
  exact absent (D.clean_step (hk:=hk) he hu pos)

end History.Sends
end Lachesis.Dispatch
#print axioms Lachesis.Dispatch.Finish.Data.clean
#print axioms Lachesis.Dispatch.History.Sends.shuffle_ok
