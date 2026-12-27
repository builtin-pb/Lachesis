import Kernels.SparseAttention.HangCharge

/-! # Every non-initial access to a CTA allocator -/

namespace Lachesis.SparseAttention
open Front Exec Progress

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t : Thread k}
  {i p j c : Nat} {r : Rec} {a : Access Loc Empty .thread}

namespace Progress.Charge

theorem no_unit (h : Charge H t r) : r.unit = [] := by
  cases h with
  | grant => rfl
  | release _ _ eq | free _ _ _ _ eq => rcases eq with rfl|rfl <;> rfl

set_option maxHeartbeats 900000 in
theorem owner (h : Charge H t r) (lead : ln t = 0)
    (hit : (r.own[p]?).bind (·[j]?) = some (.acc a)) (mem : Loc.alloc c 1 ∈ a.fp) :
    t.1.val = c ∧ p = 2 ∧ j = 0 := by
  rcases h with ⟨_,_,_,_⟩|⟨_,_,rfl|rfl⟩|⟨_,_,_,_,rfl|rfl⟩
  all_goals
    rcases p with _|_|_|_|_|_|_|_|p <;> rcases j with _|_|j <;>
      simp [grantRecord,Tree.met,Tree.allocTail,lead,releaseRecord,returnRecord,shaped,StepOut.fail] at hit
  all_goals subst a; simp [mem_rectangle,handle,sm] at mem <;> simp [mem]

end Progress.Charge

namespace History

def AllocAt (H : History k d) (t : Thread k) (i : Nat) (x : H.E) : Prop :=
  ∃ r y, (H.runs t)[i]? = some r ∧ Charge H t r ∧
    (r.own[2]?).bind (·[0]?) = some y ∧ H.X.ev x = .own t (t,i) 2 y

theorem allocator (hr : (H.runs t)[i]? = some r) (past : H.Past t i)
    (hit : ¬Uncharged r) : ln t = 0 ∧ Charge H t r := by
  refine charge hr past (.inl hit) ?_
  exact Bool.eq_true_of_not_eq_false fun he => hit (uncharged H.setup ((H.st_tape t).next hr) he)

theorem alloc {x : H.E} (hx : H.X.In x (.alloc c 1)) (ni : ¬H.X.IsInit x) :
    ∃ t i, t.1.val = c ∧ ln t = 0 ∧ AllocAt H t i x := by
  cases he : H.X.ev x with
  | init l v => exact (ni ⟨l,v,he⟩).elim
  | unit a y =>
    obtain ⟨t,i,r,f,u,j,z,he',hr,hz,hn⟩ := CLC.unit_at he
    obtain ⟨st,hs,ha⟩ := Option.bind_eq_some_iff.mp hz
    have mem : Loc.alloc c 1 ∈ z.fp := by simpa [In,fp,he,hn.fp.1] using hx
    have no := (allocator hr (H.past_of he') (fun h =>
      h.unit st (List.mem_of_getElem? hs) z (List.mem_of_getElem? ha) c mem)).2.no_unit
    rw [no] at hs
    cases hs
  | own t q p y =>
    obtain ⟨i,j,rfl,h⟩ := H.own he
    obtain ⟨r,hr,hit⟩ := Option.bind_eq_some_iff.mp h
    cases y <;> simp [In,fp,he,Ev.fp] at hx
    case meet l o ins =>
      obtain ⟨_,eq⟩ := H.count hr (show Warp.MeetR r l o ins from ⟨p,j,hit⟩)
      rw [eq] at hx
      cases hx
    rename_i a
    obtain ⟨st,hs,ha⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨lead,kind⟩ := allocator hr (H.past_of he) (fun h =>
      h.own st (List.mem_of_getElem? hs) a (List.mem_of_getElem? ha) c hx)
    obtain ⟨hc,rfl,rfl⟩ := kind.owner lead hit hx
    exact ⟨t,i,hc,lead,r,_,hr,kind,hit,he⟩

end History
end Lachesis.SparseAttention
#print axioms Lachesis.SparseAttention.History.alloc
