import Kernels.SparseAttention.HangAt
import Kernels.SparseAttention.GrantTouch

/-! # The ordinary events that bracket Tensor Memory use -/

namespace Lachesis.SparseAttention.History
open Front Exec Progress

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t : Thread k}
    {i p j c r z : Nat} {x : H.E} {y : Ev Loc}

set_option maxHeartbeats 1500000 in
theorem cell (hx : H.X.In x (.cell c r z)) (ni : ¬H.X.IsInit x) (own : H.X.issueOf x = none) :
    ∃ (t : Thread k) (i : Nat) (rec_ : Rec),
      t.1.val = c ∧ ln t = 0 ∧ (H.runs t)[i]? = some rec_ ∧ Charge H t rec_ ∧
      ((∃ b v, wp t = 2 ∧ (H.st t i).pc = 118 ∧ H.X.ev x =
        .own t (t,i) 3 (.acc ⟨rectangle c 0 128 512,.rmw .weak (.alloc b 16) none v⟩)) ∨
       (∃ v, wp t = 3 ∧ (H.st t i).pc = 2150 ∧ H.X.ev x =
        .own t (t,i) 2 (.acc ⟨rectangle c 0 128 512,.rmw .weak (.dealloc 0 0 16) none v⟩))) := by
  cases he : H.X.ev x with
  | init l v => exact (ni ⟨l,v,he⟩).elim
  | unit => simp [issueOf,he] at own
  | own t q p y =>
    obtain ⟨i,j,rfl,h⟩ := H.own he
    obtain ⟨rec_,hr,hit⟩ := Option.bind_eq_some_iff.mp h
    have takes_ := charged hx he

    cases y <;> simp [In,fp,he,Ev.fp] at hx
    case meet l o ins =>
      obtain ⟨_,eq⟩ := H.count hr (show Warp.MeetR rec_ l o ins from ⟨p,j,hit⟩)
      rw [eq] at hx
      cases hx
    rename_i a
    have ht : Contact rec_ := by
      obtain ⟨st,hs,ha⟩ := Option.bind_eq_some_iff.mp hit
      exact .inr ⟨st,List.mem_of_getElem? hs,a,List.mem_of_getElem? ha,c,r,z,hx⟩
    obtain ⟨hl,op⟩ := charge hr (H.past_of he) ht takes_
    refine ⟨t,i,rec_,?_,hl,hr,op,?_⟩
    · rcases op with ⟨_,_,_,_⟩|⟨_,_,rfl|rfl⟩|⟨_,_,_,_,rfl|rfl⟩
      all_goals
        rcases p with _|_|_|_|_|_|_|_|p <;> rcases j with _|_|j <;>
          simp [grantRecord,Tree.met,Tree.allocTail,hl,releaseRecord,returnRecord,shaped,StepOut.fail] at hit
      all_goals subst a; simp [cell_rectangle,handle,sm] at hx <;> exact hx.1.symm
    cases op with
    | grant hw u v _ =>
      have site : (H.st t i).pc = 118 :=
        (offer_site hr (show Warp.MeetR _ (.meet t.1 (wp t) full 2)
          ⟨118,Nat.pair 512 (adr 229648)⟩ u.ins from ⟨0,0,rfl⟩)).symm
      rcases p with _|_|_|_|_|_|_|_|p <;> rcases j with _|_|j <;>
        simp [grantRecord,Tree.met,Tree.allocTail,hl] at hit
      all_goals subst a; simp [cell_rectangle,handle,sm] at hx
      rw [hx.1]
      exact .inl ⟨_,_,hw,site,rfl⟩

    | release _ _ eq =>
      rcases eq with rfl|rfl <;>
        rcases p with _|_|_|_|p <;> rcases j with _|_|j <;>
        simp [Tree.met,releaseRecord,shaped,StepOut.fail] at hit
      all_goals subst a; simp at hx
    | free hw m _ u eq =>
      have offer : Warp.MeetR rec_ (.meet t.1 (wp t) full m)
          ⟨2150,Nat.pair 512 0⟩ u.ins := by
        refine ⟨0,0,?_⟩
        rcases eq with rfl|rfl <;> rfl
      have site : (H.st t i).pc = 2150 := (offer_site hr offer).symm
      rcases eq with rfl|rfl <;>
        rcases p with _|_|_|_|p <;> rcases j with _|_|j <;>
        simp [Tree.met,returnRecord,shaped,StepOut.fail] at hit
      all_goals subst a; simp [cell_rectangle] at hx
      all_goals rw [hx.1]; exact .inr ⟨_,hw,site,rfl⟩

end Lachesis.SparseAttention.History
#print axioms Lachesis.SparseAttention.History.cell
