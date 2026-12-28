import Kernels.FA4SplitContext.FVerified
import Kernels.FA4SplitContext.FConsumer
import Kernels.FA4SplitContext.FVisitControl

/-! # Identifying a consumer operation from the execution graph -/
namespace Lachesis.FA4SplitContext.Tile.Visit
open Front Exec W15
open Dispatch (Record Location)
variable {c : Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {i pc k : Nat} {e : H.E} {b : Bool} {r : Record}
  {a' : Access Location Empty .thread}

private theorem actual (hr : (H.runs t)[i]? = some r)
    (ok : Verified t pc r) (ev : H.X.ev e = .own t (t,i) k (.acc a')) : Traffic t pc k a' := by
  obtain ⟨_,_,eq,at_⟩ := H.own ev
  cases eq
  rw [ownAt,hr,Option.bind_some] at at_
  obtain ⟨_,hi,last⟩ := Option.bind_eq_some_iff.mp at_
  exact ok.own hi _ (List.mem_of_getElem? last)

private theorem wait_pc {v} {a' : Access Location Empty .thread}
    (kind : Traffic t pc 1 a')
    (eq : a' = ⟨shared t.2.1.val 2368 8,
      .read (.strong .acquire .cta) (.wait (.parity b)) v⟩) : Gets pc := by
  cases kind with
  | safe away =>
    rw [eq] at away
    exact (away _ (Check.here (by decide)) _ _ (by decide) (by decide) rfl).elim
  | sample empty site =>
    cases empty
    · exact site rfl
    exact (Check.distinct (congrArg Access.fp eq)).elim
  | payload lo hi pos wr =>
    have mem := Check.here (n:=8) (off:=2368) (x:=t.2.1.val) (by decide)
    have fp := congrArg Access.fp eq
    dsimp only at fp
    rw [← fp] at mem
    obtain ⟨j,hj,he⟩ := shared_byte mem
    simp at he
    omega

private theorem give_pc {v} {a' : Access Location Empty .thread}
    (kind : Traffic t pc 0 a')
    (eq : a' = ⟨shared t.2.1.val 2376 8,
      .rmw (.strong (.relaxed,.release) .cta) (.mb 1 0) (some .ret) v⟩) : Gives pc := by
  cases kind with
  | safe away =>
    rw [eq] at away
    exact (away _ (Check.here (by decide)) _ _ (by decide) (by decide) rfl).elim
  | init | sample => cases congrArg Access.op eq
  | publish empty _ site =>
    cases empty
    · exact (Check.distinct (congrArg Access.fp eq).symm).elim
    exact site rfl
  | payload lo hi pos wr =>
    have mem := Check.here (n:=8) (off:=2376) (x:=t.2.1.val) (by decide)
    have fp := congrArg Access.fp eq
    dsimp only at fp
    rw [← fp] at mem
    obtain ⟨j,hj,he⟩ := shared_byte mem
    simp at he
    omega

theorem at_wait (hr : (H.runs t)[i]? = some r) (ok : Verified t pc r)
    (other : ¬scheduler pc) (h : Hearing H t i b e) : first.contains pc := by
  obtain ⟨v,ev⟩ := h
  have he := wait_pc (v:=v) (b:=b) (actual hr ok ev) rfl
  have table : [358,735,1303,2152,3308,5299].all (fun k =>
      scheduler k || first.contains k) = true := by decide
  exact (Bool.or_eq_true_iff.mp (List.all_eq_true.mp table _ he)).resolve_left other

theorem at_give (hr : (H.runs t)[i]? = some r) (ok : Verified t pc r)
    (other : ¬scheduler pc) (h : Giving H t i e) : last.contains pc := by
  obtain ⟨v,ev⟩ := h
  have he := give_pc (v:=v) (actual hr ok ev) rfl
  have table : [362,739,1306,2156,3312,5303].all (fun k =>
      scheduler k || last.contains k) = true := by decide
  exact (Bool.or_eq_true_iff.mp (List.all_eq_true.mp table _ he)).resolve_left other

end Lachesis.FA4SplitContext.Tile.Visit
