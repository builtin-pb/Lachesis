import Kernels.SparseAttention.Post
import Kernels.SparseAttention.Catalogue
import Kernels.SparseAttention.CancelNames

/-! # Every possible writer of the handle gives zero

The argument only uses the addresses of the post-barrier instructions.
It therefore applies before proving what any load of the handle returns. -/

namespace Lachesis.SparseAttention.History
open Front Shield

variable {k : KLaunch} {d : KDecoded} {t : Thread k} {H : History k d}
    {i j m n p q c : Nat} {r : Rec}

def PreservesHandle (r : Rec) : Prop :=
  (∀ st ∈ r.own, ∀ a, Ev.acc a ∈ st → HandleWrite a) ∧
  (∀ st ∈ r.unit, ∀ a ∈ st, ∀ c o, sm c o ∈ a.fp → 229648 ≤ o → o < 229652 →
    a.op.writes = false)

private theorem apart {c o b x l : Nat} (h : sm c o ∈ smBytesAt b x l)
    (low : 229648 ≤ o) (high : o < 229652) (off : x+l ≤ 229648 ∨ 229652 ≤ x) : False := by
  obtain ⟨j,hj,he⟩ := List.mem_map.mp h
  simp [sm] at he
  rw [List.mem_range] at hj
  omega

theorem handle_letter (h : Letter t n p r m q) : PreservesHandle r := by
  cases h
  case other clear _ =>
    refine ⟨fun st hs a ha c o hl lo hi wr => ?_,fun st hs a ha c o hl lo hi => ?_⟩
    · exact ((clear.own st hs a ha _ hl).1 c o rfl).2 wr ⟨lo,hi⟩ |>.elim
    · exact Bool.eq_false_iff.mpr fun hw => ((clear.unit st hs a ha _ hl).2 hw c o rfl).2 ⟨lo,hi⟩
  all_goals
    simp [PreservesHandle,HandleWrite,waitRec,arriveRec,askRec,toldRec,fenceRec,Access.signal,Op.writes]
  all_goals
    repeat' apply And.intro
  all_goals
    intro c o hl lo
    apply le_of_not_gt; intro hi
    exact (apart hl lo hi (by decide)).elim

theorem handle_post {rs : List Rec} (h : Letters t n p rs) (hr : r ∈ rs) : PreservesHandle r := by
  induction h with
  | nil => cases hr
  | cons first _ ih =>
    rcases List.mem_cons.mp hr with rfl|hr
    · exact handle_letter first
    · exact ih hr

theorem keeps_handle (past : H.Past t i) (hr : (H.runs t)[i]? = some r) :
    PreservesHandle r := by
  rcases lt_or_ge i (H.start t) with early|late
  · rcases in_place hr past early with h|⟨a,w,b,eq,_,rfl⟩|⟨m,u,hm,_,rfl⟩
    · exact ⟨fun _ hs z hz => (h.2 _ hs (.acc z) hz).2,by rw [h.1]; simp⟩
    · have bound := (range_bank t (w := w) (by rw [eq]; simp)).2
      simp [PreservesHandle,HandleWrite,fresh,Op.writes]
      intro c o hl lo
      apply le_of_not_gt; intro hi
      exact (apart hl lo hi (by omega)).elim
    · simp [PreservesHandle,HandleWrite,barrier,Tree.met,launchTail,barEvs,sm]
  refine handle_post (post past late) (List.mem_of_getElem? (i := i-H.start t) ?_)
  rw [List.getElem?_drop,Nat.add_sub_of_le late,List.getElem?_take]
  simpa using hr

theorem handle_writer {y : H.E} {l : Loc} (wy : H.X.Writes y) (ni : ¬H.X.IsInit y)
    (hy : H.X.In y l) (hl : l ∈ handle c) :
    ∃ w, H.X.fp y = handle c ∧ H.X.wv y = .num w ∧ w % 2^32 = 0 := by
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hl
  rw [List.mem_range] at hj
  cases he : H.X.ev y with
  | init l v => exact (ni ⟨l,v,he⟩).elim
  | unit a x =>
    obtain ⟨t,i,r,z,u,j',b,ha,hr,hz,hn⟩ := CLC.unit_at he
    obtain ⟨st,hs,hb⟩ := Option.bind_eq_some_iff.mp hz
    have hl : sm c (229648+j) ∈ b.fp := by simpa [Exec.In,Exec.fp,he,hn.fp.1] using hy
    have no := (keeps_handle (H.past_of ha) hr).2 st (List.mem_of_getElem? hs) b
      (List.mem_of_getElem? hb) _ _ hl (by omega) (by omega)
    simp [Exec.Writes,Exec.acc?,he,hn.fp.2.1,no] at wy
  | own t z p x =>
    obtain ⟨i,q,rfl,hx⟩ := H.own he
    obtain ⟨r,hr,hm⟩ := Option.bind_eq_some_iff.mp hx
    obtain ⟨st,hs,hb⟩ := Option.bind_eq_some_iff.mp hm
    cases x <;> simp [Exec.Writes,Exec.acc?,he] at wy
    rename_i a
    have hl : sm c (229648+j) ∈ a.fp := by simpa [Exec.In,Exec.fp,he,Ev.fp] using hy
    obtain ⟨w,rfl,zero⟩ := (keeps_handle (H.past_of he) hr).1 st (List.mem_of_getElem? hs)
      a (List.mem_of_getElem? hb) c _ hl (by omega) (by omega) wy
    exact ⟨w,by simp [Exec.fp,Ev.fp,he],by simp [Exec.wv,Exec.acc?,he],zero⟩

end Lachesis.SparseAttention.History
#print axioms Lachesis.SparseAttention.History.handle_writer
