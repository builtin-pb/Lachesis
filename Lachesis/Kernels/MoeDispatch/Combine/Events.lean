import Kernels.MoeDispatch.Combine.End
import Kernels.MoeDispatch.Combine.Position

/-! # Individual input and output components of one vector -/

namespace Lachesis.Dispatch.Combine
open Front Exec
variable {S : Launches} {C : Calls} {H : History S C} {t : S.Thread}
    {allow : Record → Prop} {P : H.Prefix t allow} {a : Routes}
    {i k z w : Nat} {r : Record} {e : H.E}

namespace Plan
variable (p : Plan P a)

theorem action (hn : active (S:=S) t C) (hz : z < trips t.2.2.val)
    (mem : (i,r) ∈ body t.1.val t.2.1.val C (t.1.val/48) (t.1.val%8)
      a.compact (t.2.2.val+256*z) (iteration (S:=S) t a z) (p.data.vectors z)) :
    i < endStep (S:=S) t C a ∧ P.recd i = r := by
  refine (p.back.path.record ?_).2
  rw [records,ite_eq_left hn]
  exact List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_right _ (List.mem_flatMap.mpr ⟨z,List.mem_range.mpr hz,mem⟩))))

theorem pulled (done : P.cut = endStep (S:=S) t C a) (present : H.Present t)
    (hn : active (S:=S) t C) (hz : z < trips t.2.2.val) (hk : k < a.compact.count)
    (hw : w < 4) :
    ∃ e : H.E, ∃ i, H.X.ev e = .own t (t,i) 0 (.acc ⟨heapBytes t.1.val (a.compact.peer k)
        (row C (t.1.val/48) (t.1.val%8) a.compact k + 16*(t.2.2.val+256*z) + w*4) 4,
        .read .weak .ret (((p.data.vectors z).input k).told.own w)⟩) ∧ 0 < H.barIndex t i := by
  let st := iteration (S:=S) t a z
  let i := readAt a.compact.count k st + gap a.compact.count k
  obtain ⟨bound,rec⟩ := p.action hn hz (i:=i) (r:=readVec
    (heapVec t.1.val (a.compact.peer k) (row C (t.1.val/48) (t.1.val%8) a.compact k
      +16*(t.2.2.val+256*z)) 4 4) .weak ((p.data.vectors z).input k).told)
    (List.mem_append_left _ (List.mem_flatMap.mpr ⟨k,List.mem_range.mpr hk,
      List.mem_cons_of_mem _ (List.mem_singleton_self _)⟩))
  have lt : rowsStep (S:=S) t a < i := by
    unfold i st iteration readAt startLoop
    split_ifs <;> omega
  have cut := bound.trans_eq done.symm
  have pos := p.after_rows hn (lt.trans cut) lt
  have key : ownAt H.runs t i 0 w = some (.acc ⟨heapBytes t.1.val (a.compact.peer k)
        (row C (t.1.val/48) (t.1.val%8) a.compact k + 16*(t.2.2.val+256*z) + w*4) 4,
        .read .weak .ret (((p.data.vectors z).input k).told.own w)⟩) := by
    rw [ownAt,P.agree _ cut,rec]
    interval_cases w <;> rfl
  obtain ⟨e,ev⟩ := present key
  exact ⟨e,i,ev,lt_trans (by decide) pos⟩

theorem stored (done : P.cut = endStep (S:=S) t C a) (present : H.Present t)
    (hn : active (S:=S) t C) (hz : z < trips t.2.2.val) (hw : w < 4) :
    ∃ e : H.E, ∃ i, H.X.ev e = .own t (t,i) 0 (.acc ⟨heapBytes t.1.val 8
      (t.2.1.val*rowBytes + 16*(t.2.2.val+256*z) + w*4) 4,
      .write .weak ((p.data.vectors z).out w % 2^32)⟩) := by
  obtain ⟨bound,rec⟩ := p.action hn hz (i:=storage (S:=S) t a z)
    (r:=store t.1.val t.2.1.val (t.2.2.val+256*z) (p.data.vectors z).out)
    (List.mem_append_right _ (List.mem_singleton_self _))
  have key : ownAt H.runs t (storage (S:=S) t a z) 0 w = some (.acc ⟨heapBytes t.1.val 8
      (t.2.1.val*rowBytes + 16*(t.2.2.val+256*z) + w*4) 4,
      .write .weak ((p.data.vectors z).out w % 2^32)⟩) := by
    rw [ownAt,P.agree _ (bound.trans_eq done.symm),rec]
    interval_cases w <;> rfl
  obtain ⟨e,ev⟩ := present key
  exact ⟨e,_,ev⟩

end Plan
end Lachesis.Dispatch.Combine
#print axioms Lachesis.Dispatch.Combine.Plan.pulled
#print axioms Lachesis.Dispatch.Combine.Plan.stored
