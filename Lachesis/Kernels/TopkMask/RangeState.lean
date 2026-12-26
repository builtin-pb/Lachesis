import Kernels.TopkMask.RangeHandoff
import Kernels.TopkMask.RadixEdges
import Kernels.TopkMask.Cells

/-! # Program positions of all accesses to the reusable buffer

A state access can occur in the setup or a digit, after a copy,
or on the reset path. A poll is one record, so the argument
preserves its stage and component as well as the instruction. -/

namespace Lachesis.TopkMask.History
open Front Exec VectorPass
set_option Elab.async false
variable {S : Launches} {H : History S} {t : S.Thread} {T : H.Trace t}
    {e : H.E} {op : Op Empty .thread} {n o k j pc l i a : Nat} {z : Record}

theorem state_fp (he : H.X.ev e = .own t (t,n) k (.acc ⟨stateWord t o,op⟩)) :
    H.X.fp e = (List.range 4).map fun b =>
      (none,.heap 0 (3104 * (t.2.1.val/3) + o + b)) := by
  obtain ⟨_,hc⟩ := H.call t.1
  rw [fp_own he]
  simp only [Ev.fp,stateWord,List.map_map]
  exact List.map_congr_left fun _ _ => hc.byte 0 _

private theorem not_vector {r : Nat} {f ld st : Nat → Nat} {u : Replies} {xs : Actions}
    (out : Outputs t r f ld st u xs) (hit : xs[j]? = some (pc,z))
    (own : (z.own[k]?).bind (·[l]?) = some (.acc ⟨stateWord t o,op⟩)) : False := by
  obtain ⟨_,_,_,_,⟨_,_,eq⟩|⟨_,_,eq⟩⟩ := out.classify hit own
  all_goals
    have h := congrArg (fun x => x.fp[0]?) eq
    simp [Ev.fp,stateWord,heapWord] at h

namespace Trace

theorem digit_position (r : Radix.Row T i)
    (hit : (T.seq.atRow i).actions[a]? = some (pc,z))
    (own : (z.own[k]?).bind (·[l]?) = some (.acc ⟨stateWord t o,op⟩))
    (seen : T.seq.kPos i + 1 + a < T.path.count)
    (he : H.X.ev e = .own t (t,T.path.pos (T.seq.kPos i + 1 + a)) k
      (.acc ⟨stateWord t o,op⟩)) :
    Nonempty (r.SetupAt pc e (.acc ⟨stateWord t o,op⟩)) ∨
      ∃ d b, Nonempty (r.At d b pc e (.acc ⟨stateWord t o,op⟩)) := by
  have hl : H.X.In e (none,.heap 0 (3104 * (t.2.1.val/3) + o + 0)) := by
    rw [In,state_fp he]
    exact List.mem_cons_self
  rcases r.position hit with ⟨s,rfl,h⟩|⟨s,rfl,h⟩|⟨d,hd,b,hb,s,rfl,h|⟨_,h⟩⟩|⟨s,rfl,h⟩
  · obtain ⟨_,_,_,⟨_,_,_,eq⟩|⟨_,_,_,_,_,eq⟩⟩ := Stage.classify h own
    all_goals
      have eq0 := congrArg (fun x => x.fp[0]?) eq
      simp [Ev.fp,stateWord,heapWord,Stage.word,Lane.sharedWord] at eq0
  · exact .inl ⟨⟨s,k,l,z,h,own,seen,he⟩⟩
  · exact .inr ⟨d,b,⟨⟨hd,hb,s,k,l,z,h,own,seen,he⟩⟩⟩
  · have bad := (Lane.Meeting.of_item (Radix.bar_line hb) h).space H he own hl
    rw [H.heap_global] at bad
    cases bad
  · obtain ⟨y,b,u,pre,_,eq,notGlobal⟩ := r.mask.contents
    rw [eq] at h
    by_cases hs : s < pre.length
    · rw [List.getElem?_append_left hs] at h
      exact (notGlobal hl (H.heap_global _ _) he (List.mem_of_getElem? h) own).elim
    · rw [List.getElem?_append_right (Nat.le_of_not_lt hs)] at h
      exact (not_vector (Lane.outputs t _ _ _ u) h own).elim

private theorem handoff_position (r : Copy.Row T i)
    (hit : (T.seq.atRow i).actions[a]? = some (pc,z))
    (own : (z.own[k]?).bind (·[l]?) = some (.acc ⟨stateWord t o,op⟩))
    (seen : T.seq.kPos i + 1 + a < T.path.count)
    (he : H.X.ev e = .own t (t,T.path.pos (T.seq.kPos i + 1 + a)) k
      (.acc ⟨stateWord t o,op⟩)) :
    ∃ pc, Nonempty (r.HandoffAt pc e (.acc ⟨stateWord t o,op⟩)) := by
  rw [r.eq] at hit
  change (r.first ++ r.last)[a]? = some (pc,z) at hit
  by_cases lt : a < r.first.length
  · rw [List.getElem?_append_left lt] at hit
    exact (not_vector (Copy.outputs t _ _ r.o) hit own).elim
  rw [List.getElem?_append_right (Nat.le_of_not_lt lt)] at hit
  refine ⟨pc,⟨⟨a - r.first.length,k,l,z,hit,own,?_,?_⟩⟩⟩
  · rwa [Copy.Row.index,Nat.add_sub_of_le (Nat.le_of_not_lt lt)]
  · rwa [Copy.Row.index,Nat.add_sub_of_le (Nat.le_of_not_lt lt)]

theorem state_cases (T : H.Trace t)
    (he : H.X.ev e = .own t (t,n) k (.acc ⟨stateWord t o,op⟩)) :
    let x := Ev.acc ⟨stateWord t o,op⟩
    (∃ i, Nonempty (Radix.Row T i) ∧ ∀ r : Radix.Row T i,
      (∃ pc, Nonempty (r.SetupAt pc e x)) ∨ ∃ d b pc, Nonempty (r.At d b pc e x)) ∨
    (∃ i, Nonempty (Copy.Row T i) ∧ ∀ r : Copy.Row T i,
      ∃ pc, Nonempty (r.HandoffAt pc e x)) ∨
    ∃ (j pc : Nat) (z : Record) (l : Nat), n = T.path.pos (T.seq.endPos+j) ∧
      T.seq.done[j]? = some (pc,z) ∧ (z.own[k]?).bind (·[l]?) = some x ∧
      T.seq.endPos+j < T.path.count := by
  have hl : H.X.In e (none,.heap 0 (3104 * (t.2.1.val/3) + o + 0)) := by
    rw [In,state_fp he]
    exact List.mem_cons_self
  have hg := H.heap_global 0 (3104 * (t.2.1.val/3) + o + 0)
  obtain ⟨a,seen,pc,z,l,hit,rfl,own⟩ := T.cover he
  rcases T.seq.position hit with entry|⟨_,_,_,arg|eq⟩|⟨i,hi,b,rfl,act⟩|⟨j,rfl,h⟩
  · have hm : H.X.IsMemOp e := by
      obtain ⟨z,_,shape,_,own⟩ := H.shape he
      rcases shape own with ⟨_,sc,_⟩|⟨_,_,meet⟩
      · change Scalar op at sc
        cases sc <;> simp [IsMemOp,Reads,Writes,acc?,he,Op.reads,Op.writes]
      · have bad := meet.space H he own hl
        rw [hg] at bad
        cases bad
    exact (Allowed.not_entry hm hl hg he entry own).elim
  · exact (Allowed.not_argument hl hg he arg own).elim
  · obtain ⟨_,rfl⟩ := Prod.mk.inj eq
    have hx := Lane.mem_flat own
    simp [kRecord] at hx
    have eq0 := congrArg (fun ls => ls[0]?) hx.1
    simp [stateWord] at eq0
  · by_cases sel : (T.seq.atRow i).ordinary t
    · refine .inl ⟨i,Radix.Row.exists_of T hi sel,fun r => ?_⟩
      rcases digit_position r act own seen he with setup|⟨d,b,digit⟩
      · exact .inl ⟨pc,setup⟩
      · exact .inr ⟨d,b,pc,digit⟩
    · exact .inr (.inl ⟨i,Copy.Row.exists_of T hi sel,fun r => handoff_position r act own seen he⟩)
  · exact .inr (.inr ⟨j,pc,z,l,rfl,h,own,seen⟩)

end Trace
end Lachesis.TopkMask.History
#print axioms Lachesis.TopkMask.History.Trace.state_cases
