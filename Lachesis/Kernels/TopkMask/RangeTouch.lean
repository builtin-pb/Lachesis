import Kernels.TopkMask.RangeSlots
import Kernels.TopkMask.RadixEdges
import Kernels.TopkMask.Cells

/-! # Classification of all shared accesses at their trace positions

Turn selection depends only on the issued script. The first byte
identifies the storage and its alignment. The position then works
for every decomposition of that same turn into four digits. -/

namespace Lachesis.TopkMask
open Front Exec
set_option Elab.async false
variable {S : Launches} {t : S.Thread} {H : History S} {T : H.Trace t}
  {i n k j a b o pc : Nat} {x : Ev (Option Nat × Loc)} {op : Op Empty .thread}
  {name : String} {z : Record} {e : H.E} {l : Option Nat × Loc}

namespace Radix.Row

structure StageAt (r : Radix.Row T i) (e : H.E) (x : Ev (Option Nat × Loc)) where
  j : Nat
  k : Nat
  l : Nat
  pc : Nat
  z : Record
  hit : r.stage[j]? = some (pc,z)
  own : (z.own[k]?).bind (·[l]?) = some x
  seen : T.seq.kPos i + 1 + j < T.path.count
  event : H.X.ev e = .own t (t,T.path.pos (T.seq.kPos i + 1 + j)) k x

theorem shared_position (r : Radix.Row T i) (head : SharedHead t x name o)
    (hit : (T.seq.atRow i).actions[a]? = some (pc,z))
    (own : (z.own[k]?).bind (·[j]?) = some x)
    (seen : T.seq.kPos i + 1 + a < T.path.count)
    (he : H.X.ev e = .own t (t,T.path.pos (T.seq.kPos i + 1 + a)) k x) :
    name = smem ∧ o%4 = 0 ∧
      ((2080 ≤ o ∧ Nonempty (r.StageAt e x)) ∨
       (o < 2080 ∧ Nonempty (r.SetupAt 348 e x)) ∨
       (∃ d b pc, Nonempty (r.At d b pc e x)) ∨
       ∃ pc, Nonempty (r.MaskAt pc e x)) := by
  rcases r.position hit with ⟨s,rfl,h⟩|⟨s,rfl,h⟩|⟨d,hd,b,hb,s,rfl,h|⟨_,h⟩⟩|⟨s,rfl,h⟩
  · obtain ⟨eq,al,lo,_⟩ := head.staging h own
    exact ⟨eq,al,.inl ⟨lo,⟨⟨_,_,_,_,_,h,own,seen,he⟩⟩⟩⟩
  · obtain ⟨eq,rfl,bound⟩ := head.setup r.setup (List.mem_of_getElem? h) own
    exact ⟨eq,by omega,.inr (.inl ⟨by omega,⟨⟨_,_,_,_,h,own,seen,he⟩⟩⟩)⟩
  · let pt : r.At d b pc e x := ⟨hd,hb,_,_,_,_,h,own,seen,he⟩
    obtain ⟨eq,al,_⟩ := head.digit pt.access
    exact ⟨eq,al,.inr (.inr (.inl ⟨d,b,pc,⟨pt⟩⟩))⟩
  · exact (head.meeting (Lane.Meeting.of_item (Radix.bar_line hb) h) own).elim
  · obtain ⟨eq,al,_⟩ := head.mask r.mask (List.mem_of_getElem? h) own
    exact ⟨eq,al,.inr (.inr (.inr ⟨pc,⟨⟨_,_,_,_,h,own,seen,he⟩⟩⟩))⟩

end Radix.Row

namespace History.Trace
variable (T : H.Trace t)

theorem flag_end (he : H.X.ev e = .own t (t,n) k (.acc ⟨Reset.flag t,op⟩)) :
    ∃ (j pc : Nat) (z : Record) (l : Nat), n = T.path.pos (T.seq.endPos+j) ∧ T.seq.done[j]? = some (pc,z) ∧
      (z.own[k]?).bind (·[l]?) = some (Ev.acc ⟨Reset.flag t,op⟩) ∧ T.seq.endPos+j < T.path.count := by
  have head : SharedHead t (.acc ⟨Reset.flag t,op⟩) flagName 0 := rfl
  obtain ⟨u,seen,pc,z,l,hit,rfl,own⟩ := T.cover he
  rcases head.body (s := T.seq) hit own with ⟨i,hi,b,rfl,act⟩|⟨j,rfl,h⟩
  · have ord := head.selected (T.seq.turn hi) (List.mem_of_getElem? act) own
    obtain ⟨r⟩ := Radix.Row.exists_of T hi ord
    exact (flag_ne_smem (r.shared_position head act own seen he).1).elim
  · exact ⟨j,pc,z,l,rfl,h,own,seen⟩

theorem shared_turn (he : H.X.ev e = .own t (t,n) k (.acc ⟨Lane.sharedWord t o,op⟩)) :
    o%4 = 0 ∧ ∃ i, Nonempty (Radix.Row T i) ∧ ∀ r : Radix.Row T i,
      let x := Ev.acc ⟨Lane.sharedWord t o,op⟩
      (2080 ≤ o ∧ Nonempty (r.StageAt e x)) ∨
      (o < 2080 ∧ Nonempty (r.SetupAt 348 e x)) ∨
      (∃ d b pc, Nonempty (r.At d b pc e x)) ∨
      ∃ pc, Nonempty (r.MaskAt pc e x) := by
  have head : SharedHead t (.acc ⟨Lane.sharedWord t o,op⟩) smem o := rfl
  obtain ⟨u,seen,pc,z,l,hit,rfl,own⟩ := T.cover he
  rcases head.body (s := T.seq) hit own with ⟨i,hi,b,rfl,act⟩|⟨_,_,h⟩
  · have ord := head.selected (T.seq.turn hi) (List.mem_of_getElem? act) own
    obtain ⟨r⟩ := Radix.Row.exists_of T hi ord
    exact ⟨(r.shared_position head act own seen he).2.1,i,⟨r⟩,
      fun r => (r.shared_position head act own seen he).2.2⟩
  · exact (flag_ne_smem (head.finish T.seq.finish (List.mem_of_getElem? h) own).symm).elim

theorem shared_before (he : H.X.ev e = .own t (t,n) k (.acc ⟨Lane.sharedWord t o,op⟩))
    (ho : o < 2080) :
    ∃ i, Nonempty (Radix.Row T i) ∧ ∀ r : Radix.Row T i,
      let x := Ev.acc ⟨Lane.sharedWord t o,op⟩
      Nonempty (r.SetupAt 348 e x) ∨
      (∃ d b pc, Nonempty (r.At d b pc e x)) ∨
      ∃ pc, Nonempty (r.MaskAt pc e x) := by
  obtain ⟨_,i,live,pos⟩ := T.shared_turn he
  refine ⟨i,live,fun r => ?_⟩
  rcases pos r with ⟨bad,_⟩|⟨_,ok⟩|ok
  · omega
  · exact .inl ok
  · exact .inr ok

end History.Trace

theorem History.shared_access (H : History S) {e : H.E} (hi : ¬H.X.IsInit e)
    (hm : H.X.IsMemOp e) (hl : H.X.In e l) (hs : H.X.space l = .shared) :
    ∃ t i k op, H.X.ev e = .own t (t,i) k (.acc ⟨Reset.flag t,op⟩) ∨
      ∃ o, H.X.ev e = .own t (t,i) k (.acc ⟨Lane.sharedWord t o,op⟩) ∧ o%4 = 0 := by
  obtain ⟨t,i,k,⟨ls,op⟩,he,win,_⟩ := H.scalar hi hm hl (by rw [hs]; decide)
  refine ⟨t,i,k,op,?_⟩
  change Window t ls at win
  cases win with
  | flag => exact .inl he
  | shared o =>
    obtain ⟨T⟩ := H.trace t
    exact .inr ⟨o,he,(T.shared_turn he).1⟩
  | heap a p =>
    rw [In,fp_own he] at hl
    simp only [Ev.fp,List.map_map] at hl
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hl
    obtain ⟨_,c⟩ := H.call t.1
    simp only [Function.comp_apply,c.byte,H.heap_global] at hs
    cases hs
  | @param p j hp =>
    rw [In,fp_own he] at hl
    simp only [Ev.fp,List.map_map] at hl
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hl
    have bad : Space.param = .shared := (H.param_space hp t.1 b).symm.trans hs
    cases bad

end Lachesis.TopkMask
#print axioms Lachesis.TopkMask.History.Trace.flag_end
#print axioms Lachesis.TopkMask.History.Trace.shared_before
#print axioms Lachesis.TopkMask.History.shared_access
