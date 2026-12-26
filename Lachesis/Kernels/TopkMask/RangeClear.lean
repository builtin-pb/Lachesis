import Kernels.TopkMask.RangeBin
import Kernels.TopkMask.RadixUnits
import Kernels.TopkMask.LaneOne

/-! # One erasure per lane at each rotation

The copied row's clear is the last action. In a radix turn, its
digit and segment fix the unique clear site. Both arguments are
independent of which decomposition witnesses the event. -/

namespace Lachesis.TopkMask
open Front
set_option Elab.async false
variable {S : Launches} {H : History S} {t : S.Thread} {T : H.Trace t} {e f : H.E}
    {x y : Ev (Option Nat × Loc)} {d i b pc phase : Nat}

namespace Radix.Row.At
variable {r r' : Radix.Row T i}

private theorem cleared (a : Radix.Access t i phase d b pc x) (hb : b = 2) (hp : pc = 452) :
    t.2.1.val%3 = 0 ∧ t.2.2.val < 256 ∧
      x = .acc ⟨stateWord t (Scan.offset t ((4*i+d+1)%3)),.write .weak 0⟩ := by
  cases a
  case clear c lane => exact ⟨c,lane,rfl⟩
  case key => omega
  case unit => omega
  all_goals omega

private theorem reindex (a : r.At d 2 452 e x) (r' : Radix.Row T i) :
    Nonempty (r'.At d 2 452 e x) := by
  obtain ⟨_,hu,rfl⟩ := cleared a.access rfl rfl
  rcases History.Trace.digit_position r' (r.work a.hd a.hb a.hit)
      a.own a.seen a.event with ⟨⟨g⟩⟩|⟨d',b',⟨g⟩⟩
  · have ne : Scan.offset t ((4*i+d+1)%3) ≠ 3080 := by unfold Scan.offset; omega
    have := (g.auxiliary ne).2.1
    cases this
  · obtain ⟨hd,hb⟩ := a.time_unique g
    subst d' b'
    exact ⟨g⟩

theorem clear_same (a : r.At d 2 452 e x) (g : r'.At d 2 452 f y) : e = f := by
  obtain ⟨c,hu,_⟩ := cleared a.access rfl rfl
  obtain ⟨g⟩ := g.reindex r
  have get := (r.data d).clear_get i (T.seq.atRow i).phase d c hu
  have shape := ((r.data d).writer_unique a.hit get a.hb (by decide)).2
  exact a.single g ((r.data d).writer_unique a.hit g.hit a.hb (by decide)).1
    (e := .acc ⟨stateWord t (Scan.offset t ((4*i+d+1)%3)),.write .weak 0⟩)
    (by rw [shape]; rfl)

end Radix.Row.At

namespace Copy.Row.HandoffAt
variable {r r' : Copy.Row T i}

theorem last (a : r.HandoffAt 194 e x) :
    r.first.length+a.j+1 = (T.seq.atRow i).actions.length ∧ a.k = 0 ∧
      a.z = Action.writes .weak [stateWord t (4*t.2.2.val + 1024*((4*i+4)%3))] [0] := by
  obtain ⟨v,u,w,b,c,eq⟩ := r.handoff
  let pre := Signal.actions t 174 181 (3*((T.seq.atRow i).phase+1)) v u w ++
    Bar.item t Site.copyWait (T.seq.atRow i).meets b ++
      Bar.item t Site.copyClear ((T.seq.atRow i).meets+1) c
  have no : (194,a.z) ∉ pre := by
    unfold pre Signal.actions
    split <;> simp [Bar.item,Site.copyWait,Site.copyClear]
  have hs : r.last = pre ++ Copy.erased t i := eq
  have hit := a.hit
  rw [hs] at hit
  have le : pre.length ≤ a.j := by
    by_contra! h
    rw [List.getElem?_append_left h] at hit
    exact no (List.mem_of_getElem? hit)
  rw [List.getElem?_append_right le] at hit
  unfold Copy.erased at hit
  split at hit
  · rename_i ok
    have hj := (List.getElem?_eq_some_iff.mp hit).1
    rw [List.length_singleton] at hj
    have size : a.j = pre.length := by omega
    rw [size,Nat.sub_self,List.getElem?_cons_zero] at hit
    have hz := (Prod.mk.inj (Option.some.inj hit)).2.symm
    have own := a.own
    rw [hz] at own
    refine ⟨?_,(VectorPass.one_stage own).1,hz⟩
    rw [r.eq,hs,Copy.erased,ite_eq_left ok,List.length_append,List.length_append,
      List.length_singleton,size,Nat.add_assoc]
    rfl
  · simp at hit

theorem clear_same (a : r.HandoffAt 194 e x) (g : r'.HandoffAt 194 f y) : e = f := by
  obtain ⟨ha,ka,shape⟩ := a.last
  obtain ⟨hg,kg,_⟩ := g.last
  have eq : r.index a.j = r'.index g.j := by unfold index; omega
  have he := a.event
  have hf := g.event
  rw [ka] at he
  rw [kg,←eq] at hf
  exact H.one_event (T.get a.seen (r.last_get a.hit))
    (v := .acc ⟨stateWord t (4*t.2.2.val + 1024*((4*i+4)%3)),.write .weak 0⟩)
    (by rw [shape]; rfl) he hf

end Copy.Row.HandoffAt
end Lachesis.TopkMask
#print axioms Lachesis.TopkMask.Radix.Row.At.clear_same
#print axioms Lachesis.TopkMask.Copy.Row.HandoffAt.clear_same
