import Kernels.TopkMask.Thread
import Kernels.TopkMask.Schedule
import Kernels.TopkMask.RadixPositions
import Kernels.TopkMask.RadixAccess

/-! # Positions of the four radix passes in a thread trace

All data come from the same ordinary turn. The index counts actions
of the complete script. Only a position before the cut is required to
have an instruction in the actual thread history. -/

namespace Lachesis.TopkMask.Radix
open Front
set_option Elab.async false

variable {S : Launches} {H : History S} {t : S.Thread} {T : H.Trace t}
  {i d b j pc : Nat} {z : Record} {e : H.E} {x : Ev (Option Nat × Loc)}

structure Row (T : H.Trace t) (i : Nat) where
  live : i < T.seq.count
  ordinary : (T.seq.atRow i).ordinary t
  o : Replies
  first : Actions
  last : Actions
  data : Nat → PassData
  setup : Setup.Start t (T.seq.atRow i).value (T.seq.atRow i).phase (T.seq.atRow i).meets first
  mask : Lane.Mask t (assigned t i) ((T.seq.atRow i).meets+104) last
  shape : (T.seq.atRow i).actions =
    Stage.script t (assigned t i) Script.finish (T.seq.atRow i).meets o ++ first ++
      (List.range 4).flatMap (fun d => (data d).actions t i (T.seq.atRow i).phase d
        ((T.seq.atRow i).meets+4+25*d)) ++ last

namespace Row

theorem exists_of (T : H.Trace t) (live : i < T.seq.count)
    (ordinary : (T.seq.atRow i).ordinary t) : Nonempty (Row T i) := by
  have good := T.seq.turn live
  rw [Turn.Correct,ite_eq_left ordinary] at good
  obtain ⟨o,first,passes,last,hfirst,hp,hl,eq⟩ := good
  unfold Pass at hp
  choose f hf using hp
  let data := fun d => if h : d < 4 then f d h else f 0 (by decide)
  refine ⟨⟨live,ordinary,o,first,last,data,hfirst,hl,?_⟩⟩
  rw [eq]
  congr 2
  apply List.flatMap_congr
  intro d hd
  have h := List.mem_range.mp hd
  rw [show data d = f d h from dite_eq_left h]
  exact hf d h

variable (r : Row T i)

def stage := Stage.script t (assigned t i) Script.finish (T.seq.atRow i).meets r.o

def passes (d : Nat) := (r.data d).actions t i (T.seq.atRow i).phase d
  ((T.seq.atRow i).meets+4+25*d)

def segment (d b : Nat) := (r.data d).segment t i (T.seq.atRow i).phase d b

def offset (d b j : Nat) :=
  r.stage.length + r.first.length + blockStart r.passes d +
    blockStart ((r.data d).block t i (T.seq.atRow i).phase d ((T.seq.atRow i).meets+4+25*d)) b + j

noncomputable def index (d b j : Nat) := T.seq.kPos i + 1 + r.offset d b j

theorem eq : (T.seq.atRow i).actions =
    r.stage ++ r.first ++ (List.range 4).flatMap r.passes ++ r.last := r.shape

theorem pass (_ : d < 4) :
    Pass t i (T.seq.atRow i).phase d ((T.seq.atRow i).meets+4+25*d) (r.passes d) :=
  ⟨r.data d,rfl⟩

theorem work (hd : d < 4) (hb : b < 25) (hit : (r.segment d b)[j]? = some (pc,z)) :
    (T.seq.atRow i).actions[r.offset d b j]? = some (pc,z) := by
  let blocks := (r.data d).block t i (T.seq.atRow i).phase d ((T.seq.atRow i).meets+4+25*d)
  let k := blockStart blocks b + j
  have digit : (r.passes d)[k]? = some (pc,z) :=
    ((r.data d).segment_get (m := (T.seq.atRow i).meets+4+25*d)
      hb (List.getElem?_eq_some_iff.mp hit).1).trans hit
  have all := (block_get r.passes hd (List.getElem?_eq_some_iff.mp digit).1).trans digit
  have pos : r.offset d b j = (r.stage ++ r.first).length + (blockStart r.passes d + k) := by
    simp only [offset,k,blocks,List.length_append,Nat.add_assoc]
  rw [r.eq,pos,List.append_assoc,List.getElem?_append_right (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left,List.getElem?_append_left (List.getElem?_eq_some_iff.mp all).1]
  exact all

theorem get (hd : d < 4) (hb : b < 25) (hit : (r.segment d b)[j]? = some (pc,z)) :
    T.seq.full[r.index d b j]? = some (pc,z) := by
  have h := r.work hd hb hit
  exact (T.seq.work_get r.live (List.getElem?_eq_some_iff.mp h).1).trans h

theorem position {n : Nat} (hit : (T.seq.atRow i).actions[n]? = some (pc,z)) :
    (∃ j, n = j ∧ r.stage[j]? = some (pc,z)) ∨
    (∃ j, n = r.stage.length + j ∧ r.first[j]? = some (pc,z)) ∨
    (∃ d < 4, ∃ b < 25, ∃ j, n = r.offset d b j ∧
      ((r.segment d b)[j]? = some (pc,z) ∨
        (j = (r.segment d b).length ∧ (pc,z) ∈ Bar.item t (barPC b)
          ((T.seq.atRow i).meets+4+25*d+b) ((r.data d).bar b)))) ∨
    (∃ j, n = r.stage.length + r.first.length + blockStart r.passes 4 + j ∧
      r.last[j]? = some (pc,z)) := by
  rw [r.eq,List.append_assoc,List.append_assoc] at hit
  by_cases stage : n < r.stage.length
  · exact .inl ⟨n,rfl,(List.getElem?_append_left stage).symm.trans hit⟩
  rw [List.getElem?_append_right (Nat.le_of_not_lt stage)] at hit
  right
  by_cases setup : n - r.stage.length < r.first.length
  · exact .inl ⟨n-r.stage.length,by omega,(List.getElem?_append_left setup).symm.trans hit⟩
  rw [List.getElem?_append_right (Nat.le_of_not_lt setup)] at hit
  right
  by_cases digit : n - r.stage.length - r.first.length < blockStart r.passes 4
  · rw [List.getElem?_append_left digit] at hit
    obtain ⟨d,hd,k,hk,read⟩ := block_position r.passes hit
    obtain ⟨b,hb,j,hj,event⟩ := (r.data d).position
      (m := (T.seq.atRow i).meets+4+25*d) (i := i) (phase := (T.seq.atRow i).phase) (d := d) read
    exact .inl ⟨d,hd,b,hb,j,by unfold offset; omega,event.imp_left And.right⟩
  · rw [List.getElem?_append_right (Nat.le_of_not_lt digit)] at hit
    exact .inr ⟨n-r.stage.length-r.first.length-blockStart r.passes 4,by omega,hit⟩

structure At (r : Row T i) (d b pc : Nat) (e : H.E) (x : Ev (Option Nat × Loc)) where
  hd : d < 4
  hb : b < 25
  j : Nat
  k : Nat
  l : Nat
  z : Record
  hit : (r.segment d b)[j]? = some (pc,z)
  own : (z.own[k]?).bind (·[l]?) = some x
  seen : r.index d b j < T.path.count
  event : H.X.ev e = .own t (t,T.path.pos (r.index d b j)) k x

variable {r}

theorem At.access (a : r.At d b pc e x) : Access t i (T.seq.atRow i).phase d b pc x :=
  (r.data d).access (List.mem_of_getElem? a.hit) a.own a.hb

theorem At.complete (r : Row T i) (exec : S.prog.Executes H.runs H.X)
    (whole : T.path.count = T.seq.full.length) (hd : d < 4) (hb : b < 25)
    (hit : (r.segment d b)[j]? = some (pc,z)) {k l : Nat}
    (own : (z.own[k]?).bind (·[l]?) = some x) : ∃ e, Nonempty (r.At d b pc e x) := by
  have get := r.get hd hb hit
  have seen : r.index d b j < T.path.count := by
    rw [whole]
    exact (List.getElem?_eq_some_iff.mp get).1
  obtain ⟨e,he⟩ := exec.own_event (T.ownAt_of seen get own)
  exact ⟨e,⟨⟨hd,hb,j,k,l,z,hit,own,seen,he⟩⟩⟩

theorem At.prior {d' b' pc' : Nat} {y : Ev (Option Nat × Loc)}
    (a : r.At d' b' pc' e y) (hd : d < 4) (hb : b < 25)
    (hit : (r.segment d b)[j]? = some (pc,z)) {k l : Nat}
    (own : (z.own[k]?).bind (·[l]?) = some x)
    (before : r.index d b j < r.index d' b' a.j) :
    ∃ f, Nonempty (r.At d b pc f x) ∧ H.X.po f e := by
  obtain ⟨f,hf,po⟩ := T.prior a.seen a.event (.inl before) (r.get hd hb hit) own
  exact ⟨f,⟨⟨hd,hb,j,k,l,z,hit,own,before.trans a.seen,hf⟩⟩,po⟩

end Row
end Lachesis.TopkMask.Radix
#print axioms Lachesis.TopkMask.Radix.Row.get
#print axioms Lachesis.TopkMask.Radix.Row.At.access
