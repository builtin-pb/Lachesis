import Kernels.TopkMask.RadixCrew
import Kernels.TopkMask.RadixSteps
import Kernels.TopkMask.RadixExact
import Kernels.TopkMask.RadixContribution
import Kernels.TopkMask.RadixConflict

/-! # The events that update a local histogram

A repeated instruction can add to the same bin multiple times.
It has a single event per visit, determined by its action position.
The visit number and lane recover that position. -/

namespace Lachesis.TopkMask.Radix
open Front
set_option Elab.async false

variable {S : Launches} {H : History S} {t : S.Thread} {P : H.Trace t}
  {i d b j u k pc q : Nat} {r : Row P i}
  {E F : H.E} {x y : Ev (Option Nat × Loc)} {v w : Val}

namespace Row.At

theorem single (h : r.At d b pc E x) (g : r.At d b q F y)
    (eq : h.j = g.j) {e : Ev (Option Nat × Loc)} (shape : h.z.own = [[e]]) : E = F := by
  have run := P.get h.seen (r.get h.hd h.hb h.hit)
  obtain ⟨name,inj,_,hn,_⟩ := H.graph
  have one {a k z} (he : H.X.ev a = .own t (t,P.path.pos (r.index d b h.j)) k z) :
      name a = .own t (P.path.pos (r.index d b h.j)) 0 0 := by
    obtain ⟨n,l,eq,label,own⟩ := Prog.own_name hn he
    obtain rfl : n = P.path.pos (r.index d b h.j) := congrArg Prod.snd eq.symm
    rw [ownAt,run,Option.bind_some,shape] at own
    obtain ⟨rfl,hl⟩ := VectorPass.one_stage own
    have : l < 1 := hl
    rwa [show l = 0 by omega] at label
  have hf := g.event
  rw [←eq] at hf
  exact inj ((one h.event).trans (one hf).symm)

theorem zero_same (h : r.At d 0 381 E x) (g : r.At d 0 381 F y) (hu : t.2.2.val < 256) :
    E = F := by
  have zero := (r.data d).zero_get i (P.seq.atRow i).phase d hu
  have shape := ((r.data d).writer_unique h.hit zero h.hb (by decide)).2
  exact h.single g ((r.data d).writer_unique h.hit g.hit h.hb (by decide)).1
    (e := .acc ⟨Lane.sharedWord t (4*t.2.2.val),.write .weak 0⟩) (by rw [shape]; rfl)

theorem unit_visit (h : r.At d 1 pc E
    (.acc ⟨Lane.sharedWord t (4*u),Access.unitOp v⟩)) :
    ∃ j < Lane.countVisits t,
      h.j = Local.readAt t d (r.data d).pivot (r.data d).keys j + 1 ∧
      Local.test d (r.data d).pivot (loaded ((r.data d).keys j).read 0) = 0 ∧
      Local.digit d (loaded ((r.data d).keys j).read 0) = u ∧
      h.z.own = [[Ev.acc ⟨Lane.sharedWord t (4*u),Access.unitOp v⟩]] := by
  have hit := h.hit
  rw [Row.segment,PassData.segment] at hit
  obtain ⟨j,hj,⟨_,_,read⟩|⟨pos,_,test,add⟩⟩ := Local.position hit
  · have mem := Lane.mem_flat h.own
    rw [read] at mem
    have eq : Ev.acc ⟨Lane.sharedWord t (4*u),Access.unitOp v⟩ = .acc ⟨Lane.keyWord t j,
        .read .weak .ret (((r.data d).keys j).read.1.own 0)⟩ := List.mem_singleton.mp mem
    cases (Lachesis.Access.mk.inj (Ev.acc.inj eq)).2
  · have mem := Lane.mem_flat h.own
    rw [add] at mem
    have same : Ev.acc ⟨Lane.sharedWord t (4*u),Access.unitOp v⟩ = .acc ⟨Lane.sharedWord t
        (4*Local.digit d (loaded ((r.data d).keys j).read 0)),
        Access.unitOp ((r.data d).keys j).old⟩ := List.mem_singleton.mp mem
    have loc := Access.word_inj (Lachesis.Access.mk.inj (Ev.acc.inj same)).1
    exact ⟨j,hj,pos,test,by omega,by rw [add,same]; rfl⟩

end Row.At

namespace Crew
variable {T : ∀ t, H.Trace t} {κ : Fin S.launches.length} {c : Nat}
  {A : Crew T κ c i}

def Adds (A : Crew T κ c i) (d u : Nat) (E : H.E) :=
  ∃ j < 1024, ∃ pc v, Nonempty ((A.body j).At d 1 pc E
    (.acc ⟨Lane.sharedWord (A.thread j) (4*u),Access.unitOp v⟩))

theorem finite_adds (A : Crew T κ c i) (d u : Nat) : {E | A.Adds d u E}.Finite := by
  refine H.graph.finite_own ?_
  rintro E ⟨j,_,pc,v,⟨h⟩⟩
  exact ⟨_,_,_,_,h.event⟩

noncomputable def adds (A : Crew T κ c i) (d u : Nat) := (A.finite_adds d u).toFinset

theorem mem_adds : E ∈ A.adds d u ↔ A.Adds d u E := Set.Finite.mem_toFinset _

structure Visit (A : Crew T κ c i) (d u : Nat) (E : H.E) (j k : Nat) : Prop where
  lane : j < 1024
  index : k < Lane.countVisits (A.thread j)
  active : Local.test d (A.cells d j).pivot (loaded ((A.cells d j).keys k).read 0) = 0
  slot : Local.digit d (loaded ((A.cells d j).keys k).read 0) = u
  step : ∃ pc v, ∃ h : (A.body j).At d 1 pc E
      (.acc ⟨Lane.sharedWord (A.thread j) (4*u),Access.unitOp v⟩),
      h.j = Local.readAt (A.thread j) d (A.cells d j).pivot (A.cells d j).keys k + 1

theorem visit (h : E ∈ A.adds d u) : ∃ j k, A.Visit d u E j k := by
  obtain ⟨j,hj,pc,v,⟨event⟩⟩ := mem_adds.mp h
  obtain ⟨k,hk,pos,test,slot,_⟩ := event.unit_visit
  exact ⟨j,k,hj,hk,test,slot,pc,v,event,pos⟩

theorem Visit.unique (h : A.Visit d u E j k) (g : A.Visit d u F j k) : E = F := by
  obtain ⟨_,_,e,pe⟩ := h.step
  obtain ⟨_,_,f,pf⟩ := g.step
  obtain ⟨_,_,_,_,_,shape⟩ := e.unit_visit
  exact e.single f (pe.trans pf.symm) shape

end Crew
end Lachesis.TopkMask.Radix
#print axioms Lachesis.TopkMask.Radix.Crew.Visit.unique
