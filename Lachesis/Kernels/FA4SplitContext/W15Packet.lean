import Kernels.FA4SplitContext.W15Clear

/-! # A four-word store through the event graph

A reader of a word can only use the matching component of this vector.
We keep the value and address together through the read-from proof.
-/

namespace Lachesis.FA4SplitContext.W15
open Front Exec
open Dispatch (Location)
variable {c : Call} {S : Launches} {p f a : Launched} {t u : S.Thread}
  {H : History c S p f a} {i j k s : Nat} {d d' : Packet} {l : Location}
  {w e : H.E} {ev : Ev Location} {a' : Access Location Empty .thread}

theorem Stored.same (h : Stored H t i d) (g : Stored H t i d') : d = d' := by
  have eq := Option.some.inj (h.1.symm.trans g.1)
  obtain ⟨_,_,_,_⟩ := d
  obtain ⟨_,_,_,_⟩ := d'
  simp [Packet.stores] at eq
  obtain ⟨rfl,rfl,rfl,rfl⟩ := eq
  rfl

theorem Stored.posted (h : Stored H t i d)
    (event : H.X.ev e = .own t (t,j) k ev) (lt : i < j) (hs : s < 4) :
    ∃ w, H.X.ev w = .own t (t,i) 0
      (.acc ⟨Tile.shared t.2.1.val (2384+4*s) 4,.write .weak (d.val s)⟩) := by
  refine H.earlier event (j:=s) (.inl lt) ?_
  rw [ownAt,h.1]
  interval_cases s <;> rfl

theorem Stored.wrote (h : Stored H t i d) (event : H.X.ev e = .own t (t,i) k (.acc a'))
    (hs : s < 4) (hl : l ∈ Tile.shared t.2.1.val (2384+4*s) 4) (hit : l ∈ a'.fp) :
    a' = ⟨Tile.shared t.2.1.val (2384+4*s) 4,.write .weak (d.val s)⟩ := by
  obtain ⟨_,_,eq,at_⟩ := H.own event
  cases eq
  rw [ownAt,h.1,Option.bind_some] at at_
  obtain ⟨st,hst,he⟩ := Option.bind_eq_some_iff.mp at_
  have mem := List.mem_flatten.mpr ⟨_,List.mem_of_getElem? hst,List.mem_of_getElem? he⟩
  simp [Packet.stores] at mem
  rcases mem with rfl|rfl|rfl|rfl
  all_goals have bounds := overlap hl hit
  · obtain rfl : s = 0 := by omega
    rfl
  · obtain rfl : s = 1 := by omega
    rfl
  · obtain rfl : s = 2 := by omega
    rfl
  obtain rfl : s = 3 := by omega
  rfl

end Lachesis.FA4SplitContext.W15

#print axioms Lachesis.FA4SplitContext.W15.Stored.wrote
