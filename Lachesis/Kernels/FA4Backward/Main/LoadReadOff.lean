import Kernels.FA4Backward.Main.Roles

/-! # Role actions outside a set of mbarrier offsets

Keep the offsets for the six instructions with mbarrier operands.
A named barrier, an allocator operation and a reduction have no
such operand. This classification concerns object accesses; it
does not assert that the data footprints are disjoint. -/

namespace Lachesis.Backward.Main
open Front Setup Script

variable {S : Launches}

inductive Off (ps : List Nat) (t : S.Thread) : Act → Prop where
  | exit : Off ps t (fixed exitRecord)
  | elect {pc} : Off ps t (Main.elect t pc)
  | broadcast {pc x} : Off ps t (.broadcast pc x)
  | fence {f} : Off ps t (fixed ⟨[[.fence f]],[]⟩)
  | bar {pc bid k w} : Off ps t (.barrier t pc bid k w)
  | poll {c p sc odd rd} (free : p ∉ ps) : Off ps t (.poll (sharedBytes c p 8) sc odd rd)
  | signal {c p sc wr tx} (free : p ∉ ps) :
      Off ps t (.signal (sharedBytes c p 8) sc wr tx)
  | report {p} (free : p ∉ ps) : Off ps t (.commitBoth t p)
  | tcWait {pc w} : Off ps t (.tcWait t pc w)
  | warpBarrier {pc} : Off ps t (.warpBarrier t pc)
  | tcLoad {pc a} : Off ps t (.tcLoad t pc a)
  | tcStore {pc a} : Off ps t (.tcStore t pc a)
  | store4 {p} : Off ps t (.store4 t p)
  | stats {dot g j} : Off ps t (Compute.Stats.action t dot g j)
  | peer (free : 344 ∉ ps) : Off ps t (Compute.copy t)
  | commit : Off ps t (fixed Reduce.commit)
  | wait {k} : Off ps t (fixed (Reduce.wait k))
  | mma {p : Product t} : Off ps t (.mma p)
  | tile {D : Setup S} {x : Tile} {p r} (free : r ∉ ps) : Off ps t (.tile D t x p r)
  | bulk {D : Setup S} {x : Buffer} {i p r} (free : r ∉ ps) :
      Off ps t (Load.bulk D t x i p r)
  | reduce {D : Setup S} {p a k} : Off ps t (.cpReduce D t p a k)
  | alloc : Off ps t (.alloc t)
  | handle : Off ps t .handle
  | relinquish : Off ps t (.relinquish t)
  | dealloc : Off ps t (.dealloc t)

namespace Off

variable {t : S.Thread} {D : Setup S} {ps : List Nat}
  {a : Act} {f g : List Act} {pc : Nat}

theorem append (hl : ∀ a ∈ f, Off ps t a) (hr : ∀ a ∈ g, Off ps t a) :
    ∀ a ∈ f++g, Off ps t a :=
  fun a ha => (List.mem_append.mp ha).elim (hl a) (hr a)

theorem cons (ha : Off ps t a) (hr : ∀ a ∈ g, Off ps t a) :
    ∀ b ∈ a::g, Off ps t b := by
  intro b hb
  rcases List.mem_cons.mp hb with rfl|hb
  · exact ha
  exact hr _ hb

theorem one (h : Off ps t a) : ∀ b ∈ [a], Off ps t b := by
  intro b hb
  obtain rfl := List.mem_singleton.mp hb
  exact h

theorem optional {q : Prop} [Decidable q] (h : ∀ a ∈ g, Off ps t a) :
    ∀ a ∈ gate q g, Off ps t a := by
  unfold gate
  split
  · exact h
  simp

theorem chosen (h : ∀ a ∈ g, Off ps t a) :
    ∀ a ∈ picked D t pc g, Off ps t a :=
  cons Off.elect (optional h)

end Off

def Load.offsets := [0,8,16,24,32,40,48,56,304,312,320]

end Lachesis.Backward.Main
#print axioms Lachesis.Backward.Main.Off.chosen
