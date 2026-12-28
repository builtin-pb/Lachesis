import Kernels.FA4Backward.Main.Roles

/-! # Ordinary actions

Separate the control and data path from allocator accesses, barrier
five and global reductions. Keep the actual parameters of each primitive.
The same decomposition serves the handle census and heap ownership. -/

namespace Lachesis.Backward.Main
open Front Setup Script

variable {S : Launches} {D : Setup S} {t : S.Thread}

def Init.offsets := [0,8,16,24,32,40,48,56,64,72,80,88,96,104,112,120,
  144,152,296,304,312,320,328,336,344,352]

theorem Init.separated {p : Nat} (hp : p ∈ Init.offsets) : p+8 ≤ 288 ∨ 292 ≤ p := by
  simp [Init.offsets] at hp
  omega

inductive Basic (D : Setup S) (t : S.Thread) : Act → Prop where
  | start : Basic D t (fixed Entry.start)
  | exit : Basic D t (fixed exitRecord)
  | elect {pc} : Basic D t (Main.elect t pc)
  | broadcast {pc x} : Basic D t (.broadcast pc x)
  | fence {f} : Basic D t (fixed ⟨[[.fence f]],[]⟩)
  | seed {p c} (sep : p ∈ Init.offsets) : Basic D t (fixed (Main.seed t p c))
  | send {pc k o} : Basic D t (together t pc false (Main.send t k o))
  | recv {pc k} : Basic D t (together t pc false (Main.recv t k))
  | first : Basic D t (firstAction t)
  | bar {pc bid k w} (ne : bid ≠ 5) : Basic D t (.barrier t pc bid k w)
  | poll {c p sc odd rd} (sep : p ∈ Init.offsets) : Basic D t (.poll (sharedBytes c p 8) sc odd rd)
  | signal {c p sc wr tx} (sep : p ∈ Init.offsets) :
      Basic D t (.signal (sharedBytes c p 8) sc wr tx)
  | report {p} (sep : p ∈ Init.offsets) : Basic D t (.commitBoth t p)
  | tcWait {pc w} : Basic D t (.tcWait t pc w)
  | warpBarrier {pc} : Basic D t (.warpBarrier t pc)
  | tcLoad {pc a} : Basic D t (.tcLoad t pc a)
  | tcStore {pc a} : Basic D t (.tcStore t pc a)
  | store4 {p} (low : 1024 ≤ p) : Basic D t (.store4 t p)
  | stats {dot g j} : Basic D t (Compute.Stats.action t dot g j)
  | peer : Basic D t (Compute.copy t)
  | commit : Basic D t (fixed Reduce.commit)
  | wait {k} : Basic D t (fixed (Reduce.wait k))
  | score {a b d i} (ha : 1024 ≤ a) (hb : 1024 ≤ b) : Basic D t (.mma (.score t a b d i))
  | kv {a o i acc} (ho : 1024 ≤ o) : Basic D t (.mma (.kv t a o i acc))
  | dq {q i acc} : Basic D t (.mma (.dq t q i acc))
  | tile {a : Tile} {p r} (v : a.Valid D.c) (low : 1024 ≤ p)
      (sep : r ∈ Init.offsets) : Basic D t (.tile D t a p r)
  | bulk {x : Buffer} {i p r} (hx : x = .dot ∨ x = .log₂) (hi : i < D.c.tiles) (low : 1024 ≤ p) (sep : r ∈ Init.offsets) :
      Basic D t (Load.bulk D t x i p r)

variable {g f : List Act} {a : Act} {pc : Nat}

theorem append_basic (hl : ∀ a ∈ g, Basic D t a) (hr : ∀ a ∈ f, Basic D t a) :
    ∀ a ∈ g++f, Basic D t a := by
  intro a ha
  exact (List.mem_append.mp ha).elim (hl a) (hr a)

theorem cons_basic (hl : Basic D t a) (hr : ∀ b ∈ g, Basic D t b) :
    ∀ b ∈ a::g, Basic D t b := by
  intro b hb
  rcases List.mem_cons.mp hb with rfl|hb
  · exact hl
  exact hr b hb

theorem gate_basic {P : Prop} [Decidable P] (h : ∀ b ∈ g, Basic D t b) :
    ∀ b ∈ Main.gate P g, Basic D t b := by
  unfold Main.gate
  split
  · exact h
  simp

theorem picked_basic (h : ∀ a ∈ g, Basic D t a) :
    ∀ a ∈ picked D t pc g, Basic D t a :=
  cons_basic Basic.elect (gate_basic h)

theorem one_basic (h : Basic D t a) : ∀ b ∈ [a], Basic D t b := by
  intro b hb
  obtain rfl := List.mem_singleton.mp hb
  exact h

end Lachesis.Backward.Main
