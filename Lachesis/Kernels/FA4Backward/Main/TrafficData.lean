import Kernels.FA4Backward.Main.Traffic

/-! # The six kinds of data transfer

Classify control-only instructions once. The shared data census
can then discard cell-only instructions, the cell census those
that only move shared or global bytes. -/

namespace Lachesis.Backward.Main.Traffic
open Front Setup Exec Script
open FA4Causal (sm sm_eq)

set_option maxRecDepth 12000
set_option maxHeartbeats 1000000

variable {S : Launches} {D : Setup S} {t : S.Thread} {r : Record} {a : Act}
  {H : History S} {e : H.E} {l : Place} {c p n i j k m x pc : Nat} {u : Told}
  {pos : S.Thread → Nat → Nat} {P : Place → Prop}

open AllReduce (readVec writeVec)

theorem small (hp : p ∈ Init.offsets) : ∀ l ∈ sharedBytes c p 8, aux l := by
  intro l hl
  obtain ⟨_,_,rfl⟩ := mem_sharedBytes.mp hl
  have := (Port.low hp).2
  simp only [sm_eq,aux]
  omega

inductive Data (D : Setup S) (t : S.Thread) : Act → Prop where
  | mma {z : Product t} : Data D t (.mma z)
  | tcLoad {pc b : Nat} : Data D t (.tcLoad t pc b)
  | tcStore {pc b : Nat} : Data D t (.tcStore t pc b)
  | store4 {p : Nat} : Data D t (.store4 t p)
  | stats {dot} {g j : Nat} : Data D t (Compute.Stats.action t dot g j)
  | peer : Data D t (Compute.copy t)
  | tile {x : Tile} {p q : Nat} (v : x.Valid D.c) : Data D t (.tile D t x p q)
  | bulk {b} {i p q : Nat} : Data D t (Load.bulk D t b i p q)

theorem bar {bid w} (hs : shape t (.barrier t pc bid k w) m r) : Fits aux r := by
  obtain ⟨⟨u,rfl⟩,_⟩ := hs
  apply synced
  cases w <;> simp [counted,barEvs,Ev.fp,bar_slot,aux]

theorem basic (act : Active D t) (b : Basic D t a) (hs : shape t a m r) :
    Fits aux r ∨ Data D t a := by
  cases b with
  | tile v => exact .inr (.tile v)
  | bulk => exact .inr .bulk
  | tcLoad => exact .inr .tcLoad
  | tcStore => exact .inr .tcStore
  | store4 => exact .inr .store4
  | stats => exact .inr .stats
  | peer => exact .inr .peer
  | score | kv | dq => exact .inr .mma
  | bar => exact .inl (bar hs)
  | broadcast =>
    obtain ⟨_,rfl⟩ := hs
    exact .inl shuffled
  | start | exit | fence | commit | wait =>
    obtain ⟨rfl,_⟩ := hs
    left
    simp [Fits,Entry.start,exitRecord,Reduce.commit,Reduce.wait,Ev.fp]
  | seed hp =>
    obtain ⟨rfl,_⟩ := hs
    left
    simp [Fits,Main.seed,Ev.fp]
    exact fun _ _ hl => small hp _ hl
  | elect | warpBarrier | tcWait =>
    obtain ⟨⟨_,rfl⟩,_⟩ := hs
    exact .inl (synced (by simp [Ev.fp]))
  | send | recv =>
    obtain ⟨⟨_,rfl⟩,_⟩ := hs
    left
    apply synced
    simp [Main.send,Main.recv,Ev.fp,Cluster.round_word act,Cluster.word,aux]
  | first =>
    obtain ⟨⟨_,rfl⟩,_⟩ := hs
    exact .inl (synced (by simp [regJoin,Ev.fp,aux]))
  | signal sep | poll sep =>
    obtain ⟨⟨_,rfl⟩,_⟩ := hs
    left
    simp [Fits,signalRecord,pollRecord,Ev.fp]
    exact fun _ _ hl => small sep _ hl
  | report sep =>
    obtain ⟨⟨_,rfl⟩,_⟩ := hs
    refine .inl ⟨by simp [reported,Ev.fp],?_⟩
    intro st ht
    simp only [reported,List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl
    all_goals
      intro z hz
      obtain rfl := List.mem_singleton.mp hz
      exact small sep

theorem release (h : shape t (.relinquish t) m r) : Fits aux r := by
  obtain ⟨⟨u,v,_,rfl⟩,_⟩ := h
  apply synced
  unfold Alloc.giveUp
  dsimp only
  split_ifs <;> simp [Ev.fp,Alloc.word,aux]

theorem handle (h : shape t .handle m r) : Fits aux r := by
  obtain ⟨v,rfl⟩ := h
  refine ⟨?_,by simp [handleRead]⟩
  intro s hs y hy l hl
  obtain rfl := List.mem_singleton.mp hs
  obtain rfl := List.mem_singleton.mp hy
  obtain ⟨_,_,rfl⟩ := mem_sharedBytes.mp hl
  simp only [sm_eq,aux]
  omega

end Lachesis.Backward.Main.Traffic
#print axioms Lachesis.Backward.Main.Traffic.basic
