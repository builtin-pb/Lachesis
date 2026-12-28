import Kernels.FA4Backward.Main.TrafficSection

/-! # Instructions with no shared payload footprint -/

namespace Lachesis.Backward.Main.Traffic
open Front Setup Exec Script
open FA4Causal (sm sm_eq)

set_option maxRecDepth 12000
set_option maxHeartbeats 1000000

variable {S : Launches} {D : Setup S} {t : S.Thread} {r : Record} {a : Nat}
  {H : History S} {e : H.E} {l : Place} {c p n i j k m x pc : Nat} {u : Told}
  {pos : S.Thread → Nat → Nat} {P : Place → Prop}

theorem withSync {ord test : Bool} {rest : List (List (Ev Place))}
    (h : ∀ st ∈ rest, ∀ e ∈ st, ∀ l ∈ e.fp, skip l) :
    Fits skip (sync t m pc x ord u rest test) := by
  unfold sync
  dsimp only
  split
  · refine ⟨?_,by simp⟩
    intro st hs
    rcases List.mem_append.mp hs with hs | hs
    · simp only [syncEvs,List.mem_cons,List.not_mem_nil,or_false] at hs
      rcases hs with rfl|rfl <;> simp [Ev.fp,meetEv] <;> exact fun a b e => by rw [e,shuffle_slot]; trivial
    exact h st hs
  simp [Fits,meetEv,Ev.fp]
  exact fun a b e => by rw [e,shuffle_slot]; trivial

theorem take (h : shape t (.alloc t) m r) : Fits skip r := by
  obtain ⟨⟨u,v,_,rfl⟩,_⟩ := h
  apply withSync
  unfold Alloc.grant
  dsimp only
  split_ifs <;> simp [Ev.fp,shuffle_slot,Alloc.word,Alloc.hand,skip,
    Alloc.mem_cells,mem_sharedBytes,FA4Causal.sm_eq] <;> grind

theorem give (h : shape t (.dealloc t) m r) : Fits skip r := by
  obtain ⟨⟨u,v,_,rfl⟩,_⟩ := h
  apply withSync
  unfold Alloc.free
  dsimp only
  split_ifs <;> simp [Ev.fp,Alloc.word,skip,Alloc.mem_cells]

theorem issue {op : AsyncOp} {xs : List (Lachesis.Access Place Nat .unit)}
    (h : ∀ z ∈ xs, ∀ l ∈ z.fp, skip l) :
    Fits skip (Reduce.issue t m pc a u op xs) := by
  constructor
  · intro st hs
    rcases List.mem_cons.mp hs with rfl|hs
    · simp [Ev.fp]
    have empty : Fits skip (sync t m pc (Reduce.address t a) false u []
        (ArgOk (Reduce.address t a) u.ins)) := withSync (by simp)
    exact empty.1 st hs
  intro st hs
  obtain rfl := List.mem_singleton.mp hs
  exact h

theorem cells {n} : ∀ l ∈ Reduce.cells t a n, skip l := by
  intro l hl
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hl
  trivial

theorem read : Fits skip (Reduce.tcRead t m pc a u) := by
  refine issue ?_
  intro z hz
  obtain ⟨⟨l,j⟩,hj,rfl⟩ := List.mem_map.mp hz
  intro y hy
  obtain rfl := List.mem_singleton.mp hy
  exact cells (t:=t) (a:=a) (n:=32) _ (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hj))

theorem write {ws} : Fits skip (Reduce.tcWrite t m pc a u ws) := by
  refine issue ?_
  intro z hz
  obtain ⟨⟨l,j⟩,hj,rfl⟩ := List.mem_map.mp hz
  intro y hy
  obtain rfl := List.mem_singleton.mp hy
  exact cells (t:=t) (a:=a) (n:=16) _ (List.of_mem_zip hj).1

end Lachesis.Backward.Main.Traffic
#print axioms Lachesis.Backward.Main.Traffic.take
