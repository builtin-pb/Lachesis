import Kernels.SpeculativeTree.ChunkMembership
import Kernels.AllReduce.SharedCells

/-! # Only warp stores and the leader's loads touch CTA bytes -/
namespace Lachesis.SpeculativeTree.Chunk
open Front Warp
open AllReduce (sharedBytes sharedVec)
variable {S : Launches} {x : Batch} {t : S.Thread}
    {r : Record} {d : Trace} {i j k : Nat}
    {a : Access Location Empty .thread}

def LocalByte (a : Access Location Empty .thread) : Prop :=
  ∃ κ c s b, (some κ,Loc.byte s (some (c,none)) b) ∈ a.fp

def Touch (r : Record) : Prop :=
  ∃ st ∈ r.own, ∃ a : Access Location Empty .thread, .acc a ∈ st ∧ LocalByte a

private theorem heap {op z m} {v : Tensor} :
    ¬LocalByte ⟨arrayBytes (S:=S) S.launches[t.1].ℓ x t v z m,op⟩ := by
  rintro ⟨_,_,_,_,h⟩
  obtain ⟨j,_,he⟩ := List.mem_map.mp h
  have loc := (Prod.mk.inj he).2
  unfold arrayLoc at loc
  cases h : S.launches[t.1].ℓ.allocLoc 1 (x.ptr v + (z+j)) with
  | some l =>
    obtain ⟨_,_,_,_,_,e⟩ := allocLoc_byte h
    rw [h,e] at loc
    cases loc
  | none => rw [h] at loc; cases loc

private theorem metadata_local {p q} (h : Touch (metaRead (S:=S) x t p q)) : False := by
  obtain ⟨st,hs,a,ha,hit⟩ := h
  cases List.mem_singleton.mp hs
  cases List.mem_singleton.mp ha
  exact heap hit

private theorem four {p q v} (h : Touch (fourRead (S:=S) x t v p q)) : False := by
  obtain ⟨st,hs,a,ha,hit⟩ := h
  cases List.mem_singleton.mp hs
  obtain ⟨⟨fp,j⟩,hp,eq⟩ := List.mem_map.mp ha
  obtain rfl := Ev.acc.inj eq
  have loc := List.mk_mem_zipIdx_iff_getElem?.mp hp
  rw [List.getElem?_map] at loc
  obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp loc
  exact heap hit

private theorem sync {m} : ¬Touch (d.meetRecord (S:=S) t m) := by
  unfold Trace.meetRecord
  split
  · simp [Touch,Dispatch.barrier,Dispatch.rendezvous,barEvs,LocalByte,Dispatch.History.bar,
      Dispatch.History.meet]
  · simp [Touch,Dispatch.ballot,Dispatch.rendezvous,LocalByte,Dispatch.History.meet]

private theorem head (h : (i,r) ∈ History.entryEvents t 0 8) : ¬Touch r := by
  rcases List.mem_append.mp h with h|h
  · split at h
    · cases h
    cases List.mem_singleton.mp h
    simp [Touch,startWait]
  obtain ⟨_,_,e⟩ := List.mem_map.mp h
  cases e
  simp [Touch,argumentRead,paramBytes,LocalByte]

private theorem active (h : (i,r) ∈ vectorEvents x t) : ¬Touch r := by
  simp only [vectorEvents] at h
  split at h
  · rcases List.mem_append.mp h with h|h
    · simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
      rcases h with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩
      · exact metadata_local
      · exact metadata_local
      · exact four
    split at h
    · cases h
    cases List.mem_singleton.mp h
    exact four
  · cases h

theorem touch (h : (i,r) ∈ d.events x t) (hit : Touch r) :
    (t.2.2.val%32 = 0 ∧ ∃ s < 3, i = storeAt x t s ∧
       r = stored (S:=S) t (d.subtotal s)) ∨
    (t.2.2.val = 0 ∧ ∃ s < 3, ∃ g < 9, i = readAt x t s g ∧
       r = fetched (S:=S) t g ((d.collect s).read g)) := by
  rcases Trace.mem_events.mp h with h|⟨_,rfl⟩|h|⟨_,_,_,rfl⟩|h|h|⟨_,_,_,_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩
  · exact (head h hit).elim
  · simp [Touch] at hit
  · exact (active h hit).elim
  · exact (sync hit).elim
  · exact .inl h
  · exact .inr h
  · obtain ⟨st,hs,a,ha,h⟩ := hit
    cases List.mem_singleton.mp hs
    cases List.mem_singleton.mp ha
    exact (heap h).elim
  · simp [Touch] at hit
  · simp [Touch] at hit

theorem stored_at {v}
    (hit : ((stored (S:=S) t v).own[k]?).bind (·[j]?) = some (.acc a)) :
    k = 0 ∧ j = 0 ∧
    a = ⟨smem t (t.2.2.val/32),.write .weak (v % 2^32)⟩ := by
  cases k <;> cases j <;> simp [stored,writeVec] at hit
  exact ⟨rfl,rfl,hit.symm⟩

theorem fetched_at {g u}
    (hit : ((fetched (S:=S) t g u).own[k]?).bind (·[j]?) = some (.acc a)) :
    k = 0 ∧ j < width g ∧
      a = ⟨smem t (firstWord g+j),.read .weak .ret (u.own j)⟩ := by
  cases k with
  | succ => simp [fetched,readVec] at hit
  | zero =>
    simp only [fetched,readVec,List.getElem?_cons_zero,Option.bind_some,List.getElem?_map] at hit
    obtain ⟨⟨fp,i⟩,hi,he⟩ := Option.map_eq_some_iff.mp hit
    obtain rfl := Ev.acc.inj he
    simp only [List.getElem?_zipIdx,sharedVec,List.getElem?_map,Option.map_map] at hi
    obtain ⟨b,hb,eq⟩ := Option.map_eq_some_iff.mp hi
    obtain ⟨hb',rfl⟩ := List.getElem?_eq_some_iff.mp hb
    simp only [Function.comp_apply,List.getElem_range,Nat.zero_add,Prod.mk.injEq] at eq
    obtain ⟨rfl,rfl⟩ := eq
    refine ⟨rfl, by simpa using hb',?_⟩
    unfold smem
    rw [show 32+4*firstWord g+j*4 = 32+4*(firstWord g+j) by omega]

end Lachesis.SpeculativeTree.Chunk
