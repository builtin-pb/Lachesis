import Kernels.FA4Backward.Main.InternalUnits
import Kernels.FA4Backward.Main.LoadRead

/-! # Only the loader reads the heap without issuing a reduction -/

namespace Lachesis.Backward.Main
open Front Setup Script
open AllReduce (readVec writeVec)

variable {S : Launches} {t : S.Thread} {D : Setup S} {r : Record} {m : Nat} {a : Act}
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000

def Loading (D : Setup S) (t : S.Thread) (r : Record) : Prop :=
  (∃ m p k, ∃ x : Tile, x.Valid D.c ∧ shape t (.tile D t x p k) m r) ∨
  (∃ m p k, ∃ x : Buffer, ∃ i < D.c.tiles, (x = .dot ∨ x = .log₂) ∧
    shape t (Load.bulk D t x i p k) m r)

theorem Basic.traffic (h : Active D t) (b : Basic D t a) (hs : shape t a m r) :
    Internal t r ∨ Loading D t r := by
  cases b with
  | tile v _ _ => exact .inr (.inl ⟨_,_,_,_,v,hs⟩)
  | bulk hx hi _ _ => exact .inr (.inr ⟨_,_,_,_,_,hi,hx,hs⟩)
  | bar => exact .inl (Internal.counted_bar hs)
  | broadcast =>
    obtain ⟨_,rfl⟩ := hs
    exact .inl Internal.shuffled
  | start | exit | fence | commit | wait =>
    obtain ⟨rfl,_⟩ := hs
    left
    simp [Internal,Entry.start,exitRecord,Reduce.commit,Reduce.wait,Ev.fp]
  | seed =>
    obtain ⟨rfl,_⟩ := hs
    left
    simp [Internal,Main.seed,Ev.fp]
    exact fun _ _ hl => Internal.shared _ hl
  | elect | warpBarrier | tcWait =>
    obtain ⟨⟨_,rfl⟩,_⟩ := hs
    exact .inl (Internal.synced (by simp [Ev.fp]))
  | send | recv =>
    obtain ⟨⟨_,rfl⟩,_⟩ := hs
    left
    apply Internal.synced
    simp [Main.send,Main.recv,Ev.fp,Cluster.round_word h,Cluster.word,internalLoc]
  | first =>
    obtain ⟨⟨_,rfl⟩,_⟩ := hs
    exact .inl (Internal.synced (by simp [regJoin,Ev.fp,internalLoc]))
  | signal | poll =>
    obtain ⟨⟨_,rfl⟩,_⟩ := hs
    left
    simp [Internal,signalRecord,pollRecord,Ev.fp]
    exact fun _ _ hl => Internal.shared _ hl
  | report =>
    obtain ⟨⟨_,rfl⟩,_⟩ := hs
    refine .inl ⟨by simp [reported,Ev.fp],?_⟩
    intro st ht
    simp only [reported,List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl
    all_goals
      intro z hz
      obtain rfl := List.mem_singleton.mp hz
      exact Internal.shared
  | tcLoad =>
    obtain ⟨⟨_,rfl⟩,_⟩ := hs
    exact .inl Internal.read
  | tcStore =>
    obtain ⟨⟨_,_,rfl⟩,_⟩ := hs
    exact .inl Internal.write
  | store4 =>
    obtain ⟨⟨_,rfl⟩,_⟩ := hs
    refine .inl ⟨?_,by simp [Reduce.spill,writeVec]⟩
    intro st ht
    obtain rfl := List.mem_singleton.mp ht
    intro e he
    obtain ⟨⟨fp,v⟩,hv,rfl⟩ := List.mem_map.mp he
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp (List.of_mem_zip hv).1
    exact ⟨by simp,Internal.shared⟩
  | stats =>
    obtain ⟨⟨_,rfl⟩,_⟩ := hs
    refine .inl ⟨?_,by simp [readVec]⟩
    intro st ht
    obtain rfl := List.mem_singleton.mp ht
    intro e he
    obtain ⟨⟨fp,j⟩,hj,rfl⟩ := List.mem_map.mp he
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hj))
    exact ⟨by simp,Internal.shared⟩
  | peer =>
    obtain ⟨⟨_,rfl⟩,_⟩ := hs
    exact .inl Internal.peer
  | dq | score =>
    obtain ⟨⟨_,_,rfl⟩,_⟩ := hs
    exact .inl (Internal.product (fun _ => Internal.sharedFp_mem) (fun _ => Internal.sharedFp_mem))
  | kv =>
    obtain ⟨⟨_,_,rfl⟩,_⟩ := hs
    exact .inl (Internal.product (fun _ => Internal.packed_mem) (fun _ => Internal.sharedFp_mem))

theorem Reduction.Other.traffic (h : Active D t) (b : Other D t a) (hs : shape t a m r) :
    Internal t r ∨ Loading D t r := by
  cases b with
  | basic v => exact v.traffic h hs
  | gate => exact .inl (Internal.counted_bar hs)
  | take => exact .inl (Internal.take hs)
  | stop => exact .inl (Internal.stop hs)
  | give => exact .inl (Internal.give hs)
  | load =>
    obtain ⟨_,rfl⟩ := hs
    left
    simp [Internal,handleRead,Ev.fp]
    exact fun _ _ hl => Internal.shared _ hl

end Lachesis.Backward.Main
#print axioms Lachesis.Backward.Main.Reduction.Other.traffic
