import Kernels.SpeculativeTree.FinePhaseTrace
import Kernels.SpeculativeTree.FineProposals
import Kernels.SpeculativeTree.ChunkStorage
import Kernels.SpeculativeTree.ChunkRaw

/-! # Isolate writes to the index and the global output in one pass -/

namespace Lachesis.SpeculativeTree.Fine
open Front
open FinalShared (dynName scalarName planeName)
variable {S : Launches} {x : Batch} {t : S.Thread} {d : Trace} {c i j : Nat} {r : Record}

/-- A write intersecting any block's minimum. -/
def IndexWrite (r : Record) : Prop :=
  ∃ st ∈ r.own, ∃ a : Access Location Empty .thread, .acc a ∈ st ∧ a.op.writes ∧
    ∃ k b o, 2048 ≤ o ∧ o < 2052 ∧ (some k,.byte dynName (some (b,none)) o) ∈ a.fp

/-- A record that may report failure, reach global memory or write the index. -/
def Check (t : S.Thread) (r : Record) : Prop :=
  r.fails = false → Chunk.Raw.Local t r → IndexWrite r

namespace Check
open Chunk
variable {m pc v o : Nat} {u : Told} {name : String}

theorem touch (h : IndexWrite r) : Chunk.Touch r := by
  obtain ⟨st,hs,a,ha,_,k,b,o,_,_,hm⟩ := h
  exact ⟨st,hs,a,ha,_,_,_,_,hm⟩

theorem barrier (h : Check t (Dispatch.barrier (S:=S) t m pc u)) : False := by
  have h := touch (h rfl (by simp [Raw.Local,Dispatch.barrier,Dispatch.rendezvous,
    barEvs,Dispatch.History.meet,Dispatch.History.bar,Op.writes,Raw.internal,Vars.spaceOf]))
  simp [Chunk.Touch,Dispatch.barrier,Dispatch.rendezvous,barEvs,Chunk.LocalByte,
    Dispatch.History.bar,Dispatch.History.meet] at h

theorem ballot (h : Check t (Dispatch.ballot (S:=S) t m pc v u)) : False := by
  have h := touch (h rfl (by simp [Raw.Local,Dispatch.ballot,Dispatch.rendezvous,
    Dispatch.History.meet,Op.writes,Raw.internal,Vars.spaceOf]))
  simp [Chunk.Touch,Dispatch.ballot,Dispatch.rendezvous,Chunk.LocalByte,Dispatch.History.meet] at h

theorem shared (h : Check t (FinalShared.write (S:=S) t name o v)) :
    name = dynName ∧ 2048 < o+4 ∧ o < 2052 := by
  have h := h rfl (by simp [Raw.Local,Raw.internal,FinalShared.write,FinalShared.bytes,
    AllReduce.sharedBytes,Vars.spaceOf])
  obtain ⟨st,hs,a,ha,_,k,b,p,hl,hu,hm⟩ := h
  cases List.mem_singleton.mp hs
  cases List.mem_singleton.mp ha
  obtain ⟨l,h4,eq⟩ := List.mem_map.mp hm
  have := List.mem_range.mp h4
  simp only [Prod.mk.injEq,Option.some.injEq,Loc.byte.injEq] at eq
  exact ⟨eq.2.1,by omega,by omega⟩

theorem scalar {s : Nat} (h : Check t (FinalShared.write (S:=S) t (scalarName s) o v)) :
    False := by
  have he := h.shared.1
  match s with
  | 0 => exact (by decide +kernel : scalarName 0 ≠ dynName) he
  | 1 => exact (by decide +kernel : scalarName 1 ≠ dynName) he
  | _+2 => exact (by decide +kernel : scalarName 2 ≠ dynName) he

theorem plane {s : Nat} (h : Check t (FinalShared.write (S:=S) t (planeName s) o v)) :
    False := by
  have he := h.shared.1
  match s with
  | 0 => exact (by decide +kernel : planeName 0 ≠ dynName) he
  | 1 => exact (by decide +kernel : planeName 1 ≠ dynName) he
  | _+2 => exact (by decide +kernel : planeName 2 ≠ dynName) he

theorem read {ls y} (h : Check t (Dispatch.oneRead ls y)) : False := by
  have h := h rfl (by simp [Raw.Local,Dispatch.oneRead,Op.writes])
  obtain ⟨st,hs,a,ha,h,_⟩ := h
  cases List.mem_singleton.mp hs
  cases List.mem_singleton.mp ha
  contradiction

theorem vector {ls sem} (h : Check t (readVec ls sem u)) : False := by
  have h := h (Bool.eq_false_iff.mpr (by simp [StepOut.fails_iff,readVec])) (by
    intro a ha hw
    simp only [readVec,List.flatten_cons,List.flatten_nil,List.append_nil,List.mem_map] at ha
    obtain ⟨⟨_,_⟩,_,he⟩ := ha
    cases he; cases hw)
  obtain ⟨st,hs,a,ha,h,_⟩ := h
  cases List.mem_singleton.mp hs
  obtain ⟨⟨_,_⟩,_,eq⟩ := List.mem_map.mp ha
  cases eq
  contradiction

theorem arguments {κ : Fin S.launches.length} {n a : Nat}
    (hr : (i,r) ∈ argEvents (S:=S) κ a j n) (h : Check t r) : False := by
  obtain ⟨_,_,eq⟩ := List.mem_map.mp hr
  cases eq
  exact read h

theorem gather {f : Nat → Nat} (hr : (i,r) ∈ gatherEvents t f j) (h : Check t r) : False := by
  obtain ⟨_,_,eq⟩ := List.mem_map.mp hr
  cases eq
  exact vector h

theorem series {stride : Nat} {f d}
    (hr : (i,r) ∈ Fine.series t j m pc stride f d) (h : Check t r) : False := by
  obtain ⟨_,_,eq⟩ := List.mem_map.mp hr
  cases eq
  exact ballot h

theorem publish (hu : t.2.2.val < 1024)
    (hr : (i,r) ∈ publishWarp t j v) (h : Check t r) : False := by
  unfold publishWarp at hr
  split at hr
  · cases List.mem_singleton.mp hr
    have := h.shared
    omega
  cases hr

end Check
end Lachesis.SpeculativeTree.Fine
