import Kernels.FA4Backward.Main.ReductionSource
import Kernels.FA4Backward.Main.LoadReadStoreIndex
import Kernels.FA4Backward.Main.LoadReadRaw
import Kernels.FA4Backward.Main.LoadReadBook
import Kernels.FA4Backward.Main.LoadReadPlace

/-! # The stores that overwrite K and V

The spill ordinal is relative to the end of the compute loop, after
the last shared operand consumer. Retain the four-byte event and
its precise address, not just membership in the epilogue. -/

namespace Lachesis.Backward.Main.Load
open Front Setup Exec

set_option maxHeartbeats 460000
set_option maxRecDepth 12288

variable {S : Launches} {D : Setup S} {H : History S} {t u : S.Thread}
  {pos : S.Thread → Nat → Nat} {m i j k n h : Nat} {z : Feed} {b : Bool} {x y q f : H.E}
  {a : Tile.Plane} {v : Val} {op : AsyncOp} {p : Nat → Nat}

open AllReduce (writeVec)
open FA4Causal (sm sm_eq)

def spillAt (D : Setup S) (t : S.Thread) (d : Grad) (s k : Nat) :=
  (statBook D t).baseAt (work D t) + (Final.atBurst D t d s+(k+2))

structure Spill (D : Setup S) (H : History S) (pos : S.Thread → Nat → Nat)
    (t : S.Thread) (d : Grad) (s k : Nat) (x : H.E) : Prop where
  active : Active D t
  role : 4 ≤ warp t ∧ warp t < 12
  grad : d ≠ .q
  strip : s < 2
  vector : k < 8
  event : ∃ r < 4, ∃ v,
    H.X.ev x = .own t (t,pos t (spillAt D t d s k)) 0
      (.acc ⟨sharedBytes (block t) (Final.offset t d k+r*4) 4,.write .weak v⟩)

theorem spill_of_store (ht : Active D t) (hw : 4 ≤ warp t ∧ warp t < 12)
    {p : Nat} {a : Record} (hit : (Final.program D t)[n]? = some (.store4 t p))
    (hr : (H.runs t)[pos t ((statBook D t).baseAt (work D t)+n)]? = some a)
    (form : shape t (.store4 t p) m a)
    (issued : AtIssue H t (pos t ((statBook D t).baseAt (work D t)+n)) x) :
    ∃ d s k, Spill D H pos t d s k x := by
  obtain ⟨d,s,k,hd,hs,hk,rfl,rfl⟩ := Final.store_location hit
  obtain ⟨u,rfl⟩ := form.1
  obtain ⟨r,j,e,he,own⟩ := issued.direct hr rfl
  rcases r with _|r
  · simp only [Reduce.spill,writeVec,List.getElem?_cons_zero,Option.bind_some] at he
    have mem := List.mem_of_getElem? he
    obtain ⟨⟨fp,v⟩,hv,rfl⟩ := List.mem_map.mp mem
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp (List.of_mem_zip hv).1
    exact ⟨d,s,k,ht,hw,hd,hs,hk,l,List.mem_range.mp hl,_,own⟩
  simp [Reduce.spill,writeVec] at he

theorem Spill.footprint {d : Grad} {s c p : Nat} (w : Spill D H pos t d s k x)
    (loc : H.X.In x (some 1,sm c p)) :
    block t = c ∧ Final.region d ≤ p ∧ p < Final.region d+32768 := by
  obtain ⟨r,hr,_,own⟩ := w.event
  rw [In,(fp_own own).trans (Reduction.shared_map S _ _ 4)] at loc
  obtain ⟨b,hb,eq⟩ := mem_sharedBytes.mp loc
  have hk := w.vector
  simp [sm_eq,Final.offset,Final.src,Final.group] at eq
  exact ⟨by omega,by omega,by omega⟩

theorem Spill.meet {d : Grad} {s c p : Nat} (w : Spill D H pos t d s k x)
    (loc : H.X.In x (some 1,sm c p)) (tile : Contains a j p) (hj : j < 2) :
    block t = c ∧ (a = .k ∧ d = .k ∨ a = .v ∧ d = .v) := by
  obtain ⟨same,l,r⟩ := w.footprint loc
  refine ⟨same,?_⟩
  cases d
  · exact (w.grad rfl).elim
  · exact .inl ⟨tile.key hj l r,rfl⟩
  exact .inr ⟨tile.value hj l r,rfl⟩

end Lachesis.Backward.Main.Load
#print axioms Lachesis.Backward.Main.Load.spill_of_store
