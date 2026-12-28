import Kernels.FA4Backward.Main.LoadReadBody

/-! # The two reads of shared bytes in the compute warps -/

namespace Lachesis.Backward.Main.Load
open Front Setup Exec
open FA4Causal (sm sm_eq)

set_option maxHeartbeats 520000
set_option maxRecDepth 13000

variable {S : Launches} {D : Setup S} {H : History S} {t u : S.Thread}
  {pos : S.Thread → Nat → Nat} {m i j k n h c p : Nat} {z : Feed} {b : Bool}
  {x y q f : H.E} {a : Tile.Plane} {v : Val} {r : Record}

open AllReduce (readVec)

theorem reduce_read {d l : Nat} {w : Told}
    (hr : (H.runs t)[n]? = some (Reduce.bulk D t l d k w))
    (here : AtIssue H t n x) (hit : H.X.In x (some 1,sm c p)) :
    ∃ o, H.X.ev o = .own t (t,n) 0 (.issue .bulkGroup) ∧
      H.X.ev x = .unit o ⟨sharedBytes (block t) l (4*k),.read .weak (.feed .src) (w.unit 0 0)⟩ := by
  rcases here.raw hr with ⟨s,m,y,hb,own⟩|⟨o,u,m,y,b,op,hb,own,hy,ev,_,map⟩
  · cases s <;> cases m <;> simp [Reduce.bulk,Bulk.record] at hb
    subst y
    rw [In,fp_own own] at hit
    cases hit
  obtain rfl : u = 0 := by
    cases u
    · rfl
    simp [Reduce.bulk,Bulk.record] at hb
  obtain rfl : y = .issue .bulkGroup := (Option.some.inj hb).symm
  simp only [Reduce.bulk,Bulk.record,List.getElem?_cons_zero,Option.bind_some] at hy
  rcases List.mem_cons.mp (List.mem_of_getElem? hy) with rfl|rest
  · cases op <;> simp [Op.mapR] at map
    obtain ⟨rfl,rfl,rfl⟩ := map
    exact ⟨o,own,ev⟩
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp rest
  rw [In,fp_unit ev] at hit
  have cell : (some 1,sm c p) ∈ Bulk.word (D.localBytes t d (4*k)) j := unmap hit
  exact (linear_source (List.mem_of_mem_drop (List.mem_of_mem_take cell))).elim

theorem stats_read {g : Nat}
    (form : shape t (Compute.Stats.action t b g k) m r)
    (hr : (H.runs t)[n]? = some r) (here : AtIssue H t n x) :
    ∃ ls ∈ Compute.Stats.elements t b g k, ∃ v,
      H.X.ev x = .own t (t,n) 0 (.acc ⟨ls,.read .weak .ret v⟩) := by
  obtain ⟨u,rfl⟩ := form.1
  obtain ⟨s,l,e,hb,own⟩ := here.direct hr rfl
  cases s with
  | succ s => simp [readVec] at hb
  | zero =>
    simp only [readVec,List.getElem?_cons_zero,Option.bind_some] at hb
    obtain ⟨⟨fp,j⟩,hj,rfl⟩ := List.mem_map.mp (List.mem_of_getElem? hb)
    exact ⟨fp,List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hj),_,own⟩

end Lachesis.Backward.Main.Load
#print axioms Lachesis.Backward.Main.Load.reduce_read
