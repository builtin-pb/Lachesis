import Kernels.FA4Backward.Main.LoadExcludeCopy
import Kernels.FA4Backward.Main.ReduceTensor
import Kernels.FA4Backward.Main.ReduceBulk

/-! # Excluding handle traffic at tensor and reduction instructions

No swizzle or floating-point evaluation is needed. Read the access
sets directly from the selected words of each record, including the
unit actions and the failure case of each warp agreement. -/

namespace Lachesis.Backward.Main.Handle
open Front Setup Script
open AllReduce (readVec writeVec)

set_option maxHeartbeats 800000
set_option maxRecDepth 8192

variable {S : Launches} {D : Setup S} {t : S.Thread} {pc a p k : Nat}
    {w : Bool} {bid : BarId}

theorem bar_outside (h : bid ≠ 5) : Outside t (.barrier t pc bid k w) := by
  have no : ¬Protected ((S.prog.env t).bar bid) := by
    rw [bar_slot]
    rintro ⟨d,hd|hd|hd⟩
    · obtain ⟨j,_,eq⟩ := mem_sharedBytes.mp hd
      simp [FA4Causal.sm_eq] at eq
    · simp [Alloc.hand] at hd
    · simp [gate,h] at hd
  rintro m r ⟨⟨u,rfl⟩,_⟩
  refine sync_avoid ?_
  cases w <;> simp [counted,barEvs,Ev.fp] <;>
    exact fun _ _ eq => by rw [eq]; exact no

theorem fixed_outside {r : Record} (h : Avoid r) : Outside t (Main.fixed r) := by
  rintro m q ⟨rfl,_⟩
  exact h

theorem tcWait_outside : Outside t (.tcWait t pc w) := by
  rintro m r ⟨⟨u,rfl⟩,_⟩
  exact sync_avoid (by simp [Ev.fp])

theorem warpBarrier_outside : Outside t (.warpBarrier t pc) := by
  rintro m r ⟨⟨u,rfl⟩,_⟩
  exact sync_avoid (by simp)

theorem cell_outside {s : Option Nat} {c i j : Nat} : ¬Protected (s,.cell c i j) := by
  rintro ⟨d,hd|hd|hd⟩
  · obtain ⟨k,_,eq⟩ := mem_sharedBytes.mp hd
    simp [FA4Causal.sm_eq] at eq
  · simp [Alloc.hand] at hd
  · simp [gate] at hd

theorem cells_outside {n : Nat} : ∀ l ∈ Reduce.cells t a n, ¬Protected l := by
  intro l hl
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hl
  exact cell_outside

theorem fence_outside {f : Fence} : Outside t (Main.fixed ⟨[[.fence f]],[]⟩) :=
  fixed_outside (by simp [Avoid,Ev.fp])

theorem commit_outside : Outside t (Main.fixed Reduce.commit) :=
  fixed_outside (by simp [Avoid,Reduce.commit,Ev.fp])

theorem wait_outside : Outside t (Main.fixed (Reduce.wait k)) :=
  fixed_outside (by simp [Avoid,Reduce.wait,Ev.fp])

theorem exit_outside : Outside t (Main.fixed exitRecord) :=
  fixed_outside (by simp [Avoid,exitRecord,Ev.fp])

private theorem issue_avoid {m : Nat} {u : Told} {op : AsyncOp}
    {xs : List (Lachesis.Access Place Nat .unit)}
    (h : ∀ z ∈ xs, ∀ l ∈ z.fp, ¬Protected l) :
    Avoid (Reduce.issue t m pc a u op xs) := by
  constructor
  · intro st hs
    rcases List.mem_cons.mp hs with rfl|hs
    · simp [Ev.fp]
    have empty : Avoid (sync t m pc (Reduce.address t a) false u []
        (ArgOk (Reduce.address t a) u.ins)) := sync_avoid (by simp)
    exact empty.1 st hs
  intro st hs
  obtain rfl := List.mem_singleton.mp hs
  exact h

theorem tcLoad_outside : Outside t (.tcLoad t pc a) := by
  rintro m r ⟨⟨u,rfl⟩,_⟩
  unfold Reduce.tcRead
  refine issue_avoid ?_
  intro z hz
  obtain ⟨⟨l,j⟩,hj,rfl⟩ := List.mem_map.mp hz
  intro y hy
  obtain rfl := List.mem_singleton.mp hy
  exact cells_outside (t:=t) (a:=a) (n:=32) _ (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hj))

theorem tcStore_outside : Outside t (.tcStore t pc a) := by
  rintro m r ⟨⟨u,ws,rfl⟩,_⟩
  unfold Reduce.tcWrite
  refine issue_avoid ?_
  intro z hz
  obtain ⟨⟨l,j⟩,hj,rfl⟩ := List.mem_map.mp hz
  intro y hy
  obtain rfl := List.mem_singleton.mp hy
  exact cells_outside (t:=t) (a:=a) (n:=16) _ (List.of_mem_zip hj).1

theorem store4_outside (hp : 292 ≤ p) : Outside t (.store4 t p) := by
  rintro m r ⟨⟨ws,rfl⟩,_⟩
  refine ⟨?_,by simp [Reduce.spill,writeVec]⟩
  intro st hs
  obtain rfl := List.mem_singleton.mp hs
  intro e he
  obtain ⟨⟨fp,v⟩,hv,rfl⟩ := List.mem_map.mp he
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp (List.of_mem_zip hv).1
  exact shared_outside (.inr (by omega))

theorem cpReduce_outside (hp : 292 ≤ p) : Outside t (.cpReduce D t p a k) := by
  rintro m r ⟨⟨u,rfl⟩,_⟩
  refine ⟨by simp [Reduce.bulk,Bulk.record,Ev.fp],?_⟩
  intro st hs
  obtain rfl := List.mem_singleton.mp hs
  intro z hz
  rcases List.mem_cons.mp hz with rfl|hz
  · exact shared_outside (.inr hp)
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hz
  intro l hl
  exact localBytes_outside (D:=D) (t:=t) (addr:=a) (n:=4*k) l
    (List.mem_of_mem_drop (List.mem_of_mem_take hl))

/-- The statistics are vectors of either four FP32 words or two packed
pairs. Only the individual element footprints matter here. -/
theorem readVec_outside {locs : List (List Place)} {sem : Strength Rd}
    (sep : ∀ fp ∈ locs, ∀ l ∈ fp, ¬Protected l) :
    Outside t (.localStep fun r => ∃ u, r = readVec locs sem u) := by
  rintro m r ⟨⟨u,rfl⟩,_⟩
  refine ⟨?_,by simp [readVec]⟩
  intro st hs
  obtain rfl := List.mem_singleton.mp hs
  intro e he
  obtain ⟨⟨fp,j⟩,hj,rfl⟩ := List.mem_map.mp he
  exact sep fp (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hj))

end Lachesis.Backward.Main.Handle
#print axioms Lachesis.Backward.Main.Handle.tcLoad_outside
#print axioms Lachesis.Backward.Main.Handle.cpReduce_outside
#print axioms Lachesis.Backward.Main.Handle.readVec_outside
