import Kernels.FA4SplitContext.StreamVerified
import Kernels.FA4SplitContext.InputReads
import Kernels.FA4SplitContext.InputUnit
import Kernels.FA4SplitContext.InputMaps
import Kernels.FA4SplitContext.InputUnique
import Kernels.FA4SplitContext.CombineSafety

/-! # Cross-launch conflicts and the tensor-map proxy

The scheduler's footprint excludes the whole map workspace. Among
the forward events at scheduler addresses, only the scheduler warp
can write, and every other access is an ordinary input load. -/
namespace Lachesis.FA4SplitContext.Verification
open Front Exec
open Dispatch (Location)
variable {c : Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t u : S.Thread} {w r d e : H.E} {l : Location} {x j : Nat}
variable (V : Verification H)
include V
open Tile

private theorem first_second (ht : t.1.val=0) (hu : u.1.val=1)
    (who : H.X.thOf w=some t) (other : H.X.thOf d=some u)
    (mem : H.X.IsMemOp d) (hit : H.X.In w l) (there : H.X.In d l) :
    H.X.Plain d ∧ H.X.proxy d≠.tensormap := by
  have sp := H.overlap_global (by omega : t.1.val≠u.1.val) who other hit there
  by_cases warp : u.2.2.val/32=15
  · exact W15.heap V.F V.D V.G hu warp (V.all u) other there sp
  obtain ⟨buf,hbuf,j,hj,loc⟩ := Prepare.heap V.F ht who hit sp
  have allowed : buf ∈ [Buffer.cuQ,.cuK,.counter,.blocks,.counts] := by simp at hbuf ⊢;tauto
  have rd : H.X.Reads d := by
    rcases mem with rd|wd
    · exact rd
    obtain ⟨m,h,rfl⟩ := loc
    rcases forwardWrite V.F (V.R u hu) hu other wd there with
      ⟨tid,_⟩|⟨⟨_,hk,at_⟩,_⟩|⟨y,hy,_,hk,at_⟩
    · omega
    · obtain rfl := (AtByte.same H.contract hj hk (show AtByte f.ℓ (c.base buf+j) _ from ⟨m,h,rfl⟩) at_).1
      simp at allowed
    have eq := (AtByte.same H.contract hj hk (show AtByte f.ℓ (c.base buf+j) _ from ⟨m,h,rfl⟩) at_).1
    subst y
    simp at hy
    rcases hy with rfl|rfl <;> simp at allowed
  cases ev : H.X.ev d with
  | init => simp [thOf,ev] at other
  | unit =>
    rcases Input.unit V.F V.D V.G V.R V.U hu ev other rd there sp with
      ⟨y,hy,_,hk,at_⟩|⟨_,hk,at_⟩
    · have eq := (loc.same H.contract hj hk at_).1
      subst y
      simp at hy
      rcases hy with rfl|rfl|rfl <;> simp at allowed
    obtain rfl := (loc.same H.contract hj hk at_).1
    simp at allowed
  | own v q k a =>
    obtain rfl : v=u := by simpa [thOf,ev] using other
    obtain ⟨i,_,rfl,_⟩ := H.own ev
    obtain ⟨y,rfl⟩ : ∃ y, a=.acc y := by cases a <;> simp [Exec.Reads,acc?,ev] at rd ⊢
    have hw : v.2.2.val/32<15 := by have := (Tile.limits H hu).2;omega
    have src := Input.thread V.F V.D V.G V.R V.C V.K hu hw ev
      (by simpa [Exec.Reads,acc?,ev] using rd)
    cases src with
    | control obj home =>
      obtain ⟨_,hl,rfl⟩ := loc
      obtain ⟨_,_,_,_,rfl⟩ := KLaunch.allocLoc_heap hl
      rw [In,fp_own ev] at there
      obtain ⟨⟨κ,z⟩,mem,eq⟩ := List.mem_map.mp there
      cases z <;> first | exact (home _ mem _ _ rfl).elim | cases eq
    | _ => exact ⟨by simp [Plain,tcgen05,issueOf,ev],by simp [proxy,ev]⟩

theorem across (lt : t.1.val<u.1.val)
    (who : H.X.thOf w=some t) (other : H.X.thOf d=some u)
    (mem : H.X.IsMemOp d) (hit : H.X.In w l) (there : H.X.In d l) :
    H.X.Cause w d := by
  apply H.stream_access lt who other mem
  all_goals
    have sp := H.overlap_global lt.ne who other hit there
    have pair : H.X.Plain d ∧ H.X.proxy d≠.tensormap := by
      rcases H.three u with hu|hu|hu
      · omega
      · exact V.first_second (by omega) hu who other mem hit there
      exact Combine.heap V.F V.supply V.U hu (V.all u) other there sp
    first | exact pair.1 | exact pair.2

end Lachesis.FA4SplitContext.Verification
#print axioms Lachesis.FA4SplitContext.Verification.across
