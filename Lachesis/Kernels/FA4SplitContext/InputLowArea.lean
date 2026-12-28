import Kernels.FA4SplitContext.InputLowCheck
import Kernels.FA4SplitContext.InputLowHandle
import Kernels.FA4SplitContext.InputMailbox

/-! # An access below the statistics but outside the barriers -/
namespace Lachesis.FA4SplitContext.Tile.Input.Bottom
open Front Flow Exec
open Corr.Fix.Output (atByte)
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {w d : H.E} {x j : Nat}
  (F : Frame H) (D : W15.Domains H) (G : W15.Setup H)
  (R : ∀ t : S.Thread, t.1.val=1 → Corr.Receipt H t) (U : H.Units)
include F D G R U

theorem area (hi : j<316) (no : keep (1024+j) = false) (mem : H.X.IsMemOp d)
    (nd : ¬H.X.IsInit d) (hit : H.X.In d (atByte x j)) :
    Writer H x d ∨ ¬H.X.Writes d ∧
      ∃ w, H.X.Writes w ∧ ¬H.X.IsInit w ∧ H.X.In w (atByte x j) ∧ w≠d ∧ H.X.Cause w d := by
  have lone : (ids S.Thread (Nat × Nat) (Nat × Nat) Location S.host).Lone
      (some 1,.byte "__dynamic_shmem__0" (some (x,none)) j) := inferInstance
  cases ev : H.X.ev d with
  | init => exact (nd ⟨_,_,ev⟩).elim
  | unit z b =>
    have wr : H.X.Writes d := by
      by_contra bad
      have := high F D G R U ev hit bad
      omega
    obtain ⟨t,ht,who⟩ := from_shared ev hit
    obtain ⟨i,y,r,mark,hr,busy⟩ := Async.issued ev who
    obtain ⟨_,_,_,pc,kn,run,next⟩ := inspect F ht mark hr (fun q => busy q.1)
    obtain ⟨_,us,hu,a,ha,eq,yes⟩ := Async.raw ev mark hr
    rw [In,fp_unit ev,eq] at hit
    simp only [Writes,acc?,ev,Option.any_some,yes] at wr
    exact (((test H ht).route ht pc kn run next).unit us hu a ha wr _ (lone.mem.mp hit)
      x j no rfl).elim
  | own t q k y =>
    have ht := (Option.some.inj (H.owner ev hit)).symm
    obtain ⟨i,m,rfl,raw⟩ := H.own ev
    obtain ⟨r,hr,idx⟩ := Option.bind_eq_some_iff.mp raw
    obtain ⟨b,rfl⟩ : ∃ b, y = .acc b := by
      cases y <;> simp [Exec.IsMemOp,Exec.Reads,Writes,acc?,ev] at mem ⊢
    rw [In,fp_own ev] at hit
    have use : atByte x j ∈ b.fp := lone.mem.mp hit
    obtain ⟨st,hs,hj⟩ := Option.bind_eq_some_iff.mp idx
    have hs' := List.mem_of_getElem? hs
    have hj' := List.mem_of_getElem? hj
    have noisy : ¬Seed.Quiet r := by
      intro quiet
      rcases quiet.2 _ hs' _ hj' _ use with ⟨_,_,h⟩|⟨_,_,_,_,h⟩ <;> cases h
    obtain ⟨s,_,_,pc,kn,run,next⟩ := inspect F ht ev hr noisy
    have start : body s.pc := by rw [pc]; rfl
    have base := fixedAlong ht (fixedSeed pc kn) start run
    rcases ((test H ht).route ht pc kn run next).own with grant|load|apart
    · have asked := announced H ht base (Matrix.WordGuard.widthAlong ht pc run) grant next
      exact .inl (writer F ht ev hr idx use asked)
    · have ok := Corr.Fix.Overlay.onPath ht start (Visit.seed pc kn)
        (by rw [pc]; rfl) run (by rw [load]; decide)
      rw [load] at ok
      have warp : t.2.2.val/32=12 := Nat.beq_eq.mp ok
      exact .inr (followed F ht warp ev hr idx use (handle H ht base load next))
    exact (apart st hs' b hj' _ use x j no rfl).elim

theorem store (hi : j<316) (no : keep (1024+j) = false) (wr : H.X.Writes w)
    (nw : ¬H.X.IsInit w) (hit : H.X.In w (atByte x j)) : Writer H x w :=
  (area F D G R U hi no (.inr wr) nw hit).resolve_right fun h => h.1 wr

end Lachesis.FA4SplitContext.Tile.Input.Bottom
#print axioms Lachesis.FA4SplitContext.Tile.Input.Bottom.area
