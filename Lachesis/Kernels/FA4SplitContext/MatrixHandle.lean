import Kernels.FA4SplitContext.MatrixGrant

/-! # The only handle that W12 can publish

Every address in the leader's grant must locate a cell. At width 512
this forces the address, interpreted as a 32-bit word, to be zero. -/
namespace Lachesis.FA4SplitContext.Tile.Matrix
open Front Flow Prepare
open Dispatch (Location)

variable {S : Launches} {t : S.Thread} {cs : List Location} {a : Nat}

theorem full_span (h : (S.prog.env t).span a 128 512 = some cs) : a%2^32 = 0 := by
  rw [Launches.env_own,Rename.span] at h
  obtain ⟨ls,ok,_⟩ := Option.map_eq_some_iff.mp h
  rw [Launches.late] at ok
  split at ok <;> exact FA4Causal.span_zero
    (k:=S.launches[t.1].ℓ) (d:=S.launches[t.1].d) (t:=t.2) ok

set_option maxRecDepth 8192 in
theorem handle {m : Nat} {r : StepOut Location} {fp : List Location} {v : Nat}
    (shape : (collective (S.prog.env t) 1362 (Nat.pair 512 1336)
      (grant (S.prog.env t) t.2.1.val)).shape m r)
    (write : Ev.acc ⟨fp,.write .weak v⟩ ∈ r.own.flatten) :
    (S.prog.env t).leads ∧ fp = shared t.2.1.val 312 4 ∧ v%2^32 = 0 := by
  obtain ⟨s,u,p,rest,_,_,step,rfl|⟨rfl,_⟩⟩ := shape
  swap
  · simp [StepOut.fail,meetEv] at write
  unfold grant at step
  by_cases leader : (S.prog.env t).leads = true
  · rw [if_pos leader] at step
    obtain ⟨_,_,go⟩ := Option.bind_eq_some_iff.mp step
    obtain ⟨_,span,events⟩ := Option.bind_eq_some_iff.mp go
    cases events
    simp [syncEvs,meetEv,leader] at write
    exact ⟨leader,write.1,write.2.symm ▸ full_span span⟩
  · rw [if_neg leader] at step
    cases step
    simp [syncEvs,meetEv,leader] at write

end Lachesis.FA4SplitContext.Tile.Matrix
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.handle
