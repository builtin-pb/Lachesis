import Proofs.Snapshot.Fp8Gemm.Iterations.Load
import Proofs.Snapshot.Fp8Gemm.Cells.Events
import Proofs.Snapshot.Fp8Gemm.Moves.Fills

/-! # The place along `K` that a copy of the loader reads

Fill `i·count + κ` is fill `κ` of visit `i`, and its copies start at place `128·κ`: the first loop's counter holds that
place, the second's holds `κ`. -/
namespace Lachesis.Gemm.Result.Load
open Front Project Flow Reader Iterations Iterations.Load

variable {ℓ : KLaunch} {a b c : Nat} {E : Type} {h : Host ℓ program a b c}
  {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {v : View h runs G} {t : Thread ℓ} {win : Nat → Nat → Fin 32} {i k κ : Nat}
local notation "X" => v.run t
local notation "L" => List.length (runs t)

section
set_option maxRecDepth 64000
set_option maxHeartbeats 8000000
theorem columns_kept : intact 439 485 [369] program.body ∧ intact 495 539 [367] program.body ∧
    program.body[518]? = some (none,.alu (.shl 32) 428 [.reg 367,.imm 7]) := ⟨by by_reduction,by by_reduction,by by_reduction⟩
theorem shifted : (Region.span 519 538 [518] [428]).check Cells.anywhere program.body = true := by by_reduction
end

/-- The first coordinate of a copy, by the loop it is in. -/
def column : Part → Nat | .first => 369 | .rest => 428

/-- **The visit and the first coordinate of fill `i·count + κ`'s copies.** -/
theorem place (real : ∀ t, (v.run t).Sound) (w : Worker v win t) {e : Traffic.Input}
    (at_ : w.At (fun p => p.copy (ℓ.clusters.rank t.1) e) (i*Iterations.count ℓ+κ) k) (small : κ < Iterations.count ℓ) (lt : k < L) :
    v.Within t i k ∧ ∃ p : Part, ((X).st k).pc = p.copy (ℓ.clusters.rank t.1) e ∧ ((X).st k).regs (column p) = some (128*κ) := by
  have le : v.entry t ≤ L := (v.lower t 0).trans ((w.track.row _ (Nat.zero_le _) at_.1).1.trans (at_.2.choose_spec.2.lo.trans lt.le))
  obtain ⟨i',inside,κ',small',eq,-,-,p,s,im,in',pc,-,⟨one,two⟩,-⟩ := locate w le at_ fun p =>
    ⟨le_trans (by cases p <;> decide) (p.copy_within _ e).1.le,((p.copy_within _ e).2).le⟩
  obtain ⟨rfl,rfl⟩ := split (h := h) small small' eq
  have open_ := im.start (in'.1.trans lt.le)
  rw [p.lo] at open_
  refine ⟨inside,p,pc,?_⟩
  have pcs (m : Nat) (lo : s.first ≤ m) (hi : m ≤ k) : ((X).st m).pc ≤ p.copy (ℓ.clusters.rank t.1) e :=
    (im.mono lo hi in'.2 lt.le).trans_eq pc
  cases p with
  | first =>
    have top : Part.copy .first (ℓ.clusters.rank t.1) e < 485 := (Part.first.copy_range _ e).2.trans_lt (by decide)
    exact ((intact.carry (x := X) columns_kept.1 (fun _ => open_.ge) (fun m lo hi _ => (pcs m lo hi.le).trans_lt top) in'.1 lt.le).2
      369 (by decide)).trans (one open_)
  | rest =>
    have top : 518 < Part.copy .rest (ℓ.clusters.rank t.1) e ∧ Part.copy .rest (ℓ.clusters.rank t.1) e < 539 :=
      ⟨lt_of_lt_of_le (by decide) (Part.rest.copy_range _ e).1,(Part.rest.copy_range _ e).2.trans_lt (by decide)⟩
    obtain ⟨m,ml,pm,_,all,same⟩ := (Cells.follows (v := v) t).entered (by rw [v.start]; rfl) (real t) shifted lt
      (by simp only [Region.span,pc]; simp; omega)
    replace pm : ((X).st m).pc = 518 := by simpa [Region.span] using pm
    have after : s.first ≤ m := by
      by_contra! early
      have := all _ early in'.1
      rw [open_] at this; revert this; decide
    have counted : ((X).st m).regs 367 = some κ := ((intact.carry (x := X) columns_kept.2.1 (fun _ => open_.ge)
      (fun m' lo hi _ => (pcs m' lo (by omega)).trans_lt top.2) after (by omega)).2 367 (by decide)).trans (two open_)
    have post := ((X).step (List.getElem?_eq_getElem (show m < L by omega))).alu (on := true) (vs := [κ,7]) (by rw [pm]; exact columns_kept.2.2)
      ((real t).clean _ (by omega)) rfl (by simp [TState.val,counted])
    simp only [ite_true] at post
    change ((X).st k).regs 428 = _
    rw [same 428 (by simp [Region.span]),post]
    have big := (bounds h).2.2.2
    have : AluOp.apply (.shl 32) [κ,7] = 128*κ := by
      simp only [AluOp.apply]
      rw [show Nat.min (7%2^32) 32 = 7 from rfl,Nat.shiftLeft_eq]
      omega
    simpa [TState.adv,TState.set] using this

end Lachesis.Gemm.Result.Load
