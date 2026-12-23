import Proofs.Snapshot.Fp8Gemm.Sound
import Proofs.Snapshot.Fp8Gemm.Result.Loaded
import Proofs.Snapshot.Fp8Gemm.Result.Target
import Proofs.Snapshot.Fp8Gemm.Result.Arithmetic
import Proofs.Snapshot.Fp8Gemm.Result.Shared

/-! # The epilogue threads of a CTA keep step

The threads of one CTA have the same tile in the same visit, since they read the same replies. -/
namespace Lachesis.Gemm.Result
open Front Project Flow Reader Output Named

set_option maxRecDepth 64000

variable {ℓ : KLaunch} {a b c : Nat} {E : Type} {h : Host ℓ program a b c}
  {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {v : View h runs G} {win : Nat → Nat → Fin 32} (F : Cells.Full v win) {t t' : Thread ℓ} {i j k p n : Nat} {z : Nat × Nat}
include F

/-- The line a region is entered from, in the same visit, where the launch decides some branches. -/
theorem entered_by {d : Client} {c : Chart} {p q z : Nat} {ns ks : List Nat} (follow : (v.run t).Follows c) (at_ : Cells.Event v t q i k)
    (role : View.assigned t d) (ok : (Region.span p z ns ks).check c program.body = true) (lt : p ≤ q) (hz : q ≤ z)
    (low : (Reader.sites d).header < p) : ∃ j < k, ((v.run t).st j).pc ∈ ns ∧ Cells.Event v t ((v.run t).st j).pc i j ∧
      (∀ m, j < m → m ≤ k → p ≤ ((v.run t).st m).pc ∧ ((v.run t).st m).pc ≤ z) ∧ ∀ r ∈ ks, ((v.run t).st k).regs r = ((v.run t).st (j+1)).regs r := by
  obtain ⟨j,before,en,_,all,keep⟩ := follow.entered (by rw [v.start]; rfl) (F.real t) ok at_.live
    (by simp only [Region.span,at_.line]; simp; omega)
  have inside : ∀ m, j < m → m ≤ k → p ≤ ((v.run t).st m).pc ∧ ((v.run t).st m).pc ≤ z := fun m a b => by
    simpa [Region.span] using all m a b
  refine ⟨j,before,by simpa [Region.span] using en,⟨⟨at_.visit.bound,?_,before.trans at_.visit.hi⟩,before.trans at_.live,rfl⟩,inside,keep⟩
  by_contra! early
  have := (inside _ early at_.visit.lo).1
  rw [(v.header t role at_.visit.bound (at_.visit.lo.trans at_.live.le)).1] at this
  omega

/-- What the launch decides of the column scales. -/
theorem follows_vec (t : Thread ℓ) : (v.run t).Follows (visits (vec ℓ)) := by
  exact ⟨fun k lt g q b site on _ => known v F.real (fun t => v.shown F.total t 20) lt site on,fun k lt => ((Full.out F).turned lt).1⟩

end Lachesis.Gemm.Result
