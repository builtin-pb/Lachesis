import Proofs.Snapshot.Fp8Gemm.Iterations.LoadSites
import Proofs.Snapshot.Fp8Gemm.Iterations.MmaSites

/-! # Recognizing an issued instruction by its range and iteration -/
namespace Lachesis.Gemm.Iterations
open Front Project Flow Scheduler Reader

variable {ℓ : KLaunch} {a b c : Nat} {E : Type}
  {runs : Thread ℓ → List (StepOut Loc)}
  {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {t : Thread ℓ}
  {n k : Nat}

variable {h : Host ℓ program a b c} (v : View h runs G)
local notation "X" => v.run t
local notation "L" => List.length (runs t)
local notation "R" => ℓ.clusters.rank (Fin.val (Prod.fst t))

theorem route {d : Client} {out : StepOut Loc}
    (lo : (Reader.sites d).header ≤ ((X).st k).pc)
    (hi : ((X).st k).pc ≤ (Reader.sites d).branch)
    (row : (runs t)[k]? = some out) (ne : out ≠ ⟨[],[]⟩) :
    v.entry t ≤ k ∧ View.assigned t d := by
  obtain ⟨_,s⟩ := (v.log t).chose
  obtain ⟨start,left,right⟩ := s.range
    (lt_of_lt_of_le (by cases d <;> decide) lo)
    (lt_of_le_of_lt hi (by cases d <;> decide)) row ne
  refine ⟨start,?_⟩
  let z := job R (t.2.val / 32)
  change z.beginAt ≤ _ at left
  change _ ≤ z.finish at right
  change z = .work d
  revert left right
  cases z with
  | work c =>
    intro left right
    cases d <;> cases c <;> simp [Job.beginAt,Job.finish,Reader.sites] at left right lo hi ⊢ <;> omega
  | _ =>
    intro left right
    cases d <;> simp [Job.beginAt,Job.finish,Reader.sites] at left right lo hi ⊢ <;> omega

open Prologue Traffic
namespace Load
variable {v} {win : Nat → Nat → Fin 32} {p : Part} {s : Segment}
local notation "S" => Trace.st X k

noncomputable def Worker.span (w : Worker v win t) := w.numbered.choose

theorem Worker.track (w : Worker v win t) :
    Track v t (fun k => marked ((X).st k).pc) (pass v win t) w.span :=
  w.numbered.choose_spec

theorem Worker.visit (w : Worker v win t)
    (pos : v.entry t ≤ k) (live : k ≤ L) (pc : marked (S).pc) :
    ∃ n < ((v.book t).last+1)*count ℓ, (w.span n).contains k ∧
      ∃ p, Image v win t p n (w.span n).first (w.span n).last := by
  obtain ⟨n,bnd,atK⟩ := w.track.locate w.role pos live
    (show 410 ≤ (S).pc by unfold marked at pc; omega)
    (show (S).pc ≤ 643 by unfold marked at pc; omega) pc
  exact ⟨n,bnd,atK,(Segments.row w.track n (Nat.zero_le n) bnd).2.2.2⟩

theorem Image.range (im : Image v win t p n s.first s.last)
    (inside : s.contains k) (live : k ≤ L) : p.openAt ≤ (S).pc ∧ (S).pc ≤ p.closeAt := by
  have g := im.walk.bounds inside.1 inside.2 live
  rwa [p.lo,p.hi] at g

theorem Image.determines {p' : Part} (im : Image v win t p n s.first s.last)
    (im' : Image v win t p' n s.first s.last) (live : s.first ≤ L) : p = p' := by
  have same := (im.start live).symm.trans (im'.start live)
  rw [p.lo,p'.lo] at same
  cases p <;> cases p' <;> simp [Part.openAt] at *

end Load

end Lachesis.Gemm.Iterations
