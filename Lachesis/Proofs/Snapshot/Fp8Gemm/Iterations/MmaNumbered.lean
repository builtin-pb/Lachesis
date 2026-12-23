import Proofs.Snapshot.Fp8Gemm.Iterations.Stack
import Proofs.Snapshot.Fp8Gemm.Iterations.MultiplyInputs

/-! # Absolute iteration numbers on the paired consumer -/
namespace Lachesis.Gemm.Iterations
open Front Project Flow Scheduler Reader

variable {ℓ : KLaunch} {a b c : Nat} {E : Type}
  {runs : Thread ℓ → List (StepOut Loc)}
  {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {t : Thread ℓ}
  {n i j k : Nat}

open Prologue
namespace Mma

variable {h : Host ℓ program a b c} {v : View h runs G}
local notation "X" => v.run t
local notation "R" => ℓ.clusters.rank (Fin.val (Prod.fst t))
local notation "Eₜ" => Prog.env (ℓ.prog program) t

variable {win : Nat → Nat → Fin 32}
local notation "W" => won win t

structure Worker (v : View h runs G) (win : Nat → Nat → Fin 32) (t : Thread ℓ) : Prop where
  elec : Warp.Elections ℓ program runs (won win)
  role : View.assigned t .mma
  seen : Present v t
  lead : ℓ.clusters.rank t.1 % 2 = 0
  clean : ∀ k < (runs t).length, ((v.run t).st k).pc ∈ ballots.map Ballot.pc →
    ((v.run t).st k).fault = false

theorem fixed (h : Host ℓ program a b c) (n : Nat) (pick : Bool) :
    Slice.Fixed Eₜ limits (args R t.2 n pick) := by
  unfold args argValues
  refine bounded (t:=t) h pick ?_
  intro d
  simp only [descA,descB,ready,Rotation.lap,Rotation.bit]
  split_ifs <;> omega

def pass (v : View h runs G) (win : Nat → Nat → Fin 32) (t : Thread ℓ)
    (m : Nat) (s : Segment) : Prop :=
  body.Image (v.run t) s.first s.last (args (ℓ.clusters.rank t.1) t.2 m (won win t))

variable (worker : Worker v win t)
include worker in
theorem project {q m : Nat} (lt : m < count ℓ) (entry : (X).reach i 895 (iter ℓ q m))
    (walk : (X).Passage i j 895 1002) :
    pass v win t (q*count ℓ+m) ⟨i,j⟩ := by
  have ok : body.check limits (Eₜ).code := checked
  refine Slice.Fragment.project (v.start t) (fixed h _ W) (config h) ok ?_ ?_ ?_
  · apply Slice.Fragment.beginAt _ (initial R t.2 (q*count ℓ+m) W)
    rw [lo]
    intro live
    obtain ⟨pc,g⟩ := entry live
    have last := g.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [ite_eq_left lt] at last
    refine ⟨pc,Has.append_iff.mpr ⟨descriptors (v:=v) live pc,?_⟩⟩
    exact ⟨g.2.2.2.2.2.2.2.2.2.2.2.2.1,g.2.2.2.2.2.2.2.2.1,last,trivial⟩
  · rw [lo,hi]
    exact walk
  intro k _ _ live post
  exact Ballot.supplied (by rw [threads h]) worker.elec (v.start t) verified fields rfl live
    (worker.clean k live) post

def marked (pc : Nat) : Prop := 895 ≤ pc ∧ pc ≤ 1002

theorem Worker.numbered (worker : Worker v win t) :
    ∃ f, Track v t (fun k => marked ((X).st k).pc) (pass v win t) f := by
  apply stack v worker.role final (fun _ h => h.2.trans_lt (by decide))
  intro m bound
  obtain ⟨z,p,path,_,w,_⟩ := visits v (current v worker.role worker.seen worker.lead bound)
  exact ⟨z,_,path,w.number _ (fun _ lt => project worker lt)⟩

end Mma

end Lachesis.Gemm.Iterations
