import Kernels.MegaMoeEightGpus.OrderRun
import Proofs.Kit.Ordinary

/-! # What is left of the claim, and how the rest gives it -/

namespace Lachesis.MegaMoeEightGpus
open Front Exec

variable {S : Launches} {C : Calls}

/-- What the host gives, and what the front end reads. -/
def Hosts (C : Calls) (S : Launches) : Prop := ∃ ds, Contract C S ds ∧ S.Admits ds ∧ texts.mapM (decodeKernelText · (dependent := true)) = .ok ds

/-- **What the parts of the proof say of every run** of every program that the contract admits. -/
structure Rest (S : Launches) (C : Calls) : Prop where
  /-- No line of any thread fails. -/
  fine : ∀ X : Run S C, S.prog.Executes X.all X.H → ∀ {e t r k'}, X.H.ev e ≠ .own t r k' .fail
  /-- A run ends. -/
  short : ∃ n, ∀ X : Run S C, S.prog.Executes X.all X.H → ∀ t, (X.all t).length ≤ n
  /-- Every place is safe: of any two uses that conflict one comes before the other; what is read was written; a phase is waited for before the next. -/
  right : ∀ X : Run S C, S.prog.Executes X.all X.H → ¬X.H.Race ∧ X.H.Fed ∧ ¬X.H.Invalid ∧ ¬X.H.UnwaitedPhase
  /-- Every use lies in its block's life, and all columns are given back. -/
  closed : ∀ X : Run S C, S.prog.Executes X.all X.H → S.prog.Complete X.all → ¬X.H.OutsideLifetime ∧ ¬X.H.Leak
  no_hang : ¬S.prog.Hangs

theorem safe (h : Hosts C S) (R : Rest S C) : S.prog.Safe := by
  have defined : ¬S.prog.Undefined := by
    intro hu
    obtain ⟨runs, issued, hi, -, -, E, G, he, ha, e, t, r, k', hf⟩ := hu.cut
    exact R.fine (Run.of h hi he ha) he hf
  obtain ⟨n, hn⟩ := R.short
  refine Prog.safe_of defined ⟨n, fun runs hr E G he ha hf => ?_⟩ R.no_hang
  let X := Run.of (all := runs) h ⟨hr.later, hr.2⟩ he ha
  obtain ⟨h1, h2, h3, h4⟩ := R.right X he
  have h2 : G.Fed := h2
  have ok : ¬G.Wrong := by
    rintro (h' | ⟨r, hobj, w, l, hrf, hleft⟩ | h' | h' | h' | h')
    · exact h1 h'
    · obtain ⟨_, hd⟩ := h2.source ha hobj hrf
      rw [hd] at hleft; cases hleft.1
    · exact h4 h'
    · exact h3 h'
    · exact he.noRetryCancel X.no_cancel hr.1 h'
    · exact hf h'
  exact ⟨hn X he, ok, fun hdone bad => bad.elim ok (fun bad' => bad'.elim (R.closed X he hdone).1 (R.closed X he hdone).2)⟩

end Lachesis.MegaMoeEightGpus
