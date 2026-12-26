import Kernels.MegaMoe.Agree
import Kernels.MegaMoe.Halt

/-! # What is left of the claim, and how the rest gives it -/

namespace Lachesis.MegaMoe
open Front Flow Exec

variable {k : KLaunch} {d : KDecoded} {C : Call}

/-- **What is still open of the claim.** That no line of any thread fails is proved from its first part (`World.fine_all`). -/
structure Rest (k : KLaunch) (d : KDecoded) (C : Call) : Prop where
  /-- Whoever waits for the total of an expert's rows, whether for the pulls or to share out the tasks, reads how many rows the host gave it. -/
  told : ∀ W : World k d C, Totals W (rowsOf C (rows k))
  /-- A run ends. -/
  short : ∃ n, ∀ W : World k d C, (k.prog d).Executes W.runs W.H → ∀ t, (W.runs t).length ≤ n
  /-- No two threads use one place at once; a wait's memory is there; a phase is waited for before the next. -/
  right : ∀ W : World k d C, (k.prog d).Executes W.runs W.H → ¬W.H.Race ∧ W.H.Fed ∧ ¬W.H.Invalid ∧ ¬W.H.UnwaitedPhase
  /-- Every use lies in its block's life, and all columns are given back. -/
  closed : ∀ W : World k d C, (k.prog d).Executes W.runs W.H → (k.prog d).Complete W.runs → ¬W.H.OutsideLifetime ∧ ¬W.H.Leak
  no_hang : ¬(k.prog d).Hangs

theorem defined (h : Setup k d C) (R : Rest k d C) : ¬(k.prog d).Undefined := by
  intro hu
  obtain ⟨runs, issued, hi, -, -, E, G, he, ha, e, t, r, k', hf⟩ := hu.cut
  let W := World.of h hi he ha
  exact W.no_fail (R.told W) he hf

theorem safe (h : Setup k d C) (R : Rest k d C) : (k.prog d).Safe := by
  obtain ⟨n, hn⟩ := R.short
  refine Prog.safe_of (defined h R) ⟨n, fun runs hr E G he ha hf => ?_⟩ R.no_hang
  let W := World.of h (runs := runs) ⟨hr.later, hr.2⟩ he ha
  obtain ⟨h1, h2, h3, h4⟩ := R.right W he
  have h2 : G.Fed := h2
  have ok : ¬G.Wrong := by
    rintro (h' | ⟨r, hobj, w, l, hrf, hleft, -⟩ | h' | h' | h' | h')
    · exact h1 h'
    · obtain ⟨_, hd⟩ := h2.source ha hobj hrf
      rw [hd] at hleft; cases hleft
    · exact h4 h'
    · exact h3 h'
    · exact he.noRetryCancel h.noCancel hr.1 h'
    · exact hf h'
  exact ⟨hn W he, ok, fun hdone bad => bad.elim ok (fun bad' => bad'.elim (R.closed W he hdone).1 (R.closed W he hdone).2)⟩

/-- **The claim, from what is still open of it.** -/
theorem claim_of (R : ∀ {k d C}, Setup k d C → Rest k d C) : KernelClaim text fun k _ => ∃ C, Contract k C := by
  obtain ⟨d, hd, hs⟩ := sample_admits
  refine ⟨d, hd, (Decoded.of hd).unfused, ⟨sample, hs, _, sample_contract⟩, fun k ha ⟨C, hc⟩ => ?_⟩
  have h : Setup k d C := ⟨hc, ha, Decoded.of hd⟩
  exact ⟨safe h (R h), runs_of_safe (fun W => ⟨_, (R h).told W⟩) h hd (safe h (R h))⟩
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.claim_of
