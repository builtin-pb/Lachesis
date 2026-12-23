import Proofs.Kit.StepFacts
import Proofs.Kit.Events
import Proofs.Kit.Faults
import Proofs.Kit.Ordinary

/-!
# Safety by local orders and a rank on blocked waits

For a data read, ruling out an old grant or an initial value only needs an intervening write, not the identity of the last writer. The same argument rules out reading an object through a data access. It works per location, including for a read whose footprint spans many writes.

Progress uses the admitted restriction of the execution in a proposed stall. A wait can require an event missing from a stopped thread's records. Such a thread must itself have a pending event, or have ended. Only the latter needs a full trace.
-/

namespace Lachesis

namespace Exec

variable {I : Ids} [I.One] {E : Type} {G : Exec I E}

/-- All candidate sources of every data byte are data, too late, or overwritten before the read. -/
def FedAt (G : Exec I E) (l : I.Loc) : Prop :=
  ∀ {r w}, G.Reads r → ¬G.IsInit r → G.obj r = false → G.In r l → G.Writes w → G.In w l →
    (∃ n, G.wv w = .num n) ∨ G.Cause r w ∨
      ∃ x, G.Writes x ∧ G.In x l ∧ G.co w x ∧ x ≠ r ∧ G.Cause x r

def Fed (G : Exec I E) : Prop := ∀ l, G.FedAt l

theorem Fed.source (hf : G.Fed) (h : G.Admitted) {r w : E} {l : I.Loc}
    (ho : G.obj r = false) (hn : ¬G.IsNc r) (hr : G.rf w l r) :
    ∃ n, G.wv w = .num n := by
  obtain ⟨hw, hr', hwl, hrl⟩ := h.wf.rf_wf w l r hr
  rcases hf l hr' hr'.not_init ho hrl hw hwl with hnum | hc | ⟨x, hx, hxl, hwx, hne, hc⟩
  · exact hnum
  · exact absurd hc (h.not_cause_rf hr hn)
  · exact (h.no_read_overwritten hr hn hx hxl (by rintro rfl; exact h.wf.co_irrefl _ hwx) hne hc hwx).elim

theorem Fed.value (hf : G.Fed) (h : G.Admitted) {r : E}
    (hr : G.Reads r) (ho : G.obj r = false) (hn : ¬G.IsNc r) :
    ∃ n, G.rv r = .num n := by
  apply (h.wf.rv_wf r hr).number
  intro w l hw
  obtain ⟨n, hh⟩ := hf.source h ho hn hw
  rw [hh]; rfl

end Exec

namespace Prog

variable {Th Cta Clu L R : Type} [DecidableEq Th] [DecidableEq Cta] [DecidableEq Clu] [DecidableEq L] [DecidableEq R]
  [Inhabited Cta] [Inhabited Clu] [Inhabited L] {P : Prog Th Cta Clu L R}

/-- A launch with no cancellation or non-coherent loads. Reduce a failure
with issued effects to one on ordinary runs, where the prefix proof gives
a next step. The rank can depend on the proposed stall's records. -/
theorem safe_of_waits (n : Nat)
    (hc : ∀ t, (P.env t).NoCancel)
    (ordinary : P.Undefined → P.OrdinaryFailure)
    (prefixes : ∀ runs, P.Runs runs → ∀ {E : Type} {G : Exec (ids Th Cta Clu L) E}, P.Executes runs G →
      G.Admitted →
        (∀ t, (runs t).length ≤ n ∧ ∀ s, Run (P.env t) (P.env t).start (runs t) s →
          Exited (P.env t) s ∨ ∃ r s', Valid (P.env t) s r s') ∧
        ¬G.Race ∧ (∀ e, ¬G.IsNc e) ∧ G.Fed ∧ ¬G.Invalid ∧ ¬G.UnwaitedPhase ∧
        (P.Complete runs → ¬G.OutsideLifetime ∧ ¬G.Leak))
    (waits : ∀ runs, P.Runs runs → ∀ {E : Type} {G : Exec (ids Th Cta Clu L) E}, P.Executes runs G →
      ∀ D, G.HangAt D → (∀ t, (∀ e, G.thOf e = some t → D e) →
        ∃ s, Run (P.env t) (P.env t).start (runs t) s ∧ Exited (P.env t) s) →
      ∃ rank : E → Nat, ∀ H : Exec _ {e // D e}, G.RestrictsTo D H → H.Admitted →
        ∀ b, G.WaitsAt D b → (∀ b', G.WaitsAt D b' → rank b ≤ rank b') → G.AnswersLast H b) :
    P.Safe := by
  classical
  refine ⟨?_, ⟨n, ?_⟩, ?_⟩
  · intro h
    obtain ⟨runs, hr, ⟨t, s, hs, hx, hv⟩, E, G, he, ha⟩ := ordinary h
    obtain ⟨r, s', step⟩ := ((prefixes runs hr he ha |>.1 t).2 s hs).resolve_left hx
    exact hv r s' step
  · intro runs hr E G he ha
    obtain ⟨ht, ho, hn, hf, hv, hw, hcomplete⟩ := prefixes runs hr he ha
    have ok : ¬G.Wrong := by
      rintro (h | ⟨r, hobj, w, l, hrf, hleft⟩ | h | h | ⟨i, _, hi, _⟩ | h)
      · exact ho h
      · obtain ⟨_, hd⟩ := hf.source ha hobj (hn r) hrf
        rw [hd] at hleft; cases hleft
      · exact hw h
      · exact hv h
      · exact hn i hi
      · exact he.noRetryCancel hc hr.1 h
    exact ⟨fun t => (ht t).1, ok, fun hdone bad => bad.elim ok (fun bad' => bad'.elim (hcomplete hdone).1 (hcomplete hdone).2)⟩
  · rintro ⟨runs, hsched, E, G, D, _, he, hang, hend⟩
    replace hang := hang.whole
    have hr := Prog.Runs.of_post hsched hend
    obtain ⟨rank, answer⟩ := waits runs hr he D hang fun t hdone => by
      obtain ⟨s, hrun, hx⟩ := hend t
      exact ⟨s, hrun, he.exited hc hr.1 (hx hdone)⟩
    exact Exec.no_hang_least rank answer hang

#print axioms safe_of_waits

end Prog

end Lachesis
