import Proofs.Kit.Realizable.Units
import Proofs.Kit.Ordinary

/-!
# Facts for admitting a prefix

An admitted prefix of a defined program supplies a step for each
live thread. The serial construction also needs the source of each
copy and the order of operand reads within an MMA issue.
-/

namespace Lachesis.Realizable

open Exec Lachesis.Real

section Step

variable {Th Cta Clu L R : Type} [DecidableEq Th] [DecidableEq Cta]
  [DecidableEq Clu] [DecidableEq L] [DecidableEq R] [Inhabited Cta] [Inhabited Clu] [Inhabited L]
  {P : Prog Th Cta Clu L R}

/-- At a whole, admitted prefix, absence of undefined behavior supplies a thread whose cluster is not cancelled a
step. The returned values need not yet agree with the last writes. -/
theorem enabled (hu : ¬P.Undefined) {rs : Th → List (StepOut L)} (hr : P.Runs rs)
    {E : Type} {G : Exec (ids Th Cta Clu L) E} (hx : P.Executes rs G) (ha : G.Admitted)
    {t : Th} {s : TState R} (h : Run (P.env t) (P.env t).start (rs t) s)
    (live : ¬Exited (P.env t) s) (nc : ∀ t' i, ¬P.Cancels rs t' i (P.clu (P.cta t))) : ∃ r s', Valid (P.env t) s r s' := by
  by_contra hn
  exact hu (Prog.OrdinaryFailure.undefined ⟨rs, hr, E, G, hx, ha, .inr ⟨t, s, h, ⟨live, fun r s' hv => hn ⟨r,s',hv⟩⟩, nc⟩⟩)

end Step

/-- The two input obligations shared by full and restricted admission.
They concern values, so setting sc has no effect on them. -/
structure Answers {I : Ids} [I.One] {E : Type} (G : Exec I E) : Prop where
  waits : G.WaitsSatisfied
  reads : ∀ r, G.Reads r → ¬G.IsInit r → G.Returns (fun w l => G.rf w l r) (G.fp r) (G.rv r)

/-- Instantiate the SC order allowed by Ranked. -/
def byRank {I : Ids} [I.One] {E : Type} (G : Exec I E) (ρ : E → Nat) : Exec I E :=
  { G with sc := fun a b => G.ScFence a ∧ G.ScFence b ∧ ρ a < ρ b }

theorem run_valid {R L : Type} [DecidableEq R] {env : Env R L}
    {s t : TState R} {rs : List (StepOut L)} (h : Run env s rs t) {r} (hr : r ∈ rs) :
    ∃ x y, Valid env x r y := by
  induction rs generalizing s with
  | nil => cases hr
  | cons b bs ih =>
    obtain ⟨_,h,h'⟩ := h
    rcases List.mem_cons.mp hr with rfl | hr
    · exact ⟨_,_,h⟩
    · exact ih h' hr

theorem closed {R L : Type} [DecidableEq R] {env : Env R L} :
    ∀ {s t : TState R} {rs}, Run env s rs t → ∀ r ∈ rs, r.Closed := by
  intro s t rs h r hr
  obtain ⟨_,_,hv⟩ := run_valid h hr
  exact ⟨hv.issueAlone,sourced hv⟩

end Lachesis.Realizable
