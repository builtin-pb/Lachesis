import Proofs.Snapshot.Shared.Project.Series

/-! # Cut facts independent of the length of a passage -/
namespace Lachesis.Project
open Flow

variable {L : Type} {e : Env Nat L} {rs : List (StepOut L)}
  {x : Trace e rs} {s : State} {vs ws : Values} {i j a b : Nat}

theorem Has.append_iff : Has s (vs ++ ws) ↔ Has s vs ∧ Has s ws := by
  induction vs with
  | nil => simp [Has]
  | cons p vs ih =>
    obtain ⟨_,_|_⟩ := p <;> simp only [List.cons_append,Has,ih,and_assoc]

theorem Trace.reach.left (h : x.reach i a (vs ++ ws)) : x.reach i a vs := by
  intro le
  exact ⟨(h le).1,(Has.append_iff.mp (h le).2).1⟩

theorem Trace.reach.cross (h : x.reach i a vs) (g : x.reach (i+1) b ws)
    (lt : a < b) : x.Passage i (i+1) a b := by
  refine ⟨by omega,lt.le,?_,fun le => (g le).1⟩
  intro j lo hi le
  obtain rfl : i = j := by omega
  rw [(h le).1]
  exact ⟨le_rfl,lt⟩

theorem Trace.reach.transfer [DecidableEq L] (h : x.reach i a vs)
    (ok : intact a b (vs.map Prod.fst) e.code) :
    ∃ j, x.Passage i j a b ∧ x.reach j b vs := by
  have ab := of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1
  obtain ⟨j,t,keep⟩ := x.cross ok (i:=i) (fun le => by rw [(h le).1]; exact ⟨le_rfl,ab⟩)
  exact ⟨j,t,fun le => ⟨t.endAt le,(h (t.le.trans le)).2.transport (keep le)⟩⟩

end Lachesis.Project
