import Proofs.Snapshot.Shared.Project.Positions

/-! # Distinguishing data reads from status tests and request issues -/
namespace Lachesis.Project

inductive Interaction
  | issue
  | load

def Interaction.includes {L} : Interaction → Ev L → Bool
  | .issue,.issue (.tryCancel _) => true
  | .load,.acc ⟨_,.read _ .ret _⟩ => true
  | _,_ => false

def Interaction.select : Interaction → Request Nat → Bool
  | .issue,.cancel .. | .load,.load .. => true
  | _,_ => false

def Interaction.Hit {L} (a : Interaction) (r : StepOut L) :=
  ∃ g ∈ r.own, ∃ x ∈ g, a.includes x

namespace Interaction
variable {a : Interaction} {L : Type} {e : Env Nat L} {r : StepOut L} {z : Flow.State}
    (h : a.Hit r)
include h

theorem Hit.present : r ≠ ⟨[],[]⟩ := by
  rintro rfl
  simp [Hit] at h

theorem Hit.active : r ≠ ⟨[[.exit]],[]⟩ := by
  rintro rfl
  cases a <;> simp [Hit,includes] at h

theorem Hit.test (q : Request Nat) (m : q.Record e r z) : a.select q := by
  cases q
  case fence => cases m; cases a <;> simp [Hit,includes] at h
  case cancel =>
    obtain ⟨⟨n,ws⟩,msg⟩ := m
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq,Prod.mk.injEq] at msg
    obtain ⟨_,_,_,_,_,_,_,_,eq,_⟩ := msg
    rw [← eq] at h
    cases a <;> first | rfl | simp [Hit,includes] at h
  case init => obtain ⟨_,_,_,_,rfl⟩ := m; cases a <;> simp [Hit,includes] at h
  case arrive => obtain ⟨_,_,_,_,_,rfl⟩ := m; cases a <;> simp [Hit,includes] at h
  case wait => obtain ⟨_,_,_,_,rfl⟩ := m; cases a <;> simp [Hit,includes] at h
  case load =>
    obtain ⟨_,_,_,_,_,rfl,_⟩ := m
    cases a <;> first | rfl | simp [Hit,includes] at h
  all_goals simp only [Request.Record] at m; subst r; exact (h.present rfl).elim

end Interaction
end Lachesis.Project
