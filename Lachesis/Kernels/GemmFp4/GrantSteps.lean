import Kernels.GemmFp4.LastLeave

/-! # Which lanes can stop during the grant -/
namespace Lachesis.GemmFp4
open Front Static Warp
open Flow (State Took)
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

variable {ℓ : KLaunch} {t : Thread ℓ} {s z : State} {r : StepOut Loc}
local notation "Eₜ" => Prog.env (ℓ.prog text.program) t

theorem grant_steps (h : Contract ℓ text.program) (zero : kind t = 0)
    (v : Took Eₜ s (callAt t grantAt (data s)) r z)
    (live : r.fails = false ∨ ∃ k j : Nat, ∃ b : Access Loc Empty .thread, (r.own[k]?).bind (·[j]?) = some (.acc b)) :
    (t.2.val = 0 →
      (∃ i y, (if rank t = 1 then i = 5 else i = 7 ∨ i = 8) ∧
       r.own[i]? = some [.acc ⟨[(Eₜ).meet full s.meets],.rmw .weak .rendezvousArrive none y⟩]) ∧
      (∃ n : Nat, r.own[if rank t = 1 then 4 else 5]? = some [.acc ⟨[.hand (2 * pair t)],.write (.strong .relaxed .cluster) n⟩]) ∧
      (rank t = 1 → ∃ y, r.own[2]? = some [.acc ⟨[.hand (2 * pair t)],.read (.strong .relaxed .cluster)
        (.wait (.cmp .ne 8 false 0 false)) y⟩])) ∧
    (∀ (k j : Nat) (b : Access Loc Empty .thread), (r.own[k]?).bind (·[j]?) = some (.acc b) → b.op.blocks →
      (k = 1 ∧ ∃ sm v, b = ⟨[(Eₜ).meet full s.meets],.read sm (.wait (.reached 32)) v⟩) ∨
      ((t.2.val = 0 → if rank t = 1 then k = 6 else k = 8 ∨ k = 9) ∧ 2 ≤ k ∧
        ∃ y, b = ⟨[(Eₜ).meet full s.meets],.read .weak (.wait (.reached 33)) y⟩) ∨
      (t.2.val = 0 ∧ rank t = 0 ∧ k = 2 ∧ ∃ base y, b = ⟨[.alloc (2 * pair t) 2],
        .rmw .weak (.alloc base 16) (some (.wait (.room 16))) y⟩) ∨
      (t.2.val = 0 ∧ ∃ cmp y, b = ⟨[.hand (2 * pair t)],.read (.strong .relaxed .cluster)
        (.wait (.cmp cmp 8 false 0 false)) y⟩ ∧
        (rank t = 0 ∧ cmp = .eq ∧ (k = 4 ∨ k = 7) ∨ rank t = 1 ∧ cmp = .ne ∧ k = 2))) := by
  obtain ⟨told,key,b,cs,late,_,_,_,eq⟩ := (take_record h zero v).2 live
  rw [eq]
  constructor
  · intro lead
    by_cases odd : rank t = 1
    · simp only [ite_eq_left lead,ite_eq_left odd]
      exact ⟨⟨5,_,rfl,rfl⟩,⟨0,rfl⟩,fun _ => ⟨_,rfl⟩⟩
    simp only [ite_eq_left lead,ite_eq_right odd]
    cases late
    · exact ⟨⟨7,_,.inl rfl,rfl⟩,⟨_,rfl⟩,fun e => (odd e).elim⟩
    exact ⟨⟨8,_,.inr rfl,rfl⟩,⟨_,rfl⟩,fun e => (odd e).elim⟩
  intro k j x hit block
  have bound := rank_lt t
  by_cases lead : t.2.val = 0
  swap
  · rcases k with _|_|_|k <;> rcases j with _|_|j <;> simp [syncEvs,meetEv,lead] at hit
    all_goals subst x; simp [lead,peers (by rw [h.threads]),Op.blocks] at block ⊢
  by_cases odd : rank t = 1
  · rcases k with _|_|_|_|_|_|_|k <;> rcases j with _|_|j <;> simp [syncEvs,meetEv,lead,odd] at hit
    all_goals subst x; simp [lead,odd,peers (by rw [h.threads]),Op.blocks] at block ⊢
  have even : rank t = 0 := by omega
  cases late <;> rcases k with _|_|_|_|_|_|_|_|_|_|k <;> rcases j with _|_|j <;>
      simp [syncEvs,meetEv,lead,odd] at hit
  all_goals subst x; simp [lead,even,peers (by rw [h.threads]),Op.blocks] at block ⊢

end Lachesis.GemmFp4
#print axioms Lachesis.GemmFp4.grant_steps
