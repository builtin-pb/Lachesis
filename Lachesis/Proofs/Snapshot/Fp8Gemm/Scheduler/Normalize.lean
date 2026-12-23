import Proofs.Snapshot.Fp8Gemm.Scheduler.Script

/-! # Evaluating the residual word

A slot wraps every two requests. A parity wraps every two visits to
the same slot. Only these two individual bits need finite reasoning.
-/

namespace Lachesis.Gemm.Scheduler

open Project Flow

theorem armed {l : Nat} (h : (duty l).arm) : l < 4 := by
  unfold duty at h
  split_ifs at h <;> simp [Duty.arm] at h <;> omega

theorem selector {l : Nat} (lt : l < 32) (n raw : Nat) :
    Sound (inputs l n raw) (specialize (duty l)) := by
  intro t
  unfold specialize
  split
  · rename_i eq
    subst t
    simp [duty,nonzero,Term.eval,inputs,AluOp.apply,Cmp.on,Cmp.test]
    split_ifs <;> simp_all [Duty.leads] <;> omega
  rfl

theorem entry_fields {l : Nat} (lt : l < 32) :
    values (inputs l 0 0) entry.fields = state l 0 := by
  simp [entry,values,Term.eval,inputs,AluOp.apply,Cmp.on,Cmp.test,
    state,duty,slot,phase,credit]
  split_ifs <;> simp_all [Duty.arm] <;> omega

theorem next (d : Duty) (ok : Bool) :
    (turn d ok).pc = if ok then 726 else 792 := by
  cases d <;> cases ok <;> rfl

/-- Truth table of a single increment, used simultaneously for all three cursors. -/
theorem tick (n : Nat) :
    (slot n = 0 ∧ slot (n+1) = 1 ∧ phase (n+1) = phase n) ∨
    (slot n = 1 ∧ slot (n+1) = 0 ∧ phase (n+1) = 1-phase n) := by
  unfold slot phase
  omega

set_option maxHeartbeats 1500000 in
theorem next_fields (l n raw : Nat) (ok : Bool) :
    values (inputs l n raw) (turn (duty l) ok).fields = state l (n+1) := by
  unfold state
  generalize duty l = d
  cases d <;> cases ok <;>
    simp only [turn,values,List.map_cons,List.map_nil,Option.map_some,Term.eval,
      inputs,credit]
  all_goals
    rcases tick n with ⟨hs,hs',hp⟩ | ⟨hs,hs',hp⟩ <;>
      rw [hs,hs',hp]
    all_goals
      rcases show phase n = 0 ∨ phase n = 1 by unfold phase; omega with h | h <;>
        rw [h] <;> rfl

theorem terminal (l n raw : Nat) :
    script (inputs l n raw) finish = trailing n := by
  simp only [finish,script,Project.Word.map,Request.eval,Request.map,Term.eval,inputs,
    trailing,localAt,word,credit]
  rcases tick n with ⟨hs,hs',hp⟩ | ⟨hs,hs',hp⟩ <;> rw [hs,hs',hp] <;>
    rcases show phase n = 0 ∨ phase n = 1 by unfold phase; omega with h | h <;>
      rw [h] <;> rfl

set_option maxHeartbeats 1800000 in
theorem calls (l n raw : Nat) (ok : Bool) :
    script (inputs l n raw) (turn (duty l) ok) = request (duty l) l n raw ok := by
  have exactMap (h : (duty l).arm) :
      ofInt 32 ((base l (word 208 n) : Int) + 0) = base l (word 208 n) := by
    rw [Int.add_zero]
    exact represent (armed h) (by unfold word slot; omega)
  generalize duty l = d at *
  cases d <;> cases ok <;>
    simp only [turn,script,Project.Word.map,Request.eval,Request.map,Term.eval,
      inputs,request,Duty.arm,Duty.leads,arrive,receive,acknowledge,
      Bool.false_eq_true,↓reduceIte]
  all_goals
    try rw [exactMap rfl]
    simp only [payload,localAt,word]
    rcases (tick n) with ⟨hs,_⟩ | ⟨hs,_⟩ <;> rw [hs] <;> rfl

end Lachesis.Gemm.Scheduler
