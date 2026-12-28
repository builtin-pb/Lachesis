import Kernels.GemmFp4.LedgerTurns

/-! # The payments a wait lacks are due earlier

Every prior phase is in use, and every contributor to it is due before the wait. -/
namespace Lachesis.GemmFp4
open Front Static Warp Stall
set_option maxHeartbeats 3200000
set_option maxRecDepth 30000
open Flow (Term Valuation State Took)

variable {ℓ : KLaunch} {t t' : Thread ℓ} {p p' : Spot} {w : Word} {n k : Nat} {s : Seat} {r : Ref}

/-- Steps in order, by turn and step. -/
theorem lap_step {i k : Nat} (hk : k < steps ℓ) (q : Nat) :
    inStep ℓ (5 * ((i * steps ℓ + k) / 5) + (i * steps ℓ + k) % 5) q = ⟨1,i,1,k,q⟩ := by
  rw [Nat.div_add_mod,inStep,Nat.mul_comm,Nat.mul_add_div (by omega),Nat.mul_add_mod,Nat.div_eq_of_lt hk,Nat.mod_eq_of_lt hk,Nat.add_zero]

theorem steps_le {S a b : Nat} (le : a ≤ b) : a / S < b / S ∨ a / S = b / S ∧ b % S = a % S + (b - a) := by
  rcases (Nat.div_le_div_right (c := S) le).lt_or_eq with lt | eq
  · exact .inl lt
  · refine .inr ⟨eq,?_⟩
    have x := Nat.div_add_mod a S; have y := Nat.div_add_mod b S
    rw [← eq] at y; omega

theorem time_turn (t : Thread ℓ) (i sub k pc a : Nat) : time t ⟨1,i,sub,k,pc⟩ a =
    toLex (i+1,toLex (turnPhase (kind t) (rank t) (steps ℓ) sub k,toLex (pc,tick t pc a))) := rfl

theorem time_tail (t : Thread ℓ) (i sub k pc a : Nat) : time t ⟨2,i,sub,k,pc⟩ a = toLex (i+1,toLex (0,toLex (pc,tick t pc a))) := rfl

theorem phase5 (r S k : Nat) : turnPhase 5 r S 1 k = 2*k+1 := rfl
theorem phase4 (r S k : Nat) : turnPhase 4 r S 2 0 = 2*S+2 ∧ turnPhase 4 r S 1 k = if r = 0 then 2*k+2 else 2*k+1 := ⟨rfl,rfl⟩
theorem phase0 {q : Nat} (low : q < 4) (r S k : Nat) : turnPhase q r S 0 0 = 2*S+3 ∧ turnPhase q r S 1 k = 2*S+4+k := by
  have a : q ≠ 5 := by omega
  have b : q ≠ 4 := by omega
  simp [turnPhase,a,b]

/-- **A payment of an earlier lap is due earlier than the wait.** -/
theorem sooner (h : Contract ℓ text.program) (real : w.Real ℓ) (hs : s ∈ due w) (asks : Asks ℓ w n t p) (pay : Pays ℓ w k s t' p' r) (less : k < n) (a b : Nat) :
    time t' p' b < time t p a := by
  have S := steps_pos h
  cases w with
  | full u g =>
    /- The second CTA's MMA warp has the loaders' phases, and comes after them by its lines. -/
    have early : s.2 ≠ 616 ∧ s.2 < 608 ∧ kind t' = 5 ∨ s.2 = 616 ∧ kind t' = 4 ∧ rank t' = 1 ∧ u % 2 = 0 := by
      obtain ⟨w',_,r',_⟩ := pay
      rcases due_full hs with ⟨no,_,at_⟩ | ⟨even,rfl⟩
      · rw [ite_eq_right no] at w'
        exact .inl ⟨no,(by decide : ∀ q ∈ 232 :: ships, q < 608) _ (List.mem_cons.mpr at_),w'⟩
      · exact .inr ⟨rfl,w',r',even⟩
    obtain ⟨_,_,_,rfl,_⟩ := pay
    obtain ⟨rfl,⟨w5,_,rfl⟩ | ⟨w4,q,rfl,rfl⟩⟩ := asks
    · have o := steps_le (S := steps ℓ) (show 5*k+g ≤ 5*n+g by omega)
      rw [inStep,inStep,time_turn,time_turn,w5,time_lt,phase5]
      rcases early with ⟨_,_,w⟩ | ⟨_,w,r,_⟩ <;> rw [w]
      · rw [phase5]; omega
      · rw [(phase4 _ _ _).2]; split_ifs <;> omega
    · have o := steps_le (S := steps ℓ) (show 5*k+g ≤ 5*q+g by omega)
      have side : rank t = t.1.val % 2 := rfl
      rw [inStep,inStep,time_turn,time_turn,w4,time_lt,(phase4 _ _ _).2]
      rcases early with ⟨_,_,w⟩ | ⟨_,w,r,_⟩ <;> rw [w]
      · rw [phase5]; split_ifs <;> omega
      · rw [(phase4 _ _ _).2]; split_ifs <;> omega
  | empty u g =>
    obtain ⟨w5,cta,rest⟩ := asks
    obtain ⟨w4,_,_,rfl,_⟩ := pay
    rcases rest with ⟨_,rfl⟩ | ⟨j,hj,e,rfl⟩
    · have o := steps_le (S := steps ℓ) (show 5*k+g ≤ 5*n+g by omega)
      rw [inStep,inStep,time_turn,time_turn,w5,w4,time_lt,phase5,(phase4 _ _ _).2,ite_eq_left ‹rank t' = 0›]; omega
    · rw [inStep,farewell,time_turn,time_tail,time_lt]
      have := (Nat.div_lt_iff_lt_mul S).mpr (show 5*k+g < turns ℓ (pair t) * steps ℓ by omega)
      omega
  | accFull u =>
    obtain ⟨low,_,i,rfl,rfl⟩ := asks
    obtain ⟨w4,_,_,rfl,_⟩ := pay
    rw [closing,opening,time_turn,time_turn,w4,time_lt,(phase4 _ _ 0).1,(phase0 low _ _ 0).1]; omega
  | accEmpty z =>
    obtain ⟨w4,_,_,⟨_,rfl⟩ | ⟨rfl,rfl⟩⟩ := asks <;> obtain ⟨_,_,_,rfl,_⟩ := pay
    · rw [opening,time_turn,time_turn,time_lt]; omega
    · rw [farewell,time_turn,time_tail,time_lt]
      obtain rfl : pair t = z := by assumption
      omega
  | paired u =>
    obtain ⟨_,cta,rfl,rfl⟩ := asks
    obtain ⟨_,pz,_,_,rfl,_⟩ := pay
    have : pair t = pair t' := by unfold pair at pz ⊢; omega
    rw [farewell,farewell,time_tail,time_tail,time_lt,this]; omega

/-- The laps before the one a tape's wait asks for are paid on the tapes. -/
theorem used {win : Bool} (h : Contract ℓ text.program) (real : w.Real ℓ) (asks : Asks ℓ w n t p) (made : Made t win p) (less : k < n) : InUse ℓ w k := by
  cases w with
  | full u g =>
    obtain ⟨rfl,⟨_,lt,_⟩ | ⟨w4,q,rfl,rfl⟩⟩ := asks <;> change 5*k+g < turns ℓ (pair t) * steps ℓ
    · omega
    have := ((calls_step h (by omega) (by split <;> decide)).mp made).1
    omega
  | empty u g =>
    obtain ⟨_,rfl,rest⟩ := asks
    change 5*k+g < turns ℓ (pair t) * steps ℓ
    have g5 := real.2
    omega
  | accFull u =>
    obtain ⟨_,rfl,i,rfl,rfl⟩ := asks
    have := ((calls_opening (by decide)).mp made).1
    change k < turns ℓ (pair t); omega
  | accEmpty z =>
    obtain ⟨_,_,rfl,_⟩ := asks
    change k < turns ℓ (pair t); omega
  | paired u => obtain ⟨_,_,rfl,_⟩ := asks; change k = 0; omega


/-- The word and the lap a wait's place asks for. -/
theorem word_at (h : Contract ℓ text.program) {win : Bool} (made : Made t win p) (line : p.pc ∈ asks) : ∃ (w : Word) (n : Nat), w.Real ℓ ∧ Asks ℓ w n t p := by
  have z := h.pair_lt t
  have S := steps_pos h
  have u : t.1.val < 2 * crowd ℓ := by have := t.1.isLt; have := h.ctas; omega
  have five (n : Nat) : n % 5 < 5 := Nat.mod_lt _ (by decide)
  have lap (n : Nat) : 5 * (n/5) + n%5 = n := Nat.div_add_mod ..
  have step {i k : Nat} (hi : i < turns ℓ (pair t)) (hk : k < steps ℓ) : i * steps ℓ + k < turns ℓ (pair t) * steps ℓ := by
    have := Nat.mul_le_mul_right (steps ℓ) (Nat.succ_le_of_lt hi); rw [Nat.succ_mul] at this; omega
  have drain {j : Nat} (hj : j < 5) (line : p.pc = 325 + 9*j) : ∃ (w : Word) (n : Nat), w.Real ℓ ∧ Asks ℓ w n t p := by
    have q : p = farewell t (325 + 9*j) ∧ kind t = 5 := by
      interval_cases j <;> (locate made line with q; exact q)
    exact ⟨.empty t.1 ((turns ℓ (pair t) * steps ℓ+j) % 5),(turns ℓ (pair t) * steps ℓ+j)/5,⟨u,five _⟩,q.2,rfl,.inr ⟨j,hj,lap _,q.1⟩⟩
  simp only [asks,List.mem_cons,List.not_mem_nil,or_false] at line
  rcases line with line | line | line | line | line | line | line | line | line | line | line | line | line
  · locate made line with q
    obtain ⟨i,hi,k,hk,rfl,w5⟩ := q
    replace hk : k < steps ℓ := by simpa [w5] using hk
    exact ⟨.empty t.1 ((i*steps ℓ+k) % 5),(i*steps ℓ+k)/5,⟨u,five _⟩,w5,rfl,.inl ⟨by rw [lap]; exact step hi hk,(lap_step hk 226).symm⟩⟩
  · locate made line with q
    obtain ⟨i,hi,k,hk,rfl,w5⟩ := q
    replace hk : k < steps ℓ := by simpa [w5] using hk
    exact ⟨.full t.1 ((i*steps ℓ+k) % 5),(i*steps ℓ+k)/5,⟨u,five _⟩,rfl,.inl ⟨w5,by rw [lap]; exact step hi hk,(lap_step hk 227).symm⟩⟩
  · exact drain (j := 0) (by decide) line
  · exact drain (j := 1) (by decide) line
  · exact drain (j := 2) (by decide) line
  · exact drain (j := 3) (by decide) line
  · exact drain (j := 4) (by decide) line
  · locate made line with q
    obtain ⟨i,hi,rfl,w4,r0⟩ := q
    exact ⟨.accEmpty (pair t),i,z,w4,r0,rfl,.inl ⟨hi,rfl⟩⟩
  · locate made line with q
    obtain ⟨i,hi,k,hk,rfl,w4,r0⟩ := q
    replace hk : k < steps ℓ := by simpa [w4] using hk
    refine ⟨.full t.1 ((i*steps ℓ+k) % 5),(i*steps ℓ+k)/5+1,⟨u,five _⟩,rfl,.inr ⟨w4,_,rfl,?_⟩⟩
    rw [ite_eq_left r0]; exact (lap_step hk 457).symm
  · locate made line with q
    obtain ⟨i,hi,k,hk,rfl,w4,r1⟩ := q
    replace hk : k < steps ℓ := by simpa [w4] using hk
    refine ⟨.full t.1 ((i*steps ℓ+k) % 5),(i*steps ℓ+k)/5+1,⟨u,five _⟩,rfl,.inr ⟨w4,_,rfl,?_⟩⟩
    rw [ite_eq_right r1]; exact (lap_step hk 608).symm
  · locate made line with q
    obtain ⟨e,w4,r0⟩ := q
    exact ⟨.accEmpty (pair t),turns ℓ (pair t),z,w4,r0,rfl,.inr ⟨rfl,e⟩⟩
  · locate made line with q
    obtain ⟨i,hi,rfl,no⟩ := q
    refine ⟨.accFull t.1,i+1,u,?_,rfl,i,rfl,rfl⟩
    have := (Contract.kind_role t true).2
    simp only [role,List.mem_cons,List.not_mem_nil,or_false] at this
    omega
  · locate made line with q
    exact ⟨.paired t.1,1,u,by simpa using q.2,rfl,rfl,q.1⟩


end Lachesis.GemmFp4
#print axioms Lachesis.GemmFp4.word_at
