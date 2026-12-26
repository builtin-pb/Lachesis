import Kernels.GemmFp4.Protocol

/-! # Which waits come before which payments

Pure facts about places. `calls_step`, `calls_opening`, `calls_closing`, `calls_strip`: which calls of a turn there are. Before
a thread pays a word it has waited for the word's counterpart (`loader_waits`, `mma_waits`, `filler_waits`, `epilogue_waits`).
`Asks.prior`: a wait for a later lap follows the same thread's wait for the lap before. -/
namespace Lachesis.GemmFp4
open Front Static Warp
set_option maxHeartbeats 3200000
set_option maxRecDepth 30000
open Flow (Term Valuation State)

variable {ℓ : KLaunch} {t : Thread ℓ} {win : Bool} {p : Spot} {w : Word} {n N N' q q' i : Nat} {x : Seat} {r : Ref}

/-! ## The calls of a turn -/

theorem steps_pos (h : Contract ℓ text.program) : 0 < steps ℓ := by have := h.sizes; unfold steps tiles; omega

theorem home_even (hr : rank t = 0) : 2 * pair t = t.1.val := by have := own_eq t; omega

theorem turns_pos (h : Contract ℓ text.program) (t : Thread ℓ) : 0 < turns ℓ (pair t) := by
  have := h.pair_lt t; have := h.crowd_le
  exact (Role.turn_iff (h.pair_lt t)).mpr (by unfold tileOf; omega)

theorem due_full {z g : Nat} (hs : x ∈ due (.full z g)) : x.2 = 244 ∧ x.1 = 0 ∨ x.2 ∈ ships ∧ x.1 < 2 :=
  (by decide : ∀ s ∈ due (.full 0 0), s.2 = 244 ∧ s.1 = 0 ∨ s.2 ∈ ships ∧ s.1 < 2) x hs

/-- A thread's steps are the launch's, but for the epilogue, whose steps are strips. -/
theorem bodies_steps (k : 4 ≤ kind t) : (role t win).bodies ℓ = steps ℓ := ite_eq_right (by simp only [role]; omega)

theorem calls_step (h : Contract ℓ text.program) (k : 4 ≤ kind t) (line : q ∈ control) :
    Made t win (inStep ℓ N q) ↔ N < turns ℓ (pair t) * steps ℓ ∧ (role t win).inStep (N % steps ℓ = 1) q := by
  rw [made_iff (p := inStep ℓ N q) line,bodies_steps k,← Nat.div_lt_iff_lt_mul (steps_pos h)]
  simp [heading,inStep,opening,closing,farewell,Nat.mod_lt _ (steps_pos h)]

theorem calls_opening (line : q ∈ control) : Made t win (opening i q) ↔ i < turns ℓ (pair t) ∧ (role t win).inOpening q := by
  rw [made_iff (p := opening i q) line]; simp [heading,opening,closing,farewell]

theorem calls_closing (line : q ∈ control) : Made t win (closing i q) ↔ i < turns ℓ (pair t) ∧ (role t win).inClosing q := by
  rw [made_iff (p := closing i q) line]; simp [heading,opening,closing,farewell]

/-- Strip `k` of a turn of the epilogue. -/
theorem calls_strip (k : kind t < 4) {j : Nat} (line : q ∈ control) : Made t win ⟨1,i,1,j,q⟩ ↔ i < turns ℓ (pair t) ∧ j < 8 ∧ (role t win).inStep (j = 1) q := by
  rw [made_iff (p := ⟨1,i,1,j,q⟩) line,show (role t win).bodies ℓ = 8 from ite_eq_left k]; simp [heading,opening,closing,farewell]

/-! ## Their order -/

theorem step_lt (lt : N < N' ∨ N = N' ∧ q < q') : inStep ℓ N q < inStep ℓ N' q' := by
  rcases lt with lt | ⟨rfl,lt⟩
  · have a := Nat.div_le_div_right (c := steps ℓ) lt.le
    have b := Nat.div_add_mod N (steps ℓ); have c := Nat.div_add_mod N' (steps ℓ)
    unfold inStep
    generalize N / steps ℓ = i at *; generalize N' / steps ℓ = i' at *
    generalize N % steps ℓ = k at *; generalize N' % steps ℓ = k' at *
    rw [Spot.lt_def]; dsimp only
    rcases a.lt_or_eq with a | rfl <;> omega
  · earlier

/-! ## The waits before a payment -/

/-- A loader waits for a stage to be free before it loads it. -/
theorem loader_waits (h : Contract ℓ text.program) {z g : Nat} (due : x ∈ due (.full z g)) (pay : Pays ℓ (.full z g) n x t p r) (made : Made t win p) :
    5*n+g < turns ℓ z * steps ℓ ∧ Asks ℓ (.empty (2*z+x.1) g) n t (inStep ℓ (5*n+g) 238) ∧ Made t win (inStep ℓ (5*n+g) 238) ∧ inStep ℓ (5*n+g) 238 < p := by
  obtain ⟨w5,rfl,r1,rfl,_⟩ := pay
  have line : x.2 ∈ control ∧ 238 < x.2 := (by decide : ∀ x ∈ GemmFp4.due (.full 0 0), x.2 ∈ control ∧ 238 < x.2) x due
  have lt := ((calls_step h (by omega) line.1).mp made).1
  refine ⟨lt,⟨w5,by rw [← r1,own_eq],.inl ⟨lt,rfl⟩⟩,(calls_step h (by omega) (by decide)).mpr ⟨lt,by simp [Role.inStep,role,w5]⟩,step_lt (.inr ⟨rfl,line.2⟩)⟩

/-- The MMA warp waits for a stage before it frees it. -/
theorem mma_waits (h : Contract ℓ text.program) {u g : Nat} (pay : Pays ℓ (.empty u g) n x t p r) (made : Made t win p) :
    5*n+g < turns ℓ (u/2) * steps ℓ ∧ Asks ℓ (.full (u/2) g) (n+1) t (inStep ℓ (5*n+g) 464) ∧ Made t win (inStep ℓ (5*n+g) 464) ∧
      inStep ℓ (5*n+g) 464 < p := by
  obtain ⟨w4,r0,e,rfl,_⟩ := pay
  have lt := ((calls_step h (by omega) (by decide)).mp made).1
  exact ⟨e ▸ lt,⟨w4,r0,e,n,rfl,rfl⟩,(calls_step h (by omega) (by decide)).mpr ⟨lt,by simp [Role.inStep,role,w4,r0]⟩,step_lt (.inr ⟨rfl,by decide⟩)⟩

/-- It waits for the accumulator to be empty before it fills it. -/
theorem filler_waits {u : Nat} (pay : Pays ℓ (.accFull u) n x t p r) (made : Made t win p) :
    n < turns ℓ (u/2) ∧ Asks ℓ (.accEmpty (u/2)) n t (opening n 455) ∧ Made t win (opening n 455) ∧ opening n 455 < p := by
  obtain ⟨w4,r0,e,rfl,_⟩ := pay
  have lt := ((calls_closing (by decide)).mp made).1
  refine ⟨e ▸ lt,⟨w4,r0,e,.inl ⟨e ▸ lt,rfl⟩⟩,(calls_opening (by decide)).mpr ⟨lt,by simp [Role.inOpening,role,w4,r0]⟩,?_⟩
  earlier

theorem epilogue_kind {z : Nat} (due : x ∈ due (.accEmpty z)) (seat : t.2.val = x.2) : kind t < 4 := by
  have : x.2 < 128 := by simpa [GemmFp4.due] using (Finset.mem_product.mp due).2
  unfold kind; split_ifs <;> omega

/-- The epilogue waits for the accumulator to be full before it empties it. -/
theorem epilogue_waits {z : Nat} (due : x ∈ due (.accEmpty z)) (pay : Pays ℓ (.accEmpty z) n x t p r) (made : Made t win p) :
    n < turns ℓ z ∧ Asks ℓ (.accFull (2*z+x.1)) (n+1) t (opening n 724) ∧ Made t win (opening n 724) ∧ opening n 724 < p := by
  obtain ⟨rfl,r1,seat,rfl,_⟩ := pay
  have k := epilogue_kind due seat
  have lt := ((calls_strip k (by decide)).mp made).1
  refine ⟨lt,⟨k,by rw [← r1,own_eq],n,rfl,rfl⟩,(calls_opening (by decide)).mpr ⟨lt,by simp [Role.inOpening,role]; omega⟩,?_⟩
  earlier

/-- **A wait for a later lap follows the same thread's wait for the lap before.** -/
theorem Asks.prior (h : Contract ℓ text.program) (real : w.Real ℓ) (a : Asks ℓ w (n+2) t p) (made : Made t win p) : ∃ p', Asks ℓ w (n+1) t p' ∧ Made t win p' ∧ p' < p := by
  cases w with
  | full z g =>
    obtain ⟨w4,r0,rfl,q,e,rfl⟩ := a
    obtain rfl : q = n+1 := by omega
    have lt := ((calls_step h (by omega) (by decide)).mp made).1
    exact ⟨_,⟨w4,r0,rfl,n,rfl,rfl⟩,(calls_step h (by omega) (by decide)).mpr ⟨by omega,by simp [Role.inStep,role,w4,r0]⟩,step_lt (by omega)⟩
  | empty u g =>
    obtain ⟨w5,rfl,rest⟩ := a
    have lt : 5*(n+1)+g < turns ℓ (pair t) * steps ℓ := by rcases rest with ⟨lt,_⟩ | ⟨j,hj,e,_⟩ <;> omega
    refine ⟨inStep ℓ (5*(n+1)+g) 238,⟨w5,rfl,.inl ⟨lt,rfl⟩⟩,(calls_step h (by omega) (by decide)).mpr ⟨lt,by simp [Role.inStep,role,w5]⟩,?_⟩
    rcases rest with ⟨_,rfl⟩ | ⟨j,hj,e,rfl⟩
    · exact step_lt (by omega)
    · earlier
  | accFull u =>
    obtain ⟨k,rfl,i,e,rfl⟩ := a
    obtain rfl : i = n+1 := by omega
    have lt := ((calls_opening (by decide)).mp made).1
    refine ⟨opening n 724,⟨k,rfl,n,rfl,rfl⟩,(calls_opening (by decide)).mpr ⟨by omega,by simp [Role.inOpening,role]; omega⟩,?_⟩
    earlier
  | accEmpty z =>
    obtain ⟨w4,r0,rfl,rest⟩ := a
    have lt : n+1 < turns ℓ (pair t) := by rcases rest with ⟨lt,_⟩ | ⟨e,_⟩ <;> omega
    refine ⟨opening (n+1) 455,⟨w4,r0,rfl,.inl ⟨lt,rfl⟩⟩,(calls_opening (by decide)).mpr ⟨lt,by simp [Role.inOpening,role,w4,r0]⟩,?_⟩
    rcases rest with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> earlier
  | paired u => obtain ⟨_,_,e,_⟩ := a; omega

end Lachesis.GemmFp4
