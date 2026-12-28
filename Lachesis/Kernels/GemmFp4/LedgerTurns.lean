import Kernels.GemmFp4.Protocol

/-! # Which waits come before which payments

Pure facts about places. `calls_step`, `calls_opening`, `calls_closing`, `calls_strip`: which calls of a turn there are. Before
a thread pays a word it has waited for the word's counterpart (`loader_waits`, `relay_waits`, `mma_waits`, `filler_waits`, `epilogue_waits`).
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

theorem due_rank (u g : Nat) : due (.full u g) = due (.full (u % 2) 0) := by simp [due]

/-- A stage of `FULL` is paid by its own CTA's loader, and in the first CTA by the second's MMA warp. -/
theorem due_full {u g : Nat} (hs : x ∈ due (.full u g)) : x.2 ≠ 616 ∧ x.1 = u % 2 ∧ (x.2 = 232 ∨ x.2 ∈ ships) ∨ u % 2 = 0 ∧ x = (1,616) :=
  (by decide : ∀ r < 2, ∀ s ∈ due (.full r 0), s.2 ≠ 616 ∧ s.1 = r ∧ (s.2 = 232 ∨ s.2 ∈ ships) ∨ r = 0 ∧ s = (1,616)) _ (Nat.mod_lt _ (by decide)) x
    (due_rank u g ▸ hs)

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
theorem loader_waits (h : Contract ℓ text.program) {u g : Nat} (due : x ∈ due (.full u g)) (loads : x.2 ≠ 616) (pay : Pays ℓ (.full u g) n x t p r)
    (made : Made t win p) :
    5*n+g < turns ℓ (u/2) * steps ℓ ∧ Asks ℓ (.empty u g) n t (inStep ℓ (5*n+g) 226) ∧ Made t win (inStep ℓ (5*n+g) 226) ∧ inStep ℓ (5*n+g) 226 < p := by
  obtain ⟨w5,e,r1,rfl,_⟩ := pay
  rw [ite_eq_right loads] at w5
  obtain ⟨_,side,at_⟩ := (due_full due).resolve_right fun ⟨_,e⟩ => loads (by rw [e])
  have line : x.2 ∈ control ∧ 226 < x.2 := (by decide : ∀ q ∈ 232 :: ships, q ∈ control ∧ 226 < q) _ (List.mem_cons.mpr at_)
  have lt := ((calls_step h (by omega) line.1).mp made).1
  have own := own_eq t
  exact ⟨e ▸ lt,⟨w5,by omega,.inl ⟨lt,rfl⟩⟩,(calls_step h (by omega) (by decide)).mpr ⟨lt,by simp [Role.inStep,role,w5]⟩,step_lt (.inr ⟨rfl,line.2⟩)⟩

/-- The second CTA's MMA warp waits for its own stage before it tells the first CTA. -/
theorem relay_waits (h : Contract ℓ text.program) {u g : Nat} (even : u % 2 = 0) (pay : Pays ℓ (.full u g) n (1,616) t p r) (made : Made t win p) :
    5*n+g < turns ℓ (u/2) * steps ℓ ∧ Asks ℓ (.full (u+1) g) (n+1) t (inStep ℓ (5*n+g) 608) ∧ Made t win (inStep ℓ (5*n+g) 608) ∧
      inStep ℓ (5*n+g) 608 < p := by
  obtain ⟨w4,e,r1,rfl,_⟩ := pay
  replace w4 : kind t = 4 := w4
  replace r1 : rank t = 1 := r1
  have lt := ((calls_step h (by omega) (by decide)).mp made).1
  have own := own_eq t
  exact ⟨e ▸ lt,⟨by omega,.inr ⟨w4,n,rfl,by simp [r1]⟩⟩,(calls_step h (by omega) (by decide)).mpr ⟨lt,by simp [Role.inStep,role,w4,r1]⟩,
    step_lt (.inr ⟨rfl,by decide⟩)⟩

/-- The MMA warp waits for a stage before it frees it. -/
theorem mma_waits (h : Contract ℓ text.program) {u g : Nat} (pay : Pays ℓ (.empty u g) n x t p r) (made : Made t win p) :
    5*n+g < turns ℓ (u/2) * steps ℓ ∧ Asks ℓ (.full (2*(u/2)) g) (n+1) t (inStep ℓ (5*n+g) 457) ∧ Made t win (inStep ℓ (5*n+g) 457) ∧
      inStep ℓ (5*n+g) 457 < p := by
  obtain ⟨w4,r0,e,rfl,_⟩ := pay
  have lt := ((calls_step h (by omega) (by decide)).mp made).1
  have own := own_eq t
  exact ⟨e ▸ lt,⟨by omega,.inr ⟨w4,n,rfl,by simp [r0]⟩⟩,(calls_step h (by omega) (by decide)).mpr ⟨lt,by simp [Role.inStep,role,w4,r0]⟩,step_lt (.inr ⟨rfl,by decide⟩)⟩

/-- It waits for the accumulator to be empty before it fills it. -/
theorem filler_waits {u : Nat} (pay : Pays ℓ (.accFull u) n x t p r) (made : Made t win p) :
    n < turns ℓ (u/2) ∧ Asks ℓ (.accEmpty (u/2)) n t (opening n 448) ∧ Made t win (opening n 448) ∧ opening n 448 < p := by
  obtain ⟨w4,r0,e,rfl,_⟩ := pay
  have lt := ((calls_closing (by decide)).mp made).1
  refine ⟨e ▸ lt,⟨w4,r0,e,.inl ⟨e ▸ lt,rfl⟩⟩,(calls_opening (by decide)).mpr ⟨lt,by simp [Role.inOpening,role,w4,r0]⟩,?_⟩
  earlier

theorem epilogue_kind {z : Nat} (due : x ∈ due (.accEmpty z)) (seat : t.2.val = x.2) : kind t < 4 := by
  have : x.2 < 128 := by simpa [GemmFp4.due] using (Finset.mem_product.mp due).2
  unfold kind; split_ifs <;> omega

/-- The epilogue waits for the accumulator to be full before it empties it. -/
theorem epilogue_waits {z : Nat} (due : x ∈ due (.accEmpty z)) (pay : Pays ℓ (.accEmpty z) n x t p r) (made : Made t win p) :
    n < turns ℓ z ∧ Asks ℓ (.accFull (2*z+x.1)) (n+1) t (opening n 728) ∧ Made t win (opening n 728) ∧ opening n 728 < p := by
  obtain ⟨rfl,r1,seat,rfl,_⟩ := pay
  have k := epilogue_kind due seat
  have lt := ((calls_strip k (by decide)).mp made).1
  refine ⟨lt,⟨k,by rw [← r1,own_eq],n,rfl,rfl⟩,(calls_opening (by decide)).mpr ⟨lt,by simp [Role.inOpening,role]; omega⟩,?_⟩
  earlier

/-- **A wait for a later lap follows the same thread's wait for the lap before.** -/
theorem Asks.prior (h : Contract ℓ text.program) (real : w.Real ℓ) (a : Asks ℓ w (n+2) t p) (made : Made t win p) : ∃ p', Asks ℓ w (n+1) t p' ∧ Made t win p' ∧ p' < p := by
  cases w with
  | full u g =>
    obtain ⟨rfl,⟨w5,lt,rfl⟩ | ⟨w4,q,e,rfl⟩⟩ := a
    · exact ⟨_,⟨rfl,.inl ⟨w5,by omega,rfl⟩⟩,(calls_step h (by omega) (by decide)).mpr ⟨by omega,by simp [Role.inStep,role,w5]⟩,step_lt (by omega)⟩
    obtain rfl : q = n+1 := by omega
    refine ⟨_,⟨rfl,.inr ⟨w4,n,rfl,rfl⟩⟩,?_,step_lt (by omega)⟩
    split at made <;> rename_i r0 <;> have lt := ((calls_step h (by omega) (by decide)).mp made).1 <;>
      simp only [r0,ite_true,ite_false] <;> exact (calls_step h (by omega) (by decide)).mpr ⟨by omega,by simp [Role.inStep,role,w4,r0]⟩
  | empty u g =>
    obtain ⟨w5,rfl,rest⟩ := a
    have lt : 5*(n+1)+g < turns ℓ (pair t) * steps ℓ := by rcases rest with ⟨lt,_⟩ | ⟨j,hj,e,_⟩ <;> omega
    refine ⟨inStep ℓ (5*(n+1)+g) 226,⟨w5,rfl,.inl ⟨lt,rfl⟩⟩,(calls_step h (by omega) (by decide)).mpr ⟨lt,by simp [Role.inStep,role,w5]⟩,?_⟩
    rcases rest with ⟨_,rfl⟩ | ⟨j,hj,e,rfl⟩
    · exact step_lt (by omega)
    · earlier
  | accFull u =>
    obtain ⟨k,rfl,i,e,rfl⟩ := a
    obtain rfl : i = n+1 := by omega
    have lt := ((calls_opening (by decide)).mp made).1
    refine ⟨opening n 728,⟨k,rfl,n,rfl,rfl⟩,(calls_opening (by decide)).mpr ⟨by omega,by simp [Role.inOpening,role]; omega⟩,?_⟩
    earlier
  | accEmpty z =>
    obtain ⟨w4,r0,rfl,rest⟩ := a
    have lt : n+1 < turns ℓ (pair t) := by rcases rest with ⟨lt,_⟩ | ⟨e,_⟩ <;> omega
    refine ⟨opening (n+1) 448,⟨w4,r0,rfl,.inl ⟨lt,rfl⟩⟩,(calls_opening (by decide)).mpr ⟨lt,by simp [Role.inOpening,role,w4,r0]⟩,?_⟩
    rcases rest with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> earlier
  | paired u => obtain ⟨_,_,e,_⟩ := a; omega

end Lachesis.GemmFp4
