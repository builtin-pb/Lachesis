import Proofs.Snapshot.Fp4Gemm.StallWord

/-! # Every lap in use has its payers

The lane that a warp's elections pick makes the payments of the warp, at the places the table of sites gives. -/
namespace Lachesis.Fp4
open Front Static Project Warp Protocol

variable {ℓ : KLaunch} {wins : Thread ℓ → Bool}

/-- The elected lane of a warp. -/
theorem lane_of (h : Host ℓ) (P : Picks wins) {z q w : Nat} (hz : z < crowd ℓ) (hq : q < 2) (hw : w < 6) :
    ∃ t : Thread ℓ, pair t = z ∧ rank t = q ∧ t.2.val / 32 = w ∧ wins t = true ∧ kind t = if w = 4 ∨ w = 5 then w else if w = 0 then 0 else 1 := by
  have := h.ctas; have := h.threads
  obtain ⟨t,cta,warp,win⟩ := P.some' (⟨2*z+q,by omega⟩,⟨32*w,by omega⟩)
  dsimp only at cta warp
  have e : t.2.val / 32 = w := by omega
  exact ⟨t,by unfold pair; omega,by unfold rank; omega,e,win,by rw [kind,e]⟩

/-- **The payers.** -/
theorem payers (h : Host ℓ) : Payers ℓ := by
  intro wins P w n s real use hs
  cases w with
  | full z g =>
    have two : s.1 < 2 := by rcases due_full hs with ⟨_,e⟩ | ⟨_,e⟩ <;> omega
    obtain ⟨t,pz,r,_,win,k⟩ := lane_of h P real.1 two (w := 5) (by decide)
    have k : kind t = 5 := k
    have line : s.2 ∈ control := (by decide : ∀ s ∈ due (.full 0 0), s.2 ∈ control) s hs
    refine ⟨t,_,_,⟨k,pz,r,rfl,rfl⟩,(calls_step h (by omega) line).mpr ⟨by rw [pz]; exact use,?_⟩⟩
    rcases due_full hs with ⟨e,r0⟩ | ⟨e,_⟩
    · simp [Role.inStep,role,k,win,e,r,r0]
    · simp [Role.inStep,role,k,win,e]
  | empty u g =>
    obtain ⟨t,pz,r,_,win,k⟩ := lane_of h P (show u / 2 < crowd ℓ by have := real.1; omega) (q := 0) (w := 4) (by decide) (by decide)
    have k : kind t = 4 := k
    exact ⟨t,_,_,⟨k,r,pz,rfl,rfl⟩,(calls_step h (by omega) (by decide)).mpr ⟨by rw [pz]; exact use,by simp [Role.inStep,role,k,win,r]⟩⟩
  | accFull u =>
    obtain ⟨t,pz,r,_,win,k⟩ := lane_of h P (show u / 2 < crowd ℓ by have : u < 2 * crowd ℓ := real; omega) (q := 0) (w := 4) (by decide) (by decide)
    have k : kind t = 4 := k
    exact ⟨t,_,_,⟨k,r,pz,rfl,rfl⟩,(calls_closing (by decide)).mpr ⟨by rw [pz]; exact use,by simp [Role.inClosing,role,k,win,r]⟩⟩
  | accEmpty z =>
    have seat : s.1 < 2 ∧ s.2 < 128 := by simpa [due] using hs
    have := h.ctas; have := h.threads
    have : z < crowd ℓ := real
    let t : Thread ℓ := (⟨2*z+s.1,by omega⟩,⟨s.2,by omega⟩)
    have pz : pair t = z := by change (2*z+s.1) / 2 = _; omega
    have r : rank t = s.1 := by change (2*z+s.1) % 2 = _; omega
    have low := epilogue_kind (t := t) hs rfl
    exact ⟨t,_,_,⟨pz,r,rfl,rfl,rfl⟩,(calls_strip low (by decide)).mpr ⟨by rw [pz]; exact use,by decide,by simp [Role.inStep,role]; omega⟩⟩
  | paired u =>
    have seat : s.2 < 32 := by simp only [due,Finset.mem_product,Finset.mem_range] at hs; exact hs.2
    have := h.ctas; have := h.threads
    have : u < 2 * crowd ℓ := real
    let t : Thread ℓ := (⟨2*(u/2) + (1 - u%2),by omega⟩,⟨s.2,by omega⟩)
    have pz : pair t = u / 2 := by change (2*(u/2) + (1 - u%2)) / 2 = _; omega
    have r : rank t = 1 - u % 2 := by change (2*(u/2) + (1 - u%2)) % 2 = _; omega
    have k : kind t = 0 := by
      have : t.2.val = s.2 := rfl
      unfold kind; split_ifs <;> omega
    refine ⟨t,_,_,⟨use,pz,r,rfl,rfl,rfl⟩,(made_iff (p := farewell t 878) (by simp only [farewell]; decide)).mpr (.inr (.inr ⟨rfl,?_⟩))⟩
    simp [Role.inTail,role,k,farewell]

end Lachesis.Fp4
