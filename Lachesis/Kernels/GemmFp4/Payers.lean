import Kernels.GemmFp4.LedgerTurns

/-! # Every lap in use has its payers

The lane that a warp's elections pick makes the payments of the warp, at the places the table of sites gives. -/
namespace Lachesis.GemmFp4
open Front Static Warp
set_option maxHeartbeats 3200000
set_option maxRecDepth 30000

variable {ℓ : KLaunch}

/-- The elected lane of a warp. -/
theorem lane_of (h : Contract ℓ text.program) {z q w : Nat} (hz : z < crowd ℓ) (hq : q < 2) (hw : w < 6) :
    ∃ t : Thread ℓ, pair t = z ∧ rank t = q ∧ t.2.val / 32 = w ∧ wins ℓ t = true ∧ kind t = if w = 4 ∨ w = 5 then w else if w = 0 then 0 else 1 := by
  have := h.ctas; have := h.threads
  let c : Fin ℓ.nctas := ⟨2*z+q,by omega⟩
  let l := Fin.ofNat 32 (ℓ.leader c w full)
  let t : Thread ℓ := (c,⟨32*w+l.val,by have := l.isLt; omega⟩)
  have e : t.2.val / 32 = w := by change (32*w+l.val)/32 = _; have := l.isLt; omega
  refine ⟨t,by change (2*z+q)/2 = z; omega,by change (2*z+q)%2 = q; omega,e,?_,by rw [kind,e]⟩
  rw [wins,decide_eq_true_eq,elected,e]
  change l.val = (32*w+l.val)%32
  have := l.isLt; omega

/-- **The payers.** -/
theorem payers (h : Contract ℓ text.program) : ∀ (w : Word) (n : Nat) (s : Seat), w.Real ℓ → InUse ℓ w n → s ∈ due w →
    ∃ (t : Thread ℓ) (p : Spot) (r : Ref), Pays ℓ w n s t p r ∧ Made t (wins ℓ t) p := by
  intro w n s real use hs
  cases w with
  | full u g =>
    have z : u / 2 < crowd ℓ := by have := real.1; omega
    rcases due_full hs with ⟨no,side,at_⟩ | ⟨_,rfl⟩
    · obtain ⟨t,pz,r,_,win,k⟩ := lane_of h z (q := s.1) (by omega) (w := 5) (by decide)
      have k : kind t = 5 := k
      have line : s.2 ∈ control := (by decide : ∀ q ∈ 232 :: ships, q ∈ control) _ (List.mem_cons.mpr at_)
      refine ⟨t,_,_,⟨by rw [ite_eq_right no]; exact k,pz,r,rfl,rfl⟩,(calls_step h (by omega) line).mpr ⟨by rw [pz]; exact use,?_⟩⟩
      rcases at_ with e | e <;> simp [Role.inStep,role,k,win,e]
    · obtain ⟨t,pz,r,_,win,k⟩ := lane_of h z (q := 1) (w := 4) (by decide) (by decide)
      have k : kind t = 4 := k
      exact ⟨t,_,_,⟨k,pz,r,rfl,rfl⟩,(calls_step h (by omega) (by decide)).mpr ⟨by rw [pz]; exact use,by simp [Role.inStep,role,k,win,r]⟩⟩
  | empty u g =>
    obtain ⟨t,pz,r,_,win,k⟩ := lane_of h (show u / 2 < crowd ℓ by have := real.1; omega) (q := 0) (w := 4) (by decide) (by decide)
    have k : kind t = 4 := k
    exact ⟨t,_,_,⟨k,r,pz,rfl,rfl⟩,(calls_step h (by omega) (by decide)).mpr ⟨by rw [pz]; exact use,by simp [Role.inStep,role,k,win,r]⟩⟩
  | accFull u =>
    obtain ⟨t,pz,r,_,win,k⟩ := lane_of h (show u / 2 < crowd ℓ by have : u < 2 * crowd ℓ := real; omega) (q := 0) (w := 4) (by decide) (by decide)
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
    refine ⟨t,_,_,⟨use,pz,r,rfl,rfl,rfl⟩,(made_iff (p := farewell t 884) (by simp only [farewell]; decide)).mpr (.inr (.inr ⟨rfl,?_⟩))⟩
    simp [Role.inTail,role,k,farewell]

#print axioms payers
end Lachesis.GemmFp4
