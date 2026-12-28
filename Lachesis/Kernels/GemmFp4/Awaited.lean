import Kernels.GemmFp4.Exits
namespace Lachesis.GemmFp4
open Front Static Warp
set_option maxRecDepth 15000
set_option maxHeartbeats 2000000
variable {ℓ : KLaunch} {t : Thread ℓ} {win : Bool} {w : Word} {n u : Nat} {z : Seat} {p : Spot}
theorem lane (h : Contract ℓ text.program) (hu : u < 2 * crowd ℓ) {l : Nat} (hl : l < 192) : ∃ t : Thread ℓ, t.1.val = u ∧ t.2.val = l :=
  ⟨(⟨u,by rw [h.ctas]; exact hu⟩,⟨l,by rw [h.threads]; exact hl⟩),rfl,rfl⟩

/-- **A payment is waited for in the word's own CTA.** -/
theorem Pays.awaited (h : Contract ℓ text.program) (real : w.Real ℓ) (due : z ∈ due w) {ref : Ref} (pay : Pays ℓ w n z t p ref) (made : Made t win p) :
    ∃ t' p' n', Asks ℓ w n' t' p' ∧ n < n' ∧ ∀ win, Made t' win p' := by
  have pos := steps_pos h
  have warp {t : Thread ℓ} {l : Nat} (e : t.2.val = l) : kind t = if l / 32 = 4 ∨ l / 32 = 5 then l / 32 else if l / 32 = 0 then 0 else 1 := by
    unfold kind; rw [e]
  cases w with
  | full u g =>
    have lt : 5*n+g < turns ℓ (u/2) * steps ℓ := by
      rcases due_full due with ⟨no,_⟩ | ⟨even,rfl⟩ <;> [exact (loader_waits h due no pay made).1; exact (relay_waits h even pay made).1]
    obtain ⟨t',cta,l⟩ := lane h real.1 (l := 128) (by decide)
    have k4 : kind t' = 4 := warp l
    have pa : GemmFp4.pair t' = u/2 := by unfold GemmFp4.pair; omega
    refine ⟨t',_,n+1,⟨cta,.inr ⟨k4,n,rfl,rfl⟩⟩,Nat.lt_succ_self n,fun win => ?_⟩
    split <;> rename_i r <;> exact (calls_step h (by omega) (by decide)).mpr ⟨by rw [pa]; exact lt,by simp [Role.inStep,role,k4,r]⟩
  | empty u g =>
    obtain ⟨lt,_⟩ := mma_waits h pay made
    have g5 : g < 5 := real.2
    obtain ⟨t',cta,l⟩ := lane h real.1 (l := 160) (by decide)
    have k5 : kind t' = 5 := warp l
    have pa : GemmFp4.pair t' = u/2 := by unfold GemmFp4.pair; omega
    by_cases next : 5*(n+1)+g < turns ℓ (u/2) * steps ℓ
    · exact ⟨t',_,n+1,⟨k5,cta,.inl ⟨by rw [pa]; exact next,rfl⟩⟩,Nat.lt_succ_self n,fun win =>
        (calls_step h (by omega) (by decide)).mpr ⟨by rw [pa]; exact next,by simp [Role.inStep,role,k5]⟩⟩
    · obtain ⟨j,hj,e⟩ : ∃ j < 5, 5*(n+1)+g = turns ℓ (u/2) * steps ℓ + j := ⟨5*(n+1)+g - turns ℓ (u/2) * steps ℓ,by omega,by omega⟩
      refine ⟨t',_,n+1,⟨k5,cta,.inr ⟨j,hj,by rw [pa]; exact e,rfl⟩⟩,Nat.lt_succ_self n,fun win => ?_⟩
      have line : ∀ j < 5, 325 + 9*j ∈ control ∧ drains.contains (325 + 9*j) = true := by decide
      exact (made_iff (line j hj).1).mpr (.inr (.inr ⟨rfl,by
        change (role t' win).inTail (325 + 9*j) = true
        simp [Role.inTail,role,k5,List.contains_iff_mem.mp (line j hj).2]⟩))
  | accFull u =>
    obtain ⟨lt,_⟩ := filler_waits pay made
    obtain ⟨t',cta,l⟩ := lane h (show u < 2 * crowd ℓ from real) (l := 0) (by decide)
    have k0 : kind t' = 0 := warp l
    have pa : GemmFp4.pair t' = u/2 := by unfold GemmFp4.pair; omega
    exact ⟨t',_,n+1,⟨by omega,cta,n,rfl,rfl⟩,Nat.lt_succ_self n,fun win => (calls_opening (by decide)).mpr ⟨by rw [pa]; exact lt,by simp [Role.inOpening,role,k0]⟩⟩
  | accEmpty a =>
    obtain ⟨lt,_⟩ := epilogue_waits due pay made
    obtain ⟨t',cta,l⟩ := lane h (u := 2*a) (by have : a < crowd ℓ := real; omega) (l := 128) (by decide)
    have k4 : kind t' = 4 := warp l
    have pa : GemmFp4.pair t' = a := by unfold GemmFp4.pair; omega
    have r0 : rank t' = 0 := by unfold rank; omega
    by_cases next : n+1 < turns ℓ a
    · exact ⟨t',_,n+1,⟨k4,r0,pa,.inl ⟨next,rfl⟩⟩,Nat.lt_succ_self n,fun win => (calls_opening (by decide)).mpr ⟨by rw [pa]; exact next,by simp [Role.inOpening,role,k4,r0]⟩⟩
    · exact ⟨t',_,n+1,⟨k4,r0,pa,.inr ⟨by omega,rfl⟩⟩,Nat.lt_succ_self n,fun win => (made_iff (by decide : 640 ∈ control)).mpr (.inr (.inr ⟨rfl,by
        change (role t' win).inTail 640 = true
        simp [Role.inTail,role,k4,r0]⟩))⟩
  | paired u =>
    obtain ⟨n0,_⟩ := id pay
    obtain ⟨t',cta,l⟩ := lane h (show u < 2 * crowd ℓ from real) (l := 0) (by decide)
    have k0 : kind t' = 0 := warp l
    exact ⟨t',_,1,⟨k0,cta,rfl,rfl⟩,by omega,fun win => (made_iff (by decide : 885 ∈ control)).mpr (.inr (.inr ⟨rfl,by
      change (role t' win).inTail 885 = true
      simp [Role.inTail,role,k0]⟩))⟩


end Lachesis.GemmFp4
