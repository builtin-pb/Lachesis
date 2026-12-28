import Kernels.GemmFp4.LedgerCalls

/-! # A payment's event tells its word, lap and seat -/
namespace Lachesis.GemmFp4
open Front Static Warp
set_option maxHeartbeats 3200000
set_option maxRecDepth 30000
open Flow (Term Valuation State Took)

variable {ℓ : KLaunch} {t : Thread ℓ} {p : Spot} {w w' : Word} {n n' : Nat} {s s' : Seat} {r r' : Ref}

/-- The event a line pays by: its own arrival, a load's signal, or that of one of its units. -/
def Ref.fits (q : Nat) (r : Ref) : Prop :=
  if q ∈ [232,616,761,884] then r = .own 0 0 else if q ∈ ships then r = .unit 0 2 else r matches .unit _ 0

instance {q : Nat} {r : Ref} : Decidable (r.fits q) := by unfold Ref.fits; infer_instance

/-- The line of a payment, by its word. -/
theorem Pays.line (hs : s ∈ due w) (a : Pays ℓ w n s t p r) : p.pc ∈ payLines ∧ r.fits p.pc ∧ match w with
    | .full .. => p.pc = s.2 ∧ (s.2 = 232 ∨ s.2 = 616 ∨ s.2 ∈ ships) | .empty .. => p.pc = 602 | .accFull _ => p.pc = 631 | .accEmpty _ => p.pc = 761
    | .paired _ => p.pc = 884 := by
  cases w with
  | full z g =>
    obtain ⟨_,_,_,rfl,rfl⟩ := a
    rw [due_rank] at hs
    exact (by decide : ∀ r < 2, ∀ x ∈ due (.full r 0), x.2 ∈ payLines ∧ Ref.fits x.2 (if x.2 = 232 ∨ x.2 = 616 then .own 0 0 else .unit 0 2) ∧ x.2 = x.2 ∧ (x.2 = 232 ∨ x.2 = 616 ∨ x.2 ∈ ships))
      _ (Nat.mod_lt _ (by decide)) s hs
  | empty u g => obtain ⟨_,_,_,rfl,rfl⟩ := a; exact ⟨(by decide : 602 ∈ payLines),rfl,rfl⟩
  | accFull u => obtain ⟨_,_,_,rfl,rfl⟩ := a; exact ⟨(by decide : 631 ∈ payLines),rfl,rfl⟩
  | accEmpty z => obtain ⟨_,_,_,rfl,rfl⟩ := a; exact ⟨(by decide : 761 ∈ payLines),rfl,rfl⟩
  | paired u => obtain ⟨_,_,_,_,rfl,rfl⟩ := a; exact ⟨(by decide : 884 ∈ payLines),rfl,rfl⟩

theorem inStep_inj {N N' q q' : Nat} (e : inStep ℓ N q = inStep ℓ N' q') : N = N' := by
  have a := congrArg Spot.i e; have b := congrArg Spot.k e
  simp only [inStep] at a b
  rw [← Nat.div_add_mod N (steps ℓ),← Nat.div_add_mod N' (steps ℓ),a,b]

/-- **One place and event of a thread pay one seat of one lap of one word.** -/
theorem Pays.label (real : w.Real ℓ) (real' : w'.Real ℓ) (hs : s ∈ due w) (hs' : s' ∈ due w') (a : Pays ℓ w n s t p r)
    (b : Pays ℓ w' n' s' t p r) : w = w' ∧ n = n' ∧ s = s' := by
  have la := (a.line hs).2.2
  have lb := (b.line hs').2.2
  cases w <;> cases w' <;> dsimp only at la lb
  case full.full z g z' g' =>
    obtain ⟨_,a1,a2,a3,_⟩ := a; obtain ⟨_,b1,b2,b3,_⟩ := b
    have N := inStep_inj (a3.symm.trans b3)
    have := real.2; have := real'.2
    have seat := Prod.ext (a2.symm.trans b2) (la.1.symm.trans lb.1)
    subst seat
    have side : z % 2 = z' % 2 := by rcases due_full hs with ⟨no,a,_⟩ | ⟨a,e⟩ <;> rcases due_full hs' with ⟨no',b,_⟩ | ⟨b,e'⟩ <;> simp_all
    exact ⟨by congr 1 <;> omega,by omega,rfl⟩
  case empty.empty u g u' g' =>
    obtain ⟨_,_,a1,a3,a4⟩ := a; obtain ⟨_,_,b1,b3,b4⟩ := b
    have N := inStep_inj (a3.symm.trans b3)
    have := real.2; have := real'.2
    have := (Ref.unit.inj (a4.symm.trans b4)).1
    simp only [due,Finset.mem_singleton] at hs hs'
    exact ⟨by congr 1 <;> omega,by omega,hs.trans hs'.symm⟩
  case accFull.accFull u u' =>
    obtain ⟨_,_,a1,a3,a4⟩ := a; obtain ⟨_,_,b1,b3,b4⟩ := b
    have := congrArg Spot.i (a3.symm.trans b3)
    have := (Ref.unit.inj (a4.symm.trans b4)).1
    simp only [due,Finset.mem_singleton] at hs hs'
    exact ⟨by congr 1; omega,by simpa [closing] using ‹_ = (closing n' 631).i›,hs.trans hs'.symm⟩
  case accEmpty.accEmpty z z' =>
    obtain ⟨a1,a2,a5,a3,_⟩ := a; obtain ⟨b1,b2,b5,b3,_⟩ := b
    exact ⟨by rw [← a1,← b1],congrArg Spot.i (a3.symm.trans b3),Prod.ext (a2.symm.trans b2) (a5.symm.trans b5)⟩
  case paired.paired u u' =>
    obtain ⟨a0,a1,a2,a4,_⟩ := a; obtain ⟨b0,b1,b2,b4,_⟩ := b
    simp only [due,Finset.mem_product,Finset.mem_singleton] at hs hs'
    exact ⟨by congr 1; omega,a0.trans b0.symm,Prod.ext (hs.1.trans hs'.1.symm) (a4.symm.trans b4)⟩
  all_goals first | omega | (simp [ships] at la lb; omega)

theorem Ref.fits.first {q : Nat} {f : Ref} (a : f.fits q) (b : Ref.fits q (.own 0 0)) : f = .own 0 0 := by
  unfold Ref.fits at a b; split_ifs at a b; simp_all
theorem Ref.fits.second {q i : Nat} {f : Ref} (a : f.fits q) (b : Ref.fits q (.unit i 0)) : ∃ j, f = .unit j 0 := by
  rcases f with _ | ⟨_,_ | _⟩ <;> unfold Ref.fits at a b <;> split_ifs at a b <;> simp_all
theorem Ref.fits.third {q : Nat} {f : Ref} (a : f.fits q) (b : Ref.fits q (.unit 0 2)) : f = .unit 0 2 := by
  unfold Ref.fits at a b; split_ifs at a b; simp_all
theorem Pays.twin {w : Word} {n : Nat} {q : Seat} {f : Ref} (pay : Pays ℓ w n q t p f) (unit : ∃ j, f = .unit j 0) : ∃ j < 2, f = .unit j 0 := by
  obtain ⟨j,rfl⟩ := unit
  refine ⟨j,?_,rfl⟩
  cases w
  case full => obtain ⟨_,_,_,_,e⟩ := pay; split at e <;> cases e
  all_goals simp [Pays] at pay <;> omega

end Lachesis.GemmFp4
