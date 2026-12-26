import Kernels.GemmFp4.Mates

/-! # A parity wait cannot see two completed phases ahead

For each kind of word one seat of the next phase depends on the waiting
lane, either directly or through the previous phase of another word. -/
namespace Lachesis.GemmFp4.Stall
open Front Static Warp
set_option maxRecDepth 30000
set_option maxHeartbeats 3200000
variable {ℓ : KLaunch} {C : Stall ℓ} {t s : Thread ℓ} {c : Slot} {p : Spot} {n : Nat}

def Supplied (C : Stall ℓ) (w : Word) (n : Nat) : Prop :=
  ∀ f ∈ due w, ∃ t p x, Pays ℓ w n f t p x ∧ Come C.stop t p

def Returned (C : Stall ℓ) : Prop :=
  ∀ {w : Word} {n k : Nat} {t : Thread ℓ} {p q : Spot}, w.Real ℓ → Asks ℓ w n t q → Come C.stop t p → Made t (wins ℓ t) q →
    q < p → k < n → C.Supplied w k

variable (a : ℓ.Admits text.program) (h : Contract ℓ text.program)
theorem stuck (hc : (tape t (wins ℓ t))[C.stop t]? = some c) (come : Come C.stop t p) : ¬c.spot < p := fun lt =>
  Nat.lt_irrefl _ (come.lt hc lt)

include a h

/-- Past a payment, the payer's whole warp had come to the election before it; so no lane of it waits before that. -/
theorem elected {q : Nat} (hc : (tape t (wins ℓ t))[C.stop t]? = some c) (come : Come C.stop s p) (line : (p.pc,q) ∈ elections)
    (same : pair t = pair s ∧ rank t = rank s ∧ kind t = kind s ∧ 4 ≤ kind s) : ¬c.spot < { p with pc := q } := by
  obtain ⟨m,d,le,ha,op,rfl⟩ := id come
  obtain ⟨c',mem,meets,spot⟩ := election_at (List.mem_of_getElem? ha) op line
  obtain ⟨m',hm'⟩ := List.mem_iff_getElem?.mp mem
  have less : q < d.spot.pc := (by decide : ∀ x ∈ elections, x.2 < x.1) _ line
  have warp : t.2.val/32 = s.2.val/32 := by obtain ⟨_,_,e,big⟩ := same; unfold kind at e big; split_ifs at e big <;> omega
  refine stuck hc (spot ▸ mates a h (come.lt hm' (by rw [spot,Spot.lt_def]; dsimp only; omega)) hm' meets ?_ warp)
  have := own_eq t; have := own_eq s; omega

/-- **The lap that the parity could mistake for the last one is not all paid.** -/
theorem spared (told : C.Returned) {w : Word} (real : w.Real ℓ) (asks : Asks ℓ w n t c.spot) (hc : (tape t (wins ℓ t))[C.stop t]? = some c) :
    ¬C.Supplied w n := by
  intro all
  have r2 := rank_lt t
  have low (hk : kind t < 4) : t.2.val < 128 := by
    have := t.2.isLt; have := h.threads
    unfold kind at hk; split_ifs at hk <;> omega
  cases w with
  | full z g =>
    obtain ⟨w4,r0,pz,q,rfl,spot⟩ := asks
    obtain ⟨t₁,p₁,_,pay,come₁⟩ := all (0,244) (by simp [due])
    obtain ⟨_,ask,made,lt⟩ := loader_waits h (by simp [due]) pay come₁.made
    obtain ⟨t₂,p₂,_,⟨w4',r0',pz₂,rfl,_⟩,come₂⟩ := told (w := .empty (2*z+0) g) ⟨by have := real.1; omega,real.2⟩ ask come₁ made lt (k := q) (by omega)
      ((0,611)) (by simp [due])
    refine elected a h hc come₂ (q := 605) (by simp [inStep,elections]) ⟨by omega,by omega,by omega,by omega⟩ ?_
    rw [spot,Spot.lt_def]; simp [inStep]
  | empty u g =>
    obtain ⟨w5,cta,rest⟩ := asks
    have pt : pair t = u / 2 := by unfold pair; rw [cta]
    have rt : rank t = u % 2 := by unfold rank; rw [cta]
    obtain ⟨t₁,p₁,_,pay,come₁⟩ := all (0,611) (by simp [due])
    obtain ⟨use,ask,made,lt⟩ := mma_waits h pay come₁.made
    obtain ⟨_,spot⟩ := rest.resolve_right fun ⟨j,_,e,_⟩ => by rw [pt] at e; omega
    obtain ⟨t₂,p₂,_,⟨w5',pz₂,r₂,rfl,_⟩,come₂⟩ := told (w := .full (u/2) g) ⟨by have := real.1; omega,real.2⟩ ask come₁ made lt (k := n) (by omega)
      ((rank t,257)) (by simp only [due,Finset.mem_union,Finset.mem_product,Finset.mem_range]; exact .inr ⟨r2,by decide⟩)
    refine elected a h hc come₂ (q := 248) (by simp [inStep,elections]) ⟨by omega,by omega,by omega,by omega⟩ ?_
    rw [spot,Spot.lt_def]; simp [inStep]
  | accFull u =>
    obtain ⟨four,cta,i,rfl,spot⟩ := asks
    have pt : pair t = u / 2 := by unfold pair; rw [cta]
    obtain ⟨t₁,p₁,_,pay,come₁⟩ := all (0,628) (by simp [due])
    obtain ⟨use,ask,made,lt⟩ := filler_waits pay come₁.made
    obtain ⟨t₂,p₂,_,⟨pz₂,r₂,lane,rfl,_⟩,come₂⟩ := told (by have := real; simp only [Word.Real] at this ⊢; omega) ask come₁ made lt
      (k := i) (by omega) ((rank t,t.2.val)) (by simp only [due,Finset.mem_product,Finset.mem_range]; exact ⟨r2,low four⟩)
    obtain rfl : t₂ = t := Prod.ext (Fin.ext (by have := own_eq t; have := own_eq t₂; dsimp only at r₂; omega)) (Fin.ext lane)
    refine stuck hc come₂ ?_
    rw [spot,Spot.lt_def]; simp [opening]
  | accEmpty z =>
    obtain ⟨w4,r0,pz,rest⟩ := asks
    obtain ⟨t₁,p₁,_,pay,come₁⟩ := all (0,0) (by simp [due])
    obtain ⟨use,ask,made,lt⟩ := epilogue_waits (by simp [due]) pay come₁.made
    obtain ⟨t₂,p₂,_,⟨w4',r0',pz₂,rfl,_⟩,come₂⟩ := told (by have := real; simp only [Word.Real] at this ⊢; omega) ask come₁ made lt
      (k := n) (by omega) ((0,628)) (by simp [due])
    obtain ⟨_,spot⟩ := rest.resolve_right fun ⟨e,_⟩ => by omega
    refine elected a h hc come₂ (q := 624) (by simp [closing,elections]) ⟨by omega,by omega,by omega,by omega⟩ ?_
    rw [spot,Spot.lt_def]; simp [opening,closing]
  | paired u =>
    obtain ⟨_,_,rfl,_⟩ := asks
    obtain ⟨_,_,_,⟨no,_⟩,_⟩ := all (0,0) (by simp [due])
    cases no

end Lachesis.GemmFp4.Stall
#print axioms Lachesis.GemmFp4.Stall.spared
