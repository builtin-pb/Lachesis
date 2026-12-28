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
  | full u g =>
    have own := own_eq t
    obtain ⟨t₁,p₁,_,pay,come₁⟩ := all (u%2,232) (by simp [due])
    obtain ⟨_,ask,made,lt⟩ := loader_waits h (by simp [due]) (by simp) pay come₁.made
    obtain ⟨cta,⟨w5,_,spot⟩ | ⟨w4,q,rfl,spot⟩⟩ := asks
    · obtain ⟨w5',pz₁,r₁,rfl,_⟩ := pay
      simp only [Nat.reduceEqDiff,ite_false] at w5' r₁
      refine elected a h hc come₁ (q := 228) (by simp [inStep,elections]) ⟨by omega,by omega,by omega,by omega⟩ ?_
      rw [spot,Spot.lt_def]; simp [inStep]
    obtain ⟨t₂,p₂,_,pay₂,come₂⟩ := told (w := .empty u g) real ask come₁ made lt (k := q) (by omega) ((0,602)) (by simp [due])
    by_cases r0 : rank t = 0
    · obtain ⟨w4',r0',pz₂,rfl,_⟩ := pay₂
      refine elected a h hc come₂ (q := 596) (by simp [inStep,elections]) ⟨by omega,by omega,by omega,by omega⟩ ?_
      rw [spot,ite_eq_left r0,Spot.lt_def]; simp [inStep]
    /- The relay: the commit that freed its CTA's stage came after the relay had passed the stage on. -/
    obtain ⟨_,ask₂,made₂,lt₂⟩ := mma_waits h pay₂ come₂.made
    obtain ⟨t₃,p₃,_,⟨w4',pz₃,r₃,rfl,_⟩,come₃⟩ := told (w := .full (2*(u/2)) g) ⟨by have := real.1; omega,real.2⟩ ask₂ come₂ made₂ lt₂ (k := q) (by omega)
      ((1,616)) (by simp [due])
    simp only [ite_true] at w4' r₃
    refine elected a h hc come₃ (q := 609) (by simp [inStep,elections]) ⟨by omega,by omega,by omega,by omega⟩ ?_
    rw [spot,ite_eq_right r0,Spot.lt_def]; simp [inStep]
  | empty u g =>
    obtain ⟨w5,cta,rest⟩ := asks
    have pt : pair t = u / 2 := by unfold pair; rw [cta]
    have rt : rank t = u % 2 := by unfold rank; rw [cta]
    obtain ⟨t₁,p₁,_,pay,come₁⟩ := all (0,602) (by simp [due])
    obtain ⟨use,ask,made,lt⟩ := mma_waits h pay come₁.made
    obtain ⟨_,spot⟩ := rest.resolve_right fun ⟨j,_,e,_⟩ => by rw [pt] at e; omega
    have first {u' : Nat} (lap : C.Supplied (.full u' g) n) (side : u' % 2 = u % 2) (same : u' / 2 = u / 2) : False := by
      obtain ⟨t₂,p₂,_,⟨w5',pz₂,r₂,rfl,_⟩,come₂⟩ := lap (u'%2,232) (by simp [due])
      simp only [Nat.reduceEqDiff,ite_false] at w5' r₂
      refine elected a h hc come₂ (q := 228) (by simp [inStep,elections]) ⟨by omega,by omega,by omega,by omega⟩ ?_
      rw [spot,Spot.lt_def]; simp [inStep]
    have lap := fun k less => told (w := .full (2*(u/2)) g) ⟨by have := real.1; omega,real.2⟩ ask come₁ made lt (k := k) less
    rcases Nat.mod_two_eq_zero_or_one u with e | e
    · exact first (lap n (by omega)) (by omega) (by omega)
    /- The second CTA's loads of the step come before its relay's word. -/
    obtain ⟨t₂,p₂,_,pay₂,come₂⟩ := lap n (by omega) (1,616) (by simp [due])
    obtain ⟨_,ask₂,made₂,lt₂⟩ := relay_waits h (by omega) pay₂ come₂.made
    exact first (told ⟨by have := real.1; omega,real.2⟩ ask₂ come₂ made₂ lt₂ (by omega)) (by omega) (by omega)
  | accFull u =>
    obtain ⟨four,cta,i,rfl,spot⟩ := asks
    have pt : pair t = u / 2 := by unfold pair; rw [cta]
    obtain ⟨t₁,p₁,_,pay,come₁⟩ := all (0,631) (by simp [due])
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
      (k := n) (by omega) ((0,631)) (by simp [due])
    obtain ⟨_,spot⟩ := rest.resolve_right fun ⟨e,_⟩ => by omega
    refine elected a h hc come₂ (q := 627) (by simp [closing,elections]) ⟨by omega,by omega,by omega,by omega⟩ ?_
    rw [spot,Spot.lt_def]; simp [opening,closing]
  | paired u =>
    obtain ⟨_,_,rfl,_⟩ := asks
    obtain ⟨_,_,_,⟨no,_⟩,_⟩ := all (0,0) (by simp [due])
    cases no

end Lachesis.GemmFp4.Stall
#print axioms Lachesis.GemmFp4.Stall.spared
