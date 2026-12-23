import Proofs.Snapshot.Fp4Gemm.StallPassed

/-! # A thread stopped at an mbarrier lacks a payment due earlier

The wait's lap `n` needs the laps before it. A parity tells two laps apart only, so first: the lap `n` itself is not all paid
(`spared`), since each of its payments has the waiting thread past its wait. Then an earlier lap lacks a payment
(`Trace.Projects.missing`), which some thread owes (`Payers`) at an earlier time (`sooner`). -/
namespace Lachesis.Fp4
open Front Static Project Warp Protocol
open Flow (Term Valuation State Took)

variable {ℓ : KLaunch}

/-! ## Laps in use, and who pays them -/

/-- The laps of a word that the tapes pay. -/
def InUse (ℓ : KLaunch) : Word → Nat → Prop
  | .full z g, n => 5*n+g < turns ℓ z * steps ℓ
  | .empty u g, n => 5*n+g < turns ℓ (u/2) * steps ℓ
  | .accFull u, n => n < turns ℓ (u/2)
  | .accEmpty z, n => n < turns ℓ z
  | .paired _, n => n = 0

/-- Every seat of a lap in use has a thread that pays it, at a place of its tape. -/
def Payers (ℓ : KLaunch) : Prop := ∀ wins : Thread ℓ → Bool, Picks wins → ∀ (w : Word) (n : Nat) (s : Seat), w.Real ℓ → InUse ℓ w n → s ∈ due w →
  ∃ (t : Thread ℓ) (p : Spot) (r : Ref), Pays ℓ w n s t p r ∧ Made t (wins t) p

/-- A word that some step of the view touches was initialized, and that is its history's first state. -/
def Seeds {E : Type} {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E} {v : View ℓ runs G}
    {live : Thread ℓ → Nat} {wins : Thread ℓ → Bool} (T : Tale v live wins) : Prop :=
  ∀ w : Word, w.Real ℓ → (∃ e, G.obj e ∧ G.fp e = bytes w.home w.off 8) → ∃ z, Protocol.Object G z ((ledger T).Edit w) ∧
    G.wv z = ((ledger T).batch w 0).state ((ledger T).kind w) 0 ∅ ∧ G.fp z = bytes w.home w.off 8

variable {C : Stall (ℓ.prog program)} {v : View ℓ C.runs C.H} {live : Thread ℓ → Nat} {wins : Thread ℓ → Bool}
  {t s : Thread ℓ} {i j k m n u : Nat} {r : StepOut Loc} {c : Slot} {p q : Spot}

theorem Come.made (h : Come live wins t p) : Made t (wins t) p := by
  obtain ⟨m,c,_,hc,op,e⟩ := h
  exact ⟨c,List.mem_of_getElem? hc,op,e⟩

namespace Halt
variable (H : Halt C v live wins) (T : Tale v live wins) (P : (ledger T).Projects C.H)
include H T

omit H T in
theorem stuck (hc : (tape t (wins t))[live t]? = some c) (come : Come live wins t p) : ¬c.spot < p := fun lt =>
  Nat.lt_irrefl _ (come.lt hc lt)

/-- Past a payment, the payer's whole warp had come to the election before it; so no lane of it waits before that. -/
theorem elected {q : Nat} (hc : (tape t (wins t))[live t]? = some c) (come : Come live wins s p) (line : (p.pc,q) ∈ elections)
    (same : pair t = pair s ∧ rank t = rank s ∧ kind t = kind s ∧ 4 ≤ kind s) : ¬c.spot < { p with pc := q } := by
  obtain ⟨m,a,le,ha,op,rfl⟩ := id come
  obtain ⟨c',mem,meets,spot⟩ := election_at (List.mem_of_getElem? ha) op line
  obtain ⟨m',hm'⟩ := List.mem_iff_getElem?.mp mem
  have less : q < a.spot.pc := (by decide : ∀ x ∈ elections, x.2 < x.1) _ line
  have warp : t.2.val/32 = s.2.val/32 := by obtain ⟨_,_,e,big⟩ := same; unfold kind at e big; split_ifs at e big <;> omega
  refine stuck hc (spot ▸ H.mates T (come.lt hm' (by rw [spot,Spot.lt_def]; dsimp only; omega)) hm' meets ?_ warp)
  have := own_eq t; have := own_eq s; omega

include P in
/-- **The lap that the parity could mistake for the last one is not all paid.** -/
theorem spared {w : Word} (real : w.Real ℓ) (asks : Asks ℓ w n t c.spot) (hc : (tape t (wins t))[live t]? = some c) :
    (ledger T).Missing w n := by
  by_contra all
  have all (f : Seat) (hf : f ∈ due w) : ∃ t p x, Pays ℓ w n f t p x ∧ Come live wins t p := by
    by_contra no
    exact all ⟨f,hf,fun ⟨_,_,_,_,t,p,x,pay,m,c,le,hc,op,spot,_⟩ => no ⟨t,p,x,pay,m,c,le,hc,op,spot⟩⟩
  have r2 := rank_lt t
  have low (h : kind t < 4) : t.2.val < 128 := by
    have := t.2.isLt; have := H.host.threads
    unfold kind at h; split_ifs at h <;> omega
  cases w with
  | full z g =>
    obtain ⟨w4,r0,pz,q,rfl,spot⟩ := asks
    obtain ⟨t₁,p₁,_,pay,come₁⟩ := all (0,244) (by simp [due])
    obtain ⟨_,ask,made,lt⟩ := loader_waits H.host (by simp [due]) pay come₁.made
    obtain ⟨t₂,p₂,_,⟨w4',r0',pz₂,rfl,_⟩,come₂⟩ := H.told T P (w := .empty (2*z+0) g) ⟨by have := real.1; omega,real.2⟩ ask come₁ made lt (k := q) (by omega)
      (f := (0,611)) (by simp [due])
    refine H.elected T hc come₂ (q := 605) (by simp [inStep,elections]) ⟨by omega,by omega,by omega,by omega⟩ ?_
    rw [spot,Spot.lt_def]; simp [inStep]
  | empty u g =>
    obtain ⟨w5,cta,rest⟩ := asks
    have pt : pair t = u / 2 := by unfold pair; rw [cta]
    have rt : rank t = u % 2 := by unfold rank; rw [cta]
    obtain ⟨t₁,p₁,_,pay,come₁⟩ := all (0,611) (by simp [due])
    obtain ⟨use,ask,made,lt⟩ := mma_waits H.host pay come₁.made
    obtain ⟨_,spot⟩ := rest.resolve_right fun ⟨j,_,e,_⟩ => by rw [pt] at e; omega
    obtain ⟨t₂,p₂,_,⟨w5',pz₂,r₂,rfl,_⟩,come₂⟩ := H.told T P (w := .full (u/2) g) ⟨by have := real.1; omega,real.2⟩ ask come₁ made lt (k := n) (by omega)
      (f := (rank t,257)) (by simp only [due,Finset.mem_union,Finset.mem_product,Finset.mem_range]; exact .inr ⟨r2,by decide⟩)
    refine H.elected T hc come₂ (q := 248) (by simp [inStep,elections]) ⟨by omega,by omega,by omega,by omega⟩ ?_
    rw [spot,Spot.lt_def]; simp [inStep]
  | accFull u =>
    obtain ⟨four,cta,i,rfl,spot⟩ := asks
    have pt : pair t = u / 2 := by unfold pair; rw [cta]
    obtain ⟨t₁,p₁,_,pay,come₁⟩ := all (0,628) (by simp [due])
    obtain ⟨use,ask,made,lt⟩ := filler_waits pay come₁.made
    obtain ⟨t₂,p₂,_,⟨pz₂,r₂,lane,rfl,_⟩,come₂⟩ := H.told T P (by have := real; simp only [Word.Real] at this ⊢; omega) ask come₁ made lt
      (k := i) (by omega) (f := (rank t,t.2.val)) (by simp only [due,Finset.mem_product,Finset.mem_range]; exact ⟨r2,low four⟩)
    obtain rfl : t₂ = t := Prod.ext (Fin.ext (by have := own_eq t; have := own_eq t₂; dsimp only at r₂; omega)) (Fin.ext lane)
    refine stuck hc come₂ ?_
    rw [spot,Spot.lt_def]; simp [opening]
  | accEmpty z =>
    obtain ⟨w4,r0,pz,rest⟩ := asks
    obtain ⟨t₁,p₁,_,pay,come₁⟩ := all (0,0) (by simp [due])
    obtain ⟨use,ask,made,lt⟩ := epilogue_waits (by simp [due]) pay come₁.made
    obtain ⟨t₂,p₂,_,⟨w4',r0',pz₂,rfl,_⟩,come₂⟩ := H.told T P (by have := real; simp only [Word.Real] at this ⊢; omega) ask come₁ made lt
      (k := n) (by omega) (f := (0,628)) (by simp [due])
    obtain ⟨_,spot⟩ := rest.resolve_right fun ⟨e,_⟩ => by omega
    refine H.elected T hc come₂ (q := 624) (by simp [closing,elections]) ⟨by omega,by omega,by omega,by omega⟩ ?_
    rw [spot,Spot.lt_def]; simp [opening,closing]
  | paired u =>
    obtain ⟨_,_,rfl,_⟩ := asks
    obtain ⟨_,_,_,⟨no,_⟩,_⟩ := all (0,0) (by simp [due])
    cases no

end Halt
end Lachesis.Fp4
