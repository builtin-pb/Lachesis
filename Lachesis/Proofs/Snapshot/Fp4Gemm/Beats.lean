import Proofs.Snapshot.Fp4Gemm.Read

/-! # Lanes of one warp meet alike

The lanes of a warp differ in their number and in whether the elections pick them. Neither changes the lines at which they
meet, nor what they offer there. -/
namespace Lachesis.Static
open Flow Warp Project

/-- The meetings' places. -/
def beats (τ : List Slot) : List Spot := (τ.filter Slot.meets).map (·.spot)

theorem beats_append (τ τ' : List Slot) : beats (τ ++ τ') = beats τ ++ beats τ' := by simp [beats]

theorem beats_flat {n : Nat} {f : Nat → List Slot} : beats ((List.range n).flatMap f) = (List.range n).flatMap fun i => beats (f i) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ,List.flatMap_append,List.flatMap_append,beats_append,ih]; simp

theorem Nest.beats_eq {N N' : Nest} (turns : N.turns = N'.turns) (steps : N.steps = N'.steps) (head : beats N.head = beats N'.head)
    (before : ∀ i, beats (N.before i) = beats (N'.before i)) (body : ∀ i k, beats (N.body i k) = beats (N'.body i k))
    (after : ∀ i, beats (N.after i) = beats (N'.after i)) (tail : beats N.tail = beats N'.tail) : beats N.tape = beats N'.tape := by
  simp only [Nest.tape,beats_append,beats_flat,Nest.turn,turns,steps,head,before,body,after,tail]

/-- The meeting lines of a leg. -/
def Leg.beats (l : Leg) : List Nat := (l.log.filter fun a => a.op.any (·.mask.isSome)).map (·.pc)

theorem Leg.beats_slots (l : Leg) (place : Nat → Spot) (cfg : Config) (ρ : Valuation) :
    Static.beats (l.slots place cfg ρ) = l.beats.map place := by
  simp only [Static.beats,Leg.slots,Leg.beats,List.filter_map,List.map_map]
  rfl

/-- Lines in order. -/
def rising : List Nat → Bool
  | a :: b :: l => decide (a < b) && rising (b :: l)
  | _ => true

theorem rising.sorted {l : List Nat} (h : rising l) : l.Pairwise (· < ·) := by
  induction l with
  | nil => exact .nil
  | cons a l ih =>
    cases l with
    | nil => exact List.pairwise_singleton _ _
    | cons b l =>
      simp only [rising,Bool.and_eq_true,decide_eq_true_eq] at h
      have := ih h.2
      refine List.pairwise_cons.mpr ⟨fun c hc => ?_,this⟩
      rcases List.mem_cons.mp hc with rfl | hc
      · exact h.1
      · exact h.1.trans ((List.pairwise_cons.mp this).1 c hc)

end Lachesis.Static

namespace Lachesis.Fp4
open Front Static Project Warp
open Flow (Term Valuation State)

variable {ℓ : KLaunch} {t t' : Thread ℓ} {win win' : Bool}

section
set_option maxRecDepth 100000
theorem Role.Ok.rises {r : Role} (ok : r.Ok) : (r.legs.logs.all fun l => rising (l.log.map (·.pc))) = true := by
  by_roles ok

theorem Role.Ok.beats {r : Role} (ok : r.Ok) (win : Bool) :
    r.legs.logs.map Leg.beats = (Role.mk r.rank r.w win).legs.logs.map Leg.beats := by
  suffices ∀ r : Role, r.Ok → r.legs.logs.map Leg.beats = (Role.mk r.rank r.w true).legs.logs.map Leg.beats from
    (this r ok).trans (this ⟨r.rank,r.w,win⟩ ok).symm
  refine fun r ok => Role.Ok.each (P := fun r => r.legs.logs.map Leg.beats = (Role.mk r.rank r.w true).legs.logs.map Leg.beats) ?_ ok
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  refine ⟨⟨?_,?_,?_,?_⟩,?_,?_,?_,?_⟩ <;> intro win <;> cases win <;> by_reduction
end

theorem role_eq (cta : t.1.val = t'.1.val) (warp : t.2.val / 32 = t'.2.val / 32) :
    rank t = rank t' ∧ kind t = kind t' ∧ pair t = pair t' := by simp [rank,kind,pair,cta,warp]

/-- The meetings of a body and of a turn's end. -/
theorem body_beats (r : Role) (tid z i k : Nat) : beats ((r.nest ℓ tid z).body i k) =
    (if r.w < 4 ∧ k = 1 then r.legs.early.beats else if k+1 < r.bodies ℓ then r.legs.more.beats
      else r.legs.final.beats).map (⟨1,i,1,k,·⟩) := by
  simp only [Role.nest,Role.early,decide_eq_true_eq]
  by_cases a : r.w < 4 ∧ k = 1
  · rw [ite_eq_left a,ite_eq_left a,Leg.beats_slots]
  rw [ite_eq_right a,ite_eq_right a]
  by_cases b : k+1 < r.bodies ℓ
  · rw [ite_eq_left b,ite_eq_left b,Leg.beats_slots]
  · rw [ite_eq_right b,ite_eq_right b,Leg.beats_slots]

theorem after_beats (r : Role) (tid z i : Nat) : beats ((r.nest ℓ tid z).after i) =
    (if i+1 < turns ℓ z then r.legs.after.beats else r.legs.last.beats).map (⟨1,i,2,0,·⟩) := by
  simp only [Role.nest]
  by_cases b : i+1 < turns ℓ z
  · rw [ite_eq_left b,ite_eq_left b,Leg.beats_slots]
  · rw [ite_eq_right b,ite_eq_right b,Leg.beats_slots]

theorem beats_eq (cta : t.1.val = t'.1.val) (warp : t.2.val / 32 = t'.2.val / 32) : beats (tape t win) = beats (tape t' win') := by
  obtain ⟨er,ek,ep⟩ := role_eq cta warp
  have legs := (Host.kind_role t win).beats win'
  simp only [Legs.logs,List.map_cons,List.map_nil,List.cons.injEq,and_true,role] at legs
  obtain ⟨l0,l1,l2,l3,l4,l5,l6,l7⟩ := legs
  unfold tape
  apply Nest.beats_eq
  · simp only [Role.nest,ep]
  · simp only [Role.nest,Role.bodies,role,ek]; rfl
  · simp only [Role.nest,role,← er,← ek,Leg.beats_slots,l0]
  · intro i; simp only [Role.nest,role,← er,← ek,Leg.beats_slots,l1]
  · intro i k; simp only [body_beats,role,← er,← ek,l2,l3,l4]; rfl
  · intro i; simp only [after_beats,role,← er,← ek,← ep,l5,l6]
  · simp only [Role.nest,role,← er,← ek,← ep,Leg.beats_slots,l7]

/-- What meets the warp is firm, and does not depend on the lane. -/
theorem call_firm {ℓ : KLaunch} {rank tid tid' z i k p : Nat} {x x' : Nat → Nat} (yes : (call ℓ rank tid z i k x p).mask.isSome)
    (warp : tid / 32 = tid' / 32) : firm (call ℓ rank tid z i k x p) ∧ call ℓ rank tid z i k x p = call ℓ rank tid' z i k x' p := by
  revert yes
  by_lines intro yes; first | (cases yes; done) | exact ⟨rfl,rfl⟩ | (rw [← warp]; exact ⟨rfl,rfl⟩)

/-- **The lanes of a warp meet at the same lines with the same operands.** -/
theorem same_beats (n : Reckoned) (h : Host ℓ) (cta : t.1.val = t'.1.val) (warp : t.2.val / 32 = t'.2.val / 32) (m : Nat) (c : Slot)
    (hc : ((tape t win).filter Slot.meets)[m]? = some c) :
    ∃ c' : Slot, ((tape t' win').filter Slot.meets)[m]? = some c' ∧ c.spot = c'.spot ∧ c.Matches c' := by
  have eq := congrArg (·[m]?) (beats_eq (win := win) (win' := win') cta warp)
  simp only [beats,List.getElem?_map,hc,Option.map_some] at eq
  obtain ⟨c',hc',spot⟩ := Option.map_eq_some_iff.mp eq.symm
  refine ⟨c',hc',spot.symm,congrArg Spot.pc spot.symm,?_⟩
  obtain ⟨mem,meets⟩ := List.mem_filter.mp (List.mem_of_getElem? hc)
  obtain ⟨mem',meets'⟩ := List.mem_filter.mp (List.mem_of_getElem? hc')
  have call := (tape_call n h mem).resolve_left fun no => by simp [Slot.meets,no] at meets
  have call' := (tape_call n h mem').resolve_left fun no => by simp [Slot.meets,no] at meets'
  obtain ⟨er,ek,ep⟩ := role_eq cta warp
  have mask (s : State) : (callAt t c.spot (data s)).mask.isSome := (Slot.call_meets (call s)).trans meets
  have whole (s s' : State) : callAt t' c'.spot (data s') = callAt t c.spot (data s) := by
    rw [spot,callAt,callAt]
    have := (call_firm (mask s) warp (x' := data s')).2
    simp only [← er,← ep,stepAt,Role.bodies,role,← ek]
    exact this.symm
  refine ⟨callAt t c.spot (data {}),(call_firm (mask _) rfl (x' := data {})).1,fun s => ⟨?_,?_⟩⟩
  · obtain ⟨j,hj,e⟩ := Option.bind_eq_some_iff.mp (call s)
    refine ⟨j,hj,e.trans (congrArg some ?_)⟩
    exact (call_firm (mask s) rfl).2
  · obtain ⟨j,hj,e⟩ := Option.bind_eq_some_iff.mp (call' s)
    exact ⟨j,hj,e.trans (congrArg some (whole _ _))⟩

end Lachesis.Fp4
