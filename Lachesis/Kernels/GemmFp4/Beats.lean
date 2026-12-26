import Proofs.Kit.Warp.Later
import Kernels.GemmFp4.Read

/-! # Lanes of one warp meet alike

The lanes of a warp differ in their number and in whether the elections pick them. Neither changes the lines at which they
meet, nor what they offer there. -/
namespace Lachesis.Static
open Flow Warp
def Slot.meets (c : Slot) : Bool := c.op.any (·.mask.isSome)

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

end Lachesis.Static

namespace Lachesis.GemmFp4
open Front Static Warp
open Flow (Term Valuation State)

variable {ℓ : KLaunch} {t t' : Thread ℓ} {win win' : Bool}

section
set_option maxRecDepth 100000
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
  have legs := (Contract.kind_role t win).beats win'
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


variable {c : Slot} {s z : State} {r : StepOut Loc} {env : Env Reg Loc} {i : Instr Reg}

/-- Substitution preserves whether the instruction meets. -/
theorem made_meets (eq : c.call s = some i) : c.meets = i.mask.isSome := by
  obtain ⟨j,op,hm⟩ := Option.bind_eq_some_iff.mp eq
  simp only [Slot.meets,op,Option.any_some]
  unfold made at hm
  revert hm
  fun_cases carry (Term.eval c.ρ) (shut c.ρ s) j <;> intro hm <;>
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,reduceCtorEq] at hm
  all_goals try cases_type* Exists And
  all_goals subst_vars
  all_goals rfl

theorem slot_meets (at_ : c.At env s) (valid : Valid env s r z) :
    z.meets = s.meets + c.meets.toNat := by
  have at_ := at_.2
  cases op : c.op with
  | none =>
    simp only [op] at at_
    have met := (next_meets (Or.inl valid)).1
    rw [at_.2 _ _ valid] at met
    simpa [MeetR,Slot.meets,op] using met
  | some j =>
    simp only [op] at at_
    obtain ⟨_,i,_,hm,iff⟩ := at_
    have made_i : c.call s = some i := by rw [Slot.call,op]; exact hm
    obtain ⟨told,pick,step⟩ := (iff r z).mp valid
    have facts := instr_facts (g := none) rfl step
    rw [made_meets made_i,facts.meets]
    cases e : i.mask.isSome <;> simp [Guard.eval]

theorem beats_count {rs : List (StepOut Loc)} {x : Flow.Tape env rs}
    {τ : List Slot} {m : Nat} (follows : Follows x 0 τ (fun s => s.pc = text.program.body.length))
    (le : m ≤ τ.length) (prior : ∀ j < m, ∀ a, τ[j]? = some a → a.Good x j) :
    (x.st m).meets = (beats (τ.take m)).length := by
  induction m with
  | zero => rw [x.start]; rfl
  | succ m ih =>
    have pre := fun j (lt : j < m) => prior j (by omega)
    have hit := List.getElem?_eq_getElem (show m < τ.length from le)
    have at_ := follows.1 m _ hit (by simpa only [Nat.zero_add] using pre)
    rw [Nat.zero_add] at at_
    obtain ⟨_,_,v,_⟩ := prior m (by omega) _ hit
    rw [slot_meets at_ v,ih (by omega) pre,List.take_add_one,hit,beats_append,List.length_append]
    cases h : τ[m].meets <;> simp [beats,h]

theorem beat_at {τ : List Slot} {m : Nat} (hit : τ[m]? = some c) (met : c.meets) :
    (beats τ)[(beats (τ.take m)).length]? = some c.spot := by
  have list := congrArg beats (List.take_append_drop (m+1) τ).symm
  rw [List.take_add_one,hit,beats_append,beats_append,List.append_assoc] at list
  rw [list,List.getElem?_append_right (le_refl _),Nat.sub_self]
  simp [beats,met]

end Lachesis.GemmFp4
#print axioms Lachesis.GemmFp4.beats_eq
