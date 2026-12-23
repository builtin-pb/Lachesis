import Proofs.Snapshot.Fp4Gemm.Words
import Proofs.Snapshot.Fp4Gemm.Static.Normal

/-! # Every thread's tape

`Role.nest` puts a role's legs together: turn by turn, step by step, each at its numbers. What the legs leave in the registers
is what the next leg starts from, by the short lists of equations below. -/
namespace Lachesis.Fp4
open Front Static Project
open Flow (Term Valuation State)
open Flow.Term

/-- Turns of the inner loop: steps, or the epilogue's eight strips. -/
def Role.bodies (ℓ : KLaunch) (r : Role) : Nat := if r.w < 4 then 8 else steps ℓ

/-- The epilogue's second strip, after which the accumulator is free. -/
def Role.early (r : Role) (k : Nat) : Bool := decide (r.w < 4 ∧ k = 1)

noncomputable def Role.nest (ℓ : KLaunch) (r : Role) (tid z : Nat) : Nest where
  turns := turns ℓ z
  steps := r.bodies ℓ
  head := r.legs.head.slots (⟨0,0,0,0,·⟩) (r.config false true false) (rho ℓ r.rank r.w tid z 0 0)
  before i := r.legs.before.slots (⟨1,i,0,0,·⟩) (r.config false true false) (rho ℓ r.rank r.w tid z i 0)
  body i k :=
    if r.early k then r.legs.early.slots (⟨1,i,1,k,·⟩) (r.config false true true) (rho ℓ r.rank r.w tid z i k)
    else if k+1 < r.bodies ℓ then r.legs.more.slots (⟨1,i,1,k,·⟩) (r.config false true false) (rho ℓ r.rank r.w tid z i k)
    else r.legs.final.slots (⟨1,i,1,k,·⟩) (r.config false false false) (rho ℓ r.rank r.w tid z i k)
  after i :=
    if i+1 < turns ℓ z then r.legs.after.slots (⟨1,i,2,0,·⟩) (r.config false true false) (rho ℓ r.rank r.w tid z i (r.bodies ℓ))
    else r.legs.last.slots (⟨1,i,2,0,·⟩) (r.config true true false) (rho ℓ r.rank r.w tid z i (r.bodies ℓ))
  tail := r.legs.tail.slots (⟨2,turns ℓ z,0,0,·⟩) (r.config true true false) (rho ℓ r.rank r.w tid z (turns ℓ z) 0)

/-! ## What is left to show -/

abbrev Pairs := List (Term × Term)

/-- Variables that no turn changes, and those that no step does. -/
def still (v : Nat) : Bool := decide (v < 18)
def steady (v : Nat) : Bool := decide (v < 24 ∨ v = V.u ∨ v = V.v)

/-- What the registers' equations at the cuts come to, in the order head, before, more, early, final, after, last. -/
def Legs.crossings (g : Legs) : Option (List Pairs) :=
  [weigh still g.head.regs g.top.regs,weigh steady g.before.regs g.inner.regs,weigh steady g.more.regs g.inner.regs,
   weigh steady g.early.regs g.inner.regs,weigh steady g.final.regs g.mid.regs,weigh still g.after.regs g.top.regs,
   weigh still g.last.regs g.bottom.regs].mapM id

/-- What the legs' branches assume, in the order head, before, more, early, final, tail; a turn's end assumes nothing. -/
def Legs.facts (g : Legs) : List (List (Term × Bool)) :=
  [g.head.owed.facts,g.before.owed.facts,g.more.owed.facts,g.early.owed.facts,g.final.owed.facts,g.tail.owed.facts]

/-- The legs meet at their cuts, and rename only what `headNames` and `turnNames` list. -/
def Legs.joined (r : Role) (g : Legs) : Bool :=
  g.more.next == g.inner.pc && g.early.next == g.inner.pc && g.after.next == g.top.pc && g.tail.next == 885 &&
  g.after.owed.facts.isEmpty && g.last.owed.facts.isEmpty &&
  g.before.owed.cuts.isEmpty && g.more.owed.cuts.isEmpty && g.early.owed.cuts.isEmpty && g.final.owed.cuts.isEmpty &&
  g.tail.owed.cuts.isEmpty &&
  g.head.owed.cuts.all (headNames r).contains && g.after.owed.cuts.all (turnNames r false).contains &&
  g.last.owed.cuts.all (turnNames r true).contains

/-- Split a role into the sixteen. -/
theorem Role.Ok.each {P : Role → Prop} (h : ∀ rank ∈ [0,1], ∀ w ∈ [0,1,4,5], ∀ win, P ⟨rank,w,win⟩) {r : Role} (ok : r.Ok) :
    P r := by
  obtain ⟨rank,w,win⟩ := r
  exact h rank (by have := ok.1; simp only at this; simp only [List.mem_cons,List.not_mem_nil,or_false]; omega) w ok.2 win

set_option maxRecDepth 100000 in
theorem Role.Ok.joined {r : Role} (ok : r.Ok) : r.legs.joined r = true := by
  refine Role.Ok.each (P := fun r => r.legs.joined r = true) ?_ ok
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  refine ⟨⟨?_,?_,?_,?_⟩,?_,?_,?_,?_⟩ <;> intro win <;> cases win <;> by_reduction

section
set_option maxRecDepth 100000
noncomputable def crossed5 := normal% Legs.r0w5e.crossings.getD []
noncomputable def crossed04 := normal% Legs.r0w4e.crossings.getD []
noncomputable def crossed14 := normal% Legs.r1w4e.crossings.getD []
noncomputable def crossed0 := normal% Legs.r0w0e.crossings.getD []
noncomputable def facts5 := normal% Legs.r0w5e.facts
noncomputable def facts04 := normal% Legs.r0w4e.facts
noncomputable def facts0 := normal% Legs.r0w0e.facts
noncomputable def facts1 := normal% Legs.r0w1e.facts

noncomputable def Role.crossed (r : Role) : List Pairs :=
  if r.w = 5 then crossed5 else if r.w = 4 then if r.rank = 0 then crossed04 else crossed14 else crossed0
noncomputable def Role.facts (r : Role) : List (List (Term × Bool)) :=
  if r.w = 5 then facts5 else if r.w = 4 then if r.rank = 0 then facts04 else facts5 else if r.w = 0 then facts0 else facts1

/-- Each list is among another's. -/
def within : Option (List Pairs) → List Pairs → Bool
  | some l, l' => l.length == 7 && l'.length == 7 && (l.zip l').all fun (a,b) => a.all b.contains
  | none, _ => false

theorem within.get {l l' : List Pairs} (h : within (some l) l' = true) (n : Nat) :
    (l.getD n []).all (l'.getD n []).contains = true := by
  simp only [within,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at h
  obtain ⟨⟨a,b⟩,h⟩ := h
  by_cases hn : n < 7
  · have := h (l[n]'(by omega),l'[n]'(by omega)) (List.mem_iff_getElem.mpr ⟨n,by simp [a,b,hn],by simp⟩)
    rwa [List.getD_eq_getElem _ _ (by omega),List.getD_eq_getElem _ _ (by omega),List.all_eq_true]
  · rw [List.getD_eq_default _ _ (by omega)]; rfl

theorem Role.Ok.crossed {r : Role} (ok : r.Ok) : within r.legs.crossings r.crossed = true ∧ r.legs.facts = r.facts := by
  constructor
  · refine Role.Ok.each (P := fun r => within r.legs.crossings r.crossed = true) ?_ ok
    simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    refine ⟨⟨?_,?_,?_,?_⟩,?_,?_,?_,?_⟩ <;> intro win <;> cases win <;> by_reduction
  refine Role.Ok.each (P := fun r => r.legs.facts = r.facts) ?_ ok
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  refine ⟨⟨?_,?_,?_,?_⟩,?_,?_,?_,?_⟩ <;> intro win <;> cases win <;> by_reduction
end

/-! ## The numbers at the cuts -/

/-- The equations of the cuts, at the numbers on their two sides. -/
structure Crosses (ℓ : KLaunch) (r : Role) (tid z : Nat) (l : List Pairs) : Prop where
  head : ∀ p ∈ l.getD 0 [], p.1.eval (rho ℓ r.rank r.w tid z 0 0) = p.2.eval (rho ℓ r.rank r.w tid z 0 0)
  before : ∀ i, ∀ p ∈ l.getD 1 [], p.1.eval (rho ℓ r.rank r.w tid z i 0) = p.2.eval (rho ℓ r.rank r.w tid z i 0)
  more : ∀ i k, k+1 < r.bodies ℓ → r.early k = false →
    ∀ p ∈ l.getD 2 [], p.1.eval (rho ℓ r.rank r.w tid z i k) = p.2.eval (rho ℓ r.rank r.w tid z i (k+1))
  early : ∀ i k, r.early k = true →
    ∀ p ∈ l.getD 3 [], p.1.eval (rho ℓ r.rank r.w tid z i k) = p.2.eval (rho ℓ r.rank r.w tid z i (k+1))
  final : ∀ i k, k+1 = r.bodies ℓ →
    ∀ p ∈ l.getD 4 [], p.1.eval (rho ℓ r.rank r.w tid z i k) = p.2.eval (rho ℓ r.rank r.w tid z i (k+1))
  after : ∀ i, ∀ p ∈ l.getD 5 [], p.1.eval (rho ℓ r.rank r.w tid z i (r.bodies ℓ)) = p.2.eval (rho ℓ r.rank r.w tid z (i+1) 0)
  last : ∀ i, ∀ p ∈ l.getD 6 [], p.1.eval (rho ℓ r.rank r.w tid z i (r.bodies ℓ)) = p.2.eval (rho ℓ r.rank r.w tid z (i+1) 0)

variable {ℓ : KLaunch} {r : Role} {tid z : Nat}

theorem Ranges.crosses (h : Ranges ℓ r tid z) : Crosses ℓ r tid z r.crossed := by
  obtain ⟨s0,s1⟩ := h.steps
  obtain ⟨rank,w,win⟩ := r
  obtain ⟨hr,hw⟩ := h.role
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr hw
  have ranks : rank = 0 ∨ rank = 1 := by omega
  clear h
  rcases hw with rfl | rfl | rfl | rfl
  any_goals rcases ranks with rfl | rfl
  all_goals
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;>
      simp only [Role.crossed,Role.bodies,Role.early,Nat.reduceEqDiff,Nat.reduceLT,ite_true,ite_false,one_ne_zero,
        crossed0,crossed5,crossed04,crossed14,List.getD_cons_zero,List.getD_cons_succ,List.forall_mem_cons,List.not_mem_nil,false_implies,
        implies_true,and_true,true_and,false_and,decide_eq_true_eq,decide_eq_false_iff_not,decide_false,forall_const]
  all_goals intros
  all_goals (repeat' apply And.intro) <;> first | contradiction | words

theorem tested (p : Prop) [Decidable p] : ((if p then 1 else 0) != 0) = decide p := by by_cases h : p <;> simp [h]

/-- The branches go as the legs assume. -/
structure Branches (ℓ : KLaunch) (r : Role) (tid z : Nat) (l : List (List (Term × Bool))) : Prop where
  head : ∀ p ∈ l.getD 0 [], (p.1.eval (rho ℓ r.rank r.w tid z 0 0) != 0) = p.2
  before : ∀ i, ∀ p ∈ l.getD 1 [], (p.1.eval (rho ℓ r.rank r.w tid z i 0) != 0) = p.2
  more : ∀ i k, k+1 < r.bodies ℓ → r.early k = false → ∀ p ∈ l.getD 2 [], (p.1.eval (rho ℓ r.rank r.w tid z i k) != 0) = p.2
  early : ∀ i k, r.early k = true → ∀ p ∈ l.getD 3 [], (p.1.eval (rho ℓ r.rank r.w tid z i k) != 0) = p.2
  final : ∀ i k, k+1 = r.bodies ℓ → ∀ p ∈ l.getD 4 [], (p.1.eval (rho ℓ r.rank r.w tid z i k) != 0) = p.2
  tail : ∀ i, ∀ p ∈ l.getD 5 [], (p.1.eval (rho ℓ r.rank r.w tid z i 0) != 0) = p.2

theorem Ranges.branches (h : Ranges ℓ r tid z) : Branches ℓ r tid z r.facts := by
  obtain ⟨s0,s1⟩ := h.steps
  have own := h.own
  obtain ⟨rank,w,win⟩ := r
  obtain ⟨hr,hw⟩ := h.role
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr hw
  have ranks : rank = 0 ∨ rank = 1 := by omega
  clear h
  rcases hw with rfl | rfl | rfl | rfl
  any_goals rcases ranks with rfl | rfl
  all_goals
    simp only [Nat.reduceEqDiff,ite_true,ite_false,OfNat.ofNat_ne_one] at own
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;>
      simp only [Role.facts,Role.bodies,Role.early,Nat.reduceEqDiff,Nat.reduceLT,ite_true,ite_false,one_ne_zero,
        facts0,facts1,facts5,facts04,List.getD_cons_zero,List.getD_cons_succ,List.forall_mem_cons,List.not_mem_nil,false_implies,
        implies_true,and_true,true_and,false_and,decide_eq_true_eq,decide_eq_false_iff_not,decide_false,forall_const]
  all_goals intros
  all_goals (repeat' apply And.intro) <;> first
    | contradiction
    | (simp only [Term.eval,at_w,at_steps,at_k,at_left,at_past,AluOp.apply,on_ne,on_signed,Cmp.test,decide_eq_true_eq,tested,
         decide_eq_false_iff_not,toInt_small (show Fp4.steps ℓ < 2^31 by omega)]
       first | omega | (unfold toInt; omega))

/-! ## The run -/

set_option maxRecDepth 100000 in
theorem size : 885 = program.body.length := by by_reduction

variable {L : Type} [DecidableEq L] {e : Env Nat L} {rs : List (StepOut L)}

/-- What a leg leaves is what the next one starts from. -/
theorem enter {keep : Nat → Bool} {ρ ρ' : Valuation} {b : Fields} {c : Cut} {xs l : Pairs} {next : Nat} {s : State}
    (h : s.pc = next ∧ s.fault = false ∧ FitsFields ρ b s) (pc : next = c.pc) (w : weigh keep b c.regs = some xs)
    (same : ∀ i, keep i → ρ i = ρ' i) (sub : xs.all l.contains = true) (nums : ∀ p ∈ l, p.1.eval ρ = p.2.eval ρ') : c.On ρ' s :=
  ⟨h.1.trans pc,h.2.1,(weigh.enters w same (fun p hp => nums p (List.contains_iff_mem.mp (List.all_eq_true.mp sub p hp))) h.2.2).holds⟩

theorem still_same {i j k k' : Nat} (v : Nat) (h : still v) : rho ℓ r.rank r.w tid z i k v = rho ℓ r.rank r.w tid z j k' v := by
  have : v < 18 := of_decide_eq_true h
  interval_cases v <;> simp only [rho]

theorem steady_same {i k k' : Nat} (v : Nat) (h : steady v) : rho ℓ r.rank r.w tid z i k v = rho ℓ r.rank r.w tid z i k' v := by
  rcases (of_decide_eq_true h : v < 24 ∨ v = 28 ∨ v = 29) with h | rfl | rfl
  · interval_cases v <;> simp only [rho]
  all_goals simp only [rho]

/-- The turns are those whose tile exists. -/
theorem Role.turn_iff {i : Nat} (hc : z < crowd ℓ) : i < turns ℓ z ↔ tileOf ℓ z i < count ℓ := by
  unfold turns tiles tileOf
  rw [← Nat.add_one_le_iff,Nat.le_div_iff_mul_le (by omega),Nat.add_mul]
  omega

/-- **Every thread passes its tape**, as long as each call's outcome is what the role says. -/
theorem Ranges.follows (h' : Ranges ℓ r tid z) (x : Trace e rs) (code : e.code = program.body)
    (window : r.rank * PTX.ctaSharedWindow = e.window) (start : Cut.On ⟨0,r.start⟩ (rho ℓ r.rank r.w tid z 0 0) (x.st 0)) :
    Follows x 0 (r.nest ℓ tid z).tape fun s => s.pc = program.body.length ∧ s.fault = false := by
  have d := h'.role.derived
  have j := h'.role.joined
  obtain ⟨inside,owing⟩ := h'.role.crossed
  have num := h'.crosses
  have bra := h'.branches
  rw [← owing] at bra
  simp only [Legs.facts] at bra
  obtain ⟨br0,br1,br2,br3,br4,br5⟩ := bra
  simp only [List.getD_cons_zero,List.getD_cons_succ] at br0 br1 br2 br3 br4 br5
  simp only [Legs.joined,Bool.and_eq_true,beq_iff_eq,List.isEmpty_iff] at j
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨j1,j2⟩,j3⟩,j4⟩,f1⟩,f2⟩,c1⟩,c2⟩,c3⟩,c4⟩,c5⟩,n1⟩,n2⟩,n3⟩ := j
  have here : 0 < turns ℓ z := by
    have := h'.place; have := h'.few; unfold turns tiles
    exact Nat.div_pos (by omega) (by omega)
  have some' : 0 < r.bodies ℓ := by have := h'.steps; unfold Role.bodies; split <;> omega
  have wide : ∀ i < turns ℓ z, tileOf ℓ z i < count ℓ := fun i hi => (Role.turn_iff h'.place.1).mp hi
  have names := h'.head_names
  generalize gen : r.legs = g at *
  simp only [derive,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at d
  obtain ⟨head,hhead,before,hbefore,more,hmore,final,hfinal,early,hearly,after,hafter,last,hlast,tail,htail,rfl⟩ := d
  simp only at j1 j2 j3 j4 f1 f2 c1 c2 c3 c4 c5 n1 n2 n3 br0 br1 br2 br3 br4 br5
  cases enters : Legs.crossings _ with
  | none => rw [enters] at inside; cases inside
  | some l =>
  rw [enters] at inside
  have sub := within.get inside
  simp only [Legs.crossings,List.mapM_cons,List.mapM_nil,id,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq] at enters
  obtain ⟨x0,w0,_,⟨x1,w1,_,⟨x2,w2,_,⟨x3,w3,_,⟨x4,w4,_,⟨x5,w5,_,⟨x6,w6,_,rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩ := enters
  have s0 := sub 0; have s1 := sub 1; have s2 := sub 2; have s3 := sub 3; have s4 := sub 4; have s5 := sub 5; have s6 := sub 6
  simp only [List.getD_cons_zero,List.getD_cons_succ] at s0 s1 s2 s3 s4 s5 s6
  have paid0 : ∀ {o : Owed} {ρ : Valuation}, o.cuts = [] → (∀ p ∈ o.facts, (p.1.eval ρ != 0) = p.2) → o.Paid ρ :=
    fun h g => ⟨g,by rw [h]; intro p hp; cases hp⟩
  have len : (885 : Nat) = e.code.length := by rw [code]; exact size
  rw [show (fun x => program.body[x]?) = (fun x => e.code[x]?) by rw [code]] at *
  refine Nest.follows
    (top := fun i s => if i < turns ℓ z then Cut.On ⟨head.next,rebind Role.top head.regs⟩ (rho ℓ r.rank r.w tid z i 0) s
      else Cut.On ⟨last.next,rebind Role.top last.regs⟩ (rho ℓ r.rank r.w tid z i 0) s)
    (inner := fun i k s => if k < r.bodies ℓ then Cut.On ⟨before.next,rebind Role.inner before.regs⟩ (rho ℓ r.rank r.w tid z i k) s
      else Cut.On ⟨final.next,rebind Role.inner final.regs⟩ (rho ℓ r.rank r.w tid z i k) s)
    ?_ (fun i (hi : i < turns ℓ z) k h => ?_) (fun i (hi : i < turns ℓ z) j (hj : j < r.bodies ℓ) k h => ?_)
    (fun i (hi : i < turns ℓ z) k h => ?_) fun k h => ?_
  · simp only [Role.nest,gen]
    refine (Leg.follows window len hhead ⟨br0,fun p hp => names p (List.contains_iff_mem.mp (List.all_eq_true.mp n1 p hp))⟩
      (fun _ => rfl) start).mono fun s h => ?_
    rw [ite_eq_left here]
    exact enter h rfl w0 still_same s0 num.head
  · simp only [Role.nest,gen] at h ⊢
    rw [ite_eq_left hi] at h
    refine (Leg.follows window len hbefore (paid0 c1 (br1 i)) (fun _ => rfl) h).mono fun s h => ?_
    rw [ite_eq_left some']
    exact enter h rfl w1 steady_same s1 (num.before i)
  · simp only [Role.nest,gen] at h ⊢
    rw [ite_eq_left hj] at h
    by_cases fast : r.early j = true
    · have next : j+1 < r.bodies ℓ := by
        have := of_decide_eq_true fast
        have : r.bodies ℓ = 8 := ite_eq_left this.1
        omega
      rw [ite_eq_left fast]
      refine (Leg.follows window len hearly (paid0 c3 (br3 i j fast)) (fun _ => rfl) h).mono fun s h => ?_
      rw [ite_eq_left next]
      exact enter h j2 w3 steady_same s3 (num.early i j fast)
    rw [ite_eq_right fast]
    by_cases next : j+1 < r.bodies ℓ
    · rw [ite_eq_left next]
      refine (Leg.follows window len hmore (paid0 c2 (br2 i j next (by simpa using fast))) (fun _ => rfl) h).mono fun s h => ?_
      rw [ite_eq_left next]
      exact enter h j1 w2 steady_same s2 (num.more i j next (by simpa using fast))
    have eq : j+1 = r.bodies ℓ := by omega
    rw [ite_eq_right next]
    refine (Leg.follows window len hfinal (paid0 c4 (br4 i j eq)) (fun _ => rfl) h).mono fun s h => ?_
    rw [ite_eq_right next]
    exact enter h rfl w4 steady_same s4 (num.final i j eq)
  · simp only [Role.nest,gen] at h ⊢
    rw [ite_eq_right (Nat.lt_irrefl _)] at h
    by_cases next : i+1 < turns ℓ z
    · rw [ite_eq_left next]
      have t := h'.turn_names (wide i hi) false (decide_eq_false (by have := wide _ next; omega)).symm (k := r.bodies ℓ)
      refine (Leg.follows window len hafter ⟨(by rw [f1]; intro p hp; cases hp),
        fun p hp => t p (List.contains_iff_mem.mp (List.all_eq_true.mp n2 p hp))⟩ (fun _ => rfl) h).mono fun s h => ?_
      rw [ite_eq_left next]
      exact enter h j3 w5 still_same s5 (num.after i)
    rw [ite_eq_right next]
    have t := h'.turn_names (wide i hi) true (decide_eq_true (by
      have := (Role.turn_iff (i := i+1) h'.place.1).not.mp next; omega)).symm (k := r.bodies ℓ)
    refine (Leg.follows window len hlast ⟨(by rw [f2]; intro p hp; cases hp),
      fun p hp => t p (List.contains_iff_mem.mp (List.all_eq_true.mp n3 p hp))⟩ (fun _ => rfl) h).mono fun s h => ?_
    rw [ite_eq_right next]
    exact enter h rfl w6 still_same s6 (num.last i)
  · simp only [Role.nest,gen] at h ⊢
    rw [ite_eq_right (Nat.lt_irrefl _)] at h
    exact (Leg.follows window len htail (paid0 c5 (br5 (turns ℓ z))) (fun _ => rfl) h).mono fun s h => ⟨h.1.trans (j4.trans size),h.2.1⟩

end Lachesis.Fp4
