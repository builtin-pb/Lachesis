import Kernels.GemmFp4.Claim
import Kernels.GemmFp4.Rounds
import Kernels.GemmFp4.Target
import Proofs.Kit.Warp.Transfer

/-! # Register values in the packed scaling and rounding instructions -/
namespace Lachesis.GemmFp4.Elements
open Front Static Warp
open Flow (Term Valuation State)

/-! ## The code -/

/-- The line that writes a register of the arithmetic: `alpha` and its pair, the loaded numbers and their pairs, the products,
and each product's two halves with their rounded pair. -/
def home (d : Nat) : Option Nat :=
  if d = 130 then some 147 else if d = 654 then some 706 else
  if 685 ≤ d ∧ d < 717 then some 738 else if 717 ≤ d ∧ d < 733 then some (d+22) else
  if 738 ≤ d ∧ d < 754 then some (d+26) else
  if 754 ≤ d ∧ d < 802 then some (780 + 2*((d-754)/3) + (d-754)%3/2) else none

/-- The product of pair `P` of the strip's 16, and where its halves begin. -/
def product (P : Nat) : Nat := 741 + 4*(P/4) - P%4
def halved (P : Nat) : Nat := 754 + 3*(753 - product P)

/-- The four lines of pair `P`. -/
def paired (P : Nat) : List (Nat × Instr Nat) :=
  [(754-P,.alu (.pack 32) (732-P) [.reg (685+2*P),.reg (686+2*P)]),(product P + 26,.alu times2 (product P) [.reg 654,.reg (732-P)]),
   (780+2*(753-product P),.unpack 32 [halved P,halved P+1] (.reg (product P))),(781+2*(753-product P),.alu round2 (halved P+2) [.reg (halved P+1),.reg (halved P)])]

/-- The lines of a strip before its stores that every lane passes. -/
def sheet : List Nat := 738 :: (List.range' 739 16 ++ List.range' 764 48)

section
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
/-- **Each register has one line.** -/
theorem one_line : (text.program.body.zipIdx.all fun (l,p) => (Instr.dsts l.2).all fun d => (home d).all (· == p)) = true := by by_reduction
/-- The lines of the pairs, and `alpha`'s. -/
theorem pair_lines : (List.range 16).all (fun P => (paired P).all fun x => text.program.body[x.1]? == some (none,x.2)) = true := by by_reduction
theorem alpha_line : text.program.body[706]? = some (none,.alu (.pack 32) 654 [.reg 130,.reg 130]) := by by_reduction

noncomputable def _root_.Lachesis.GemmFp4.Role.sheeted (r : Role) : Bool := decide (4 ≤ r.w) ||
  ([r.legs.more,r.legs.final,r.legs.early].all fun l => sheet.all fun q => l.log.any (·.pc == q)) &&
  ([147,706].all fun q => r.legs.head.log.any (·.pc == q)) && r.legs.logs.tail.all fun l => l.log.all fun a => a.pc != 147 && a.pc != 706

theorem _root_.Lachesis.GemmFp4.Role.Ok.sheeted {r : Role} (ok : r.Ok) : r.sheeted = true := by
  by_roles ok
end

variable {ℓ : KLaunch} {runs : Thread ℓ → List (StepOut Loc)} {t : Thread ℓ} {win : Bool} {p q : Spot} {i k m n d : Nat}

variable {X : Flow.Tape ((ℓ.prog text.program).env t) (runs t)}
  (trace : ∀ (m : Nat) (c : Slot), (tape t (wins ℓ t))[m]? = some c → c.At ((ℓ.prog text.program).env t) (X.st m) ∧ c.Good X m)

set_option maxRecDepth 8000
set_option maxHeartbeats 3800000

/-! ## Places passed, with a call or without -/

/-- A place of the tape. -/
def On (t : Thread ℓ) (win : Bool) (p : Spot) : Prop := ∃ c ∈ tape t win, c.spot = p

/-- Record `m` of thread `t` is of place `p`. -/
def Passed (t : Thread ℓ) (p : Spot) (m : Nat) : Prop :=
  ∃ c, (tape t (wins ℓ t))[m]? = some c ∧ c.spot = p

theorem on_iff : On t win p ↔ ∃ o, ∃ c ∈ tape t win, c.spot = p ∧ c.op = o :=
  ⟨fun ⟨c,h,e⟩ => ⟨_,c,h,e,rfl⟩,fun ⟨_,c,h,e,_⟩ => ⟨c,h,e⟩⟩

/-- An epilogue lane passes the arithmetic's lines in every strip, and `alpha`'s two lines in its head only. -/
theorem on_sheet (low : kind t < 4) (hi : i < turns ℓ (pair t)) (hk : k < 8) (hq : n ∈ sheet) : On t win ⟨1,i,1,k,n⟩ := by
  have S := (Contract.kind_role t win).sheeted
  simp only [Role.sheeted,Bool.or_eq_true,Bool.and_eq_true,List.all_cons,List.all_nil,Bool.and_true,decide_eq_true_eq] at S
  obtain ⟨⟨⟨mo,fi,ea⟩,_⟩,_⟩ := S.resolve_left (show ¬4 ≤ kind t by omega)
  have body : (((role t win).bodyLeg ℓ k).log.any (·.pc == n)) = true := by
    unfold Role.bodyLeg; split_ifs <;> [exact List.all_eq_true.mp ea n hq; exact List.all_eq_true.mp mo n hq; exact List.all_eq_true.mp fi n hq]
  obtain ⟨a,ha,e⟩ := List.any_eq_true.mp body
  obtain rfl := beq_iff_eq.mp e
  exact on_iff.mpr ⟨a.op,tape_iff.mpr (.inr (.inl ⟨i,hi,.inr (.inl ⟨k,by rw [Role.bodies,ite_eq_left (show (role t win).w < 4 from low)]; exact hk,a,ha,rfl,rfl⟩)⟩))⟩

theorem on_alpha (low : kind t < 4) (hq : n ∈ [147,706]) : On t win p ∧ p.pc = n ↔ p = ⟨0,0,0,0,n⟩ := by
  have S := (Contract.kind_role t win).sheeted
  simp only [Role.sheeted,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at S
  obtain ⟨⟨_,head⟩,rest⟩ := S.resolve_left (show ¬4 ≤ kind t by omega)
  constructor
  · rintro ⟨⟨c,hc,rfl⟩,pc⟩
    obtain ⟨l,_,S,a,ha,_,_,_,rfl⟩ := tape_slot hc
    simp only [Entry.slot,(S.one a.pc).1] at pc ⊢
    cases S with
    | head => rw [pc]
    | _ =>
      have := List.all_eq_true.mp (List.all_eq_true.mp rest _ (by simp [Legs.logs])) a ha
      rw [pc] at this; revert this; clear * - hq; revert hq; simp; omega
  · rintro rfl
    obtain ⟨a,ha,e⟩ := List.any_eq_true.mp (List.all_eq_true.mp head n hq)
    obtain rfl := beq_iff_eq.mp e
    exact ⟨on_iff.mpr ⟨a.op,tape_iff.mpr (.inl ⟨a,ha,rfl,rfl⟩)⟩,rfl⟩

namespace Passed

theorem before (b : Passed t p m) (on : On t (wins ℓ t) q) (lt : q < p) : ∃ n < m, Passed t q n := by
  obtain ⟨c,mem,rfl⟩ := on
  obtain ⟨c',hc',rfl⟩ := b
  obtain ⟨n,hc⟩ := List.mem_iff_getElem?.mp mem
  have less := (sorted_index (tape_sorted _ _) hc hc').1.mp lt
  exact ⟨n,less,c,hc,rfl⟩

include trace
/-- Its step. -/
theorem step (a : Passed t p m) : ∃ r, Valid ((ℓ.prog text.program).env t) (X.st m) r (X.st (m+1)) ∧ r.fails = false ∧ (X.st m).pc = p.pc := by
  obtain ⟨c,hc,rfl⟩ := a
  obtain ⟨at_,r,_,valid,ok,_⟩ := trace m c hc
  exact ⟨r,valid,ok,at_.1⟩

/-- **A register keeps what its one line gave it.** -/
theorem kept (a : Passed t p m) (b : Passed t q n) (lt : p < q) (one : home d = some p.pc)
    (alone : ∀ o, On t (wins ℓ t) o → p < o → o < q → o.pc ≠ p.pc) : (X.st n).regs d = (X.st (m+1)).regs d := by
  obtain ⟨c,hc,rfl⟩ := a
  obtain ⟨c',hc',rfl⟩ := b
  have less := (sorted_index (tape_sorted _ _) hc hc').1.mp lt
  suffices go : ∀ j, m+1 ≤ j → j ≤ n → (X.st j).regs d = (X.st (m+1)).regs d from go n less le_rfl
  intro j lo
  induction j,lo using Nat.le_induction with
  | base => exact fun _ => rfl
  | succ j lo ih =>
    intro hi
    have bound := (List.getElem?_eq_some_iff.mp hc').1
    let o := (tape t (wins ℓ t))[j]'(by omega)
    have ho : (tape t (wins ℓ t))[j]? = some o := List.getElem?_eq_getElem (by omega)
    have here : Passed t o.spot j := ⟨o,ho,rfl⟩
    obtain ⟨r,valid,ok,pc⟩ := here.step trace
    obtain ⟨g,i,site,f⟩ := stepFacts valid
    refine (f.regs d fun w => ?_).trans (ih (by omega))
    have line := List.all_eq_true.mp one_line ((g,i),(X.st j).pc) (List.mk_mem_zipIdx_iff_getElem?.2 site)
    have := List.all_eq_true.mp line d w
    rw [one,pc] at this
    exact alone o.spot ⟨o,List.mem_of_getElem? ho,rfl⟩ ((sorted_index (tape_sorted _ _) hc ho).1.mpr (by omega)) ((sorted_index (tape_sorted _ _) ho hc').1.mpr (by omega)) (beq_iff_eq.mp this).symm

/-- A computation had its operands and left a value its operation gives. -/
theorem gave (a : Passed t p m) {op : AluOp} {args : List (Src Nat)} (site : text.program.body[p.pc]? = some (none,.alu op d args)) :
    ∃ xs n, args.mapM ((X.st m).val ((ℓ.prog text.program).env t)) = some xs ∧ op.gives xs n = true ∧ (X.st (m+1)).regs d = some n := by
  obtain ⟨r,valid,ok,pc⟩ := a.step trace
  obtain ⟨_,pick,step⟩ := Flow.took (by rw [pc]; exact site) rfl valid
  simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.guard_eq_some',Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step
  obtain ⟨xs,hxs,_,⟨_,ok⟩,_,eq⟩ := step
  exact ⟨xs,pick.num 0,hxs,ok,by rw [← eq]; simp [TState.set,TState.adv]⟩

/-- A word taken apart. -/
theorem parted (a : Passed t p m) {d₀ d₁ x : Nat} (ne : d₀ ≠ d₁) (site : text.program.body[p.pc]? = some (none,.unpack 32 [d₀,d₁] (.reg x))) :
    ∃ n, (X.st m).regs x = some n ∧ (X.st (m+1)).regs d₀ = some (bits n 0 32) ∧ (X.st (m+1)).regs d₁ = some (bits n 32 32) := by
  obtain ⟨r,valid,ok,pc⟩ := a.step trace
  obtain ⟨_,_,step⟩ := Flow.took (by rw [pc]; exact site) rfl valid
  simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step
  obtain ⟨n,hn,_,eq⟩ := step
  exact ⟨n,hn,by rw [← eq]; simp [TState.set,TState.adv,ne],by rw [← eq]; simp [TState.set,TState.adv]⟩

end Passed

/-- The registers of a pair and their lines. -/
theorem homes : ∀ P < 16, home (685+2*P) = some 738 ∧ home (686+2*P) = some 738 ∧ home (732-P) = some (754-P) ∧ home (product P) = some (product P + 26) ∧
    home (halved P) = some (780+2*(753-product P)) ∧ home (halved P+1) = some (780+2*(753-product P)) ∧ home (halved P+2) = some (781+2*(753-product P)) := by decide +kernel
theorem passed_lines : ∀ P < 16, 754-P ∈ sheet ∧ product P + 26 ∈ sheet ∧ 780+2*(753-product P) ∈ sheet ∧ 781+2*(753-product P) ∈ sheet ∧
    739 ≤ 754-P ∧ product P ≤ 753 ∧ 738 ≤ product P := by decide +kernel

include trace in
/-- **Each half of a stored word** is the loaded number times `alpha`, rounded: `m₀` is the record of the strip's load, `m₁` of `alpha`'s. -/
theorem half_word (low : kind t < 4) (hi : i < turns ℓ (pair t)) (hk : k < 8) (late : 812 ≤ q.pc) (at_ : q = ⟨1,i,1,k,q.pc⟩) (B : Passed t q n) {P h : Nat}
    (hP : P < 16) (hh : h < 2) : ∃ m₀ m₁ x a w, Passed t ⟨1,i,1,k,738⟩ m₀ ∧ Passed t ⟨0,0,0,0,147⟩ m₁ ∧
      (X.st (m₀+1)).regs (685+2*P+h) = some x ∧ (X.st (m₁+1)).regs 130 = some a ∧
      (X.st n).regs (halved P+2) = some w ∧ Scaled x a (bits w (16*h) 16) := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := homes P hP
  obtain ⟨s2,s3,s4,s6,b1,b2,b3⟩ := passed_lines P hP
  have form := List.all_eq_true.mp pair_lines P (List.mem_range.mpr hP)
  simp only [paired,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true,beq_iff_eq] at form
  obtain ⟨f2,f3,f4,f6⟩ := form
  -- a line of the strip, and its registers later in it
  have line {l : Nat} (hl : l ∈ sheet) (lt : l < q.pc) : ∃ m, Passed t ⟨1,i,1,k,l⟩ m := by
    obtain ⟨m,_,a⟩ := B.before (on_sheet low hi hk hl) (by rw [at_,Spot.lt_def]; dsimp only; omega)
    exact ⟨m,a⟩
  have hold {l l' m m' d : Nat} (a : Passed t ⟨1,i,1,k,l⟩ m) (b : Passed t ⟨1,i,1,k,l'⟩ m') (lt : l < l') (one : home d = some l) :=
    Passed.kept trace a b (by rw [Spot.lt_def]; dsimp only; omega) one fun o _ lo hi => by rw [Spot.lt_def] at lo hi; dsimp only at lo hi ⊢; omega
  obtain ⟨m₀,A0⟩ := line (l := 738) (by decide) (by omega)
  obtain ⟨m2,A2⟩ := line s2 (by omega)
  obtain ⟨m3,A3⟩ := line s3 (by omega)
  obtain ⟨m4,A4⟩ := line s4 (by omega)
  obtain ⟨m6,A6⟩ := line s6 (by omega)
  -- alpha and its pair
  obtain ⟨m5,_,A5⟩ := B.before (((on_alpha low (n := 706) (by decide)).mpr rfl).1) (by rw [at_,Spot.lt_def]; dsimp only; omega)
  obtain ⟨m₁,_,A1⟩ := A5.before (((on_alpha low (n := 147) (by decide)).mpr rfl).1) (by rw [Spot.lt_def]; dsimp only; omega)
  have once {l : Nat} (hl : l ∈ [147,706]) : ∀ o, On t (wins ℓ t) o → (⟨0,0,0,0,l⟩ : Spot) < o → o.pc ≠ l := fun o on lt e => by
    rw [(on_alpha low hl).mp ⟨on,e⟩] at lt; exact Spot.irrefl _ lt
  have k1 := Passed.kept trace A1 A5 (by rw [Spot.lt_def]; dsimp only; omega) (d := 130) rfl fun o on lo _ => once (by decide) o on lo
  have k5 := Passed.kept trace A5 A3 (by rw [Spot.lt_def]; dsimp only; omega) (d := 654) rfl fun o on lo _ => once (by decide) o on lo
  obtain ⟨_,pa,v5,g5,r5⟩ := Passed.gave trace A5 alpha_line
  obtain ⟨a,a',ha,ha',rfl⟩ := Warp.mapM_two v5
  obtain rfl := Option.some.inj (ha.symm.trans ha')
  -- the pair, the product, its halves and the word
  obtain ⟨_,px,v2,g2,r2⟩ := Passed.gave trace A2 f2
  obtain ⟨x₀,x₁,hx₀,hx₁,rfl⟩ := Warp.mapM_two v2
  obtain ⟨_,pr,v3,g3,r3⟩ := Passed.gave trace A3 f3
  obtain ⟨_,_,hy₀,hy₁,rfl⟩ := Warp.mapM_two v3
  obtain ⟨_,hy,r40,r41⟩ := Passed.parted trace A4 (by omega) f4
  obtain ⟨_,w,v6,g6,r6⟩ := Passed.gave trace A6 f6
  obtain ⟨_,_,hz₁,hz₀,rfl⟩ := Warp.mapM_two v6
  simp only [TState.val] at ha hx₀ hx₁ hy₀ hy₁ hz₀ hz₁
  rw [k5,r5] at hy₀; cases hy₀
  rw [hold A2 A3 (by omega) h2,r2] at hy₁; cases hy₁
  rw [hold A3 A4 (by omega) h3,r3] at hy; cases hy
  rw [hold A4 A6 (by omega) h4,r40] at hz₀; cases hz₀
  rw [hold A4 A6 (by omega) h5,r41] at hz₁; cases hz₁
  rw [hold A0 A2 (by omega) h0] at hx₀
  rw [hold A0 A2 (by omega) h1] at hx₁
  rw [k1] at ha
  obtain rfl : pa = cat 32 a a := beq_iff_eq.mp g5
  obtain rfl : px = cat 32 x₁ x₀ := beq_iff_eq.mp g2
  have both := products g3
  have ends := halves g6
  have B' : Passed t ⟨1,i,1,k,q.pc⟩ n := at_ ▸ B
  have out := (hold A6 B' (by omega) h6).trans r6
  rcases (show h = 0 ∨ h = 1 by omega) with rfl | rfl
  · exact ⟨m₀,m₁,x₀,a,w,A0,A1,hx₀,ha,out,_,both.1,ends.1⟩
  · exact ⟨m₀,m₁,x₁,a,w,A0,A1,by rw [← hx₁]; congr 1; omega,ha,out,_,both.2,ends.2⟩

end Lachesis.GemmFp4.Elements
