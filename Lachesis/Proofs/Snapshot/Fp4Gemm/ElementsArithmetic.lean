import Proofs.Snapshot.Fp4Gemm.Static.Rounds
import Proofs.Snapshot.Fp4Gemm.Target
import Proofs.Snapshot.Fp4Gemm.StallSeats
import Proofs.Kit.Step

/-! # The epilogue's arithmetic

Behind the load of a strip (734), 32 numbers are packed in pairs, each pair is multiplied by `alpha`, taken apart, rounded to a
pair of `bf16` and stored. Every register of this code is written at one line of the program (`home`), so it holds at the store what
its line gave it (`kept`), and each half of a stored word is `Scaled` of the loaded number and `alpha` (`half_word`). -/
namespace Lachesis.Static

/-- The epilogue's product of two pairs of numbers, and of two numbers. -/
def times2 : AluOp := .flt .mul Float.f32 2 .rn false false
def times1 : AluOp := .flt .mul Float.f32 1 .rn false false

/-- **Each half of a product of pairs is its own numbers' product.** -/
theorem products {a₀ a₁ x₀ x₁ p : Nat} (g : times2.gives [cat 32 a₁ a₀,cat 32 x₁ x₀] p = true) :
    times1.gives [a₀,x₀] (bits p 0 32) = true ∧ times1.gives [a₁,x₁] (bits p 32 32) = true := by
  let r (a x : Nat) : Option Nat := Float.f32.round .rn false false (Float.Arith.mul.eval .rn [Float.f32.ex false a,Float.f32.ex false x])
  have small {a x e : Nat} (eq : r a x = some e) : e < 2^32 := Float.f32_round_lt eq
  have low (y x : Nat) : Float.f32.ex false (cat 32 y x / 2^(0*32)) = Float.f32.ex false x := by
    rw [← Float.f32_ex_mod,← Float.f32_ex_mod x]; congr 1; unfold cat; omega
  have high (y x : Nat) : Float.f32.ex false (cat 32 y x / 2^(1*32)) = Float.f32.ex false y := by
    rw [← Float.f32_ex_mod,← Float.f32_ex_mod y]; congr 1; unfold cat; omega
  have two : times2.lanes [cat 32 a₁ a₀,cat 32 x₁ x₀] = some (Float.f32,[r a₀ x₀,r a₁ x₁]) := by
    change some (Float.f32,[Float.f32.round .rn false false (Float.Arith.mul.eval .rn [Float.f32.ex false (cat 32 a₁ a₀ / 2^(0*32)),Float.f32.ex false (cat 32 x₁ x₀ / 2^(0*32))]),
      Float.f32.round .rn false false (Float.Arith.mul.eval .rn [Float.f32.ex false (cat 32 a₁ a₀ / 2^(1*32)),Float.f32.ex false (cat 32 x₁ x₀ / 2^(1*32))])]) = _
    rw [low,low,high,high]
  have one (a x : Nat) : times1.lanes [a,x] = some (Float.f32,[r a x]) := by
    change some (Float.f32,[Float.f32.round .rn false false (Float.Arith.mul.eval .rn [Float.f32.ex false (a / 2^(0*32)),Float.f32.ex false (x / 2^(0*32))])]) = _
    simp only [Nat.zero_mul,pow_zero,Nat.div_one]; rfl
  exact halved (f := Float.f32) (.inl ⟨_,_,_,_,_,_,rfl⟩) (.inl ⟨_,_,_,_,_,_,rfl⟩) (fun _ h => h.elim (fun h => small h) fun h => small h) two (one _ _) (one _ _) g
end Lachesis.Static

namespace Lachesis.Fp4.Elements
open Front Static Project Warp
open Flow (Term Valuation State)

/-! ## The code -/

/-- The line that writes a register of the arithmetic: `alpha` and its pair, the loaded numbers and their pairs, the products,
and each product's two halves with their rounded pair. -/
def home (d : Nat) : Option Nat :=
  if d = 141 then some 157 else if d = 653 then some 702 else
  if 684 ≤ d ∧ d < 716 then some 734 else if 716 ≤ d ∧ d < 732 then some (d+19) else
  if 737 ≤ d ∧ d < 753 then some (d+23) else
  if 753 ≤ d ∧ d < 801 then some (776 + 2*((d-753)/3) + (d-753)%3/2) else none

/-- The product of pair `P` of the strip's 16, and where its halves begin. -/
def product (P : Nat) : Nat := 740 + 4*(P/4) - P%4
def halved (P : Nat) : Nat := 753 + 3*(752 - product P)

/-- The four lines of pair `P`. -/
def paired (P : Nat) : List (Nat × Instr Nat) :=
  [(750-P,.alu (.pack 32) (731-P) [.reg (684+2*P),.reg (685+2*P)]),(product P + 23,.alu times2 (product P) [.reg 653,.reg (731-P)]),
   (776+2*(752-product P),.unpack 32 [halved P,halved P+1] (.reg (product P))),(777+2*(752-product P),.alu round2 (halved P+2) [.reg (halved P+1),.reg (halved P)])]

/-- The lines of a strip before its stores that every lane passes. -/
def sheet : List Nat := 734 :: (List.range' 735 16 ++ List.range' 760 48)

section
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
/-- **Each register has one line.** -/
theorem one_line : (program.body.zipIdx.all fun (l,p) => (Instr.dsts l.2).all fun d => (home d).all (· == p)) = true := by by_reduction
/-- The lines of the pairs, and `alpha`'s. -/
theorem pair_lines : (List.range 16).all (fun P => (paired P).all fun x => program.body[x.1]? == some (none,x.2)) = true := by by_reduction
theorem alpha_line : program.body[702]? = some (none,.alu (.pack 32) 653 [.reg 141,.reg 141]) := by by_reduction

noncomputable def _root_.Lachesis.Fp4.Role.sheeted (r : Role) : Bool := decide (4 ≤ r.w) ||
  ([r.legs.more,r.legs.final,r.legs.early].all fun l => sheet.all fun q => l.log.any (·.pc == q)) &&
  ([157,702].all fun q => r.legs.head.log.any (·.pc == q)) && r.legs.logs.tail.all fun l => l.log.all fun a => a.pc != 157 && a.pc != 702

theorem _root_.Lachesis.Fp4.Role.Ok.sheeted {r : Role} (ok : r.Ok) : r.sheeted = true := by
  by_roles ok
end

variable {ℓ : KLaunch} {E : Type} {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {v : View ℓ runs G} {live : Thread ℓ → Nat} {wins : Thread ℓ → Bool} {T : Tale v live wins} {t : Thread ℓ} {win : Bool} {p q : Spot} {i k m n d : Nat}
local notation "Eₜ" => Prog.env (ℓ.prog program) t

/-! ## Places passed, with a call or without -/

/-- A place of the tape. -/
def On (t : Thread ℓ) (win : Bool) (p : Spot) : Prop := ∃ c ∈ tape t win, c.spot = p

/-- Record `m` of thread `t` is of place `p`. -/
structure Passed (T : Tale v live wins) (t : Thread ℓ) (p : Spot) (m : Nat) : Prop where
  low : m < live t
  slot : ∃ c, (tape t (wins t))[m]? = some c ∧ c.spot = p

theorem on_iff : On t win p ↔ ∃ o, ∃ c ∈ tape t win, c.spot = p ∧ c.op = o :=
  ⟨fun ⟨c,h,e⟩ => ⟨_,c,h,e,rfl⟩,fun ⟨_,c,h,e,_⟩ => ⟨c,h,e⟩⟩

/-- An epilogue lane passes the arithmetic's lines in every strip, and `alpha`'s two lines in its head only. -/
theorem on_sheet (low : kind t < 4) (hi : i < turns ℓ (pair t)) (hk : k < 8) (hq : n ∈ sheet) : On t win ⟨1,i,1,k,n⟩ := by
  have S := (Host.kind_role t win).sheeted
  simp only [Role.sheeted,Bool.or_eq_true,Bool.and_eq_true,List.all_cons,List.all_nil,Bool.and_true,decide_eq_true_eq] at S
  obtain ⟨⟨⟨mo,fi,ea⟩,_⟩,_⟩ := S.resolve_left (show ¬4 ≤ kind t by omega)
  have body : (((role t win).bodyLeg ℓ k).log.any (·.pc == n)) = true := by
    unfold Role.bodyLeg; split_ifs <;> [exact List.all_eq_true.mp ea n hq; exact List.all_eq_true.mp mo n hq; exact List.all_eq_true.mp fi n hq]
  obtain ⟨a,ha,e⟩ := List.any_eq_true.mp body
  obtain rfl := beq_iff_eq.mp e
  exact on_iff.mpr ⟨a.op,tape_iff.mpr (.inr (.inl ⟨i,hi,.inr (.inl ⟨k,by rw [Role.bodies,ite_eq_left (show (role t win).w < 4 from low)]; exact hk,a,ha,rfl,rfl⟩)⟩))⟩

theorem on_alpha (low : kind t < 4) (hq : n ∈ [157,702]) : On t win p ∧ p.pc = n ↔ p = ⟨0,0,0,0,n⟩ := by
  have S := (Host.kind_role t win).sheeted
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

theorem before (b : Passed T t p m) (on : On t (wins t) q) (lt : q < p) : ∃ n < m, Passed T t q n := by
  obtain ⟨c,mem,rfl⟩ := on
  obtain ⟨c',hc',rfl⟩ := b.slot
  obtain ⟨n,hc⟩ := List.mem_iff_getElem?.mp mem
  have less := (T.order hc hc').1.mp lt
  exact ⟨n,less,less.trans b.low,c,hc,rfl⟩

/-- Its step. -/
theorem step (a : Passed T t p m) : ∃ r, Valid Eₜ ((v.run t).st m) r ((v.run t).st (m+1)) ∧ ((v.run t).st (m+1)).fault = false ∧ ((v.run t).st m).pc = p.pc := by
  obtain ⟨c,hc,rfl⟩ := a.slot
  obtain ⟨r,_,valid,ok,_⟩ := T.good t m c a.low hc
  exact ⟨r,valid,ok,(T.at_ a.low.le hc).1⟩

/-- **A register keeps what its one line gave it.** -/
theorem kept (a : Passed T t p m) (b : Passed T t q n) (lt : p < q) (one : home d = some p.pc)
    (alone : ∀ o, On t (wins t) o → p < o → o < q → o.pc ≠ p.pc) : ((v.run t).st n).regs d = ((v.run t).st (m+1)).regs d := by
  obtain ⟨c,hc,rfl⟩ := a.slot
  obtain ⟨c',hc',rfl⟩ := b.slot
  have less := (T.order hc hc').1.mp lt
  suffices go : ∀ j, m+1 ≤ j → j ≤ n → ((v.run t).st j).regs d = ((v.run t).st (m+1)).regs d from go n less le_rfl
  intro j lo
  induction j,lo using Nat.le_induction with
  | base => exact fun _ => rfl
  | succ j lo ih =>
    intro hi
    obtain ⟨o,ho⟩ := T.slot (t := t) (m := j) (by have := b.low; omega)
    have here : Passed T t o.spot j := ⟨by have := b.low; omega,o,ho,rfl⟩
    obtain ⟨r,valid,ok,pc⟩ := here.step
    obtain ⟨_,g,i,site,f⟩ := stepFacts valid
    refine (f.regs ok d fun w => ?_).trans (ih (by omega))
    have line := List.all_eq_true.mp one_line ((g,i),((v.run t).st j).pc) (List.mk_mem_zipIdx_iff_getElem?.2 site)
    have := List.all_eq_true.mp line d w
    rw [one,pc] at this
    exact alone o.spot ⟨o,List.mem_of_getElem? ho,rfl⟩ ((T.order hc ho).1.mpr (by omega)) ((T.order ho hc').1.mpr (by omega)) (beq_iff_eq.mp this).symm

/-- A computation had its operands and left a value its operation gives. -/
theorem gave (a : Passed T t p m) {op : AluOp} {args : List (Src Nat)} (site : program.body[p.pc]? = some (none,.alu op d args)) :
    ∃ xs n, args.mapM (((v.run t).st m).val Eₜ) = some xs ∧ op.gives xs n = true ∧ ((v.run t).st (m+1)).regs d = some n := by
  obtain ⟨r,valid,ok,pc⟩ := a.step
  obtain ⟨n,step⟩ := Flow.took (by rw [pc]; exact site) rfl (stepFacts valid).1 valid
  simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.guard_eq_some',Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step
  obtain ⟨xs,hxs,_,⟨_,ok⟩,_,eq⟩ := step
  exact ⟨xs,n,hxs,ok,by rw [← eq]; simp [TState.set,TState.adv]⟩

/-- A word taken apart. -/
theorem parted (a : Passed T t p m) {d₀ d₁ x : Nat} (ne : d₀ ≠ d₁) (site : program.body[p.pc]? = some (none,.unpack 32 [d₀,d₁] (.reg x))) :
    ∃ n, ((v.run t).st m).regs x = some n ∧ ((v.run t).st (m+1)).regs d₀ = some (bits n 0 32) ∧ ((v.run t).st (m+1)).regs d₁ = some (bits n 32 32) := by
  obtain ⟨r,valid,ok,pc⟩ := a.step
  obtain ⟨⟨⟩,step⟩ := Flow.took (by rw [pc]; exact site) rfl (stepFacts valid).1 valid
  simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step
  obtain ⟨n,hn,_,eq⟩ := step
  exact ⟨n,hn,by rw [← eq]; simp [TState.set,TState.adv,ne],by rw [← eq]; simp [TState.set,TState.adv]⟩

end Passed

/-- The registers of a pair and their lines. -/
theorem homes : ∀ P < 16, home (684+2*P) = some 734 ∧ home (685+2*P) = some 734 ∧ home (731-P) = some (750-P) ∧ home (product P) = some (product P + 23) ∧
    home (halved P) = some (776+2*(752-product P)) ∧ home (halved P+1) = some (776+2*(752-product P)) ∧ home (halved P+2) = some (777+2*(752-product P)) := by decide +kernel
theorem passed_lines : ∀ P < 16, 750-P ∈ sheet ∧ product P + 23 ∈ sheet ∧ 776+2*(752-product P) ∈ sheet ∧ 777+2*(752-product P) ∈ sheet ∧
    735 ≤ 750-P ∧ product P ≤ 752 ∧ 737 ≤ product P := by decide +kernel

/-- **Each half of a stored word** is the loaded number times `alpha`, rounded: `m₀` is the record of the strip's load, `m₁` of `alpha`'s. -/
theorem half_word (low : kind t < 4) (hi : i < turns ℓ (pair t)) (hk : k < 8) (late : 808 ≤ q.pc) (at_ : q = ⟨1,i,1,k,q.pc⟩) (B : Passed T t q n) {P h : Nat}
    (hP : P < 16) (hh : h < 2) : ∃ m₀ m₁ x a w, Passed T t ⟨1,i,1,k,734⟩ m₀ ∧ Passed T t ⟨0,0,0,0,157⟩ m₁ ∧
      ((v.run t).st (m₀+1)).regs (684+2*P+h) = some x ∧ ((v.run t).st (m₁+1)).regs 141 = some a ∧
      ((v.run t).st n).regs (halved P+2) = some w ∧ Scaled x a (bits w (16*h) 16) := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := homes P hP
  obtain ⟨s2,s3,s4,s6,b1,b2,b3⟩ := passed_lines P hP
  have form := List.all_eq_true.mp pair_lines P (List.mem_range.mpr hP)
  simp only [paired,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true,beq_iff_eq] at form
  obtain ⟨f2,f3,f4,f6⟩ := form
  -- a line of the strip, and its registers later in it
  have line {l : Nat} (hl : l ∈ sheet) (lt : l < q.pc) : ∃ m, Passed T t ⟨1,i,1,k,l⟩ m := by
    obtain ⟨m,_,a⟩ := B.before (on_sheet low hi hk hl) (by rw [at_,Spot.lt_def]; dsimp only; omega)
    exact ⟨m,a⟩
  have hold {l l' m m' d : Nat} (a : Passed T t ⟨1,i,1,k,l⟩ m) (b : Passed T t ⟨1,i,1,k,l'⟩ m') (lt : l < l') (one : home d = some l) :=
    a.kept b (by rw [Spot.lt_def]; dsimp only; omega) one fun o _ lo hi => by rw [Spot.lt_def] at lo hi; dsimp only at lo hi ⊢; omega
  obtain ⟨m₀,A0⟩ := line (l := 734) (by decide) (by omega)
  obtain ⟨m2,A2⟩ := line s2 (by omega)
  obtain ⟨m3,A3⟩ := line s3 (by omega)
  obtain ⟨m4,A4⟩ := line s4 (by omega)
  obtain ⟨m6,A6⟩ := line s6 (by omega)
  -- alpha and its pair
  obtain ⟨m5,_,A5⟩ := B.before (((on_alpha low (n := 702) (by decide)).mpr rfl).1) (by rw [at_,Spot.lt_def]; dsimp only; omega)
  obtain ⟨m₁,_,A1⟩ := A5.before (((on_alpha low (n := 157) (by decide)).mpr rfl).1) (by rw [Spot.lt_def]; dsimp only; omega)
  have once {l : Nat} (hl : l ∈ [157,702]) : ∀ o, On t (wins t) o → (⟨0,0,0,0,l⟩ : Spot) < o → o.pc ≠ l := fun o on lt e => by
    rw [(on_alpha low hl).mp ⟨on,e⟩] at lt; exact Spot.irrefl _ lt
  have k1 := A1.kept A5 (by rw [Spot.lt_def]; dsimp only; omega) (d := 141) rfl fun o on lo _ => once (by decide) o on lo
  have k5 := A5.kept A3 (by rw [Spot.lt_def]; dsimp only; omega) (d := 653) rfl fun o on lo _ => once (by decide) o on lo
  obtain ⟨_,pa,v5,g5,r5⟩ := A5.gave alpha_line
  obtain ⟨a,a',ha,ha',rfl⟩ := Warp.mapM_two v5
  obtain rfl := Option.some.inj (ha.symm.trans ha')
  -- the pair, the product, its halves and the word
  obtain ⟨_,px,v2,g2,r2⟩ := A2.gave f2
  obtain ⟨x₀,x₁,hx₀,hx₁,rfl⟩ := Warp.mapM_two v2
  obtain ⟨_,pr,v3,g3,r3⟩ := A3.gave f3
  obtain ⟨_,_,hy₀,hy₁,rfl⟩ := Warp.mapM_two v3
  obtain ⟨_,hy,r40,r41⟩ := A4.parted (by omega) f4
  obtain ⟨_,w,v6,g6,r6⟩ := A6.gave f6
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
  have B' : Passed T t ⟨1,i,1,k,q.pc⟩ n := at_ ▸ B
  have out := (hold A6 B' (by omega) h6).trans r6
  rcases (show h = 0 ∨ h = 1 by omega) with rfl | rfl
  · exact ⟨m₀,m₁,x₀,a,w,A0,A1,hx₀,ha,out,_,both.1,ends.1⟩
  · exact ⟨m₀,m₁,x₁,a,w,A0,A1,by rw [← hx₁]; congr 1; omega,ha,out,_,both.2,ends.2⟩

end Lachesis.Fp4.Elements
