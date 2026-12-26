import Kernels.Adam.Output.Reference
import Proofs.Kit.Value.Registers

/-!
# The arithmetic dependencies of the stored values

The exact evaluation of the PTX operation tree agrees with the source formula. The rounded evaluation is checked on the register origins in the actual tape.
-/

namespace Lachesis.Adam

open Flow Lachesis.Float

inductive Expr (α : Type)
  | input (a : α)
  | one
  | add (x y : Expr α)
  | sub (x y : Expr α)
  | mul (x y : Expr α)
  | fma (x y z : Expr α)
  | div (x y : Expr α)
  | sqrt (x : Expr α)

def expressions (adamw : Bool) (a : Settings (Expr α)) (x : Element (Expr α)) : Updated (Expr α) :=
  let g := if adamw then x.g else .fma a.decay x.p x.g
  let m := .fma a.beta1 x.m (.mul (.sub .one a.beta1) g)
  let v := .fma a.beta2 x.v (.mul g (.mul (.sub .one a.beta2) g))
  let den := .add a.epsilon (.sqrt (.div v a.correction2))
  let dir := .div (.div m a.correction1) den
  let u := if adamw then .fma a.decay x.p dir else dir
  ⟨.sub x.p (.mul a.rate u), m, v⟩

noncomputable def Expr.real (input : α → ℝ) : Expr α → ℝ
  | .input a => input a
  | .one => 1
  | .add x y => x.real input + y.real input
  | .sub x y => x.real input - y.real input
  | .mul x y => x.real input * y.real input
  | .fma x y z => x.real input * y.real input + z.real input
  | .div x y => x.real input / y.real input
  | .sqrt x => Real.sqrt (x.real input)

private def Expr.instructions (input : α → β) (imm : Nat → β) (alu : AluOp → List β → β)
    (approx : Fn → List β → β) : Expr α → β
  | .input a => input a
  | .one => alu .mov [imm 0x3f800000]
  | .add x y => alu (.flt .add f32 1 .rn true false)
      [x.instructions input imm alu approx,y.instructions input imm alu approx]
  | .sub x y => alu (.flt .sub f32 1 .rn true false)
      [x.instructions input imm alu approx,y.instructions input imm alu approx]
  | .mul x y => alu (.flt .mul f32 1 .rn true false)
      [x.instructions input imm alu approx,y.instructions input imm alu approx]
  | .fma x y z => alu (.flt .fma f32 1 .rn true false)
      [x.instructions input imm alu approx,y.instructions input imm alu approx,z.instructions input imm alu approx]
  | .div x y => approx (.div false) [x.instructions input imm alu approx,y.instructions input imm alu approx]
  | .sqrt x => approx .sqrt [x.instructions input imm alu approx]

def Expr.origin (input : α → Origin) (a : Expr α) : Origin :=
  a.instructions input (fun w => .source 0 (.imm w)) Origin.alu (fun g => .approx g true)

private def fixedAlu (o : AluOp) (xs : List (Option Nat)) : Option Nat := do
  let ws ← xs.mapM id
  if (o.unspec ws).isNone then some (o.apply ws) else none

/-- Evaluate the deterministic part of the same instruction tree with concrete inputs. -/
def Expr.fixedWord (f : α → Nat) (a : Expr α) : Option Nat :=
  a.instructions (some ∘ f) some fixedAlu (fun _ _ => none)

private theorem fixedArgs {ps : List (Option Nat)} {ws : List Nat}
    (h : List.Forall₂ (fun p w => ∀ n, p = some n → w = n) ps ws)
    {ns : List Nat} (hn : ps.mapM id = some ns) : ws = ns := by
  induction h generalizing ns with
  | nil => simpa using hn.symm
  | @cons p w ps ws hp _ ih =>
    cases p with
    | none => simp at hn
    | some n =>
      rw [List.mapM_cons] at hn
      change (ps.mapM id).bind (fun tail => some (n :: tail)) = some ns at hn
      simp only [Option.bind_eq_some_iff,Option.some.injEq] at hn
      obtain ⟨tail,ht,rfl⟩ := hn
      exact congrArg₂ List.cons (hp n rfl) (ih ht)

private theorem fixedAlu_eq {o : AluOp} {ps : List (Option Nat)} {ws : List Nat} {w n : Nat}
    (hs : List.Forall₂ (fun p w => ∀ n, p = some n → w = n) ps ws)
    (h : o.gives ws w) (hn : fixedAlu o ps = some n) : w = n := by
  change (ps.mapM id).bind (fun ns => if (o.unspec ns).isNone then some (o.apply ns) else none) =
    some n at hn
  simp only [Option.bind_eq_some_iff] at hn
  obtain ⟨ns,hm,hn⟩ := hn
  have he := fixedArgs hs hm
  subst ns
  by_cases ho : o.unspec ws = none
  · simp only [ho, Option.isNone_none, ite_true, Option.some.injEq] at hn
    exact (beq_iff_eq.mp (by simpa [AluOp.gives,ho] using h)).trans hn
  · cases hu : o.unspec ws with
    | none => exact (ho hu).elim
    | some => simp [hu] at hn

theorem Expr.fixedWord_eq {L : Type} {e : Env Nat L} {rs : List (StepOut L)} {x : Tape e rs}
    {base w : Nat} (f : α → Nat) (a : Expr α) (src : α → Origin)
    (hown : ∀ i n, Origin.Gives x base (src i) n → n = f i)
    (h : Origin.Gives x base (a.origin src) w) : ∀ n, a.fixedWord f = some n → w = n := by
  induction a generalizing w with
  | input i =>
    intro n hn
    exact (hown _ _ h).trans (Option.some.inj hn)
  | one =>
    intro n hn
    obtain ⟨u,hu,hw⟩ := h.unary
    exact (Origin.determined rfl hw).trans ((Origin.Gives.imm hu).trans (Option.some.inj hn))
  | add a b ia ib | sub a b ia ib | mul a b ia ib =>
    intro n hn
    obtain ⟨u,v,hu,hv,hw⟩ := h.binary
    exact fixedAlu_eq (.cons (ia hu) (.cons (ib hv) .nil)) hw hn
  | fma a b c ia ib ic =>
    intro n hn
    obtain ⟨u,v,z,hu,hv,hz,hw⟩ := h.ternary
    exact fixedAlu_eq (.cons (ia hu) (.cons (ib hv) (.cons (ic hz) .nil))) hw hn
  | div a b => simp [fixedWord,instructions]
  | sqrt a => simp [fixedWord,instructions]

theorem expressions_real (adamw : Bool) (a : Settings (Expr α)) (x : Element (Expr α)) (f : α → ℝ) :
    let u := expressions adamw a x
    (⟨u.p.real f,u.m.real f,u.v.real f⟩ : Updated ℝ) =
      reference adamw (a.map (Expr.real f)) (x.map (Expr.real f)) := by
  cases adamw <;>
    simp only [expressions,reference,Settings.map,Element.map,Expr.real,
      Bool.false_eq_true,↓reduceIte,add_comm,mul_comm,mul_left_comm]

#print axioms expressions_real

end Lachesis.Adam
