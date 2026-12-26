import Front.Prog
import Proofs.Kit.Step

/-! # Operations on floats, lane by lane

What an operation on floats gives is told by its lanes (`gives_lanes`); so each half of what an operation on a pair gives is what the
same operation on one number gives (`halved`). -/
namespace Lachesis.Static

theorem bf16_round_lt {x : Float.Ex} {r : Nat} (h : Float.bf16.round .rn false false x = some r) : r < 2^16 := by
  have hs : ∀ s, Float.bf16.sign s ≤ 2^15 := by intro s; cases s <;> decide
  have hi : ∀ s, Float.bf16.inf s = some (Float.bf16.sign s + 0x7f80) := by intro s; cases s <;> rfl
  have hl : Float.bf16.low = 0 := rfl
  cases x with
  | nan c => cases c <;> simp [Float.Fmt.round,hl] at h; rw [← h]; decide
  | inf s => simp [Float.Fmt.round,hi,hl] at h; have := hs s; omega
  | num s n d q =>
    have := hs s
    simp only [Float.Fmt.round,hi,show Float.bf16.maxFin = 0x7f7f from rfl,hl,pow_zero,mul_one,Option.map_id'] at h
    split_ifs at h <;> simp only [Option.some.injEq] at h <;> omega

/-- An operation on floats: arithmetic or a conversion. -/
def Floats (o : AluOp) : Prop := (∃ a f n r z s, o = .flt a f n r z s) ∨ ∃ s f n k r y z a, o = .fcvt s f n k r y z a

/-- What an operation on floats gives, by its elements. -/
theorem gives_lanes {o : AluOp} (fl : Floats o) {f : Float.Fmt} {xs : List Nat} {v : Nat} {es : List (Option Nat)} (eq : o.lanes xs = some (f,es)) :
    o.gives xs v = if es.all (·.isSome) then v == es.foldr (fun e acc => e.getD (f.canon * 2 ^ f.low) + 2 ^ f.bits * acc) 0
    else decide (v < 2 ^ (f.bits * es.length)) && es.zipIdx.all fun (e,i) =>
      match e with | some u => bits v (i * f.bits) f.bits == u | none => (f.model (bits v (i * f.bits) f.bits)).isNaN := by
  rcases fl with ⟨_,_,_,_,_,_,rfl⟩ | ⟨_,_,_,_,_,_,_,_,rfl⟩ <;> unfold AluOp.gives AluOp.unspec AluOp.apply <;> simp only [eq] <;>
    by_cases all : es.all (·.isSome) <;> simp only [all] <;> rfl

/-- **Each half of what an operation on a pair gives is its own numbers'**: `o₂` works on both lanes at once, `o₁` on one. -/
theorem halved {o₁ o₂ : AluOp} (fl₂ : Floats o₂) (fl₁ : Floats o₁) {f : Float.Fmt} {xs ys zs : List Nat} {v : Nat} {r₀ r₁ : Option Nat}
    (small : ∀ e, r₀ = some e ∨ r₁ = some e → e < 2 ^ f.bits) (two : o₂.lanes xs = some (f,[r₀,r₁])) (one₀ : o₁.lanes ys = some (f,[r₀]))
    (one₁ : o₁.lanes zs = some (f,[r₁])) (g : o₂.gives xs v = true) : o₁.gives ys (bits v 0 f.bits) = true ∧ o₁.gives zs (bits v f.bits f.bits) = true := by
  rw [gives_lanes fl₂ two] at g
  rw [gives_lanes fl₁ one₀,gives_lanes fl₁ one₁]
  have cut (n : Nat) : bits (bits v n f.bits) 0 f.bits = bits v n f.bits := by unfold bits; simp
  have lim (n : Nat) : bits v n f.bits < 2 ^ f.bits := Nat.mod_lt _ (by positivity)
  cases r₀ with
  | none => cases r₁ <;> simp [cut] at g ⊢ <;> simp_all
  | some a =>
    cases r₁ with
    | none => simp [cut] at g ⊢; simp_all
    | some b =>
      have ha := small a (.inl rfl); have hb := small b (.inr rfl)
      simp only [List.all_cons,List.all_nil,Option.isSome_some,Bool.and_true,ite_true,List.foldr_cons,List.foldr_nil,Option.getD_some,beq_iff_eq,Nat.mul_zero,Nat.add_zero] at g ⊢
      subst g
      unfold bits
      rw [pow_zero,Nat.div_one,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha,Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt ha,Nat.zero_add,Nat.mod_eq_of_lt hb]
      exact ⟨rfl,rfl⟩

/-- The epilogues' conversion from single precision, of two numbers and of one. -/
def round2 : AluOp := .fcvt (.flt Float.f32) Float.bf16 2 1 .rn false false false
def round1 : AluOp := .fcvt (.flt Float.f32) Float.bf16 1 1 .rn false false false

/-- Each half of a pair rounds its own number. -/
theorem halves {y₀ y₁ v : Nat} (g : round2.gives [y₁,y₀] v = true) :
    round1.gives [y₀] (bits v 0 16) = true ∧ round1.gives [y₁] (bits v 16 16) = true :=
  halved (f := Float.bf16) (.inr ⟨_,_,_,_,_,_,_,_,rfl⟩) (.inr ⟨_,_,_,_,_,_,_,_,rfl⟩) (fun _ h => h.elim (fun h => bf16_round_lt h) fun h => bf16_round_lt h) rfl rfl rfl g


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
