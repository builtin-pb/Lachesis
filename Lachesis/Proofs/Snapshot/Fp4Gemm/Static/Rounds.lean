import Front.Prog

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

end Lachesis.Static
