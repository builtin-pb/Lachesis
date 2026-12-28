import Kernels.MegaMhc.Walks

/-! # Each leg begins as the one before it ends

`frame a b` says how the numbers of the split, the token, the weighing and the phase go from a leg `a` to a next one `b`, as terms of `a`'s; what the registers hold where `b` begins is then checked term by term. -/

namespace Lachesis.MegaMhc
open Front Flow

/-- The numbers that change from leg to leg: the split, the token, the weighing, a phase. -/
structure Vars (α : Type) where
  d : α
  tok : α
  pass : α
  bit : α

/-- A term with the numbers 9, 16, 17, 18 replaced; 10 to 15 and those a leg gives have no meaning in the next. -/
def _root_.Lachesis.Flow.Term.put (f : Vars Term) : Term → Option Term
  | .lit n => some (.lit n)
  | .var v => bif Nat.beq v 9 then some f.d else bif Nat.beq v 16 then some f.tok else bif Nat.beq v 17 then some f.pass else bif Nat.beq v 18 then some f.bit else
      bif Nat.blt v 9 || (Nat.ble 200 v && Nat.blt v 1000) then some (.var v) else none
  | .unary op x => (put f x).map (.unary op ·)
  | .part x a b => (put f x).map (.part · a b)
  | .disp x a b => (put f x).map (.disp · a b)
  | .binary op x y => (put f x).bind fun x => (put f y).map (.binary op x ·)
  | .ternary op x y z => (put f x).bind fun x => (put f y).bind fun y => (put f z).map (.ternary op x y ·)

namespace Tag
/-- Whether `b` may come after `a`. -/
def next : Tag → Tag → Bool
  | wait, first .. | first .., mix _ | mix _, mixR _ | mixR _, norm _ | norm _, normR _ | normR _, go .. => true
  | go 0 0, res q _ => q == 0
  | go 1 0, fn _ => true
  | go 2 0, mulP q => q == 0
  | go 3 v, coef el _ q => q == 0 && (v == 0 && el || v == 1 && !el)
  | go 3 2, out3 => true
  | go 4 0, drain _ _ q _ _ => q == 0
  | go 5 0, postP g _ q => g == 0 && q == 0
  | go 6 0, postP g _ q => g == 1 && q == 0
  | go 5 1, postOut g => g == 0
  | go 6 1, postOut g => g == 1
  | go 7 0, tok .. => true
  | go 8 _, outN | go 8 _, goN => true
  | go r (_ + 1), out => r != 3 && r != 5 && r != 6
  | res q false, res q' _ => q' == (q + 1) % 2
  | fn false, fn _ => true
  | mulP q, mulK _ q' k => q' == q % 2 && k == 0
  | mulK el q k, mulK el' q' k' => el == el' && q == q' && k' == k + 1
  | mulK el q 3, mulE el' q' _ => el == el' && q == q' % 2
  | mulE _ q false, mulP q' => q' == (q + 1) % 4
  | coef el false q, coef el' _ q' => el == el' && q' == (q + 1) % 4
  | drain a e q h false, drain a' e' q' h' _ => a == a' && e == e' && h == h' && q' == (q + 1) % 4
  | postP g el q, postK g' el' q' k => g == g' && el == el' && q' == q % 2 && k == 0
  | postK g el q k, postK g' el' q' k' => g == g' && el == el' && q == q' && k' == k + 1
  | postK g el q 3, postE g' el' q' _ _ => g == g' && el == el' && q == q' % 2
  | postE g el q _ false, postP g' el' q' => g == g' && el == el' && q' == (q + 1) % 4
  | postE g _ _ _ true, postOut g' => g == g'
  | postOut _, outN | postOut _, goN => true
  | tok _ true, tokE .. | tok _ false, pass _ | pass false, pass _ | pass true, tokE .. | tokE _ false, tok .. => true
  | res _ true, out | fn true, out | mulE _ _ true, out | drain _ _ _ _ true, out | tokE _ true, out | coef _ true _, out3 => true
  | goN, tick .. | goN, tickEnd _ | tick .., tick .. | tick .., tickEnd _ | tickEnd _, fin => true
  | out, exit | out3, exit | outN, exit | fin, exit => true
  | _, _ => false

/-- The phase that it had, as the leg after shows it. -/
def phased : Tag → Term
  | mulE _ q _ | postE _ _ q _ _ => .lit (q / 2 % 2)
  | _ => .var 18
/-- The numbers of the leg that comes after `a`. -/
def frame (a : Tag) : Vars Term where
  d := match a with
    | go .. => .var 2
    | res .. | fn _ | mulE .. | coef .. | drain .. | postE .. => .binary (.add 32) (.var 9) (.lit 148)
    | _ => .var 9
  tok := match a with
    | tokE .. => .binary (.add 32) (.var 16) (.lit 592)
    | _ => .var 16
  pass := match a with
    | tok .. => .lit 1
    | pass _ => .binary (.add 32) (.var 17) (.lit 1)
    | _ => .lit 0
  bit := match a with
    | mulP q | postP _ _ q => .lit (q / 2 % 2)
    | mulK .. | postK .. => .var 18
    | _ => .lit 0

/-- That `b` begins as `a` ends: the place, and each register it needs. -/
noncomputable def fits (a b : Tag) : Bool :=
  Nat.beq b.pc a.log.pc && b.head.all fun p => match a.log.bank.get p.1 with
    | none => false
    | some u => (match p.2 with | .var v => Nat.ble 100 v && Nat.blt v 200 && b.free[v - 100]? == some p.1 | _ => false) ||
      match u.put ⟨.var 9, .var 16, .var 17, b.phased⟩, p.2.put a.frame with
      | some x, some y => decide (x = y)
      | _, _ => false
end Tag
namespace Tag
set_option maxRecDepth 100000 in
private theorem fits_all : (all.all fun a => all.all fun b => bif next a b then fits a b else true) = true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem heads_all : (all.all fun a => a.head.all fun p => Nat.blt p.1 8191) = true := by decide +kernel

theorem head_lt {a : Tag} (ha : a.ok = true) : ∀ p ∈ a.head, p.1 < 8191 := fun p hp => by
  simpa [Nat.blt_eq] using List.all_eq_true.1 (List.all_eq_true.1 heads_all a (mem_all a ha)) p hp
end Tag

def _root_.Lachesis.MegaMhc.Vars.eval (f : Vars Term) (ρ : Valuation) : Vars Nat := ⟨f.d.eval ρ, f.tok.eval ρ, f.pass.eval ρ, f.bit.eval ρ⟩

/-- `ρ` has these numbers, and `σ`'s of a thread. -/
structure Sees (σ ρ : Valuation) (f : Vars Nat) : Prop where
  d : ρ 9 = f.d
  tok : ρ 16 = f.tok
  pass : ρ 17 = f.pass
  bit : ρ 18 = f.bit
  same : ∀ v, v < 9 ∨ 200 ≤ v ∧ v < 1000 → ρ v = σ v

theorem put_eval {σ ρ : Valuation} {f : Vars Term} (h : Sees σ ρ (f.eval σ)) : ∀ {t u : Term}, t.put f = some u → u.eval σ = t.eval ρ ∧ t.given = true
  | .lit _, _, e => by cases e; exact ⟨rfl, rfl⟩
  | .var v, u, e => by
    simp only [Flow.Term.put, Bool.cond_eq_ite, Nat.beq_eq, Nat.blt_eq, Nat.ble_eq, Bool.or_eq_true, Bool.and_eq_true] at e
    split at e
    · next hv => cases e; subst hv; exact ⟨h.d.symm, rfl⟩
    split at e
    · next hv => cases e; subst hv; exact ⟨h.tok.symm, rfl⟩
    split at e
    · next hv => cases e; subst hv; exact ⟨h.pass.symm, rfl⟩
    split at e
    · next hv => cases e; subst hv; exact ⟨h.bit.symm, rfl⟩
    split at e
    · next hv => cases e; exact ⟨(h.same v hv).symm, by simp [Flow.Term.given, sure, Nat.blt_eq]; omega⟩
    · cases e
  | .unary _ x, u, e => by
    simp only [Flow.Term.put, Option.map_eq_some_iff] at e
    obtain ⟨x', hx, rfl⟩ := e
    exact ⟨by simp only [Flow.Term.eval, (put_eval h hx).1], (put_eval h hx).2⟩
  | .part x _ _, u, e => by
    simp only [Flow.Term.put, Option.map_eq_some_iff] at e
    obtain ⟨x', hx, rfl⟩ := e
    exact ⟨by simp only [Flow.Term.eval, (put_eval h hx).1], (put_eval h hx).2⟩
  | .disp x _ _, u, e => by
    simp only [Flow.Term.put, Option.map_eq_some_iff] at e
    obtain ⟨x', hx, rfl⟩ := e
    exact ⟨by simp only [Flow.Term.eval, (put_eval h hx).1], (put_eval h hx).2⟩
  | .binary _ x y, u, e => by
    simp only [Flow.Term.put, Option.bind_eq_some_iff, Option.map_eq_some_iff] at e
    obtain ⟨x', hx, y', hy, rfl⟩ := e
    exact ⟨by simp only [Flow.Term.eval, (put_eval h hx).1, (put_eval h hy).1], by simp only [Flow.Term.given, (put_eval h hx).2, (put_eval h hy).2, Bool.and_self]⟩
  | .ternary _ x y z, u, e => by
    simp only [Flow.Term.put, Option.bind_eq_some_iff, Option.map_eq_some_iff] at e
    obtain ⟨x', hx, y', hy, z', hz, rfl⟩ := e
    exact ⟨by simp only [Flow.Term.eval, (put_eval h hx).1, (put_eval h hy).1, (put_eval h hz).1], by simp only [Flow.Term.given, (put_eval h hx).2, (put_eval h hy).2, (put_eval h hz).2, Bool.and_self]⟩

/-- A leg by its name and its numbers. -/
noncomputable def Tag.leg (a : Tag) (low : Valuation) : Leg := ⟨a.head, a.pc, a.log, low, a.free⟩

/-- **A next leg begins as the one before it ends**, if its numbers go by `frame` and the phase before is the one shown. -/
theorem Tag.joins {a b : Tag} (ha : a.ok = true) (hb : b.ok = true) (h : a.next b = true) {σ τ : Valuation} (hs : Sees σ τ (a.frame.eval σ)) (hp : b.phased.eval σ = σ 18) : (a.leg σ).Joins (b.leg τ) := by
  have hf := List.all_eq_true.1 (List.all_eq_true.1 fits_all a (mem_all a ha)) b (mem_all b hb)
  rw [h, Bool.cond_true, fits, Bool.and_eq_true, Nat.beq_eq, List.all_eq_true] at hf
  refine ⟨hf.1, fun p hm => ?_⟩
  have := hf.2 p hm
  change ∃ u, a.log.bank.get p.1 = some u ∧ _
  split at this
  · cases this
  · next u hu =>
    refine ⟨u, hu, ?_⟩
    rw [Bool.or_eq_true] at this
    rcases this with this | this
    · split at this
      · next v hv =>
        simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, beq_iff_eq] at this
        exact .inl ⟨v - 100, by omega, by rw [hv, Nat.add_sub_cancel' this.1.1], this.2⟩
      · cases this
    · split at this
      · next x y hx hy =>
        cases of_decide_eq_true this
        have h1 := put_eval hs hy
        refine .inr ⟨h1.2, fun ρ hρ _ => ?_⟩
        have h0 : Sees σ ρ ((⟨.var 9, .var 16, .var 17, b.phased⟩ : Vars Term).eval σ) :=
          ⟨hρ 9 rfl, hρ 16 rfl, hρ 17 rfl, (hρ 18 rfl).trans hp.symm, fun v hv => hρ v (by simp [sure, Nat.blt_eq]; omega)⟩
        exact (put_eval h0 hx).1.symm.trans h1.1
      · cases this
end Lachesis.MegaMhc
