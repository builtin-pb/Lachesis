import Kernels.MegaMhc.Follow

/-! # A thread's way through the text, leg by leg

A leg is a path, the registers it begins with and the numbers these are terms of. A route has its legs one after the other, each beginning as the one before ends, whatever the run hears that the earlier legs let it hear. A run keeps to its route as long as what the legs owe is so (`Route.kept`). -/

namespace Lachesis.MegaMhc
open Front Flow

structure Leg where
  head : List (Nat × Term)
  pc : Nat
  log : Log
  low : Valuation
  /-- Registers that it begins with whatever they hold, the `k`-th by the number `100 + k`. -/
  free : List Nat := []

abbrev Route := Nat → Option Leg

/-- The step at which the `j`-th leg begins. -/
def Route.base (R : Route) : Nat → Nat
  | 0 => 0
  | j + 1 => base R j + (R j).elim 0 (·.log.len)

def Leg.Checked (code : Nat → Line) (l : Leg) : Prop := ∃ cfg f, walk cfg code f 0 l.pc (.ofList l.head) = some l.log

/-- The numbers that a leg gives itself, and a term of these alone. -/
def sure (i : Nat) : Bool := Nat.blt i 100 || (Nat.ble 200 i && Nat.blt i 1000)
def _root_.Lachesis.Flow.Term.given : Term → Bool
  | .lit _ => true
  | .var i => sure i
  | .unary _ x | .part x _ _ | .disp x _ _ => given x
  | .binary _ x y => given x && given y
  | .ternary _ x y z => given x && given y && given z

theorem _root_.Lachesis.Flow.Term.eval_given {ρ σ : Valuation} (h : ∀ v, sure v = true → ρ v = σ v) : ∀ {t : Term}, t.given = true → t.eval ρ = t.eval σ
  | .lit _, _ => rfl
  | .var i, hg => h i hg
  | .unary _ x, hg | .part x _ _, hg | .disp x _ _, hg => by simp only [Flow.Term.eval, Flow.Term.eval_given h (t := x) hg]
  | .binary _ x y, hg => by
    simp only [Flow.Term.given, Bool.and_eq_true] at hg
    simp only [Flow.Term.eval, Flow.Term.eval_given h hg.1, Flow.Term.eval_given h hg.2]
  | .ternary _ x y z, hg => by
    simp only [Flow.Term.given, Bool.and_eq_true] at hg
    simp only [Flow.Term.eval, Flow.Term.eval_given h hg.1.1, Flow.Term.eval_given h hg.1.2, Flow.Term.eval_given h hg.2]

/-- Leg `b` begins as leg `a` ends. -/
structure Leg.Joins (a b : Leg) : Prop where
  pc : b.pc = a.log.pc
  head : ∀ p ∈ b.head, ∃ u, a.log.bank.get p.1 = some u ∧
    ((∃ k < 100, p.2 = .var (100 + k) ∧ b.free[k]? = some p.1) ∨ p.2.given = true ∧ ∀ ρ : Valuation, (∀ v, sure v = true → ρ v = a.low v) → (∀ w ∈ a.log.owes, w.2.holds ρ) → u.eval ρ = p.2.eval b.low)

structure Route.Ok {L : Type} (e : Env Nat L) (code : Nat → Line) (R : Route) : Prop where
  whole : ∀ {j l}, R (j + 1) = some l → ∃ a, R j = some a
  regs : ∀ {j l}, R j = some l → ∀ p ∈ l.head, p.1 < 8191
  start : ∀ {l}, R 0 = some l → l.pc = e.start.pc ∧ ∀ p ∈ l.head, p.2.given = true ∧ e.start.regs p.1 = some (p.2.eval l.low)
  checked : ∀ {j l}, R j = some l → l.Checked code
  joins : ∀ {j a b}, R j = some a → R (j + 1) = some b → a.Joins b

theorem Bank.get_foldl {x : Nat} {t : Term} : ∀ {l : List (Nat × Term)} {b : Bank}, (∀ p ∈ l, p.1 < 8191) → (l.foldl (fun b (p : Nat × Term) => b.put p.1 p.2) b).get x = some t → (x, t) ∈ l ∨ b.get x = some t
  | [], _, _, h => .inr h
  | p :: l, b, hl, h => by
    rcases Bank.get_foldl (fun q hq => hl q (.tail _ hq)) h with h | h
    · exact .inl (.tail _ h)
    · change (Bank.set 13 b p.1 p.2).get x = some t at h
      rw [Bank.get_set (by have := hl p (.head _); omega)] at h
      split at h
      · rename_i hx; cases h; subst hx; exact .inl (.head _)
      · exact .inr h

theorem Bank.get_ofList {l : List (Nat × Term)} (hl : ∀ p ∈ l, p.1 < 8191) {x : Nat} {t : Term} (h : (ofList l).get x = some t) : (x, t) ∈ l :=
  (Bank.get_foldl hl h).resolve_right (by simp [Bank.get_nil])

/-- The numbers that leg `l` begins with in state `s`. -/
def Leg.lows (l : Leg) (s : State) (v : Nat) : Nat := if sure v then l.low v else ((l.free[v - 100]?).bind s.regs).getD 0

/-- The numbers of a run at its `j`-th leg. -/
def Route.val (R : Route) (code : Nat → Line) (st : Nat → State) (j : Nat) : Valuation := nums code st (R.base j) ((R j).elim (fun _ => 0) (·.lows (st (R.base j))))

theorem nums_low {code : Nat → Line} {st : Nat → State} {i0 : Nat} {low : Valuation} {v : Nat} (h : v < 1000) : nums code st i0 low v = low v := by
  unfold nums; rw [ite_eq_left h]

namespace Route
variable {L : Type} {e : Env Nat L} {rs : Recs L} {st : Nat → State} {code : Nat → Line} {R : Route}

theorem val_sure {j : Nat} {l : Leg} (hj : R j = some l) {v : Nat} (h : sure v = true) : R.val code st j v = l.low v := by
  unfold val
  rw [nums_low (by simp [sure, Nat.blt_eq] at h; omega), hj]
  exact ite_eq_left h

/-- What leg `j` owes before its step `m`. -/
def Paid (R : Route) (code : Nat → Line) (st : Nat → State) (j m : Nat) : Prop := ∀ l, R j = some l → ∀ w ∈ l.log.owes, w.1 < m → w.2.holds (R.val code st j)

theorem kept_of (T : Tape e rs st) (hw : e.window = 0) (hc : Coded e code) (H : R.Ok e code) {j : Nat} {l : Leg} (hj : R j = some l)
    (h : (st (R.base j)).pc = l.pc ∧ Has (R.val code st j) (.ofList l.head) (st (R.base j)) ∨ (st (R.base j)).pc = e.code.length ∧ rs.length = R.base j) {m : Nat} (hm : R.Paid code st j m) :
    0 < l.log.len ∧ Kept e rs st code (R.val code st j) (R.base j) 0 m l.log := by
  obtain ⟨cfg, f, hf⟩ := H.checked hj
  have hlen := (walk_o hf).1
  refine ⟨hlen, ?_⟩
  rcases h with h | h
  · have : R.val code st j = nums code st (R.base j) (l.lows (st (R.base j))) := by unfold val; rw [hj]; rfl
    rw [this] at h ⊢
    exact (walk_ok T hw hc hf h m (this ▸ hm l hj)).2
  · exact ⟨fun it _ _ h1 => by omega, fun o _ _ _ h1 => by omega, fun o _ _ _ h1 h2 => by
    have h0 : o = 0 := by omega
    rw [h0, Nat.add_zero] at h2; omega, fun _ h1 => by omega⟩

theorem at_head (T : Tape e rs st) (hw : e.window = 0) (hc : Coded e code) (H : R.Ok e code) : ∀ {j : Nat} {l : Leg}, R j = some l → (∀ i < j, ∀ m, R.Paid code st i m) → R.base j ≤ rs.length →
    (st (R.base j)).pc = l.pc ∧ Has (R.val code st j) (.ofList l.head) (st (R.base j)) ∨ (st (R.base j)).pc = e.code.length ∧ rs.length = R.base j
  | 0, l, hj, _, _ => by
    obtain ⟨h1, h2⟩ := H.start hj
    refine .inl ⟨by rw [h1]; exact congrArg _ T.start, fun x t h => ?_⟩
    have hm := Bank.get_ofList (H.regs hj) h
    rw [show st (R.base 0) = e.start from T.start, (h2 _ hm).2]
    exact congrArg some (Flow.Term.eval_given (fun v hv => (val_sure hj hv).symm) (h2 _ hm).1)
  | j + 1, l, hj, ho, hl => by
    obtain ⟨a, ha⟩ := H.whole hj
    have hb : R.base (j + 1) = R.base j + a.log.len := by simp [base, ha]
    rw [hb] at hl ⊢
    have h0 := at_head T hw hc H ha (fun i hi => ho i (by omega)) (by omega)
    obtain ⟨hpos, K⟩ := kept_of T hw hc H ha h0 (ho j (Nat.lt_succ_self _) a.log.len)
    rcases K.last (Nat.le_refl _) hl with ⟨h1, h2⟩ | h1
    · refine .inl ⟨by rw [h1, (H.joins ha hj).pc], fun x t h => ?_⟩
      have hm := Bank.get_ofList (H.regs hj) h
      obtain ⟨u, hu, ⟨k, hk, hp, hf⟩ | ⟨hg, he⟩⟩ := (H.joins ha hj).head _ hm
      · dsimp only at hp hf
        subst hp
        have hv : R.val code st (j + 1) (100 + k) = ((st (R.base (j + 1))).regs x).getD 0 := by
          unfold val
          rw [nums_low (by omega), hj]
          simp only [Option.elim_some, Leg.lows]
          rw [ite_eq_right (by simp [sure, Nat.blt_eq]; omega), Nat.add_sub_cancel_left, hf]; rfl
        rw [Flow.Term.eval, hv, hb, h2 hu]; rfl
      · rw [h2 hu, he _ (fun v hv => val_sure ha hv) fun w hw => (ho j (Nat.lt_succ_self _) (w.1 + 1)) a ha w hw (Nat.lt_succ_self _)]
        exact congrArg some (Flow.Term.eval_given (fun v hv => (val_sure hj hv).symm) hg)
    · refine .inr ⟨h1, ?_⟩
      by_contra hne
      obtain ⟨_, hl⟩ := next_line (T.next (List.getElem?_eq_getElem (show R.base j + a.log.len < rs.length by omega)))
      rw [h1] at hl; simp at hl

/-- **A run keeps to its route** as far as what the route owes is so. -/
theorem kept (T : Tape e rs st) (hw : e.window = 0) (hc : Coded e code) (H : R.Ok e code) {j : Nat} {l : Leg} (hj : R j = some l) (ho : ∀ i < j, ∀ m, R.Paid code st i m) {m : Nat} (hm : R.Paid code st j m) (hl : R.base j ≤ rs.length) :
    0 < l.log.len ∧ Kept e rs st code (R.val code st j) (R.base j) 0 m l.log :=
  kept_of T hw hc H hj (at_head T hw hc H hj ho hl) hm

theorem base_mono (R : Route) {i j : Nat} (h : i ≤ j) : R.base i ≤ R.base j := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact ih.trans (Nat.le_add_right _ _)
end Route
end Lachesis.MegaMhc
