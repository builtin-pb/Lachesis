import Kernels.SparseScores.KeepData

/-! # What the table says of a thread goes on: the moves -/

namespace Lachesis.SparseScores.Pf
open Front Flow

section
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {s z : State} {g : Nat → Nat} {r : Rec}

/-- The numbers of the launch. -/
theorem Setup.nums (h : Setup k d) : 0 < rows k ∧ 64 * rows k < 2 ^ 31 ∧ 0 < SparseScores.line k ∧ SparseScores.line k < 2 ^ 31 ∧ 2 * pairs k ≤ rows k + 1 ∧ rows k ≤ 2 * pairs k := by
  have h1 := h.host.rows; have h2 := h.host.line
  unfold pairs; omega

def within (I : List (Nat × Nat)) (p : Nat) : Bool := I.any fun x => Nat.ble x.1 p && Nat.ble p x.2
/-- A number stands in the register, and the one that the table says, if it says one. -/
def Rest (k : KLaunch) (g : Nat → Nat) (p : Nat) : Prop := ∀ i, within (ivs i) p = true → prop k g i

structure KeepAt (k : KLaunch) (g : Nat → Nat) (s : State) : Prop where
  lt : ∀ i, g i < 4294967296
  regs : ∀ r, (need s.pc).contains r = true → ∃ v, s.regs r = some v ∧ ∀ w, held k g r = some w → v = w
  rel : Rest k g s.pc

variable {p q : Nat}
theorem KeepAt.rel' (hk : KeepAt k g s) (hp : s.pc = p) : ∀ i, within (ivs i) p = true → prop k g i := hp ▸ hk.rel
theorem KeepAt.val {r w : Nat} (hk : KeepAt k g s) (hp : s.pc = p) (hm : (need p).contains r = true) (hw : held k g r = some w) : s.regs r = some w := by
  obtain ⟨v, hv, h⟩ := hk.regs r (hp ▸ hm); rw [hv, h w hw]
theorem KeepAt.any {r : Nat} (hk : KeepAt k g s) (hp : s.pc = p) (hm : (need p).contains r = true) : ∃ v, s.regs r = some v := by
  obtain ⟨v, hv, -⟩ := hk.regs r (hp ▸ hm); exact ⟨v, hv⟩

/-- From line `p` to line `q`, the number `f` changing, the registers `xs` written, and the statements `ex` shown anew. -/
def chk (p q f : Nat) (xs ex : List Nat) : Bool :=
  ((need q).all fun r => xs.contains r || (need p).contains r && !(deps r).contains f) && (List.range 14).all fun i => !within (ivs i) q || ex.contains i || within (ivs i) p && !(pdeps i).contains f

theorem KeepAt.move {f u : Nat} {xs ex : List Nat} (hk : KeepAt k g s) (hp : s.pc = p) (hq : z.pc = q) (hc : chk p q f xs ex = true) (hu : u < 4294967296)
    (off : ∀ r, xs.contains r = false → z.regs r = s.regs r) (on : ∀ r, xs.contains r = true → (need q).contains r = true → ∃ v, z.regs r = some v ∧ ∀ w, held k (upd g f u) r = some w → v = w)
    (he : ∀ i ∈ ex, prop k (upd g f u) i) : KeepAt k (upd g f u) z := by
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 hc
  refine ⟨fun i => by unfold upd; split <;> [exact hu; exact hk.lt i], fun r hr => ?_, fun i hi => ?_⟩
  · rw [hq] at hr
    cases hx : xs.contains r with
    | true => exact on r hx hr
    | false =>
      have := List.all_eq_true.1 h1 r (List.contains_iff_mem.1 hr)
      simp only [hx, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true'] at this
      rw [off r hx, held_upd this.2]
      exact hk.regs r (hp ▸ this.1)
  · rw [hq] at hi
    by_cases hx : i ∈ ex
    · exact he i hx
    by_cases h14 : i < 14
    · have := List.all_eq_true.1 h2 i (List.mem_range.2 h14)
      simp only [hi, Bool.not_true, Bool.false_or, Bool.or_eq_true, List.contains_iff_mem, hx, false_or, Bool.and_eq_true, Bool.not_eq_true'] at this
      rw [prop_upd this.2]; exact hk.rel' hp i this.1
    · unfold ivs at hi; split at hi <;> first | omega | cases hi

/-- The same numbers, more registers. -/
theorem KeepAt.more {full : Nat → Option Nat} (hk : KeepAt k g s) (hf : ∀ r n, s.regs r = some n → full r = some n) : KeepAt k g { s with regs := full } :=
  ⟨hk.lt, fun r hr => let ⟨v, hv, h⟩ := hk.regs r hr; ⟨v, hf r v hv, h⟩, hk.rel⟩

def Keep (k : KLaunch) (s : State) : Prop := ∃ g, KeepAt k g s

/-- The line at the thread's has a step, and each of its steps keeps the table. -/
def One (k : KLaunch) (d : KDecoded) (t : Thread k) (s : State) : Prop := (∃ r z, Valid (env k d t) s r z) ∧ ∀ r z, Valid (env k d t) s r z → Keep k z

theorem one (h : Setup k d) (hp : s.pc = p) {o : AluOp} {x : Nat} {as : List (Src Nat)} {ns : List Nat} (hN : Nat.blt p 1848 = true) (hl : line p = (none, .alu o x as)) (hs : as.mapM (s.val (env k d t)) = some ns) (ha : as.length = o.arity) (hu : o.unspec ns = none)
    (cont : Keep k (s.set x (o.apply ns)).adv) : One k d t s := by
  have hc : (env k d t).code[s.pc]? = some (none, .alu o x as) := by rw [hp, h.code t hN, hl]
  refine ⟨(show Can (env k d t) s (.alu o x as) from ⟨.all, .all (o.apply ns), ⟨[], []⟩, _, by simp [Instr.step, hs, ha, guard, (gives_apply hu).2 rfl]; rfl⟩).valid hc rfl, fun r z hv => ?_⟩
  obtain ⟨_, _, hc⟩ := took hc rfl hv
  simp only [Instr.step, hs, ha, Option.bind_eq_bind, Option.bind_some, true_and, Option.bind_eq_some_iff, Option.guard_eq_some', Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hc
  obtain ⟨_, hg, rfl, rfl⟩ := hc
  rw [(gives_apply hu).1 hg]; exact cont

theorem set_off (x v : Nat) : ∀ r, [x].contains r = false → (s.set x v).adv.regs r = s.regs r := fun r hr => by
  simp only [List.contains_cons, List.contains_nil, Bool.or_false, beq_eq_false_iff_ne] at hr
  simp [TState.adv, TState.set, hr]
theorem set_on {x v q : Nat} {g' : Nat → Nat} (h : ∀ w, held k g' x = some w → v = w) : ∀ r, [x].contains r = true → (need q).contains r = true → ∃ v', (s.set x v).adv.regs r = some v' ∧ ∀ w, held k g' r = some w → v' = w := fun r hr _ => by
  simp only [List.contains_cons, List.contains_nil, Bool.or_false, beq_iff_eq] at hr
  subst hr
  exact ⟨v, by simp [TState.adv, TState.set], h⟩
end

/-! ## Arithmetic -/

theorem ind_congr {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ q) : ind p = ind q := by unfold ind; simp only [h]
theorem or_one {x : Nat} (h : x < 2147483648) : AluOp.apply (.or 32) [2 * x, 1] = 2 * x + 1 := by
  change (2 * x ||| 1) % 2 ^ 32 = _
  have : 2 * x ||| 1 = 2 * x + 1 := by
    have := Nat.two_pow_add_eq_or_of_lt (i := 1) (b := 1) (by decide) x
    simpa using this.symm
  rw [this]; omega
theorem a_subm {w a b : Nat} (h : b < 2 ^ w) : AluOp.apply (.sub w) [a, b] = (a + (2 ^ w - b)) % 2 ^ w := by
  rw [a_sub]; unfold ofInt
  have : ((a : Int) - b) % 2 ^ w = ((a + (2 ^ w - b) : Nat) : Int) % 2 ^ w := by
    rw [show ((a + (2 ^ w - b) : Nat) : Int) = (a : Int) - b + 2 ^ w by push_cast [Nat.cast_sub h.le]; ring, Int.add_emod_right]
  rw [this, show ((a + (2 ^ w - b) : Nat) : Int) % 2 ^ w = (((a + (2 ^ w - b)) % 2 ^ w : Nat) : Int) by push_cast; rfl, Int.toNat_natCast]
theorem min_lt (a b : Nat) : AluOp.apply (.min 32 false) [a, b] < 4294967296 := by
  change (if decide (((b % 2 ^ 32 : Nat) : Int) < ((a % 2 ^ 32 : Nat) : Int)) = true then b % 2 ^ 32 else a % 2 ^ 32) < _
  split <;> exact Nat.mod_lt _ (by decide)
theorem add_lt (a b : Nat) : AluOp.apply (.add 32) [a, b] < 4294967296 := Nat.mod_lt _ (by decide)
theorem mad_lt (a b c : Nat) : AluOp.apply (.madLo 32) [a, b, c] < 4294967296 := Nat.mod_lt _ (by decide)
end Lachesis.SparseScores.Pf
