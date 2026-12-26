import Kernels.MegaMoeEightGpus.GateS
import Kernels.MegaMoeEightGpus.PartsJob
import Kernels.MegaMoeEightGpus.Spin

/-!
# What is told of a task, whatever the sums say

Its kind is 0 to 4; its slice is one of 24, or of 28 at a second matrix; the shared expert's tiles are at most 11. This rests on no other rank's word (`Sums`): the slices are 12 or 14 of a side and a rest, and the shared expert's tickets are tested against its own rank's rows. -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World Arith

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

theorem once2735 : onceOk len [2735] [(2736, 3249), (6486, 6487)] = true := by decide +kernel
theorem once2757 : onceOk len [2757] [(2758, 3249), (6486, 6487)] = true := by decide +kernel

/-- **What a line gives that a thread comes to once is one number behind it.** -/
theorem Way.fixed {e : Env Nat Loc} {rs : List Rec} {z : State} {st : Nat → State} {ρ : Nat → Valuation} (T : Way e rs z st ρ) {K : Nat} {D S : List (Nat × Nat)} (ok : domOk K D = true) (once : onceOk len [K] S = true) (hn : within D K = false) (hK : K < len) :
    ∃ v, ∀ i ≤ rs.length, (st i).pc < tlen → within D (st i).pc = true → ρ i (ans K 0) = v := by
  have never : ∀ i ≤ rs.length, cnt st len i = 0 := fun i => by
    induction i with
    | zero => intro _; rfl
    | succ i ih => intro hi; simp only [cnt, ih (by omega)]; rw [ite_eq_right]; exact fun h => by have := T.pc_lt (i := i) (by omega); omega
  by_cases h : ∃ j < rs.length, (st j).pc = K
  · obtain ⟨j0, h1, h2⟩ := h
    refine ⟨ρ (j0 + 1) (ans K 0), fun i hi hl hin => ?_⟩
    obtain ⟨j, j1, j2, j3⟩ := T.since_dom ok hi hin hl
    have : j = j0 := T.once_eq once (by omega) h1 (by rw [j2]; simp) (by rw [h2]; simp) (by rw [never j (by omega), never j0 h1.le])
    subst this
    exact T.hold_ans (K := K) (k := 0) (i := j + 1) (j := i) (by decide) hK (by omega) hi fun m h1 h2 h3 => by
      have := j3 m (by omega) (by omega)
      rw [h3, hn] at this; cases this
  · refine ⟨0, fun i hi hl hin => ?_⟩
    obtain ⟨j, j1, j2, -⟩ := T.since_dom ok hi hin hl
    exact absurd ⟨j, by omega, j2⟩ h

namespace World
/-- **The experts' claims go by one number of blocks**, whatever it is. -/
theorem goes_some (W : World k C) (t : Thread k) : ∃ B, (∀ i ≤ (W.runs t).length, within [(2758, 3245)] (W.pc t i) = true → sumT8.eval (W.ρ t i) = B) := by
  obtain ⟨v1, h1⟩ := (W.way t).fixed dom2735 once2735 (by decide) (by decide)
  obtain ⟨v2, h2⟩ := (W.way t).fixed dom2757 once2757 (by decide) (by decide)
  refine ⟨(v1 + v2) % 2 ^ 32, fun i hi hin => ?_⟩
  have h : 2758 ≤ W.pc t i ∧ W.pc t i < 3245 := by simpa only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] using hin
  have hl : (W.st t i).pc < tlen := by change W.pc t i < _; unfold tlen; omega
  simp only [sumT8, Term.eval, op_add]
  rw [h1 i hi hl (by change within _ (W.pc t i) = true; simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq]; omega), h2 i hi hl hin]
theorem limE_num {two : Bool} {ρ : Valuation} {B : Nat} (h : sumT8.eval ρ = B) : (limE two).eval ρ = B * wide_ two % 2 ^ 32 ∧ ((fewE two).eval ρ ≠ 0 ↔ B * (2 * wide_ two) % 2 ^ 32 < 148) := by
  constructor
  · simp only [limE, Term.eval, op_mul, h]
  · simp only [fewE, Term.eval, op_mul, op_lt, h, Nat.mod_mod]
    rw [show 148 % 2 ^ 32 = 148 from rfl]
    exact ⟨ite10, fun h => by rw [ite_eq_left h]; decide⟩
theorem fits_some (W : World k C) (t : Thread k) : ∃ B, clB.Fit W t (B * 12 % 2 ^ 32) (B * 24 % 2 ^ 32 < 148) ∧ clC.Fit W t (B * 14 % 2 ^ 32) (B * 28 % 2 ^ 32 < 148) := by
  obtain ⟨B, h⟩ := goes_some W t
  refine ⟨B, ⟨textB, saysB, fun j hj hp h1 h2 => ?_, Nat.mod_lt _ (by decide), fun _ => bit_lt _⟩, ⟨textC, saysC, fun j hj hp h1 h2 => ?_, Nat.mod_lt _ (by decide), fun _ => bit_lt _⟩⟩
  · have h1 : 2784 ≤ W.pc t j := h1
    have h2 : W.pc t j < 2848 := h2
    exact limE_num (two := false) (h j hj.le (by simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq]; omega))
  · have h1 : 2942 ≤ W.pc t j := h1
    have h2 : W.pc t j < 2995 := h2
    exact limE_num (two := true) (h j hj.le (by simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq]; omega))
end World

/-- **A claim that has got ticket `a` of side `x`**, begun at record `i0` and at its end at record `n`. -/
structure Cl.Won (c : Cl) (W : World k C) (t : Thread k) (M : Nat) (E : Prop) (i0 n x a : Nat) : Prop where
  from_ : c.In W t i0 n
  at_ : W.pc t n = c.q
  asks : ∃ d, W.tickets t c.m n = W.tickets t c.m i0 ++ d ∧ Asked M E (home t) c.two d (some (x, a))
  flag : W.ρ t n c.f = 0
  blk : W.ρ t n c.bl = a / wide_ c.two
  slice : W.ρ t n c.sl = sliceOf c.two x a
/-- **A claim that has got none.** -/
structure Cl.Lost (c : Cl) (W : World k C) (t : Thread k) (M : Nat) (E : Prop) (i0 n : Nat) : Prop where
  from_ : c.In W t i0 n
  at_ : W.pc t n = c.q
  asks : ∃ d, W.tickets t c.m n = W.tickets t c.m i0 ++ d ∧ Asked M E (home t) c.two d none
  flag : W.ρ t n c.f = 1

variable {t : Thread k} {c : Cl} {M : Nat} {E : Prop}
theorem Cl.Won.low {i0 n x a : Nat} (h : c.Won W t M E i0 n x a) : x < 2 ∧ a < M := by
  obtain ⟨d, -, A⟩ := h.asks
  have := home_lt t
  exact ⟨by rcases A.last.2.2 with h | h <;> omega, A.last.2.1⟩
theorem slice_lt {two : Bool} {x a : Nat} (h : x < 2) : sliceOf two x a < 2 * wide_ two := by
  unfold sliceOf; rcases wide_is two with h' | h' <;> rw [h'] <;> omega
/-- At a claim's end one of the two holds. -/
theorem Cl.Fit.ends (F : c.Fit W t M E) {n : Nat} (hn : n ≤ (W.runs t).length) (hp : W.Past t n) (hq : W.pc t n = c.q) : ∃ i0, (∃ x a, c.Won W t M E i0 n x a) ∨ c.Lost W t M E i0 n := by
  have o := F.text.ord
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (not_first W (t := t) (i := n) (by rw [hq]; omega))
  obtain ⟨i0, d, g, h1, h2, h3, h4⟩ := F.out (j := j) hn hp hq
  match g, h3, h4 with
  | none, h3, h4 => exact ⟨i0, .inr ⟨h1, hq, ⟨d, h2, h3⟩, h4⟩⟩
  | some (x, a), h3, h4 => exact ⟨i0, .inl ⟨x, a, h1, hq, ⟨d, h2, h3⟩, h4.1, h4.2.1, h4.2.2⟩⟩

/-- Where a claim that held goes on: line `K` jumps to `u` if it failed, else to the lines `D`, which are come to in no other way. -/
structure Cl.On (c : Cl) (K u : Nat) (D : List (Nat × Nat)) : Prop where
  jump : brOk K u (.var c.f) = true
  line : c.q ≤ K ∧ headOf K = c.q ∧ K < tlen
  dom : domOk K D = true
  out : within D K = false ∧ within D c.q = false ∧ within D u = false
  own : headOfVar c.f = some c.q ∧ headOfVar c.bl = some c.q ∧ headOfVar c.sl = some c.q
  big : 100000 ≤ c.f ∧ 100000 ≤ c.bl ∧ 100000 ≤ c.sl
theorem onA : clA.On 1184 2626 [(1185, 1211)] := by constructor <;> decide +kernel
theorem onB : clB.On 2849 2942 [(2850, 2942)] := by constructor <;> decide +kernel
theorem onC : clC.On 3004 3093 [(3005, 3093)] := by constructor <;> decide +kernel
theorem onD : clD.On 3188 3215 [(3189, 3215)] := by constructor <;> decide +kernel

/-- **Behind its last line's jump a claim has got a ticket, and what it is stays.** -/
theorem Cl.Fit.behind (F : c.Fit W t M E) {K u : Nat} {D : List (Nat × Nat)} (O : c.On K u D) {i : Nat} (hi : i ≤ (W.runs t).length) (hp : W.Past t i) (hl : W.pc t i < tlen) (hin : within D (W.pc t i) = true) :
    ∃ i0 n x a, n < i ∧ c.Won W t M E i0 n x a ∧ (∀ y, n ≤ y → y ≤ i → c.q ≤ W.pc t y ∧ W.pc t y ≤ K ∨ within D (W.pc t y) = true) ∧ W.ρ t i c.bl = a / wide_ c.two ∧ W.ρ t i c.sl = sliceOf c.two x a := by
  have T := W.way t
  obtain ⟨j, j1, j2, j3⟩ := T.since_dom O.dom hi hin hl
  have j2 : W.pc t j = K := j2
  obtain ⟨o1, o2, o3⟩ := O.line
  have hj : j < (W.runs t).length := by omega
  obtain ⟨g1, g2, g3, g4⟩ := to_head W hj.le j2 (by unfold len; unfold tlen at o3; omega)
  rw [o2] at g1 g2 g3 g4
  have hn : j - (K - c.q) ≤ j := by omega
  generalize hn0 : j - (K - c.q) = n at *
  have stay : ∀ y, n ≤ y → y ≤ i → c.q ≤ W.pc t y ∧ W.pc t y ≤ K ∨ within D (W.pc t y) = true := fun y h1 h2 => by
    by_cases h : y ≤ j
    · left; rw [g3 y h1 h]; omega
    · exact .inr (j3 y (by omega) h2)
  have kept : ∀ v, headOfVar v = some c.q → 100000 ≤ v → W.ρ t i v = W.ρ t n v := fun v h1 h2 => T.same h1 h2 (by omega) hi fun m h3 h4 h5 => by
    have h5 : W.pc t m = c.q := h5
    by_cases h : m ≤ j
    · have := g3 m h3.le h; omega
    · have := j3 m (by omega) h4
      rw [show (W.st t m).pc = c.q from h5, O.out.2.1] at this; cases this
  obtain ⟨i0, h | h⟩ := F.ends (hn.trans hj.le) (hp.mono (by omega)) g2
  · obtain ⟨x, a, h⟩ := h
    exact ⟨i0, n, x, a, by omega, h, stay, by rw [kept _ O.own.2.1 O.big.2.1]; exact h.blk, by rw [kept _ O.own.2.2 O.big.2.2]; exact h.slice⟩
  · exfalso
    obtain ⟨r, l1, l2⟩ := brOk_is O.jump
    have h1 := (took_br hj j2 l1 l2).2 fun h2 => by
      have := j3 (j + 1) (by omega) (by omega)
      rw [show (W.st t (j + 1)).pc = u from h2, O.out.2.2] at this; cases this
    have h2 : W.ρ t j c.f = W.ρ t n c.f := g4 _ (.inl O.big.1)
    have h1 : W.ρ t j c.f = 0 := h1
    rw [h2, h.flag] at h1; cases h1

/-! ## A task's words -/

theorem heads93 : predT 3093 = [2941, 3004, 3092] ∧ (cutOf 3093).isSome = true ∧ headOf 3107 = 3093 ∧ headOf 3110 = 3110 := by decide +kernel
theorem jump93 : brOk 3093 3118 (.var 140708) = true := by decide +kernel
theorem edges93 : ((140707, some (Term.lit 1)) ∈ edge 2941 3093 ∧ (140709, some (Term.unary .mov (.var 138145))) ∈ edge 2941 3093 ∧ (140710, some (Term.unary .mov (.var 138146))) ∈ edge 2941 3093) ∧ (140708, some (Term.lit 1)) ∈ edge 3004 3093 ∧
    (140707, some (Term.var (ans 3092 4))) ∈ edge 3092 3093 ∧ (140709, some (Term.var (ans 3092 6))) ∈ edge 3092 3093 ∧ (140710, some (Term.var (ans 3092 7))) ∈ edge 3092 3093 := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;> decide +kernel
theorem dsts92 : (Instr.dsts (line 3092).2)[4]? = some 2299 ∧ (Instr.dsts (line 3092).2)[6]? = some 2301 ∧ (Instr.dsts (line 3092).2)[7]? = some 2302 := by decide +kernel

namespace World
/-- **At line 3093 the experts' loop has got a ticket or leaves**: a first product's by its first claim, a second one's by the other. -/
theorem at93 {M1 M2 : Nat} {E1 E2 : Prop} (F1 : clB.Fit W t M1 E1) (F2 : clC.Fit W t M2 E2) {j : Nat} (hj : j < (W.runs t).length) (hp : W.Past t (j + 1)) (hq : W.pc t (j + 1) = 3093) :
    (W.pc t j = 2941 ∧ ∃ i0 n x a, n < j ∧ clB.Won W t M1 E1 i0 n x a ∧ (∀ y, n ≤ y → y ≤ j → 2848 ≤ W.pc t y ∧ W.pc t y < 2942) ∧ W.ρ t (j + 1) 140707 = 1 ∧ W.ρ t (j + 1) 140710 = a / 12 ∧ W.ρ t (j + 1) 140709 = sliceOf false x a) ∨
    (W.pc t j = 3092 ∧ ∃ i0 n x a, n < j ∧ clC.Won W t M2 E2 i0 n x a ∧ (∀ y, n ≤ y → y ≤ j → 2995 ≤ W.pc t y ∧ W.pc t y < 3093) ∧ W.ρ t (j + 1) 140707 = 2 ∧ W.ρ t (j + 1) 140710 = a / 14 ∧ W.ρ t (j + 1) 140709 = sliceOf true x a) ∨
    (W.pc t j = 3004 ∧ W.ρ t (j + 1) 140708 = 1) := by
  have hpr := came_from W hj hq (by decide) (by decide) heads93.2.1
  rw [heads93.1] at hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
  have hpj := hp.mono (Nat.le_succ j)
  rcases hpr with h | h | h
  · left
    obtain ⟨i0, n, x, a, h1, h2, h3, h4, h5⟩ := F1.behind onB hj.le hpj (by rw [h]; decide) (by rw [h]; decide)
    refine ⟨h, i0, n, x, a, h1, h2, fun y a b => ?_, edge_far W hj h hq rfl edges93.1.1 rfl, ?_, ?_⟩
    · have := h3 y a b
      simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at this
      change 2848 ≤ _ ∧ _ ≤ 2849 ∨ _ at this; omega
    · rw [edge_far W hj h hq rfl edges93.1.2.2 (by decide)]; exact h4
    · rw [edge_far W hj h hq rfl edges93.1.2.1 (by decide)]; exact h5
  · exact .inr (.inr ⟨h, edge_far W hj h hq rfl edges93.2.1 rfl⟩)
  · right; left
    obtain ⟨i0, n, x, a, h1, h2, h3, h4, h5⟩ := F2.behind onC hj.le hpj (by rw [h]; decide) (by rw [h]; decide)
    have hr := spin_regs hj hpj h
    have ev : ∀ {v i x y}, (v, some (Term.var (ans 3092 i))) ∈ edge 3092 3093 → i < 8 → (Instr.dsts (line 3092).2)[i]? = some x → (W.st t (j + 1)).regs x = some y → W.ρ t (j + 1) v = y := fun {v i x y} e1 e2 e3 e4 => by
      rw [(W.way t).enters' hj h hq rfl e1]
      simp only [Term.eval, bump]
      rw [ite_eq_left (by unfold ans; omega), show ans 3092 i - ans 3092 0 = i by unfold ans; omega, e3]
      change ((W.st t (j + 1)).regs x).getD 0 = y
      rw [e4]; rfl
    refine ⟨h, i0, n, x, a, h1, h2, fun y a b => ?_, ev (i := 4) edges93.2.2.1 (by decide) dsts92.1 (hr (2299, 2) (by simp)), ?_, ?_⟩
    · have := h3 y a b
      simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at this
      change 2995 ≤ _ ∧ _ ≤ 3004 ∨ _ at this; omega
    · rw [ev (i := 7) edges93.2.2.2.2 (by decide) dsts92.2.2 (hr (2302, W.ρ t j 139938) (by simp))]; exact h4
    · rw [ev (i := 6) edges93.2.2.2.1 (by decide) dsts92.2.1 (hr (2301, W.ρ t j 139937) (by simp))]; exact h5

/-- From a line behind 3093 in its block: the head came by one of the two claims. -/
theorem at07 {M1 M2 : Nat} {E1 E2 : Prop} (F1 : clB.Fit W t M1 E1) (F2 : clC.Fit W t M2 E2) {i : Nat} (hi : i ≤ (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = 3107) :
    ∃ j, j + 1 ≤ i ∧ W.pc t (j + 1) = 3093 ∧ (∀ v, 100000 ≤ v → W.ρ t i v = W.ρ t (j + 1) v) ∧ (∀ y, j + 1 ≤ y → y ≤ i → W.pc t y = 3093 + (y - (j + 1))) ∧ W.pc t j ≠ 3004 := by
  obtain ⟨g1, g2, g3, g4⟩ := to_head W hi hpc (by decide)
  rw [heads93.2.2.1] at g1 g2 g3 g4
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (not_first W (t := t) (i := i - (3107 - 3093)) (by rw [g2]; decide))
  rw [hj] at g2 g3 g4
  refine ⟨j, by omega, g2, fun v hv => g4 v (.inl hv), g3, fun h => ?_⟩
  have h1 : W.ρ t (j + 1) 140708 = 1 := edge_far W (by omega) h g2 rfl edges93.2.1 rfl
  obtain ⟨r, l1, l2⟩ := brOk_is jump93
  have h2 := (took_br (by omega) g2 l1 l2).2 (by rw [show W.pc t (j + 1 + 1) = _ from g3 (j + 1 + 1) (by omega) (by omega)]; omega)
  simp only [Term.eval] at h2
  rw [h1] at h2; cases h2
end World

/-- What kinds of tasks there are: 0 the end, 1 and 2 an expert's products by its two matrices, 3 and 4 the shared expert's; with the slice below 24 or 28, and the shared expert's tile below 11. -/
def Kinds (kd b s : Nat) : Prop := kd = 0 ∧ b = 0 ∧ s = 0 ∨ kd = 1 ∧ s < 24 ∨ kd = 2 ∧ s < 28 ∨ kd = 3 ∧ s < 24 ∧ b < 11 ∨ kd = 4 ∧ s < 28 ∧ b < 11
theorem shared_tile_ {two : Bool} {B a : Nat} (hB : B ≤ 11) (h : a < Arith.lim B two) : a / wide_ two < 11 := by
  rw [lim_wide] at h
  exact lt_of_lt_of_le (Nat.div_lt_of_lt_mul h) hB
namespace World
/-- **The kind, tile and slice that a scheduler has where it tells a task**, whatever the ranks have said of their rows. -/
theorem words_at {u : Thread k} {iu : Nat} (hi : iu < (W.runs u).length) (hp : W.Past u iu) {T : List Term} (hT : (W.pc u iu, T) ∈ taskT8) :
    ∃ kd b s, Kinds kd b s ∧ (∀ tm, T[0]? = some tm → tm.eval (W.ρ u iu) % 2 ^ 32 = kd) ∧ (∀ tm, T[4]? = some tm → tm.eval (W.ρ u iu) % 2 ^ 32 = b) ∧ ∀ tm, T[3]? = some tm → tm.eval (W.ρ u iu) % 2 ^ 32 = s := by
  have hB := (shared_few W.set).2.2
  simp only [taskT8, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hT
  rcases hT with ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩
  · obtain ⟨i0, n, x, a, -, h2, -, h4, h5⟩ := fitA.behind onA hi.le hp (by rw [h]; decide) (by rw [h]; decide)
    obtain ⟨l1, l2⟩ := h2.low
    have h6 := shared_tile_ hB l2
    have h7 : W.ρ u iu 116386 < 24 := by rw [show W.ρ u iu 116386 = _ from h5]; exact slice_lt l1
    rw [show a / wide_ false = W.ρ u iu 116385 from h4.symm] at h6
    refine ⟨3, W.ρ u iu 116385, W.ρ u iu 116386, .inr (.inr (.inr (.inl ⟨rfl, h7, h6⟩))), fun tm h => ?_, fun tm h => ?_, fun tm h => ?_⟩ <;> cases h
    · rfl
    · exact Nat.mod_eq_of_lt (h6.trans (by decide))
    · exact Nat.mod_eq_of_lt (h7.trans (by decide))
  · exact (dead hi.le hp (by rw [h]; decide)).elim
  · obtain ⟨B, F1, F2⟩ := fits_some W u
    obtain ⟨j, j1, j2, j3, -, j4⟩ := at07 F1 F2 hi.le hp h
    rcases at93 F1 F2 (by omega) (hp.mono j1) j2 with ⟨-, i0, n, x, a, -, h2, -, e1, -, e3⟩ | ⟨-, i0, n, x, a, -, h2, -, e1, -, e3⟩ | ⟨h1, -⟩
    · have h7 : W.ρ u iu 140709 < 24 := by rw [j3 _ (by decide), e3]; exact slice_lt h2.low.1
      refine ⟨1, W.ρ u iu 140710 % 2 ^ 32, W.ρ u iu 140709, .inr (.inl ⟨rfl, h7⟩), fun tm h => ?_, fun tm h => ?_, fun tm h => ?_⟩ <;> cases h
      · simp only [Term.eval]; rw [j3 _ (by decide), e1]; rfl
      · rfl
      · exact Nat.mod_eq_of_lt (h7.trans (by decide))
    · have h7 : W.ρ u iu 140709 < 28 := by rw [j3 _ (by decide), e3]; exact slice_lt h2.low.1
      refine ⟨2, W.ρ u iu 140710 % 2 ^ 32, W.ρ u iu 140709, .inr (.inr (.inl ⟨rfl, h7⟩)), fun tm h => ?_, fun tm h => ?_, fun tm h => ?_⟩ <;> cases h
      · simp only [Term.eval]; rw [j3 _ (by decide), e1]; rfl
      · rfl
      · exact Nat.mod_eq_of_lt (h7.trans (by decide))
    · exact absurd h1 j4
  · obtain ⟨i0, n, x, a, -, h2, -, h4, h5⟩ := fitD.behind onD hi.le hp (by rw [h]; decide) (by rw [h]; decide)
    obtain ⟨l1, l2⟩ := h2.low
    have h6 := shared_tile_ hB l2
    have h7 : W.ρ u iu 142498 < 28 := by rw [show W.ρ u iu 142498 = _ from h5]; exact slice_lt l1
    rw [show a / wide_ true = W.ρ u iu 142497 from h4.symm] at h6
    refine ⟨4, W.ρ u iu 142497, W.ρ u iu 142498, .inr (.inr (.inr (.inr ⟨rfl, h7, h6⟩))), fun tm h => ?_, fun tm h => ?_, fun tm h => ?_⟩ <;> cases h
    · rfl
    · exact Nat.mod_eq_of_lt (h6.trans (by decide))
    · exact Nat.mod_eq_of_lt (h7.trans (by decide))
  · refine ⟨0, 0, 0, .inl ⟨rfl, rfl, rfl⟩, fun tm h => ?_, fun tm h => ?_, fun tm h => ?_⟩ <;> cases h <;> rfl

/-- **What any lane reads of a task, whatever the ranks have said of their rows**: its kind is at most 4 and its slice at most 27; of the shared expert it is one of 11 tiles, and at a first matrix one of 24 slices (`Kinds`). -/
theorem told_low {c n x y : Nat} {u : Thread k} {iu : Nat} (h : W.Told8 c n x y u iu) : (x = 0 → y ≤ 4) ∧ (x = 3 → y ≤ 27) := by
  obtain ⟨h1, h2, -, -, -, -, T, tm, h3, h4, rfl⟩ := h
  obtain ⟨kd, b, s, h5, h6, -, h7⟩ := words_at h1 h2 h3
  unfold Kinds at h5
  refine ⟨fun h => ?_, fun h => ?_⟩ <;> subst h
  · rw [h6 _ h4]; omega
  · rw [h7 _ h4]; omega
theorem tasked_low {c n kd b s : Nat} (h : W.Tasked c n kd b s) : Kinds kd b s := by
  obtain ⟨⟨u, iu, a⟩, ⟨u1, iu1, a1⟩, ⟨u2, iu2, a2⟩⟩ := h
  obtain ⟨rfl, rfl⟩ := told_one a a1
  obtain ⟨rfl, rfl⟩ := told_one a a2
  obtain ⟨h1, h2, -, -, -, -, T, tm, h3, h4, rfl⟩ := a
  obtain ⟨-, -, -, -, -, -, T1, tm1, h5, h6, rfl⟩ := a1
  obtain ⟨-, -, -, -, -, -, T2, tm2, h7, h8, rfl⟩ := a2
  have one : ∀ {p : Nat} {T T' : List Term}, (p, T) ∈ taskT8 → (p, T') ∈ taskT8 → T = T' := fun {p T T'} a b => by
    simp only [taskT8, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at a b
    rcases a with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases b with ⟨b, rfl⟩ | ⟨b, rfl⟩ | ⟨b, rfl⟩ | ⟨b, rfl⟩ | ⟨b, rfl⟩ <;> first | rfl | cases b
  obtain rfl := one h3 h5
  obtain rfl := one h3 h7
  obtain ⟨kd, b, s, g1, g2, g3, g4⟩ := words_at h1 h2 h3
  rw [g2 _ h4, g3 _ h6, g4 _ h8]; exact g1
end World
end Lachesis.MegaMoeEightGpus
