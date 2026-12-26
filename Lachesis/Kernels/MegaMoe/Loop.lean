import Kernels.MegaMoe.Count

/-!
# What a loop's numbers are at each turn

`Way.loop`: what holds at the `n`-th visit to a head, turn by turn. `Way.flip`: the pair of a slot and a phase that a thread changes at each turn, `n % 2` and `n / 2 % 2`. -/

namespace Lachesis.MegaMoe
open Front Flow Warp

set_option maxRecDepth 100000

theorem own_heads : ((List.range headList.length).all fun j => match headList[j]? with
    | some q => (match cutOf q with | some B => Nat.beq B.lo (100000 + 256 * j) && Nat.ble B.hi (100256 + 256 * j) | none => false)
    | none => false) = true := by decide +kernel

/-- The head whose block has a number. -/
def headOfVar (v : Nat) : Option Nat := headList[(v - 100000) / 256]?

theorem own_head {q v : Nat} (h : ownBy q v = true) (hq : q < len) : headOfVar v = some q := by
  unfold ownBy at h; split at h
  · rename_i B hB
    have h1 := List.all_eq_true.1 heads_all q (List.mem_range.2 hq)
    rw [hB] at h1
    have h1 : q ∈ headList := by simpa using h1
    obtain ⟨j, hj, h2⟩ := List.getElem_of_mem h1
    have h3 := List.all_eq_true.1 own_heads j (List.mem_range.2 hj)
    rw [List.getElem?_eq_getElem hj, h2] at h3
    simp only [hB, Bool.and_eq_true, beq_dec, ble_dec, decide_eq_true_eq] at h3
    simp only [own, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at h
    unfold headOfVar
    rw [show (v - 100000) / 256 = j by omega, List.getElem?_eq_getElem hj, h2]
  · cases h

/-- Whether number `v` becomes `t` on the way from `p` to `q`, up to moves. -/
def sets (p q v : Nat) (t : Term) : Bool := (edge p q).any fun (w, u) => Nat.beq w v && (match u with | some u => sameT (strip u) t | none => false)

/-- The terms of numbers from 100000 on. -/
def late : Term → Bool
  | .lit _ => true
  | .var v => Nat.ble 100000 v
  | .unary _ x | .part x _ _ | .disp x _ _ => late x
  | .binary _ x y => late x && late y
  | .ternary _ x y z => late x && late y && late z

variable {e : Env Nat Loc} {rs : List Rec} {z : State} {st : Nat → State} {ρ : Nat → Valuation}

theorem bump_late {p v : Nat} {s : State} {ρ : Valuation} (hp : p < len) (h : 100000 ≤ v) : bump p s ρ v = ρ v := by
  simp only [bump]; rw [ite_eq_right (by unfold ans; unfold len at hp; omega)]

theorem eval_congr {ρ ρ' : Valuation} (h : ∀ v, 100000 ≤ v → ρ v = ρ' v) : ∀ {t : Term}, late t = true → t.eval ρ = t.eval ρ'
  | .lit _, _ => rfl
  | .var v, hv => h v (by simpa [late, ble_dec] using hv)
  | .unary _ x, hv => by simp only [Term.eval]; rw [eval_congr h (t := x) hv]
  | .part x _ _, hv => by simp only [Term.eval]; rw [eval_congr h (t := x) hv]
  | .disp x _ _, hv => by simp only [Term.eval]; rw [eval_congr h (t := x) hv]
  | .binary _ x y, hv => by
    simp only [late, Bool.and_eq_true] at hv
    simp only [Term.eval]; rw [eval_congr h hv.1, eval_congr h hv.2]
  | .ternary _ x y w, hv => by
    simp only [late, Bool.and_eq_true] at hv
    simp only [Term.eval]; rw [eval_congr h hv.1.1, eval_congr h hv.1.2, eval_congr h hv.2]

theorem flip_next (n : Nat) : AluOp.apply (.xor 32) [n % 2, 1] = (n + 1) % 2 ∧ AluOp.apply (.xor 32) [n / 2 % 2, AluOp.apply .selp [1, 0, AluOp.apply (.setp .eq 32 false) [n % 2, 1]]] = (n + 1) / 2 % 2 := by
  have h1 : n % 2 = 0 ∨ n % 2 = 1 := by omega
  have h2 : n / 2 % 2 = 0 ∨ n / 2 % 2 = 1 := by omega
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1, h2] <;> refine ⟨?_, ?_⟩ <;> first | (rw [show (n + 1) % 2 = 0 by omega]; decide) | (rw [show (n + 1) % 2 = 1 by omega]; decide) | (rw [show (n + 1) / 2 % 2 = 0 by omega]; decide) | (rw [show (n + 1) / 2 % 2 = 1 by omega]; decide)

namespace Way
variable (T : Way e rs z st ρ) {i j : Nat}
include T

theorem set (hi : i < rs.length) {p q v : Nat} (hp : (st i).pc = p) (hq : (st (i + 1)).pc = q) {t : Term} (h : sets p q v t = true) (ht : late t = true) : ρ (i + 1) v = t.eval (ρ i) := by
  subst hp hq
  obtain ⟨⟨w, u⟩, h1, h2⟩ := List.any_eq_true.1 h
  simp only [Bool.and_eq_true, beq_dec, decide_eq_true_eq] at h2
  obtain ⟨rfl, h2⟩ := h2
  split at h2
  · rename_i u
    rw [T.enters hi h1, ← strip_eval, sameT_eq h2]
    exact eval_congr (fun v hv => bump_late (T.pc_lt hi) hv) ht
  · cases h2

/-- What holds at each visit to a head. -/
theorem loop {H : Nat} (H0 : H ≠ 0) (F : Nat → Nat → Prop)
    (first : ∀ {i}, i < rs.length → (st (i + 1)).pc = H → (st i).pc ∈ predT H → cnt st H (i + 1) = 0 → F 0 (i + 1))
    (again : ∀ {i j}, j ≤ i → i < rs.length → (st j).pc = H → (st (i + 1)).pc = H → (st i).pc ∈ predT H → cnt st H (i + 1) = cnt st H j + 1 → (∀ m, j < m → m ≤ i → (st m).pc ≠ H) → F (cnt st H j) j → F (cnt st H j + 1) (i + 1))
    (hc : (cutOf H).isSome) (hl : H < len) : ∀ {i}, i ≤ rs.length → (st i).pc = H → F (cnt st H i) i := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro hi hp
  cases i with
  | zero => rw [T.pc0] at hp; exact absurd hp.symm H0
  | succ i =>
    have h1 := (T.came (i := i) (by omega) (by omega)).2
    rw [hp] at h1
    obtain ⟨B, hB⟩ := Option.isSome_iff_exists.1 hc
    rw [hB] at h1
    cases hn : cnt st H (i + 1) with
    | zero => exact first (by omega) hp h1 hn
    | succ n =>
      obtain ⟨j, h2, h3, h4, h5⟩ := T.last_visit hn
      subst h4
      exact again (by omega) (by omega) h3 hp h1 hn (fun m h6 h7 => h5 m h6 (by omega)) (ih j h2 (by omega) h3)

/-- A block's own number between two visits. -/
theorem same {H v : Nat} (hv : headOfVar v = some H) (hv' : 100000 ≤ v) (hij : i ≤ j) (hj : j ≤ rs.length) (h : ∀ m, i < m → m ≤ j → (st m).pc ≠ H) : ρ j v = ρ i v :=
  T.hold (fun q hq hw => by have := own_head hw hq; rw [hv] at this; exact (Option.some.inj this).symm) hv' hij hj h

/-- Before a head's first visit, or after one: by the line before it. -/
def _root_.Lachesis.MegaMoe.flipOk (H a b : Nat) (fr D : List (Nat × Nat)) : Bool :=
  (predT H).all fun p => (within fr p && sets p H a (.lit 0) && sets p H b (.lit 0)) ||
    (within D p && sets p H a (.binary (.xor 32) (.var a) (.lit 1)) &&
      sets p H b (.binary (.xor 32) (.var b) (.ternary .selp (.lit 1) (.lit 0) (.binary (.setp .eq 32 false) (.var a) (.lit 1)))))

theorem flip {H a b : Nat} {fr D : List (Nat × Nat)} (hH : H ≠ 0 ∧ (cutOf H).isSome ∧ H < len ∧ headOfVar a = some H ∧ headOfVar b = some H ∧ 100000 ≤ a ∧ 100000 ≤ b)
    (hf : ∀ {i}, i ≤ rs.length → within fr (st i).pc = true → cnt st H i = 0) (hfr : within fr H = false) (hD : domOk H D = true) (ok : flipOk H a b fr D = true) :
    ∀ {i}, i ≤ rs.length → (st i).pc = H → ρ i a = cnt st H i % 2 ∧ ρ i b = cnt st H i / 2 % 2 := by
  obtain ⟨H0, hc, hl, ha, hb, ha', hb'⟩ := hH
  refine T.loop H0 (fun n i => ρ i a = n % 2 ∧ ρ i b = n / 2 % 2) ?_ ?_ hc hl
  · intro i hi hp h1 h2
    have := List.all_eq_true.1 ok _ h1
    simp only [Bool.or_eq_true, Bool.and_eq_true] at this
    rcases this with ⟨⟨-, h3⟩, h4⟩ | ⟨⟨h3, -⟩, -⟩
    · exact ⟨T.set hi rfl hp h3 rfl, T.set hi rfl hp h4 rfl⟩
    · have h5 := T.dom hD (i := i) (by omega) h3 (T.pc_lt hi)
      simp only [cnt] at h2; omega
  · intro i j hij hi hj hp h1 h2 h3 ⟨h4, h5⟩
    have := List.all_eq_true.1 ok _ h1
    simp only [Bool.or_eq_true, Bool.and_eq_true] at this
    rcases this with ⟨⟨h6, -⟩, -⟩ | ⟨⟨-, h6⟩, h7⟩
    · have h7 := hf (by omega) h6
      have h8 := T.cnt_mono (K := H) (i := j + 1) (j := i + 1) (by omega)
      have h9 : cnt st H (j + 1) = cnt st H j + 1 := by simp only [cnt, hj, ite_true]
      simp only [cnt] at h2 h8 h9
      by_cases h : (st i).pc = H
      · rw [h, hfr] at h6; cases h6
      · rw [ite_eq_right h] at h2; omega
    · rw [T.set hi rfl hp h6 (by simp [late, ble_dec, ha']), T.set hi rfl hp h7 (by simp [late, ble_dec, ha', hb'])]
      simp only [Term.eval, T.same ha ha' hij (by omega) h3, T.same hb hb' hij (by omega) h3, h4, h5]
      generalize cnt st H j = n
      exact flip_next n
end Way

/-! ## The slots of the task ring: each warp's loop over tasks, its waits and arrivals counted -/

section
theorem la0 : ∀ q < len, potOk (tab [(0, 248, 0), (1170, 1174, 0), (1367, 1372, 0)]) [(1372, 1)] q = true := tab_ok (by decide +kernel)
theorem laW : ∀ q < len, potOk (tab [(0, 248, 0), (1170, 1174, 0), (1367, 1373, 0), (1373, 1378, -1), (1378, 1555, 0)]) [(1377, 1), (1372, -1)] q = true := tab_ok (by decide +kernel)
theorem laE : ∀ q < len, potOk (tab [(0, 248, 0), (1170, 1174, 0), (1367, 1373, 0), (1373, 1389, -1), (1389, 1555, 0)]) [(1388, 1), (1372, -1)] q = true := tab_ok (by decide +kernel)
theorem laD : domOk 1372 [(1373, 1555)] = true := by decide +kernel
theorem lb0 : ∀ q < len, potOk (tab [(0, 248, 0), (1170, 1176, 0), (1177, 1184, 0)]) [(1681, 1)] q = true := tab_ok (by decide +kernel)
theorem lbW : ∀ q < len, potOk (tab [(0, 248, 0), (1170, 1176, 0), (1177, 1184, 0), (1555, 1682, 0), (1682, 1687, -1), (1687, 1917, 0)]) [(1686, 1), (1681, -1)] q = true := tab_ok (by decide +kernel)
theorem lbE : ∀ q < len, potOk (tab [(0, 248, 0), (1170, 1176, 0), (1177, 1184, 0), (1555, 1682, 0), (1682, 1697, -1), (1697, 1917, 0)]) [(1696, 1), (1681, -1)] q = true := tab_ok (by decide +kernel)
theorem lbD : domOk 1681 [(1555, 1681), (1682, 1917)] = true := by decide +kernel
theorem mm0 : ∀ q < len, potOk (tab [(0, 248, 0), (1170, 1172, 0), (1184, 1186, 0), (1921, 1923, 0), (1928, 1941, 0)]) [(2061, 1)] q = true := tab_ok (by decide +kernel)
theorem mmW : ∀ q < len, potOk (tab [(0, 248, 0), (1170, 1172, 0), (1184, 1186, 0), (1921, 1923, 0), (1928, 2062, 0), (2062, 2067, -1), (2067, 2331, 0)]) [(2066, 1), (2061, -1)] q = true := tab_ok (by decide +kernel)
theorem mmE : ∀ q < len, potOk (tab [(0, 248, 0), (1170, 1172, 0), (1184, 1186, 0), (1921, 1923, 0), (1928, 2062, 0), (2062, 2082, -1), (2082, 2331, 0)]) [(2081, 1), (2061, -1)] q = true := tab_ok (by decide +kernel)
theorem mmD : domOk 2061 [(1941, 2061), (2062, 2331)] = true := by decide +kernel
theorem re0 : ∀ q < len, potOk (tab [(0, 248, 0), (1170, 1172, 0), (1184, 1186, 0), (1921, 1928, 0)]) [(2439, 1)] q = true := tab_ok (by decide +kernel)
theorem reW : ∀ q < len, potOk (tab [(0, 248, 0), (1170, 1172, 0), (1184, 1186, 0), (1921, 1928, 0), (2348, 2440, 0), (2440, 2445, -1), (2445, 2580, 0)]) [(2444, 1), (2439, -1)] q = true := tab_ok (by decide +kernel)
theorem reE : ∀ q < len, potOk (tab [(0, 248, 0), (1170, 1172, 0), (1184, 1186, 0), (1921, 1928, 0), (2348, 2440, 0), (2440, 2459, -1), (2459, 2580, 0)]) [(2458, 1), (2439, -1)] q = true := tab_ok (by decide +kernel)
theorem reD : domOk 2439 [(2348, 2439), (2440, 2580)] = true := by decide +kernel
theorem ep0 : ∀ q < len, potOk (tab [(0, 248, 0), (1170, 1177, 0), (1184, 1189, 0), (2731, 2738, 0), (2739, 2910, 0)]) [(2910, 1)] q = true := tab_ok (by decide +kernel)
theorem epW : ∀ q < len, potOk (tab [(0, 248, 0), (1170, 1177, 0), (1184, 1189, 0), (2731, 2738, 0), (2739, 2911, 0), (2911, 2919, -1), (2919, 5395, 0)]) [(2918, 1), (2910, -1)] q = true := tab_ok (by decide +kernel)
theorem epE : ∀ q < len, potOk (tab [(0, 248, 0), (1170, 1177, 0), (1184, 1189, 0), (2731, 2738, 0), (2739, 2911, 0), (2911, 2947, -1), (2947, 5395, 0)]) [(2946, 1), (2910, -1)] q = true := tab_ok (by decide +kernel)
theorem epD : domOk 2910 [(2911, 5395)] = true := by decide +kernel
theorem sc0 : ∀ q < len, potOk (tab [(0, 248, 0), (1170, 1172, 0), (1184, 1188, 0), (1189, 1264, 0)]) [(1264, 1)] q = true := tab_ok (by decide +kernel)
theorem scW : ∀ q < len, potOk (tab [(0, 248, 0), (1170, 1172, 0), (1184, 1188, 0), (1189, 1265, 0), (1265, 1271, -1), (1271, 1367, 0), (2580, 2726, 0)]) [(1270, 1), (1264, -1)] q = true := tab_ok (by decide +kernel)
theorem scD : domOk 1264 [(1265, 1367), (2580, 2726)] = true := by decide +kernel
end

end Lachesis.MegaMoe
