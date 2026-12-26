import Kernels.MegaMoeEightGpus.Count

/-!
# What a loop's numbers are at each turn

`Way.loop`: what holds at the `n`-th visit to a head, turn by turn. `Way.flip`: the pair of a slot and a phase that a thread changes at each turn, `n % 2` and `n / 2 % 2`. -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp

set_option maxRecDepth 100000

/-- The heads in the order of their blocks' numbers. -/
def varHeads : List Nat := [0, 117, 127, 130, 136, 138, 143, 148, 188, 276, 277, 284, 298, 313, 317, 363, 400, 437, 445, 481, 485, 493, 514, 544, 548, 570, 590, 591, 595, 659, 682, 710, 722, 760, 777, 782, 798, 816, 821, 829, 860, 874, 875, 889, 905, 915, 971, 972, 1003, 1010, 1017, 1038, 1042, 1051, 1073, 1084, 1088, 1095, 1102, 1107, 1131, 1150, 1158, 1174, 1184, 1204, 1211, 1216, 1288, 1304, 1306, 1307, 1316, 1325, 1327, 1328, 1345, 1350, 1380, 1389, 1419, 1429, 1443, 1450, 1453, 1488, 1504, 1550, 1568, 1611, 1623, 1631, 1656, 1658, 1659, 1668, 1670, 1671, 1705, 1740, 1757, 1800, 1818, 1861, 1879, 1922, 1940, 1952, 1959, 1974, 1979, 2060, 2073, 2085, 2094, 2176, 2243, 2256, 2268, 2340, 2353, 2365, 2377, 2390, 2394, 2397, 2417, 2447, 2477, 2485, 2514, 2534, 2561, 2588, 2615, 2626, 2633, 2652, 2661, 2677, 2688, 2708, 2715, 2723, 2745, 2784, 2808, 2819, 2834, 2848, 2892, 2933, 2942, 2953, 2965, 2980, 2995, 3047, 3088, 3093, 3110, 3118, 3126, 3145, 3157, 3173, 3188, 3208, 3215, 3232, 3245, 3249, 3257, 3274, 3428, 3488, 3509, 3512, 3614, 3707, 3807, 3900, 3934, 3964, 3994, 4024, 4043, 4045, 4056, 4064, 4163, 4256, 4356, 4449, 4482, 4512, 4542, 4572, 4591, 4603, 4604, 4612, 4711, 4804, 4904, 5001, 5034, 5064, 5094, 5124, 5143, 5155, 5156, 5178, 5187, 5189, 5206, 5207, 5218, 5224, 5230, 5238, 5244, 5252, 5258, 5266, 5272, 5395, 5405, 5411, 5419, 5425, 5433, 5439, 5447, 5453, 5577, 5587, 5593, 5601, 5607, 5615, 5621, 5629, 5635, 5763, 5767, 5772, 5785, 5800, 5835, 5843, 5858, 5894, 5898, 6016, 6049, 6053, 6367, 6483, 6486, 6487, 6492, 6497, 1185, 2689, 2850, 3005, 3189, 5217, 5325, 5343, 5361, 5379, 5507, 5525, 5543, 5561, 5693, 5711, 5729, 5747, 6503]

theorem var_heads : (headList.all varHeads.contains) = true := by decide +kernel
theorem own_heads : ((List.range varHeads.length).all fun j => match varHeads[j]? with
    | some q => (match cutOf q with | some B => Nat.beq B.lo (100000 + 256 * j) && Nat.ble B.hi (100256 + 256 * j) | none => false)
    | none => false) = true := by decide +kernel

/-- The head whose block has a number. -/
def headOfVar (v : Nat) : Option Nat := varHeads[(v - 100000) / 256]?

theorem own_head {q v : Nat} (h : ownBy q v = true) (hq : q < len) : headOfVar v = some q := by
  unfold ownBy at h; split at h
  · rename_i B hB
    have h1 := List.all_eq_true.1 heads_all q (List.mem_range.2 hq)
    rw [hB] at h1
    have h1 : q ∈ varHeads := by simpa using List.all_eq_true.1 var_heads q (by simpa using h1)
    obtain ⟨j, hj, h2⟩ := List.getElem_of_mem h1
    have h3 := List.all_eq_true.1 own_heads j (List.mem_range.2 hj)
    rw [List.getElem?_eq_getElem hj, h2] at h3
    simp only [hB, Bool.and_eq_true, beq_dec, ble_dec, decide_eq_true_eq] at h3
    simp only [owns, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at h
    unfold headOfVar
    rw [show (v - 100000) / 256 = j by omega, List.getElem?_eq_getElem hj, h2]
  · cases h

/-- A term without its moves. -/
def strip : Term → Term
  | .unary .mov x => strip x
  | .unary o x => .unary o (strip x)
  | .binary o x y => .binary o (strip x) (strip y)
  | .ternary o x y z => .ternary o (strip x) (strip y) (strip z)
  | .part x a b => .part (strip x) a b
  | .disp x a b => .disp (strip x) a b
  | t => t

theorem strip_eval (ρ : Valuation) : ∀ t : Term, (strip t).eval ρ = t.eval ρ
  | .lit _ => rfl
  | .var _ => rfl
  | .unary o x => by
    unfold strip; split
    · rename_i heq; cases heq; rw [strip_eval ρ]; rfl
    · rename_i heq; cases heq; simp only [Term.eval, strip_eval ρ]
    all_goals first | rfl | (rename_i heq; cases heq)
  | .binary o x y => by simp only [strip, Term.eval, strip_eval ρ]
  | .ternary o x y z => by simp only [strip, Term.eval, strip_eval ρ]
  | .part x a b => by simp only [strip, Term.eval, strip_eval ρ]
  | .disp x a b => by simp only [strip, Term.eval, strip_eval ρ]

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
    (hc : (cutOf H).isSome) (hl : H < tlen) : ∀ {i}, i ≤ rs.length → (st i).pc = H → F (cnt st H i) i := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro hi hp
  cases i with
  | zero => have := T.pc0; have := T.code.cases; unfold tlen at hl; omega
  | succ i =>
    have h1 := (T.came (i := i) (by omega) (by omega) (by omega)).2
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
def _root_.Lachesis.MegaMoeEightGpus.flipOk (H a b : Nat) (fr D : List (Nat × Nat)) : Bool :=
  (predT H).all fun p => (within fr p && sets p H a (.lit 0) && sets p H b (.lit 0)) ||
    (within D p && sets p H a (.binary (.xor 32) (.var a) (.lit 1)) &&
      sets p H b (.binary (.xor 32) (.var b) (.ternary .selp (.lit 1) (.lit 0) (.binary (.setp .eq 32 false) (.var a) (.lit 1)))))

theorem flip {H a b : Nat} {fr D : List (Nat × Nat)} (hH : H ≠ 0 ∧ (cutOf H).isSome ∧ H < tlen ∧ headOfVar a = some H ∧ headOfVar b = some H ∧ 100000 ≤ a ∧ 100000 ≤ b)
    (hf : ∀ {i}, i ≤ rs.length → within fr (st i).pc = true → cnt st H i = 0) (hfr : within fr H = false) (hlt : ∀ p ∈ predT H, p < tlen) (hD : domOk H D = true) (ok : flipOk H a b fr D = true) :
    ∀ {i}, i ≤ rs.length → (st i).pc = H → ρ i a = cnt st H i % 2 ∧ ρ i b = cnt st H i / 2 % 2 := by
  obtain ⟨H0, hc, hl, ha, hb, ha', hb'⟩ := hH
  refine T.loop H0 (fun n i => ρ i a = n % 2 ∧ ρ i b = n / 2 % 2) ?_ ?_ hc hl
  · intro i hi hp h1 h2
    have := List.all_eq_true.1 ok _ h1
    simp only [Bool.or_eq_true, Bool.and_eq_true] at this
    rcases this with ⟨⟨-, h3⟩, h4⟩ | ⟨⟨h3, -⟩, -⟩
    · exact ⟨T.set hi rfl hp h3 rfl, T.set hi rfl hp h4 rfl⟩
    · have h5 := T.dom hD (i := i) (by omega) h3 (hlt _ h1)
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

/-! ## A pair that several loops hand on

The scheduler goes on with its slot and phase from one loop to the next. `P` says for a line which two numbers they are; `(0, 0)` where none has begun. -/

/-- How often a thread has been at one of the lines `fl`. -/
def turns (st : Nat → State) (fl : List Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => turns st fl i + bif fl.any (Nat.beq (st i).pc) then 1 else 0

theorem turns_eq {st : Nat → State} {i : Nat} : ∀ {fl : List Nat}, fl.Nodup → turns st fl i = (fl.map fun K => cnt st K i).sum := by
  intro fl hf
  induction i with
  | zero => simp [turns, cnt]
  | succ i ih =>
    have key : ∀ fl : List Nat, fl.Nodup → (fl.map fun K => cnt st K (i + 1)).sum = (fl.map fun K => cnt st K i).sum + bif fl.any (Nat.beq (st i).pc) then 1 else 0 := by
      intro fl
      induction fl with
      | nil => intro _; rfl
      | cons K fl ih =>
        intro h
        rw [List.nodup_cons] at h
        rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ih h.2, List.any_cons, beq_dec]
        simp only [cnt]
        by_cases hK : (st i).pc = K
        · have : fl.any (Nat.beq (st i).pc) = false := by
            rw [List.any_eq_false]; intro x hx hx'; rw [Nat.beq_eq] at hx'; subst hx'; exact h.1 (hK ▸ hx)
          simp only [hK, ite_true, decide_true, Bool.true_or, Bool.cond_true]; rw [hK] at this; rw [this]; simp; omega
        · simp only [hK, ite_false, decide_false, Bool.false_or]; omega
    rw [key fl hf, turns, ih]

/-- The way from line `p` to `q` keeps the pair, or hands it on, or changes it where `p` is one of `fl`. -/
def pairStep (fl : List Nat) (P : Nat → Option (Nat × Nat)) (p q : Nat) : Bool := match P q with
  | none => true
  | some (a', b') => match P p with
    | none => false
    | some (a, b) => bif Nat.beq a' 0 then Nat.beq a 0 && !fl.any (Nat.beq p) else
      bif Nat.beq a 0 then !fl.any (Nat.beq p) && sets p q a' (.lit 0) && sets p q b' (.lit 0) else
      Nat.ble 100000 a && Nat.ble 100000 b &&
      bif fl.any (Nat.beq p) then sets p q a' (.binary (.xor 32) (.var a) (.lit 1)) && sets p q b' (.binary (.xor 32) (.var b) (.ternary .selp (.lit 1) (.lit 0) (.binary (.setp .eq 32 false) (.var a) (.lit 1))))
      else (Nat.beq a a' && Nat.beq b b' && !ownBy q a && !ownBy q b) || (sets p q a' (.var a) && sets p q b' (.var b))

def pairsOk (fl : List Nat) (P : Nat → Option (Nat × Nat)) : Bool := (match P 0 with | some (a, _) => Nat.beq a 0 | none => false) && fl.all (Nat.blt · tlen) &&
  (List.range tlen).all fun p => (Warp.succs p (line p).1 (line p).2).all (pairStep fl P p)

/-- **The pair is `n % 2` and `n / 2 % 2` after `n` turns**, whichever loops they were of. -/
theorem Way.pairs (T : Way e rs z st ρ) {fl : List Nat} {P : Nat → Option (Nat × Nat)} (ok : pairsOk fl P = true) : ∀ {i a b}, i ≤ rs.length → (st i).pc < tlen → P (st i).pc = some (a, b) →
    a = 0 ∧ turns st fl i = 0 ∨ a ≠ 0 ∧ ρ i a = turns st fl i % 2 ∧ ρ i b = turns st fl i / 2 % 2 := by
  simp only [pairsOk, Bool.and_eq_true] at ok
  obtain ⟨⟨h0, hfl⟩, hs⟩ := ok
  have before : ∀ {i}, i ≤ skip e → i ≤ rs.length → turns st fl i = 0 := by
    intro i
    induction i with
    | zero => intro _ _; rfl
    | succ i ih =>
      intro h hi
      have h1 : fl.any (Nat.beq (st i).pc) = false := by
        rw [List.any_eq_false]; intro x hx hx'
        have := (T.before (i := i) (by omega) (by omega)).1
        have h2 := List.all_eq_true.1 hfl x hx
        rw [blt_dec, decide_eq_true_eq] at h2
        rw [Nat.beq_eq] at hx'; unfold tlen at h2; omega
      rw [turns, ih (by omega) (by omega), h1]; rfl
  intro i
  induction i with
  | zero =>
    intro a b _ hl hP
    have h1 : (st 0).pc = 0 := by have := T.pc0; have := T.code.cases; unfold tlen at hl; omega
    rw [h1] at hP; rw [hP, Nat.beq_eq] at h0
    exact .inl ⟨h0, rfl⟩
  | succ i ih =>
    intro a' b' hi hl hP
    by_cases hz : skip e = i + 1
    · rw [← hz, T.at_skip (by omega)] at hP; rw [hP, Nat.beq_eq] at h0
      exact .inl ⟨h0, before hz.ge hi⟩
    · have hsk := T.skip_le hi hl
      have hl' := T.lt_text (i := i) (by omega) (by omega)
      have h1 := (T.goes (i := i) (by omega)).resolve_left (by have := T.code.cases; unfold tlen at hl; omega)
      have h2 := List.all_eq_true.1 (List.all_eq_true.1 hs _ (List.mem_range.2 hl')) _ h1.1
      unfold pairStep at h2
      rw [hP] at h2
      simp only at h2
      split at h2
      · cases h2
      · rename_i a b hPp
        have h3 := ih (by omega) hl' hPp
        rw [turns]
        cases ha' : Nat.beq a' 0 with
        | true =>
          rw [ha'] at h2; simp only [Bool.cond_true, Bool.and_eq_true, Nat.beq_eq, Bool.not_eq_true'] at h2
          rw [h2.2]
          rcases h3 with ⟨-, h3⟩ | ⟨h3, -⟩
          · exact .inl ⟨by simpa [beq_dec] using ha', by simp [h3]⟩
          · exact absurd h2.1 h3
        | false =>
          refine .inr ⟨by simpa [beq_dec] using ha', ?_⟩
          rw [ha', Bool.cond_false] at h2
          cases ha : Nat.beq a 0 with
          | true =>
            rw [ha] at h2; simp only [Bool.cond_true, Bool.and_eq_true, Bool.not_eq_true'] at h2
            obtain ⟨⟨h4, h5⟩, h6⟩ := h2
            have h7 : turns st fl i = 0 := by rcases h3 with ⟨-, h3⟩ | ⟨h3, -⟩ <;> [exact h3; exact absurd (by simpa [beq_dec] using ha) h3]
            rw [h4, h7, T.set (by omega) rfl rfl h5 rfl, T.set (by omega) rfl rfl h6 rfl]; exact ⟨rfl, rfl⟩
          | false =>
            obtain ⟨-, h8, h9⟩ := h3.resolve_left fun h => by rw [h.1] at ha; cases ha
            rw [ha] at h2; simp only [Bool.cond_false, Bool.and_eq_true, ble_dec, decide_eq_true_eq] at h2
            obtain ⟨⟨h4, h5⟩, h2⟩ := h2
            cases hf : fl.any (Nat.beq (st i).pc) with
            | true =>
              rw [hf] at h2; simp only [Bool.cond_true, Bool.and_eq_true] at h2
              rw [T.set (by omega) rfl rfl h2.1 (by simp [late, ble_dec, h4]), T.set (by omega) rfl rfl h2.2 (by simp [late, ble_dec, h4, h5])]
              simp only [Term.eval, h8, h9, Bool.cond_true]
              exact flip_next _
            | false =>
              rw [hf] at h2; simp only [Bool.cond_false, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq] at h2
              simp only [Bool.cond_false, Nat.add_zero]
              have hb : ∀ v, 100000 ≤ v → ¬(ans (st i).pc 0 ≤ v ∧ v < ans (st i).pc 8) := fun v hv => by unfold ans; unfold tlen at hl'; omega
              rcases h2 with ⟨⟨⟨rfl, rfl⟩, h6⟩, h7⟩ | ⟨h6, h7⟩
              · rw [T.keep (by omega) (hb _ h4) h6, T.keep (by omega) (hb _ h5) h7]; exact ⟨h8, h9⟩
              · rw [T.set (by omega) rfl rfl h6 (by simp [late, ble_dec, h4]), T.set (by omega) rfl rfl h7 (by simp [late, ble_dec, h5])]
                exact ⟨h8, h9⟩

/-! ## The slots of the task ring: each warp's loop over tasks, its waits and arrivals counted

`la`, `lb`: the loaders, warps 4 and 5; `mm`, `re`: warp 6, of rank 0 and of rank 1; `ep`: warps 8 to 15. `…0`: not yet at the loop's head; `…W`, `…E`: one wait and one arrival behind the visits to the head; `…D`: the lines behind it. The scheduler's four loops are `sa` to `sd`. -/

theorem la0 : ∀ q < tlen, potOk (tab [(0, 286, 0), (1088, 1092, 0), (1211, 1216, 0)]) [(1216, 1)] q = true := tab_ok (by decide +kernel)
theorem laW : ∀ q < tlen, potOk (tab [(0, 286, 0), (1088, 1092, 0), (1211, 1217, 0), (1217, 1222, -1), (1222, 1450, 0)]) [(1221, 1), (1216, -1)] q = true := tab_ok (by decide +kernel)
theorem laE : ∀ q < tlen, potOk (tab [(0, 286, 0), (1088, 1092, 0), (1211, 1217, 0), (1217, 1294, -1), (1294, 1450, 0)]) [(1293, 1), (1216, -1)] q = true := tab_ok (by decide +kernel)
theorem laD : domOk 1216 [(1217, 1450)] = true := by decide +kernel
theorem lb0 : ∀ q < tlen, potOk (tab [(0, 286, 0), (1088, 1094, 0), (1095, 1102, 0)]) [(1631, 1)] q = true := tab_ok (by decide +kernel)
theorem lbW : ∀ q < tlen, potOk (tab [(0, 286, 0), (1088, 1094, 0), (1095, 1102, 0), (1450, 1632, 0), (1632, 1637, -1), (1637, 1952, 0), (6483, 6486, 0)]) [(1636, 1), (1631, -1)] q = true := tab_ok (by decide +kernel)
theorem lbE : ∀ q < tlen, potOk (tab [(0, 286, 0), (1088, 1094, 0), (1095, 1102, 0), (1450, 1632, 0), (1632, 1647, -1), (1647, 1952, 0), (6483, 6486, -1)]) [(1646, 1), (1631, -1)] q = true := tab_ok (by decide +kernel)
theorem lbD : domOk 1631 [(1450, 1631), (1632, 1952), (6483, 6486)] = true := by decide +kernel
theorem mm0 : ∀ q < tlen, potOk (tab [(0, 286, 0), (1088, 1090, 0), (1102, 1104, 0), (1952, 1954, 0), (1959, 1974, 0)]) [(2094, 1)] q = true := tab_ok (by decide +kernel)
theorem mmW : ∀ q < tlen, potOk (tab [(0, 286, 0), (1088, 1090, 0), (1102, 1104, 0), (1952, 1954, 0), (1959, 2095, 0), (2095, 2100, -1), (2100, 2390, 0)]) [(2099, 1), (2094, -1)] q = true := tab_ok (by decide +kernel)
theorem mmE : ∀ q < tlen, potOk (tab [(0, 286, 0), (1088, 1090, 0), (1102, 1104, 0), (1952, 1954, 0), (1959, 2095, 0), (2095, 2115, -1), (2115, 2377, 0), (2377, 2390, -1)]) [(2114, 1), (2094, -1)] q = true := tab_ok (by decide +kernel)
theorem mmD : domOk 2094 [(1974, 2094), (2095, 2390)] = true := by decide +kernel
theorem re0 : ∀ q < tlen, potOk (tab [(0, 286, 0), (1088, 1090, 0), (1102, 1104, 0), (1952, 1959, 0)]) [(2485, 1)] q = true := tab_ok (by decide +kernel)
theorem reW : ∀ q < tlen, potOk (tab [(0, 286, 0), (1088, 1090, 0), (1102, 1104, 0), (1952, 1959, 0), (2394, 2486, 0), (2486, 2491, -1), (2491, 2626, 0)]) [(2490, 1), (2485, -1)] q = true := tab_ok (by decide +kernel)
theorem reE : ∀ q < tlen, potOk (tab [(0, 286, 0), (1088, 1090, 0), (1102, 1104, 0), (1952, 1959, 0), (2394, 2486, 0), (2486, 2505, -1), (2505, 2626, 0)]) [(2504, 1), (2485, -1)] q = true := tab_ok (by decide +kernel)
theorem reD : domOk 2485 [(2394, 2485), (2486, 2626)] = true := by decide +kernel
theorem ep0 : ∀ q < tlen, potOk (tab [(0, 286, 0), (1088, 1095, 0), (1102, 1107, 0), (3249, 3256, 0), (3257, 3428, 0)]) [(3428, 1)] q = true := tab_ok (by decide +kernel)
theorem epW : ∀ q < tlen, potOk (tab [(0, 286, 0), (1088, 1095, 0), (1102, 1107, 0), (3249, 3256, 0), (3257, 3429, 0), (3429, 3437, -1), (3437, 6483, 0), (6492, 6502, 0)]) [(3436, 1), (3428, -1)] q = true := tab_ok (by decide +kernel)
theorem epE : ∀ q < tlen, potOk (tab [(0, 286, 0), (1088, 1095, 0), (1102, 1107, 0), (3249, 3256, 0), (3257, 3429, 0), (3429, 3465, -1), (3465, 5767, 0), (5767, 6483, -1), (6492, 6502, 0)]) [(3464, 1), (3428, -1)] q = true := tab_ok (by decide +kernel)
theorem epD : domOk 3428 [(3429, 6483), (6492, 6502)] = true := by decide +kernel
theorem sa0 : ∀ q < tlen, potOk (tab [(0, 286, 0), (1088, 1090, 0), (1102, 1106, 0), (1107, 1131, 0)]) [(1131, 1)] q = true := tab_ok (by decide +kernel)
theorem sc0 : ∀ q < tlen, potOk (tab [(0, 286, 0), (1088, 1090, 0), (1102, 1106, 0), (1107, 1211, 0), (2626, 2784, 0)]) [(2784, 1)] q = true := tab_ok (by decide +kernel)
theorem scD : domOk 2784 [(2785, 3245)] = true := by decide +kernel
theorem sd0 : ∀ q < tlen, potOk (tab [(0, 286, 0), (1088, 1090, 0), (1102, 1106, 0), (1107, 1211, 0), (2626, 3126, 0)]) [(3126, 1)] q = true := tab_ok (by decide +kernel)
theorem sdD : domOk 3126 [(3127, 3215)] = true := by decide +kernel

/-- The scheduler's slot and phase, by line. -/
def schedPair (p : Nat) : Option (Nat × Nat) := (bif Nat.blt p 1211 then (bif Nat.blt p 1102 then (bif Nat.blt p 1088 then (bif Nat.blt p 286 then some (0, 0) else none) else (bif Nat.blt p 1090 then some (0, 0) else none)) else (bif Nat.blt p 1107 then (bif Nat.blt p 1106 then some (0, 0) else none) else (bif Nat.blt p 1131 then some (0, 0) else some (115360, 115361)))) else (bif Nat.blt p 2784 then (bif Nat.blt p 2633 then (bif Nat.blt p 2626 then none else some (115360, 115361)) else (bif Nat.blt p 2715 then some (134816, 134817) else some (136352, 136353))) else (bif Nat.blt p 3215 then (bif Nat.blt p 3126 then some (137120, 137124) else some (141472, 141475)) else (bif Nat.blt p 3245 then some (143008, 143009) else none))))
/-- The last lines of its turns. -/
def schedTurns : List Nat := [1210, 2714, 3117, 3214]
theorem sched_ok : pairsOk schedTurns schedPair = true := by decide +kernel

end Lachesis.MegaMoeEightGpus
