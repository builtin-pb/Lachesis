import Kernels.MegaMoeEightGpus.StageP
import Kernels.MegaMoeEightGpus.SmallDef
import Kernels.MegaMoeEightGpus.Path

/-!
# Which stage a step is at

The slot and the phase that a loop keeps are those of its next step, whatever its thread was told: `Lap` is a table of terms, one for each line, whose value is the number of steps so far, counted by twelves. A term is tried on each way from line to line. -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

/-! ## The arithmetic of the tables -/

def remT (x : Term) (n : Nat) : Term := .binary (.rem 32 false) x (.lit n)
def addT (x y : Term) : Term := .binary (.add 32) x y
def mulT (x : Term) (n : Nat) : Term := .binary (.mulLo 32) x (.lit n)
def divT (x : Term) (n : Nat) : Term := .binary (.div 32 false) x (.lit n)
theorem op_rem (x n : Nat) (h : n < 2 ^ 32) : AluOp.apply (.rem 32 false) [x, n] = x % 2 ^ 32 % n := by
  have : AluOp.apply (.rem 32 false) [x, n] = x % 2 ^ 32 % (n % 2 ^ 32) := rfl
  rw [this, Nat.mod_eq_of_lt h]
theorem op_div (x n : Nat) (h : n < 2 ^ 32) : AluOp.apply (.div 32 false) [x, n] = x % 2 ^ 32 / n % 2 ^ 32 ∨ AluOp.apply (.div 32 false) [x, n] = x % 2 ^ 32 / n := by
  have : AluOp.apply (.div 32 false) [x, n] = x % 2 ^ 32 / (n % 2 ^ 32) := rfl
  rw [this, Nat.mod_eq_of_lt h]; exact .inr rfl

/-- Step `x` of a lap, of phase `y`, and `d` more, by twelves. -/
def twelveT (x y : Term) (d : Nat) : Term := remT (addT (addT x (mulT y 6)) (.lit d)) 12
def st (x y d : Nat) : Term := twelveT (.var x) (.var y) d
/-- The same, where the text still has the slot `x` of two steps before and that step's phase `z`. -/
def st2 (x z d : Nat) : Term := twelveT (remT (addT (.var x) (.lit 2)) 6) (.var z) d
/-- And where it has the slot `x` of the step after that phase. -/
def st3 (x z d : Nat) : Term := twelveT (.var x) (.binary (.xor 32) (.var z) (.ternary .selp (.lit 1) (.lit 0) (.binary (.setp .eq 32 false) (.var x) (.lit 0)))) d

/-- A term's value tried for the small numbers that it rests on, once what the lines since the last head gave is put in: for terms that do not name the thread. -/
def tryS (p : Nat) (t : Term) (P : Nat → Bool) : Bool :=
  let e := expand [] p 40 t
  match bounds smallOf (varsOf e []) with
  | some vs => usesOnly (vs.map (·.1)) e && allOver (fun σ => P (e.eval σ)) vs (fun _ => 0)
  | none => false

/-- A loop's lines that wait for a stage, the lines that no thread comes to, and the table. -/
structure Lap where
  S : List Nat
  Z : List (Nat × Nat)
  T : List (Nat × Nat × Term)

def termAt : List (Nat × Nat × Term) → Nat → Option Term
  | [], _ => none
  | (a, b, s) :: l, q => bif Nat.ble a q && Nat.blt q b then some s else termAt l q

/-- A term of line `q`'s numbers in the numbers of the line `p` before it. -/
def back (p q : Nat) : Term → Option Term
  | .lit n => some (.lit n)
  | .var v => bif ownBy q v then (match (edge p q).find? fun y => Nat.beq y.1 v with
      | some (_, some t) => bif t.avoids (ans p 0) (ans p 8) then some t else none
      | _ => none) else bif Nat.blt v (ans p 0) || Nat.ble (ans p 8) v then some (.var v) else none
  | .unary o x => (back p q x).map (.unary o)
  | .part x a b => (back p q x).map (.part · a b)
  | .disp x a b => (back p q x).map (.disp · a b)
  | .binary o x y => (back p q x).bind fun x => (back p q y).map (.binary o x)
  | .ternary o x y z => (back p q x).bind fun x => (back p q y).bind fun y => (back p q z).map (.ternary o x y)

def Lap.lineOk (A : Lap) (q : Nat) : Bool := match termAt A.T q with
  | none => true
  | some G => bif Nat.beq q 0 then sameT G (.lit 0) else (predsOf q).all fun p => within A.Z p || match termAt A.T p, back p q G with
    | some F, some G' => (sameT G' F && !A.S.any (Nat.beq p)) || Nat.ble 24 p && Nat.blt p tlen && tryS p (.binary (.setp .eq 32 false) G' (remT (addT F (.lit (bif A.S.any (Nat.beq p) then 1 else 0))) 12)) (Nat.beq 1) && match G' with
      | .binary (.rem 32 false) _ (.lit 12) => true
      | _ => false
    | _, _ => false
def Lap.ok (A : Lap) : Bool := A.T.all fun (a, b, _) => (List.range (b - a)).all fun j => A.lineOk (a + j)

theorem term_in {l : List (Nat × Nat × Term)} {q : Nat} {s : Term} (h : termAt l q = some s) : ∃ x ∈ l, x.1 ≤ q ∧ q < x.2.1 := by
  induction l with
  | nil => cases h
  | cons x l ih =>
    obtain ⟨a, b, s'⟩ := x
    simp only [termAt, Bool.cond_eq_ite] at h
    split at h
    · rename_i h1
      simp only [Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at h1
      exact ⟨_, .head _, h1⟩
    · obtain ⟨y, h1, h2⟩ := ih h; exact ⟨y, .tail _ h1, h2⟩
theorem Lap.ok_line {A : Lap} (h : A.ok = true) {q : Nat} {s : Term} (hs : termAt A.T q = some s) : A.lineOk q = true := by
  obtain ⟨⟨a, b, s'⟩, h1, h2, h3⟩ := term_in hs
  simp only at h2 h3
  have := List.all_eq_true.1 (List.all_eq_true.1 h _ h1) (q - a) (List.mem_range.2 (show q - a < b - a by omega))
  rwa [show a + (q - a) = q by omega] at this

variable {k : Job} {C : Calls} {W : World k C}

theorem back_eval {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) : ∀ {G G' : Term}, back (W.pc t i) (W.pc t (i + 1)) G = some G' → G.eval (W.ρ t (i + 1)) = G'.eval (W.ρ t i) := by
  have T := W.way t
  intro G
  induction G with
  | lit n => intro G' h; cases h; rfl
  | var v =>
    intro G' h
    unfold back at h
    cases ho : ownBy (W.pc t (i + 1)) v with
    | true =>
      rw [ho, Bool.cond_true] at h
      split at h
      · rename_i v' u hf
        have h3 := List.find?_some hf
        simp only [Nat.beq_eq] at h3; subst h3
        rw [Bool.cond_eq_ite] at h
        split at h
        swap
        · cases h
        rename_i ha
        cases h
        exact edge_far W hi rfl rfl rfl (List.mem_of_find?_eq_some hf) ha
      · cases h
    | false =>
      rw [ho, Bool.cond_false, Bool.cond_eq_ite] at h
      split at h
      swap
      · cases h
      rename_i ha
      cases h
      simp only [Bool.or_eq_true, blt_dec, ble_dec, decide_eq_true_eq] at ha
      exact T.keep hi (by change ¬(ans (W.pc t i) 0 ≤ v ∧ v < ans (W.pc t i) 8); omega) ho
  | unary o x ih => intro G' h; obtain ⟨u, h1, rfl⟩ := Option.map_eq_some_iff.1 h; simp only [Term.eval, ih h1]
  | part x a b ih => intro G' h; obtain ⟨u, h1, rfl⟩ := Option.map_eq_some_iff.1 h; simp only [Term.eval, ih h1]
  | disp x a b ih => intro G' h; obtain ⟨u, h1, rfl⟩ := Option.map_eq_some_iff.1 h; simp only [Term.eval, ih h1]
  | binary o x y i1 i2 =>
    intro G' h
    obtain ⟨u, h1, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨w, h2, rfl⟩ := Option.map_eq_some_iff.1 h
    simp only [Term.eval, i1 h1, i2 h2]
  | ternary o x y z i1 i2 i3 =>
    intro G' h
    obtain ⟨u, h1, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨w, h2, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨w', h3, rfl⟩ := Option.map_eq_some_iff.1 h
    simp only [Term.eval, i1 h1, i2 h2, i3 h3]

namespace World
theorem tried_small {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (h24 : 24 ≤ W.pc t i ∧ W.pc t i < 6503) {tm : Term} {P : Nat → Bool} (h : tryS (W.pc t i) tm P = true) : P (tm.eval (W.ρ t i)) = true := by
  have T := W.way t
  unfold tryS at h
  simp only at h
  split at h
  swap
  · cases h
  rename_i vs hb
  rw [Bool.and_eq_true] at h
  obtain ⟨-, h4⟩ := bounds_ok (fit hi.le hp h24).1.small hb
  obtain ⟨τ, h5, h6, -⟩ := allOver_ok h.2 h4
  rw [← T.expand_ok (W.set.hmap t) hi.le rfl (T.pc_lt hi) (ks := []) (by intro x hx; cases hx) 40 tm, uses_eval (fun u hu => (h6 u hu).symm) h.1]
  exact h5

/-- **The table holds.** -/
theorem lap {A : Lap} (ok : A.ok = true) (hS : ∀ K ∈ A.S, K < tlen) {t : Thread k} {I : Nat} (hI : I ≤ (W.runs t).length) (hp : W.Past t I) (hZ : ∀ i < I, within A.Z (W.pc t i) = false) :
    ∀ {i}, i ≤ I → W.pc t i < tlen → ∀ {F}, termAt A.T (W.pc t i) = some F → F.eval (W.ρ t i) = cntL A.S (W.st t) i % 12 := by
  have T := W.way t
  have zero : ∀ {i}, i ≤ (W.runs t).length → i ≤ skip (env k t) → W.pc t i = 0 → ∀ {F}, termAt A.T (W.pc t i) = some F → F.eval (W.ρ t i) = cntL A.S (W.st t) i % 12 := by
    intro i hi hs h0 F hF
    have h := A.ok_line ok hF
    unfold Lap.lineOk at h
    rw [h0] at hF h
    rw [hF] at h
    simp only [Nat.beq_refl, Bool.cond_true] at h
    obtain rfl := sameT_eq h
    rw [T.cntL_skip hS hs hi]; rfl
  intro i
  induction i with
  | zero =>
    intro hi hl F hF
    have h0 := T.skip_le (i := 0) (by omega) hl
    exact zero (by omega) (by omega) (by have := T.at_skip (by omega); rwa [show skip (env k t) = 0 by omega] at this) hF
  | succ i ih =>
    intro hi hl G hG
    have hiI : i ≤ I := Nat.le_of_succ_le hi
    have hi : i < (W.runs t).length := Nat.lt_of_lt_of_le hi hI
    by_cases h0 : W.pc t (i + 1) = 0
    · refine zero hi ?_ h0 hG
      by_contra hc
      have hl' := T.lt_text (i := i) (by omega) hi
      rcases T.goes hi with h1 | ⟨h1, -⟩
      · have := T.code.cases; have h0 : (W.st t (i + 1)).pc = 0 := h0; omega
      · have h0 : (W.st t (i + 1)).pc = 0 := h0
        have := predT_ok hl' h1 (by rw [h0]; rfl)
        rw [h0, show predT 0 = [] by decide +kernel] at this; cases this
    have h := A.ok_line ok hG
    obtain ⟨hsk, hpr⟩ := T.came hi hl h0
    have hlp := T.lt_text hsk hi
    unfold Lap.lineOk at h
    rw [hG, show Nat.beq (W.pc t (i + 1)) 0 = false by rw [beq_dec]; exact decide_eq_false h0] at h
    simp only [Bool.cond_false] at h
    have h1 := List.all_eq_true.1 h (W.pc t i) hpr
    rw [hZ i (by omega), Bool.false_or] at h1
    split at h1
    swap
    · cases h1
    rename_i F G' hF hb
    have e1 := ih hiI hlp hF
    rw [back_eval hi hb]
    have cS : cntL A.S (W.st t) (i + 1) = cntL A.S (W.st t) i + bif A.S.any (Nat.beq (W.pc t i)) then 1 else 0 := by
      rw [any_beq]; simp only [cntL]; by_cases hS : (W.st t i).pc ∈ A.S <;> simp [hS]
    rw [cS]
    simp only [Bool.or_eq_true, Bool.and_eq_true] at h1
    rcases h1 with ⟨h1, h2⟩ | ⟨⟨⟨h1, h1'⟩, h2⟩, h3⟩
    · rw [Bool.not_eq_true'] at h2
      rw [h2, sameT_eq h1, e1]; rfl
    · rw [ble_dec, decide_eq_true_eq] at h1
      have h4 := tried_small hi (hp.mono hiI) ⟨h1, hlp⟩ h2
      rw [Nat.beq_eq] at h4
      have h4 := h4.symm
      split at h3
      swap
      · cases h3
      simp only [remT, addT, Term.eval, op_eq, op_rem _ 12 (by decide), op_add, e1] at h4 ⊢
      have hw : (bif A.S.any (Nat.beq (W.pc t i)) then 1 else 0) ≤ 1 := by cases A.S.any (Nat.beq (W.pc t i)) <;> decide
      generalize (bif A.S.any (Nat.beq (W.pc t i)) then 1 else 0) = w at *
      split at h4
      · rename_i h5; omega
      · cases h4
end World

def zeroT (l : List (Nat × Nat)) : List (Nat × Nat × Term) := l.map fun (a, b) => (a, b, .lit 0)
/-- The tokens' loader. -/
def laP : Lap := ⟨[1233, 1243, 1253, 1263, 1273, 1283, 1395], [], zeroT [(0, 286), (1088, 1092), (1211, 1216)] ++ [(1216, 1227, st 117155 117156 0), (1288, 1380, st 117155 117156 0), (1380, 1396, st 119968 119970 0), (1396, 1429, st 119968 119970 1), (1429, 1450, st 120736 120737 0),
  (1227, 1234, st 117155 117156 0), (1234, 1244, st 117155 117156 1), (1244, 1254, st 117155 117156 2), (1254, 1264, st 117155 117156 3), (1264, 1274, st 117155 117156 4), (1274, 1284, st 117155 117156 5)]⟩
/-- The weights' loader. -/
def lbP : Lap := ⟨[1711, 1770, 1831, 1892], [(1453, 1631)], zeroT [(0, 286), (1088, 1094), (1095, 1102)] ++ [(1631, 1705, st 123297 123299 0), (1705, 1712, st 125090 125091 0), (1712, 1771, st 125090 125091 1), (1771, 1832, st 125090 125091 2), (1832, 1861, st 125090 125091 3),
  (1861, 1893, st2 125090 14692 1), (1893, 1922, st2 125090 14692 2), (1922, 1952, st3 15156 14692 1), (1450, 1453, st3 15156 14692 1)]⟩
/-- The matrix unit. -/
def mmP : Lap := ⟨[2181, 2280], [(1979, 2094)], zeroT [(0, 286), (1088, 1090), (1102, 1104), (1952, 1954), (1959, 1974)] ++ [(2094, 2176, st 129188 129190 0), (2176, 2182, st 129442 129443 0), (2182, 2281, st 129442 129443 1), (2281, 2377, st 129442 129443 2), (1974, 1979, st2 129442 19076 0)]⟩
/-- The relay. -/
def reP : Lap := ⟨[2519, 2546, 2573, 2600], [(2397, 2485)], zeroT [(0, 286), (1088, 1090), (1102, 1104), (1952, 1959)] ++ [(2485, 2514, st 133025 133027 0), (2514, 2520, st 133281 133282 0), (2520, 2547, st 133281 133282 1), (2547, 2574, st 133281 133282 2), (2574, 2588, st 133281 133282 3),
  (2588, 2601, st2 133281 20636 1), (2601, 2615, st2 133281 20636 2), (2615, 2626, st3 20828 20636 1), (2394, 2397, st3 20828 20636 1)]⟩
theorem laP_ok : laP.ok = true := by decide +kernel
theorem lbP_ok : lbP.ok = true := by decide +kernel
theorem mmP_ok : mmP.ok = true := by decide +kernel
theorem reP_ok : reP.ok = true := by decide +kernel

/-! ## The loop of a warp -/

/-- The tables of a warp that waits for stages. -/
def walkOf (w r : Nat) : Walk := bif Nat.beq w 4 then laT else bif Nat.beq w 5 then lbT else bif Nat.beq r 0 then mmT else reT
def lapOf (w r : Nat) : Lap := bif Nat.beq w 4 then laP else bif Nat.beq w 5 then lbP else bif Nat.beq r 0 then mmP else reP
theorem of_loops {P : Nat → Nat → Prop} (h : P 4 0 ∧ P 4 1 ∧ P 5 0 ∧ P 5 1 ∧ P 6 0 ∧ P 6 1) {w r : Nat} (hw : 4 ≤ w ∧ w ≤ 6) (hr : r < 2) : P w r := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have : (w = 4 ∨ w = 5 ∨ w = 6) ∧ (r = 0 ∨ r = 1) := by omega
  rcases this with ⟨rfl | rfl | rfl, rfl | rfl⟩ <;> assumption

/-- A line not run is not counted. -/
theorem cnt_idle {st : Nat → State} {K i j : Nat} (hij : i ≤ j) (h : ∀ m, i ≤ m → m < j → (st m).pc ≠ K) : cnt st K j = cnt st K i := by
  induction hij with
  | refl => rfl
  | step hij ih => simp only [cnt]; rw [ite_eq_right (h _ hij (Nat.lt_succ_self _)), ih fun m h1 h2 => h m h1 (Nat.lt_succ_of_lt h2)]; rfl
/-- A loop's lines for its task: the load of the kind, the load that ends with the count of columns, where the count is there (word `x + j`), a line behind both, and the lines behind it, for a task that is one. -/
def loads7 : List (Nat × Nat × Nat × Nat × Nat × List (Nat × Nat) × Walk) := [(1223, 1224, 4, 3, 1226, [(1288, 1450)], laT), (1638, 1639, 6, 1, 1642, [(1450, 1631), (1643, 1952)], lbT), (2101, 2108, 7, 0, 2109, [(1974, 2094), (2110, 2377)], mmT), (2492, 2499, 7, 0, 2500, [(2394, 2485), (2501, 2626)], reT)]
theorem loads7_ok : (loads7.all fun (p0, p1, x, j, Q, D, A) => domOk Q D && !within D p1 && !within D A.K && Nat.beq A.L (ans p1 j) && Nat.ble (headOf Q) p0 && Nat.ble (headOf Q) p1 && Nat.blt p0 p1 && Nat.blt p1 Q && Nat.blt Q tlen && Nat.blt j 4 && Nat.beq (x + j) 7 && Nat.blt A.K p0 && !Nat.beq A.K Q &&
    (A.Lk.all fun (a, b) => D.any fun (c, d) => Nat.ble c a && Nat.ble b d) &&
    (infos.any fun y => Nat.beq y.1 p0 && Nat.beq y.2.1 0 && Nat.ble 1 y.2.2.1) && (infos.any fun y => Nat.beq y.1 p1 && Nat.beq y.2.1 x && Nat.ble (j + 1) y.2.2.1) && ((Instr.dsts (line p0).2)[0]?).isSome && ((Instr.dsts (line p1).2)[j]?).isSome) = true := by decide +kernel
theorem way7 : line 1226 = (some (924, true), .bra 1288) ∧ look (bankAt 1226) 924 = some (.binary (.setp .ne 32 false) (.var (ans 1223 0)) (.lit 0)) := by decide +kernel
/-- The branches away at a task of kind 0. -/
theorem gone0 : ([(1641, 1642, 1638), (2103, 2109, 2101), (2494, 2500, 2492)].all fun (b, Q, p0) => Nat.ble (headOf Q) b && Nat.blt b Q && match line b with
    | (some (r, true), .bra z) => !Nat.beq z (b + 1) && (look (bankAt b) r).any fun t => sameT t (.binary (.setp .eq 32 false) (.var (ans p0 0)) (.lit 0))
    | _ => false) = true := by decide +kernel

namespace World
/-- Behind the branch away the task's kind is not 0. -/
theorem begun {p0 p1 x j Q : Nat} {D : List (Nat × Nat)} {A : Walk} (hx : (p0, p1, x, j, Q, D, A) ∈ loads7) {t : Thread k} {J : Nat} (hJ : J < (W.runs t).length) (hpc : W.pc t J = Q) (hD : within D (W.pc t (J + 1)) = true) : W.ρ t J (ans p0 0) % 2 ^ 32 ≠ 0 := by
  have key : ∀ y ∈ loads7, y.1 = 1223 ∧ y.2.2.2.2.1 = 1226 ∧ y.2.2.2.2.2.1 = [(1288, 1450)] ∨ ∃ b, (b, y.2.2.2.2.1, y.1) ∈ [(1641, 1642, 1638), (2103, 2109, 2101), (2494, 2500, 2492)] := by simp [loads7]
  rcases key _ hx with ⟨h1, h2, h3⟩ | ⟨b, hb⟩
  · simp only at h1 h2 h3; subst h1 h2 h3
    have := (took_br hJ hpc way7.1 way7.2).1 (fun h => by rw [h] at hD; exact absurd hD (by decide))
    simp only [Term.eval, op_ne] at this
    intro h0
    exact this (ite_eq_right (by rw [h0]; decide))
  · simp only at hb
    have h := List.all_eq_true.1 gone0 _ hb
    simp only [Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    split at h3
    swap
    · cases h3
    rename_i r z hl
    rw [Bool.and_eq_true, Bool.not_eq_true', beq_dec, decide_eq_false_iff_not] at h3
    obtain ⟨tq, h4, h5⟩ := (Option.any_eq_true _ _).1 h3.2
    have h5 := sameT_eq h5; subst h5
    have hQ : Q < tlen := by
      have := List.all_eq_true.1 loads7_ok _ hx
      simp only [Bool.and_eq_true, blt_dec, decide_eq_true_eq] at this
      tauto
    have hp0 : p0 < b := by
      have : ∀ y ∈ [(1641, 1642, 1638), (2103, 2109, 2101), (2494, 2500, 2492)], y.2.2 < y.1 := by decide
      exact this _ hb
    have := passed_br hJ.le hpc (by unfold tlen at hQ; unfold len; omega) h1 h2 hl h4 (by simp only [Term.avoids, Bool.and_true, Bool.or_eq_true, blt_dec, ble_dec, decide_eq_true_eq]; unfold ans; omega) h3.1
    simp only [Term.eval, op_eq] at this
    intro h0
    rw [ite_eq_left (h0.trans (Nat.zero_mod _).symm)] at this; cases this

/-- **Where a loop uses its task's count of columns, it is 128 for each of the round's steps.** -/
theorem count_known {p0 p1 x j Q : Nat} {D : List (Nat × Nat)} {A : Walk} (hx : (p0, p1, x, j, Q, D, A) ∈ loads7) {t : Thread k} (hK : A.K = (lp t).K) {i : Nat} (hi : i ≤ (W.runs t).length) (hp : W.Past t i) (h : within A.Lk (W.pc t i) = true) : ∃ n, rnd W t i = n + 1 ∧ W.ρ t i A.L = 128 * lenAt W t.1 n := by
  have T := W.way t
  have h' := List.all_eq_true.1 loads7_ok _ hx
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, ble_dec, blt_dec, beq_dec, decide_eq_true_eq, decide_eq_false_iff_not] at h'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨a1, a2⟩, a2'⟩, a3⟩, a4⟩, a4'⟩, a5⟩, a6⟩, a9⟩, a10⟩, a11⟩, aK⟩, aK'⟩, aL⟩, a12⟩, a13⟩, a14⟩, a15⟩ := h'
  have hD : within D (W.pc t i) = true := by
    obtain ⟨⟨a, b⟩, h1, h2⟩ := List.any_eq_true.1 h
    obtain ⟨⟨c, d⟩, h3, h4⟩ := List.any_eq_true.1 (List.all_eq_true.1 aL _ h1)
    simp only [Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at h2 h4
    exact List.any_eq_true.2 ⟨(c, d), h3, by simp only [Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq]; omega⟩
  have hpl : W.pc t i < tlen := by
    have key : ∀ y ∈ loads7, ∀ z ∈ y.2.2.2.2.2.1, z.2 ≤ tlen := by decide
    obtain ⟨⟨c, d⟩, h3, h4⟩ := List.any_eq_true.1 hD
    simp only [Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at h4
    have := key _ hx _ h3; simp only at this; omega
  obtain ⟨J, hJ, hJH, hin⟩ := T.since_dom a1 hi hD hpl
  have hJH : W.pc t J = Q := hJH
  have hJl : J < (W.runs t).length := by omega
  have hpJ : W.Past t J := hp.mono hJ.le
  -- nothing of these changes behind that line
  have hold := T.hold_ans (K := p1) (k := j) (i := J) (j := i) (by omega) (by unfold tlen at a9; unfold len; omega) hJ.le hi (fun m h1 h2 h4 => by
    rcases Nat.lt_or_ge J m with h3 | h3
    · have := hin m h3 h2.le
      rw [h4, a2] at this; cases this
    · obtain rfl : m = J := by omega
      have : (W.st t m).pc = Q := hJH
      omega)
  have hrn : rnd W t i = rnd W t J := by
    refine cnt_idle hJ.le fun m h1 h2 h4 => ?_
    rw [← hK] at h4
    rcases Nat.lt_or_ge J m with h3 | h3
    · have := hin m h3 h2.le
      rw [h4, a2'] at this; cases this
    · obtain rfl : m = J := by omega
      exact aK' (h4.symm.trans hJH)
  have b0 := begun hx hJl hJH (hin (J + 1) (by omega) (by omega))
  rw [a3, hold, hrn]
  -- the kind and the count are of one task
  obtain ⟨⟨p, x', m1, q1⟩, b1, b2⟩ := List.any_eq_true.1 a12
  obtain ⟨⟨p', x'', m2, q2⟩, b3, b4⟩ := List.any_eq_true.1 a13
  simp only [Bool.and_eq_true, Nat.beq_eq, ble_dec, decide_eq_true_eq] at b2 b4
  obtain ⟨⟨rfl, rfl⟩, b2⟩ := b2
  obtain ⟨⟨rfl, rfl⟩, b4⟩ := b4
  obtain ⟨c1, c2, c3, c4⟩ := ans_seen W hJl hJH a4 (by omega)
  obtain ⟨e1, e2, e3, e4⟩ := ans_seen W hJl hJH a4' a6
  obtain ⟨d0, hd0⟩ := Option.isSome_iff_exists.1 a14
  obtain ⟨d1, hd1⟩ := Option.isSome_iff_exists.1 a15
  obtain ⟨n, y, u, iu, f1, f2, f3⟩ := read_task b1 c1 (hpJ _ c2) (hpJ.mono c2.le) c3 b2 hd0 (by decide)
  obtain ⟨n', y', u', iu', g1, g2, g3⟩ := read_task b3 e1 (hpJ _ e2) (hpJ.mono e2.le) e3 (j := j) (by omega) hd1 (by omega)
  have same : ∀ q, p ≤ q → q < Q → rnd W t (J - (Q - q)) = rnd W t J := fun q h1 h2 => by
    refine (cnt_idle (by omega) fun m g1 g2 => ?_).symm
    obtain ⟨k1, k2⟩ := T.stretch hJl.le hJH (by unfold tlen at a9; unfold len; omega)
    have k3 := k2 (J - m) (by omega)
    rw [show J - (J - m) = m by omega] at k3
    rw [k3, ← hK]; omega
  rw [same _ le_rfl (by omega)] at f1
  rw [same _ (by omega) a6] at g1
  obtain rfl : n = n' := by omega
  refine ⟨n, f1, ?_⟩
  have v0 : W.ρ t J (ans p 0) = y := by rw [c4 0 (by decide), hd0, Option.bind_some, f2]; rfl
  have v1 : W.ρ t J (ans p' j) = y' := by rw [e4 j (by omega), hd1, Option.bind_some, g2]; rfl
  rw [v0] at b0
  rw [v1]
  have g3 : W.Posted t.1 n 7 y' := ⟨u', iu', a11 ▸ g3⟩
  refine (len_is g3 ?_).symm
  rcases posted_kind ⟨u, iu, f3⟩ g3 with h | h | h
  · rw [h] at b0; exact absurd rfl b0
  · exact .inl h.2
  · exact .inr h.2

/-- **Where a thread of these warps is in its round.** -/
theorem stands {t : Thread k} {i : Nat} (hw : 4 ≤ wp t ∧ wp t ≤ 6) (hi : i ≤ (W.runs t).length) (hp : W.Past t i) (hl : W.pc t i < tlen) {s : Stand} (hs : standAt (walkOf (wp t) (rk t)).T (W.pc t i) = some s) : s.Holds (lenAt W t.1) (W.ρ t i) (rnd W t i) (stp W t i) := by
  have T := W.way t
  have ok : (walkOf (wp t) (rk t)).ok = true := of_loops (P := fun w r => (walkOf w r).ok = true) ⟨laT_ok, laT_ok, lbT_ok, lbT_ok, mmT_ok, reT_ok⟩ hw (rk_lt t)
  have h1 : ∃ p0 p1 x j Q D, (p0, p1, x, j, Q, D, walkOf (wp t) (rk t)) ∈ loads7 := by
    refine of_loops (P := fun w r => ∃ p0 p1 x j Q D, (p0, p1, x, j, Q, D, walkOf w r) ∈ loads7) ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ hw (rk_lt t)
    · exact ⟨_, _, _, _, _, _, .head _⟩
    · exact ⟨_, _, _, _, _, _, .head _⟩
    · exact ⟨_, _, _, _, _, _, .tail _ (.head _)⟩
    · exact ⟨_, _, _, _, _, _, .tail _ (.head _)⟩
    · exact ⟨_, _, _, _, _, _, .tail _ (.tail _ (.head _))⟩
    · exact ⟨_, _, _, _, _, _, .tail _ (.tail _ (.tail _ (.head _)))⟩
  obtain ⟨p0, p1, x, j, Q, D, h1⟩ := h1
  have h4 : (walkOf (wp t) (rk t)).S = stLs (wp t) (rk t) ∧ (walkOf (wp t) (rk t)).K = (lp t).K := of_loops (P := fun w r => (walkOf w r).S = stLs w r ∧ (walkOf w r).K = (lpOf w r).K) ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ hw (rk_lt t)
  have h3 := T.walk ok (len_two W t.1) hi (fun m hm h => by
    obtain ⟨n, h5, h6⟩ := count_known h1 h4.2 (hm.trans hi) (hp.mono hm) h
    exact ⟨n, h4.2 ▸ h5, h6⟩) le_rfl hl hs
  rw [h4.1, h4.2] at h3
  exact h3

/-- The lines that no thread comes to: a task's steps are a multiple of four. -/
def _root_.Lachesis.MegaMoeEightGpus.restL : List (Nat × Nat) := [(1453, 1631), (1979, 2094), (2258, 2268), (2397, 2485)]
theorem _root_.Lachesis.MegaMoeEightGpus.rest_ok : (restL.all fun (a, b) => (List.range (b - a)).all fun j => Nat.ble 24 (a + j) && Nat.blt (a + j) tlen && (List.range 16).all fun w => (List.range 2).all fun r => !(roleAt (a + j)).testBit (2 * w + r) || (Nat.ble 4 w && Nat.ble w 6 && match standAt (walkOf w r).T (a + j) with | some .dead => true | _ => false)) = true := by decide +kernel
theorem rest_no {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) : within restL (W.pc t i) = false := by
  by_contra h
  rw [Bool.not_eq_false] at h
  obtain ⟨⟨a, b⟩, h1, h2⟩ := List.any_eq_true.1 h
  simp only [Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at h2
  have h3 := List.all_eq_true.1 (List.all_eq_true.1 rest_ok _ h1) (W.pc t i - a) (List.mem_range.2 (by omega))
  rw [show a + (W.pc t i - a) = W.pc t i by omega, Bool.and_eq_true, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq, decide_eq_true_eq] at h3
  have h4 := List.all_eq_true.1 (List.all_eq_true.1 h3.2 (wp t) (List.mem_range.2 (W.wp_lt t))) (rk t) (List.mem_range.2 (rk_lt t))
  rw [role hi hp h3.1, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.and_eq_true, ble_dec, ble_dec, decide_eq_true_eq, decide_eq_true_eq] at h4
  obtain ⟨hw, h5⟩ := h4
  split at h5
  · rename_i hs
    exact stands hw hi.le hp h3.1.2 hs
  · cases h5

/-- **Which step is next, by twelves**: the value of a line's term. -/
theorem laps {t : Thread k} {i : Nat} (hw : 4 ≤ wp t ∧ wp t ≤ 6) (hi : i < (W.runs t).length) (hp : W.Past t i) (hl : W.pc t i < tlen) {F : Term} (hF : termAt (lapOf (wp t) (rk t)).T (W.pc t i) = some F) : F.eval (W.ρ t i) = stp W t i % 12 := by
  have ok : (lapOf (wp t) (rk t)).ok = true := of_loops (P := fun w r => (lapOf w r).ok = true) ⟨laP_ok, laP_ok, lbP_ok, lbP_ok, mmP_ok, reP_ok⟩ hw (rk_lt t)
  have hZ : ∀ x ∈ (lapOf (wp t) (rk t)).Z, x ∈ restL := of_loops (P := fun w r => ∀ x ∈ (lapOf w r).Z, x ∈ restL) ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩ hw (rk_lt t)
  have hS : ∀ x ∈ (lapOf (wp t) (rk t)).S, x < tlen := of_loops (P := fun w r => ∀ x ∈ (lapOf w r).S, x < tlen) ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩ hw (rk_lt t)
  have h := lap ok hS hi.le hp (fun m hm => by
    by_contra h
    rw [Bool.not_eq_false] at h
    have := rest_no (W := W) (t := t) (i := m) (by omega) (hp.mono hm.le)
    obtain ⟨x, h1, h2⟩ := List.any_eq_true.1 h
    rw [show within restL (W.pc t m) = true from List.any_eq_true.2 ⟨x, hZ x h1, h2⟩] at this; cases this) le_rfl hl hF
  have h4 : (lapOf (wp t) (rk t)).S = stLs (wp t) (rk t) := of_loops (P := fun w r => (lapOf w r).S = stLs w r) ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ hw (rk_lt t)
  rw [h4] at h; exact h
end World
end Lachesis.MegaMoeEightGpus
