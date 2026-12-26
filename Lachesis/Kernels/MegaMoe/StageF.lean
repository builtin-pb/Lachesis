import Kernels.MegaMoe.StageP
import Kernels.MegaMoe.StageT

/-!
# Which stage a step is at

The slot and the phase that a loop keeps are those of its next step, whatever its thread was told: `Lap` is a table of terms, one for each line, whose value is the number of steps so far, counted by tens. A term is tried on each way from line to line. -/

namespace Lachesis.MegaMoe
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

/-- Step `x` of a lap, of phase `y`, and `d` more, by tens. -/
def tenT (x y : Term) (d : Nat) : Term := remT (addT (addT x (mulT y 5)) (.lit d)) 10
def st (x y d : Nat) : Term := tenT (.var x) (.var y) d
/-- The same, where the text still has the slot `x` of two steps before and that step's phase `z`. -/
def st2 (x z d : Nat) : Term := tenT (remT (addT (.var x) (.lit 2)) 5) (.var z) d
/-- And where it has the slot `x` of the step after that phase. -/
def st3 (x z d : Nat) : Term := tenT (.var x) (.binary (.xor 32) (.var z) (.ternary .selp (.lit 1) (.lit 0) (.binary (.setp .eq 32 false) (.var x) (.lit 0)))) d

/-- A term's value tried for the small numbers that it rests on, once what the lines since the last head gave is put in: for terms that do not name the thread. -/
def tryS (p : Nat) (t : Term) (P : Nat → Bool) : Bool :=
  let e := expand [] p 40 t
  match bounds small (varsOf e []) with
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
    | some F, some G' => (sameT G' F && !A.S.any (Nat.beq p)) || Nat.ble 24 p && tryS p (.binary (.setp .eq 32 false) G' (remT (addT F (.lit (bif A.S.any (Nat.beq p) then 1 else 0))) 10)) (Nat.beq 1) && match G' with
      | .binary (.rem 32 false) _ (.lit 10) => true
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

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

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
theorem tried_small {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (h24 : 24 ≤ W.pc t i) {tm : Term} {P : Nat → Bool} (h : tryS (W.pc t i) tm P = true) : P (tm.eval (W.ρ t i)) = true := by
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
theorem lap {A : Lap} (ok : A.ok = true) {t : Thread k} {I : Nat} (hI : I ≤ (W.runs t).length) (hp : W.Past t I) (hZ : ∀ i < I, within A.Z (W.pc t i) = false) :
    ∀ {i}, i ≤ I → W.pc t i < len → ∀ {F}, termAt A.T (W.pc t i) = some F → F.eval (W.ρ t i) = cntL A.S (W.st t) i % 10 := by
  have T := W.way t
  intro i
  induction i with
  | zero =>
    intro _ _ F hF
    have h := A.ok_line ok hF
    unfold Lap.lineOk at h
    rw [show W.pc t 0 = 0 from T.pc0] at hF h
    rw [hF] at h
    simp only [Nat.beq_refl, Bool.cond_true] at h
    obtain rfl := sameT_eq h; rfl
  | succ i ih =>
    intro hi hl G hG
    have hiI : i ≤ I := Nat.le_of_succ_le hi
    have hi : i < (W.runs t).length := Nat.lt_of_lt_of_le hi hI
    have h := A.ok_line ok hG
    obtain ⟨h0, hpr⟩ := T.came hi hl
    unfold Lap.lineOk at h
    have h0 : 0 < W.pc t (i + 1) := h0
    rw [hG, show Nat.beq (W.pc t (i + 1)) 0 = false by rw [beq_dec]; exact decide_eq_false (by omega)] at h
    simp only [Bool.cond_false] at h
    have h1 := List.all_eq_true.1 h (W.pc t i) hpr
    rw [hZ i (by omega), Bool.false_or] at h1
    split at h1
    swap
    · cases h1
    rename_i F G' hF hb
    have e1 := ih hiI (T.pc_lt hi) hF
    rw [back_eval hi hb]
    have cS : cntL A.S (W.st t) (i + 1) = cntL A.S (W.st t) i + bif A.S.any (Nat.beq (W.pc t i)) then 1 else 0 := by
      simp only [cntL]
      by_cases hS : (W.st t i).pc ∈ A.S
      · rw [ite_eq_left hS, List.any_eq_true.2 ⟨_, hS, Nat.beq_refl _⟩]; rfl
      · rw [ite_eq_right hS, show A.S.any (Nat.beq (W.pc t i)) = false from Bool.eq_false_iff.2 fun h => by
          obtain ⟨u, h1, h2⟩ := List.any_eq_true.1 h; rw [Nat.beq_eq] at h2; exact hS (show W.pc t i ∈ A.S from h2 ▸ h1)]; rfl
    rw [cS]
    rw [Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h1
    rcases h1 with ⟨h1, h2⟩ | ⟨⟨h1, h2⟩, h3⟩
    · rw [Bool.not_eq_true'] at h2
      rw [h2, sameT_eq h1, e1]; rfl
    · rw [ble_dec, decide_eq_true_eq] at h1
      have h4 := tried_small hi (hp.mono hiI) h1 h2
      rw [Nat.beq_eq] at h4
      have h4 := h4.symm
      split at h3
      swap
      · cases h3
      simp only [remT, addT, Term.eval, op_eq, op_rem _ 10 (by decide), op_add, e1] at h4 ⊢
      have hw : (bif A.S.any (Nat.beq (W.pc t i)) then 1 else 0) ≤ 1 := by cases A.S.any (Nat.beq (W.pc t i)) <;> decide
      generalize (bif A.S.any (Nat.beq (W.pc t i)) then 1 else 0) = w at *
      split at h4
      · rename_i h5; omega
      · cases h4
end World

def zeroT (l : List (Nat × Nat)) : List (Nat × Nat × Term) := l.map fun (a, b) => (a, b, .lit 0)
def laP : Lap := ⟨[1500, 5879, 5889, 5899, 5909, 5919], [], zeroT [(0, 248), (1170, 1174), (1367, 1372)] ++ [(1372, 1472, st 121251 121252 0), (1472, 1501, st 123808 123810 0), (1501, 1534, st 123808 123810 1), (1534, 1555, st 124832 124833 0),
  (5873, 5880, st 121251 121252 0), (5880, 5890, st 121251 121252 1), (5890, 5900, st 121251 121252 2), (5900, 5910, st 121251 121252 3), (5910, 5920, st 121251 121252 4)]⟩
def lbP : Lap := ⟨[1759, 1798, 1838, 1878], [(1558, 1681)], zeroT [(0, 248), (1170, 1176), (1177, 1184)] ++ [(1681, 1753, st 126625 126627 0), (1753, 1760, st 128416 128419 0), (1760, 1799, st 128416 128419 1), (1799, 1839, st 128416 128419 2), (1839, 1865, st 128416 128419 3),
  (1865, 1879, st2 128416 14748 1), (1879, 1905, st2 128416 14748 2), (1905, 1917, st3 15044 14748 1), (1555, 1558, st3 15044 14748 1)]⟩
def mmP : Lap := ⟨[2135, 2234], [(1946, 2061)], zeroT [(0, 248), (1170, 1172), (1184, 1186), (1921, 1923), (1928, 1941)] ++ [(2061, 2130, st 131746 131748 0), (2130, 2136, st 132000 132003 0), (2136, 2235, st 132000 132003 1), (2235, 2331, st 132000 132003 2), (1941, 1946, st2 132000 18708 0)]⟩
def reP : Lap := ⟨[2473, 2500, 2527, 2554], [(2351, 2439)], zeroT [(0, 248), (1170, 1172), (1184, 1186), (1921, 1928)] ++ [(2439, 2468, st 135585 135587 0), (2468, 2474, st 135841 135842 0), (2474, 2501, st 135841 135842 1), (2501, 2528, st 135841 135842 2), (2528, 2542, st 135841 135842 3),
  (2542, 2555, st2 135841 20268 1), (2555, 2569, st2 135841 20268 2), (2569, 2580, st3 20460 20268 1), (2348, 2351, st3 20460 20268 1)]⟩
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

namespace World
/-- **Where a thread of these warps is in its round.** -/
theorem stands {t : Thread k} {i : Nat} (hw : 4 ≤ wp t ∧ wp t ≤ 6) (hi : i < (W.runs t).length) (hp : W.Past t i) {s : Stand} (hs : standAt (walkOf (wp t) (rk t)).T (W.pc t i) = some s) : ∃ J, s.Holds (W.ρ t i) J ∧ stp W t i + 16 = 16 * rnd W t i + J := by
  have T := W.way t
  have ok : (walkOf (wp t) (rk t)).ok = true := of_loops (P := fun w r => (walkOf w r).ok = true) ⟨laT_ok, laT_ok, lbT_ok, lbT_ok, mmT_ok, reT_ok⟩ hw (rk_lt t)
  have h1 : ∃ p0 p1 x j b r H, (p0, p1, x, j, b, r, H, walkOf (wp t) (rk t)) ∈ loads7 := by
    refine of_loops (P := fun w r => ∃ p0 p1 x j b r' H, (p0, p1, x, j, b, r', H, walkOf w r) ∈ loads7) ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ hw (rk_lt t)
    · exact ⟨_, _, _, _, _, _, _, .head _⟩
    · exact ⟨_, _, _, _, _, _, _, .head _⟩
    · exact ⟨_, _, _, _, _, _, _, .tail _ (.head _)⟩
    · exact ⟨_, _, _, _, _, _, _, .tail _ (.head _)⟩
    · exact ⟨_, _, _, _, _, _, _, .tail _ (.tail _ (.head _))⟩
    · exact ⟨_, _, _, _, _, _, _, .tail _ (.tail _ (.tail _ (.head _)))⟩
  obtain ⟨p0, p1, x, j, b, r, H, h1⟩ := h1
  obtain ⟨J, h2, h3⟩ := T.walk ok hi.le (fun m hm h => count_known h1 (hm.trans hi.le) (hp.mono hm) h) le_rfl (T.pc_lt hi) hs
  have h4 : (walkOf (wp t) (rk t)).S = stLs (wp t) (rk t) ∧ (walkOf (wp t) (rk t)).K = (lp t).K := of_loops (P := fun w r => (walkOf w r).S = stLs w r ∧ (walkOf w r).K = (lpOf w r).K) ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ hw (rk_lt t)
  rw [h4.1, h4.2] at h3
  exact ⟨J, h2, h3⟩

/-- The lines that no thread comes to. -/
def _root_.Lachesis.MegaMoe.restL : List (Nat × Nat) := [(1558, 1681), (1946, 2061), (2215, 2222), (2351, 2439)]
theorem _root_.Lachesis.MegaMoe.rest_ok : (restL.all fun (a, b) => (List.range (b - a)).all fun j => Nat.ble 24 (a + j) && (List.range 16).all fun w => (List.range 2).all fun r => !(roleAt (a + j)).testBit (2 * w + r) || (Nat.ble 4 w && Nat.ble w 6 && match standAt (walkOf w r).T (a + j) with | some .dead => true | _ => false)) = true := by decide +kernel
theorem rest_no {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) : within restL (W.pc t i) = false := by
  by_contra h
  rw [Bool.not_eq_false] at h
  obtain ⟨⟨a, b⟩, h1, h2⟩ := List.any_eq_true.1 h
  simp only [Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at h2
  have h3 := List.all_eq_true.1 (List.all_eq_true.1 rest_ok _ h1) (W.pc t i - a) (List.mem_range.2 (by omega))
  rw [show a + (W.pc t i - a) = W.pc t i by omega, Bool.and_eq_true, ble_dec, decide_eq_true_eq] at h3
  have h4 := List.all_eq_true.1 (List.all_eq_true.1 h3.2 (wp t) (List.mem_range.2 (W.wp_lt t))) (rk t) (List.mem_range.2 (rk_lt t))
  rw [role hi hp h3.1, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.and_eq_true, ble_dec, ble_dec, decide_eq_true_eq, decide_eq_true_eq] at h4
  obtain ⟨hw, h5⟩ := h4
  split at h5
  · rename_i hs
    obtain ⟨J, h6, -⟩ := stands hw hi hp hs; exact h6
  · cases h5

/-- **Which step is next, by tens**: the value of a line's term. -/
theorem laps {t : Thread k} {i : Nat} (hw : 4 ≤ wp t ∧ wp t ≤ 6) (hi : i < (W.runs t).length) (hp : W.Past t i) {F : Term} (hF : termAt (lapOf (wp t) (rk t)).T (W.pc t i) = some F) : F.eval (W.ρ t i) = stp W t i % 10 := by
  have ok : (lapOf (wp t) (rk t)).ok = true := of_loops (P := fun w r => (lapOf w r).ok = true) ⟨laP_ok, laP_ok, lbP_ok, lbP_ok, mmP_ok, reP_ok⟩ hw (rk_lt t)
  have hZ : ∀ x ∈ (lapOf (wp t) (rk t)).Z, x ∈ restL := of_loops (P := fun w r => ∀ x ∈ (lapOf w r).Z, x ∈ restL) ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩ hw (rk_lt t)
  have h := lap ok hi.le hp (fun m hm => by
    by_contra h
    rw [Bool.not_eq_false] at h
    have := rest_no (W := W) (t := t) (i := m) (by omega) (hp.mono hm.le)
    obtain ⟨x, h1, h2⟩ := List.any_eq_true.1 h
    rw [show within restL (W.pc t m) = true from List.any_eq_true.2 ⟨x, hZ x h1, h2⟩] at this; cases this) le_rfl ((W.way t).pc_lt hi) hF
  have h4 : (lapOf (wp t) (rk t)).S = stLs (wp t) (rk t) := of_loops (P := fun w r => (lapOf w r).S = stLs w r) ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ hw (rk_lt t)
  rw [h4] at h; exact h
end World
end Lachesis.MegaMoe
