import Kernels.MegaMoeEightGpus.EpiO3
import Kernels.MegaMoeEightGpus.DataDef

/-! # A stretch of the epilogue that goes forward only: what its lines gave holds to its end

In a round the lines come one after another, but for some that a branch may leave out. So a lane at a line has been at each of the others before it, once, and all that they gave stands together. -/

namespace Lachesis.MegaMoeEightGpus.Num
open Lachesis.MegaMoeEightGpus Front Flow Warp Exec World
open Lachesis.MegaMoeEightGpus.Epi (segT tk tailL once)

set_option maxRecDepth 100000

theorem cntL_flat {L : List Nat} {st : Nat → State} {i j : Nat} (h : i ≤ j) (hn : ∀ m, i ≤ m → m < j → (st m).pc ∉ L) : cntL L st j = cntL L st i := by
  induction j, h using Nat.le_induction with
  | base => rfl
  | succ m hm ih => rw [show cntL L st (m + 1) = cntL L st m + if (st m).pc ∈ L then 1 else 0 from rfl, ite_eq_right (hn m hm (Nat.lt_succ_self m)), Nat.add_zero, ih fun q h1 h2 => hn q h1 (by omega)]

variable {k : Job} {C : Calls} {W : World k C} {t : Thread k} {i : Nat}

/-- From `lo` to `hi` one goes forward, past no line but those in `skip`. -/
def rampOk (lo hi : Nat) (skip : List Nat) : Bool := Nat.blt 0 lo && Nat.ble hi tlen && (List.range (hi - lo - 1)).all fun j => let q := lo + 1 + j
  (match cutOf q with | some _ => predT q | none => [q - 1]).all fun p => Nat.ble lo p && Nat.blt p q && (List.range (q - p - 1)).all fun m => skip.any (Nat.beq (p + 1 + m))

/-- **Who is in the stretch has been at each earlier line of it.** -/
theorem climb {lo hi : Nat} {skip : List Nat} (ok : rampOk lo hi skip = true) {p : Nat} (hp : lo ≤ p) (hs : p ∉ skip) : ∀ {i}, i ≤ (W.runs t).length → p ≤ W.pc t i → W.pc t i < hi →
    ∃ j ≤ i, W.pc t j = p ∧ ∀ m, j < m → m ≤ i → p < W.pc t m ∧ W.pc t m < hi := by
  unfold rampOk at ok
  rw [Bool.and_eq_true, Bool.and_eq_true, blt_dec, decide_eq_true_eq, ble_dec, decide_eq_true_eq] at ok
  obtain ⟨⟨h0, hl⟩, ok⟩ := ok
  intro i
  induction i with
  | zero =>
    intro _ h1 h2
    have h9 : W.pc t 0 = (env k t).entry := (W.way t).pc0
    have hl' : hi ≤ 6503 := hl
    rcases W.set.text t with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] at h9 <;> omega
  | succ i ih =>
    intro hi' h1 h2
    rcases Nat.eq_or_lt_of_le h1 with h3 | h3
    · exact ⟨i + 1, le_rfl, h3.symm, fun m h4 h5 => by omega⟩
    · have h4 := ((W.way t).came (i := i) (by omega) (by change W.pc t (i + 1) < tlen; omega) (by change W.pc t (i + 1) ≠ 0; omega)).2
      have h5 := List.all_eq_true.1 ok (W.pc t (i + 1) - lo - 1) (List.mem_range.2 (by omega))
      rw [show lo + 1 + (W.pc t (i + 1) - lo - 1) = W.pc t (i + 1) by omega] at h5
      have h6 := List.all_eq_true.1 h5 _ h4
      simp only [Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at h6
      obtain ⟨⟨h7, h8⟩, h9⟩ := h6
      have h7 : lo ≤ W.pc t i := h7
      have h8 : W.pc t i < W.pc t (i + 1) := h8
      have h9 : ((List.range (W.pc t (i + 1) - W.pc t i - 1)).all fun m => skip.any (Nat.beq (W.pc t i + 1 + m))) = true := h9
      have h10 : p ≤ W.pc t i := by
        by_contra hc
        have h11 := List.all_eq_true.1 h9 (p - W.pc t i - 1) (List.mem_range.2 (by omega))
        obtain ⟨x, h12, h13⟩ := List.any_eq_true.1 h11
        rw [show W.pc t i + 1 + (p - W.pc t i - 1) = p by omega, Nat.beq_eq] at h13
        subst h13; exact hs h12
      obtain ⟨j, k1, k2, k3⟩ := ih (by omega) h10 (by omega)
      exact ⟨j, by omega, k2, fun m m1 m2 => by
        rcases Nat.eq_or_lt_of_le m2 with rfl | m2
        · exact ⟨h3, h2⟩
        · exact k3 m m1 (by omega)⟩

/-- A term in what lines gave that lie outside `lo … hi`. -/
def oldT (lo hi : Nat) : Term → Bool
  | .lit _ => true
  | .var v => Nat.ble 100 v && Nat.blt v 100000 && (Nat.blt ((v - 100) / 8) lo || Nat.ble hi ((v - 100) / 8))
  | .unary _ x | .part x _ _ | .disp x _ _ => oldT lo hi x
  | .binary _ x y => oldT lo hi x && oldT lo hi y
  | .ternary _ x y z => oldT lo hi x && oldT lo hi y && oldT lo hi z

theorem hold_var {lo hi j v : Nat} (h2 : j ≤ i) (h3 : i ≤ (W.runs t).length) (h : ∀ m, j ≤ m → m < i → lo ≤ W.pc t m ∧ W.pc t m < hi) (hv : 100 ≤ v ∧ v < 100000 ∧ ((v - 100) / 8 < lo ∨ hi ≤ (v - 100) / 8)) (hlen : (v - 100) / 8 < len) : W.ρ t i v = W.ρ t j v := by
  have h4 := (W.way t).hold_ans (K := (v - 100) / 8) (k := (v - 100) % 8) (Nat.mod_lt _ (by decide)) hlen h2 h3 fun m a b => by
    have := h m a b; change W.pc t m ≠ _; omega
  rwa [show ans ((v - 100) / 8) ((v - 100) % 8) = v by unfold ans; omega] at h4
/-- What it says stands as long as one stays between. -/
theorem hold_term {lo hi j : Nat} (h2 : j ≤ i) (h3 : i ≤ (W.runs t).length) (h : ∀ m, j ≤ m → m < i → lo ≤ W.pc t m ∧ W.pc t m < hi) : ∀ x : Term, oldT lo hi x = true → x.avoids (ans len 0) 100000 = true → x.eval (W.ρ t i) = x.eval (W.ρ t j)
  | .lit _, _, _ => rfl
  | .var v, a, b => by
    simp only [oldT, Bool.and_eq_true, Bool.or_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at a
    simp only [Term.avoids, Bool.or_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at b
    exact hold_var h2 h3 h ⟨a.1.1, a.1.2, a.2⟩ (by unfold ans at b; omega)
  | .unary _ x, a, b | .part x _ _, a, b | .disp x _ _, a, b => by simp only [Term.eval, hold_term h2 h3 h x a b]
  | .binary _ x y, a, b => by
    simp only [oldT, Term.avoids, Bool.and_eq_true] at a b
    simp only [Term.eval, hold_term h2 h3 h x a.1 b.1, hold_term h2 h3 h y a.2 b.2]
  | .ternary _ x y z, a, b => by
    simp only [oldT, Term.avoids, Bool.and_eq_true] at a b
    simp only [Term.eval, hold_term h2 h3 h x a.1.1 b.1.1, hold_term h2 h3 h y a.1.2 b.1.2, hold_term h2 h3 h z a.2 b.2]

/-! ## One line -/

/-- The operands of line `p` say `ts`, and those are older than the line, till `hi`. -/
def saysT (p hi : Nat) (xs : List (Src Nat)) (ts : List Term) : Bool := Nat.beq xs.length ts.length && (xs.zip ts).all fun (x, t) => (match rd (bankAt p) x with | some u => sameT (strip u) t | none => false) && oldT p hi t && t.avoids (ans len 0) 100000
theorem saysT_vals {p hi : Nat} : ∀ {xs : List (Src Nat)} {ts : List Term}, saysT p hi xs ts = true → i < (W.runs t).length → W.pc t i = p → xs.mapM ((W.st t i).val (env k t)) = some (ts.map (Term.eval (W.ρ t i))) ∧ ∀ x ∈ ts, oldT p hi x = true ∧ x.avoids (ans len 0) 100000 = true := by
  intro xs
  induction xs with
  | nil => intro ts h _ _; cases ts <;> [simp; (simp [saysT] at h)]
  | cons x xs ih =>
    intro ts h h1 h2
    cases ts with
    | nil => simp [saysT] at h
    | cons u ts =>
      simp only [saysT, List.length_cons, List.zip_cons_cons, List.all_cons, Bool.and_eq_true, Nat.beq_eq] at h
      obtain ⟨h3, ⟨⟨h4, h5⟩, h6⟩, h7⟩ := h
      obtain ⟨a, b⟩ := ih (ts := ts) (by simp only [saysT, Bool.and_eq_true, Nat.beq_eq]; exact ⟨by omega, h7⟩) h1 h2
      split at h4
      · rename_i v hv
        have N := W.nx (List.getElem?_eq_getElem h1)
        have e1 := rd_ok N.win N.lt32 N.on.2 (a := x) (by rw [show (W.st t i).pc = p from h2]; exact hv)
        rw [← strip_eval, sameT_eq h4] at e1
        refine ⟨by simp [List.mapM_cons, e1, a], fun y hy => ?_⟩
        rcases List.mem_cons.1 hy with rfl | hy
        · exact ⟨h5, h6⟩
        · exact b y hy
      · cases h4

/-- Line `p` reckons `o` of `ts`. -/
def isAlu (hi p : Nat) (o : AluOp) (ts : List Term) : Bool := match line p with | (none, .alu o' _ xs) => decide (o' = o) && saysT p hi xs ts | _ => false
def isApx (hi p : Nat) (g : Float.Fn) (t : Term) : Bool := match line p with | (none, .approx g' true _ [x]) => decide (g' = g) && saysT p hi [x] [t] | _ => false

theorem region {p hi j : Nat} (h1 : j < i) (h2 : W.pc t j = p) (h3 : ∀ m, j < m → m ≤ i → p < W.pc t m ∧ W.pc t m < hi) (hh : p < hi) : ∀ m, j ≤ m → m < i → p ≤ W.pc t m ∧ W.pc t m < hi := fun m a b => by
  rcases Nat.eq_or_lt_of_le a with rfl | a
  · omega
  · have := h3 m a b.le; omega

/-- **What a line reckoned stands to the stretch's end**, with its operands. -/
theorem said {lo hi : Nat} {skip : List Nat} (ok : rampOk lo hi skip = true) {p : Nat} {o : AluOp} {ts : List Term} (h : isAlu hi p o ts = true) (hp : lo ≤ p) (hs : p ∉ skip) (hi' : i < (W.runs t).length) (hpi : W.Past t i) (h1 : p < W.pc t i) (h2 : W.pc t i < hi) : o.gives (ts.map (Term.eval (W.ρ t i))) (W.ρ t i (ans p 0)) = true := by
  obtain ⟨j, g1, g2, g3⟩ := climb ok hp hs hi'.le h1.le h2
  have hj : j < i := by rcases Nat.eq_or_lt_of_le g1 with rfl | h <;> [omega; exact h]
  have hr := region hj g2 g3 (by omega)
  have hjl : j < (W.runs t).length := by omega
  unfold isAlu at h
  split at h
  · rename_i o' x xs hl
    rw [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨rfl, h⟩ := h
    have hl' : line (W.pc t j) = (none, .alu o' x xs) := (congrArg line g2).trans hl
    obtain ⟨n, vs, a1, a2, a3⟩ := alu_gives hjl (hpi.mono hj.le) hl'
    obtain ⟨b1, b2⟩ := saysT_vals h hjl g2
    rw [b1] at a2; cases a2
    have e1 := (W.way t).gave hjl (k := 0) (r := x) (by rw [show line (W.st t j).pc = _ from hl']; rfl) (by decide)
    rw [show (W.st t j).pc = p from g2, a1, Option.getD_some] at e1
    have hplen : p < len := by rw [← g2]; exact (W.way t).pc_lt hjl
    have e2 : W.ρ t i (ans p 0) = W.ρ t (j + 1) (ans p 0) := (W.way t).hold_ans (by decide) hplen hj hi'.le fun m c1 c2 => by have := (g3 m c1 c2.le).1; change W.pc t m ≠ p; omega
    rw [e2]
    have e3 : ts.map (Term.eval (W.ρ t i)) = ts.map (Term.eval (W.ρ t j)) := List.map_congr_left fun x hx => hold_term hj.le hi'.le hr x (b2 x hx).1 (b2 x hx).2
    rw [e3]
    exact (congrArg (o'.gives _ · = true) e1.symm).mp a3
  · cases h
/-- The same of an approximate result. -/
theorem said_apx {lo hi : Nat} {skip : List Nat} (ok : rampOk lo hi skip = true) {p : Nat} {g : Float.Fn} {x : Term} (h : isApx hi p g x = true) (hp : lo ≤ p) (hs : p ∉ skip) (hi' : i < (W.runs t).length) (hpi : W.Past t i) (h1 : p < W.pc t i) (h2 : W.pc t i < hi) : Float.Holds g true [x.eval (W.ρ t i)] (W.ρ t i (ans p 0)) := by
  obtain ⟨j, g1, g2, g3⟩ := climb ok hp hs hi'.le h1.le h2
  have hj : j < i := by rcases Nat.eq_or_lt_of_le g1 with rfl | h <;> [omega; exact h]
  have hr := region hj g2 g3 (by omega)
  have hjl : j < (W.runs t).length := by omega
  unfold isApx at h
  split at h
  · rename_i g' y xs hl
    rw [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨rfl, h⟩ := h
    have hl' : line (W.pc t j) = (none, .approx g' true y [xs]) := (congrArg line g2).trans hl
    have hv := plain_valid hjl (hpi.mono hj.le) (by rw [hl']; rfl)
    obtain ⟨told, pick, hst⟩ := (W.nx (List.getElem?_eq_getElem hjl)).step_of hl' hv
    simp only [Instr.step] at hst
    replace hst := bind_iff.1 hst; obtain ⟨_, -, hst⟩ := hst
    replace hst := bind_iff.1 hst; obtain ⟨vs, a2, hst⟩ := hst
    replace hst := bind_iff.1 hst; obtain ⟨n, a3, hst⟩ := hst
    have hst := (Prod.mk.inj (Option.some.inj hst)).2
    have a1 : (W.st t (j + 1)).regs y = some n.1 := by rw [← hst]; simp [TState.adv, TState.set]
    obtain ⟨b1, b2⟩ := saysT_vals h hjl g2
    rw [b1] at a2; cases a2
    have e1 := (W.way t).gave hjl (k := 0) (r := y) (by rw [show line (W.st t j).pc = _ from hl']; rfl) (by decide)
    rw [show (W.st t j).pc = p from g2, a1, Option.getD_some] at e1
    have hplen : p < len := by rw [← g2]; exact (W.way t).pc_lt hjl
    have e2 : W.ρ t i (ans p 0) = W.ρ t (j + 1) (ans p 0) := (W.way t).hold_ans (by decide) hplen hj hi'.le fun m c1 c2 => by have := (g3 m c1 c2.le).1; change W.pc t m ≠ p; omega
    have h3 := b2 x (by simp)
    rw [e2, hold_term hj.le hi'.le hr x h3.1 h3.2]
    exact (congrArg (Float.Holds g' true _) e1.symm).mp n.2
  · cases h
end Lachesis.MegaMoeEightGpus.Num
