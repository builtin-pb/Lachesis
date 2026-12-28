import Kernels.MegaMhc.Gives
import Proofs.Kit.Value.Packed
import Proofs.Kit.AluTotal

/-! # A leg's arithmetic, read off its path

`P.at pc n k` is the number of what the `n`-th step at line `pc` of the path `P` writes to its `k`-th register, and `P.arg pc n i` the term of its `i`-th operand. That a step there is an operation on given terms is a check on the path (`Log.alu`, `Log.approx`, `Log.hears`), decided by the kernel for all lanes at once; `Runs.alu`, `Runs.approx` and `Runs.hears` turn it into the relation of the numbers. `Runs.fly` and `Runs.sum` do so for a whole exchange and a whole sum. The checks may know the lane that number 1 is. -/

namespace Lachesis.MegaMhc
open Front Flow
open Lachesis.Float (Arith f32 bf16)

/-! ## Terms -/

/-- The term where number 1 is `c`, if that is known. -/
def _root_.Lachesis.Flow.Term.known (c : Option Nat) : Term → Term
  | .lit n => .lit n
  | .var i => match c, Nat.beq i 1 with | some l, true => .lit l | _, _ => .var i
  | .unary o x => match known c x with | .lit a => .lit (o.apply [a]) | x => .unary o x
  | .binary o x y => match known c x, known c y with | .lit a, .lit b => .lit (o.apply [a, b]) | x, y => .binary o x y
  | .ternary o x y z => match o, known c z with
    | .selp, .lit a => bif Nat.beq a 0 then known c y else known c x
    | o, z => .ternary o (known c x) (known c y) z
  | .part x l w => .part (known c x) l w
  | .disp x w k => .disp (known c x) w k

theorem known_eval {ρ : Valuation} {c : Option Nat} (h : ∀ l ∈ c, ρ 1 = l) : ∀ t : Term, (t.known c).eval ρ = t.eval ρ
  | .lit _ => rfl
  | .var i => by
    unfold Term.known
    split
    · next e => rw [Nat.eq_of_beq_eq_true e]; exact (h _ rfl).symm
    · rfl
  | .unary o x => by
    have hx := known_eval h x
    unfold Term.known
    split
    · next e => rw [e] at hx; simp only [Term.eval] at hx ⊢; rw [hx]
    · simp only [Term.eval, hx]
  | .binary o x y => by
    have hx := known_eval h x
    have hy := known_eval h y
    unfold Term.known
    split
    · next e e' => rw [e] at hx; rw [e'] at hy; simp only [Term.eval] at hx hy ⊢; rw [hx, hy]
    · simp only [Term.eval, hx, hy]
  | .ternary o x y z => by
    have hx := known_eval h x
    have hy := known_eval h y
    have hz := known_eval h z
    unfold Term.known
    split
    · next a e =>
      rw [e] at hz; simp only [Term.eval] at hz ⊢; rw [← hz]
      cases ha : Nat.beq a 0
      · simp only [Bool.cond_false, hx, AluOp.apply, ite_eq_right (Nat.ne_of_beq_eq_false ha)]
      · simp only [Bool.cond_true, hy, AluOp.apply, ite_eq_left (Nat.eq_of_beq_eq_true ha)]
    · simp only [Term.eval, hx, hy, hz]
  | .part x _ _ | .disp x _ _ => by simp only [Term.known, Term.eval, known_eval h x]

/-! ## Steps by their lines -/

/-- The `n`-th step at a line. -/
def Log.step (P : Log) (pc n : Nat) : Option Item := (P.items.filter fun it => Nat.beq it.pc pc)[n]?
def Log.at (P : Log) (pc n k : Nat) : Nat := told ((P.step pc n).elim 0 (·.o)) k
def Log.arg (P : Log) (pc n i : Nat) : Term := (P.step pc n).elim (.lit 0) fun it => it.args.getD i (.lit 0)
/-- What the step leaves. -/
def Log.out (P : Log) (pc n : Nat) : Term := .var (P.at pc n 0)

noncomputable def Log.alu (P : Log) (c : Option Nat) (pc n : Nat) (op : AluOp) (ts : List Term) : Bool :=
  match P.step pc n, (lines pc).2 with
  | some ⟨_, _, none, as⟩, .alu op' _ _ => decide (op' = op) && decide (as.map (·.known c) = ts)
  | _, _ => false

noncomputable def Log.approx (P : Log) (c : Option Nat) (pc n : Nat) (fn : Float.Fn) (ftz : Bool) (ts : List Term) : Bool :=
  match P.step pc n, (lines pc).2 with
  | some ⟨_, _, none, as⟩, .approx fn' ftz' _ _ => decide (fn' = fn) && decide (ftz' = ftz) && decide (as.map (·.known c) = ts)
  | _, _ => false

/-- At the shuffle at `pc`, lane `l` on `P` hears the lane `l'` on `Q`, which offers `t`. -/
noncomputable def Log.hears (P Q : Log) (l l' pc n : Nat) (t : Term) : Bool :=
  match P.step pc n with
  | none => false
  | some a =>
    let j := P.shfls.findIdx fun it => Nat.beq it.o a.o
    match P.shfls[j]?, Q.shfls[j]? with
    | some a', some b => Nat.beq a'.o a.o && match (lines a'.pc).2, a'.args, b.args with
      | .shfl md .., [_, .lit b, .lit c, _], ty :: _ => Nat.beq (MegaMhc.hears md l b c) l' && decide (ty.known (some l') = t)
      | _, _, _ => false
    | _, _ => false

theorem Log.step_mem {P : Log} {pc n : Nat} {it : Item} (h : P.step pc n = some it) : it ∈ P.items ∧ it.pc = pc := by
  have := List.mem_filter.1 (List.mem_of_getElem? h)
  exact ⟨this.1, Nat.eq_of_beq_eq_true this.2⟩

/-- A warp's lanes are on the legs `P l` with the numbers `ρ l`. -/
structure Runs (P : Nat → Log) (ρ : Nat → Valuation) : Prop where
  gave : ∀ l < 32, (P l).Gave (ρ l)
  swapped : Swapped P ρ
  lane : ∀ l < 32, ρ l 1 = l

variable {P : Nat → Log} {ρ : Nat → Valuation} {l pc n : Nat} {c : Option Nat} {ts : List Term}

theorem Runs.known (R : Runs P ρ) (hl : l < 32) (hc : c = none ∨ c = some l) (as : List Term) : (as.map (·.known c)).map (·.eval (ρ l)) = as.map (·.eval (ρ l)) := by
  rw [List.map_map]
  refine List.map_congr_left fun t _ => known_eval ?_ t
  rcases hc with rfl | rfl <;> intro x hx <;> cases hx; exact R.lane l hl

theorem Runs.alu (R : Runs P ρ) (hl : l < 32) (hc : c = none ∨ c = some l) {op : AluOp} (h : (P l).alu c pc n op ts = true) :
    op.gives (ts.map (·.eval (ρ l))) (ρ l ((P l).at pc n 0)) := by
  unfold Log.alu at h
  split at h
  · next o pc' as op' d xs e e' =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨hm, rfl⟩ := Log.step_mem e
    have := R.gave l hl _ hm rfl
    unfold Item.Gave at this
    rw [e'] at this
    rw [R.known hl hc, show (P l).at pc' n 0 = told o 0 by unfold Log.at; rw [e]; rfl]
    exact this
  · cases h

theorem Runs.approx (R : Runs P ρ) (hl : l < 32) (hc : c = none ∨ c = some l) {fn : Float.Fn} {ftz : Bool} (h : (P l).approx c pc n fn ftz ts = true) :
    Float.Holds fn ftz (ts.map (·.eval (ρ l))) (ρ l ((P l).at pc n 0)) := by
  unfold Log.approx at h
  split at h
  · next o pc' as fn' ftz' d xs e e' =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
    obtain ⟨hm, rfl⟩ := Log.step_mem e
    have := R.gave l hl _ hm rfl
    unfold Item.Gave at this
    rw [e'] at this
    rw [R.known hl hc, show (P l).at pc' n 0 = told o 0 by unfold Log.at; rw [e]; rfl]
    exact this
  · cases h

theorem Runs.hears (R : Runs P ρ) (hl : l < 32) {l' : Nat} {t : Term} (h : (P l).hears (P l') l l' pc n t = true) :
    ρ l ((P l).at pc n 0) = t.eval (ρ l') % 2 ^ 32 := by
  unfold Log.hears at h
  split at h
  · cases h
  next a e =>
  simp only at h
  split at h
  · next a' b ea eb =>
    rw [Bool.and_eq_true] at h
    obtain ⟨ho, h⟩ := h
    split at h
    · next md _ _ _ _ _ _ tx tb tc tm ty ts el aa ab =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨h1, rfl⟩ := h
      have h1 := Nat.eq_of_beq_eq_true h1
      have := R.swapped _ l a' hl ea _ _ _ _ _ _ _ el _ _ _ _ aa b (by simp only [Term.eval]; rw [h1]; exact eb) _ _ ab
      simp only [Term.eval] at this
      rw [h1] at this
      rw [known_eval (c := some l') (by intro x hx; cases hx; exact R.lane l' (by rw [← h1]; exact Nat.mod_lt _ (by decide))),
        show (P l).at pc n 0 = told a'.o 0 by unfold Log.at; rw [e, Nat.eq_of_beq_eq_true ho]; rfl]
      exact this
    · cases h
  · cases h

/-! ## An exchange and a sum -/

/-- An operation on one element, as `FP` has it. -/
abbrev one (op : Arith) : AluOp := .flt op f32 1 .rn false false

/-- What the lanes hold before the `i`-th exchange, which begins with `x` and goes by the masks and the lines of the shuffles `ps`, each with its operation in the next line. -/
def Flown (P : Nat → Log) (ps : List (Nat × Nat)) (n : Nat) (x : Nat → Term) (i l : Nat) : Term :=
  match i with | 0 => x l | i + 1 => (P l).out ((ps.getD i (0, 0)).2 + 1) n

/-- The `w` lanes `e j` exchange so. -/
noncomputable def flies (P : Nat → Log) (e : Nat → Nat) (w : Nat) (op : Arith) (ps : List (Nat × Nat)) (n : Nat) (x : Nat → Term) (i j : Nat) : Bool :=
  let (m, pc) := ps.getD i (0, 0)
  Nat.blt (e j) 32 && Nat.blt (j ^^^ m) w && (P (e j)).hears (P (e (j ^^^ m))) (e j) (e (j ^^^ m)) pc n (Flown P ps n x i (e (j ^^^ m))) &&
    (P (e j)).alu (some (e j)) (pc + 1) n (one op) [Flown P ps n x i (e j), (P (e j)).out pc n]

theorem flies_congr {P P' : Nat → Log} {e : Nat → Nat} {w : Nat} {op : Arith} {ps : List (Nat × Nat)} {n i j : Nat} {x x' : Nat → Term} (h1 : P (e j) = P' (e j))
    (h2 : P (e (j ^^^ (ps.getD i (0, 0)).1)) = P' (e (j ^^^ (ps.getD i (0, 0)).1))) (x1 : x (e j) = x' (e j)) (x2 : x (e (j ^^^ (ps.getD i (0, 0)).1)) = x' (e (j ^^^ (ps.getD i (0, 0)).1))) :
    flies P e w op ps n x i j = flies P' e w op ps n x' i j := by
  unfold flies Flown
  cases i <;> simp only [h1, h2, x1, x2]

theorem Runs.fly (R : Runs P ρ) {e : Nat → Nat} {w : Nat} {op : Arith} {ps : List (Nat × Nat)} {x : Nat → Term} {X : Nat → Nat}
    (hx : ∀ j < w, X j = (x (e j)).eval (ρ (e j)) ∧ X j < 2 ^ 32) (h : ∀ i < ps.length, ∀ j < w, flies P e w op ps n x i j = true) (h0 : ps ≠ []) :
    Butterfly w (ps.map (·.1)) op X fun j => (Flown P ps n x ps.length (e j)).eval (ρ (e j)) := by
  let z : Nat → Nat → Nat := fun i => if i = 0 then X else fun j => (Flown P ps n x i (e j)).eval (ρ (e j))
  have zv : ∀ i, ∀ j < w, z i j = (Flown P ps n x i (e j)).eval (ρ (e j)) := fun i j hj => by
    rcases i with _ | i
    · exact (hx j hj).1
    · rfl
  have go : ∀ i < ps.length, ∀ j < w, e j < 32 ∧ j ^^^ (ps.map (·.1)).getD i 0 < w ∧
      ρ (e j) ((P (e j)).at (ps.getD i (0, 0)).2 n 0) = (Flown P ps n x i (e (j ^^^ (ps.map (·.1)).getD i 0))).eval (ρ (e (j ^^^ (ps.map (·.1)).getD i 0))) % 2 ^ 32 ∧
      FP op [(Flown P ps n x i (e j)).eval (ρ (e j)), ρ (e j) ((P (e j)).at (ps.getD i (0, 0)).2 n 0)] (z (i + 1) j) := fun i hi j hj => by
    have := h i hi j hj
    simp only [flies, Bool.and_eq_true, Nat.blt_eq] at this
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := this
    have em : (ps.map (·.1)).getD i 0 = (ps.getD i (0, 0)).1 := by simp [List.getD, List.getElem?_map]; cases ps[i]? <;> rfl
    rw [em]
    exact ⟨h1, h2, R.hears h1 h3, R.alu h1 (.inr rfl) h4⟩
  have lt : ∀ i ≤ ps.length, ∀ j < w, z i j < 2 ^ 32 := fun i hi j hj => by
    rcases i with _ | i
    · exact (hx j hj).2
    · exact AluOp.gives_f32_lt (go i hi j hj).2.2.2
  refine ⟨z, rfl, by unfold z; rw [List.length_map, ite_eq_right (by simpa using h0)], fun i hi j hj => ?_⟩
  rw [List.length_map] at hi
  obtain ⟨-, g2, g3, g4⟩ := go i hi j hj
  rw [zv i j hj, zv i _ g2]
  rw [g3, ← zv i _ g2, Nat.mod_eq_of_lt (lt i hi.le _ g2), zv i _ g2] at g4
  exact g4

/-- Lane `l` adds up from 0 what the `m` lines `pc`, `pc + 2`, … load, each in the next line. -/
noncomputable def Log.sums (P : Log) (pc m : Nat) : Bool :=
  (List.range m).all fun i => P.alu none (pc + 2 * i + 1) 0 (one .add) (bif Nat.beq i 0 then [P.out pc 0, .lit 0] else [P.out (pc + 2 * i - 1) 0, P.out (pc + 2 * i) 0])

theorem Runs.sum (R : Runs P ρ) (hl : l < 32) {m : Nat} (hm : 0 < m) {x : Nat → Nat} (hx : ∀ i < m, ρ l ((P l).at (pc + 2 * i) 0 0) = x i) (h : (P l).sums pc m = true) :
    SumFromZero m x (ρ l ((P l).at (pc + 2 * m - 1) 0 0)) := by
  refine ⟨fun i => if i = 0 then 0 else ρ l ((P l).at (pc + 2 * i - 1) 0 0), rfl, ite_eq_right hm.ne', fun i hi => ?_⟩
  have g := R.alu hl (.inl rfl) (List.all_eq_true.1 h i (List.mem_range.2 hi))
  beta_reduce
  rw [ite_eq_right (Nat.succ_ne_zero i), show pc + 2 * (i + 1) - 1 = pc + 2 * i + 1 by omega]
  rw [← hx i hi]
  rcases i with _ | i
  · exact g
  · rw [ite_eq_right (Nat.succ_ne_zero i), ite_eq_right (Nat.succ_ne_zero i)]; exact g

/-! ## Steps by what they write, back from a term -/

/-- A path's items as a tree by their steps, for the kernel to look them up fast. -/
inductive Shelf
  | nil
  | node (v : Option Item) (l r : Shelf)

namespace Shelf
def get : Shelf → Nat → Option Item
  | nil, _ => none
  | node v l r, n => match n with
    | 0 => v
    | m + 1 => bif Nat.beq (m % 2) 0 then l.get (m / 2) else r.get (m / 2)

def set : Nat → Shelf → Nat → Item → Shelf
  | 0, b, _, _ => b
  | f + 1, b, n, t => match b, n with
    | nil, 0 => node (some t) nil nil
    | node _ l r, 0 => node (some t) l r
    | nil, m + 1 => bif Nat.beq (m % 2) 0 then node none (set f nil (m / 2) t) nil else node none nil (set f nil (m / 2) t)
    | node v l r, m + 1 => bif Nat.beq (m % 2) 0 then node v (set f l (m / 2) t) r else node v l (set f r (m / 2) t)

theorem get_set {t it : Item} : ∀ (f : Nat) (b : Shelf) (n k : Nat), (set f b n t).get k = some it → it = t ∨ ∃ k, b.get k = some it
  | 0, _, _, k, h => .inr ⟨k, h⟩
  | f + 1, b, n, k, h => by
    have left {v l r m} (h : l.get m = some it) : ∃ k, (node v l r).get k = some it := ⟨2 * m + 1, by simpa [get, show Nat.beq 0 0 = true from rfl] using h⟩
    have right {v l r m} (h : r.get m = some it) : ∃ k, (node v l r).get k = some it := ⟨2 * m + 2, by simpa [get, Nat.add_mod, show Nat.beq 1 0 = false from rfl, show (2 * m + 1) / 2 = m by omega] using h⟩
    have none {k} : nil.get k ≠ some it := by simp [get]
    unfold set at h
    split at h
    · cases k with
      | zero => cases h; exact .inl rfl
      | succ k => simp only [get] at h; cases hb : Nat.beq (k % 2) 0 <;> rw [hb] at h <;> cases h
    · cases k with
      | zero => cases h; exact .inl rfl
      | succ k => exact .inr ⟨k + 1, h⟩
    · next m =>
      cases hm : Nat.beq (m % 2) 0 <;> rw [hm] at h <;> cases k with
      | zero => cases h
      | succ k =>
        simp only [Bool.cond_true, Bool.cond_false, get] at h
        cases hb : Nat.beq (k % 2) 0 <;> rw [hb] at h
        all_goals first
          | cases h; done
          | exact (get_set f _ _ _ h).imp id fun ⟨_, h⟩ => absurd h none
    · next v l r m =>
      cases hm : Nat.beq (m % 2) 0 <;> rw [hm] at h <;> cases k with
      | zero => exact .inr ⟨0, h⟩
      | succ k =>
        simp only [Bool.cond_true, Bool.cond_false, get] at h
        cases hb : Nat.beq (k % 2) 0 <;> rw [hb] at h <;> simp only [Bool.cond_true, Bool.cond_false] at h
        all_goals first
          | exact .inr (left h)
          | exact .inr (right h)
          | (obtain h | ⟨_, h⟩ := get_set f _ _ _ h
             · exact .inl h
             · first | exact .inr (left h) | exact .inr (right h))
end Shelf

def Log.shelf (P : Log) : Shelf := P.items.foldl (fun b it => b.set 14 it.o it) .nil

theorem Log.shelf_mem {P : Log} {k : Nat} {it : Item} (h : P.shelf.get k = some it) : it ∈ P.items := by
  have go : ∀ (is : List Item) (b : Shelf) (k : Nat), (is.foldl (fun b it => b.set 14 it.o it) b).get k = some it → it ∈ is ∨ ∃ k, b.get k = some it := fun is => by
    induction is with
    | nil => exact fun b k h => .inr ⟨k, h⟩
    | cons t is ih =>
      intro b k h
      rcases ih _ _ h with h | ⟨k, h⟩
      · exact .inl (List.mem_cons_of_mem _ h)
      · rcases Shelf.get_set _ _ _ _ h with rfl | h
        · exact .inl List.mem_cons_self
        · exact .inr h
  rcases go _ _ _ h with h | ⟨k, h⟩
  · exact h
  · simp [Shelf.get] at h

/-- The operation and the operands that gave a number. -/
noncomputable def Log.source (P : Log) (t : Term) : Option (AluOp × List Term) :=
  match t with
  | .var v => force v fun v => match P.shelf.get ((v - 1000) / 8) with
    | some ⟨o, pc, none, as⟩ => match (lines pc).2 with | .alu op _ _ => bif Nat.beq (told o 0) v then some (op, as) else none | _ => none
    | _ => none
  | _ => none

/-- `t` is `op` of the terms `ts`. -/
noncomputable def Log.did (P : Log) (t : Term) (op : AluOp) (ts : List Term) : Bool := decide (P.source t = some (op, ts))

theorem Runs.source (R : Runs P ρ) (hl : l < 32) {t : Term} {op : AluOp} (h : (P l).source t = some (op, ts)) : op.gives (ts.map (·.eval (ρ l))) (t.eval (ρ l)) := by
  unfold Log.source at h
  split at h
  · next v =>
    rw [show ∀ (n : Nat) (k : Nat → Option (AluOp × List Term)), force n k = k n from fun n k => by cases n <;> rfl] at h
    split at h
    · next o pc as e =>
      split at h
      · next op' _ _ el =>
        cases hv : Nat.beq (told o 0) v with
        | false => rw [hv] at h; cases h
        | true =>
          rw [hv] at h; cases h
          have := R.gave l hl _ (Log.shelf_mem e) rfl
          unfold Item.Gave at this
          rw [el] at this
          simp only [Term.eval]; rw [← Nat.eq_of_beq_eq_true hv]; exact this
      · cases h
    · cases h
  · cases h

theorem Runs.did (R : Runs P ρ) (hl : l < 32) {t : Term} {op : AluOp} (h : (P l).did t op ts = true) : op.gives (ts.map (·.eval (ρ l))) (t.eval (ρ l)) :=
  R.source hl (of_decide_eq_true h)

/-- What an accumulator held `n` steps before it held `t`, each step being `op` of operands that `ok` says are right and of what it held. -/
noncomputable def Log.unroll (P : Log) (op : AluOp) (ok : Nat → List Term → Bool) : Nat → Term → Option Term
  | 0, t => some t
  | n + 1, t => match P.source t with
    | none => none
    | some (op', as) => bif decide (op' = op) && ok n as.dropLast then unroll P op ok n (as.getLastD (.lit 0)) else none

theorem Runs.unroll (R : Runs P ρ) (hl : l < 32) {op : AluOp} {ok : Nat → List Term → Bool} (h0 : ∀ i, ok i [] = false) : ∀ (n : Nat) {t u : Term}, (P l).unroll op ok n t = some u →
    ∃ z : Nat → Term, z 0 = u ∧ z n = t ∧ ∀ i < n, ∃ as, ok i as = true ∧ op.gives ((as ++ [z i]).map (·.eval (ρ l))) ((z (i + 1)).eval (ρ l))
  | 0, t, u, h => ⟨fun _ => t, by simpa [Log.unroll] using h, rfl, fun i hi => absurd hi (by omega)⟩
  | n + 1, t, u, h => by
    unfold Log.unroll at h
    split at h
    · cases h
    · next op' as e =>
      cases hb : (decide (op' = op) && ok n as.dropLast) with
      | false => rw [hb] at h; cases h
      | true =>
        rw [hb] at h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
        obtain ⟨rfl, hk⟩ := hb
        obtain ⟨z, z0, zn, hz⟩ := R.unroll hl h0 n h
        have ne : as ≠ [] := by rintro rfl; rw [List.dropLast_nil, h0] at hk; cases hk
        refine ⟨fun i => if i = n + 1 then t else z i, by beta_reduce; rw [ite_eq_right (by omega)]; exact z0, ite_eq_left rfl, fun i hi => ?_⟩
        beta_reduce
        rw [ite_eq_right (by omega)]
        by_cases hin : i = n
        · subst hin
          rw [ite_eq_left rfl, zn]
          refine ⟨as.dropLast, hk, ?_⟩
          rw [List.getLastD_eq_getLast?, List.getLast?_eq_getLast_of_ne_nil ne, Option.getD_some, List.dropLast_append_getLast ne]
          exact R.source hl e
        · rw [ite_eq_right (by omega)]; exact hz i (by omega)

/-- The number of the `k`-th register that the `n`-th load writes, and the `i`-th operand of the `n`-th store, of memory and of Tensor Memory. -/
noncomputable def Log.nth (P : Log) (f : Instr Nat → Bool) (n : Nat) : Option Item := (P.items.filter fun it => f (lines it.pc).2)[n]?
noncomputable def Log.got (P : Log) (n k : Nat) : Nat := told ((P.nth (fun | .ld .. => true | _ => false) n).elim 0 (·.o)) k
noncomputable def Log.put (P : Log) (n i : Nat) : Term := (P.nth (fun | .st .. => true | _ => false) n).elim (.lit 0) fun it => it.args.getD i (.lit 0)
noncomputable def Log.tcPut (P : Log) (n i : Nat) : Term := (P.nth (fun | .tcSt .. => true | _ => false) n).elim (.lit 0) fun it => it.args.getD i (.lit 0)

/-- Stretches of `n` steps, each from where the one before ends. -/
theorem Steps.glue {α : Type} {K n : Nat} (hn : 0 < n) {first last : α} {step : Nat → α → α → Prop} (Z : Nat → Nat → α) (h0 : Z 0 0 = first) (hz : ∀ k, k + 1 < K → Z (k + 1) 0 = Z k n) (hK : 0 < K)
    (h1 : Z (K - 1) n = last) (h : ∀ k < K, ∀ m < n, step (n * k + m) (Z k m) (Z k (m + 1))) : Steps (K * n) first last step := by
  have hp := Nat.mul_pos hK hn
  refine ⟨fun i => if i = K * n then last else Z (i / n) (i % n), ?_, ite_eq_left rfl, fun i hi => ?_⟩
  · beta_reduce; rw [ite_eq_right hp.ne, Nat.zero_div, Nat.zero_mod]; exact h0
  · beta_reduce
    rw [ite_eq_right hi.ne]
    have hk : i / n < K := (Nat.div_lt_iff_lt_mul hn).2 hi
    have hm := Nat.mod_lt i hn
    have e := Nat.div_add_mod i n
    have g := h _ hk _ hm
    rw [e] at g
    convert g using 1
    by_cases hc : i % n + 1 = n
    · by_cases hl : i / n + 1 = K
      · have : i + 1 = K * n := by rw [← hl, Nat.succ_mul, Nat.mul_comm]; omega
        rw [ite_eq_left this, hc, ← h1]; congr 1; omega
      · have e2 : i + 1 = n * (i / n + 1) := by rw [Nat.mul_succ]; omega
        have : i + 1 ≠ K * n := by rw [e2, Nat.mul_comm K]; exact fun h => hl (Nat.eq_of_mul_eq_mul_left hn h)
        rw [ite_eq_right this, hc, e2, Nat.mul_div_cancel_left _ hn, Nat.mul_mod_right]; exact hz _ (by omega)
    · have e2 : i + 1 = n * (i / n) + (i % n + 1) := by omega
      have lt : i % n + 1 < n := by omega
      have : i + 1 ≠ K * n := fun h => by
        rw [h, Nat.mul_comm] at e2
        have := congrArg (· % n) e2
        simp [Nat.mod_eq_of_lt lt] at this
      rw [ite_eq_right this]
      congr 1
      · rw [e2, Nat.mul_add_div hn, Nat.div_eq_of_lt lt, Nat.add_zero]
      · rw [e2, Nat.mul_add_mod, Nat.mod_eq_of_lt lt]

theorem Steps.join {α : Type} {K n : Nat} (hK : 0 < K) (hn : 0 < n) {step : Nat → α → α → Prop} (A : Nat → α) (h : ∀ k < K, Steps n (A k) (A (k + 1)) fun m => step (n * k + m)) :
    Steps (K * n) (A 0) (A K) step := by
  classical
  have : ∀ k, ∃ z : Nat → α, k < K → z 0 = A k ∧ z n = A (k + 1) ∧ ∀ i < n, step (n * k + i) (z i) (z (i + 1)) := fun k => by
    by_cases hk : k < K
    · obtain ⟨z, hz⟩ := h k hk; exact ⟨z, fun _ => hz⟩
    · exact ⟨fun _ => A 0, fun h => absurd h hk⟩
  choose Z hZ using this
  refine Steps.glue hn Z (hZ 0 hK).1 (fun k hk => ?_) hK ?_ fun k hk m hm => (hZ k hk).2.2 m hm
  · rw [(hZ _ hk).1, (hZ k (by omega)).2.1]
  · rw [(hZ _ (by omega)).2.1, Nat.sub_add_cancel hK]

/-! ## Two numbers in one register -/

/-- The halves of a word, each a number of bf16 made one of f32, and two numbers in one register. -/
def low (t : Term) : Term := .binary (.shl 32) t (.lit 16)
def high (t : Term) : Term := .binary (.and 32) t (.lit 4294901760)
def packed (t u : Term) : Term := .binary (.pack 32) t u
abbrev both (op : Arith) : AluOp := .flt op f32 2 .rn false false
/-- The rounding of two numbers to bf16, the higher one the first operand. -/
abbrev narrow : AluOp := .fcvt (.flt f32) bf16 2 1 .rn false false false

theorem packed_halves (ρ : Valuation) (t : Term) {u : Nat} (hu : u < 2) : bits ((packed (low t) (high t)).eval ρ) (32 * u) 32 = wide (bits (t.eval ρ) (16 * u) 16) := by
  have hi : ∀ x, x &&& 4294901760 = x / 2 ^ 16 % 2 ^ 16 * 2 ^ 16 := fun x => by
    apply Nat.eq_of_testBit_eq; intro i
    rw [show 4294901760 = (2 ^ 16 - 1) * 2 ^ 16 by decide, Nat.testBit_and, Nat.testBit_mul_two_pow, Nat.testBit_mul_two_pow, Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
    by_cases h : 16 ≤ i
    · simp [h, Nat.sub_add_cancel h, Bool.and_comm]
    · simp [h]
  simp only [packed, low, high, Term.eval, AluOp.apply]
  rw [bits_cat hu (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)), hi, Nat.shiftLeft_eq]
  unfold wide bits
  rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl
  · simp only [ite_true]; norm_num; omega
  · simp only [one_ne_zero, ite_false]; norm_num; omega

theorem low_eval (ρ : Valuation) (t : Term) : (low t).eval ρ = wide (bits (t.eval ρ) 0 16) := by
  have h := packed_halves ρ t (u := 0) (by decide)
  simp only [packed, low, high, Term.eval, AluOp.apply] at h ⊢
  rw [bits_cat (by decide) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))] at h
  exact h
theorem high_eval (ρ : Valuation) (t : Term) : (high t).eval ρ = wide (bits (t.eval ρ) 16 16) := by
  have h := packed_halves ρ t (u := 1) (by decide)
  simp only [packed, low, high, Term.eval, AluOp.apply] at h ⊢
  rw [bits_cat (by decide) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))] at h
  exact h

theorem packed_same (ρ : Valuation) {t : Term} (h : t.eval ρ < 2 ^ 32) {u : Nat} (hu : u < 2) : bits ((packed t t).eval ρ) (32 * u) 32 = t.eval ρ := by
  simp only [packed, Term.eval, AluOp.apply]
  rw [bits_cat hu h h]; split <;> rfl

theorem both_lane {op : Arith} {xs : List Nat} {w u : Nat} (h : (both op).gives xs w) (hu : u < 2) : FP op (xs.map fun v => bits v (32 * u) 32) (bits w (32 * u) 32) := Float.packed_lane h hu

private theorem bf16_lt {m : Float.Mode} {ftz sf : Bool} {x : Float.Ex} {r : Nat} (h : bf16.round m ftz sf x = some r) : r < 2 ^ 16 := by
  have hs : ∀ neg, bf16.sign neg ≤ 2 ^ 15 := by intro neg; cases neg <;> decide
  have hm : bf16.maxFin = 0x7F7F := by decide
  have hi : ∀ neg, bf16.inf neg = some (bf16.sign neg + 0x7F80) := by intro neg; cases neg <;> decide
  have hl : bf16.low = 0 := rfl
  cases x with
  | nan c => cases c <;> simp [Float.Fmt.round, show bf16.supportsNaN = true by decide, hl] at h; rw [← h]; decide
  | inf neg =>
    have := hs neg
    simp only [Float.Fmt.round, hi, hm, hl, pow_zero, mul_one, Option.map_id'] at h
    split at h <;> (simp only [Option.some.injEq] at h; omega)
  | num neg n d q =>
    have := hs neg
    simp only [Float.Fmt.round, hi, hm, hl, pow_zero, mul_one, Option.map_id'] at h
    split_ifs at h <;> (simp only [Option.some.injEq] at h; omega)

theorem narrow_lane {y x w u : Nat} (h : narrow.gives [y, x] w) (hu : u < 2) : Narrow (if u = 0 then x else y) (bits w (16 * u) 16) := by
  let r := fun x => bf16.round .rn (cvtFtz false bf16) false (f32.ex false x)
  have l1 : ∀ x, (AluOp.fcvt (.flt f32) bf16 1 1 .rn false false false).lanes [x] = some (bf16, [r x]) := fun x => by simp [AluOp.lanes, r, CvtSrc.ex, cvtFtz]
  have l2 : narrow.lanes [y, x] = some (bf16, [r x, r y]) := by simp [AluOp.lanes, r, CvtSrc.ex, cvtFtz]
  have bd : ∀ x v, r x = some v → v < 2 ^ 16 := fun x v h => bf16_lt h
  have one : ∀ x z, z < 2 ^ 16 → (match r x with | some v => z = v | none => (bf16.model z).isNaN = true) → Narrow x z := fun x z hz h => by
    unfold Narrow AluOp.gives AluOp.unspec AluOp.apply
    simp only [l1]
    cases hr : r x with
    | some v => rw [hr] at h; simpa using h
    | none =>
      rw [hr] at h
      have e : bits z 0 16 = z := by rw [bits, pow_zero, Nat.div_one, Nat.mod_eq_of_lt hz]
      simp only [List.all_cons, List.all_nil, Option.isSome_none, Bool.false_eq_true, ite_false, List.length_singleton, Nat.mul_one, List.zipIdx_cons, List.zipIdx_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq, Nat.zero_mul, show bf16.bits = 16 from rfl, e]
      exact ⟨hz, h⟩
  have lt : ∀ o, bits w o 16 < 2 ^ 16 := fun o => Nat.mod_lt _ (by decide)
  unfold AluOp.gives AluOp.unspec AluOp.apply at h
  simp only [l2] at h
  refine one _ _ (lt _) ?_
  have hu : u = 0 ∨ u = 1 := by omega
  cases hx : r x <;> cases hy : r y <;> simp [hx, hy, show bf16.bits = 16 from rfl] at h <;> rcases hu with rfl | rfl <;> simp [hx, hy]
  all_goals first
    | exact h.2.1
    | exact h.2.2
    | (have := bd _ _ hx; have := bd _ _ hy; unfold bits; omega)

end Lachesis.MegaMhc
