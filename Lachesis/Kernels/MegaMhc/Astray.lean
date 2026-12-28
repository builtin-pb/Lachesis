import Kernels.MegaMhc.Engine
import Proofs.Kit.Flow.Arith
import Proofs.Kit.Warp.Uniform

/-! # What holds of a thread's addresses wherever it goes

A line that fails leaves any number in what it writes, and its thread goes on: it may take any branch from there on. A thread's shared addresses are made of its loops' few bits and its lane all the same. A table says of registers over ranges of lines what they hold there: a number between two bounds, or a multiple of a small register's number with something added, modulo 2^32. `okLine` checks a line's successors against it (`Inv.next`), and `Inv` holds of a thread wherever it is. -/

namespace Lachesis.MegaMhc
open Front Flow

/-- What a register holds: some number; `c` to `c + X`; or, of the number `y ≤ b` of the register `v`, `m * y + c` to `m * y + c + X` modulo 2^32. -/
inductive Form
  | any
  | num (c X : Nat)
  | lin (v b m c X : Nat)

structure Held where
  r : Nat
  lo : Nat
  hi : Nat
  f : Form

namespace Form
variable {R : Nat → Option Nat} {n a b : Nat}

def Of (R : Nat → Option Nat) (n : Nat) : Form → Prop
  | any => True
  | num c X => c ≤ n ∧ n ≤ c + X
  | lin v b m c X => ∃ y ≤ b, ∃ x ≤ X, R v = some y ∧ n = (m * y + c + x) % 2 ^ 32

/-- A number modulo 2^32: `lin`, of no register where `m = 0`. -/
structure Poly where
  v : Nat
  b : Nat
  m : Nat
  c : Nat
  X : Nat

def Poly.Of (R : Nat → Option Nat) (n : Nat) (p : Poly) : Prop := ∃ y ≤ p.b, ∃ x ≤ p.X, (p.m ≠ 0 → R p.v = some y) ∧ n % 2 ^ 32 = (p.m * y + p.c + x) % 2 ^ 32

def poly : Form → Option Poly
  | any => none
  | num c X => some ⟨0, 0, 0, c, X⟩
  | lin v b m c X => some ⟨v, b, m, c, X⟩

theorem poly_ok {f : Form} {p : Poly} (h : f.poly = some p) (hn : f.Of R n) : p.Of R n := by
  cases f <;> cases h
  · obtain ⟨h1, h2⟩ := hn
    exact ⟨0, le_rfl, n - _, Nat.sub_le_iff_le_add'.2 h2, fun h => (h rfl).elim, by simp only [Nat.zero_mul, Nat.zero_add]; rw [Nat.add_sub_cancel' h1]⟩
  · obtain ⟨y, h1, x, h2, h3, rfl⟩ := hn
    exact ⟨y, h1, x, h2, fun _ => h3, Nat.mod_mod _ _⟩

/-- The greatest number modulo 2^32, if none wraps by what is added. -/
def Poly.max (p : Poly) : Option Nat :=
  (List.range (p.b + 1)).foldr (fun y o => o.bind fun B => let t := (p.m * y + p.c) % 2 ^ 32 + p.X; bif Nat.blt t (2 ^ 32) then some (Nat.max B t) else none) (some 0)

theorem Poly.max_ok {p : Poly} {B : Nat} (h : p.max = some B) (hn : p.Of R n) : n % 2 ^ 32 ≤ B ∧ B < 2 ^ 32 := by
  obtain ⟨y, h1, x, h2, -, h3⟩ := hn
  have key : ∀ (l : List Nat) (B : Nat), l.foldr (fun y o => o.bind fun B => let t := (p.m * y + p.c) % 2 ^ 32 + p.X; bif Nat.blt t (2 ^ 32) then some (Nat.max B t) else none) (some 0) = some B →
      B < 2 ^ 32 ∧ ∀ y ∈ l, (p.m * y + p.c) % 2 ^ 32 + p.X ≤ B := by
    intro l
    induction l with
    | nil => intro B h; cases h; exact ⟨by decide, by simp⟩
    | cons z l ih =>
      intro B h
      rw [List.foldr_cons, Option.bind_eq_some_iff] at h
      obtain ⟨B', h4, h5⟩ := h
      obtain ⟨h6, h7⟩ := ih B' h4
      dsimp only at h5
      rw [Bool.cond_eq_ite] at h5
      split at h5
      · rename_i h8; rw [Nat.blt_eq] at h8; cases h5
        refine ⟨Nat.max_lt.2 ⟨h6, h8⟩, fun w hw => ?_⟩
        rcases List.mem_cons.1 hw with rfl | hw
        · exact Nat.le_max_right _ _
        · exact (h7 w hw).trans (Nat.le_max_left _ _)
      · cases h5
  obtain ⟨h4, h5⟩ := key _ _ h
  have h6 := h5 y (List.mem_range.2 (Nat.lt_succ_of_le h1))
  refine ⟨?_, h4⟩
  rw [h3, Nat.add_mod, Nat.mod_eq_of_lt (show x < 2 ^ 32 by omega), Nat.mod_eq_of_lt (by omega)]
  omega

def Poly.add (p q : Poly) : Option Poly :=
  bif Nat.beq p.m 0 then some ⟨q.v, q.b, q.m, p.c + q.c, p.X + q.X⟩
  else bif Nat.beq q.m 0 then some ⟨p.v, p.b, p.m, p.c + q.c, p.X + q.X⟩
  else bif Nat.beq p.v q.v then some ⟨p.v, p.b, p.m + q.m, p.c + q.c, p.X + q.X⟩
  else p.max.map fun B => ⟨q.v, q.b, q.m, q.c, B + q.X⟩

theorem Poly.add_ok {p q s : Poly} (h : p.add q = some s) (ha : p.Of R a) (hb : q.Of R b) : s.Of R (a + b) := by
  unfold Poly.add at h
  rw [Bool.cond_eq_ite, Bool.cond_eq_ite, Bool.cond_eq_ite] at h
  split at h
  · rename_i h1; rw [Nat.beq_eq] at h1; cases h
    obtain ⟨y, -, x, h2, -, h3⟩ := ha; obtain ⟨y', h4, x', h5, h6, h7⟩ := hb
    refine ⟨y', h4, x + x', Nat.add_le_add h2 h5, h6, ?_⟩
    rw [h1] at h3; dsimp only
    rw [Nat.add_mod, h3, h7, ← Nat.add_mod]; congr 1; ring
  split at h
  · rename_i h1; rw [Nat.beq_eq] at h1; cases h
    obtain ⟨y, h2', x, h2, h2'', h3⟩ := ha; obtain ⟨y', -, x', h5, -, h7⟩ := hb
    refine ⟨y, h2', x + x', Nat.add_le_add h2 h5, h2'', ?_⟩
    rw [h1] at h7; dsimp only
    rw [Nat.add_mod, h3, h7, ← Nat.add_mod]; congr 1; ring
  split at h
  · rename_i h0 h1 h2; rw [Nat.beq_eq] at h0 h1 h2; cases h
    obtain ⟨y, h2', x, h3, h4, h5⟩ := ha; obtain ⟨y', -, x', h6, h7, h8⟩ := hb
    have e : y' = y := by have := h7 h1; rw [← h2, h4 h0] at this; exact (Option.some.inj this).symm
    subst e
    refine ⟨y', h2', x + x', Nat.add_le_add h3 h6, fun _ => h4 h0, ?_⟩
    dsimp only
    rw [Nat.add_mod, h5, h8, ← Nat.add_mod]; congr 1; ring
  · rw [Option.map_eq_some_iff] at h
    obtain ⟨B, h1, rfl⟩ := h
    obtain ⟨h2, -⟩ := Poly.max_ok h1 ha
    obtain ⟨y', h4, x', h5, h6, h7⟩ := hb
    refine ⟨y', h4, a % 2 ^ 32 + x', Nat.add_le_add h2 h5, h6, ?_⟩
    dsimp only
    rw [Nat.add_mod, h7, Nat.add_mod_mod, Nat.add_comm, show q.m * y' + q.c + (a % 2 ^ 32 + x') = q.m * y' + q.c + x' + a % 2 ^ 32 by ring]

def Poly.mul (p : Poly) (k : Nat) : Poly := ⟨p.v, p.b, p.m * k, p.c * k, p.X * k⟩

theorem Poly.mul_ok {p : Poly} (h : p.Of R a) (k : Nat) : (p.mul k).Of R (a * k) := by
  obtain ⟨y, h1, x, h2, h3, h4⟩ := h
  refine ⟨y, h1, x * k, Nat.mul_le_mul_right _ h2, fun h => h3 fun h0 => h (by simp [Poly.mul, h0]), ?_⟩
  dsimp only [Poly.mul]
  rw [Nat.mul_mod, h4, ← Nat.mul_mod]; congr 1; ring

theorem Poly.reduce {p : Poly} (h : p.Of R n) : p.Of R (n % 2 ^ 32) := by
  obtain ⟨y, h1, x, h2, h3, h4⟩ := h
  exact ⟨y, h1, x, h2, h3, by rw [Nat.mod_mod]; exact h4⟩

/-- What a result of 32 bits is. -/
def Poly.form (p : Poly) : Form :=
  let m := p.m % 2 ^ 32
  let c := p.c % 2 ^ 32
  bif Nat.beq m 0 then (bif Nat.blt (c + p.X) (2 ^ 32) then num c p.X else any) else lin p.v p.b m c p.X

theorem Poly.form_ok {p : Poly} (h : p.Of R n) (hn : n < 2 ^ 32) : p.form.Of R n := by
  obtain ⟨y, h1, x, h2, h3, h4⟩ := h
  rw [Nat.mod_eq_of_lt hn] at h4
  unfold Poly.form; dsimp only
  rw [Bool.cond_eq_ite, Bool.cond_eq_ite]
  split
  · rename_i h5; rw [Nat.beq_eq] at h5
    split
    · rename_i h6; rw [Nat.blt_eq] at h6
      have : n = p.c % 2 ^ 32 + x := by
        rw [h4, Nat.add_assoc, Nat.add_mod, Nat.mul_mod, h5, Nat.zero_mul, Nat.zero_mod, Nat.zero_add, Nat.mod_mod, Nat.add_mod, Nat.mod_eq_of_lt (show x < 2 ^ 32 by omega), Nat.mod_eq_of_lt (by omega)]
      exact ⟨by omega, by omega⟩
    · trivial
  · rename_i h5; rw [Nat.beq_eq] at h5
    refine ⟨y, h1, x, h2, h3 (fun h => h5 (by rw [h]; rfl)), h4.trans ?_⟩
    exact ((((Nat.mod_modEq _ _).symm.mul_right y).add (Nat.mod_modEq _ _).symm).add_right x)

/-- A greatest number of a form modulo 2^32. -/
def top (f : Form) : Option Nat := f.poly.bind Poly.max
theorem top_ok {f : Form} {B : Nat} (h : f.top = some B) (hn : f.Of R n) : n % 2 ^ 32 ≤ B ∧ B < 2 ^ 32 := by
  obtain ⟨p, h1, h2⟩ := Option.bind_eq_some_iff.1 h
  exact Poly.max_ok h2 (poly_ok h1 hn)

/-- `f` says as much as `g`. -/
def le : Form → Form → Bool
  | _, any => true
  | num c X, num c' X' => Nat.ble c' c && Nat.ble (c + X) (c' + X')
  | lin v b m c X, num 0 X' => match Poly.max ⟨v, b, m, c, X⟩ with | some B => Nat.ble B X' | none => false
  | lin v b m c X, lin v' b' m' c' X' => Nat.beq v v' && Nat.ble b b' && Nat.beq m m' && Nat.beq c c' && Nat.ble X X'
  | _, _ => false

theorem le_ok {f g : Form} (h : f.le g = true) (hn : f.Of R n) : g.Of R n := by
  unfold le at h
  split at h
  · trivial
  · rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at h; exact ⟨h.1.trans hn.1, hn.2.trans h.2⟩
  · split at h
    · rename_i B hB; rw [Nat.ble_eq] at h
      have h1 := (Poly.max_ok hB (poly_ok rfl hn)).1
      obtain ⟨y, -, x, -, -, rfl⟩ := hn
      rw [Nat.mod_mod] at h1
      exact ⟨Nat.zero_le _, by omega⟩
    · cases h
  · simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at h
    obtain ⟨⟨⟨⟨rfl, h1⟩, rfl⟩, rfl⟩, h2⟩ := h
    obtain ⟨y, h3, x, h4, h5⟩ := hn
    exact ⟨y, h3.trans h1, x, h4.trans h2, h5⟩
  · cases h

/-- A small register's number is one time itself. -/
def self (r : Nat) : Form → Form
  | num 0 X => bif Nat.blt X 64 then lin r X 1 0 0 else num 0 X
  | f => f
theorem self_ok {f : Form} {r : Nat} (hr : R r = some n) (hn : f.Of R n) : (f.self r).Of R n := by
  unfold self; split
  · rw [Bool.cond_eq_ite]; split
    · rename_i h; rw [Nat.blt_eq] at h
      have h1 := hn.2
      exact ⟨n, by omega, 0, le_rfl, hr, by rw [Nat.mod_eq_of_lt] <;> omega⟩
    · exact hn
  · exact hn

def fixed : Form → Option Nat
  | num c 0 => some c
  | _ => none
theorem fixed_ok {f : Form} {c : Nat} (h : f.fixed = some c) (hn : f.Of R n) : n = c := by
  unfold fixed at h; split at h
  · cases h; exact Nat.le_antisymm hn.2 hn.1
  · cases h

/-- What `op` gives of numbers of these forms. -/
def comp (op : AluOp) (fs : List Form) : Form :=
  match op, fs with
  | .mov, [a] => a
  | .add 32, [a, b] => ((a.poly.bind fun p => b.poly.bind p.add).map Poly.form).getD (sure op fs)
  | .shl 32, [a, .num k 0] => bif Nat.blt k 32 then (a.poly.map fun p => (p.mul (2 ^ k)).form).getD any else any
  | .madLo 32, [a, .num k 0, b] => ((a.poly.bind fun p => b.poly.bind (p.mul k).add).map Poly.form).getD any
  | .and 32, [_, .num k 0] => bif Nat.blt k (2 ^ 32) then num 0 k else any
  | .shr 32 false, [a, .num k 0] => bif Nat.blt k 32 then (a.top.map fun B => num 0 (B / 2 ^ k)).getD any else any
  | .or 32, [a, b] | .xor 32, [a, b] => ((a.top.bind fun A => b.top.map fun B => num 0 (2 ^ ((Nat.max A B).log2 + 1) - 1))).getD any
  | _, _ => sure op fs
where sure (op : AluOp) (fs : List Form) : Form := bif detOp op then ((fs.mapM fixed).map fun ns => num (op.apply ns) 0).getD any else any

theorem sure_ok {op : AluOp} {fs : List Form} {ns : List Nat} (h : List.Forall₂ (fun f n => Of R n f) fs ns) (hg : op.gives ns n) : (comp.sure op fs).Of R n := by
  unfold comp.sure
  rw [Bool.cond_eq_ite]; split
  · rename_i hd
    cases hm : fs.mapM fixed with
    | none => trivial
    | some ms =>
      have : ns = ms := by
        clear hg
        induction h generalizing ms with
        | nil => cases hm; rfl
        | cons h1 _ ih =>
          simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hm
          obtain ⟨c, h2, cs, h3, rfl⟩ := hm
          rw [fixed_ok h2 h1, ih _ h3]
      subst this
      rw [gives_det hd hg]; exact ⟨le_rfl, le_rfl⟩
  · trivial

theorem comp_ok {op : AluOp} {fs : List Form} {ns : List Nat} (h : List.Forall₂ (fun f n => Of R n f) fs ns) (hg : op.gives ns n) : (comp op fs).Of R n := by
  unfold comp; split
  · obtain ⟨_, _, h1, h2, rfl⟩ := List.forall₂_cons_left_iff.1 h; cases h2
    rw [gives_det (by rfl) hg, Flow.a_mov]; exact h1
  · rename_i a b
    obtain ⟨x, _, h1, h2, rfl⟩ := List.forall₂_cons_left_iff.1 h; obtain ⟨y, _, h3, h4, rfl⟩ := List.forall₂_cons_left_iff.1 h2; cases h4
    cases hp : (a.poly.bind fun p => b.poly.bind p.add) with
    | none => exact sure_ok h hg
    | some s =>
      obtain ⟨p, h5, h6⟩ := Option.bind_eq_some_iff.1 hp; obtain ⟨q, h7, h8⟩ := Option.bind_eq_some_iff.1 h6
      rw [gives_det (by rfl) hg, Flow.a_add]
      exact Poly.form_ok (Poly.reduce (Poly.add_ok h8 (poly_ok h5 h1) (poly_ok h7 h3))) (Nat.mod_lt _ (by decide))
  · rename_i a k
    obtain ⟨x, _, h1, h2, rfl⟩ := List.forall₂_cons_left_iff.1 h; obtain ⟨y, _, h3, h4, rfl⟩ := List.forall₂_cons_left_iff.1 h2; cases h4
    obtain rfl : y = k := fixed_ok (f := .num k 0) rfl h3
    rw [Bool.cond_eq_ite]; split
    · rename_i hk; rw [Nat.blt_eq] at hk
      cases hp : a.poly with
      | none => trivial
      | some p =>
        rw [gives_det (by rfl) hg, Flow.a_shl (P := 2 ^ y) (by rw [Nat.mod_eq_of_lt (by omega)]; congr 1; exact Nat.min_eq_left hk.le)]
        exact Poly.form_ok (Poly.reduce (Poly.mul_ok (poly_ok hp h1) _)) (Nat.mod_lt _ (by decide))
    · trivial
  · rename_i a k b
    obtain ⟨x, _, h1, h2, rfl⟩ := List.forall₂_cons_left_iff.1 h; obtain ⟨y, _, h3, h4, rfl⟩ := List.forall₂_cons_left_iff.1 h2; obtain ⟨z, _, h5, h6, rfl⟩ := List.forall₂_cons_left_iff.1 h4; cases h6
    obtain rfl : y = k := fixed_ok (f := .num k 0) rfl h3
    cases hp : (a.poly.bind fun p => b.poly.bind (p.mul y).add) with
    | none => trivial
    | some s =>
      obtain ⟨p, h5', h6⟩ := Option.bind_eq_some_iff.1 hp; obtain ⟨q, h7, h8⟩ := Option.bind_eq_some_iff.1 h6
      rw [gives_det (by rfl) hg, Flow.a_mad]
      exact Poly.form_ok (Poly.reduce (Poly.add_ok h8 (Poly.mul_ok (poly_ok h5' h1) _) (poly_ok h7 h5))) (Nat.mod_lt _ (by decide))
  · rename_i a k
    obtain ⟨x, _, h1, h2, rfl⟩ := List.forall₂_cons_left_iff.1 h; obtain ⟨y, _, h3, h4, rfl⟩ := List.forall₂_cons_left_iff.1 h2; cases h4
    obtain rfl : y = k := fixed_ok (f := .num k 0) rfl h3
    rw [Bool.cond_eq_ite]; split
    · rename_i hk; rw [Nat.blt_eq] at hk
      rw [gives_det (by rfl) hg, Flow.a_and (Nat.and_le_right.trans_lt hk)]
      exact ⟨Nat.zero_le _, by rw [Nat.zero_add]; exact Nat.and_le_right⟩
    · trivial
  · rename_i a k
    obtain ⟨x, _, h1, h2, rfl⟩ := List.forall₂_cons_left_iff.1 h; obtain ⟨y, _, h3, h4, rfl⟩ := List.forall₂_cons_left_iff.1 h2; cases h4
    obtain rfl : y = k := fixed_ok (f := .num k 0) rfl h3
    rw [Bool.cond_eq_ite]; split
    · rename_i hk; rw [Nat.blt_eq] at hk
      cases hp : a.top with
      | none => trivial
      | some B =>
        rw [gives_det (by rfl) hg, Flow.a_shr_div (P := 2 ^ y) (by rw [Nat.mod_eq_of_lt (by omega)]; congr 1; exact Nat.min_eq_left hk.le)]
        exact ⟨Nat.zero_le _, by rw [Nat.zero_add]; exact Nat.div_le_div_right (top_ok hp h1).1⟩
    · trivial
  iterate 2
    · rename_i a b
      obtain ⟨x, _, h1, h2, rfl⟩ := List.forall₂_cons_left_iff.1 h; obtain ⟨y, _, h3, h4, rfl⟩ := List.forall₂_cons_left_iff.1 h2; cases h4
      cases hp : (a.top.bind fun A => b.top.map fun B => num 0 (2 ^ ((Nat.max A B).log2 + 1) - 1)) with
      | none => trivial
      | some s =>
        obtain ⟨A, h5, h6⟩ := Option.bind_eq_some_iff.1 hp; obtain ⟨B, h7, rfl⟩ := Option.map_eq_some_iff.1 h6
        have hA : x % 2 ^ 32 < 2 ^ ((Nat.max A B).log2 + 1) := ((top_ok h5 h1).1.trans (Nat.le_max_left _ _)).trans_lt (Nat.lt_log2_self)
        have hB : y % 2 ^ 32 < 2 ^ ((Nat.max A B).log2 + 1) := ((top_ok h7 h3).1.trans (Nat.le_max_right _ _)).trans_lt (Nat.lt_log2_self)
        rw [gives_det (by rfl) hg]
        refine ⟨Nat.zero_le _, ?_⟩
        rw [Nat.zero_add]
        refine Nat.le_sub_one_of_lt ?_
        first
          | (rw [show AluOp.apply (.or 32) [x, y] = (x ||| y) % 2 ^ 32 from rfl, Nat.or_mod_two_pow]; exact Nat.or_lt_two_pow hA hB)
          | (rw [show AluOp.apply (.xor 32) [x, y] = (x ^^^ y) % 2 ^ 32 from rfl, Nat.xor_mod_two_pow]; exact Nat.xor_lt_two_pow hA hB)
  · exact sure_ok h hg
end Form

variable {L : Type} {e : Env Nat L} {s s' : State} {r : StepOut L} {g : Guard Nat} {i : Instr Nat}

/-- **Whatever comes of a line**, its thread goes on to a line after it, or to the code's end, and only what the line writes changes. -/
theorem went (hc : e.code[s.pc]? = some (g, i)) (hf : formed i = true) (hn : Next e s r s') : (s'.pc ∈ Warp.succs s.pc g i ∨ s'.pc = e.code.length) ∧ ∀ x ∉ i.dsts, s'.regs x = s.regs x := by
  have on : ∀ {b : State}, plain i = true → b.pc = s.pc + 1 → b.pc ∈ Warp.succs s.pc g i := fun {b} hp h => by
    rw [h]; cases i <;> first | cases hp; done | (simp [Warp.succs]; done) | (exfalso; simp [formed] at hf; done)
  have key : ∀ {a b : State} {q : StepOut L}, a.pc = s.pc → Valid e a q b → (b.pc ∈ Warp.succs s.pc g i ∨ b.pc = e.code.length) ∧ ∀ x ∉ i.dsts, b.regs x = a.regs x := by
    intro a b q ha hv
    unfold Valid at hv; rw [ha, hc] at hv
    obtain ⟨told, pick, hst⟩ := hv
    simp only [step, Option.bind_eq_bind, Option.bind_eq_some_iff] at hst
    obtain ⟨g0, hg0, hst⟩ := hst
    cases g0 with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hst
      obtain ⟨-, rfl⟩ := hst
      refine ⟨.inl ?_, fun _ _ => rfl⟩
      cases g with
      | none => cases hg0
      | some _ => rw [show a.adv.pc = s.pc + 1 by rw [← ha]; rfl]; cases i <;> simp [Warp.succs]
    | true =>
      have ht : Took e a i q b := ⟨told, pick, by simpa using hst⟩
      by_cases hp : plain i = true
      · obtain ⟨h1, h2⟩ := took_frame hf hp ht
        exact ⟨h1.imp_left fun h => on hp (h.trans (by rw [ha])), h2⟩
      · obtain ⟨told, pick, ht⟩ := ht
        cases i <;> simp [plain] at hp
        · cases ht; exact ⟨.inl (by cases g <;> simp [Warp.succs]), fun _ _ => rfl⟩
        · cases ht; exact ⟨.inr rfl, fun _ _ => rfl⟩
        · cases ht
  rcases hn with hv | hv
  · exact key rfl hv
  · have hno := hv.noStep.2
    cases hv with
    | @error g' i' left line stuck =>
      cases hc.symm.trans line
      refine ⟨?_, fun x hx => by simp [TState.past, hx]⟩
      by_cases hp : plain i = true
      · by_cases hh : i.holds = true
        · right; simp [TState.past, hh]
        · left; exact on hp (by simp [TState.past, hh])
      · cases i <;> simp [plain] at hp
        · cases g with
          | none => exact (hno _ _ ((show Can e s (.bra _) from ⟨⟨fun _ => .num 0, fun _ _ => .num 0, fun _ => none⟩, .all, _, _, rfl⟩).valid hc rfl).choose_spec.choose_spec).elim
          | some _ => left; simp [TState.past, Warp.succs, Instr.holds]
        · cases g with
          | none => exact (hno _ _ ((show Can e s .exit from ⟨⟨fun _ => .num 0, fun _ _ => .num 0, fun _ => none⟩, .all, _, _, rfl⟩).valid hc rfl).choose_spec.choose_spec).elim
          | some _ => left; simp [TState.past, Warp.succs, Instr.holds]
        · right; simp [TState.past, Instr.holds]
    | @unset g' i' r b full regs line stuck fill does left =>
      cases hc.symm.trans line
      exact ⟨(key (a := { s with regs := full }) rfl does).1, left⟩

/-! ## The check -/

def look (A : List Held) (x : Nat) : Option Form := (A.find? fun w => Nat.beq w.r x).map (·.f)
def srcForm (A : List Held) : Src Nat → Option Form
  | .reg x => (look A x).map (Form.self x)
  | .imm n | .shared n => some (.num n 0)
  | .disp x 32 (.ofNat j) => (look A x).bind fun f => (f.self x).poly.map fun p => Form.Poly.form ⟨p.v, p.b, p.m, p.c + j, p.X⟩
  | _ => none

def Form.apart : Form → List Nat → Bool
  | .lin v .., ds => !ds.contains v
  | _, _ => true

/-- The line's successors' rows follow from its own. -/
def rowOk (A : List Held) (g : Guard Nat) (i : Instr Nat) (w : Held) : Bool :=
  w.f.apart i.dsts && bif i.dsts.contains w.r then g.isNone && plain i && ((i.srcs.mapM (srcForm A)).elim false fun fs =>
      match i with
      | .alu op _ _ => (Form.comp op fs).le w.f
      | _ => Form.any.le w.f)
    else (look A w.r).elim false fun f => f.le w.f

/-- The rows hold. -/
def Holds (A : List Held) (R : Nat → Option Nat) : Prop := ∀ w ∈ A, ∃ n, R w.r = some n ∧ w.f.Of R n

theorem look_ok {A : List Held} {R : Nat → Option Nat} (h : Holds A R) {x : Nat} {f : Form} (hl : look A x = some f) : ∃ n, R x = some n ∧ f.Of R n := by
  obtain ⟨w, h1, rfl⟩ := Option.map_eq_some_iff.1 hl
  have h2 := List.find?_some h1; rw [Nat.beq_eq] at h2
  exact h2 ▸ h w (List.mem_of_find?_eq_some h1)

theorem src_ok (hw : e.window = 0) {A : List Held} (h : Holds A s.regs) {x : Src Nat} {f : Form} (hf : srcForm A x = some f) : ∃ n, s.val e x = some n ∧ f.Of s.regs n := by
  unfold srcForm at hf
  split at hf
  · obtain ⟨f', h5, rfl⟩ := Option.map_eq_some_iff.1 hf
    obtain ⟨n, h6, h7⟩ := look_ok h h5
    exact ⟨n, h6, Form.self_ok h6 h7⟩
  · cases hf; exact ⟨_, rfl, le_rfl, le_rfl⟩
  · cases hf; exact ⟨_, by simp [TState.val, hw], le_rfl, le_rfl⟩
  · rename_i x j
    obtain ⟨f', h5, h8⟩ := Option.bind_eq_some_iff.1 hf
    obtain ⟨p, h9, rfl⟩ := Option.map_eq_some_iff.1 h8
    obtain ⟨n, h6, h7⟩ := look_ok h h5
    obtain ⟨y, k1, z, k2, k3, k4⟩ := Form.poly_ok h9 (Form.self_ok h6 h7)
    refine ⟨(n + j) % 2 ^ 32, by simp only [TState.val, h6, Option.map_some, ofInt, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq]; norm_cast, Form.Poly.form_ok ⟨y, k1, z, k2, k3, ?_⟩ (Nat.mod_lt _ (by decide))⟩
    dsimp only
    rw [Nat.mod_mod, Nat.add_mod, k4, ← Nat.add_mod]; congr 1; ring
  · cases hf

theorem srcs_ok (hw : e.window = 0) {A : List Held} (h : Holds A s.regs) : ∀ {xs : List (Src Nat)} {fs : List Form}, xs.mapM (srcForm A) = some fs → ∃ ns, xs.mapM (s.val e) = some ns ∧ List.Forall₂ (fun f n => Form.Of s.regs n f) fs ns
  | [], fs, hf => by cases hf; exact ⟨[], rfl, .nil⟩
  | x :: xs, fs, hf => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hf
    obtain ⟨f, h1, fs', h2, rfl⟩ := hf
    obtain ⟨ns, h3, h4⟩ := srcs_ok hw h h2
    obtain ⟨n, h5, h6⟩ := src_ok hw h h1
    exact ⟨n :: ns, by simp [h5, h3], .cons h6 h4⟩

theorem Form.Of.keep {R R' : Nat → Option Nat} {f : Form} {n : Nat} {ds : List Nat} (h : f.Of R n) (hd : f.apart ds = true) (hr : ∀ x ∉ ds, R' x = R x) : f.Of R' n := by
  cases f with
  | lin v b m c X =>
    obtain ⟨y, h1, x, h2, h3, h4⟩ := h
    exact ⟨y, h1, x, h2, by rw [hr v (by simpa [Form.apart] using hd)]; exact h3, h4⟩
  | _ => exact h

/-- **A row that `rowOk` admits holds after the line**, whatever came of it. -/
theorem row_ok (hw : e.window = 0) (hc : e.code[s.pc]? = some (g, i)) (hf : lineOk (g, i) = true) {A : List Held} (h : Holds A s.regs) (hn : Next e s r s') {w : Held} (ho : rowOk A g i w = true) :
    ∃ n, s'.regs w.r = some n ∧ w.f.Of s'.regs n := by
  have hf' : formed i = true := by simp only [lineOk, Bool.and_eq_true] at hf; exact hf.1.1.1
  have hk := (went hc hf' hn).2
  unfold rowOk at ho
  rw [Bool.and_eq_true, Bool.cond_eq_ite] at ho
  obtain ⟨ha, ho⟩ := ho
  split at ho
  · rename_i hd
    rw [List.contains_iff_mem] at hd
    rw [Bool.and_eq_true, Bool.and_eq_true, Option.isNone_iff_eq_none] at ho
    obtain ⟨⟨rfl, hp⟩, ho⟩ := ho
    cases hm : i.srcs.mapM (srcForm A) with
    | none => rw [hm] at ho; cases ho
    | some fs =>
      rw [hm] at ho
      obtain ⟨ns, h1, h2⟩ := srcs_ok hw h hm
      by_cases hal : ∃ op d xs, i = .alu op d xs
      · obtain ⟨op, d, xs, rfl⟩ := hal
        obtain ⟨-, y, h3, rfl⟩ := alu_took h1 (next_took hc rfl hn (alu_can hf' h1))
        obtain rfl : w.r = d := by simpa [Instr.dsts] using hd
        refine ⟨y, by simp [TState.set, TState.adv], ?_⟩
        exact ((Form.le_ok ho (Form.comp_ok h2 h3)).keep ha hk)
      · have h3 := (effect hw hc hf hp (ms := []) rfl h1 hn).2.2.1 rfl _ hd
        obtain ⟨n, h4⟩ := Option.isSome_iff_exists.1 h3
        refine ⟨n, h4, ?_⟩
        have h5 : Form.any.le w.f = true := by
          cases i <;> first | exact ho | exact (hal ⟨_, _, _, rfl⟩).elim
        exact Form.le_ok (f := .any) h5 trivial
  · rename_i hd
    rw [List.contains_iff_mem] at hd
    cases hl : look A w.r with
    | none => rw [hl] at ho; cases ho
    | some f =>
      rw [hl] at ho
      obtain ⟨n, h1, h2⟩ := look_ok h hl
      exact ⟨n, by rw [hk _ hd]; exact h1, (Form.le_ok ho h2).keep ha hk⟩
end Lachesis.MegaMhc
