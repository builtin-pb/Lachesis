import Tools.Decode.Names
/-!
# A body's code, statement by statement

`codeOf` indexes arrays, searches the labels at every statement and looks labels up by name. Here one walk over the body's
statements (`run`) gives the same lines, its state three numbers, so the kernel can run it piece by piece (`Walks`). What
`codeOf` searches for, the walk asks (`Asks`): a label's statement, found by the name's number (`look`); the sets of the
labelled statements and of those a branch goes back to, the only ones that can head a loop, as numbers (`mask`); and a labelled
statement's first line, proposed, and checked when the walk comes there. The lines are the leaves of a search tree (`Tr`).
-/
namespace Lachesis.Assembly
open Lean Meta Elab Front Shape

abbrev GI := Guard Reg × Instr Reg

/-! ## The labels -/

theorem eraseDups_of_nodup {xs : List String} (h : xs.Nodup) : xs.eraseDups = xs :=
  List.eraseDups_sublist.eq_of_length_le (h.subperm fun _ m => List.mem_eraseDups.mpr m).length_le

/-- A label's statement: `ix` finds its place from its number, `K` and `S` give the number and the statement at a place. -/
def look (ix K S : Nat → Nat) (n : Nat) (l : String) : Option Nat :=
  let i := ix (bytesKey l)
  bif Nat.blt i n && Nat.beq (K i) (bytesKey l) then some (S i) else none

/-- The set of the numbers `xs`, a number. -/
def mask (xs : List Nat) : Nat := xs.foldr (fun q m => m ||| 1 <<< q) 0

/-- `Nat.testBit`, in few steps of the kernel. -/
def bit (m q : Nat) : Bool := Nat.beq (Nat.mod (Nat.shiftRight m q) 2) 1

theorem bit_eq {m q} : bit m q = m.testBit q := by
  rw [Nat.testBit_eq_decide_div_mod_eq, ← Nat.shiftRight_eq_div_pow]
  exact Bool.eq_iff_iff.mpr ((iff_of_eq Nat.beq_eq).trans decide_eq_true_iff.symm)

theorem bit_mask {xs : List Nat} {q} : bit (mask xs) q = xs.any (· == q) := by
  rw [bit_eq]
  induction xs with
  | nil => simp [mask]
  | cons x xs ih =>
    rw [mask, List.foldr_cons, ← mask, Nat.testBit_or, ih, List.any_cons, Bool.or_comm, Nat.one_shiftLeft, Nat.testBit_two_pow]
    exact congrArg (· || _) (Bool.eq_iff_iff.mpr (by simp))

section
variable {labels : List (String × Nat)} {more : List String} {ix K S : Nat → Nat} {n cnt : Nat}
  (hK : (labels.map (·.1) ++ more).map bytesKey = (List.range cnt).map K)
  (hix : (List.range cnt).map (fun i => ix (K i)) = List.range cnt) (hS : labels.map (·.2) = (List.range n).map S)
include hK hix

theorem names_nodup : (labels.map (·.1) ++ more).Nodup :=
  List.Nodup.of_map (fun s => ix (bytesKey s)) <| by
    have := congrArg (List.map ix) hK
    rw [List.map_map, List.map_map] at this
    exact (this.trans hix) ▸ List.nodup_range

include hS in
theorem look_ok : (labels.lookup ·) = look ix K S n := by
  have nd := (List.nodup_append.mp (names_nodup hK hix)).1
  have hn : labels.length = n := by simpa using congrArg List.length hS
  have hc : n ≤ cnt := by have := congrArg List.length hK; simp at this; omega
  have key : ∀ i (h : i < labels.length), bytesKey labels[i].1 = K i ∧ labels[i].2 = S i ∧ ix (K i) = i := fun i h => by
    have a := congrArg (·[i]?) hK
    have b := congrArg (·[i]?) hS
    have c := congrArg (·[i]?) hix
    simp [List.getElem?_append_left, h, List.getElem?_range (show i < cnt by omega), List.getElem?_range (show i < n by omega)] at a b c
    exact ⟨a, b, c⟩
  funext l
  unfold look
  dsimp only
  cases c : (Nat.blt (ix (bytesKey l)) n && Nat.beq (K (ix (bytesKey l))) (bytesKey l))
  · refine List.lookup_eq_none_iff.mpr fun p hp => ?_
    obtain ⟨i, h, rfl⟩ := List.getElem_of_mem hp
    obtain ⟨a, -, b⟩ := key i h
    refine bne_iff_ne.mpr ?_
    rintro rfl
    simp [a, b, show Nat.blt i n = true by simpa using hn ▸ h] at c
  · simp only [Bool.and_eq_true, Nat.blt_eq] at c
    obtain ⟨a, b, -⟩ := key _ (hn ▸ c.1)
    refine lookup_of_mem nd (List.mem_iff_getElem.mpr ⟨_, hn ▸ c.1, Prod.ext (bytesKey_inj (a.trans (Nat.eq_of_beq_eq_true c.2))) b⟩)
end

/-! ## The walk -/

/-- `loopAt` with its reading of the statements as a parameter. -/
def loopG : (get : Nat → Option Stm) → (size : Nat) → (lbl : String → Option Nat) → (labelled : Nat → Bool) → Nat →
    Option (List (Instr Reg) × Nat) := by_elab
  let .defnInfo d ← getConstInfo ``loopAt | throwError "loopAt"
  lambdaBoundedTelescope d.value 4 fun xs b => do
    withLocalDeclD `get (← mkArrow (mkConst ``Nat) (← Term.elabType (← `(Option Stm)))) fun get => withLocalDeclD `size (mkConst ``Nat) fun size =>
      mkLambdaFVars #[get, size, xs[1]!, xs[2]!, xs[3]!] <| b.replace fun e =>
        if e.isAppOf ``Array.size && e.appArg! == xs[0]! then some size
        else if e.isAppOfArity ``getElem? 7 && e.appFn!.appArg! == xs[0]! then some (mkApp get e.appArg!) else none

theorem loopAt_eq (code lbl labelled s) : loopAt code lbl labelled s = loopG (code[·]?) code.size lbl labelled s := rfl

/-- No loop is headed where no later branch goes. -/
theorem loopG_none {get size lbl labelled s} (h : ∀ q g l, s < q → get q = some (g, .bra l) → lbl l ≠ some s) :
    loopG get size lbl labelled s = none := by
  unfold loopG
  extract_lets at? lines? run ls pre pp post pb back
  have : back = none := by
    have lt : s < pb := by omega
    have get' : ∀ q g l, s < q → at? q = some (g, .bra l) → (lbl l == some s) = false := fun q g l lt e => by
      simp only [at?] at e
      split at e
      · cases e
      · simpa using h q g l lt e
    simp only [back]
    split
    · rename_i e
      rw [get' _ _ _ lt e]
      simp only [Bool.false_eq_true, ite_false]
      split
      · rename_i e'
        rw [get' _ _ _ (by omega) e']; rfl
      · rfl
    · rfl
  rw [this]

/-- What the walk asks: a label's statement; a table's labels; the set of the labelled statements, and that of those a
branch goes back to; the number of statements; and a labelled statement's first line. -/
structure Asks where
  look : String → Option Nat
  tables : List (String × List String)
  labelled : Nat
  heads : Nat
  size : Nat
  first : Nat → Nat

/-- A line with its labels placed. -/
def Asks.place (A : Asks) : Line → Option GI
  | .ins g i => some (g, i)
  | .bra g l => (A.look l).map fun q => (g, .bra (A.first q))
  | .brx g i t => (A.tables.lookup t).bind fun ts => (ts.mapM fun l => (A.look l).map A.first).map fun vs => (g, .brx i vs)

/-- The lines `ls` placed and put before `out`, the next line's number after them, both given to `k`. -/
def put {α : Type} (A : Asks) (k : List GI → Nat → Option α) :
    List Line → List GI → Nat → Option α
  | [], out, n => k out n
  | l :: ls, out, n => match A.place l with
    | some x => put A k ls (x :: out) n.succ
    | none => none

theorem put_some {α : Type} {A : Asks} {k : List GI → Nat → Option α} {F} : ∀ {ls out n}, put A k ls out n = some F →
    ∃ gs, ls.mapM A.place = some gs ∧ gs.length = ls.length ∧ k (gs.reverseAux out) (n + ls.length) = some F
  | [], _, _, h => ⟨[], rfl, rfl, h⟩
  | l :: ls, out, n, h => by
    rw [put] at h
    cases e : A.place l <;> rw [e] at h
    · cases h
    · obtain ⟨gs, h1, h2, h3⟩ := put_some h
      exact ⟨by assumption :: gs, by simp [List.mapM_cons, e, h1], by simp [h2], by simpa [Nat.add_assoc, Nat.add_comm 1] using h3⟩

/-- Whether the statement, the `pc`th, is no branch back, or one to a statement of `heads`. -/
def Asks.ahead (A : Asks) (pc : Nat) : Stm → Bool
  | (_, .bra l) => match A.look l with
    | some q => Nat.blt pc q || bit A.heads q
    | none => false
  | _ => true

/-- A statement's own lines. -/
def own : Stm → List Line
  | (g, .ins is) => is.map (.ins g)
  | (g, .bra l) => [.bra g l]
  | (g, .brx i t) => [.brx g i t]
  | (g, .query qs _ sc d a ph y h) => (qs ++ [Instr.test sc d a ph y h]).map (.ins g)

/-- The walk over the statements `xs` from `pc` on, before `rest`: the lines so far, the last first, how many statements
the last loop still stands for, and the next line's number, given to `k` at the end. `old` reads the statements before. -/
def run {α : Type} (A : Asks) (old : Nat → Option Stm) (rest : List Stm) (k : List GI → Nat → Nat → Nat → Option α) :
    List Stm → List GI → Nat → Nat → Nat → Option α
  | [], out, skip, pc, n => k out skip pc n
  | x :: xs, out, skip, pc, n => bif A.ahead pc x then match skip with
    | skip + 1 => bif bit A.labelled pc then none else run A old rest k xs out skip pc.succ n
    | 0 =>
      let next := fun skip ls => put A (fun out n => run A old rest k xs out skip pc.succ n) ls out n
      bif bit A.labelled pc then bif Nat.beq (A.first pc) n then
          match bif bit A.heads pc then loopG (fun q => bif Nat.blt q pc then old q else (x :: xs ++ rest)[q - pc]?) A.size A.look
            (bit A.labelled) pc else none with
          | some (is, skip + 1) => next skip (is.map (.ins none))
          | some (_, 0) => none
          | none => next 0 (own x)
        else none
      else next 0 (own x)
    else none

section
variable {A : Asks}

theorem run_append {α} {old rest} {k : List GI → Nat → Nat → Nat → Option α} {ys xs} : ∀ {out skip pc n},
    run A old rest k (xs ++ ys) out skip pc n =
      run A old (ys ++ rest) (run A old rest k ys) xs out skip pc n := by
  induction xs with
  | nil => intros; rfl
  | cons x xs ih => intros; simp only [List.cons_append, run, ih, List.append_assoc]

variable (A) in
/-- The walk to a body's end. -/
abbrev Ends (old : Nat → Option Stm) (xs : List Stm) (out : List GI) (skip pc n : Nat) (F : List GI) (total : Nat) : Prop :=
  run A old [] (fun out skip pc n => some (out, skip, pc, n)) xs out skip pc n = some (F, 0, A.size, total)

variable {old : Nat → Option Stm} {F : List GI} {total : Nat}

/-- A statement a loop has skipped. -/
theorem Ends.skip {x xs out skip pc n} (h : Ends A old (x :: xs) out (skip + 1) pc n F total) :
    A.ahead pc x = true ∧ bit A.labelled pc = false ∧ Ends A old xs out skip (pc + 1) n F total := by
  rw [Ends, run] at h
  cases a : A.ahead pc x <;> rw [a] at h
  · cases h
  cases c : bit A.labelled pc <;> simp only [c] at h
  · exact ⟨rfl, rfl, h⟩
  · cases h

/-- Another statement: `ls`, its own lines or its loop's, stand for it and `skip` more. -/
theorem Ends.cons {x xs out pc n} (h : Ends A old (x :: xs) out 0 pc n F total) :
    A.ahead pc x = true ∧ (bit A.labelled pc = true → A.first pc = n) ∧ ∃ ls skip gs,
      (match if bit A.labelled pc && bit A.heads pc then
        loopG (fun q => bif Nat.blt q pc then old q else (x :: xs)[q - pc]?) A.size A.look (bit A.labelled) pc else none with
        | some (is, k) => k = skip + 1 ∧ ls = is.map (.ins none)
        | none => skip = 0 ∧ ls = own x) ∧
      ls.mapM A.place = some gs ∧ gs.length = ls.length ∧
      Ends A old xs (gs.reverseAux out) skip (pc + 1) (n + ls.length) F total := by
  rw [Ends, run] at h
  cases a : A.ahead pc x <;> rw [a] at h
  · cases h
  refine ⟨rfl, ?_⟩
  simp only [List.append_nil] at h
  cases c : bit A.labelled pc <;> simp only [c, Bool.cond_true, Bool.cond_false] at h
  · obtain ⟨gs, h⟩ := put_some h
    exact ⟨nofun, own x, 0, gs, by simp, h⟩
  cases d : Nat.beq (A.first pc) n <;> simp only [d, Bool.cond_true, Bool.cond_false] at h
  · cases h
  refine ⟨fun _ => Nat.eq_of_beq_eq_true d, ?_⟩
  rw [cond_eq_ite] at h
  simp only [Bool.true_and]
  split at h <;> rename_i e
  · obtain ⟨gs, h⟩ := put_some h
    exact ⟨_, _, gs, by rw [e]; exact ⟨rfl, rfl⟩, h⟩
  · cases h
  · obtain ⟨gs, h⟩ := put_some h
    exact ⟨_, _, gs, by rw [e]; exact ⟨rfl, rfl⟩, h⟩

/-- It passes over every statement, `A.size` in all, and each branch goes ahead, or to a statement of `heads`. -/
theorem Ends.all : ∀ {xs out skip pc n}, Ends A old xs out skip pc n F total →
    pc + xs.length = A.size ∧ ∀ i x, xs[i]? = some x → A.ahead (pc + i) x = true
  | [], _, _, _, _, h => by cases h; simp
  | x :: xs, out, skip, pc, n, h => by
    obtain ⟨a, b, c⟩ : A.ahead pc x = true ∧ pc + 1 + xs.length = A.size ∧
        ∀ i x, xs[i]? = some x → A.ahead (pc + 1 + i) x = true := by
      cases skip with
      | zero => obtain ⟨a, -, _, _, _, -, -, -, h⟩ := h.cons; exact ⟨a, h.all⟩
      | succ => exact ⟨h.skip.1, h.skip.2.2.all⟩
    refine ⟨by simp only [List.length_cons]; omega, fun i y e => ?_⟩
    cases i with
    | zero => cases e; exact a
    | succ i => rw [show pc + (i + 1) = pc + 1 + i by omega]; exact c i y e

/-- A loop's other statements, none of them labelled. -/
theorem Ends.drop : ∀ {skip xs out pc n}, Ends A old xs out skip pc n F total →
    skip ≤ xs.length ∧ Ends A old (xs.drop skip) out 0 (pc + skip) n F total ∧
      ∀ q, pc ≤ q → bit A.labelled q = true → pc + skip ≤ q
  | 0, _, _, _, _, h => ⟨Nat.zero_le _, h, fun _ h _ => h⟩
  | _ + 1, [], _, _, _, h => by cases h
  | skip + 1, x :: xs, out, pc, n, h => by
    obtain ⟨-, c, h⟩ := h.skip
    obtain ⟨h1, h2, h3⟩ := h.drop
    refine ⟨by simpa using h1, by rwa [show pc + (skip + 1) = pc + 1 + skip by omega], fun q a m => ?_⟩
    have := h3 q (Nat.lt_of_le_of_ne a (by rintro rfl; simp [c] at m)) m
    omega

/-- The walk gives `bodyLines`' lines and first lines. -/
theorem bodyLines_ok {labels : List (String × Nat)} {c : List Stm} (hl : (fun l => labels.lookup l) = A.look)
    (hM : (fun q => labels.any (·.2 == q)) = bit A.labelled) (h : Ends A (c[·]?) c [] 0 0 0 F total) :
    c.length = A.size ∧ ∃ (ls : List Line) (pos : Array Nat) (gs : List GI), bodyLines c.toArray labels = .ok (ls, pos) ∧
      ls.mapM A.place = some gs ∧ F = gs.reverse ∧ ls.length = total ∧ pos.size = c.length ∧
      ∀ q, bit A.labelled q = true → q < c.length → pos[q]? = some (A.first q) := by
  obtain ⟨e, fwd⟩ := h.all
  have size : c.length = A.size := by simpa using e
  refine ⟨size, ?_⟩
  unfold bodyLines
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', hl, show ∀ q, labels.any (·.2 == q) = bit A.labelled q from congrFun hM]
  generalize hb : (fun (x : Nat) (s : Array Line × Array Nat × Nat) => _) = body
  generalize hr : List.range' _ _ _ = l
  have hr : c.length ≤ l.length := by rw [← hr]; simp [Std.Legacy.Range.size]
  suffices main : ∀ (l : List Nat) (xs : List Stm) (pc : Nat) (out : Array Line) (pos : Array Nat) (acc : List GI),
      xs.length ≤ l.length → c.drop pc = xs → Ends A (c[·]?) xs acc 0 pc out.size F total →
      ∃ (ls : List Line) (ps : List Nat) (gs : List GI),
        forIn l (out, pos, pc) body = (.ok (out ++ ls.toArray, pos ++ ps.toArray, A.size) : Except String _) ∧
        ls.mapM A.place = some gs ∧ F = gs.reverseAux acc ∧ out.size + ls.length = total ∧ pc + ps.length = A.size ∧
        ∀ q, bit A.labelled q = true → pc ≤ q → q < A.size → ps[q - pc]? = some (A.first q) by
    obtain ⟨ls, ps, gs, e, hg, hF, ht, hs, hP⟩ := main l c 0 #[] #[] [] hr rfl h
    rw [e, size]
    exact ⟨ls, ps.toArray, gs, by simp [bind, Except.bind, pure, Except.pure], hg, by simpa using hF, by simpa using ht,
      by simpa using hs, by simpa using hP⟩
  intro l
  induction l with
  | nil =>
    intro xs pc out pos acc h1 h2 h
    obtain rfl : xs = [] := List.eq_nil_of_length_eq_zero (by simpa using h1)
    cases h
    exact ⟨[], [], [], by simp [pure, Except.pure], rfl, rfl, rfl, rfl, fun q _ a b => by omega⟩
  | cons i l ih =>
    intro xs pc out pos acc h1 h2 h
    rw [List.forIn_cons]
    cases xs with
    | nil =>
      cases h
      refine ⟨[], [], [], ?_, rfl, rfl, rfl, rfl, fun q _ a b => by omega⟩
      rw [← hb]
      simp [← size, pure, Except.pure, bind, Except.bind]
    | cons x xs =>
      obtain ⟨-, hp, ls, skip, gs, hh, hg, hl, h⟩ := h.cons
      obtain ⟨hs1, h, hs2⟩ := h.drop
      have hget : (fun q => bif Nat.blt q pc then c[q]? else (x :: xs)[q - pc]?) = (c[·]?) := funext fun q => by
        cases b : Nat.blt q pc
        · have : ¬ q < pc := fun a => Bool.eq_false_iff.mp b (by simpa using a)
          rw [← h2, List.getElem?_drop, show pc + (q - pc) = q by omega]; rfl
        · rfl
      rw [hget] at hh
      have step : body i (out, pos, pc) =
          .ok (.yield (out ++ ls.toArray, pos ++ (List.replicate (skip + 1) out.size).toArray, pc + 1 + skip)) := by
        have hx : c[pc]? = some x := by rw [← Nat.add_zero pc, ← List.getElem?_drop, h2]; rfl
        have loop : (if bit A.labelled pc = true then loopG (c[·]?) A.size A.look (bit A.labelled) pc else none) =
            if bit A.labelled pc && bit A.heads pc then loopG (c[·]?) A.size A.look (bit A.labelled) pc else none := by
          cases bit A.labelled pc
          · rfl
          cases e : bit A.heads pc
          · refine loopG_none fun q g l lt e' hl => ?_
            have := fwd q _ e'
            simp [Asks.ahead, hl, e] at this; omega
          · rfl
        rw [← hb]
        simp only [List.getElem?_toArray, hx, loopAt_eq, List.size_toArray, size]
        rw [← loop] at hh
        obtain ⟨g, o⟩ := x
        split at hh <;> rename_i eq <;> obtain ⟨rfl, rfl⟩ := hh <;> rw [eq]
        · simp [pure, Except.pure]; omega
        · cases o <;> simp [own, pure, Except.pure]
      obtain ⟨ls', ps, gs', r1, r2, r3, r4, r5, r6⟩ := ih (xs.drop skip) (pc + 1 + skip) (out ++ ls.toArray)
        (pos ++ (List.replicate (skip + 1) out.size).toArray) (gs.reverseAux acc) (by simp at h1 ⊢; omega)
        (by rw [Nat.add_assoc, ← List.drop_drop, h2, Nat.add_comm]; rfl) (by simpa using h)
      refine ⟨ls ++ ls', List.replicate (skip + 1) out.size ++ ps, gs ++ gs', ?_, by simp [List.mapM_append, hg, r2], ?_,
        by simp at r4 ⊢; omega, by simp; omega, ?_⟩
      · rw [step]
        simp only [bind, Except.bind]
        rw [r1]; simp [-List.toArray_replicate]
      · rw [r3]; simp
      · intro q m a b
        rcases Nat.eq_or_lt_of_le a with rfl | a
        · simp [hp m, List.replicate_succ]
        · have := hs2 q a m
          rw [List.getElem?_append_right (by simp; omega), ← r6 q m this b]; simp; congr 1; omega
end

/-! ## The lines as a tree -/

/-- Lines, the leaves of a search tree: a node's number is that of its right side's first line. -/
inductive Tr
  | nil
  | leaf (x : GI)
  | node (m : Nat) (l r : Tr)

namespace Tr
/-- The line with a number. -/
def line : Tr → Nat → GI
  | nil, _ => (none, .exit)
  | leaf x, _ => x
  | node m l r, q => bif Nat.blt q m then l.line q else r.line q

/-- The lines put before `out`, the last first. -/
def rev : Tr → List GI → List GI
  | nil, out => out
  | leaf x, out => x :: out
  | node _ l r, out => r.rev (l.rev out)

/-- Its lines are numbered from `n` on, `n'` after the last. -/
def spans : Tr → Nat → Nat → Bool
  | nil, n, n' => Nat.beq n n'
  | leaf _, n, n' => Nat.beq n.succ n'
  | node m l r, n, n' => l.spans n m && r.spans m n'

theorem spans_ok : ∀ {t : Tr} {n n'}, t.spans n n' = true → ∃ k, n' = n + k ∧ ∀ out, t.rev out = ((List.range' n k).map t.line).reverse ++ out
  | nil, _, _, h => ⟨0, (Nat.eq_of_beq_eq_true h).symm, fun _ => rfl⟩
  | leaf _, _, _, h => ⟨1, (Nat.eq_of_beq_eq_true h).symm, fun _ => rfl⟩
  | node m l r, n, n', h => by
    have h := Bool.and_eq_true_iff.mp h
    obtain ⟨k, rfl, hl⟩ := spans_ok h.1
    obtain ⟨k', rfl, hr⟩ := spans_ok h.2
    refine ⟨k + k', by omega, fun out => ?_⟩
    rw [rev, hl, hr, ← List.range'_append_1, List.map_append, List.reverse_append, List.append_assoc]
    congr 2
    all_goals
      try apply congrArg List.reverse
      refine List.map_congr_left fun q mq => ?_
      have := List.mem_range'_1.mp mq
      rw [line]
      first
        | rw [show Nat.blt q (n + k) = true by simpa using this.2]; rfl
        | rw [show Nat.blt q (n + k) = false from Bool.eq_false_iff.mpr (by simpa using this.1)]; rfl
end Tr

/-! ## The code -/

theorem mapM_of {α β} {f : α → Option β} {g : α → Except String β} (h : ∀ x y, f x = some y → g x = .ok y) :
    ∀ {l : List α} {r}, l.mapM f = some r → l.mapM g = .ok r
  | [], _, e => by cases e; rfl
  | x :: l, _, e => by
    simp only [List.mapM_cons, bind, pure, Option.bind_eq_some_iff] at e
    obtain ⟨y, h1, r, h2, e⟩ := e
    cases e
    rw [List.mapM_cons, h x y h1, mapM_of h h2]; rfl

theorem lookup_map {β γ} {f : β → γ} {a} : ∀ {l : List (String × β)}, (l.map fun e => (e.1, f e.2)).lookup a = (l.lookup a).map f
  | [] => rfl
  | e :: l => by
    rw [List.map_cons, List.lookup, List.lookup]
    cases a == e.1 <;> simp [lookup_map]

section
variable {A : Asks}

variable (A) in
/-- The walk over `xs` comes to `ys` with the lines of `t`, whatever stands before and is done after. -/
def Walks (xs ys : List Stm) (skip pc n skip' pc' n' : Nat) (t : Tr) : Prop :=
  ∀ {α : Type} old out (k : List GI → Nat → Nat → Nat → Option α),
    run A old [] k xs out skip pc n = run A old [] k ys (t.rev out) skip' pc' n'

theorem Walks.nil {xs skip pc n} : Walks A xs xs skip pc n skip pc n .nil := fun _ _ _ => rfl

/-- One piece `c`, which the kernel runs. -/
theorem Walks.piece {c ys skip pc n skip' pc' n' t}
    (h : ∀ (α : Type) old out (k : List GI → Nat → Nat → Nat → Option α),
      run A old ys k c out skip pc n = k (t.rev out) skip' pc' n') :
    Walks A (c ++ ys) ys skip pc n skip' pc' n' t :=
  fun old out k => by rw [run_append, List.append_nil, h]

theorem Walks.trans {xs ys zs skip pc n skip' pc' n' skip'' pc'' n'' t t' m} (h : Walks A xs ys skip pc n skip' pc' n' t)
    (h' : Walks A ys zs skip' pc' n' skip'' pc'' n'' t') :
    Walks A xs zs skip pc n skip'' pc'' n'' (.node m t t') := fun old out k => (h old out k).trans (h' old _ k)
end

/-- **A body's code**: the lines of the walk over its statements, where `ix`, `K`, `S`, `P` and `M` say what the labels say. -/
theorem codeOf_ok {c : List Stm} {labels tables} {ix K S P : Nat → Nat} {n cnt M H size total : Nat} {t : Tr} {line : Nat → GI}
    (walk : Walks ⟨look ix K S n, tables, M, H, size, P⟩ c [] 0 0 0 0 size total t)
    (keys : ((labels.map (·.1) ++ tables.map (·.1)).map bytesKey == (List.range cnt).map K) = true)
    (places : ((List.range cnt).map (fun i => ix (K i)) == List.range cnt) = true)
    (stmts : (labels.map (·.2) == (List.range n).map S) = true) (marks : (mask (labels.map (·.2)) == M) = true)
    (past : labels.all (fun e => Nat.blt e.2 size || Nat.beq (P e.2) total) = true) (spans : t.spans 0 total = true)
    (lines : line = (Tr.node total t (.leaf (none, .exit))).line) :
    codeOf [⟨c.toArray, labels, tables⟩] = .ok ((List.range (total + 1)).map line, [0]) := by
  subst lines
  have hK := eq_of_beq keys; have hix := eq_of_beq places
  have nd := names_nodup hK hix
  have look := look_ok hK hix (eq_of_beq stmts)
  have lab : (fun q => labels.any (·.2 == q)) = bit M := by
    funext q; rw [← eq_of_beq marks, bit_mask, List.any_map]; rfl
  obtain ⟨len, ls, pos, gs, hb, hg, hF, hl, hs, hP⟩ := bodyLines_ok look lab (walk (c[·]?) [] _)
  obtain rfl : c.length = size := len
  have hF : gs ++ [(none, .exit)] = (List.range (total + 1)).map (Tr.node total t (.leaf (none, .exit))).line := by
    obtain ⟨k, e, ht⟩ := Tr.spans_ok (t := .node total t (.leaf (none, .exit))) (n := 0) (n' := total + 1) (by simp [Tr.spans, spans])
    have := congrArg List.reverse (ht [])
    simpa [Tr.rev, hF, show k = total + 1 by omega, List.range_eq_range'] using this
  have hlab : (labels.map fun e => (e.1, pos.getD e.2 ls.length)) = labels.map fun e => (e.1, P e.2) :=
    List.map_congr_left fun e me => by
      have := List.all_eq_true.mp past e me
      rw [Array.getD_eq_getD_getElem?]
      by_cases lt : e.2 < c.length
      · rw [hP _ (by rw [← lab]; exact List.any_eq_true.mpr ⟨e, me, by simp⟩) lt]; rfl
      · rw [Array.getElem?_eq_none (by omega), Option.getD_none, hl]
        have := (Bool.or_eq_true _ _).mp this
        rw [Nat.eq_of_beq_eq_true (this.resolve_left (by simpa using lt))]
  unfold codeOf
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, eraseDups_of_nodup nd, bne_self_eq_false,
    Bool.false_eq_true, ite_false, List.forIn_cons, List.forIn_nil, hb, pure, Except.pure, bind, Except.bind,
    List.nil_append, Nat.zero_add, hlab, lookup_map, show ∀ l, labels.lookup l = _ from congrFun look]
  generalize hf : (fun x : Line => _) = f
  have H : ls.mapM f = .ok gs := mapM_of (fun x y h => by
    subst hf
    cases x with
    | ins g i => cases h; rfl
    | bra g l =>
      obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp h
      simp only [show Assembly.look ix K S n l = some v from hv, Option.map]
    | brx g i t =>
      obtain ⟨ts, h1, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨vs, h2, rfl⟩ := Option.map_eq_some_iff.mp h
      simp only [h1]
      rw [mapM_of (fun l v e => by simp only [show (Assembly.look ix K S n l).map P = some v from e]) h2]) hg
  simp [H, List.flatMapM_cons, pure, Except.pure, bind, Except.bind, hF]
end Lachesis.Assembly
