import Kernels.MegaMoe.OwnLastE
import Kernels.MegaMoe.TailN

/-! # The last loop's numbers in registers

A round of the last loop with a row to copy goes through lines 5509 to 5586 and 5620 to 5804 one after another; a round without goes from 5479 to 5514 and on to 5578. Then the eight stores follow. -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

/-- Line `p` reckons `o` of `ts`, all older than `p`, and a lane at `P` of its block still has them. -/
def isOp (P p : Nat) (o : AluOp) (ts : List Term) : Bool := Nat.ble (headOf P) p && Nat.blt p P && Nat.blt P len && match line p with
  | (none, .alu o' _ xs) => decide (o' = o) && Nat.beq xs.length ts.length && (xs.zip ts).all fun (x, t) => (match rd (bankAt p) x with | some u => sameT (strip u) t | none => false) && t.avoids (ans p 0) (ans P 8)
  | _ => false

theorem rd_all {t : Thread k} {i P p : Nat} (hi : i < (W.runs t).length) (h2 : W.pc t i = p) : ∀ {xs : List (Src Nat)} {ts : List Term}, xs.length = ts.length → (∀ y ∈ xs.zip ts, ((match rd (bankAt p) y.1 with | some u => sameT (strip u) y.2 | none => false) && y.2.avoids (ans p 0) (ans P 8)) = true) →
    xs.mapM ((W.st t i).val (env k d t)) = some (ts.map (Term.eval (W.ρ t i))) ∧ ∀ x ∈ ts, x.avoids (ans p 0) (ans P 8) = true
  | [], [], _, _ => ⟨rfl, fun _ h => by cases h⟩
  | [], _ :: _, h, _ => by cases h
  | _ :: _, [], h, _ => by cases h
  | x :: xs, u :: ts, hl, h => by
    obtain ⟨a, b⟩ := rd_all hi h2 (xs := xs) (ts := ts) (by simpa using hl) fun y hy => h y (List.mem_cons_of_mem _ hy)
    have h0 := h (x, u) (List.mem_cons_self ..)
    rw [Bool.and_eq_true] at h0
    obtain ⟨h3, h4⟩ := h0
    simp only at h3 h4
    split at h3
    · rename_i v hv
      have N := W.nx (List.getElem?_eq_getElem hi)
      have e1 := rd_ok N.win N.lt32 N.on.2 (a := x) (by rw [show (W.st t i).pc = p from h2]; exact hv)
      rw [← strip_eval, sameT_eq h3] at e1
      refine ⟨by simp [List.mapM_cons, e1, a], fun y hy => ?_⟩
      rcases List.mem_cons.1 hy with rfl | hy
      · exact h4
      · exact b y hy
    · cases h3

/-- **What a line of one's block reckoned stands**, with its operands. -/
theorem op_gave {t : Thread k} {i P p : Nat} {o : AluOp} {ts : List Term} (h : isOp P p o ts = true) (hi : i < (W.runs t).length) (hp : W.Past t i) (hP : W.pc t i = P) : o.gives (ts.map (Term.eval (W.ρ t i))) (W.ρ t i (ans p 0)) = true := by
  have T := W.way t
  unfold isOp at h
  simp only [Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h⟩ := h
  split at h
  swap
  · cases h
  rename_i o' x xs hl
  rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, Nat.beq_eq, List.all_eq_true] at h
  obtain ⟨⟨rfl, h4⟩, h5⟩ := h
  obtain ⟨g0, g1, g2, -⟩ := T.at_ hi.le hP h3 h1 h2
  obtain ⟨j, hj⟩ : ∃ j, i - (P - p) = j := ⟨_, rfl⟩
  rw [hj] at g1 g2
  have hl' : line (W.pc t j) = (none, .alu o' x xs) := (congrArg line (show W.pc t j = p from g1)).trans hl
  obtain ⟨n, vs, a1, a2, a3⟩ := alu_gives g2 (hp.mono (by omega)) hl'
  obtain ⟨b1, b2⟩ := rd_all (P := P) g2 g1 h4 h5
  rw [b1] at a2; cases a2
  have e1 := T.gave g2 (k := 0) (r := x) (by rw [show line (W.st t j).pc = _ from hl']; rfl) (by decide)
  rw [g1, a1, Option.getD_some] at e1
  have e2 := T.still' (q := p + 1) hi.le hP h3 (by omega) (by omega) (t := .var (ans p 0)) (by simp only [Term.avoids, Bool.or_eq_true, blt_dec, decide_eq_true_eq]; left; unfold ans; omega)
  rw [show i - (P - (p + 1)) = j + 1 by omega] at e2
  simp only [Term.eval] at e2
  have e3 : ts.map (Term.eval (W.ρ t i)) = ts.map (Term.eval (W.ρ t j)) := List.map_congr_left fun x hx => by
    have := T.still' (q := p) hi.le hP h3 h1 h2.le (b2 x hx); rwa [hj] at this
  rw [e2, e3]
  exact (congrArg (o'.gives _ · = true) e1.symm).mp a3

/-! ## The lines of a half -/

/-- Where half `z` of a lane's 64 is loaded, and which line adds nought to it. -/
def halfW (z : Nat) : Nat := ans (5632 + 21 * (z / 8)) (z / 2 % 4)
def halfA (z : Nat) : Nat := 5635 + 21 * (z / 8) + 5 * (z / 2 % 4) + 2 * (z % 2)
/-- The line that makes element `q` of store `n`. -/
def wordL (n q : Nat) : Nat := outLs.getD n 0 - (if n = 0 then 6 else 5) + q
theorem half_adds : ((List.range 64).all fun z => isOp 5804 (halfA z - 1) (.fcvt (.flt Float.bf16) Float.f32 1 1 .rn false false false) [.part (.var (halfW z)) (16 * (z % 2)) 16] && isOp 5804 (halfA z) (.flt .add Float.f32 1 .rn false false) [.var (ans (halfA z - 1) 0), .var (162015 - z)]) = true := by decide +kernel
theorem half_next : ((List.range 64).all fun z => (edge 5804 5806).any (fun x => Nat.beq x.1 (163039 - z) && match x.2 with | some t => sameT t (.var (ans (halfA z) 0)) | none => false) && (edge 5578 5806).any (fun x => Nat.beq x.1 (163039 - z) && match x.2 with | some t => sameT t (.lit 0) | none => false) &&
  (edge 5581 5582).any (fun x => Nat.beq x.1 (162015 - z) && match x.2 with | some t => sameT t (.lit 0) | none => false)) = true := by decide +kernel
theorem tail_words : ((List.range 8).all fun n => (List.range 4).all fun q => isOp (outLs.getD n 0) (wordL n q) (.fcvt (.flt Float.f32) Float.bf16 2 1 .rn false false false) [.var (163038 - 8 * n - 2 * q), .var (163039 - 8 * n - 2 * q)]) = true := by decide +kernel
theorem tail_heads : headOf 5804 = 5620 ∧ headOf 5586 = 5582 ∧ headOf 5581 = 5514 ∧ headOf 5578 = 5514 ∧ headOf 5513 = 5509 ∧ outLs.all (fun p => Nat.beq (headOf p) 5806) = true ∧ predT 5806 = [5578, 5804] := by decide +kernel
end Lachesis.MegaMoe
