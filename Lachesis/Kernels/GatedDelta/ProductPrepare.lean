import Kernels.GatedDelta.ProductIssue
import Kernels.GatedDelta.Select

/-! # Silent descriptor assembly

A group's input registers and the range of temporary registers are the
only interface between adjacent groups. The straight-line steps below
compute with the same operands, arities and ALU used by the walk rules.
The check rejects operations whose result can depend on a choice.
-/

namespace Lachesis.GatedDelta.Assembly
open Front Flow

variable {k : KLaunch} {d : KDecoded} {t : Thread k}
  {pc m n len : Nat} {input scratch base out : Regs} {q : Tree}

theorem lookup {x v : Nat} (h : input.lookup x = some v) :
    (input ++ base).lookup x = some v := by rw [List.lookup_append, h, Option.some_or]

theorem opd_more {a : Src Nat} {v : Nat} (h : opd 0 input a = some v) :
    opd 0 (input ++ base) a = some v := by
  cases a with
  | reg => exact lookup h
  | disp r w j =>
    cases e : input.lookup r with
    | none => simp [opd,e] at h
    | some u => simpa [opd,e,lookup e] using h
  | _ => exact h

theorem vals_more {args : List (Src Nat)} {ns : List Nat}
    (h : vals 0 input args = some ns) : vals 0 (input ++ base) args = some ns := by
  induction args generalizing ns with
  | nil => exact h
  | cons a as ih =>
    unfold vals at h ⊢
    split at h
    · rename_i v vs hv hvs
      rw [opd_more hv,ih hvs]
      exact h
    · cases h

theorem more (xs : Regs) (saved : Keeps base input)
    (cont : Walk (env k d t) n pc m (xs ++ base) q) :
    Walk (env k d t) n pc m (xs ++ input ++ base) q := by
  intro s hs
  refine cont s ⟨hs.pc,hs.mt,?_,trivial⟩
  intro x v e
  apply hs.kn
  simp only [List.lookup_append] at e ⊢
  cases ha : xs.lookup x with
  | some a => simpa [ha] using e
  | none =>
    simp only [ha, Option.none_or] at e ⊢
    cases hb : input.lookup x with
    | some w => rw [Option.some_or, ← saved.lookup hb,e]
    | none => exact e

def write (b : Regs) : Flow.Line → Option Regs
  | (none, .alu o r args) => do
    let ns ← vals 0 b args
    guard (args.length = o.arity ∧ (o.unspec ns).isNone = true)
    pure [(r,o.apply ns)]
  | (none, .unpack 32 [x,y] a) => do
    let v ← opd 0 b a
    pure [(y,bits v 32 32),(x,bits v 0 32)]
  | _ => none

noncomputable def prepare (pc : Nat) (b : Regs) : Nat → Option Regs
  | 0 => some []
  | len+1 => do
    let w ← write b (line pc)
    let u ← prepare (pc+1) (w ++ b) len
    pure (u ++ w)

private theorem one (h : Setup k d) (hp : Nat.blt pc Site.length = true)
    (hw : write input (line pc) = some scratch)
    (cont : Walk (env k d t) n (pc+1) m (scratch ++ input ++ base) q) :
    Walk (env k d t) (n+1) pc m (input ++ base) q := by
  unfold write at hw
  split at hw
  · rename_i o r args hc
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.guard_eq_some',
      Option.pure_def, Option.some.injEq,Option.isNone_iff_eq_none] at hw
    obtain ⟨vs,hv,_,⟨hl,hu⟩,rfl⟩ := hw
    exact Go.alu (h.ofText t) hp hc (vals_more hv) hl hu rfl cont
  · rename_i x y a hc
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at hw
    obtain ⟨v,hv,rfl⟩ := hw
    exact Go.unpack (h.ofText t) hp hc (opd_more hv) cont
  · cases hw

theorem walk (h : Setup k d) (hp : pc + len ≤ Site.length)
    (hw : prepare pc input len = some out)
    (cont : Walk (env k d t) n (pc+len) m (out ++ input ++ base) q) :
    Walk (env k d t) (n+len) pc m (input ++ base) q := by
  induction len generalizing pc input out with
  | zero =>
    simp only [prepare,Option.some.injEq] at hw
    subst out
    exact cont
  | succ len ih =>
    simp only [prepare,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at hw
    obtain ⟨ys,hy,zs,hz,rfl⟩ := hw
    refine one h (Nat.blt_eq.mpr (by omega)) hy ?_
    refine ih (by omega) hz ?_
    simpa only [List.append_assoc, show pc + 1 + len = pc + (len + 1) by omega] using cont

end Lachesis.GatedDelta.Assembly
#print axioms Lachesis.GatedDelta.Assembly.walk
