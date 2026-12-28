import Kernels.FA4SplitContext.CorrReceipt
import Kernels.FA4SplitContext.FEdge
import Kernels.FA4SplitContext.PrepareVisible
import Kernels.FA4SplitContext.CombineProtect

/-! # Confining every actual visit to a correction output store

Keep decoded steps, including any suffix after failure. Every earlier
record of a lane with a visible store is itself visible. Registers not
used to calculate a guard or address can be dropped at block boundaries. -/

namespace Lachesis.FA4SplitContext.Corr
open Front Flow
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {H : History c S p f a}
  {t : S.Thread} {s z : State} {i n m pc : Nat} {b b' : Regs}

inductive Route (H : History c S p f a) (t : S.Thread) :
    Nat → State → Nat → State → Prop where
  | done (i : Nat) (s : State) : Route H t i s 0 s
  | step {i s n z y r} : Next (S.prog.env t) s r y → H.Visible t i r →
      Route H t (i+1) y n z → Route H t i s (n+1) z

def Fits (c : FA4SplitContext.Call) (e : Env Reg Location) (s : State) : Prop :=
  ∀ g k a xs, e.code[s.pc]? = some (g,.st .weak (.sp .global) k a xs) →
    ∃ x o, (x = Buffer.part ∨ x = Buffer.logs) ∧
      s.val e a = some (c.base x + o) ∧ o + k * xs.length ≤ c.bytes x

def Proof (H : History c S p f a) (t : S.Thread) (n pc : Nat) (b : Regs) : Prop :=
  ∀ ⦃s : State⦄, s.pc = pc → Knows s b → ∀ ⦃i m z⦄, m ≤ n → Route H t i s m z →
    Fits c (S.prog.env t) z

theorem sel (h : Keeps b b') (next : Proof H t n pc b') : Proof H t n pc b :=
  fun _ eq kn => next eq fun _ _ hv => kn (h.lookup hv)

theorem less (h : m ≤ n) (next : Proof H t n pc b) : Proof H t m pc b :=
  fun _ eq kn _ _ _ le => next eq kn (le.trans h)

def clean : Instr Reg → Bool
  | .st .weak (.sp .global) .. => false
  | _ => true

theorem clean_fits {g} {op : Instr Reg} {e : Env Reg Location}
    (fetch : e.code[s.pc]? = some (g,op)) (h : clean op) : Fits c e s := by
  intro g' k a xs code
  cases Option.some.inj (fetch.symm.trans code)
  contradiction

variable (ht : t.1.val = 1)
include ht

theorem end_code (eq : s.pc = 5311) (path : Route H t i s m z) :
    Fits c (S.prog.env t) z := by
  have len : (S.prog.env t).code.length = 5311 := by rw [(Tile.code H ht).1,forward.body]; simp
  have none := List.getElem?_eq_none (len.trans eq.symm).le
  cases path with
  | done => intro _ _ _ _ h; rw [none] at h; contradiction
  | step h =>
    rcases h with h|h
    · simp [Valid,none] at h
    cases h with
    | error _ line | unset line => rw [none] at line; contradiction

end Lachesis.FA4SplitContext.Corr
