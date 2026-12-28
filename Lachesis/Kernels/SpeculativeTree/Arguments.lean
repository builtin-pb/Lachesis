import Kernels.SpeculativeTree.Argument

/-! # Consecutive scalar argument loads

Registers for the opening loads, and the three delayed reads of final,
come directly from the argument indices in the decoded text. -/

namespace Lachesis.SpeculativeTree
open Front Flow

variable {S : Launches}

def argRegs (k : KLaunch) (a r : Nat) (b : Regs) (l : Nat) : Regs :=
  (List.range l).foldl (fun regs i => (r+i,k.arg (a+i)) :: regs) b

def argEvents (κ : Fin S.launches.length) (a j l : Nat) : List (Nat × Record) :=
  (List.range l).map fun i =>
    let p := (S.launches[κ].d.params[a+i]?).getD default
    (j+i, argumentRead (S := S) κ p 0 p.size (.num (S.launches[κ].ℓ.arg (a+i))))

/-- One sequence of argument loads. The offset in the parameter list
and the number of the first destination register may differ. -/
def ArgLines (d : KDecoded) (line : Nat → Flow.Line) (pc a r l : Nat) : Prop :=
  ∀ i < l, ∃ p, d.params[a+i]? = some p ∧ 0 < p.size ∧ p.align % p.size = 0 ∧
    line (pc+i) = (none,.ld .weak (.sp .param) p.size [r+i] (.imm p.base))

namespace History

variable {ds : List KDecoded} {count : Nat} {calls : Nat → Batch}
  {allow : Record → Prop} {t : S.Thread}
  {T : Track (S.prog.env t) (Follows (S := S) t.1 allow)}
  {line : Nat → Flow.Line} {N i j pc m : Nat} {b : Regs} {rs : List (Nat × Record)}
  {a r l : Nat} (H : History S ds count calls)

include H in
theorem args (p : T.Walk i j pc m b rs)
    (h : OfText (S.prog.env t) line N 0) (hp : pc+l ≤ N)
    (hc : ArgLines S.launches[t.1].d line pc a r l)
    (ok : ∀ p v, allow (argumentRead (S := S) t.1 p 0 p.size (.num v))) :
    T.Walk i (j+l) (pc+l) m (argRegs S.launches[t.1].ℓ a r b l)
      (rs ++ argEvents (S := S) t.1 a j l) := by
  induction l with
  | zero => simpa [argRegs, argEvents] using p
  | succ l ih =>
    have q := ih (by omega) (fun i hi => hc i (by omega))
    obtain ⟨param, he, hpos, hal, inst⟩ := hc l (by omega)
    have lt : a+l < S.launches[t.1].ℓ.args.length := by
      rw [(H.admits t.1).args]
      exact (List.getElem?_eq_some_iff.mp he).1
    have ha : S.launches[t.1].ℓ.args[a+l]? = some (S.launches[t.1].ℓ.arg (a+l)) := by
      rw [KLaunch.arg, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem lt]
      rfl
    have next := q.scalarArg H h (Nat.blt_eq.mpr (by omega)) inst hpos he hal rfl ha (ok _ _)
    simp only [argRegs, argEvents, List.range_succ, List.foldl_append, List.foldl_cons,
      List.foldl_nil, List.map_append, List.map_cons, List.map_nil, he, Option.getD_some,
      List.append_assoc] at next ⊢
    exact next

end History
end Lachesis.SpeculativeTree
