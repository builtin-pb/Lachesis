import Kernels.GatedDelta.LoaderElect

/-! # Decode the election guard and its branch destination -/

namespace Lachesis.GatedDelta
open Front Flow

noncomputable def ballot (pc : Nat) : Option (Nat × Nat) :=
  match line pc, line (pc+1), line (pc+2) with
  | (none,.elect r p (.imm w)), (none,.alu (.not 1) z [.reg a]), (some (b,true),.bra j) =>
    if w = full ∧ p = r+1 ∧ a = r+1 ∧ z = r+2 ∧ b = r+2 ∧ pc+2 < Site.length then some (r,j)
    else none
  | _,_,_ => none

theorem Walk.vote {k : KLaunch} {d : KDecoded} {t : Thread k}
    {pc r j m n : Nat} {b : Regs} {q q' : Tree}
    (h : Setup k d) (hc : ballot pc = some (r,j))
    (low : b.all (fun z => z.1 < r) = true)
    (yes : elected t → Walk (env k d t) n (pc+3) (m+1) b q)
    (no : ¬elected t → Walk (env k d t) n j (m+1) b q') :
    Walk (env k d t) (n+3) pc m b (Tree.whenElected t pc q q') := by
  unfold ballot at hc
  split at hc
  · rename_i r' p w z a d' j' h1 h2 h3
    split at hc
    · rename_i cond
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hc)
      obtain ⟨rfl,rfl,rfl,rfl,rfl,lim⟩ := cond
      exact Walk.whenElected h (Nat.blt_eq.mpr lim) h1 h2 h3 low yes no
    · cases hc
  · cases hc

end Lachesis.GatedDelta
#print axioms Lachesis.GatedDelta.Walk.vote
