import Kernels.GatedDelta.Roles
import Kernels.GatedDelta.MeetSync
import Kernels.GatedDelta.Select

/-! # Election and the copy group's two control events

For an election followed by the branch on the complement, the elected
lane falls through and the rest jump. No continuation needs these three
temporary registers.
-/

namespace Lachesis.GatedDelta
open Front Flow

variable {k : KLaunch} {d : KDecoded} {t : Thread k} {m n pc : Nat}
  {b : Regs} {yes no q : Tree}

def Tree.whenElected (t : Thread k) (pc : Nat) (yes no : Tree) : Tree :=
  elect t pc (if elected t then yes else no)

def Tree.groupCommit : Tree → Tree :=
  record none fun _ => ⟨[[.commitGroup true]],[]⟩

def Tree.groupRead (limit : Nat) : Tree → Tree :=
  record none fun _ => ⟨[[.asyncWait (.groupRead limit)]],[]⟩

theorem Walk.groupCommit (h : Setup k d)
    (hp : Nat.blt pc Site.length = true) (hc : line pc = (none,.groupCommit true))
    (cont : Walk (env k d t) n (pc+1) m b q) :
    Walk (env k d t) (n+1) pc m b (Tree.groupCommit q) :=
  record h (after := fun _ _ s => s.adv) hp hc (fun _ _ _ _ => rfl)
    (fun _ _ _ hs => ⟨_,hs.next,cont⟩)

theorem Walk.groupRead (h : Setup k d) {limit : Nat}
    (hp : Nat.blt pc Site.length = true) (hc : line pc = (none,.asyncWait (.groupRead limit)))
    (cont : Walk (env k d t) n (pc+1) m b q) :
    Walk (env k d t) (n+1) pc m b (Tree.groupRead limit q) :=
  record h (after := fun _ _ s => s.adv) hp hc (fun _ _ _ _ => rfl)
    (fun _ _ _ hs => ⟨_,hs.next,cont⟩)

theorem Walk.whenElected (h : Setup k d) {r j : Nat}
    (hp : Nat.blt (pc+2) Site.length = true)
    (hc : line pc = (none,.elect r (r+1) (.imm full)))
    (hn : line (pc+1) = (none,.alu (.not 1) (r+2) [.reg (r+1)]))
    (hj : line (pc+2) = (some (r+2,true),.bra j))
    (low : b.all (fun z => z.1 < r) = true)
    (lead : elected t → Walk (env k d t) n (pc+3) (m+1) b yes)
    (other : ¬ elected t → Walk (env k d t) n j (m+1) b no) :
    Walk (env k d t) (n+3) pc m b (Tree.whenElected t pc yes no) := by
  have hp' := hp
  rw [Nat.blt_eq] at hp'
  have h0 : Nat.blt pc Site.length = true := by rw [Nat.blt_eq]; omega
  have h1 : Nat.blt (pc+1) Site.length = true := by rw [Nat.blt_eq]; omega
  refine elect h h0 hc rfl ?_
  refine Go.alu (h.ofText t) h1 hn (ns := [if elected t then 1 else 0])
    (by simp [vals,opd,elected]) rfl rfl rfl ?_
  by_cases hl : elected t
  · rw [ite_eq_left hl]
    refine Go.past (h.ofText t) hp hj (w := AluOp.apply (.not 1) [1]) (by simp) rfl ?_
    rw [ite_eq_left hl]
    exact select (base := b) (keep := []) 3 r (lead hl) low (by simp) rfl trivial
  · rw [ite_eq_right hl]
    refine Go.taken (h.ofText t) hp hj (w := AluOp.apply (.not 1) [0]) (by simp) (by decide) ?_
    rw [ite_eq_right hl]
    exact select (base := b) (keep := []) 3 r (other hl) low (by simp) rfl trivial

theorem Tree.Projects.whenElected {ops : List MbOp}
    (lead : elected t → Projects yes ops) (other : ¬ elected t → Projects no ops) :
    Projects (Tree.whenElected t pc yes no) ops := by
  unfold Tree.whenElected
  apply silent rfl
  split
  · exact lead ‹_›
  · exact other ‹_›

end Lachesis.GatedDelta
