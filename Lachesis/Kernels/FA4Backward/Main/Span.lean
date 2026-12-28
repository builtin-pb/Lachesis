import Kernels.FA4Backward.Main.Rounds

/-! # Straight-line regions with forward skips

A region describes the registers, cluster counter, warp meeting count
and list of actions at its join. The span in the text bounds the fuel.
Only the action list is needed when later code does not inspect the
values recorded here. -/

namespace Lachesis.Backward.Main
open Front Setup Script Lachesis.Flow

variable {S : Launches} {D : Setup S} {t : S.Thread}
    {i j k v w x y r : Nat} {b c : Regs} {g : List Act}

def Span (t : S.Thread) (i j v w : Nat) (b c : Regs) (x : Nat) (g : List Act) : Prop :=
  ∀ {n m : Nat} {log : List Record} {f : List Act} {done : List Record → Prop},
    (∀ l, (script t done).Walk t (round w) n j (m+x) c f l) →
    (script t done).Walk t (round v) (n+(j-i)) i m b (g++f) log

theorem Span.thenDo {d : Regs} {z : Nat} {a : List Act}
    (A : Span t i j v w b c x g) (B : Span t j k w z c d y a)
    (ij : i ≤ j) (jk : j ≤ k) :
    Span t i k v z b d (x+y) (g++a) := by
  intro n m log f done cont
  rw [List.append_assoc,show n+(k-i) = n+(k-j)+(j-i) by omega]
  apply A
  intro l
  apply B
  rw [Nat.add_assoc]
  exact cont

def gate (p : Prop) [Decidable p] (g : List Act) := if p then g else []

/-- A skipped region performs no actions and consumes no meeting slots. -/
theorem Span.skip (h : Active D t) (p : Prop) [Decidable p]
    (hp : Nat.blt i 3164 = true)
    (hc : backward.line i = (some (r,true),.bra j)) (hv : b.lookup r = some y)
    (guard : y = 0 ↔ p) (ij : i < j) (retain : Keeps b c)
    (body : Span t (i+1) j v v b c x g) :
    Span t i j v v b c (if p then x else 0) (gate p g) := by
  intro n m log f done cont
  rw [show n+(j-i) = n+(j-(i+1))+1 by omega]
  unfold gate
  by_cases ok : p
  · rw [ite_eq_left ok] at cont ⊢
    exact Go.past h.text hp hc hv (guard.mpr ok) (body cont)
  rw [ite_eq_right ok] at cont ⊢
  exact Go.taken h.text hp hc hv (mt guard.mp ok)
    (Go.sel retain ((cont log).mono (by omega)))

def picked (D : Setup S) (t : S.Thread) (pc : Nat) (g : List Act) :=
  elect t pc :: gate (lane t = leader D t) g

/-- The elect, negate and branch idiom. The enclosed region has no
rendezvous of its own, so the group uses exactly one meeting slot. -/
theorem Span.pick (h : Active D t) {a d : Reg}
    (hp : Nat.blt (i+2) 3164 = true)
    (hc : backward.line i = (none,.elect d a (.imm full)))
    (neg : backward.line (i+1) = (none,.alu (.not 1) r [.reg a]))
    (branch : backward.line (i+2) = (some (r,true),.bra j))
    (ij : i+2 < j)
    (retain : Keeps ((r,ind (¬lane t = leader D t))::(a,ind (lane t = leader D t))::
      (d,leader D t)::b) b)
    (body : Span t (i+3) j v v b b 0 g) :
    Span t i j v v b b 1 (picked D t i g) := by
  intro n m log f done cont
  have small := Nat.blt_eq.mp hp
  rw [show n+(j-i) = n+(j-(i+3))+3 by omega]
  refine election h (Nat.blt_eq.mpr (by omega)) hc ?_
  intro u
  refine Go.alu h.text (Nat.blt_eq.mpr (by omega)) neg (ns:=[ind (lane t = leader D t)])
    (by simp [vals,opd]) rfl rfl ind_not ?_
  have test : ind (¬lane t = leader D t) = 0 ↔ lane t = leader D t := by simp [ind]
  change (script t done).Walk t (round v) _ _ _ _ (gate _ g ++ f) _
  by_cases ok : lane t = leader D t
  · rw [gate,ite_eq_left ok]
    exact Go.past h.text hp branch (w:=ind (¬lane t = leader D t)) (by simp) (test.mpr ok) (Go.sel retain (body cont))
  rw [gate,ite_eq_right ok]
  exact Go.taken h.text hp branch (w:=ind (¬lane t = leader D t)) (by simp) (mt test.mp ok)
    (Go.sel retain ((cont _).mono (by omega)))

end Lachesis.Backward.Main
#print axioms Lachesis.Backward.Main.Span.pick
