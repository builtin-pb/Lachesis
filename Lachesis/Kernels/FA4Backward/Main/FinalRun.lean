import Kernels.FA4Backward.Main.FinalSpans

/-! # The complete dK/dV epilogue, including both controls to exit

`Trace` retains the exact positions of the four TMEM reads and the 32
stores, independently of which lanes win the five elections. Lanes
outside the first warp of the warpgroup skip all four reduction paths.
The order below is program order. The script's log is reversed. -/

namespace Lachesis.Backward.Main.Final
open Front Setup Script Lachesis.Flow

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

variable {S : Launches} {t : S.Thread} {D : Setup S}

variable {m : Nat} {log : List Record} {done : List Record → Prop}

def path (D : Setup S) (t : S.Thread) :=
  opening D t ++ burst t 2769 .v 0 ++ v0 D t ++ burst t 2800 .v 1 ++ v1 D t ++
    burst t 2828 .k 0 ++ k0 D t ++ burst t 2852 .k 1 ++ k1 D t

def program (D : Setup S) (t : S.Thread) := path D t ++ [fixed exitRecord]

/-- The path starts at meeting `m`. The read consumes one meeting,
the TC wait another, and each control gap between consecutive reads
consumes two plus an election if this is a reducing warp.
The last strip for each gradient adds a warp barrier. -/
def Trace (D : Setup S) (t : S.Thread) (m : Nat) (rs : List Record) : Prop :=
  let gap := 1+extra t+1
  let a := m+1
  let b := a+2+gap
  let c := b+2+(1+extra t+2)
  let d := c+2+gap
  ∃ o x₀ a₀ x₁ a₁ y₀ b₀ y₁ b₁ : List Record,
    rs = o ++ x₀ ++ a₀ ++ x₁ ++ a₁ ++ y₀ ++ b₀ ++ y₁ ++ b₁ ∧
    o.length = (opening D t).length ∧
    Captured t 2769 .v 0 a x₀ ∧ a₀.length = (v0 D t).length ∧
    Captured t 2800 .v 1 b x₁ ∧ a₁.length = (v1 D t).length ∧
    Captured t 2828 .k 0 c y₀ ∧ b₀.length = (k0 D t).length ∧
    Captured t 2852 .k 1 d y₁ ∧ b₁.length = (k1 D t).length

theorem walk (h : Active D t) (hw : 4 ≤ warp t)
    (cont : ∀ rs, Trace D t m rs → done (exitRecord :: (rs.reverse ++ log))) :
    (script t done).Walk t (round 2) 139 2742 m (r2764 D t) (program D t) log := by
  simp only [program,path,List.append_assoc]
  refine Piece.run (n:=112) (beginSpill h) ?_
  intro o ho _
  refine Piece.run (n:=99) (s2790 h) ?_
  intro x₀ _ hx₀
  refine Piece.run (n:=81) (v0_step h) ?_
  intro a₀ ha₀ _
  refine Piece.run (n:=71) (s2821 h) ?_
  intro x₁ _ hx₁
  refine Piece.run (n:=53) (v1_step h) ?_
  intro a₁ ha₁ _
  refine Piece.run (n:=43) (s2851 h) ?_
  intro y₀ _ hy₀
  refine Piece.run (n:=29) (k0_step h) ?_
  intro b₀ hb₀ _
  refine Piece.run (n:=19) (s2875 h) ?_
  intro y₁ _ hy₁
  refine Piece.run (n:=3) (k1_step h hw) ?_
  intro b₁ hb₁ _
  refine Go.taken h.text rfl rfl (w:=1) rfl (by decide) ?_
  refine Main.last h ?_
  have finish := cont (o ++ x₀ ++ a₀ ++ x₁ ++ a₁ ++ y₀ ++ b₀ ++ y₁ ++ b₁)
    ⟨o,x₀,a₀,x₁,a₁,y₀,b₀,y₁,b₁,rfl,ho,hx₀,ha₀,hx₁,ha₁,hy₀,hb₀,hy₁,hb₁⟩
  simp only [List.reverse_append,List.append_assoc] at finish
  exact finish

end Lachesis.Backward.Main.Final
#print axioms Lachesis.Backward.Main.Final.walk
