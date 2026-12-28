import Kernels.FA4Backward.Post.Leading

/-! # The guard and the fifteen groups end at an unguarded exit -/

namespace Lachesis.Backward.Post
open Front Setup Script Lachesis.Flow

variable {S : Launches} {D : Setup S} {x : Grad} {t : S.Thread}
  {u : Nat → Told} {v : Nat → Pick} {b : Regs} {l : List Record}
  {endLog : List Record → Prop} {line : Nat → Flow.Line} {N m : Nat}

def outputLog (D : Setup S) (x : Grad) (t : S.Thread) (u : Nat → Told) (v : Nat → Pick) :=
  sent D x t u v 15 ++ (leading D x t u v ++ reloads t u 15)

theorem output_order (D : Setup S) (x : Grad) (t : S.Thread) :
    outputs D x t = branch D x t 0 ++ (rest D x t 15 ++ [.exit]) := by
  have eq : List.range 16 = 0 :: (List.range 15).map (·+1) := by decide
  rw [outputs,eq,List.flatMap_cons,List.append_assoc,List.flatMap_map]
  rfl

theorem output_walk (h : Active D x t) (tx : OfText (S.prog.env t) line N 0)
    (code : Head x line (beginPC x) (stop x)) (lines : Packets x line N)
    (a : Outputs D x t u v b)
    (close : ∀ u' v', endLog (exitRecord :: (outputLog D x t u' v' ++ l))) :
    (script D x t endLog).Walk t (fun _ => True) 161 (beginPC x) m b (outputs D x t)
      (reloads t u 15 ++ l) := by
  have size : beginPC x + 9 = nextPC x 1 := by cases x <;> rfl
  have room : beginPC x + 9 ≤ N := by
    have hl := lines.room
    rw [size]
    unfold nextPC at *; omega
  rw [output_order]
  refine code.run (n:=152) h tx room le_rfl a ?_
  intro u' v' z agree hz
  have q : reloads t u 15 = reloads t u' 15 := by
    unfold reloads
    congr 1
    exact List.map_congr_left fun j _ => by rw [agree _ (Nat.succ_pos j)]
  rw [size,q]
  refine lines.run (n:=2) (k:=15) h tx hz (by decide) ?_
  intro z' _
  exact Script.exit tx (Nat.blt_eq.mpr lines.room) lines.last rfl rfl trivial
    (by simpa only [script,outputLog,List.append_assoc] using close u' v')

end Lachesis.Backward.Post
#print axioms Lachesis.Backward.Post.output_walk
