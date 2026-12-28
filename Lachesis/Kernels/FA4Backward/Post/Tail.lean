import Kernels.FA4Backward.Post.Pointer

/-! # Only in-bounds rows issue the final store -/

namespace Lachesis.Backward.Post
open Front Setup Script Lachesis.Flow

variable {S : Launches} (D : Setup S) (x : Grad) (t : S.Thread)
  (u : Nat → Told) (v : Nat → Pick)

def emit (j : Nat) : List Record :=
  if Post.row t j < left D x t then [stored D x t j (vectorValues u v j)] else []

def sent (k : Nat) :=
  ((List.range k).flatMap fun i => emit D x t u v (i+1)).reverse

def rest (k : Nat) := (List.range k).flatMap fun i => branch D x t (i+1)

variable {D x t u v} {b : Regs} {f : List Act} {l : List Record}
  {endLog : List Record → Prop} {line : Nat → Flow.Line} {N pc n j d m : Nat}

set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

theorem Packet.run (h : Active D x t) (tx : OfText (S.prog.env t) line N 0)
    (code : Packet x line j pc d) (space : pc+10 ≤ N)
    (lt : stop x ≤ d) (pos : 0 < j) (hi : j < 16)
    (a : Outputs D x t u v b)
    (cont : ∀ b', Outputs D x t u v b' →
      (script D x t endLog).Walk t (fun _ => True) n (pc+10) m b' f (emit D x t u v j ++ l)) :
    (script D x t endLog).Walk t (fun _ => True) (n+10) pc m b (branch D x t j ++ f) l := by
  obtain ⟨_,_,rem,_,col,y,_,cols,_⟩ := a.lookups
  have low : outputReg x 565 524 < d ∧ outputReg x 437 396 < d ∧ 9 < d := by
    cases x <;> simp only [stop,outputReg,reduceCtorEq,↓reduceIte] at lt ⊢ <;> omega
  refine Go.alu tx (Nat.blt_eq.mpr (by omega)) code.row
    (ns:=[tid t/16,8*j]) (by simp [vals,opd,y]) rfl rfl (h.store_row hi) ?_
  refine Go.alu tx (Nat.blt_eq.mpr (by omega)) code.cmp
    (ns:=[Post.row t j,left D x t]) ?_ rfl rfl (h.store_guard hi).1 ?_
  · simp only [vals,opd,lookup_low low.1,rem]; simp
  by_cases live : Post.row t j < left D x t
  · rw [branch,ite_eq_left live,ite_eq_right pos.ne']
    rw [emit,ite_eq_left live] at cont
    refine Go.past tx (Nat.blt_eq.mpr (by omega)) code.skip
      (w:=ind (left D x t ≤ Post.row t j)) (by simp) (ind_zero (by omega)) ?_
    refine Go.alu tx (Nat.blt_eq.mpr (by omega)) code.col
      (ns:=[column t,128]) ?_ rfl rfl (h.store_guard hi).2 ?_
    · simp only [vals,opd,lookup_low (show outputReg x 437 396 < d+1 by omega),
        lookup_low (show 9 < d+1 by omega),lookup_low low.2.1,lookup_low low.2.2,col,cols]
    refine code.pointer h tx space lt hi live
      (((a.set lt).set (by omega)).set (by omega)) (by simp) ?_
    intro z hz hv
    exact place h tx code.store (by omega) pos hi live hz hv (cont _ hz)
  rw [branch,ite_eq_right live,List.nil_append]
  rw [emit,ite_eq_right live,List.nil_append] at cont
  refine Go.taken tx (Nat.blt_eq.mpr (by omega)) code.skip
    (w:=ind (left D x t ≤ Post.row t j)) (by simp) (by rw [ind_one (by omega)]; decide) ?_
  exact (cont _ ((a.set lt).set (by omega))).mono (by omega)

theorem Packets.run (h : Active D x t) (tx : OfText (S.prog.env t) line N 0)
    (lines : Packets x line N)
    (a : Outputs D x t u v b) {k : Nat} (hk : k ≤ 15)
    (cont : ∀ b', Outputs D x t u v b' →
      (script D x t endLog).Walk t (fun _ => True) n (nextPC x (k+1)) m b' f
        (sent D x t u v k ++ l)) :
    (script D x t endLog).Walk t (fun _ => True) (n+10*k) (nextPC x 1) m b
      (rest D x t k ++ f) l := by
  induction k generalizing n f with
  | zero => exact cont b a
  | succ k ih =>
    have hi : k+1 < 16 := by omega
    have space : nextPC x (k+1)+10 ≤ N := by
      have bound := lines.room
      unfold nextPC at *; omega
    have low : stop x ≤ temp x (k+1) := by
      cases x <;> simp only [stop,temp,outputReg,reduceCtorEq,↓reduceIte] <;> omega
    rw [show rest D x t (k+1) = rest D x t k ++ branch D x t (k+1) by
      simp [rest,List.range_succ],List.append_assoc,show n+10*k.succ = n+10+10*k by omega]
    refine ih (n:=n+10) (by omega) ?_
    intro z hz
    refine (lines.get _ (by omega) hi).run h tx space low (by omega) hi hz ?_
    intro z' hz'
    have step := cont z' hz'
    rw [show nextPC x (k.succ+1) = nextPC x (k+1)+10 by unfold nextPC; omega] at step
    simpa only [sent,List.range_succ,List.flatMap_append,List.flatMap_singleton,
      List.reverse_append,List.append_assoc,
      show (emit D x t u v (k+1)).reverse = emit D x t u v (k+1) by unfold emit; split <;> rfl] using step

end Lachesis.Backward.Post
#print axioms Lachesis.Backward.Post.Packets.run
