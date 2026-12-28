import Kernels.FA4Backward.Main.ComputeRun
import Kernels.FA4Backward.Main.LoadRun
import Kernels.FA4Backward.Main.IssuerRun
import Kernels.FA4Backward.Main.ReduceWalk

/-! # The main launch, on every thread of every admitted block

One dispatch chooses the instruction path. The three roles that
produce data retain all of their choices in the recorded actions.
Only the two reduction roles need a separate end condition. -/

namespace Lachesis.Backward.Main
open Front Setup Script Lachesis.Flow

variable {S : Launches} {D : Setup S} {t u : S.Thread}
set_option maxRecDepth 16384
set_option maxHeartbeats 1600000

def role (D : Setup S) (t : S.Thread) : List Act :=
  if warp t < 4 then Reduce.program D t
  else if warp t < 12 then Compute.program D t
  else if warp t = 12 then Issuer.program D t
  else if warp t = 13 then Load.program D t ++ [fixed exitRecord]
  else if warp t = 14 then Relay.program D t ++ [fixed exitRecord]
  else [fixed exitRecord]

def actions (D : Setup S) (t : S.Thread) := prologue D t ++ firstAction t :: role D t

def finish (D : Setup S) (t : S.Thread) :=
  if warp t < 4 then Reduce.finish D t
  else if warp t < 12 then Compute.finish D t
  else fun _ => True

theorem issuer_path (D : Setup S) (hw : warp t = 12) :
    actions D t = prologue D t ++ firstAction t :: Issuer.program D t := by
  simp only [actions,role,hw,show ¬12<4 by decide,lt_self_iff_false,↓reduceIte]

theorem body (h : Active D t) :
    ∃ n, Body D t n (rolePC (warp t)) (role D t) (finish D t) := by
  unfold rolePC role finish
  have hi := h.warps
  by_cases a : warp t < 4
  · rw [ite_eq_left a,ite_eq_left a,ite_eq_left a]
    exact ⟨_,Reduce.walk h a⟩
  simp only [ite_eq_right a]
  by_cases b : warp t < 12
  · simp only [ite_eq_left b]
    exact ⟨_,Compute.walk h (by omega)⟩
  simp only [ite_eq_right b]
  by_cases c : warp t = 12
  · simp only [ite_eq_left c]
    exact ⟨_,Issuer.body h c⟩
  simp only [ite_eq_right c]
  by_cases d : warp t = 13
  · simp only [ite_eq_left d]
    exact ⟨_,Load.body h d⟩
  simp only [ite_eq_right d]
  by_cases e : warp t = 14
  · simp only [ite_eq_left e]
    exact ⟨_,relay h e⟩
  simp only [ite_eq_right e]
  exact ⟨_,spare h (by omega)⟩

theorem walk (h : Active D t) :
    ∃ n, Sim (S.prog.env t) (fun _ _ => True) ((script t (finish D t)).plan t) n
      (S.prog.env t).start (actions D t,[]) := by
  obtain ⟨n,pr⟩ := body h
  exact ⟨_,dispatch h pr⟩

end Lachesis.Backward.Main
#print axioms Lachesis.Backward.Main.walk
