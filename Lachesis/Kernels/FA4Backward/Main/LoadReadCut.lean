import Kernels.FA4Backward.Main.LoadReadSpill
import Kernels.FA4Backward.Main.LoadReadPair

/-! # Exact source writes and bulk issue positions -/

namespace Lachesis.Backward.Main.Final
open Front Setup Script

set_option maxRecDepth 14500
set_option maxHeartbeats 900000

variable {S : Launches} {D : Setup S} {t : S.Thread} {s i j k g n pc : Nat}
    {x : Grad} {f l : List Act} {a : Act}

open Load.Feed (prior_get follow_get)

def issueAt (D : Setup S) (t : S.Thread) (x : Grad) (s : Nat) :=
  leftAt D t x s + 3

theorem at_write (D : Setup S) (hw : 4 ≤ warp t ∧ warp t < 12)
    (hx : x ≠ .q) (hs : s < 2) (hk : k < 8) :
    (Main.actions D t)[Load.spillAt D t x s k]? = some (.store4 t (offset t x k)) := by
  obtain ⟨a,b,r,cut⟩ := frame D hw hx hs
  have idx : Load.spillAt D t x s k = (inFront D t x s).length + (k+2) := by
    simp only [front_width,headAt,Load.spillAt,Nat.add_assoc]
  rw [cut,idx]
  iterate 4 apply prior_get
  apply follow_get
  have get : (writes t x)[k]? = some (.store4 t (offset t x k)) := by
    rw [writes,List.getElem?_map,List.getElem?_range hk]; rfl
  exact get

theorem at_issue {a : Act}
    (hw : 4 ≤ warp t ∧ warp t < 12) (hx : x ≠ .q) (hs : s < 2)
    (hit : (issue D t (sendPC x s) x s)[j]? = some a) :
    (Main.actions D t)[leftAt D t x s + 2 + j]? = some a := by
  obtain ⟨w,b,r,cut⟩ := frame D hw hx hs
  have idx : leftAt D t x s + 2 = (inFront D t x s ++
      burst t (loadPC x s) x s ++ syncActs t w).length := by
    rw [List.length_append,List.length_append,front_width,burst_length _ _ _ hs] <;> rfl
  rw [cut,idx]
  exact prior_get (prior_get (follow_get hit))

theorem at_reduce (D : Setup S) (hw : 4 ≤ warp t ∧ warp t < 12)
    (sel : warp t%4 = 0) (el : lane t = leader D t) (hx : x ≠ .q) (hs : s < 2) :
    (Main.actions D t)[issueAt D t x s]? = some (reduce D t x s) := by
  apply at_issue (j:=1) hw hx hs
  simp only [issue,picked,gate,sel,el,↓reduceIte]
  split <;> rfl

theorem at_commit (D : Setup S) (hw : 4 ≤ warp t ∧ warp t < 12)
    (sel : warp t%4 = 0) (el : lane t = leader D t) (hx : x ≠ .q) :
    let j := issueAt D t x 0
    (Main.actions D t)[j+1]? = some (fixed Reduce.commit) ∧
    (Main.actions D t)[j+2]? = some (fixed (Reduce.wait 0)) ∧
    j+2 < rightAt D t x 0 := by
  refine ⟨at_issue (j:=2) hw hx (by decide : 0 < 2) ?_,
    at_issue (j:=3) hw hx (by decide : 0 < 2) ?_,?_⟩
  · simp only [issue,picked,gate,sel,el,true_or,↓reduceIte] <;> rfl
  · simp only [issue,picked,gate,sel,el,true_or,↓reduceIte] <;> rfl
  have span : (issue D t (sendPC x 0) x 0).length = 4 := by
    simp only [issue,picked,gate,sel,el,true_or,↓reduceIte] <;> rfl
  rw [rightAt,span,issueAt]
  omega

end Lachesis.Backward.Main.Final
#print axioms Lachesis.Backward.Main.Final.at_write
