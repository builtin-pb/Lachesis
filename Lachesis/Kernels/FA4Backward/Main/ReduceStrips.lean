import Kernels.FA4Backward.Main.ReduceIssue

/-! # All eight dQ strips in one iteration

The first five joins recompute the predicate for the next warp-zero
branch. The final three reuse register 2923. The trace accounts for
every record, with one extra meeting per strip in warp zero only.
-/

namespace Lachesis.Backward.Main.Reduce
open Front Setup Script Lachesis.Flow Chunks

set_option maxHeartbeats 2000000
set_option maxRecDepth 16384

variable {S : Launches} {D : Setup S} {t : S.Thread}
  {n m i j k : Nat} {f : List Act} {done : List Record → Prop}
  {log : List Record} {p : Fragment}

def barPC (j : Nat) := if j < 5 then joinPC j+1 else joinPC j

private theorem prepareNext (h : Active D t) (hj : j < 8)
    (cont : (script t done).Walk t (round 2) n (barPC j) m (carried D t i p (j+1)) f log) :
    (script t done).Walk t (round 2) (n+1) (joinPC j) m (carried D t i p j) f log := by
  by_cases cmp : j < 5
  · have text : joinPC j < 3164 ∧ backward.line (joinPC j) =
        (none,.alu (.setp .ne 32 false) (testReg (j+1)) [.reg 2689,.imm 0]) := by
      interval_cases j <;> exact ⟨by decide,rfl⟩
    have arg : vals (block t%2*PTX.ctaSharedWindow) (carried D t i p j)
         [.reg 2689,.imm 0] = some [warp t,0] := by interval_cases j <;> rfl
    refine Go.alu h.text (Nat.blt_eq.mpr text.1) text.2 arg rfl rfl
      (h.warp_ne (p:=0) (by decide)) ?_
    have le : testReg j + 1 + (if j = 0 then 16 else 0) ≤ testReg (j+1) := by
      interval_cases j <;> decide
    have old := (carried_live D t i p j).drop le (ind (warp t ≠ 0))
    rw [barPC,ite_eq_left cmp] at cont
    exact Go.sel (b':=carried D t i p (j+1)) ⟨by simp,old.2⟩ cont
  have same : testReg (j+1) = testReg j := by interval_cases j <;> rfl
  rw [barPC,ite_eq_right cmp,carried,same] at cont
  exact cont.mono (by omega)

def strip (D : Setup S) (t : S.Thread) (i j : Nat) :=
  writes4 t j ++ issueActs D t i j ++ [arrive4 t (barPC j)]

def stripLog (D : Setup S) (t : S.Thread) (i j m : Nat) (p : Fragment) (u v w y : Told)
    (log : List Record) :=
  sync4 t (afterIssue t (m+1)) (barPC j) y ::
    issueLog D t (m+1) i j v w (writeLog t j m p u log)

theorem one (h : Active D t) (hw : warp t < 4) (hi : i < work D t) (hj : j < 8)
    (cont : ∀ u v w y, (script t done).Walk t (round 2) n (site (j+1))
      (afterIssue t (m+1)+1) (inputRegs D t i p (j+1)) f (stripLog D t i j m p u v w y log)) :
    (script t done).Walk t (round 2) (n+22) (site j) m (inputRegs D t i p j)
      (strip D t i j++f) log := by
  have lines : barPC j < 3164 ∧ barPC j+1 = site (j+1) ∧
      backward.line (barPC j) = (none,.bar (.imm 4) (.imm 128) .sync) := by
    interval_cases j <;> exact ⟨by decide,rfl,rfl⟩
  rw [strip,List.append_assoc,List.append_assoc]
  refine spillPair h hw hi hj ?_
  intro u
  refine send h hi hj ?_
  intro v w
  refine prepareNext h hj ?_
  refine barrier h (Nat.blt_eq.mpr lines.1) lines.2.2 rfl ?_
  intro y
  rw [lines.2.1]
  exact cont u v w y

inductive Staged (D : Setup S) (t : S.Thread) (i : Nat) (p : Fragment) (m₀ : Nat) (l : List Record) :
    Nat → Nat → List Record → Prop
  | empty : Staged D t i p m₀ l 0 m₀ l
  | record {j m : Nat} {log : List Record} (prev : Staged D t i p m₀ l j m log) (u v w y : Told) :
      Staged D t i p m₀ l (j+1) (afterIssue t (m+1)+1) (stripLog D t i j m p u v w y log)

def strips (D : Setup S) (t : S.Thread) (i j k : Nat) :=
  (List.range' j k).flatMap (strip D t i)

theorem all (h : Active D t) (hw : warp t < 4) (hi : i < work D t)
    {m₀ : Nat} {l : List Record} (hj : j+k = 8) (prev : Staged D t i p m₀ l j m log)
    (cont : ∀ m' l', Staged D t i p m₀ l 8 m' l' →
      (script t done).Walk t (round 2) n 3151 m' (frame D t i) f l') :
    (script t done).Walk t (round 2) (n+22*k) (site j) m (inputRegs D t i p j)
      (strips D t i j k++f) log := by
  induction k generalizing j m log with
  | zero =>
    have eq : j = 8 := by omega
    subst j
    exact Go.sel (restore (frame_live D t i) (args:=[]) True.intro 34 rfl rfl) (cont _ _ prev)
  | succ k ih =>
    have step : strips D t i j (k+1) = strip D t i j ++ strips D t i (j+1) k := by
      simp only [strips,List.range'_succ,List.flatMap_cons]
    rw [step,List.append_assoc,show n+22*(k+1) = n+22*k+22 by omega]
    refine one h hw hi (by omega) ?_
    intro u v w y
    exact ih (j:=j+1) (by omega) (.record prev u v w y)

theorem packets (h : Active D t) (hw : warp t < 4) (hi : i < work D t)
    (cont : ∀ m' l', Staged D t i p m log 8 m' l' →
      (script t done).Walk t (round 2) n 3151 m' (frame D t i) f l') :
    (script t done).Walk t (round 2) (n+176) 2993 m (first D t i p)
      (strips D t i 0 8++f) log :=
  all (k:=8) (j:=0) h hw hi rfl .empty cont

end Lachesis.Backward.Main.Reduce
#print axioms Lachesis.Backward.Main.Reduce.packets
