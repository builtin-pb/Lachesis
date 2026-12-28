import Kernels.FA4Backward.Main.Init
import Kernels.FA4Backward.Main.Workgroup

/-! # The common prefix of the four role paths

One cluster round publishes both CTAs' fresh barrier words. Warp
zero elects the initializer and warp thirteen has already elected
the prefetcher. All warps leave the common prefix at PC 131. -/

namespace Lachesis.Backward.Main
open Front Setup Script Lachesis.Flow

set_option maxRecDepth 16384
set_option maxHeartbeats 1800000

variable {S : Launches} {D : Setup S} {t u : S.Thread}

theorem gate_points (p : Prop) [Decidable p] (g : List Act) :
    (gate p g).filterMap point = if p then g.filterMap point else [] := by
  unfold gate
  split <;> rfl

namespace Init

def program (D : Setup S) (t : S.Thread) := init D t ++ meeting t

def meetings (t : S.Thread) := (if warp t = 0 then 1 else 0) + 2

theorem walk (h : Active D t) :
    Span t 73 131 0 2 (startRegs D t) (ready D t) (meetings t) (program D t) :=
  Span.thenDo (prepare h) (publish_all h) (by decide) (by decide)

theorem agree (D : Setup S) (e : SameWarp t u) :
    (program D t).filterMap point = (program D u).filterMap point := by
  simp only [program,init,meeting,seeds,List.filterMap_append,gate_points,
    List.filterMap_cons,List.filterMap_nil,picked,fixed,elect,together,point,ite_self,e.2.2]

end Init

def prologue (D : Setup S) (t : S.Thread) := headerActs t ++ (loader t ++ Init.program D t)

def roleSlot (t : S.Thread) := firstSlot t + Init.meetings t

theorem prologue_agree (D : Setup S) (e : SameWarp t u) :
    (prologue D t).filterMap point = (prologue D u).filterMap point := by
  simp only [prologue,List.filterMap_append,Init.agree D e,headerActs,loader,
    e.2.1,e.2.2,List.filterMap_cons,List.filterMap_nil,point]
  split <;> rfl

theorem opened (h : Active D t) {n : Nat} {f : List Act} {done : List Record → Prop}
    (cont : ∀ l, (script t done).Walk t (round 2) n 131 (roleSlot t) (Init.ready D t) f l) :
    Sim (S.prog.env t) (fun _ _ => True) ((script t done).plan t) (n+133)
      (S.prog.env t).start (prologue D t ++ f,[]) := by
  unfold prologue
  rw [List.append_assoc,List.append_assoc]
  refine begin_main (n:=n+58) h ?_
  intro l
  exact (Init.walk h) cont

end Lachesis.Backward.Main
#print axioms Lachesis.Backward.Main.opened
#print axioms Lachesis.Backward.Main.prologue_agree
