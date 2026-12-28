import Kernels.FA4Backward.Main.Cycle
import Kernels.FA4Backward.Main.IssuerOdd

/-! # Warp twelve from dispatch to exit

The odd rank reports its local fills to rank zero. Both ranks join
the allocation operations and the exchange before deallocation. -/

namespace Lachesis.Backward.Main.Issuer
open Front Setup Script Lachesis.Flow Chunks Main.Bundle

variable {S : Launches} {D : Setup S} {t u : S.Thread} {n m : Nat}
  {f : List Act} {done : List Record → Prop} {log : List Record}
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000

def products (D : Setup S) (t : S.Thread) :=
  warm D t ++ waitAt t 320 0 :: (turns D t 0 (more D t) ++ a1446 D t (more D t))

def leg (D : Setup S) (t : S.Thread) :=
  if block t%2 = 0 then products D t else Odd.program D t

def program (D : Setup S) (t : S.Thread) :=
  start t ++ leg D t ++ close t ++ [fixed exitRecord]

def cost (D : Setup S) (t : S.Thread) :=
  max (22+291+439*more D t+46+185) (22+Odd.cost D t)+12

theorem sequence (h : Active D t) (e : block t%2 = 0)
    (cont : ∀ l, (script t done).Walk t (round 2) n 1595 (m+16+30*more D t+25) (held D t) f l) :
    (script t done).Walk t (round 2) (n+291+439*more D t+46+185) 771 m
      (inputs D t) (products D t ++ f) log := by
  unfold products
  rw [List.append_assoc,List.cons_append,List.append_assoc]
  refine Span.run (n:=n+291+439*more D t+46) (s882 h e) ?_
  intro l
  have tail (r : List Record) := s1446 (i:=more D t) (log:=r) (m:=m+16+30*more D t) h e cont
  refine s1068 h e ?_ ?_
  · intro z r
    specialize tail r
    rw [z] at tail ⊢
    exact tail
  intro z r
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero z.ne'
  rw [hk]
  refine loop (i:=0) h e (by omega) ?_
  intro y
  specialize tail y
  rw [hk] at tail ⊢
  exact tail

theorem body (h : Active D t) (hw : warp t = 12) :
    Body D t (cost D t) 759 (program D t) (fun _ => True) := by
  intro l
  have tail (m : Nat) (r : List Record) :
      (script t (fun _ => True)).Walk t (round 2) 22 1595 m (held D t)
        (close t ++ [fixed exitRecord]) r :=
    Span.run (n:=7) (release h) (fun _ => leave h (by omega) trivial)
  simp only [program,List.append_assoc,cost]
  refine acquire h ?_ ?_
  · intro e l
    rw [leg,ite_eq_left e]
    exact (sequence h e (tail _)).mono (le_max_left ..)
  intro o l
  rw [leg,ite_eq_right o]
  exact (Odd.run h o tail).mono (le_max_right ..)

theorem step_agree (D : Setup S) (t u : S.Thread) (i : Nat) :
    (turn D t i).filterMap point = (turn D u i).filterMap point := by
  simp only [turn,a1114,a1208,a1398,waitAt,after,a1117,aK,a1210,a1404,a1280,
    score,kv,report,picked,List.filterMap_append,gate_points,List.filterMap_cons,
    List.filterMap_nil,dq_points,eight_points,Act.poll,Act.commitBoth,fixed,elect,
    together,point,ite_self]

theorem agree (D : Setup S) (e : SameWarp t u) :
    (program D t).filterMap point = (program D u).filterMap point := by
  have count : more D t = more D u := by unfold more; rw [work_eq D e.2.1]
  have same : (turns D t 0 (more D u)).filterMap point =
      (turns D u 0 (more D u)).filterMap point := by
    unfold turns
    induction List.range' 0 (more D u) with
    | nil => rfl
    | cons i l ih => simp only [List.flatMap_cons,List.filterMap_append,step_agree D t u i,ih]
  have middle : (leg D t).filterMap point = (leg D u).filterMap point := by
    unfold leg
    rw [e.2.1]
    split
    · simp only [products,List.filterMap_append,List.filterMap_cons,count,same]
      simp only [warm,a1446,a887,a960,a1026,aK,a1507,waitAt,after,score,kv,report,picked,
        List.filterMap_append,gate_points,List.filterMap_cons,List.filterMap_nil,
        dq_points,eight_points,Act.poll,Act.commitBoth,fixed,elect,together]
      simp only [point,ite_self] <;> rfl
    exact Odd.agree D e
  simp only [program,List.filterMap_append,middle]
  simp only [start,close,after,List.filterMap_cons,List.filterMap_nil,
    Act.poll,Act.barrier,Act.signal,Act.alloc,Act.dealloc,Act.relinquish,Alloc.request,
    fixed,point,base,e.2.1]

end Lachesis.Backward.Main.Issuer
#print axioms Lachesis.Backward.Main.Issuer.body
#print axioms Lachesis.Backward.Main.Issuer.agree
