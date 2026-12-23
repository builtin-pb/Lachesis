import Proofs.Snapshot.Fp8Gemm.Iterations.Load
import Proofs.Snapshot.Shared.Project.Finish
import Proofs.Snapshot.Fp8Gemm.Prologue.Path

/-! # Both transfer loops at every visit, including early stops -/
namespace Lachesis.Gemm.Iterations
open Front Project Flow Scheduler Reader

variable {ℓ : KLaunch} {a b c : Nat} {E : Type}
  {runs : Thread ℓ → List (StepOut Loc)}
  {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {t : Thread ℓ} {l : Fin 32}
  {n i j k : Nat}

namespace Load

variable {h : Host ℓ program a b c} (v : View h runs G)
local notation "X" => v.run t
local notation "L" => List.length (runs t)
local notation "A" => v.head t

open Trace
variable {m p : Nat}

private theorem body (role : View.assigned t .loader) (seen : Present v t)
    (le : v.entry t ≤ L) (hi : i ≤ (v.book t).last) :
    (X).Score (A i) (A (i+1)) (meetings ℓ) := by
  obtain ⟨k,_,_,path,_,_,_,_,before⟩ := passes v (current v role seen hi)
  obtain ⟨q,eq,back,l,prior⟩ := v.boundary t role hi le
  rw [eq]
  exact before.complete path l back prior last sync backedge

set_option maxRecDepth 64000 in
set_option maxHeartbeats 3000000 in
private theorem drain :
    ((program.body.drop 644).take 70).all (fun line => line.2.mask.isNone) := by
  by_reduction

private theorem finish (role : View.assigned t .loader) (le : v.entry t ≤ L) :
    let j := A ((v.book t).last + 1)
    (X).Score j (max j L) [] := by
  intro j
  refine Score.skip (le_max_left ..) ?_
  intro k lo _ live
  obtain ⟨_,s,_⟩ := v.turns t role le
  have hi : 643 < ((X).st j).pc := by
    have arrived := s.visits.exit (lo.trans live.le)
    change ((X).st j).pc = 644 at arrived
    omega
  have past : 643 < ((X).st k).pc :=
    (X).past_head (Reader.separated .loader).2.1 hi lo live.le
  obtain ⟨_,g⟩ := (v.log t).chose
  unfold View.assigned at role
  rw [role] at g
  obtain ⟨z,path,b,_,bd,last,pc⟩ := g.body
  rcases le_or_gt k z with done|after
  · have low := (v.lower t ((v.book t).last+1)).trans lo
    have upper : ((X).st k).pc ≤ 713 := by
      rcases done.eq_or_lt with rfl|lt
      · exact (path.endAt live.le).le
      exact (path.inside low lt live.le).2.le
    obtain ⟨a,o,site,_⟩ := ((X).step (List.getElem?_eq_getElem live)).frame
    change program.body[_]? = _ at site
    have mem : (a,o) ∈ (program.body.drop 644).take 70 := by
      apply List.mem_of_getElem? (i := ((X).st k).pc-644)
      rw [List.getElem?_take_of_lt (by omega),List.getElem?_drop,Nat.add_sub_of_le past,site]
    have plain : o.mask = none := Option.isNone_iff_eq_none.mp (List.all_eq_true.mp drain _ mem)
    change Trace.meeting program.body _ = false
    simp [Trace.meeting,site,plain]
  have := last.limit
  obtain rfl : k = b := by omega
  change Trace.meeting program.body _ = false
  simp [Trace.meeting,pc live.le,Scheduler.exit_line,Instr.mask]

theorem perform (role : View.assigned t .loader) (seen : Present v t)
    (f : Frontier (X) p 372 m 2) (live : p < L) :
    ∃ b, L ≤ b ∧ (X).Score p b (blocks (meetings ℓ) ((v.book t).last+1)) := by
  obtain ⟨q,g⟩ := (v.log t).chose
  obtain rfl := g.arrives f live
  unfold View.assigned at role
  rw [role] at g
  have index : v.entry t = p+1 := g.index
  have le : v.entry t ≤ L := by omega
  obtain ⟨_,s,_⟩ := v.turns t (d := .loader) role le
  have pre : (X).Passage p (v.entry t) 372 373 := by
    rw [index]
    exact Trace.Passage.single (fun _ => (f.active live).1)
      (fun h => by rw [← index]; exact g.first le)
  have pre' : (X).Passage (v.entry t) (A 0) 373 410 := s.setup
  have a := Score.of_passage (pre.join pre') (fun _ => (f.active live).1) enter
  have visits := Score.repeatVisits (n := (v.book t).last+1) (atStep := A)
    (fun i hi => body v role seen le (i := i) (Nat.le_of_lt_succ hi))
  have path := (a.join visits).join (finish v role le)
  rw [List.nil_append,List.append_nil] at path
  exact ⟨_,le_max_right ..,path⟩

end Load

end Lachesis.Gemm.Iterations
