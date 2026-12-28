import Kernels.FA4Backward.Main.MoreAvoid
import Kernels.FA4Backward.Main.ReduceWalk

/-! # Handle census for the dQ warps

The first sync and last arrival use CTA barrier five. Between those
visits, the issuing lane and all its peers use barrier four. The
ready and release words end below byte 288. All four spill buffers
start above the handle, including on their second use in a tile. -/

namespace Lachesis.Backward.Main.Reduce
open Front Setup Script Handle

set_option maxHeartbeats 600000
set_option maxRecDepth 12000

variable {S : Launches} {D : Setup S} {t : S.Thread} {i j pc : Nat}

private theorem reads_outside : ∀ a ∈ loadActs t i, Outside t a := by
  unfold loadActs Issuer.waitAt Issuer.after
  exact cons_outside (poll_outside (by decide)) (cons_outside fence_outside
    (cons_outside tcLoad_outside (one_outside tcLoad_outside)))

private theorem retire_outside : ∀ a ∈ retire D t, Outside t a := by
  unfold retire release Issuer.after
  refine cons_outside tcWait_outside (cons_outside fence_outside
    (cons_outside warpBarrier_outside ?_))
  exact cons_outside fence_outside (cons_outside fence_outside
    (picked_outside (one_outside (signal_outside (by decide)))))

private theorem arrival_outside : Outside t (arrive4 t pc) :=
  bar_outside (bid:=⟨4,by decide⟩) (by decide)

private theorem issue_outside : ∀ a ∈ issueActs D t i j, Outside t a := by
  have bound : 292 ≤ source j := by unfold source; omega
  unfold issueActs copy
  refine gate_outside (append_outside (picked_outside
    (one_outside (cpReduce_outside bound))) ?_)
  exact cons_outside commit_outside (cons_outside wait_outside (one_outside fence_outside))

private theorem strip_outside : ∀ a ∈ strip D t i j, Outside t a := by
  have bound (z : Nat) : 292 ≤ offset t j z := by unfold offset source; omega
  unfold strip writes4
  refine append_outside (append_outside ?_ issue_outside) (one_outside arrival_outside)
  exact cons_outside (store4_outside (bound 0)) (cons_outside (store4_outside (bound 1))
    (cons_outside fence_outside (one_outside arrival_outside)))

private theorem iteration_outside : ∀ a ∈ iteration D t i, Outside t a := by
  unfold iteration strips
  refine append_outside (append_outside reads_outside retire_outside) ?_
  intro a ha
  obtain ⟨j,_,hit⟩ := List.mem_flatMap.mp ha
  exact strip_outside (j:=j) a hit

/-- Remove the entry sync, the last arrival and the exit from the action list. -/
def middle (D : Setup S) (t : S.Thread) :=
  (start t).tail ++ (iterations D t 0 (work D t) ++ (trailer t).dropLast.dropLast)

theorem program_eq (D : Setup S) (t : S.Thread) :
    program D t = .barrier t 2880 5 416 true ::
      (middle D t ++ [.barrier t 3161 5 416 false,fixed exitRecord]) := by
  have tail : (trailer t).dropLast.dropLast ++
      [.barrier t 3161 5 416 false,fixed exitRecord] = trailer t := by
    unfold trailer Main.gate
    split <;> rfl
  rw [middle,List.append_assoc,List.append_assoc,tail]
  rfl

theorem outside (_h : Active D t) (a : Act) (ha : a ∈ middle D t) : Outside t a := by
  suffices ∀ b ∈ middle D t, Outside t b from this a ha
  unfold middle
  refine append_outside ?_ (append_outside ?_ ?_)
  · exact cons_outside broadcast_outside (one_outside broadcast_outside)
  · intro b hb
    unfold iterations at hb
    obtain ⟨i,_,hit⟩ := List.mem_flatMap.mp hb
    exact iteration_outside (i:=i) b hit
  have pair : ∀ b ∈ [arrive4 t 3159,fixed (wait 0)], Outside t b :=
    cons_outside arrival_outside (one_outside wait_outside)
  unfold trailer Main.gate
  split
  · exact cons_outside wait_outside pair
  exact pair

end Lachesis.Backward.Main.Reduce
#print axioms Lachesis.Backward.Main.Reduce.program_eq
#print axioms Lachesis.Backward.Main.Reduce.outside
