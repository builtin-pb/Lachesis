import Kernels.SparseAttention.GuideOutput
import Kernels.SparseAttention.GuideInput
import Kernels.SparseAttention.GuideScale
import Kernels.SparseAttention.StartPath

/-! # Meetings across tile and row boundaries

Both optional load sequences consult the ballot at the position reached
by this warp. The number of meetings therefore depends on earlier answers.
Only the row boundary advances the scheduler receipt counter. -/

namespace Lachesis.SparseAttention.History
open Front Warp CLC

variable {k : KLaunch} {d : KDecoded} {t : Thread k} {H : History k d}
    {m p r i j x y z I s : Nat} {q : Tree} {cs : List Call}

noncomputable def loopCalls (H : History k d) (c w : Nat) : Nat → Nat → Nat → List Call
  | _,0,m => .fixed 1129 Bar.all.id.val :: ⟨1201,none⟩ ::
      batches w (H.ballot c w (m+1)) (List.range 4)
  | j,s+1,m =>
    let us := H.tileCalls c w m j
    us ++ loopCalls H c w (j+1) s (m+us.length)

theorem Ready.loop (more : H.Ready t (m+(H.loopCalls t.1 (wp t) j s m).length) p cs q) :
    H.Ready t m p (H.loopCalls t.1 (wp t) j s m ++ cs)
      (Tree.softTiles t r (fun u v w =>
        Tree.softFinish t r p u v w fun live a =>
          Tree.output t r (I+tiles k r-1) live a q) i j s x y z) := by
  induction s generalizing m i j x y z with
  | zero =>
    rw [Tree.softTiles, loopCalls,List.cons_append,List.cons_append]
    refine finish fun _ => output ?_
    rw [loopCalls,List.length_cons,List.length_cons,
      show ∀ n, m+(n+1+1) = m+2+n by omega] at more
    exact more
  | succ s ih =>
    rw [Tree.softTiles,loopCalls,List.append_assoc]
    refine tile fun _ _ _ => ih ?_
    rw [loopCalls,List.length_append,← Nat.add_assoc] at more
    exact more

noncomputable def rowCalls (H : History k d) (c w : Nat) : Nat → Nat → List Nat → List Call
  | _,_,[] => if w = 3 then [.fixed 2150 (Nat.pair 512 0)] else []
  | r,m,raw::xs =>
    let us := H.loopCalls c w 0 (tiles k r) m
    us ++ rowCalls H c w ((clcAnswer k.clusters raw).bind id |>.getD 0) (m+us.length) xs

theorem Ready.drain (more : H.Ready t m p cs q) : H.Ready t m p cs (Tree.drain q) :=
  record (fun _ => ⟨by simp,rfl,rfl⟩) more

theorem Ready.softExit : H.Ready t m p (H.rowCalls t.1 (wp t) r m []) (Tree.softExit t) := by
  rw [rowCalls,Tree.softExit]
  apply drain
  split
  · refine uniform (fun _ heard => arg_agrees heard (fun _ _ e => congrArg Offer.arg e)) ?_ exit
    intro u v
    split <;> rfl
  · exact exit

theorem Ready.rows {xs : List Nat} (jobs : Jobs k r xs) (hr : r < rows k)
    (suffix : ∀ j, (tasks k H.runs t.1)[p+j]? = xs[j]?) :
    H.Ready t m p (H.rowCalls t.1 (wp t) r m xs) (Tree.softRows t r p I xs) := by
  induction jobs generalizing p I m with
  | stop =>
    rw [Tree.softRows,rowCalls,Tree.softRow,Tree.softCount]
    exact param (length H.started hr (drain (arrive (loop (reply H.started (suffix 0) softExit)))))
  | @next r raw j rest width ans valid tail ih =>
    rw [Tree.softRows,rowCalls,Tree.softRow,Tree.softCount]
    refine param (length H.started hr (drain (arrive (loop (reply H.started (suffix 0) ?_)))))
    rw [ans]
    refine ih valid ?_
    intro l
    rw [show p+1+l = p+(l+1) by omega,suffix]
    rfl

theorem Ready.soft : H.Ready t m 0
    (H.rowCalls t.1 (wp t) t.1 m (tasks k H.runs t.1)) (Tree.soft t (tasks k H.runs t.1)) :=
  param (rows (H.setup.tasks_jobs H.issued.2.2 t.1) (H.setup.cta t) fun j => by simp)

end Lachesis.SparseAttention.History
