import Kernels.FA4Backward.Main.ForwardQuery
import Kernels.FA4Backward.Main.ForwardIssuer
import Kernels.FA4Backward.Main.ForwardCompute
import Kernels.FA4Backward.Main.ForwardCeiling
import Kernels.FA4Backward.Main.LifeWait

/-! # No skipped window on the eleven repeated internal words

A full phase beyond a stalled test would require a later election
or other collective by this very warp. The sender may be a different
lane and the report may have come from a different CTA. -/

namespace Lachesis.Backward.Main.Forward
open Front Setup Script Exec Pulse

set_option maxRecDepth 16384
set_option maxHeartbeats 1450000

variable {S : Launches} {D : Setup S} {σ : Stall S} {t u : S.Thread}
  {pos : S.Thread → Nat → Nat} {i j k n p q c m : Nat}

def checkAt (D : Setup S) (t : S.Thread) (p m : Nat) :=
  match p with
  | 64 => sAt D t m
  | 80 => dpAt D t m
  | 104 => dsAt D t m
  | 144 => (reduceBook D t).baseAt (m-1)
  | 336 => at336 D t m
  | 344 => (relayBook D t).baseAt (m-1)
  | 72 => at72 D t m
  | 88 => at88 D t m
  | 96 => at96 D t m
  | 352 => at352 D t m
  | _ => at152 D t m

theorem Circuit.edge (path : Circuit t p m q c i k)
    (sw : SameWarp t u) (site : Site D u q c i k) (hi : m < work D t) :
    Named.slot D t (checkAt D t p m) < Named.slot D u (sendAt D u q i k) := by
  have el := site.laneEq
  cases path with
  | score _ hw => exact score_edge sw hw (by omega) _
  | grad _ hw => exact grad_edge sw hw (by omega) _
  | query _ hw => exact reduce_edge D sw hw (by omega) _
  | relay _ hw => exact relay_edge D sw hw hi
  | home _ hw => exact home_edge D sw hw hi el
  | exchange _ hw => exact exchange_edge sw hw hi _
  | scoreFree _ hw => exact score_free sw hw hi el
  | gradFree _ hw => exact grad_free sw hw hi el
  | queryFree _ hw => exact query_free sw hw hi el
  | localDS _ hw => exact local_edge sw hw hi el
  | remoteDS _ hw => exact remote_edge sw hw hi el

theorem Circuit.last (path : Circuit t p m q c i k)
    (full : (plan D σ.H pos).Full Word.mode (.mb (block t) p) m) :
    m < work D t := by
  have hp : p ∈ Pulse.offsets := by cases path <;> decide
  have pos : 0 < (Word.mode (.mb (block t) p) m).slots := by
    cases path <;> exact Nat.zero_lt_succ _
  obtain ⟨a,arr⟩ := full _ pos
  obtain ⟨u,y,d,site,eq,_⟩ := plan.pulse hp arr
  obtain ⟨rfl,rfl⟩ := Word.mb.inj eq
  rw [Life.work_eq D site.toSeat.owner]
  have lim := site.turn
  split at lim <;> omega

variable (emb : ∀ t, Active D t →
    (schedule (actions D) (finish D) t).Embedding σ.H t (actions D t) (pos t))

include emb in
theorem pulse_debt (before : σ.Earlier 1) (h : Active D t)
    (path : Circuit t p m q c i k)
    (hit : (actions D t)[checkAt D t p m]? = some (Pulse.poll t p m))
    (cur : Named.Stopped σ D t (pos t) (checkAt D t p m)) :
    ∃ d, d+1 = m ∧ ¬(plan D σ.H pos).Full Word.mode (.mb (block t) p) d := by
  by_contra! complete
  have full := skipped (m:=m) (c:=block t) emb path.src hit cur complete
  have prot := plan.protocol emb (fun _ hu => Cluster.from_embeddings emb hu) σ.sound
  obtain ⟨u,sw,site,pres⟩ := path.selected prot h full
  have poll : PollAt D t (checkAt D t p m) := ⟨_,_,_,_,_,path.src,hit⟩
  exact (path.edge sw site (path.last full)).not_ge (ceiling emb before h poll cur sw pres)

end Lachesis.Backward.Main.Forward
#print axioms Lachesis.Backward.Main.Forward.pulse_debt
