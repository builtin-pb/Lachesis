import Kernels.FA4Backward.Main.MeetingSafe
import Kernels.FA4Backward.Pre.SafeWait
import Kernels.FA4Backward.Pre.SafeAnswer

/-! # Warp arrivals in the done restriction

Every collective before the pending instruction contributes its lane.
A pending wait may be the instruction's own meeting wait, an allocator
wait, a CTA barrier wait or a cluster wait. Each case already contributes
its lane even if the record is only partially present. -/

namespace Lachesis.Backward.Main.Meeting
open Front Setup Script Warp Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {S : Launches} {D : Setup S} {σ : Stall S} {t : S.Thread} {b : σ.E}
  {m i k j : Nat} {r : Record} {a : Act} {y : Ev Place}

private theorem one
    (cnt : (schedule (actions D) (finish D) t).meetings a = 1)
    (sh : shape t a m r) :
    ∃ o ins, MeetR r ((S.prog.env t).meet full m) o ins := by
  cases a with
  | localStep | handle => cases cnt
  | broadcast =>
    obtain ⟨_,rfl⟩ := sh
    exact ⟨_,_,0,0,shuffle_head⟩
  | check =>
    obtain ⟨_,h⟩ := sh.2.head
    exact ⟨_,_,h⟩

private theorem clean (hr : (σ.H.runs t)[i]? = some r) (cov : σ.H.Covered t i) :
    r.fails = false := by
  cases hx : r.fails with
  | false => rfl
  | true =>
    obtain ⟨st,hs,hf⟩ := StepOut.fails_iff.mp hx
    obtain ⟨k,hk⟩ := List.mem_iff_getElem?.mp hs
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hf
    have atJ : ownAt σ.H.runs t i k j = some .fail := by
      rw [ownAt,hr,Option.bind_some,hk,Option.bind_some,hj]
    obtain ⟨e,he⟩ := cov atJ
    exact (σ.clean ⟨e,_,_,_,he⟩).elim

theorem crossed (h : Active D t)
    (past : σ.H.Crossed t (schedule (actions D) (finish D) t) m) :
    σ.H.Arrived t m := by
  obtain ⟨i,r,a,hr,cov,cnt,sh,_⟩ := past
  obtain ⟨o,ins,met⟩ := one cnt sh.1
  have pe : σ.H.Present t i := by
    obtain ⟨k,j,hj⟩ := met
    have atJ : ownAt σ.H.runs t i k j = some (.meet ((S.prog.env t).meet full m) o ins) := by
      rw [ownAt,hr,Option.bind_some,hj]
    obtain ⟨e,he⟩ := cov atJ
    exact ⟨e,_,_,he⟩
  obtain ⟨n,eq,desc⟩ := observed h σ.sound hr pe met
  have : m = n := by
    simp only [shuffle_slot,Prod.mk.injEq,Loc.meet.injEq,true_and] at eq
    exact eq
  subst n
  obtain ⟨st,hs,s,v,hv⟩ := desc.sent (clean (σ:=σ) hr cov)
  obtain ⟨k,hk⟩ := List.mem_iff_getElem?.mp hs
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hv
  have atJ : ownAt σ.H.runs t i k j = some (.acc ⟨[(S.prog.env t).meet full m],
      .rmw s .rendezvousArrive none v⟩) := by
    rw [ownAt,hr,Option.bind_some,hk,Option.bind_some,hj]
  obtain ⟨e,he⟩ := cov atJ
  exact ⟨e,_,_,_,_,he⟩

theorem current (h : Active D t)
    (wait : σ.Waiting t b) (ev : σ.X.ev b = .own t (t,i) k y)
    (hr : (σ.runs t)[i]? = some r) (atJ : (r.own[k]?).bind (·[j]?) = some y)
    (ha : a ∈ actions D t) (sh : shape t a m r)
    (cnt : (schedule (actions D) (finish D) t).meetings a = 1) :
    σ.H.Arrived t m := by
  obtain ⟨_,_,met⟩ := one cnt sh
  have desc := scheduled h ha sh met
  have block := wait.1.2.1
  cases y <;> simp [blocks,acc?,ev] at block
  case acc z =>
    obtain ⟨q,lt,n,s,w,hq⟩ := desc.prior _ _ z atJ block
    have atQ : ownAt σ.runs t i q n = some (.acc ⟨[(S.prog.env t).meet full m],
        .rmw s .rendezvousArrive none w⟩) := by rw [ownAt,hr,Option.bind_some,hq]
    obtain ⟨e,he⟩ := σ.before_wait wait.1 ev (.inr ⟨rfl,lt⟩) atQ
    exact ⟨e,_,_,_,_,he⟩
