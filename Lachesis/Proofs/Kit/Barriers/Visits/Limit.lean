import Proofs.Kit.Warp.Cut
import Proofs.Kit.Barriers.Visits.Boundary
import Proofs.Kit.Barriers.Visits.Fault

/-! # Agreement up to a number of responses

Stop immediately before the next acquire, leaving its result unconstrained.
A fault by the stop can only be a deallocation, since the whole execution
supplies all lanes of each successful warp wait. -/

namespace Lachesis.Flow.Barriers.Mailbox

open Front Walk Prog

variable {ℓ : KLaunch} {d : KDecoded}
  {runs issued : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)}
  {input : Fin ℓ.nctas × Fin ℓ.nthreads → Inputs}
  {w : Nat} {C : Warp.Cert} {stop : Fin ℓ.nctas × Fin ℓ.nthreads → Nat}
  {t u : Fin ℓ.nctas × Fin ℓ.nthreads} {i j m : Nat}

theorem stops (tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t))
    (input : Fin ℓ.nctas × Fin ℓ.nthreads → Inputs) (w m : Nat) :
    ∃ stop : Fin ℓ.nctas × Fin ℓ.nthreads → Nat, (∀ t, stop t ≤ (runs t).length) ∧
      (∀ t, observations tape input w t (stop t) ≤ m) ∧
      (∀ t, stop t = (runs t).length ∨
        observations tape input w t (stop t) ≤ m ∧ m < observations tape input w t (stop t+1)) := by
  let P := fun t i => observations tape input w t i ≤ m
  let k := fun t => Nat.findGreatest (P t) (runs t).length
  have le (t) : k t ≤ (runs t).length := Nat.findGreatest_le _
  have atK (t) : P t (k t) :=
    Nat.findGreatest_spec (P := P t) (Nat.zero_le _) (by simp [P,observations,acquires,contacts])
  refine ⟨k,le,atK,fun t => or_iff_not_imp_left.mpr fun ne => ⟨atK t,?_⟩⟩
  exact lt_of_not_ge (Nat.findGreatest_is_greatest (P := P t)
    (Nat.lt_succ_self (k t)) ((le t).lt_of_ne ne))

theorem at_stop (bound : stop t ≤ (runs t).length)
    (ends : ∀ v, stop v = (runs v).length ∨
      observations tape input w v (stop v) ≤ m ∧ m < observations tape input w v (stop v+1))
    (low : observations tape input w t (runs t).length ≤ m) :
    stop t = (runs t).length := by
  rcases ends t with eq | ⟨_,high⟩
  · exact eq
  by_contra ne
  have h : (runs t).length < stop t+1 :=
    lt_of_not_ge fun le => high.not_ge ((observations_mono tape input w t le).trans low)
  omega


variable {E : Type} {G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E}
    (hr : (ℓ.prog d).Runs runs)
    (ok : Warp.Evidence C replyLoad tape stop (observations tape input w))
    (blk : Warp.Blk ℓ) (check : maskCheck d C)
    (base : ∀ t u, (input t).base = (input u).base)
    (src : ∀ t u, (input t).source = (input u).source)
    (ends : ∀ v, stop v = (runs v).length ∨
      observations tape input w v (stop v) ≤ m ∧ m < observations tape input w v (stop v+1))
    (whole : ℓ.nthreads % 32 = 0)
    (sub : ∀ t, runs t <+: issued t)
    (hl : ∀ t, Prog.Later ((ℓ.prog d).env t) ((ℓ.prog d).env t).start (issued t))
    (met : (ℓ.prog d).Met issued) (he : (ℓ.prog d).Executes issued G) (adm : G.Admitted)

include hr ok blk check base src ends whole sub hl met he adm

theorem fault_at (low : observations tape input w t (runs t).length ≤ m)
    (bad : ((tape t).st (runs t).length).fault = true) :
    ∃ i < (runs t).length, ∃ g a n, d.body[((tape t).st i).pc]? = some (g,.dealloc a n) := by
  cases len : (runs t).length with
  | zero => rw [len,(tape t).start] at bad; contradiction
  | succ i =>
    rw [len] at bad
    have lt : i < (runs t).length := by omega
    have hi := List.getElem?_eq_getElem lt
    have small := (observations_mono tape input w t lt.le).trans low
    have common := ok.common hr.2.1 blk
    obtain ⟨_,_,_,_,own,err⟩ := Warp.fault_cases whole hr (regular_meeting ok.check noMask)
      (fun h h' => by
        obtain ⟨a,b⟩ := peer_before_stop hr ok blk check base src ends small (Warp.visit h) (Warp.visit h')
        exact common.same hr ok.check noMask h h' a b)
      hi ((tape t).step hi) bad
    rcases err with ⟨g,a,n,_,_,_,_,_,_,line,_⟩ | ⟨_,_,_,_,q,wait,missing,_⟩
    · exact ⟨i,by omega,g,a,n,line⟩
    obtain ⟨_,ev⟩ := he.own_event ((ownAt_prefix sub).1 wait)
    have := Warp.instance_full whole hl met he.upTo (Warp.covered he) adm
      ((ownAt_prefix sub).1 own) ev q
    simp [missing] at this

/-- At an omitted meeting the peer can have failed at that count, but
cannot already have passed the next acquire. In either case find the
failed lane's deallocation within the same bound. -/
theorem failed_before
    (limited : ∀ v, observations tape input w v (stop v) ≤ m)
    (progress : ∀ v, observations tape input w v (runs v).length ≤ m →
      ((tape v).st (runs v).length).fault = false →
      NoStep ((ℓ.prog d).env v) ((tape v).st (runs v).length) →
      ∃ g a n, d.body[((tape v).st (runs v).length).pc]? = some (g,.dealloc a n))
    (low : observations tape input w t (runs t).length ≤ m)
    (blocked : Warp.Interrupted tape t) :
    ∃ u : Fin ℓ.nctas × Fin ℓ.nthreads, t.2.val/32 = u.2.val/32 ∧ ∃ i ≤ (runs u).length, observations tape input w u i ≤ m ∧
      ∃ g a n, d.body[((tape u).st i).pc]? = some (g,.dealloc a n) := by
  have failed : ∃ u : Fin ℓ.nctas × Fin ℓ.nthreads, t.2.val/32 = u.2.val/32 ∧ observations tape input w u (runs u).length ≤ m ∧
      NoStep ((ℓ.prog d).env u) ((tape u).st (runs u).length) := by
    rcases blocked with here | ⟨r,z,o,ins,hv,meet,u,cta,warp,stuck,eq⟩
    · exact ⟨t,rfl,low,here⟩
    refine ⟨u,warp,?_,stuck⟩
    by_contra! past
    have cut : stop u < (runs u).length := by
      apply (ok.bound u).lt_of_ne
      intro same
      exact past.not_ge (same ▸ limited u)
    obtain ⟨left,right⟩ := (ends u).resolve_left cut.ne
    exact eq.not_lt (peer_passed hr ok blk check base src cta warp
      (at_stop (ok.bound t) ends low).ge hv meet low cut le_rfl left right)
  obtain ⟨u,warp,bound,stuck⟩ := failed
  cases hf : ((tape u).st (runs u).length).fault with
  | false => exact ⟨u,warp,_,le_rfl,bound,progress u bound hf stuck⟩
  | true =>
    obtain ⟨i,lt,line⟩ := fault_at hr ok blk check base src ends whole sub hl met he adm bound hf
    exact ⟨u,warp,i,lt.le,(observations_mono tape input w u lt.le).trans bound,line⟩

#print axioms failed_before
end Lachesis.Flow.Barriers.Mailbox
