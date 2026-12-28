import Kernels.FA4Backward.Main.LoadReadSignal
import Kernels.FA4Backward.Main.ReductionSource

/-! # Publication of a 512-byte statistics transfer

The read of four or eight shared bytes is an ordinary operation
in the same thread as the CTA-scope wait. The completion of the
copy publishes its data across the asynchronous proxy.
-/

namespace Lachesis.Backward.Main.Load
open Front Setup Exec
open FA4Causal (sm sm_eq)

set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

variable {S : Launches} {D : Setup S} {H : History S}
    {t u : S.Thread} {o s q r w e : H.E} {n p a b k d l j : Nat}
    {v z y : Val} {odd : Bool} {W : Type} {P : Ring.Plan W H.E}
    {mode : W → Nat → Ring.Mode} {word : W} {m phase slot : Nat}

theorem stat_publish (ht : Active D t) (cta : block u = block t)
    (own : H.X.ev o = .own u (u,n) 0 (.issue .bulkMb))
    (copy : H.X.ev w = .unit o ⟨sharedBytes (block u) p 512,.copy e⟩)
    (sig : H.X.ev s = .unit o (.signal (sharedBytes (block u) b 8) (.mb 0 (-512)) v))
    (wait : H.X.ev q = .own t (t,k) 1 (.acc ⟨sharedBytes (block t) b 8,
      .read (.strong .acquire .cta) (.wait (.parity odd)) z⟩))
    (read : H.X.ev r = .own t (t,d) j (.acc ⟨sharedBytes (block t) a l,
      .read .weak .ret y⟩))
    (pos : 0 < l) (kd : k < d)
    (proto : P.Protocol mode H.X) (pay : P.arr word phase slot s)
    (ask : P.wait word m q) (prior : phase < m) : H.X.Cause w r := by
  classical
  have atWait := wait
  rw [← cta] at atWait
  obtain ⟨heard,ms,_⟩ := completion ht cta own sig atWait proto pay ask prior
  have cpo := CausalPo.ordinary (H.po wait read (.inl kd))
    (by simp [tcgen05,wait]) (by simp [tcgen05,read])
  obtain ⟨bulk,finish⟩ := Copy.unit_completes own rfl copy rfl sig rfl
  have dom (z : Place) (hz : z ∈ sharedBytes (block u) p 512) :
      ∃ i, z = (some 1,sm (block u) i) := by
    obtain ⟨i,_,eq⟩ := mem_sharedBytes.mp hz
    exact ⟨_,eq.symm⟩
  obtain ⟨_,wa,off⟩ := shared_unit D own copy dom
    (List.ne_nil_of_mem (List.mem_of_getElem? (sharedBytes_get (c:=block u) (p:=p)
      (show 0 < 512 by decide))))
  have ra : H.X.address r = some 0 := by
    rw [Exec.address_own read]
    change S.host.address (sharedBytes (block t) a l) = some 0
    cases l
    · omega
    rw [sharedBytes,List.range_succ_eq_map,List.map_cons]
    exact Launches.address_own (by simp [sm_eq]) _
  refine bulk_publishes H.ok bulk ?_ finish ?_ heard ms wait ?_ cpo (proxy_own read)
    (wa.trans ra.symm)
  · intro i x ev
    rw [(Event.unit.inj (ev.symm.trans copy)).2]
    exact off
  · simp [rel,acc?,sig,Access.signal,Op.rel]
  simp [acq,acc?,wait,Op.acq]

end Lachesis.Backward.Main.Load
#print axioms Lachesis.Backward.Main.Load.stat_publish
