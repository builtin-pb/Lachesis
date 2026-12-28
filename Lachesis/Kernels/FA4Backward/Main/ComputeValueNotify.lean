import Kernels.FA4Backward.Main.ComputeValueArrive
import Kernels.FA4Backward.Main.ComputeValueNotice
import Kernels.FA4Backward.Bounded

/-! # Acknowledging a multicast at either of its two destinations

The test at positive phase i+1 acknowledges the commit of turn i.
Use its own acquiring stage and the following after-fence in each
receiver. The two rank signals are distinguished by their units. -/

namespace Lachesis.Backward.Main.Pulse
open Front Setup Script Exec

set_option maxHeartbeats 1400000
set_option maxRecDepth 12288

variable {S : Launches} {D : Setup S} {H : History S}
  {pos : S.Thread → Nat → Nat} {P : Ring.Plan Word H.E}
  {t u : S.Thread} {p j n k m i : Nat} {v : Told} {f : Nat → Nat}

structure Evidence (D : Setup S) (H : History S) (pos : S.Thread → Nat → Nat)
    (P : Ring.Plan Word H.E) : Prop where
  emb : ∀ ⦃t⦄, Active D t →
    (schedule (actions D) (finish D) t).Embedding H t (actions D t) (pos t)
  sent : ∀ ⦃w i k e⦄, Arr D H pos w i k e → P.arr w i k e
  checked : ∀ ⦃w i e⦄, Wait D H pos w i e → P.wait w i e
  proto : P.Protocol Word.mode H.X

theorem multicast_events (all : S.prog.Executes H.runs H.X)
    (hr : (H.runs t)[n]? = some (reported t p v)) (hj : j < 2) :
    ∃ o e, H.X.ev o = .own t (t,n) 0 (.issue .commit) ∧
      H.X.ev e = .unit o (.signal (sharedBytes (block t+j) p 8) (.mb 1 0) (v.unit j 0)) := by
  have own : ownAt H.runs t n 0 j = some (.issue .commit) := by
    rw [ownAt,hr]
    interval_cases j <;> rfl
  have part : ((reported t p v).unit[j]?).bind (·[0]?) =
      some (.signal (sharedBytes (block t+j) p 8) (.mb 1 0) (v.unit j 0)) := by
    interval_cases j <;> rfl
  obtain ⟨e,o,⟨fp,op⟩,ev,iss,_,eq⟩ := all.unit_event hr part own
  cases op <;> simp [Access.signal,Op.mapR] at eq
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := eq
  exact ⟨o,e,iss,ev⟩

theorem Evidence.acquire (path : Evidence D H pos P) (all : S.prog.Executes H.runs H.X)
    (hc : S.prog.Complete H.runs) (hu : Active D u)
    (port : p ∈ offsets) (test : Series D u p f (i+1))
    (after : (actions D u)[k]? = some Issuer.after) :
    ∃ q z b, H.X.ev q = .own u (u,pos u (f (i+1))) 1
        (.acc ⟨sharedBytes (block u) p 8,
          .read (.strong (pollOrder p) .cluster) (.wait (.parity ((i+1)%2 == 0))) z⟩) ∧
      P.wait (.mb (block u) p) (i+1) q ∧
      H.X.ev b = .own u (u,pos u k) 0 (.fence .tcAfter) := by
  obtain ⟨_,_,run⟩ := (path.emb hu).finish (Main.complete all hc hu)
  obtain ⟨_,_,hr,form,_⟩ := run.lookup_action test.hit
  obtain ⟨v,rfl⟩ := form.1.1
  have poll : ownAt H.runs u (pos u (f (i+1))) 1 0 =
      some (.acc ⟨sharedBytes (block u) p 8,
        .read (.strong (pollOrder p) .cluster) (.wait (.parity ((i+1)%2 == 0))) (v.own 1)⟩) := by
    rw [ownAt,hr]; rfl
  obtain ⟨q,hq⟩ := all.own_event poll
  obtain ⟨_,_,hz,sh,_⟩ := run.lookup_action after
  obtain rfl := sh.1.1
  have fence : ownAt H.runs u (pos u k) 0 0 = some (.fence .tcAfter) := by
    rw [ownAt,hz]; rfl
  obtain ⟨b,hb⟩ := all.own_event fence
  exact ⟨q,v.own 1,b,hq,path.checked ⟨u,p,f,_,hu,port,test,rfl,hq⟩,hb⟩

theorem Evidence.notice (path : Evidence D H pos P) (all : S.prog.Executes H.runs H.X)
    (hc : S.prog.Complete H.runs) (hu : Active D u)
    (rank : block u = block t+j) (hj : j < 2)
    (s : Ticket D t p (block u) i 0) (even : block t%2 = 0)
    (dest : p ∈ [64,80,112,120,144,336])
    (commit : (actions D t)[sendAt D t p i 0]? = some (.commitBoth t p))
    (test : Series D u p f (i+1))
    (after : (actions D u)[k]? = some Issuer.after)
    (earlier : n < pos t (sendAt D t p i 0))
    (later : f (i+1) < k) (ready : pos u k < m) :
    Issuer.Notice H P t n u m p i := by
  obtain ⟨_,_,run⟩ := (path.emb s.active).finish (Main.complete all hc s.active)
  obtain ⟨_,_,hr,form,_⟩ := run.lookup_action commit
  obtain ⟨v,rfl⟩ := form.1.1
  obtain ⟨o,e,own,ev⟩ := multicast_events all hr hj
  rw [← rank] at ev
  obtain ⟨q,z,b,hq,tested,hb⟩ := path.acquire all hc hu s.port test after
  exact ⟨_,o,e,_,_,q,z,_,b,own,earlier,ev,
    path.sent (s.committed dest even (path.emb s.active) hr own ev),
    hq,tested,hb,(path.emb hu).mono later,ready⟩

end Lachesis.Backward.Main.Pulse
#print axioms Lachesis.Backward.Main.Pulse.Evidence.notice
