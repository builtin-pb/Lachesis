import Kernels.FA4Backward.Main.PulseLabel
import Kernels.FA4Backward.Main.ComputeValueArrive
import Kernels.FA4Backward.Main.LoadReadDirect
import Kernels.FA4Backward.Main.LoadReadUnit

/-! # From a recorded internal action to its barrier event -/

namespace Lachesis.Backward.Main.Pulse
open Front Setup Exec Load

set_option maxRecDepth 16384
set_option maxHeartbeats 1500000

variable {S : Launches} {D : Setup S} {t u : S.Thread} {H : History S}
  {pos : S.Thread → Nat → Nat} {a e q : H.E} {w : Word} {i j n m c p k r : Nat}

theorem Seat.owner (h : Seat D t p c k) : c-c%2 = block t-block t%2 := by
  rw [h.blockEq]
  have port := h.port
  have anchor := h.anchor
  have lt := h.limit
  simp [offsets] at port
  rcases port with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [source,peer,base,Word.internal,Ring.Mode.slots] at anchor lt ⊢ <;> (try split_ifs) <;> omega

theorem posted {sc : Scope} {wr : Wr} {tx : Nat} {u : Told}
    (h : Ticket D t p c i k) (loc : stamp p c k = .localRmw)
    (upd : (Word.internal p).upd k = .mb 1 tx)
    (emb : (schedule (Main.actions D) (Main.finish D) t).Embedding H t (Main.actions D t) (pos t))
    (hr : (H.runs t)[pos t (sendAt D t p i k)]? =
      some (signalRecord (sharedBytes c p 8) sc wr tx u))
    (ev : H.X.ev e = .own t (t,pos t (sendAt D t p i k)) 0
      (.acc ⟨sharedBytes c p 8,.rmw (.strong (.relaxed,wr) sc)
        (.mb 1 tx) (some .ret) (u.own 0)⟩)) :
    Arr D H pos (.mb c p) i k e := by
  refine h.arrive emb ev (.inl rfl) ?_
    ((fp_own ev).trans (Reduction.shared_map S _ _ 8)) ?_
  · rw [loc]
    intro name named
    obtain ⟨n',j,eq,no,hi⟩ := Prog.own_name named ev
    obtain rfl : n' = pos t (sendAt D t p i k) := (Prod.mk.inj eq).2.symm
    cases j with
    | zero => exact no
    | succ j => simp [ownAt,hr,signalRecord] at hi
  rw [upd]
  exact ⟨.thread,sc,wr,some .ret,u.own 0,by rw [acc?,ev]; rfl,trivial⟩

theorem delivered {u : Told} {o : H.E}
    (h : Ticket D t 344 (Issuer.other t) i 2)
    (emb : (schedule (Main.actions D) (Main.finish D) t).Embedding H t (Main.actions D t) (pos t))
    (hr : (H.runs t)[pos t (sendAt D t 344 i 2)]? = some (Compute.copyRecord t u))
    (own : H.X.ev o = .own t (t,pos t (sendAt D t 344 i 2)) 0 (.issue .bulkMb))
    (ev : H.X.ev e = .unit o (.signal (sharedBytes (Issuer.other t) 344 8)
      (.mb 0 (-16384)) (u.unit 0 2))) :
    Arr D H pos (.mb (Issuer.other t) 344) i 2 e := by
  refine h.arrive emb own (.inr ⟨by rw [issueOf,ev],_,rfl⟩) ?_
    ((fp_unit ev).trans (Reduction.shared_map S _ _ 8)) ?_
  · unfold Compute.copyRecord at hr
    exact Stamp.copy (w:=.mb (Issuer.other t) 344) (k:=16384) hr own ev
  exact ⟨.unit,.cluster,.release,none,u.unit 0 2,by rw [acc?,ev]; rfl,trivial⟩

theorem Label.receipt {x : Act} {r : Record}
    (h : Active D t) (l : Label D t j x) (lo : (prologue D t).length ≤ j)
    (emb : (schedule (Main.actions D) (Main.finish D) t).Embedding H t (Main.actions D t) (pos t))
    (entry : (Main.actions D t)[j]? = some x)
    (hr : (H.runs t)[pos t j]? = some r) (step : shape t x m r)
    (place : AtIssue H t (pos t j) e) (obj : H.X.obj e ∨ H.X.blocks e) :
    ∃ c p, p ∈ offsets ∧ Receipt D H pos t j e c p (Arr D H pos) (Wait D H pos) := by
  have later := Receipt.later emb lo
  cases l with
  | @once p _ port =>
    have hp : p ∈ offsets := by simp [offsets] at port ⊢; omega
    have s : Series D t p (fun _ => j) 1 :=
      ⟨entry,fun _ _ _ => by omega,fun _ _ _ _ _ => by omega⟩
    obtain ⟨u,rfl⟩ := step.1
    refine ⟨block t,p,hp,Receipt.poll h (.inr rfl) later hr place ?_⟩
    exact fun ev => ⟨1,t,p,_,_,h,hp,s,rfl,ev⟩
  | @test p m f port s =>
    obtain ⟨u,rfl⟩ := step.1
    refine ⟨block t,p,port,Receipt.poll h (.inr rfl) later hr place ?_⟩
    exact fun ev => ⟨m,t,p,f,_,h,port,s,rfl,ev⟩
  | post s loc upd scope =>
    obtain ⟨u,rfl⟩ := step.1
    refine ⟨_,_,s.port,Receipt.signal h s.toSeat.owner scope later hr place ?_⟩
    exact fun ev => ⟨_,_,posted s loc upd emb hr ev⟩
  | exchange s =>
    obtain ⟨u,rfl⟩ := step.1
    unfold Compute.copyRecord at hr
    refine ⟨_,_,s.port,Receipt.tile h s.toSeat.owner later hr place obj ?_⟩
    exact fun _ own ev => ⟨_,_,delivered (u:=u) s emb hr own ev⟩
  | commit s dest even =>
    obtain ⟨u,rfl⟩ := step.1
    obtain ⟨c,hc⟩ := commit_receipt s dest even emb hr place obj
    exact ⟨c,_,(s 0 (by decide)).port,hc⟩

end Lachesis.Backward.Main.Pulse
#print axioms Lachesis.Backward.Main.Pulse.Label.receipt
