import Kernels.FA4Backward.Main.ExchangeReuse
import Kernels.FA4Backward.Main.LifePulse
import Kernels.FA4Backward.Main.LifeMatrix

/-! # Lifetime of the remote dS writes and reads

The peer write precedes its own completion. Even on the last
iteration, W14 waits for that completion before leaving the CTA.
For a remote operand of dQ, the final +144 report and its receiving
warp give the exit instead. -/

namespace Lachesis.Backward.Main.Exchange
open Front Setup Exec Script
open FA4Causal (sm sm_eq)

set_option maxRecDepth 12000
set_option maxHeartbeats 1100000

variable {S : Launches} {D : Setup S} {t u : S.Thread} {H : History S}
  {pos : S.Thread → Nat → Nat} {e y o v w a q z : H.E} {i j k n m c d p r : Nat}
  {x : Ev Place} {l : Place}

variable {r' : Record} {st : List (Lachesis.Access Place Nat .unit)}
  {b : Lachesis.Access Place Nat .unit} {z' : Loc}
local notation "I" => ids S.Thread (Nat × Nat) (Nat × Nat) Place S.host

open FA4Causal (spot)
open Load
variable {g s h : Nat} {act : Act} {v' : Val} {rec : Record}

variable {rd : H.E}

theorem Move.prior (x : Move D H pos t i o rd w a) : H.X.Before w a := by
  obtain ⟨_,sig⟩ := x.sig
  have complete : H.X.CompletedBy w a :=
    ⟨obj_unit x.cp,.inl ⟨⟨o,by rw [issueOf,x.cp],by rw [issueOf,sig]⟩,
      (obj_unit sig).trans rfl⟩⟩
  exact .single (.inl (.inr (.inr (.inl ⟨complete,
    fun both => (Writer.data (.peer x)).2.2.1 both.1⟩))))

variable
    (path : Evidence D H pos)
    (rounds : ∀ t, Active D t → ∀ k, Cluster.Events H (Cluster.sites D pos) t k)
    (hc : S.prog.Complete H.runs)

include path rounds hc in
theorem Move.lifetime (x : Move D H pos t i o rd w a)
    (hit : H.X.In w (some 1,sm c p)) : H.X.InLifetime (H.X.home (some 1,sm c p)) w := by
  have emb := fun t (h : Active D t) => path.emb h
  have ct := (x.dest hit).1
  rw [Life.home_shared,← ct]
  have later := Receipt.later (path.emb x.active) (j:=Pulse.sendAt D t 344 i 2)
    (by
      change (prologue D t).length ≤ (statBook D t).baseAt i + Pulse.send D t 344 i 2
      simp only [Book.baseAt,statBook,Load.lead,List.length_append]
      omega)
  obtain ⟨b,thread,home,early⟩ := Life.opened emb rounds x.active x.ticket.toSeat.owner
    (e:=w) ⟨_,_,_,x.issued,.inr (by rw [issueOf,x.cp])⟩ later
  refine ⟨⟨_,thread,home,.inr early⟩,?_⟩
  obtain ⟨u,_,hu,cu,series⟩ := Life.receiver x.ticket.toSite
  obtain ⟨q,test,leaves⟩ := Life.receive emb path.runs hc hu x.ticket.port series
  rw [cu] at test leaves
  exact leaves _ (x.prior.trans
    (Life.before_wait path.proto (x.paid path) (.inr (.inl test))))

include path rounds hc in
theorem lifetime (remote : H.X.Remote e (some 1,sm c p))
    (event : Writer D H pos i e ∨ Reader D H pos i e) :
    H.X.InLifetime (H.X.home (some 1,sm c p)) e := by
  have emb := fun t (h : Active D t) => path.emb h
  have hit := remote.2.1
  have away := remote.2.2.2
  rw [Life.home_shared] at away
  rcases event with x|x
  · cases x with
    | peer z => exact z.lifetime path rounds hc hit
    | put z =>
      obtain ⟨_,_,own⟩ := z.own
      exact (away ((Life.origin z.active ⟨_,_,_,own,.inl rfl⟩).trans
        (by rw [(z.span hit).1]))).elim
  cases x with
  | copy z =>
    obtain ⟨_,ev⟩ := z.rd
    exact (away ((Life.origin z.active (e:=e) ⟨_,_,_,z.issued,.inr (by rw [issueOf,ev])⟩).trans
      (by rw [(z.source hit).1]))).elim
  | mma z =>
    obtain ⟨_,_,_,own,_,track,_,unit⟩ := z.read
    exact Life.operand emb rounds path.runs hc path.proto z.who.active z.who.role z.who.even
      z.who.elect z.peer own track unit remote

end Lachesis.Backward.Main.Exchange
#print axioms Lachesis.Backward.Main.Exchange.lifetime
