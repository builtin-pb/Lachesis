import Kernels.FA4Backward.Main.ExchangeCuts
import Kernels.FA4Backward.Main.ExchangeWord
import Kernels.FA4Backward.Main.LoadReadStatGate

/-! # The last visit to barrier 3 publishes both dS stores

Observing the transmitter (or the thread reporting to W12)
beyond the gate supplies the actual earlier store events of
every compute lane. Only the transmitter executes the proxy fence. -/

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

open Compute (stage3)

structure Published (D : Setup S) (H : History S) (pos : S.Thread → Nat → Nat)
    (t : S.Thread) (i : Nat) (e : H.E) : Prop where
  active : Active D t
  role : 4 ≤ warp t ∧ warp t < 12
  turn : i < work D t
  gate : ∃ a v, H.X.ev a = .own t (t,pos t (stage3 D t i 4)) 2
    (Named.arrive (block t) 3 v) ∧ H.X.BasePath a e

theorem publish (path : Evidence D H pos)
    (ht : Active D t) (role : 4 ≤ warp t ∧ warp t < 12) (turn : i < work D t)
    (hu : Active D u) (workR : 4 ≤ warp u ∧ warp u < 12) (turn' : i < work D u)
    (ct : block t = block u) (own : H.X.ev e = .own u (u,pos u m) k x)
    (normal : H.X.tcgen05 e = false) (later : stage3 D u i 4 < m) :
    Published D H pos t i e := by
  have send : Named.Tag D t 3 (stage3 D t i 4) true :=
    ⟨nofun,_,Compute.stage3_at role turn (by decide)⟩
  have test : Named.Tag D u 3 (stage3 D u i 4) true :=
    ⟨nofun,_,Compute.stage3_at workR turn' (by decide)⟩
  refine ⟨ht,role,turn,?_⟩
  rw [ct]
  exact path.publishes ht hu ct (stat_seat role) (stat_seat workR)
    send test (by rw [Compute.stage3_phase role turn (by decide),
      Compute.stage3_phase workR turn' (by decide)]) own normal later

def proxyAt (D : Setup S) (t : S.Thread) (i : Nat) :=
  (statBook D t).baseAt i + (Compute.probabilities D t i ++ Compute.lowActs t i ++
    Compute.highActs t i ++ Compute.returned D t ++ Compute.writes t 132096 ++
    Compute.a2735 t).length

theorem publish_cut (hw : 4 ≤ warp t ∧ warp t < 12) (hi : i < work D t)
    (tx : tid t%256 = 0) :
    stage3 D t i 4 < proxyAt D t i ∧
    (actions D t)[proxyAt D t i]? = some (fixed Compute.proxy) ∧
    (actions D t)[Pulse.sendAt D t 344 i 1]? =
      some (.signal (sharedBytes (block t) 344 8) .cta .release 0) := by
  refine ⟨?_,?_,?_⟩
  · simp [proxyAt,stage3,Compute.untilGate,Compute.a2735]
  · apply (stat_exact D hw).get (show i < (statBook D t).count from hi)
    change (Compute.iteration D t i)[_]? = _
    unfold Compute.iteration Compute.send
    rw [← List.append_assoc]
    apply Load.Feed.follow_get (i:=0)
    simp [Compute.a2740,gate,tx,Compute.a2743]
  change (actions D t)[(statBook D t).baseAt i+Pulse.send D t 344 i 1]? = _
  apply (stat_exact D hw).get (show i < (statBook D t).count from hi)
  change (Compute.iteration D t i)[Pulse.send D t 344 i 1]? = _
  unfold Compute.iteration Compute.send
  rw [← List.append_assoc]
  apply Load.Feed.follow_get
  simp [Compute.a2740,gate,tx,Compute.a2743]

/-- For both destinations, first cross the proxy in the sending CTA.
From that point only resident accesses need to propagate. -/
structure Advertised (D : Setup S) (H : History S) (pos : S.Thread → Nat → Nat)
    (c i : Nat) (e : H.E) : Prop where
  via : ∃ t n f, Active D t ∧ block t = c ∧
    H.X.ev f = .own t (t,n) 0 (.fence (.proxy (.sp .shared))) ∧
    (∀ u, Active D u → block u = c → (4 ≤ warp u ∧ warp u < 12) → i < work D u →
      Published D H pos u i f) ∧
    ∀ y, H.X.IsMemOp y → (∀ l, H.X.In y l → H.X.space l = .shared ∧ H.X.home l = (1,c)) →
      H.X.Along y f e

theorem advertise (path : Evidence D H pos)
    (h : Active D t) (hw : 4 ≤ warp t ∧ warp t < 12) (hi : i < work D t)
    (tx : tid t%256 = 0)
    (own : H.X.ev e = .own t (t,pos t m) k x)
    (normal : H.X.tcgen05 e = false) (late : proxyAt D t i < m) :
    Advertised D H pos (block t) i e := by
  obtain ⟨early,hit,_⟩ := publish_cut hw hi tx
  obtain ⟨f,fence⟩ := path.prior_fixed h own (z:=.fence (.proxy (.sp .shared))) hit late
  refine ⟨t,_,f,h,rfl,fence,?_,?_⟩
  · exact fun u hu ct wu turn => publish path hu wu turn h hw hi ct fence
      (by simp [tcgen05,fence]) early
  intro y _ _
  exact (CausalPo.ordinary (H.po fence own (.inl ((path.emb h).mono late)))
    (by simp [tcgen05,fence]) normal).base.along y

theorem Published.record (paid : Published D H pos t i e) (path : Evidence D H pos)
    (hg : g < 2) (hk : k < 4) :
    ∃ ws : {ws : List Nat // ws.length = 4},
      (H.runs t)[pos t (putAt D t i g k)]? = some (Reduce.spill t (address t g k) ws.val) := by
  obtain ⟨a,v,arr,_⟩ := paid.gate
  have bound := (bracket D t i hg hk).2
  have lt : putAt D t i g k < stage3 D t i 4 := by omega
  obtain ⟨_,_,hr,⟨⟨⟨ws,rfl⟩,_⟩,_⟩,_⟩ := (path.emb paid.active).prior
    (i:=pos t (stage3 D t i 4)) ⟨a,_,_,arr⟩ ((path.emb paid.active).mono lt)
    (store_at paid.role paid.turn hg hk)
  exact ⟨ws,hr⟩

theorem Published.word (paid : Published D H pos t i e) (path : Evidence D H pos)
    (hg : g < 2) (hk : k < 4) (hb : p < 16) :
    ∃ w, Put D H pos t i g k w ∧
      H.X.In w (some 1,sm (block t) (address t g k+p)) := by
  obtain ⟨a,v,arr,_⟩ := paid.gate
  obtain ⟨ws,hr⟩ := paid.record path hg hk
  have bound := (bracket D t i hg hk).2
  obtain ⟨y,hy⟩ := spill_event ws t (address t g k) (j:=p/4) (by omega)
  have present : ownAt H.runs t (pos t (putAt D t i g k)) 0 (p/4) =
      some (.acc ⟨sharedBytes (block t) (address t g k+p/4*4) 4,.write .weak y⟩) := by
    rw [ownAt,hr,Option.bind_some]
    exact hy
  have lt : putAt D t i g k < stage3 D t i 4 := by omega
  obtain ⟨w,own⟩ := H.earlier arr (.inl ((path.emb paid.active).mono lt)) present
  refine ⟨w,⟨paid.active,paid.role,paid.turn,hg,hk,⟨_,_,own⟩,ws,hr⟩,?_⟩
  rw [In,(fp_own own).trans (Reduction.shared_map S _ _ 4)]
  exact mem_sharedBytes.mpr ⟨p%4,by omega,by rw [show address t g k+p/4*4+p%4 =
    address t g k+p by omega]⟩

end Lachesis.Backward.Main.Exchange
#print axioms Lachesis.Backward.Main.Exchange.Published.word
#print axioms Lachesis.Backward.Main.Exchange.advertise
