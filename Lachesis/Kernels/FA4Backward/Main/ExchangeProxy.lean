import Kernels.FA4Backward.Main.ExchangeOwner
import Kernels.FA4Backward.Main.LoadReadPage

/-! # Crossing between the ordinary stores and asynchronous units

The leading proxy fence follows the +104 credit. The trailing
one follows barrier 3 in the transmitter. It can take the shared
words published by the other lanes across the proxy boundary. -/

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

open Compute (stage3 untilGate)

theorem Put.earlier (x : Put D H pos t i g k e) (lt : i < j) :
    putAt D t i g k < (statBook D t).baseAt j := by
  have prior := (bracket D t i x.half x.vec).2
  have inside : (untilGate D t i 4).length < ((statBook D t).turn i).length := by
    change _ < (Compute.iteration D t i).length
    simp only [untilGate,Compute.iteration,Compute.send,Compute.a2735,
      List.length_append,List.length_cons,List.length_nil]
    omega
  have := (statBook D t).apart lt inside
  unfold stage3 at prior
  omega

theorem Put.reuse (x : Put D H pos t i g k e) (z : Put D H pos u j h n y)
    (path : Evidence D H pos)
    (hx : H.X.In e (some 1,sm c p)) (hz : H.X.In y (some 1,sm c p))
    (lt : i < j) : H.X.Cause e y := by
  obtain ⟨same,eq,id⟩ := x.meet z hx hz
  subst u h n
  obtain ⟨_,_,a⟩ := x.own
  obtain ⟨_,_,b⟩ := z.own
  have bd := (x.earlier lt).trans_le (Nat.le_add_right _ (start D t j g+k))
  have causal := CausalPo.ordinary (H.po a b (.inl ((path.emb x.active).mono bd)))
    (by simp [tcgen05,a]) (by simp [tcgen05,b])
  refine H.ok.base_cause causal.base (proxy_own a) (proxy_own b) ?_
  rw [Exec.address_own a,Exec.address_own b]
  simp only [Ev.fp,sharedBytes,List.range_succ_eq_map,List.map_cons]
  exact (Launches.address_own (by simp [sm_eq]) _).trans
    (Launches.address_own (by simp [sm_eq]) _).symm

theorem shared (ht : Active D t) (live : Page H (block t) y)
    (ev : H.X.ev w = .own t (t,n) 0 (.fence (.proxy (.sp .shared)))) :
    H.X.ProxyFence w w y := by
  have same := Life.cta ht ev
  exact .shared ev live.proxy (live.cta.trans same.symm) (by rw [same]; exact live.shared)

theorem Put.resident (x : Put D H pos t i g k e) :
    H.X.IsMemOp e ∧ ∀ l, H.X.In e l → H.X.space l = .shared ∧ H.X.home l = (1,block t) := by
  obtain ⟨_,_,store⟩ := x.own
  refine ⟨.inr (by simp [Writes,acc?,store,Op.writes]),?_⟩
  intro l hit
  rw [In,(fp_own store).trans (Reduction.shared_map S _ _ 4)] at hit
  obtain ⟨a,_,eq⟩ := mem_sharedBytes.mp hit
  rw [← eq]
  exact ⟨shared_space D H _ _,Life.home_shared H⟩

theorem Put.before (x : Put D H pos t i g k e) (path : Evidence D H pos)
    (le : i ≤ j) (turn : j < work D t)
    (paid : Advertised D H pos (block t) j o) (last : H.X.BasePath o y)
    (live : Page H (block t) y) : H.X.Cause e y := by
  obtain ⟨_,_,store⟩ := x.own
  obtain ⟨u,n,f,hu,ct,fence,all,via⟩ := paid.via
  obtain ⟨a,_,arr,tail⟩ := (all t x.active rfl x.role turn).gate
  have lt : putAt D t i g k < stage3 D t j 4 := by
    rcases le.eq_or_lt with same|earlier
    · subst j; exact (bracket D t i x.half x.vec).2
    exact (x.earlier earlier).trans_le (Nat.le_add_right _ _)
  have left := CausalPo.ordinary (H.po store arr (.inl ((path.emb x.active).mono lt)))
    (by simp [tcgen05,store]) (by simp [tcgen05,arr,Named.arrive])
  have raw := (via e x.resident.1 x.resident.2).trans (last.along e)
  refine .inl ⟨?_,.inr ⟨f,BasePath.reach (left.base.trans tail),.inl (proxy_own store),
    .inr ⟨f,f,shared hu (by rw [ct]; exact live) fence,.inl ⟨?_,.refl⟩,.refl,raw⟩⟩⟩
  · rintro rfl
    cases live.proxy.symm.trans (proxy_own store)
  rw [live.address,Exec.address_own store]
  simp only [Ev.fp,sharedBytes,List.range_succ_eq_map,List.map_cons]
  exact Launches.address_own (by simp [sm_eq]) _

theorem Put.after (x : Put D H pos t i g k e) (path : Evidence D H pos)
    {testOp : Lachesis.Access Place Empty .thread} (normal : H.X.tcgen05 q = false)
    (report : H.X.ReportedTo y q)
    (test : H.X.ev q = .own t (t,pos t (Pulse.dsAt D t i)) 1 (.acc testOp))
    (live : Page H (block t) y) : H.X.Cause y e := by
  obtain ⟨_,_,store⟩ := x.own
  have lt := (bracket D t i x.half x.vec).1
  obtain ⟨f,fence⟩ := path.prior_fixed x.active store (z:=.fence (.proxy (.sp .shared)))
    (inspect x.role x.turn) lt
  have first := CausalPo.ordinary (H.po test fence
    (.inl ((path.emb x.active).mono (Nat.lt_succ_self _))))
    normal (by simp [tcgen05,fence])
  have last := CausalPo.ordinary (H.po fence store (.inl ((path.emb x.active).mono lt)))
    (by simp [tcgen05,fence]) (by simp [tcgen05,store])
  obtain ⟨s,done,via⟩ := report.trans first.base
  refine .inl (.cross ?_ (done.reach.path via) (.inr (.inl (shared x.active live fence)))
    (.inl (proxy_own store)) last.base ?_)
  · rintro rfl
    cases live.proxy.symm.trans (proxy_own store)
  rw [live.address,Exec.address_own store]
  simp only [Ev.fp,sharedBytes,List.range_succ_eq_map,List.map_cons]
  exact (Launches.address_own (by simp [sm_eq]) _).symm

end Lachesis.Backward.Main.Exchange
#print axioms Lachesis.Backward.Main.Exchange.Put.after
#print axioms Lachesis.Backward.Main.Exchange.Put.before
