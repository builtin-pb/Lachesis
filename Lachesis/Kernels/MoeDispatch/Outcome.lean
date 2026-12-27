import Kernels.MoeDispatch.Completion
import Kernels.MoeDispatch.Payload.Deliver
import Kernels.MoeDispatch.Payload.Rows
import Kernels.MoeDispatch.Maps.Results
import Kernels.MoeDispatch.Protocol.Counts
import Kernels.MoeDispatch.Combine.Delivery
import Kernels.MoeDispatch.Expert.Delivered
import Kernels.MoeDispatch.Sanitize.Padding
import Kernels.MoeDispatch.Reads.Rows
import Kernels.MoeDispatch.Boundary.Output

/-! # One permutation for every observation of a call

The witnesses are the number of reservations and the ordinal of
the token's reservation in coherence order. The proof uses all exits
to obtain the positive delivery facts and final values. -/

namespace Lachesis.Dispatch.History
open Front Exec Exchange
variable {S : Launches} {C : Calls} {H : History S C} {D : H.Sends}
    {F : Flags H} {j r q z d b : Nat}

namespace Sends.Protocol
variable (P : D.Protocol F) (exit : ∀ t : S.Thread, ∃ p k e, H.X.ev e=.own t p k .exit)
    (hj : j < C.count)
include P exit hj

theorem delivery (hr : r < 8) (hq : q < 8) (hz : z < C.rows j r)
    (visit : visits C j r z q) (hd : d < 4) (hb : b < width d) :
    delivered H.X j r z q (Send.offset C j r d (H.slot j r q z)+b)
      (C.data (localMem j r d) (z*width d+b)).val := by
  obtain ⟨e,cta,ni,put⟩ := D.payload_write P.ready hj hr hz visit hd hb (fun t _ => exit t)
  have live := (D.counters P.ready).into (D.ids P.ready) hj hr hq (fun t _ => exit t) hz visit
  have counts := P.reads hj hq
  refine P.rows.delivered P.fences P.clock (P.ready.plans (by decide) (by decide))
    (fun t _ => exit t) counts hj hq hr live hd hb cta ni put ?_
  intro f wr mem nf idx
  obtain ⟨s,hs,at_⟩ := idx
  have hit : H.X.In e (byte q (Send.offset C j r d (H.slot j r q z)+b)) := by
    obtain ⟨_,_,p,_⟩ := put
    exact List.mem_of_getElem? p
  have tag := Area.at_array (b:=Send.offset C j r d (H.slot j r q z)+b)
    hq (H.contract.valid.step j hj).2.1 hd (by unfold Send.offset; omega)
    (array_byte hd (ticket_row hr (live.trans_le (counts.bound r hr))).1 hb).2
  have src : H.X.launchAt e = Dispatch.launch j 1 r := by
    obtain ⟨_,_,_,_,_,_,hl,_⟩ := H.graph
    rw [launchAt,cluOf,cta,hl]; rfl
  unfold Dispatch.launch at at_ src
  exact P.single tag wr nf mem put.1 ni hit (by omega) (by omega)

theorem result (A : Combine.Replay H H.route) :
    Dispatch.Round H.X C j (H.count j) (H.slot j) := by
  have R := P.ready
  have B := D.counters R
  have ids := D.ids R
  have into : ∀ r < 8, ∀ q < 8, ∀ i < C.rows j r, visits C j r i q →
      H.slot j r q i < H.count j r q :=
    fun _ hr _ hq _ hz h => B.into ids hj hr hq (fun t _ => exit t) hz h
  have mapped : ∀ r < 8, ∀ i < C.rows j r, (H.route j r i).Matches C j r i (H.slot j) :=
    fun _ hr _ hi => B.matches_route ids hj hr (fun t _ => exit t) hi
  have counts : ∀ q < 8, CountReads H j q (fun r => H.count j r q) := fun _ hq => P.reads hj hq
  have E := D.exclusive R
  have expert := R.plans (s:=3) (by decide) (by decide)
  have stage := R.plans (s:=4) (by decide) (by decide)
  have done : Combine.Exited H := fun t _ => exit t
  exact {
    bound := fun _ hr _ hq => B.bound ids hr hq j
    into := into
    onto := fun _ hr _ hq _ ht => B.onto ids hr hq ht
    maps := fun _ hr _ hz _ hu => D.maps R hj hr hz hu (fun t _ => exit t)
    counts := fun _ hr => P.counts exit hj hr
    payloads := fun _ hr _ hq _ hz v _ hd _ hb => P.delivery exit hj hr hq hz v hd hb
    returned := A.returned R done P.afterBar P.rows P.fences P.clock E expert stage hj counts into mapped
    combined := A.combined R done P.afterBar P.rows P.fences P.clock E expert stage hj counts into mapped
      (D.output_only R A)
    padding := fun _ hq _ hr _ pad hs _ hk =>
      P.rows.padding P.fences P.clock (R.plans (by decide) (by decide)) (fun t _ => exit t)
        (counts _ hq) hj hq hr pad hs hk
    sent := fun _ hr _ ni at_ wr _ _ hit => P.footprint hr ni at_ wr hit
    again := fun _ hq => P.again exit hj hq }

end Sends.Protocol

theorem outcome (H : History S C) (full : S.prog.Executes H.runs H.X)
    (complete : S.prog.Complete H.runs) : Output H.X C := by
  have R : H.Ready := .inl (present full)
  obtain ⟨D⟩ := R.sends
  let A := (D.answers R).replay
  obtain ⟨F,P⟩ := D.protocol R A
  have exit (t : S.Thread) := H.complete_exit full complete t (R.exits D t (present full t))
  exact ⟨fun j hj => ⟨H.count j,H.slot j,P.result exit hj A⟩,H.output_bounds R D⟩

end Lachesis.Dispatch.History
#print axioms Lachesis.Dispatch.History.outcome
