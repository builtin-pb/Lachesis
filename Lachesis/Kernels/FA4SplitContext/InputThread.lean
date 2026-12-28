import Kernels.FA4SplitContext.InputOutput
import Kernels.FA4SplitContext.InputCopies
import Kernels.FA4SplitContext.InputMatrix
import Kernels.FA4SplitContext.RelayReceipt
import Kernels.FA4SplitContext.MatrixExact
import Kernels.FA4SplitContext.MatrixPublication
import Kernels.FA4SplitContext.MapItinerary
import Kernels.FA4SplitContext.W15LoaderPath
import Kernels.FA4SplitContext.SoftCertified
import Kernels.FA4SplitContext.W15Seen

/-! # Any issued read, even at a cut in a script -/
namespace Lachesis.FA4SplitContext.Tile.Input
open Front Flow Prepare
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {x : Entry Location}
  {pc i j b n o m u : Nat} {l : Location} {v : Val} {fp : List Location}
  {xs ys : List (Entry Location)}
open Corr.Fix (FitsRun Block)
variable (F : Frame H) (D : W15.Domains H) (G : W15.Setup H)
  (R : ∀ t : S.Thread, t.1.val=1 → Corr.Receipt H t)
  (C : Soft.Certified H) (K : Corr.Fix.Certified H)
  (ht : t.1.val=1)

private theorem complete {z : State} (P : Combine.Path H t xs z n)
    (last : (∀ r, (H.runs t)[P.pre.length]? = some r → H.Visible t P.pre.length r) →
      P.post = []) : FitsRun H t xs n := by
  refine ⟨_,P,?_⟩
  intro r hr vis
  have eq := last (fun _ hr' => Option.some.inj (hr.symm.trans hr') ▸ vis)
  simp [P.steps_eq,eq] at hr

include F D G ht in
theorem relay (hw : t.2.2.val/32=13) : ∃ es n, FitsRun H t es n ∧ Range c p t es := by
  obtain ⟨z,run⟩ := H.issued.1 t
  rcases lt_or_ge t.2.1.val (c.tickets c.batch) with live|idle
  · obtain ⟨b,⟨hb,lo,hi⟩,_⟩ := Call.request_of_ticket live
    obtain ⟨P⟩ := Prepare.segment (Relay.active_warp H ht hw hb lo hi) run
    exact ⟨_,_,complete P (W15.Relay.live F D G ht hw hb lo hi P),relayActive H ht⟩
  obtain ⟨P⟩ := Prepare.segment (Relay.idle_warp H ht hw idle) run
  exact ⟨_,_,complete P (W15.Relay.resting F D ht hw idle P),
    append.mpr ⟨relaySetup H ht,cons.mpr ⟨leave,nil⟩⟩⟩

include F D G R ht in
theorem loader (hw : t.2.2.val/32=14) : ∃ es n, FitsRun H t es n ∧ Range c p t es := by
  rcases lt_or_ge t.2.1.val (c.tickets c.batch) with live|idle
  · obtain ⟨b,⟨hb,lo,hi⟩,_⟩ := Call.request_of_ticket live
    exact ⟨_,_,Loader.live_path F D G R ht hw hb lo hi,loaderActive H ht hb⟩
  obtain ⟨z,run⟩ := H.issued.1 t
  obtain ⟨P⟩ := Prepare.segment (Loader.idle_loader H ht hw idle) run
  exact ⟨_,_,complete P (W15.Loader.resting F D ht hw idle P),mapIdle H ht⟩

include F D G R C K ht in
theorem paths (hw : t.2.2.val/32<15) : ∃ es n, FitsRun H t es n ∧ Range c p t es := by
  by_cases w : t.2.2.val/32=14
  · exact loader F D G R ht w
  by_cases u : t.2.2.val/32=13
  · exact relay F D G ht u
  by_cases m : t.2.2.val/32=12
  · obtain ⟨_,_,_,P,ok,⟨_,rfl⟩|⟨b,hb,_,_,rfl⟩⟩ :=
      Matrix.visible F D G R ht m (Matrix.handles F t.2.1.val)
    · exact ⟨_,_,⟨_,P,ok.checked⟩,matrixIdle H ht⟩
    exact ⟨_,_,⟨_,P,ok.checked⟩,matrixActive H ht hb⟩
  rcases lt_or_ge t.2.1.val (c.tickets c.batch) with live|idle
  · obtain ⟨b,⟨hb,lo,hi⟩,_⟩ := Call.request_of_ticket live
    obtain ⟨hm,hh,hs,own⟩ := H.contract.ticket_owner hb lo hi
    let B : Block c := ⟨b,_,_,_,hb,hm,hh,hs,(H.contract.count_bounds b).2,H.contract.splits_bounds.2⟩
    by_cases soft : t.2.2.val < 256
    · exact ⟨_,_,C.active ht soft B own,softTrace H ht⟩
    exact ⟨_,_,K.active ht (by omega) B own,fixTrace H ht⟩
  by_cases soft : t.2.2.val < 256
  · exact ⟨_,_,C.idle ht soft idle,softIdle H ht⟩
  exact ⟨_,_,K.idle ht (by omega) idle,fixIdle H ht⟩

include F D G R C K ht in
theorem thread (hw : t.2.2.val/32<15) {r : H.E} {y : Access Location Empty .thread}
    (ev : H.X.ev r = .own t (t,i) j (.acc y)) (rd : H.X.Reads r) : Source c p t y := by
  obtain ⟨_,_,⟨_,P,ok⟩,rule⟩ := paths F D G R C K ht hw
  obtain ⟨out,hr,mem⟩ := W15.Check.occurs ev
  obtain ⟨_,_,_,get,shape⟩ := Combine.at_point P (ok.seen ev) hr (by rintro rfl; simp at mem)
  exact rule _ (List.mem_of_getElem? get) shape y mem (by simpa [Exec.Reads,Exec.acc?,ev] using rd)

end Lachesis.FA4SplitContext.Tile.Input
#print axioms Lachesis.FA4SplitContext.Tile.Input.thread
