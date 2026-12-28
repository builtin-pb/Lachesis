import Kernels.FA4SplitContext.MatrixProgressPeer
import Kernels.FA4SplitContext.MatrixProgressCreditReturn
import Kernels.FA4SplitContext.Units

/-! # While a correcting lane is waiting at the return word, its warp cannot yet have sent credit -/
namespace Lachesis.FA4SplitContext.Tile.Matrix.Progress
open Front Flow Prepare Exec
open Dispatch (Location Record)
open Soft (Pulse Prefix Missing)
open Soft.Link (Lane)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {σ : Stall c S p f a} {t u : S.Thread}
  {xs : List (Entry Location)} {xs' : S.Thread → List (Entry Location)} {group : S.Thread → Prop}
  {i j k m n x d : Nat} {lo hi : S.Thread → Nat} {y : Entry Location}
open Corr.Fix (Block turns)
open Soft.Link
variable {B : Block c} {h : Nat}
open Corr.Fix.Overlay Classical
open Credit (prior_split)
variable {v : S.Thread}

theorem Bank.boundary (A : Bank σ t B) (L : Lane t.2.1.val 2 v) :
    Bounded v (B.itinerary σ.H v) (Credit.prior σ.H B v).length := by
  obtain ⟨G,D,R⟩ := W15.inputs σ.frame (W15.election_stall σ)
  obtain ⟨_,P,_⟩ := A.corr.active L.launch L.group B (A.owner.trans L.cta.symm)
  have guide := Block.offer_table (B:=B) (P:=P) σ.frame D G R L.launch
    (Soft.live_of_owner σ.H (A.owner.trans L.cta.symm))
    ⟨Tensor.Seat.numeric σ.frame,σ.units,L.launch,fun _ m => Block.trace_active L.group m⟩ rfl
  intro d y r m o ins lt get hs mem
  have step := W15.before_meet get lt
  have rule := guide get
  rw [Nat.zero_add] at rule
  have eq := (rule.predict r hs _ _ _ mem).1
  rw [prior_split,List.getElem?_append_left lt] at get
  have pos : y.meets ≠ 0 := fun h =>
    (Credit.prior_clear L.group _ (List.mem_of_getElem? get) hs).2 h _ _ _ mem
  omega

theorem Bank.passage (A : Bank σ t B)
    (R : Reached σ (Lane t.2.1.val 2) (B.itinerary σ.H) (fun u => (Credit.prior σ.H B u).length)) :
    Reached σ (Lane t.2.1.val 2) (B.itinerary σ.H) (fun u => (Credit.prior σ.H B u).length+1) := by
  have get (v : S.Thread) : (B.itinerary σ.H v)[(Credit.prior σ.H B v).length]? =
      some (Tile.observe 5291 (shared v.2.1.val 264 8) true) := by
    rw [prior_split,List.getElem?_append_right le_rfl,Nat.sub_self];rfl
  refine R.next (cmd:=fun u => Tile.observe 5291 (shared u.2.1.val 264 8) true)
    (n:=0) (fun _ _ => get _) (fun _ _ => rfl) ?_
  intro v L pend
  have empty : traffic σ.H t.2.1.val 264=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro e mem
    obtain ⟨u,M,wh,i,w,arr⟩ := A.credit mem (v.2.2.val/32%4) (by omega)
    have v2 := L.group
    have u2 := M.group
    have warp : v.2.2.val/32=u.2.2.val/32 := by omega
    have same := L.cta.trans M.cta.symm
    obtain ⟨_,P,ok⟩ := A.corr.active M.launch M.group B (A.owner.trans M.cta.symm)
    obtain ⟨_,pt,_,st⟩ := arr.point M.group ok
    have step : (B.itinerary σ.H u)[(Credit.prior σ.H B u).length+1]? =
        some (exchange (S.prog.env u) 5292 (fun _ => 0)) := by
      rw [prior_split,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left];rfl
    have met := crossed M.launch st.event pt (by omega) step
    exact pend.uncrossed L.launch M.launch same warp (get v) (A.boundary L)
      ((R.aligned L M same warp).trans_le (Soft.meetings_mono _ (Nat.le_succ _))) met
  obtain ⟨G,D,R'⟩ := W15.inputs σ.frame (W15.election_stall σ)
  obtain ⟨_,_,_,i,b,wait,_,test⟩ := pend.test (get v)
  obtain ⟨r,fp,rd,ob⟩ := sample wait test
  have ok : Low.slot 264 := by unfold Low.slot;decide
  have mem : (some 1,Loc.byte "__dynamic_shmem__0" (some (v.2.1.val,none)) 264) ∈
      shared v.2.1.val 264 8 := List.mem_map.mpr ⟨0,by simp,rfl⟩
  obtain ⟨_,z,fresh,_⟩ := Low.read σ.frame (barriers σ.frame) ok rd (.inl ob) mem (by rwa [In,fp])
  rw [←L.cta] at empty
  have word : σ.H.X.MbWord (traffic σ.H v.2.1.val 264) z ⟨1,by decide⟩ := by
    exact ⟨object σ.frame D G R' ok fresh,fun e he => by simp [empty] at he⟩
  apply answered (A.round.blocked _ L.launch _ wait) test word fresh.fp
  rw [empty,Finset.card_empty];rfl

end Lachesis.FA4SplitContext.Tile.Matrix.Progress
