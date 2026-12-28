import Kernels.FA4SplitContext.MatrixProgressCreditWord
import Kernels.FA4SplitContext.MatrixProgressCreditLoader
import Kernels.FA4SplitContext.MapItinerary

/-! # Returning the credit requires a successful observation of every correcting warp -/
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

theorem Bank.credit (A : Bank σ t B)
    {e} (he : e ∈ traffic σ.H t.2.1.val 264) : ∀ d < 4, Credit.Seat σ.H t.2.1.val d := by
  obtain ⟨G,D,R⟩ := W15.inputs σ.frame (W15.election_stall σ)
  obtain ⟨u,i,hu,hx,⟨_,_,_,st⟩,role⟩ :=
    Credit.origins σ.frame (by decide) (by decide) (traffic_iff.mp he)
  have warp := (role.resolve_left (by rintro ⟨eq,_⟩;cases eq)).2
  have ticket := σ.H.contract.decode_owner B.hb B.hm B.hh B.hs
  dsimp only at ticket
  rw [A.owner,←hx] at ticket
  obtain ⟨_,P,ok⟩ := Loader.live_path σ.frame D G R hu warp B.hb ticket.1 ticket.2.1
  obtain ⟨r,hr,hit⟩ := W15.Check.occurs st.event
  obtain ⟨j,y,pt,get,shape⟩ := Combine.at_point P (ok.seen st.event) hr (by rintro rfl;simp at hit)
  obtain ⟨k,lt,ky⟩ := Credit.loader_only get shape ⟨_,_,_,_,_,by decide,by decide,hit⟩
  obtain ⟨sm,r',hr',⟨w,v,rfl⟩,_⟩ := pt.prior lt ky
  obtain ⟨q,answer⟩ := visible_stage (k:=1) (fp:=shared u.2.1.val 256 8)
    (op:=.read (.strong .acquire .cta) (.wait (.parity false)) v)
    (σ.H.visible_before st.event sm hr') hr' rfl
  rw [hx] at answer
  have ev := answer.event
  obtain ⟨z,word,loc⟩ := A.word ⟨q,W15.shared_fp ev,by rw [Exec.Reads,acc?,ev];rfl,
    by rw [obj,acc?,ev];rfl⟩
  exact (Credit.seats A).2.mp (commit_phase σ.H.ok word (Credit.seats A).1 ev
    (fun _ => by rw [In,In,W15.shared_fp ev,loc])).1

end Lachesis.FA4SplitContext.Tile.Matrix.Progress
