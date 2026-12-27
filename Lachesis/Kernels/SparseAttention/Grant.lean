import Kernels.SparseAttention.Opening

/-! # Warp two's single allocation and the warp barrier after it -/

namespace Lachesis.SparseAttention.History
open Front Warp

variable {k : KLaunch} {d : KDecoded} (H : History k d) {t : Thread k}

theorem grantOffers (hw : wp t = 2) :
    H.PastOffers t 2 (fun _ o => o = ⟨118,Nat.pair 512 (adr 229648)⟩) := by
  refine Gate.offers ?_
  intro u h
  refine ⟨_,_,H.reserve u (h.trans hw),?_⟩
  intro x hx
  have he := hx.2.2.2.1
  rw [he]; exact ⟨0,0,Tree.meetRecord_offer ..⟩

theorem grant_ok (hw : wp t = 2) {i : Nat} {x : Tree.Item}
    (hr : (H.runs t)[i]? = some x.recd)
    (hx : x.AtNode 2 (Tree.grant t 118) x.recd)
    (here : H.Here t i) : x.Good := by
  have e := hx.2.2.2.1
  have off : H.PastOffers t 2 (fun _ o => o = ⟨118,Nat.pair 512 (adr 229648)⟩) := H.grantOffers hw
  obtain ⟨site,ok,_⟩ := off.record (pre := []) hr (congrArg StepOut.own e) here
    (fun _ _ e => congrArg Offer.site e) (fun h => arg_agrees h (fun _ _ e => congrArg Offer.arg e))
    (by rw [e]; exact id)
  constructor
  · rw [e,Tree.meetRecord,site,ok]
    change (⟨Tree.allocTail t 2 x.told x.pick (rectangle t.1 0 128 512),[]⟩ : Rec).fails = false
    unfold Tree.allocTail
    split <;> rfl
  · rw [hx.2.1]; trivial

def receive (t : Thread k) : Tree :=
  Tree.fixed 4 [handle t.1] (fun _ => 0) (Tree.relinquish t 124 (H.launch t))

theorem warp_gate (hw : wp t = 2) : H.Gate t 3 (Tree.barWarp t 119 (H.receive t)) := by
  refine (H.reserve t hw).advance ?_ ?_
  · intro i x hr hx here
    exact ⟨H.grant_ok hw hr hx here,rfl⟩
  · intro x hx bad; cases bad

theorem warpOffers (hw : wp t = 2) : H.PastOffers t 3 (fun _ o => o = ⟨119,0⟩) := by
  refine Gate.offers ?_
  intro u h
  refine ⟨_,_,H.warp_gate (h.trans hw),?_⟩
  intro x hx
  have he : x.recd = Tree.meetRecord u 3 119 0 true true [] true x.told := hx.2.2.2
  rw [he]; exact ⟨0,0,Tree.meetRecord_offer ..⟩

theorem handle_gate (hw : wp t = 2) : H.Gate t 4 (H.receive t) := by
  refine (H.warp_gate hw).advance ?_ ?_
  · intro i x hr hx here
    exact ⟨clean_call (H.warpOffers hw) hr hx here (fun _ _ => rfl) (fun _ _ => rfl),rfl⟩
  · intro x hx bad; cases bad

end Lachesis.SparseAttention.History
