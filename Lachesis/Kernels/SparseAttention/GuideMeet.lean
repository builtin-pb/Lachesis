import Kernels.SparseAttention.GuideSteps

/-! # A script entry discharges the operand checks at a meeting -/

namespace Lachesis.SparseAttention.History
open Front Warp CLC

variable {k : KLaunch} {d : KDecoded} {t : Thread k} {H : History k d}
    {lo m p i j pc arg : Nat} {q : Tree} {r : Rec} {cs : List Call}
    {x : Tree.Item} {a : Action} {next : Told → Pick → Tree}
    {ord : Bool} {ok : Offers → Bool} {tail : Told → Pick → List (List (Ev Loc))}

def Call.fixed (pc arg : Nat) : Call := ⟨pc,some arg⟩

theorem agreed {o : Offer} {l : Fin 32} (h : agrees (some (.fixed pc arg)) l o) :
    o = ⟨pc,arg⟩ := by
  obtain ⟨_,e,hp,ha⟩ := h
  cases e
  cases o
  exact congrArg₂ Offer.mk hp (ha arg rfl)

theorem fixed_offers (off : H.PastOffers t m (agrees (some (.fixed pc arg)))) :
    H.PastOffers t m (fun _ o => o = ⟨pc,arg⟩) := fun hr hx past => agreed (off hr hx past)

theorem not_reply {l o ins} (h : MeetR r l o ins) (c : Nat) : receipt c r = false := by
  unfold receipt
  split
  · rename_i eq
    obtain ⟨_,_,hh⟩ := h
    obtain ⟨st,hs,he⟩ := Option.bind_eq_some_iff.mp hh
    rw [eq] at hs
    have hm := List.mem_of_getElem? he
    rw [List.mem_singleton.mp (List.mem_of_getElem? hs)] at hm
    simp at hm
  · rfl

theorem Ready.meeting {call : Call}
    (one : a.meets = 1)
    (offer : ∀ x : Tree.Item, x.AtNode m a x.recd →
      MeetR x.recd (.meet t.1 (wp t) full m) ⟨pc,arg⟩ x.told.ins)
    (given : agrees (some call) (env k d t).lane ⟨pc,arg⟩)
    (check : ∀ {lo j x}, H.AtStep t lo m p a j x → H.Here t j →
      H.PastOffers t m (agrees (some call)) → x.Good)
    (more : ∀ {lo j x}, H.AtStep t lo m p a j x → H.Here t j → x.Good →
      H.Guide t (j+1) (m+1) p cs (next x.told x.pick)) :
    H.Ready t m p (call::cs) (.ask a next) := by
  intro lo
  refine .step ?_ ?_ ?_
  · intro j x h
    have hx := offer x h.node
    refine ⟨fun _ => ⟨_,_,_,hx⟩,?_⟩
    intro o ins ho
    rw [H.same_offer h.hr ho hx]
    exact given
  · intro j x h here off
    exact check h here (off (by omega))
  · intro j x h here good
    rw [one,not_reply (offer x h.node)]
    exact more h here good

theorem meeting_offer {present : Told → Pick → Bool} {check : Told → Pick → Prop}
    (x : Tree.Item) (h : x.AtNode m (Tree.meeting t pc arg ord ok tail present check) x.recd) :
    MeetR x.recd (.meet t.1 (wp t) full m) ⟨pc,arg⟩ x.told.ins := by
  have he : x.recd = Tree.meetRecord t m pc arg ord (ok x.told.ins) (tail x.told x.pick)
      (present x.told x.pick) x.told := h.2.2.2
  rw [he]
  exact ⟨0,0,Tree.meetRecord_offer ..⟩

theorem Ready.uniform
    (test : ∀ ins, (∀ q o, ins q = some o → o = ⟨pc,arg⟩) → ok ins = true)
    (safe : ∀ u v, (⟨tail u v,[]⟩ : Rec).fails = false)
    (more : H.Ready t (m+1) p cs q) :
    H.Ready t m p (.fixed pc arg::cs)
      (.ask (Tree.meeting t pc arg ord ok tail (fun _ _ => true) (fun _ _ => True)) fun _ _ => q) := by
  refine meeting rfl meeting_offer ⟨_,rfl,rfl,fun _ e => (Option.some.inj e)⟩ ?_
    (fun _ _ _ => more _)
  intro lo j x h here off
  exact clean_call (fixed_offers off) h.hr h.node here test safe

theorem Ready.bar {b : Bar} (more : H.Ready t (m+1) p cs q) :
    H.Ready t m p (.fixed pc b.id.val::cs) (Tree.bar t pc b q) :=
  .uniform (fun _ heard => arg_agrees heard (fun _ _ e => congrArg Offer.arg e))
    (fun _ _ => rfl) more

theorem Ready.elect (more : H.Ready t (m+1) p cs q) :
    H.Ready t m p (.fixed pc 0::cs) (Tree.elect t pc q) :=
  .uniform (fun _ _ => rfl) (fun _ _ => rfl) more

theorem Ready.tcWait {flag : Bool} (more : H.Ready t (m+1) p cs q) :
    H.Ready t m p (.fixed pc 0::cs) (Tree.tcWait t pc flag q) :=
  .uniform (fun _ _ => rfl) (fun _ _ => rfl) more

theorem Ready.barWarp (more : H.Ready t (m+1) p cs q) :
    H.Ready t m p (.fixed pc 0::cs) (Tree.barWarp t pc q) :=
  .uniform (fun _ _ => rfl) (fun _ _ => rfl) more

theorem Ready.shfl (more : H.Ready t (m+1) p cs q) :
    H.Ready t m p (.fixed pc arg::cs) (Tree.shfl t pc arg arg q) := by
  refine meeting rfl meeting_offer ⟨_,rfl,rfl,fun _ e => Option.some.inj e⟩ ?_
    (fun _ _ _ => more _)
  intro lo j x h here off
  exact clean_shuffle (fixed_offers off) h.hr h.node here

end Lachesis.SparseAttention.History
