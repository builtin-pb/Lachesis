import Kernels.SparseAttention.GuideMeet

/-! # The issue before a transfer and the warp-wide vote -/

namespace Lachesis.SparseAttention.History
open Front Warp CLC

variable {k : KLaunch} {d : KDecoded} {t : Thread k} {H : History k d}
    {m p pc arg : Nat} {q : Tree} {cs : List Call}

open Classical
/-- At a vote, the operand varies from lane to lane. The result is a
function of the warp and its meeting count alone. -/

noncomputable def ballot (H : History k d) (c w m : Nat) : Bool :=
  decide (∃ t i j l o ins, ownAt H.runs t i j l = some (.meet (.meet c w full m) o ins) ∧
    (voteOf .any ins != 0) = true)

theorem ballot_of {c w j l i : Nat} {o : Offer} {ins : Offers}
    (h : ownAt H.runs t i j l = some (.meet (.meet c w full m) o ins)) :
    H.ballot c w m = (voteOf .any ins != 0) := by
  apply Bool.eq_iff_iff.mpr
  rw [ballot,decide_eq_true_eq]
  constructor
  · rintro ⟨t',i',j',l',o',ins',h',yes⟩
    have eq : ins = ins' := funext fun q => Option.ext fun y =>
      (H.issued.2.1 _ _ _ _ _ _ _ h q y).trans (H.issued.2.1 _ _ _ _ _ _ _ h' q y).symm
    exact eq.symm ▸ yes
  · exact fun yes => ⟨_,_,_,_,_,_,h,yes⟩

theorem Ready.vote {v : Bool} {next : Bool → Tree}
    (more : H.Ready t (m+1) p cs (next (H.ballot t.1 (wp t) m))) :
    H.Ready t m p (⟨pc,none⟩::cs) (Tree.vote t pc v next) := by
  refine meeting rfl meeting_offer ⟨_,rfl,rfl,by simp⟩ ?_ ?_
  · intro lo j x h here off
    have he : x.recd = Tree.meetRecord t m pc v.toNat false true [] true x.told := h.node.2.2.2
    obtain ⟨pass,_,_⟩ := off.record (pre := []) h.hr (congrArg StepOut.own he) here
      (by rintro _ _ ⟨_,e,hp,_⟩; cases e; exact hp) (fun _ => rfl) (by rw [he]; exact id)
    exact ⟨by rw [he,Tree.meetRecord,pass]; rfl,by rw [h.node.2.1]; trivial⟩
  · intro lo j x h _ _
    obtain ⟨_,_,sent⟩ := H.sent h.hr (meeting_offer x h.node)
    rw [ballot_of sent] at more
    exact more _

theorem Ready.transfer {op : AsyncOp} {us : Told → List (Access Loc Nat .unit)}
    {next : Told → Pick → Tree} (more : ∀ u v, H.Ready t (m+1) p cs (next u v)) :
    H.Ready t m p (.fixed pc arg::cs)
      (.ask (Tree.transfer t pc arg op us (fun _ _ => True)) next) := by
  refine meeting (pc := pc) (arg := arg) rfl ?_ ⟨_,rfl,rfl,fun _ e => Option.some.inj e⟩ ?_
    (fun _ _ _ => more _ _ _)
  · intro x h
    rw [h.2.2.2]
    exact ⟨1,0,Tree.meetRecord_offer ..⟩
  · intro lo j x h here off
    have he : x.recd = ⟨[.issue op] :: (Tree.meetRecord t m pc arg false (ArgOk arg x.told.ins)
      [] true x.told).own,[us x.told]⟩ := h.node.2.2.2
    have off' : H.PastOffers t m (fun _ o => o = ⟨pc,arg⟩) := fixed_offers off
    obtain ⟨pass,test,_⟩ := off'.record (pre := [[.issue op]]) (tail := [])
      (v := x.told) (pc := pc) (arg := arg) (ord := false) (ok := ArgOk arg x.told.ins)
      (present := true) h.hr (congrArg StepOut.own he) here
      (fun _ _ e => congrArg Offer.site e)
      (fun heard => arg_agrees heard (fun _ _ e => congrArg Offer.arg e))
      (by rw [he]; exact id)
    exact ⟨by rw [he,Tree.meetRecord,pass,test]; rfl,by rw [h.node.2.1]; trivial⟩

end Lachesis.SparseAttention.History
