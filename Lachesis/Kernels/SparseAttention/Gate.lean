import Kernels.SparseAttention.Cursor
import Kernels.SparseAttention.Points

/-! # Identifying all offers at a prologue meeting

A lane that has made any offer at count m must have reached the gate.
Transit to the following gate uses only records strictly before the
designated meeting. -/

namespace Lachesis.SparseAttention.History
open Front Warp

variable {k : KLaunch} {d : KDecoded} {t : Thread k} {H : History k d}
  {i j n m p : Nat} {r : Rec} {a : Action} {next : Told → Pick → Tree}

def Gate (H : History k d) (t : Thread k) (m : Nat) (q : Tree) : Prop :=
  ∀ ⦃n r l o ins⦄, (H.runs t)[n]? = some r → MeetR r l o ins → H.Past t n →
    m ≤ (H.st t n).meets → ∃ i ≤ n, H.Cursor t i m q

theorem initial_gate (H : History k d) (t : Thread k) :
    H.Gate t 0 (Tree.program t (tasks k H.runs t.1)) :=
  by intro n r l o ins hr hx past bound; exact ⟨0,Nat.zero_le _,H.program t⟩

theorem meet_visible {l o ins} (hx : MeetR r l o ins) : r ≠ ⟨[],[]⟩ := by
  rintro rfl
  simp [MeetR] at hx

theorem Gate.advance (h : H.Gate t m (.ask a next)) {q : Tree}
    (check : ∀ {i x}, (H.runs t)[i]? = some (Tree.Item.recd x) → x.AtNode m a x.recd →
      H.Here t i → x.Good ∧ next x.told x.pick = q)
    (step : ∀ {x : Tree.Item}, x.AtNode m a x.recd →
      a.meets = 0 → ∀ {l o ins}, ¬MeetR x.recd l o ins) :
    H.Gate t (m+a.meets) q := by
  intro n r l o ins hr hx past bound
  obtain ⟨i,le,hc⟩ := h hr hx past (by omega)
  obtain ⟨j,x,low,hi,_,count,hj,node,more⟩ := hc.seek le hr (meet_visible hx)
  have lt : j < n := by
    by_contra! nge
    obtain rfl := le_antisymm hi nge
    obtain rfl := Option.some.inj (hr.symm.trans hj)
    by_cases hm : a.meets = 0
    · exact step node hm hx
    omega
  obtain ⟨good,eq⟩ := check hj node (past j lt)
  exact ⟨_,lt,eq ▸ more good⟩

end Lachesis.SparseAttention.History

namespace Lachesis.SparseAttention.History
open Front Warp

variable {k : KLaunch} {d : KDecoded} {t : Thread k} {H : History k d}
  {i j n m p pc arg : Nat} {r : Rec} {a : Action} {next : Told → Pick → Tree}

/-- The first action reached on every peer has the same site and argument. -/
theorem Gate.offers (gate : ∀ u : Thread k, wp u = wp t →
    ∃ a next, H.Gate u m (.ask a next) ∧
      ∀ x : Tree.Item, x.AtNode m a x.recd →
        MeetR x.recd (.meet u.1 (wp u) full m) ⟨pc,arg⟩ x.told.ins) :
    H.PastOffers t m (fun _ o => o = ⟨pc,arg⟩) := by
  intro u n r o ins hr hx past
  obtain ⟨_,he⟩ := H.count hr hx
  obtain ⟨hc,hw,_,cm⟩ := Loc.meet.inj he
  obtain ⟨a,next,h,did⟩ := gate u hw.symm
  obtain ⟨i,le,hcurs⟩ := h hr hx past cm.le
  obtain ⟨j,x,_,_,_,mt,hj,node,-⟩ := hcurs.seek le hr (meet_visible hx)
  have hy := did x node
  obtain rfl := H.once hr hj hx hy (cm.symm.trans mt.symm)
  obtain rfl := Option.some.inj (hr.symm.trans hj)
  rw [hc,hw] at hx
  exact H.same_offer hr hx hy

theorem clean_call {ok : Offers → Bool} {tail : Told → Pick → List (List (Ev Loc))}
    {ord : Bool} {x : Tree.Item}
    (check : H.PastOffers t m (fun _ o => o = ⟨pc,arg⟩))
    (hr : (H.runs t)[i]? = some x.recd)
    (node : x.AtNode m
      (Tree.meeting t pc arg ord ok tail (fun _ _ => true) (fun _ _ => True)) x.recd)
    (here : H.Here t i)
    (ok_ : ∀ ins, (∀ q o, ins q = some o → o = ⟨pc,arg⟩) → ok ins = true)
    (safe : ∀ u v, (⟨tail u v,[]⟩ : Rec).fails = false) : x.Good := by
  have e : x.recd = Tree.meetRecord t m pc arg ord (ok x.told.ins)
      (tail x.told x.pick) true x.told := node.2.2.2
  obtain ⟨site,pass,_⟩ := check.record (pre := []) hr (congrArg StepOut.own e) here
    (fun _ _ e => congrArg Offer.site e) (ok_ _) (by rw [e]; exact id)
  constructor
  · rw [e,Tree.meetRecord,site,pass]
    exact safe _ _
  · rw [node.2.1]; trivial

theorem clean_shuffle {x : Tree.Item}
    (check : H.PastOffers t m (fun _ o => o = ⟨pc,arg⟩))
    (hr : (H.runs t)[i]? = some x.recd)
    (node : x.AtNode m
      (Tree.meeting t pc arg false (fun _ => true) (fun _ _ => [])
        (fun u _ => (u.ins 0).isSome) (fun u _ => (u.ins 0).map Offer.arg = some arg)) x.recd)
    (here : H.Here t i) : x.Good := by
  have e : x.recd = Tree.meetRecord t m pc arg false true [] (x.told.ins 0).isSome x.told :=
    node.2.2.2
  obtain ⟨site,_,all⟩ := check.record (pre := []) hr (congrArg StepOut.own e) here
    (fun _ _ e => congrArg Offer.site e) (fun _ => rfl) (by rw [e]; exact id)
  obtain ⟨o,ho,rfl⟩ := all 0
  constructor
  · rw [e,Tree.meetRecord,site,ho]; rfl
  · rw [node.2.1]
    change (x.told.ins 0).map Offer.arg = _
    rw [ho]; rfl

end Lachesis.SparseAttention.History
