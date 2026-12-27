import Kernels.SparseAttention.HangAt
import Kernels.SparseAttention.StartPath

/-! # The grant must have happened before a return or relinquish -/

namespace Lachesis.SparseAttention.History
open Front Warp Exec Progress

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t u : Thread k}
  {i j m p : Nat} {r : Rec} {x : H.E} {o : Offer} {ins : Offers}
  {v : Told} {q : Pick}

theorem free_start (hr : (H.runs t)[i]? = some r) (past : H.Past t i) (w : wp t = 3)
    (offer : MeetR r (.meet t.1 (wp t) full m) ⟨2150,Nat.pair 512 0⟩ ins)
    (last : m+1 = (H.agenda t).length) : H.start t ≤ i := by
  have lower : 2 ≤ (H.st t i).meets := by
    have cnt := (Loc.meet.inj (H.count hr offer).choose_spec).2.2.2
    rw [agenda,List.length_append,w] at last
    have intro_ : (introCalls 3).length = 3 := rfl
    omega
  obtain ⟨j,le,c⟩ := H.direct t w.ge hr offer past lower
  obtain ⟨l,y,_,hi,_,_,hl,node,_⟩ := c.seek le hr (meet_visible offer)
  have he : y.recd = Tree.meetRecord t 2 125 0 false (ArgOk 0 y.told.ins)
      (launchTail t y.told) true y.told := node.2.2.2
  have lt : l < i := by
    rcases hi.eq_or_lt with rfl|lt
    · have bar : MeetR y.recd (.meet t.1 (wp t) full 2) ⟨125,0⟩ y.told.ins := by
        rw [he]; exact ⟨0,0,Tree.meetRecord_offer ..⟩

      have bad : (125 : Nat) = 2150 := (offer_site hl bar).trans (offer_site hr offer).symm
      contradiction
    · exact lt
  have clean := clean_call (launch_offers (H := H) (t := t) (m := 2)
      (fun a hw => H.direct a (by omega))) hl node (past l lt)
    (fun _ heard => arg_agrees heard (fun _ _ e => congrArg Offer.arg e)) (fun _ _ => rfl)
  have en : H.Entered t l :=
    ⟨2,y.told,le_rfl,by rw [hl,((at_bar he).resolve_right
      (fun q => Bool.noConfusion (clean.1.symm.trans q.2))).2]⟩
  exact en.start_le.trans lt

theorem free_prior (hr : (H.runs t)[i]? = some r) (w : wp t = 3)
    (shape : r = returnRecord t m v ∨ r = (returnRecord t m v).fail)
    (last : m+1 = (H.agenda t).length) {y} (ev : H.X.ev x = .own t (t,i) 2 y)
    (hc : u.1 = t.1) : ∃ j a s, H.Entered u j ∧
      H.X.ev a = .own u (u,j) 2 (Named.arrival t.1 .start s) := by
  have site : (r.own[0]?).bind (·[0]?) =
      some (.meet (.meet t.1 (wp t) full m) ⟨2150,Nat.pair 512 0⟩ v.ins) := by
    rcases shape with rfl|rfl <;> rfl
  have le := free_start hr (H.past_of ev) w ⟨0,0,site⟩ last
  obtain ⟨e,h⟩ := H.earlier ev (.inr ⟨rfl,show 0 < 2 by decide⟩) (n := 0) (j := 0)
    (z := .meet (.meet t.1 (wp t) full m) ⟨2150,Nat.pair 512 0⟩ v.ins)
    (by rw [own_at hr]; exact site)
  obtain ⟨j,a,s,en,ea,_⟩ := after_bar le h (by simp [Exec.tcgen05,h]) hc
  exact ⟨j,a,s,en,ea⟩

theorem grant_index (hr : (H.runs t)[i]? = some (grantRecord t v q))
    {y : Told} {z : Pick} (hj : (H.runs t)[j]? = some (grantRecord t y z)) :
    i = j := by
  have a : MeetR (grantRecord t v q) (.meet t.1 (wp t) full 2)
      ⟨118,Nat.pair 512 (adr 229648)⟩ v.ins := ⟨0,0,rfl⟩
  have b : MeetR (grantRecord t y z) (.meet t.1 (wp t) full 2)
      ⟨118,Nat.pair 512 (adr 229648)⟩ y.ins := ⟨0,0,rfl⟩
  exact H.once hr hj a b ((Loc.meet.inj (H.count hr a).choose_spec).2.2.2.symm.trans
    (Loc.meet.inj (H.count hj b).choose_spec).2.2.2)

theorem grant_before (hr : (H.runs t)[i]? = some (grantRecord t v q))
    (hj : (H.runs t)[j]? = some r)
    (off : MeetR r (.meet t.1 (wp t) full m) o ins) (bound : 2 ≤ m) (ne : o.site ≠ 118) :
    i < j := by
  have g : MeetR (grantRecord t v q) (.meet t.1 (wp t) full 2)
      ⟨118,Nat.pair 512 (adr 229648)⟩ v.ins := ⟨0,0,rfl⟩
  by_contra! bad
  rcases bad.eq_or_lt with rfl|lt
  · exact ne ((offer_site hj off).trans (offer_site hr g).symm)
  have mono := H.monotone (i := j+1) (j := i) lt (List.getElem?_eq_some_iff.mp hr).1.le
  rw [H.counts hj ⟨_,_,_,off⟩,← (Loc.meet.inj (H.count hr g).choose_spec).2.2.2,
    ← (Loc.meet.inj (H.count hj off).choose_spec).2.2.2] at mono
  omega

theorem same_leader (h : u.1.val = t.1.val) (wk : wp u = wp t) (lk : ln u = ln t) :
    u = t := by
  unfold wp ln at *
  exact Prod.ext (Fin.ext h) (Fin.ext (by omega))

theorem given_grant (hr : (H.runs t)[i]? = some (grantRecord t v q))
    (hw : wp t = 2) (zero : ln t = 0) (hit : H.X.In x (.alloc t.1 1)) (ni : ¬H.X.IsInit x) :
    ∃ e y, H.X.ev e = .own t (t,i) 2 y := by
  have earlier : ∀ {j a y}, i < j → H.X.ev a = .own t (t,j) 2 y →
      ∃ e y, H.X.ev e = .own t (t,i) 2 y := by
    intro j a y lt ev
    obtain ⟨e,he⟩ := H.earlier ev (.inl lt) (n := 2) (j := 0)
      (z := .acc ⟨[.alloc t.1 1],.rmw .weak (.alloc (q.num 0) 16)
        (some (.wait (.room 16))) (v.own 2)⟩)
      (by rw [own_at hr]; simp [grantRecord,Tree.met,Tree.allocTail,zero])
    exact ⟨e,_,he⟩

  obtain ⟨u,j,hc,hl,r,y,hj,ch,_,ev⟩ := alloc hit ni
  cases ch with
  | grant w =>
    obtain rfl := same_leader hc (w.trans hw.symm) (hl.trans zero.symm)
    obtain rfl := grant_index hr hj
    exact ⟨x,y,ev⟩
  | release w z shape =>
    obtain rfl := same_leader hc (w.trans hw.symm) (hl.trans zero.symm)
    refine earlier (grant_before hr hj (o := ⟨124,0⟩) (ins := z.ins) (m := 4)
      ⟨0,0,?_⟩ (by decide) (by decide)) ev
    rcases shape with rfl|rfl <;> rfl
  | free w m last v shape =>
    obtain ⟨l,a,s,⟨n,ans,hn,hb⟩,ea⟩ := free_prior hj w shape last ev (Fin.ext hc.symm)
    exact earlier (grant_before hr hb (bar_meet t n ans) hn (by decide)) ea

end Lachesis.SparseAttention.History
#print axioms Lachesis.SparseAttention.History.given_grant
