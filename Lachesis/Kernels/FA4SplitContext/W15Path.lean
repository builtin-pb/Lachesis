import Kernels.FA4SplitContext.W15Order
import Kernels.FA4SplitContext.W15Reply

/-! # Matching any forward warp through its first unproved load

The argument is by meeting ordinal within one CTA and one warp.
Only visible earlier records participate in the induction. Thus the
same lemma works under prefixes with replies missing at the boundary. -/

namespace Lachesis.FA4SplitContext.W15
open Front Flow Prepare
open Dispatch (Location)

variable {c : Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {K : Table} {x w stop n m : Nat} {z : State}
  {es xs : List (Entry Location)}

def Paths (H : History c S p f a) (x w : Nat) (K : Table) (stop : Nat) : Prop :=
  ∀ u : S.Thread, u.1.val = 1 → u.2.1.val = x → u.2.2.val/32 = w →
    ∃ es xs z n, es <+: xs ∧ K.accepts xs ∧ Script H u K stop 0 es ∧ Nonempty (Combine.Path H u xs z n)

variable (F : Frame H)
include F

set_option maxHeartbeats 1300000 in
theorem selected (paths : Paths H x w K stop) (early : m < stop) :
    ∀ t : S.Thread, t.1.val = 1 → t.2.1.val = x → t.2.2.val/32 = w →
      Combine.Selected H t m (K.site m) (K.value m) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro t ht tx tw u same sameX warp i k j o ins hit seen
    have hu := same.trans ht
    have ux := sameX.trans tx
    have uw := warp.trans tw
    have meet : (S.prog.env t).meet full m = (S.prog.env u).meet full m := by
      rw [History.meet,History.meet,same,sameX,warp]
    rw [meet] at hit
    obtain ⟨es,xs,z,n,pref,ok,plan,⟨P⟩⟩ := paths u hu ux uw
    rcases locate_offer P pref plan early hit with got | ⟨small,later,post⟩
    · exact got
    obtain ⟨e,stage,y,ev⟩ := seen
    obtain ⟨entry,q,hx,role,_,hq,shape,bad⟩ := cut P pref plan small post
    have vis := H.visible_before ev later hq
    exfalso
    apply bad
    cases role with
    | plain _ _ value => exact value hq shape vis
    | pinned _ _ value => exact value P ok hx q hq shape vis
    | speaks _ announce =>
      obtain ⟨report,answer⟩ := announce q shape
      rw [answer]
      obtain ⟨v,first,_⟩ := report
      have prev := Combine.ordered H (t:=u) (i:=P.pre.length) (k:=0) (b:=0)
        (m:=meetings P.done)
        (o:=⟨K.site (meetings P.done),K.value (meetings P.done) (S.prog.env u).lane⟩)
        (ins:=v) (by rw [ownAt,hq]; exact first) hit later
      exact reply F hu (ih _ prev (prev.trans early) u hu ux uw) hq (announce q shape).1 vis

theorem past (P : Combine.Path H t xs z n) (ht : t.1.val = 1)
    (ok : K.accepts xs) (pref : es <+: xs) (plan : Script H t K stop 0 es)
    (paths : Paths H t.2.1.val (t.2.2.val/32) K stop)
    (post : P.post ≠ [])
    (vis : ∀ r, (H.runs t)[P.pre.length]? = some r → H.Visible t P.pre.length r) :
    es.length ≤ P.done.length := by
  by_contra! lt
  obtain ⟨entry,q,hx,role,lim,hq,shape,bad⟩ := cut P pref plan lt post
  apply bad
  cases role with
  | plain _ _ value => exact value hq shape (vis q hq)
  | pinned _ _ value => exact value P ok hx q hq shape (vis q hq)
  | speaks one announce =>
    obtain ⟨report,answer⟩ := announce q shape
    rw [answer]
    rw [one] at lim
    exact reply F ht (selected F paths lim t ht rfl rfl) hq report (vis q hq)

theorem complete (P : Combine.Path H t xs z n) (ht : t.1.val = 1)
    (ok : K.accepts xs) (plan : Script H t K stop 0 xs)
    (paths : Paths H t.2.1.val (t.2.2.val/32) K stop)
    (vis : ∀ r, (H.runs t)[P.pre.length]? = some r → H.Visible t P.pre.length r) :
    P.post = [] := by
  by_contra post
  have length := past F P ht ok ⟨[],List.append_nil _⟩ plan paths post vis
  obtain ⟨_,_,hx,_⟩ := P.cut post
  exact length.not_gt (List.getElem?_eq_some_iff.mp hx).1

end Lachesis.FA4SplitContext.W15

#print axioms Lachesis.FA4SplitContext.W15.complete
