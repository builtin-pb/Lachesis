import Kernels.FA4SplitContext.CScanOrder

/-! # No visible disagreement stops a combine lane during the scan

Induct on the meeting number, using the actual issued paths of the
peers in the same CTA. The proof makes no assumption on their suffixes.
-/

namespace Lachesis.FA4SplitContext.CScan
open Front Flow Prepare

variable {c : Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {b m stop x n : Nat} {z : State}
  {es xs : List (Entry (Option Nat × Loc))}

private def Paths (H : History c S p f a) (x b stop : Nat) : Prop :=
  ∀ u : S.Thread, u.1.val = 2 → u.2.1.val = x →
    ∃ es xs z n, es <+: xs ∧ Script H u b stop 0 es ∧ Nonempty (Combine.Path H u xs z n)

variable (F : Frame H) (inputs : ∀ u : S.Thread, u.1.val = 2 → Inputs H u 11)

include F inputs in
set_option maxHeartbeats 1300000 in
private theorem selected_offer (paths : Paths H x b stop) (limit : stop ≤ 11) (early : m < stop) :
    ∀ t : S.Thread, t.1.val = 2 → t.2.1.val = x →
      Combine.Selected H t m (site b m) (operand c b m) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro t ht tx u same sameX warp i k j o ins hit seen
    have hu := same.trans ht
    have ux := sameX.trans tx
    have meet : (S.prog.env t).meet full m = (S.prog.env u).meet full m := by
      rw [History.meet,History.meet,same,sameX,warp]
    rw [meet] at hit
    obtain ⟨es,xs,z,n,pref,plan,⟨P⟩⟩ := paths u hu ux
    rcases locate_offer P pref plan early hit with got | ⟨small,later,post⟩
    · exact got
    obtain ⟨e,stage,y,ev⟩ := seen
    obtain ⟨entry,q,role,lim,hq,shape,bad⟩ := cut P pref plan small post
    have vis := H.visible_before ev later hq
    exfalso
    apply bad
    cases role with
    | plain _ _ value => exact value ((inputs u hu).mono (by omega)) hq shape vis
    | shfl eq =>
      subst entry
      have report := reported shape
      obtain ⟨v,first,_⟩ := report
      have prev := Combine.ordered H (t:=u) (i:=P.pre.length) (k:=0) (b:=0)
        (m:=meetings P.done)
        (o:=⟨site b (meetings P.done),operand c b (meetings P.done) (S.prog.env u).lane⟩)
        (ins:=v) (by rw [ownAt,hq]; exact first) hit later
      exact Combine.reply F hu (ih _ prev (prev.trans early) u hu ux) hq (reported shape) vis

include F inputs in
private theorem past (P : Combine.Path H t xs z n) (ht : t.1.val = 2)
    (pref : es <+: xs) (plan : Script H t b stop 0 es) (paths : Paths H t.2.1.val b stop)
    (limit : stop ≤ 11) (post : P.post ≠ [])
    (vis : ∀ r, (H.runs t)[P.pre.length]? = some r → H.Visible t P.pre.length r) :
    es.length ≤ P.done.length := by
  by_contra! lt
  obtain ⟨entry,q,role,lim,hq,shape,bad⟩ := cut P pref plan lt post
  apply bad
  cases role with
  | plain _ _ value => exact value ((inputs t ht).mono (by omega)) hq shape (vis q hq)
  | shfl eq =>
    subst entry
    have early : meetings P.done < stop := lim
    exact Combine.reply F ht (selected_offer F inputs paths limit early t ht rfl)
      hq (reported shape) (vis q hq)

theorem past_front {R : Combine.Replies}
    (P : Combine.Path H t (Combine.trace t c p a b R) z 790)
    (F : Frame H) (ht : t.1.val = 2) (hb : b < c.batch)
    (lo : 2*c.q b ≤ t.2.1.val) (hi : t.2.1.val < 2*c.q (b+1))
    (inputs : ∀ u : S.Thread, u.1.val = 2 → Inputs H u 11)
    (post : P.post ≠ [])
    (vis : ∀ r, (H.runs t)[P.pre.length]? = some r → H.Visible t P.pre.length r) :
    (front t c p a b).length ≤ P.done.length := by
  refine past F inputs P ht ⟨_,rfl⟩ (front_script H ht hb) ?_ (by split <;> decide) post vis
  intro u hu ux
  obtain ⟨z,run⟩ := Combine.path H hu hb (ux.symm ▸ lo) (ux.symm ▸ hi) R
  exact ⟨_,_,_,_,⟨_,rfl⟩,front_script H hu hb,run⟩

theorem past_back (P : Combine.Path H t (back t c p a) z 86)
    (F : Frame H) (ht : t.1.val = 2) (ended : 2*c.queries ≤ t.2.1.val)
    (inputs : ∀ u : S.Thread, u.1.val = 2 → Inputs H u 11)
    (vis : ∀ r, (H.runs t)[P.pre.length]? = some r → H.Visible t P.pre.length r) :
    P.post = [] := by
  by_contra post
  have paths : Paths H t.2.1.val 0 8 := by
    intro u hu ux
    obtain ⟨z,run⟩ := Combine.idle H hu (ux.symm ▸ ended)
    exact ⟨_,_,_,_,⟨[],List.append_nil _⟩,back_script H hu,run⟩
  have length := past F inputs P ht ⟨[],List.append_nil _⟩ (back_script H ht)
    paths (by decide) post vis
  obtain ⟨_,_,hx,_⟩ := P.cut post
  exact length.not_gt (List.getElem?_eq_some_iff.mp hx).1

end Lachesis.FA4SplitContext.CScan

#print axioms Lachesis.FA4SplitContext.CScan.past_front
#print axioms Lachesis.FA4SplitContext.CScan.past_back
