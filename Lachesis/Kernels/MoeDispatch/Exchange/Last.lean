import Kernels.MoeDispatch.Exchange.Answer

/-!
# The last announcement

At the end of a call, only stores up to that call count. In a stall,
a still pending reader excludes a rewrite even in the full done set.
-/

namespace Lachesis.Dispatch.Exchange.Flags
open Front Exec

variable {S : Launches} {C : Calls} {H : History S C} (F : Flags H)
    {i j s r : Nat} {w e : H.E} {l : Option Nat × Loc}

theorem posted_at (hw : F.sent i s r w) : H.X.launchAt w = grid i s := by
  obtain ⟨_,_,_,at_,ev⟩ := F.posts hw
  exact (H.own_launch ev).trans at_

theorem last (hs : s < 8) (hr : r < 8) (hw : F.sent i s r w)
    (hl : l ∈ globalBytes r (offset C.capacity i s) 4) (wr : H.X.Writes e)
    (hit : H.X.In e l) (limit : ∀ j, F.sent j s r e → j%2 = i%2 → j ≤ i) :
    e = w ∨ H.X.co e w := by
  by_cases init : H.X.IsInit e
  · obtain ⟨ww,ni,_⟩ := F.post hw
    have wl : H.X.In w l := by rwa [In,F.post_fp hr hw]
    exact .inr (H.ok.wf.co_init _ _ init ww ⟨l,hit,wl⟩ (fun h => ni (h ▸ init)))
  obtain ⟨j,par,he⟩ := F.writes hs hr hl wr init hit
  rcases (limit j he par).eq_or_lt with eq|lt
  · subst j
    exact .inl (F.once he hw)
  · exact .inr (F.co hs hr he hw lt par)

theorem leaves (hs : s < 8) (hr : r < 8) (hw : F.sent i s r w) :
    Dispatch.leaves H.X (i/2) r (offset C.capacity i s) (tag C.before i) := by
  obtain ⟨ww,_,value⟩ := F.post hw
  have where_ := F.posted_at hw
  unfold grid launch at where_
  intro b hb
  have nth := AllReduce.globalBytes.get (m := r) (off := offset C.capacity i s) hb
  refine ⟨w,⟨ww,b,by rw [F.post_fp hr hw]; exact nth,by rw [value]; rfl⟩,.inr (by omega),?_⟩
  intro e hit bound co
  have wr := (H.ok.wf.co_wf _ _ co).2.1
  rcases F.last hs hr hw (List.mem_of_getElem? nth) wr hit (fun j he par => by
    have in_call := bound.resolve_left (F.post he).2.1
    have at_ := F.posted_at he
    unfold grid launch at at_
    omega) with rfl|opposite
  · exact H.ok.wf.co_irrefl _ co
  exact H.ok.co_cycle co opposite

/-- An absent exit excludes the next announcement. The sender would need
the receiver to have advanced to an intervening exchange. -/
theorem latest (hs : s < 8) (hr : r < 8)
    {t : S.Thread} (idx : t.1.val = grid i r)
    (absent : ∀ q k e, H.X.ev e ≠ .own t q k .exit)
    (he : F.sent j s r e) (par : j%2 = i%2) : j ≤ i := by
  by_contra! later
  obtain ⟨k,v,ik,hv,_⟩ := F.crossed hs hr he (i := i) (by omega)
  obtain ⟨u,_,_,hu,ev⟩ := F.posts hv
  obtain ⟨le,rank,prev⟩ := earlier hr ik idx hu
  obtain ⟨q,y,f,exit⟩ := H.stream_exit (u := t) (t := u) (b := v)
    (by simp [thOf,ev]) le rank prev
  exact absent q y f exit

end Lachesis.Dispatch.Exchange.Flags
#print axioms Lachesis.Dispatch.Exchange.Flags.leaves
