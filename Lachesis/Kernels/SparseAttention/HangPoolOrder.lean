import Kernels.SparseAttention.HangPool

/-! # The two allocation updates of warp two precede the return by warp three -/

namespace Lachesis.SparseAttention.History.Pool
open Front Warp Exec Progress

variable {k : KLaunch} {d : KDecoded} {H : History k d} {c n m : Nat} {x y : H.E}

theorem prior (q : H.Pool c (n+1) y) : ∃ x, H.Pool c n x := by
  cases q with
  | release hw zero hc hr shape ev =>
    obtain ⟨_,_,_,x,hj,hx,legal⟩ := grant_seen hw zero (H.past_of ev) hr shape
    exact ⟨x,.grant hw zero hc hj hx legal⟩
  | @free t i m v r _ hw zero hc hr shape last ev =>
    let u : Thread k := (t.1,⟨64,by rw [H.setup.nthreads]; decide⟩)
    obtain ⟨j,a,s,en,ea⟩ := free_prior (u := u) hr hw shape last ev rfl
    have wu : wp u = 2 := by simp [wp,u]
    have lead : ln u = 0 := by simp [ln,u]
    obtain ⟨_,_,x,_,hj,hx⟩ := permit_seen wu lead (H.past_of ea) en
    exact ⟨x,.release wu lead hc hj (.inl rfl) hx⟩

theorem ne (p : H.Pool c n x) (q : H.Pool c m y) (lt : n < m) : x ≠ y := by
  rintro rfl
  exact lt.ne (p.rank_eq q)

private theorem before (p : H.Pool c n x) (hn : n < 2) :
    ∃ t : Thread k, ∃ i a, t.1.val = c ∧ H.X.ev x = .own t (t,i) 2 (.acc a) ∧
      ∀ j, H.Entered t j → H.Past t j → i < j := by
  cases p with
  | grant hw zero hc hr ev legal =>
    refine ⟨_,_,_,hc,ev,?_⟩
    rintro j ⟨m,v,hm,hj⟩ _
    exact grant_before hr hj (bar_meet _ m v) hm (by decide)
  | release hw zero hc hr shape ev =>
    refine ⟨_,_,_,hc,ev,?_⟩
    intro j en past
    obtain ⟨l,v,a,lt,hl,ha⟩ := permit_seen hw zero past en
    obtain rfl := unique (.release hw zero hc hr shape ev) (.release hw zero hc hl (.inl rfl) ha)
    obtain rfl := (Prod.mk.inj (Event.own.inj (ev.symm.trans ha)).2.1).2
    exact lt
  | free => omega

theorem to_free (p : H.Pool c n x) (q : H.Pool c 2 y) (lt : n < 2) : H.X.Cause x y := by
  obtain ⟨u,l,a,hc,hx,first⟩ := before p lt
  refine BaseCause.cause ?_ (p.ne q lt) p.mode.2.2.2.2.1 q.mode.2.2.2.2.1
  cases q with
  | @free t i m v r _ hw _ hc' hr shape last ev =>
    have site : (r.own[0]?).bind (·[0]?) =
        some (.meet (.meet t.1 (wp t) full m) ⟨2150,Nat.pair 512 0⟩ v.ins) := by
      rcases shape with rfl|rfl <;> rfl
    have le := free_start hr (H.past_of ev) hw ⟨0,0,site⟩ last
    obtain ⟨e,h⟩ := H.earlier ev (.inr ⟨rfl,show 0 < 2 by decide⟩) (n := 0) (j := 0)
      (z := .meet (.meet t.1 (wp t) full m) ⟨2150,Nat.pair 512 0⟩ v.ins)
      (by rw [own_at hr]; exact site)
    obtain ⟨j,b,s,en,eb,path⟩ :=
      after_bar le h (by simp [tcgen05,h]) (u := u) (Fin.ext (hc.trans hc'.symm))
    have out : H.X.CausalPo e y := ⟨H.po h ev (.inr ⟨rfl,by decide⟩),
      by simp [Exec.allocator,tcgen05,h],.inr (.inr (.inr (by simp [Exec.allocator,tcgen05,acc?,ev])))⟩
    exact BasePath.po_acc (path.trans out.base) (H.po hx eb (.inl (first _ en (H.past_of eb))))
      hx (by simp [tcgen05,eb,Named.arrival])

theorem forward (p : H.Pool c n x) (q : H.Pool c m y) (lt : n < m) : H.X.Cause x y := by
  have distinct := p.ne q lt
  have gx := p.mode.2.2.2.2.1
  have gy := q.mode.2.2.2.2.1
  by_cases free : m = 2
  · subst m
    exact p.to_free q lt
  cases q with
  | grant => omega
  | free => contradiction
  | @release t i v r _ hw hl hc hr shape ev =>
    obtain rfl := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ lt)
    cases p with
    | grant hw' hl' hc' hr' ev' _ =>
      obtain rfl := same_leader (hc.trans hc'.symm) (hw.trans hw'.symm) (hl.trans hl'.symm)
      have meet : MeetR r (.meet t.1 (wp t) full 4) ⟨124,0⟩ v.ins := by
        refine ⟨0,0,?_⟩
        rcases shape with rfl|rfl <;> rfl
      have ij := grant_before hr' hr meet (by decide) (by decide)
      exact (BaseCause.of_po_acc (H.po ev' ev (.inl ij)) ev' ev).cause distinct gx gy

end Lachesis.SparseAttention.History.Pool
#print axioms Lachesis.SparseAttention.History.Pool.forward
