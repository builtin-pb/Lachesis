import Kernels.SparseAttention.CancelIssue

/-! # The two directions of response ordering

A consumer waits on its request's signal. Before any subsequent
request the scheduler waits for the consumer's acknowledgment, then
crosses the proxy fence. The scheduler itself also consumes each
response, ordering each earlier asynchronous write before the next. -/

namespace Lachesis.SparseAttention.CLC.Clock
open Front Shield Exec

variable {k : KLaunch} {d : KDecoded} {t u : Thread k} {H : History k d}
  {start : Thread k → Nat} {C : Clock H start} {i j n p m x : Nat} {s e q : H.E}
  {v : Val} {y : Ev Loc}

theorem waited_for (h : C.Site t i) (lt : 7*n+4 < C.now t i)
    (he : H.X.ev e = .own t (t,i) p y) (ht : H.X.tcgen05 e = false) :
    ∃ (u : Thread k) (l x : Nat) (s a : H.E) (w : Val), u.1.val = t.1.val ∧
      C.Request u l n x s ∧ H.X.ev a = .unit s (.signal (mb t.1 229624) (.mb 0 (-16)) w) ∧
      H.X.BasePath a e ∧ H.X.Before a e := by
  obtain ⟨j,hj,h4⟩ := h.previous (p := 4) (n := n) (by decide) (.inl le_rfl) lt
  obtain ⟨q,hq,hb,po,_,hq'⟩ := prior (Due.wait h4) hj rfl he
  obtain ⟨u,l,a,hc,seat,bef,path⟩ := from_seat hq (n := n) (by omega) (p := 1) (by decide)
  have hp := path.trans (CausalPo.ordinary po (by simp [tcgen05,hq',waited]) ht).base
  cases seat with
  | @signal x w s hw hh hs ha =>
    rw [hc] at ha
    exact ⟨u,l,x,s,a,w,hc,⟨hh,hw,hs⟩,ha,hp,bef.trans hb⟩

theorem Request.prior_signal (h : C.Request t i n x s) (lt : m < n) :
    ∃ (u : Thread k) (l x' : Nat) (s' a : H.E) (w : Val), u.1.val = t.1.val ∧
      C.Request u l m x' s' ∧ H.X.ev a = .unit s' (.signal (mb t.1 229624) (.mb 0 (-16)) w) ∧
      H.X.BasePath a s ∧ H.X.Before a s :=
  waited_for h.hit.toSite (by have := h.hit.low; omega) h.issue
    (by simp [tcgen05,h.issue,AsyncOp.tcgen05,AsyncOp.committed])

theorem Request.fenced (h : C.Request t i n x s) (lt : m < n)
    (hc : t.1.val = u.1.val) (hu : Reader u) (hj : C.Hit u j m 5)
    (he : H.X.ev e = .own u (u,j) 0 (loaded u.1 v)) :
    ∃ f g, H.X.ev f = .own t (t,g) 0 (.fence (.proxy (.sp .shared))) ∧
      H.X.ctaOf f = u.1.val ∧ H.X.BaseCause e f ∧ H.X.BasePath f s := by
  obtain ⟨g,hg,h1⟩ := h.hit.toSite.previous (p := 1) (n := n) (by decide) (.inr h.hw)
    (by have := h.hit.last (by decide); omega)
  obtain ⟨_,hr,hmark⟩ := h1.rec_
  cases hmark
  obtain ⟨f,hf⟩ := H.earlier h.issue (m := g) (n := 0) (j := 0) (.inl hg)
    (z := .fence (.proxy (.sp .shared))) (by rw [own_at hr]; rfl)
  have ft : H.X.tcgen05 f = false := by simp [tcgen05,hf]
  refine ⟨f,g,hf,(show H.X.ctaOf f = t.1.val from H.graph.own_cta hf).trans hc,?_,
    (CausalPo.ordinary (H.po hf h.issue (.inl hg)) ft
      (by simp [tcgen05,h.issue,AsyncOp.tcgen05,AsyncOp.committed])).base⟩
  obtain ⟨d,hd,h0⟩ := h1.toSite.previous (p := 0) (n := n) (by decide) (.inr h.hw)
    (by have := h1.last (by decide); omega)
  obtain ⟨q,hq,_,po,_,hq'⟩ := prior (Due.ready h.hw h0) hd hc hf
  obtain ⟨a,l,w,ha,seat,_,path⟩ := from_seat hq lt (p := chair u) (chair_bound hu)
  generalize hch : chair u = p at seat
  cases seat with
  | note ht hh hw =>
    obtain rfl := chair_unique ht hu (Fin.ext ha) hch.symm
    have lj : j < l := by
      by_contra! hle
      have := hj.toSite.mono hh.le hle
      have := hh.last (by decide)
      have := hj.last (by decide)
      omega
    have pre := (CausalPo.ordinary (H.po he hw (.inl lj)) (by simp [tcgen05,he,loaded])
      (by simp [tcgen05,hw,arrival])).base
    have post := (CausalPo.ordinary po (by simp [tcgen05,hq',waited]) ft).base
    exact BasePath.reach (pre.trans (path.trans post))

end Lachesis.SparseAttention.CLC.Clock
