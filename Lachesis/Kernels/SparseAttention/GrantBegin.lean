import Kernels.SparseAttention.GrantEdges
import Kernels.SparseAttention.NamedProgress

/-! # Crossing the entry barrier from a grant

As in StartPath.after_bar, but the receiving operation here is either
an after-fence or an allocator rather than an ordinary access. -/

namespace Lachesis.SparseAttention.Grant
open Front Exec History Named

variable {k : KLaunch} {d : KDecoded} {H : History k d} {c i j p : Nat}
    {t u : Thread k} {x y a : H.E} {v : Val} {b : Bar}

theorem found (ha : H.X.ev a = .own t (t,i) 2 (arrival t.1 b v)) :
    ∃ r w, (H.runs t)[i]? = some r ∧ Mark t.1 b r v w := by
  obtain ⟨s,j,_,w,at_,_,_,ea⟩ := Named.arrives (b := b) (c := t.1) ha
    (by simp [In,Exec.fp,ha,arrival,Ev.fp])
  have eq := ea.symm.trans ha
  simp only [Event.own.injEq,Prod.mk.injEq] at eq
  obtain ⟨rfl,⟨_,rfl⟩,_,eq⟩ := eq
  unfold arrival at eq
  cases eq
  obtain ⟨r,hr,h⟩ := at_.found
  exact ⟨r,w,hr,h⟩

theorem crossing {z : Ev Loc} (same : u.1 = t.1) (le : H.start t ≤ i)
    (he : H.X.ev y = .own t (t,i) p z) :
    ∃ l a r, H.Entered u l ∧ H.X.ev a = .own u (u,l) 2 (arrival u.1 .start r) ∧
      (H.X.tcAfterFence y ∨ H.X.allocator y → H.X.BasePath a y) := by
  obtain ⟨_,_,eq,h⟩ := H.own he
  cases eq
  obtain ⟨_,hit,_⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨j,s,_,w,_,hw⟩ := first_bar le (List.getElem?_eq_some_iff.mp hit).1.le
  obtain ⟨q,hq⟩ := H.earlier he (.inl (show j < i by omega)) (n := 3) (j := 0)
    (z := passage t.1 .start (w.own 2) (w.own 3)) (by rw [own_at hw]; rfl)
  obtain ⟨a,l,r,_,ha,_,hs⟩ := Named.prior hq same (H.setup.thread u)
  rw [← same] at ha
  obtain ⟨_,_,hy,mk⟩ := found ha
  have entered : H.Entered u l := by
    rcases at_front (H.past_of ha) hy with no|⟨m,w,hm,rfl⟩
    · exact (no.1 _ (List.mem_of_getElem? mk.1) _ (List.mem_singleton_self _)
        _ (List.mem_singleton_self _)).elim
    · exact ⟨m,w,hm,hy⟩
  refine ⟨l,a,r,entered,ha,?_⟩
  intro kind
  have last : H.X.CausalPo q y :=
    ⟨H.po hq he (.inl (by omega)),by simp [Exec.allocator,tcgen05,hq,passage],
     .inr (.inr kind)⟩
  exact (hs.base (not_restrictedFence_acc ha) (not_restrictedFence_acc hq)).trans last.base

theorem before {z : Ev Loc} (grant : Edge H c x false)
    (hc : t.1.val = c) (le : H.start t ≤ i)
    (he : H.X.ev y = .own t (t,i) p z)
    (kind : H.X.tcAfterFence y ∨ H.X.allocator y) : H.X.BaseCause x y := by
  cases grant with
  | @grant u _ _ _ _ _ block _ _ hr ev =>
    obtain ⟨l,a,_,entered,ha,path⟩ := crossing (u := u) (Fin.ext (block.trans hc.symm)) le he
    obtain ⟨m,v,bound,hb⟩ := entered
    have lt := grant_before hr hb (bar_meet u m v) bound (by decide)
    exact (BaseCause.of_po_acc (H.po ev ha (.inl lt)) ev ha).path (path kind)

theorem ordered (grant : Edge H c x false) (free : Edge H c y true) :
    H.X.BaseCause x y := by
  cases free with
  | @free t i m u _ r hc hw _ hr shape last he =>
    have site : Warp.MeetR r (.meet t.1 (wp t) full m) ⟨2150,Nat.pair 512 0⟩ u.ins :=
      ⟨0,0,by rcases shape with rfl|rfl <;> rfl⟩
    refine before grant hc (free_start hr (H.past_of he) hw site last) he (.inr ?_)
    rw [allocator_acc he,tcgen05,he]

end Lachesis.SparseAttention.Grant
#print axioms Lachesis.SparseAttention.Grant.ordered
