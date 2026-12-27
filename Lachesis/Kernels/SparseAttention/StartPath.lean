import Kernels.SparseAttention.BarCover
import Kernels.SparseAttention.NamedCover
import Proofs.Kit.Matrix.Handoff

/-! # The CTA barrier carries every initialization to the body -/

namespace Lachesis.SparseAttention.History
open Front Warp Exec Named

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t u : Thread k}
  {i j p : Nat} {x : Ev Loc} {a e q : H.E}

theorem after_bar (le : H.start t ≤ i) (he : H.X.ev e = .own t (t,i) p x)
    (nt : H.X.tcgen05 e = false) (hc : u.1 = t.1) :
    ∃ j a r, H.Entered u j ∧ H.X.ev a = .own u (u,j) 2 (arrival t.1 .start r) ∧
      H.X.BasePath a e := by
  obtain ⟨i',_,eq,hy⟩ := H.own he
  obtain rfl : i = i' := congrArg Prod.snd eq
  obtain ⟨_,hr,_⟩ := Option.bind_eq_some_iff.mp hy
  obtain ⟨len,_⟩ := List.getElem?_eq_some_iff.mp hr
  obtain ⟨j,s,m,w,hm,hw⟩ := first_bar le len.le
  obtain ⟨q,hq⟩ := H.earlier he (.inl (show j < i by omega)) (n := 3) (j := 0)
    (z := passage t.1 .start (w.own 2) (w.own 3)) (by rw [own_at hw]; rfl)
  have waited : (plan H t.1 .start).wait () (turn (H.runs t) t.1 .start j + 1) q :=
    ⟨t,j,_,_,⟨rfl,H.setup.thread t,_,hw,rfl,rfl⟩,rfl,hq⟩
  have hh := ((rules (Named.covered H t.1 .start)).good H.ok q).wait waited
  obtain ⟨a,⟨t',l,r,_,ha,_,seat',ea⟩,_,heard⟩ := hh.reached 0 (Nat.zero_lt_succ _)
    u.2.val (H.setup.thread u)
  obtain rfl : t' = u := Prod.ext ((Fin.ext ha.block).trans hc.symm) (Fin.ext seat')
  obtain ⟨ho,hs⟩ := heard (.of_cta ea hq (by
    rw [H.graph.own_cta ea,H.graph.own_cta hq]
    exact congrArg Fin.val hc) rfl rfl)
  have last : H.X.CausalPo q e :=
    ⟨H.po hq he (.inl (by omega)),by simp [allocator,tcgen05,hq,passage],
     .inl (by rw [nt]; simp [tcgen05,hq,passage])⟩
  refine ⟨l,a,r,?_,ea,(Obs.path H.ok ho hs).trans last.base⟩
  obtain ⟨y,hy,mk⟩ := ha.found
  rcases at_front (H.past_of ea) hy with no|⟨m,v,hm,rfl⟩
  · exact (no.1 _ (List.mem_of_getElem? mk.1) _ (List.mem_singleton_self _)
      _ (List.mem_singleton_self _)).elim
  · exact ⟨m,v,hm,hy⟩

theorem seed_path (le : H.start t ≤ i) (he : H.X.ev e = .own t (t,i) p x)
    (nt : H.X.tcgen05 e = false) (hc : u.1 = t.1) {w} (hw : w ∈ bank u) :
    ∃ j z, j < H.start u ∧ (H.runs u)[j]? = some (fresh u.1 w) ∧
      H.X.ev z = .own u (u,j) 0 (.acc ⟨mb u.1 w.1,.fresh w.2⟩) ∧ H.X.BasePath z e := by
  obtain ⟨l,a,r,en,ha,path⟩ := after_bar le he nt hc
  have past := H.past_of ha
  have started := en.eq past
  obtain ⟨j,hj,hr⟩ := init_prior past en hw
  obtain ⟨z,hz⟩ := H.earlier ha (.inl hj) (n := 0) (j := 0)
    (z := .acc ⟨mb u.1 w.1,.fresh w.2⟩) (by rw [own_at hr]; rfl)
  have first : H.X.CausalPo z a := ⟨H.po hz ha (.inl hj),
    by simp [allocator,tcgen05,hz],.inl (by simp [tcgen05,hz,ha,arrival])⟩
  exact ⟨j,z,by omega,hr,hz,first.base.trans path⟩

theorem started (H : History k d) : CLC.Started H H.start := by
  refine ⟨fun h l _ => post h l,fun h l r => pre h l r,
    fun c ht hu et eu rt ru => one_seed c ht hu et eu rt ru,?_⟩
  intro t i p x e le he nt b
  let u : Thread k := (t.1,⟨k.leader t.1 0 full % 32,by have := H.setup.nthreads; omega⟩)
  have wu : wp u = 0 := by unfold wp u; simp
  have el : elected u := by unfold elected; rw [wu]; simp [ln,u]
  have hw : (CLC.offset b,CLC.count b) ∈ bank u := by
    rw [bank,if_pos el,if_pos wu]
    cases b <;> decide +kernel
  obtain ⟨j,z,hj,hr,hz,path⟩ := seed_path le he nt (u := u) rfl hw
  exact ⟨u,j,z,rfl,hj,hr,hz,path⟩

end Lachesis.SparseAttention.History
#print axioms Lachesis.SparseAttention.History.started
