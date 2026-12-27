import Kernels.DeepSeekRouter.Sync.RoundJoin

/-! # Publication across a cluster round

At the end of a round, either use the wait event itself or a later
event of its thread. An earlier ordinary event of another thread need
only precede the matching arrival in the issuing records. -/

namespace Lachesis.Router.History
open Front Exec

variable {gate : Gate} {S : Launches} {A B : Launched} (H : History gate S A B)
    {t u : S.Thread} {d i j k l m pc p q n site : Nat} {a b : H.E} {x y : Ev Location}
    {v w : Told}

theorem round_wait (hb : H.X.ev b = .own u (u,q) 2 y) (ht : t.1.val = 1) (hu : u.1.val = 1)
    (wr : (H.runs u)[q]? = some (Cluster.wait (S:=S) u m pc d v)) :
    ∃ i n site w a, (H.runs t)[i]? = some (Cluster.arrive (S:=S) t n site d w) ∧
      H.X.ev a = .own t (t,i) 2 (.acc ⟨[(some 1,.cround 0 d)],
        .rmw (.strong (.relaxed,.release) .cluster) .rendezvousArrive none (w.own 2)⟩) ∧
      H.X.BasePath a b := by
  obtain ⟨i,j,hk,ho⟩ := H.own hb
  obtain rfl : q = i := (Prod.mk.inj hk).2
  rw [ownAt,wr] at ho
  cases j with
  | succ j => simp [Cluster.wait,Dispatch.rendezvous] at ho
  | zero =>
    have eq : y = .acc ⟨[(S.prog.env u).round d],
        .read (.strong .acquire .cluster) (.wait (.reached (S.prog.env u).cluSize)) (v.own 2)⟩ :=
      (Option.some.inj ho).symm
    rw [eq,H.round_word hu,H.cluster_size hu] at hb
    exact H.round_joined ht hu hb

theorem round_arrival (hb : H.X.ev b = .own u (u,j) l y) (ht : t.1.val = 1) (hu : u.1.val = 1)
    (wr : (H.runs u)[q]? = some (Cluster.wait (S:=S) u m pc d v)) (lt : q < j)
    (tb : H.X.tcgen05 b = false := by simp [tcgen05, *]) :
    ∃ i n site w a, (H.runs t)[i]? = some (Cluster.arrive (S:=S) t n site d w) ∧
      H.X.ev a = .own t (t,i) 2 (.acc ⟨[(some 1,.cround 0 d)],
        .rmw (.strong (.relaxed,.release) .cluster) .rendezvousArrive none (w.own 2)⟩) ∧
      H.X.BasePath a b := by
  have wait : ownAt H.runs u q 2 0 = some (.acc ⟨[(S.prog.env u).round d],
      .read (.strong .acquire .cluster) (.wait (.reached (S.prog.env u).cluSize)) (v.own 2)⟩) := by
    rw [ownAt,wr]; rfl
  obtain ⟨z,hz⟩ := H.earlier hb (.inl lt) wait
  obtain ⟨i,n,site,w,a,hr,he,path⟩ := H.round_wait hz ht hu wr
  have po := CausalPo.ordinary (H.po hz hb (.inl lt)) (by simp [tcgen05,hz]) tb
  exact ⟨i,n,site,w,a,hr,he,path.trans po.base⟩

theorem round_to_wait (ha : H.X.ev a = .own t (t,i) k x) (hb : H.X.ev b = .own u (u,q) 2 y)
    (ht : t.1.val = 1) (hu : u.1.val = 1)
    (ar : (H.runs t)[p]? = some (Cluster.arrive (S:=S) t n site d w)) (ip : i < p)
    (wr : (H.runs u)[q]? = some (Cluster.wait (S:=S) u m pc d v))
    (ta : H.X.tcgen05 a = false := by simp [tcgen05, *]) : H.X.BasePath a b := by
  obtain ⟨_,_,_,_,_,hr,he,path⟩ := H.round_wait hb ht hu wr
  have po := H.po ha he (.inl (ip.trans_eq (ClusterWord.unique H ar hr)))
  exact (CausalPo.ordinary po ta (by simp [tcgen05,he])).base.trans path

theorem round_path (ha : H.X.ev a = .own t (t,i) k x) (hb : H.X.ev b = .own u (u,j) l y)
    (ht : t.1.val = 1) (hu : u.1.val = 1)
    (ar : (H.runs t)[p]? = some (Cluster.arrive (S:=S) t n site d w)) (ip : i < p)
    (wr : (H.runs u)[q]? = some (Cluster.wait (S:=S) u m pc d v)) (qj : q < j)
    (ta : H.X.tcgen05 a = false := by simp [tcgen05, *])
    (tb : H.X.tcgen05 b = false := by simp [tcgen05, *]) : H.X.BasePath a b := by
  obtain ⟨_,_,_,_,_,hr,he,path⟩ := H.round_arrival hb ht hu wr qj tb
  have po := H.po ha he (.inl (ip.trans_eq (ClusterWord.unique H ar hr)))
  exact (CausalPo.ordinary po ta (by simp [tcgen05,he])).base.trans path

theorem round_cause (ha : H.X.ev a = .own t (t,i) k x) (hb : H.X.ev b = .own u (u,j) l y)
    (ht : t.1.val = 1) (hu : u.1.val = 1)
    (ar : (H.runs t)[p]? = some (Cluster.arrive (S:=S) t n site d w)) (ip : i < p)
    (wr : (H.runs u)[q]? = some (Cluster.wait (S:=S) u m pc d v)) (qj : q < j)
    (ta : H.X.tcgen05 a = false := by simp [tcgen05, *])
    (tb : H.X.tcgen05 b = false := by simp [tcgen05, *])
    (pa : H.X.proxy a = .generic := by simp [proxy, *])
    (pb : H.X.proxy b = .generic := by simp [proxy, *])
    (ad : H.X.address a = H.X.address b := by simp [address,Ev.fp, *]) :
    H.X.Cause a b :=
  H.ok.base_cause (H.round_path ha hb ht hu ar ip wr qj ta tb) pa pb ad

end Lachesis.Router.History
