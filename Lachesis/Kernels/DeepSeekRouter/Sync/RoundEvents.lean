import Kernels.MegaMoeEightGpus.OrderCause
import Kernels.DeepSeekRouter.Sync.RoundStep
import Kernels.DeepSeekRouter.Threads
import Kernels.DeepSeekRouter.Count
import Proofs.Kit.Launch

/-! # One arrival per participant per cluster word -/

namespace Lachesis.Router
open Front Exec

variable {gate : Gate} {S : Launches} {A B : Launched} {t : S.Thread}

namespace History

theorem round_loc (t : S.Thread) (d : Nat) :
    (S.prog.env t).round d = (some t.1.val,Loc.cround (S.launches[t.1].ℓ.clusters.clu t.2.1.val) d) := by
  obtain ⟨κ,c,u⟩ := t
  simp only [Launches.prog]
  split <;> rfl

variable (H : History gate S A B)

include H in
theorem cluster_id (ht : t.1.val = 1) : S.launches[t.1].ℓ.clusters.clu t.2.1.val = 0 := by
  have h := (Cluster.limits H ht).1
  obtain ⟨hg,hc,_⟩ := Cluster.shape H ht
  change t.2.1.val < 8 at h
  rw [KLaunch.clusters,hg,hc]
  generalize t.2.1.val = k at *
  interval_cases k <;> rfl

include H in
theorem round_word (ht : t.1.val = 1) (d : Nat) : (S.prog.env t).round d = (some 1,Loc.cround 0 d) := by
  rw [round_loc,H.cluster_id ht,ht]

include H in
theorem cluster_size (ht : t.1.val = 1) : (S.prog.env t).cluSize = 2048 := by
  have h : (S.prog.env t).cluSize = PTX.vol S.launches[t.1].ℓ.cluster * S.launches[t.1].ℓ.nthreads := by
    obtain ⟨κ,c,u⟩ := t
    simp only [Launches.prog]
    split <;> rfl
  rw [h,(Cluster.shape H ht).2.1,H.threads]
  rfl

theorem own_cluster {e : H.E} {q k x} (ev : H.X.ev e = .own t q k x) (ht : t.1.val = 1) :
    H.X.cluOf e = (1,0) := by
  obtain ⟨_,_,_,_,_,hc,hl,_⟩ := H.graph
  rw [cluOf,ctaOf_own ev,hc,hl]
  change (t.1.val,S.launches[t.1.val]?.elim t.2.1.val (·.ℓ.clusters.clu t.2.1.val)) = _
  rw [List.getElem?_eq_getElem t.1.isLt]
  exact Prod.ext ht (H.cluster_id ht)

end History

namespace ClusterWord
variable (H : History gate S A B)
    {s z : TState Reg} {d m pc : Nat} {v : Told}

include H in
private theorem one (h : Next (S.prog.env t) s (Cluster.arrive (S:=S) t m pc d v) z) :
    s.clu = 2*d ∧ z.clu = s.clu+1 := by
  rcases ClusterWord.next H h with ⟨hq,-⟩|⟨hz,_,_,_,⟨he,eq⟩|⟨_,eq⟩⟩
  · simp [Quiet,Cluster.arrive,Dispatch.rendezvous,History.round_loc,Ev.fp] at hq
  · have hi : d = s.clu/2 := by
      simp only [Cluster.arrive,Dispatch.rendezvous,History.round_loc] at eq
      simp at eq
      grind
    exact ⟨by omega,hz⟩
  · simp [Cluster.arrive,Cluster.wait,Dispatch.rendezvous] at eq

include H in
private theorem lower : ∀ {rs s} {i : Nat}, Issues (S.prog.env t) s rs z →
    rs[i]? = some (Cluster.arrive (S:=S) t m pc d v) → s.clu ≤ 2*d
  | [],_,_,_,hl => by simp at hl
  | _::_,_,0,⟨_,h,_⟩,hl => by cases hl; exact (one H h).1.le
  | _::_,_,_+1,⟨_,h,tail⟩,hl => by
    have hm := lower tail hl
    rcases ClusterWord.next H h with ⟨_,hh⟩|⟨hh,_⟩ <;> omega

include H in
private theorem ordered : ∀ {rs s} {i j : Nat} {m' pc' v' d'}, Issues (S.prog.env t) s rs z →
    rs[i]? = some (Cluster.arrive (S:=S) t m pc d v) →
    rs[j]? = some (Cluster.arrive (S:=S) t m' pc' d' v') → i < j → d < d'
  | [],_,_,_,_,_,_,_,_,hl,_,_ => by simp at hl
  | _::_,_,_,0,_,_,_,_,_,_,_,lt => by omega
  | _::_,_,0,_+1,_,_,_,_,⟨_,h,tail⟩,hl,hr,_ => by
    cases hl
    obtain ⟨hs,hz⟩ := one H h
    have hm := lower H tail hr
    omega
  | _::_,_,_+1,_+1,_,_,_,_,⟨_,_,tail⟩,hl,hr,lt =>
    ordered tail hl hr (Nat.lt_of_succ_lt_succ lt)

theorem unique {i j : Nat} {m' pc' v'} (hi : (H.runs t)[i]? = some (Cluster.arrive (S:=S) t m pc d v))
    (hj : (H.runs t)[j]? = some (Cluster.arrive (S:=S) t m' pc' d v')) : i = j := by
  obtain ⟨z,h⟩ := H.issued.1 t
  rcases Nat.lt_trichotomy i j with lt|eq|lt
  · exact (lt_irrefl _ (ordered H h hi hj lt)).elim
  · exact eq
  · exact (lt_irrefl _ (ordered H h hj hi lt)).elim

end ClusterWord
end Lachesis.Router
