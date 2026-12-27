import Kernels.DeepSeekRouter.Cluster.Layout

namespace Lachesis.Router.Cluster
open Front Flow

variable {g : Gate} {S : Launches} {a b : Launched} {t : S.Thread}
    (H : History g S a b) (ht : t.1.val = 1)

include H ht

theorem config :
    S.launches[t.1].ℓ.clusters = ⟨(8,1,1),(8,1,1)⟩ ∧
    S.launches[t.1].ℓ.dyn = 0 ∧ S.launches[t.1].d = cluster.program := by
  rw [second H ht]
  exact ⟨by rw [KLaunch.clusters,H.contract.cluster.1,H.contract.cluster.2],
    (H.contract.blocks b (by simp)).2.1,kernel H⟩

private theorem own_loc (r : Region) {o al : Nat}
    (ho : o < r.size) (ha : o % al = 0) (hd : al ∣ 16) :
    (S.prog.env t).locate (.sp .shared) al (window t + r.start + o) =
      some (r.byte (rank t) o) := by
  let K : Clusters := ⟨(8,1,1),(8,1,1)⟩
  have c := (limits H ht).1
  have hr : K.rank (rank t) = rank t := by
    simp [K,Clusters.rank,Clusters.place,pos,Nat.mod_eq_of_lt c]; omega
  have := r.below
  have div : (window t + r.start + o) / PTX.ctaSharedWindow = rank t := by
    change (rank t * 16777216 + _ + _) / 16777216 = _
    omega
  have mod : (window t + r.start + o) % PTX.ctaSharedWindow = r.start + o := by
    change (rank t * 16777216 + _ + _) % 16777216 = _
    omega
  obtain ⟨hK,hD,hC⟩ := config H ht
  rw [History.locate]
  simp only [KLaunch.locate,Vars.locateIn,hK,hD,hC,div,mod,
    r.locate _ _ ho ha hd,ht]
  rw [ite_eq_left hr.symm]
  rfl

theorem own_bytes (r : Region) {o n : Nat}
    (hn : 0 < n) (he : o+n ≤ r.size) (ha : o % n = 0) (hd : n ∣ 16) :
    (S.prog.env t).bytes (.sp .shared) n n (window t + r.start + o) =
      some (r.bytes (rank t) o n) := by
  simp only [Env.bytes,own_loc H ht r (show o < r.size by omega) ha hd,
    Option.isSome_some,guard,↓reduceIte,Option.bind_eq_bind,Option.pure_def,Option.bind_some]
  apply mapM_some
  intro j hj
  rw [Nat.add_assoc]
  exact own_loc H ht r (by have := List.mem_range.mp hj; omega) (Nat.mod_one _) (by decide)

theorem own_word (r : Region) {i : Nat} (hi : 4*i+4 ≤ r.size) :
    (S.prog.env t).bytes (.sp .shared) 4 4 (window t + r.start + 4*i) =
      some (r.word (rank t) i) :=
  own_bytes H ht r (by decide) hi (by omega) (by decide)


end Lachesis.Router.Cluster
