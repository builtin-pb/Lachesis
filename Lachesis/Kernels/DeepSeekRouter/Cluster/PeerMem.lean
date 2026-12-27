import Kernels.DeepSeekRouter.Cluster.Shared

namespace Lachesis.Router.Cluster
open Front Flow

variable {g : Gate} {S : Launches} {a b : Launched} {t : S.Thread}
    (H : History g S a b) (ht : t.1.val = 1)

def remote (r : Region) (cta : Nat) : Nat :=
  sharedGeneric + cta * 16777216 + r.start

private theorem remote_position {r : Region} {cta o : Nat} (ho : o < r.size) :
    (remote r cta + o - sharedGeneric) / PTX.ctaSharedWindow = cta ∧
    (remote r cta + o - sharedGeneric) % PTX.ctaSharedWindow = r.start + o := by
  have := r.below
  unfold remote
  rw [show PTX.ctaSharedWindow = 16777216 from rfl]
  omega

private theorem in_window {b w start cta o : Nat}
    (lt : start + o < w) (hc : cta < 8) :
    b ≤ b + cta*w + start + o ∧ b + cta*w + start + o - b < 8*w := by
  constructor
  · omega
  apply Nat.lt_of_lt_of_le _ (Nat.mul_le_mul_right w hc)
  rw [Nat.succ_mul]
  omega

private theorem remote_range {r : Region} {cta o : Nat} (hc : cta < 8) (ho : o < r.size) :
    sharedGeneric ≤ remote r cta + o ∧
    remote r cta + o - sharedGeneric < 8*PTX.ctaSharedWindow := by
  have : r.start + o < 16777216 := by have := r.below; omega
  rw [show PTX.ctaSharedWindow = 16777216 from rfl]
  exact in_window this hc

private theorem generic_shared {k : KLaunch} {d : KDecoded} {addr c u al j off : Nat} {l : Loc}
    (range : sharedGeneric ≤ addr ∧ addr-sharedGeneric < PTX.vol k.clusters.shape * PTX.ctaSharedWindow)
    (map : k.clusters.cta c ((addr-sharedGeneric) / PTX.ctaSharedWindow) = j)
    (disp : (addr-sharedGeneric) % PTX.ctaSharedWindow = off)
    (loc : (d.vars k.dyn).locate j u .shared al off = some l) :
    k.locate d c u .generic al addr = some l := by
  rw [KLaunch.locate,Vars.locateIn_generic,ite_eq_left range,map,disp,loc]

include H ht

private theorem remote_loc {r : Region} {cta o al : Nat}
    (hc : cta < 8) (ho : o < r.size) (ha : o % al = 0) (hd : al ∣ 16) :
    (S.prog.env t).locate .generic al (remote r cta + o) =
      some (r.byte cta o) := by
  let K : Clusters := ⟨(8,1,1),(8,1,1)⟩
  have c := (limits H ht).1
  have hr : K.cta (rank t) cta = cta := by
    simp [K,Clusters.cta,Clusters.id,pos,Nat.mod_eq_of_lt hc,Nat.div_eq_of_lt hc,
      Nat.div_eq_of_lt c,Nat.div_eq_of_lt (Nat.mod_lt (rank t) (by decide : 0 < 8))]
  obtain ⟨div,mod⟩ := remote_position (cta := cta) ho
  have range : sharedGeneric ≤ remote r cta + o ∧
      remote r cta + o - sharedGeneric < PTX.vol K.shape * PTX.ctaSharedWindow := by
    rw [show PTX.vol K.shape = 8 from rfl]
    exact remote_range hc ho
  obtain ⟨hK,hD,hC⟩ := config H ht
  have here : S.launches[t.1].ℓ.locate S.launches[t.1].d (rank t) (tid t) .generic al
      (remote r cta+o) = some (.byte r.decl.name (some (cta,none)) o) := by
    refine generic_shared (j := cta) ?_ ?_ mod ?_
    · rw [hK]; exact range
    · rw [hK,div]; exact hr
    · rw [hD,hC]; exact r.locate _ _ ho ha hd
  rw [History.locate,here]
  change some (some t.1.val,Loc.byte r.decl.name (some (cta,none)) o) = _
  rw [ht]; rfl

theorem remote_word {cta i : Nat} (hc : cta < 8) (hi : i < 256) :
    (S.prog.env t).bytes .generic 4 4 (remote .hist cta + 4*i) =
      some (Region.hist.word cta i) := by
  have lt : 4*i < Region.hist.size := by change 4*i < 1024; omega
  simp only [Env.bytes,remote_loc H ht hc lt (show 4*i % 4 = 0 by omega) (by decide),
    Option.isSome_some,guard,↓reduceIte,Option.bind_eq_bind,Option.pure_def,Option.bind_some]
  unfold Region.word Region.bytes
  apply mapM_some
  intro j hj
  rw [Nat.add_assoc]
  exact remote_loc H ht hc (by change 4*i+j < 1024; have := List.mem_range.mp hj; omega)
    (Nat.mod_one _) (by decide)

theorem mapa {cta : Nat} (hc : cta < 8) :
    (S.prog.env t).mapa (window t + 1152) cta = some (cta * 16777216 + 1152) := by
  have c := (limits H ht).1
  have hv : PTX.vol S.launches[t.1].ℓ.cluster = 8 := by rw [(shape H ht).2.1]; rfl
  have div : (window t + 1152) / PTX.ctaSharedWindow = rank t := by
    change (rank t * 16777216 + 1152) / 16777216 = _
    omega
  have mod : (window t + 1152) % PTX.ctaSharedWindow = 1152 := by
    change (rank t * 16777216 + 1152) % 16777216 = _
    omega
  have eq : (S.prog.env t).mapa = mapaOf (PTX.vol S.launches[t.1].ℓ.cluster) := by
    obtain ⟨κ,u,v⟩ := t
    simp only [Launches.prog]
    split <;> rfl
  rw [eq,hv,mapaOf,div,mod,ite_eq_left ⟨c,hc⟩]
  rfl

end Lachesis.Router.Cluster
