import Kernels.DeepSeekRouter.Buffer
import Kernels.AllReduce.Ring.Thread

/-! # Indexing the two grids and their warps -/

namespace Lachesis.Router
open Front

export AllReduce (thread_ext)

variable {S : Launches} {g : Gate} {a b : Launched}

namespace History
variable (H : History g S a b)
include H

theorem launches_two : S.launches.length = 2 := by rw [H.launches]; rfl

theorem threads (κ : Fin S.launches.length) : S.launches[κ].ℓ.nthreads = 256 := by
  rw [KLaunch.nthreads,(H.contract.blocks _ (H.member κ)).1]
  rfl

theorem blocks (κ : Fin S.launches.length) :
    S.launches[κ].ℓ.nctas = if κ.val = 0 then rows a.ℓ else 8 := by
  have h := κ.isLt.trans_eq H.launches_two
  have eq : some S.launches[κ] = S.launches[κ.val]? := (List.getElem?_eq_getElem κ.isLt).symm
  rcases (show κ.val = 0 ∨ κ.val = 1 by omega) with e|e
  · conv_rhs at eq => rw [e,H.launches]
    have first : S.launches[κ] = a := Option.some.inj eq
    rw [first,e,KLaunch.nctas,H.contract.main.1]
    simp [PTX.vol]
  · conv_rhs at eq => rw [e,H.launches]
    have next : S.launches[κ] = b := Option.some.inj eq
    rw [next,e,KLaunch.nctas,H.contract.cluster.1]
    rfl

theorem coords (t : S.Thread) :
    t.1.val < 2 ∧ t.2.1.val < (if t.1.val = 0 then rows a.ℓ else 8) ∧ t.2.2.val < 256 := by
  exact ⟨t.1.isLt.trans_eq H.launches_two,t.2.1.isLt.trans_eq (H.blocks _),
    t.2.2.isLt.trans_eq (H.threads _)⟩

theorem thread {j c n : Nat} (hj : j < 2)
    (hc : c < if j = 0 then rows a.ℓ else 8) (hn : n < 256) :
    ∃! t : S.Thread, t.1.val = j ∧ t.2.1.val = c ∧ t.2.2.val = n := by
  let κ : Fin S.launches.length := ⟨j,by rwa [H.launches_two]⟩
  let t : S.Thread := ⟨κ,⟨c,by rw [H.blocks]; exact hc⟩,⟨n,by rw [H.threads]; exact hn⟩⟩
  exact ⟨t,⟨rfl,rfl,rfl⟩,fun _ h => thread_ext h.1 h.2.1 h.2.2⟩

theorem same_warp (t : S.Thread) (lane : Fin 32) :
    ∃! u : S.Thread, u.1.val = t.1.val ∧ u.2.1.val = t.2.1.val ∧
      u.2.2.val/32 = t.2.2.val/32 ∧ u.2.2.val%32 = lane.val := by
  obtain ⟨j,c,n⟩ := H.coords t
  obtain ⟨u,⟨a,b,d⟩,_⟩ := H.thread j c
    (show 32*(t.2.2.val/32) + lane.val < 256 by omega)
  refine ⟨u,⟨a,b,by omega,by omega⟩,?_⟩
  rintro v ⟨p,q,x,y⟩
  exact thread_ext (p.trans a.symm) (q.trans b.symm) (by omega)

theorem cluster_slot {i : Nat} (hi : i < 2048) :
    ∃! t : S.Thread, t.1.val = 1 ∧ 256 * t.2.1.val + t.2.2.val = i := by
  obtain ⟨t,⟨a,b,c⟩,_⟩ := H.thread (show 1 < 2 by decide)
    (c := i / 256) (by simp; omega) (n := i%256) (by omega)
  refine ⟨t,⟨a,by omega⟩,?_⟩
  rintro u ⟨p,q⟩
  have := (H.coords u).2.2
  exact thread_ext (p.trans a.symm) (by omega) (by omega)

variable (t : S.Thread)

theorem lanes : (S.prog.env t).lanes = full := by
  obtain ⟨κ, c, u⟩ := t
  have size := H.threads κ
  have e : (S.prog.env ⟨κ,c,u⟩).lanes = (S.launches[κ].ℓ.env S.launches[κ].d c u).lanes := by
    simp only [Launches.prog]
    split <;> rfl
  rw [e, KLaunch.env_lanes, List.filter_eq_self.mpr]
  · decide +kernel
  · intro a ha
    rw [List.mem_range] at ha
    rw [decide_eq_true_eq]
    have := lt_of_lt_of_eq u.isLt size
    exact lt_of_lt_of_eq (by omega) size.symm

theorem mates : (S.prog.env t).mates full = List.finRange 32 := by
  rw [Env.mates, H.lanes t]
  decide +kernel

theorem peers : (S.prog.env t).peers full = 32 := by
  rw [Env.peers, H.mates, List.length_finRange]

end History
end Lachesis.Router
