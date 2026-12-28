import Kernels.MoeDispatch.Finish.Election
import Kernels.MoeDispatch.Observed
import Kernels.MoeDispatch.Meet.Lanes
import Kernels.MoeDispatch.Meet.Compare

/-! # Where the lane-zero offer came from

A completed shuffle wait guarantees a lane-zero arrival. The issuing
rule ties its argument to that of the offer. The same ordinal can
appear only once on the actual path, even when a wait is cut short. -/

namespace Lachesis.Dispatch
open Front Exec Warp

variable {S : Launches} {C : Calls} {H : History S C} {t : S.Thread}

namespace Finish

theorem peers (H : History S C) (hk : t.1.val/8%6 = 1) :
    (S.prog.env t).peers Lachesis.full = 32 := by
  have size : S.launches[t.1].ℓ.nthreads = 256 := by
    rw [H.contract.call,hk]
    simp only [Calls.run,KLaunch.nthreads,PTX.vol,Nat.mul_one]
    rfl
  have lt := (H.kernel_dims t hk).2
  have eq : (S.prog.env t).lanes = (S.launches[t.1].ℓ.env S.launches[t.1].d t.2.1 t.2.2).lanes := by
    obtain ⟨κ,c,u⟩ := t
    simp only [Launches.prog]
    split <;> rfl
  rw [Env.peers_full,eq,KLaunch.env_lanes,List.filter_eq_self.mpr]
  · rfl
  · intro q _
    rw [List.filter_eq_self.mpr]
    · exact full_names q
    intro k hk
    have := List.mem_range.mp hk
    exact decide_eq_true (by omega)

theorem shuffle_offer {P : H.Prefix t (Router.PairSupplied (S:=S) t.1)} {j r n x u : Nat}
    (p : Send.Plan P j r n x u) (hu : u < 32) :
    ((P.recd (shuffleAt p.triggerAt n u)).own[0]?).bind (·[0]?) =
      some (.meet ((S.prog.env t).meet Lachesis.full (Send.beforeDone n u))
        ⟨Site.lastWarp,vote n u p.last.bid.done⟩ p.last.bid.offers.ins) := by
  rw [Send.Plan.triggerAt,shuffle_at p.post.path hu,shuffle]
  split <;> rfl

theorem shuffle_wait {P : H.Prefix t (Router.PairSupplied (S:=S) t.1)} {j r n x u : Nat}
    (p : Send.Plan P j r n x u) (hk : t.1.val/8%6 = 1) (hu : u < 32) :
    (P.recd (shuffleAt p.triggerAt n u)).own[1]? =
      some [.acc ⟨[(S.prog.env t).meet Lachesis.full (Send.beforeDone n u)],
        .read .weak (.wait (.reached 32)) (p.last.bid.offers.own 1)⟩] := by
  rw [Send.Plan.triggerAt,shuffle_at p.post.path hu,shuffle]
  conv => rhs; rw [← peers (t:=t) H hk]
  split <;> rfl

theorem shuffle_lt {P : H.Prefix t (Router.PairSupplied (S:=S) t.1)} {j r n x u : Nat}
    (p : Send.Plan P j r n x u) (hu : u < 32) :
    shuffleAt p.triggerAt n u < p.endStep :=
  (p.post.path.record (shuffle_mem p.last hu)).2.1

end Finish
end Lachesis.Dispatch
#print axioms Lachesis.Dispatch.Finish.shuffle_wait
