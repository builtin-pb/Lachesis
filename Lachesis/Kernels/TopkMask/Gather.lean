import Kernels.TopkMask.PostEvents
import Kernels.TopkMask.LaneStage

/-! # A peer already at a rendezvous

The meeting can have the same clock as the leader's spin, but the
meeting's record itself increases the clock. In particular a copied
row with no opening barrier cannot be mistaken for its k load. -/

namespace Lachesis.TopkMask.History.Trace
open Front Lane
set_option Elab.async false
variable {S : Launches} {H : History S} {t : S.Thread} {e : H.E}
    {i j k u : Nat} {x : Ev (Option Nat × Loc)} {T : H.Trace t}

theorem at_meet (T : H.Trace t) (he : H.X.ev e = .own t (t,j) k x)
    (post : Posted H.runs t j) :
    ∃ a < T.path.count, T.path.pos a = j ∧ weight (T.seq.full.take (a+1)) = count (H.runs t) j + 1 := by
  obtain ⟨a,ha,p,z,_,get,rfl,_⟩ := T.cover he
  obtain ⟨_,_,_,ho⟩ := post
  rw [ownAt,T.get ha get,Option.bind_some] at ho
  refine ⟨a,ha,rfl,?_⟩
  rw [weight.next get,T.counted ha he,ite_eq_left]
  exact ⟨_,_,_,0,0,ho⟩

theorem knows_meet (T : H.Trace t) (he : H.X.ev e = .own t (t,j) k x)
    (post : Posted H.runs t j) (live : i < T.seq.count)
    (le : Sites.base S.launches[t.1].ℓ (t.2.1.val/3) i ≤ count (H.runs t) j) :
    T.Knows (i+1) := by
  obtain ⟨n,seen,rfl,clock⟩ := T.at_meet he post
  suffices ∀ a ≤ i, (T.seq.atRow a).limit = .num (TopkMask.k S.launches[t.1].ℓ (assigned t a)) from
    fun a h => this a (by omega)
  intro a ha
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    have earlier := ha.trans_lt live
    have lim := (T.counters earlier.le fun b hb => ih b hb (by omega)).2
    apply T.earlier_limit he seen earlier
    by_contra! ge
    have h := weight.take_mono T.seq.full (show n+1 ≤ T.seq.kPos a+1+0 by omega)
    dsimp only at h
    rw [clock,T.work_weight earlier (Nat.zero_le _),lim,List.take_zero,weight.nil,Nat.add_zero] at h
    exact Nat.not_succ_le_self _ (h.trans (((Sites.growing _ _).monotone ha).trans le))

theorem Post.mark_prior_meet (a : Post T i u) (he : H.X.ev e = .own t (t,j) k x)
    (post : Posted H.runs t j)
    (le : Sites.slot S.launches[t.1].ℓ (t.2.1.val/3) i u ≤ count (H.runs t) j) :
    ∃ f, a.Marked f := by
  obtain ⟨n,seen,rfl,clock⟩ := T.at_meet he post
  have lt := a.toSite.after (j := n+1) (by rw [clock]; omega)
  obtain ⟨f,hf,_⟩ := a.mark_before he seen (by omega)
  exact ⟨f,hf⟩

end Lachesis.TopkMask.History.Trace
#print axioms Lachesis.TopkMask.History.Trace.knows_meet
