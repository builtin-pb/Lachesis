import Kernels.DeepSeekRouter.Producer.Ballots
import Kernels.DeepSeekRouter.Numeric.Margin

/-! # The public result on an actual producer row -/

namespace Lachesis.Router.Producer.Token.Received
open Front Lachesis.Flow

variable {g : Gate} {k : KLaunch} {r : Nat} {S : Launches}
  {W : Token g k S r} {sums : Nat → Nat}

theorem chosen (R : W.Received sums) (hr : Regular g k r) :
    Chosen g k r W.expert W.weight := by
  have hs := R.scores hr
  have finite : Key.FiniteScores 256 W.score := by
    intro i hi
    obtain ⟨hw,hf,_⟩ := hr.score hi (hs i hi)
    exact ⟨hw,hf⟩
  have groups : Key.FiniteScores 8 sums := by
    intro g hg
    obtain ⟨h,hadd⟩ := R.pair_rounds g hg
    obtain ⟨top,he⟩ := h.top hg finite
    rw [he] at hadd
    have hlen : (Key.indices (W.pairs g)).length = 2 := by simp [Key.indices,h.1]
    generalize Key.indices (W.pairs g) = xs at hadd hlen top
    rcases xs with _|⟨a,_|⟨b,_|xs⟩⟩ <;> simp at hlen
    have small (i : Nat) (hi : i ∈ [a,b]) : i < 256 := by
      have h := Key.mem_pool.mp (top.mem i hi)
      have := List.mem_singleton.mp h
      omega
    exact Plus.group (x:=W.score a) (y:=W.score b) hadd
      (hr.score (small a (by simp)) (hs _ (small a (by simp))))
      (hr.score (small b (by simp)) (hs _ (small b (by simp))))
  obtain ⟨pair,group,expert⟩ := ranked R.pair_rounds R.group_rounds R.expert_rounds finite groups
  rw [R.winner_ids] at expert
  have ok : ∀ i < 8, W.expert i < 256 := by
    intro i hi
    have hm := expert.valid _ (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩)
    have : W.expert i / 32 < 8 := group.valid _ hm
    omega
  exact ⟨W.value,W.correction,W.score,sums,Key.indices W.groups,hs,pair,group,expert,
    R.weights ok,hr.margin hs pair group expert⟩

#print axioms chosen
#print axioms padding
end Lachesis.Router.Producer.Token.Received
