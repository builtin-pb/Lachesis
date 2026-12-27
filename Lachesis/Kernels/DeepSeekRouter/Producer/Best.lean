import Kernels.DeepSeekRouter.Producer.Padding
import Kernels.DeepSeekRouter.Spec

/-! # From the packed-key order to the public rank predicate -/

namespace Lachesis.Router.Producer
open Front

variable {n k i j : Nat} {s : Nat → Nat} {domain : Finset Nat}
    {eligible : Nat → Prop} {xs : List Nat}

theorem Key.score_key {x : Nat} (h : x < 2^32) : Key.score x = key x := by
  simp only [Key.score_eq h,key,Nat.add_comm]

private theorem ahead (hi : i < k) (hj : j < k) (hk : k ≤ 65536)
    (hs : Key.FiniteScores k s) (h : Key.encode (s j) j < Key.encode (s i) i) :
    Ahead s i j := by
  obtain ⟨hi',_⟩ := hs i hi
  obtain ⟨hj',_⟩ := hs j hj
  rw [Key.encode_lt_iff (by omega) (by omega),Key.score_key hj',Key.score_key hi'] at h
  rcases h with h|⟨h,hl⟩
  · exact .inl h
  right
  exact ⟨by unfold key at h; split_ifs at h <;> omega,hl⟩

theorem Key.Top.best (h : Key.Top domain (fun i => Key.encode (s i) i) xs)
    (hn : xs.length = n) (hk : k ≤ 65536) (hs : Key.FiniteScores k s)
    (hdom : ∀ i ∈ domain, i < k) (he : ∀ i, i ∈ domain ↔ eligible i) :
    Best n eligible s xs :=
  ⟨hn,h.nodup,fun i hi => (he i).mp (h.mem _ hi),
    h.descending.imp_of_mem fun ha hb =>
      ahead (hdom _ (h.mem _ ha)) (hdom _ (h.mem _ hb)) hk hs,
    fun i hi j hj hne => ahead (hdom _ (h.mem _ hi)) (hdom _ ((he j).mpr hj)) hk hs
      (h.dominates i hi j ((he j).mpr hj) hne)⟩

variable {t : Nat → Nat} {gs : List Nat}
  {pairs : Nat → List (Offers × Offers)} {groups experts : List (Offers × Offers)}

private theorem pool_limit (h : ∀ g ∈ gs, g < 8) (i : Nat) (hi : i ∈ Key.pool gs) : i < 256 := by
  have := h _ (Key.mem_pool.mp hi)
  omega

/-- The only numerical premise here is finiteness of the computed ranking words. -/
theorem ranked (hp : ∀ g < 8, Key.PairRounds s g (pairs g) ∧
      (AluOp.flt .add Float.f32 1 .rn true false).gives
        ((pairs g).map fun r => Key.unscore (reduxOf (.max 32 false) 0 r.1)) (t g))
    (hg : Key.GroupRounds t groups) (he : Key.ExpertRounds s (Key.indices groups) experts)
    (hs : Key.FiniteScores 256 s) (ht : Key.FiniteScores 8 t) :
    (∀ g < 8, ∃ i j, Best 2 (fun e => e / 32 = g) s [i, j] ∧ Plus (s i) (s j) (t g)) ∧
    Best 4 (· < 8) t (Key.indices groups) ∧
    Best 8 (fun e => e / 32 ∈ Key.indices groups) s (Key.indices experts) := by
  obtain ⟨h₂,l₄,_,h₄,_,l₈,_,h₈⟩ := Key.routing hp hg he hs ht
  have limit := pool_limit (gs := Key.indices groups)
    (fun g h => Finset.mem_range.mp (h₄.mem g h))
  refine ⟨?_,h₄.best l₄ (by decide) ht (fun _ h => Finset.mem_range.mp h)
    (fun _ => Finset.mem_range),
    h₈.best l₈ (by decide) hs limit (fun _ => Key.mem_pool)⟩
  intro g hg
  obtain ⟨hlen,hbest,hadd⟩ := h₂ g hg
  have h : Best 2 (fun e => e / 32 = g) s (Key.indices (pairs g)) :=
    hbest.best hlen (by decide) hs
      (pool_limit (fun i hi => (List.mem_singleton.mp hi).symm ▸ hg))
      (fun _ => Key.mem_pool.trans List.mem_singleton)
  generalize Key.indices (pairs g) = ys at hlen h hadd
  rcases ys with _|⟨i,_|⟨j,_|tl⟩⟩ <;> simp at hlen
  exact ⟨i,j,h,hadd⟩

#print axioms ranked

end Lachesis.Router.Producer
