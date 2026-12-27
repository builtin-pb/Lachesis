import Kernels.SparseAttention.SoftBarrier

/-! # From the two named barriers to the last-write obligation -/

namespace Lachesis.SparseAttention.Soft
open Front

variable {k : KLaunch} {d : KDecoded} {runs : Thread k → List Rec} {E : Type}
  {X : Exec (ids (Thread k) Nat Nat Loc) E} {s t : Thread k} {w x : Tree.Item}
  {xs ys xs' ys' : List Tree.Item} {f g f' g' : Nat → Nat} {b b' : Bar}
  {i j a q a' q' pc pc' m n m' n' : Nat}

theorem Feed.of_barriers (exe : (k.prog d).Executes runs X) (ha : X.Admitted)
    (ps : Tree.Positions (runs s) xs f) (pt : Tree.Positions (runs t) ys g)
    (put : xs[i]? = some w) (get : ys[j]? = some x)
    (left : Site xs a m (Tree.bar s pc b .done)) (right : Site ys q n (Tree.bar t pc b .done))
    (forward : Matched X s t (f a) (g q) b)
    (pre : i < a) (post : q < j)
    (ps' : Tree.Positions (runs s) xs' f') (pt' : Tree.Positions (runs t) ys' g')
    (left' : Site xs' a' m' (Tree.bar s pc' b' .done))
    (right' : Site ys' q' n' (Tree.bar t pc' b' .done))
    (back : Matched X t s (g' q') (f' a') b') (used : g j < g' q')
    (writes : Reuse X s (f i) (f' a')) (u : Nat) : Feed X runs s t w x u := by
  refine ⟨_,_,ps.hit put,pt.hit get,?_⟩
  intro wr rd store load v _ _ write read
  have sw : X.tcgen05 wr = false := by rw [Exec.tcgen05,write]
  have sr : X.tcgen05 rd = false := by rw [Exec.tcgen05,read]
  have pw : X.proxy wr = .generic := by rw [Exec.proxy,write]
  have pr : X.proxy rd = .generic := by rw [Exec.proxy,read]
  refine ⟨forward.cause exe ha ps pt left right write read (ps.mono pre) (pt.mono post)
    sw sr pw pr,?_⟩
  intro l hl y hy inside later diff
  obtain ⟨_,_,_,other,h⟩ := writes _ _ _ write l hl y hy inside later diff
  have py : X.proxy y = .generic := by rw [Exec.proxy,other]
  rcases h with earlier|after
  · exact .inl (ha.causalPo_cause (exe.access_order other write (.inl earlier)) py pw)
  · exact .inr (back.cause exe ha pt' ps' right' left' read other used after sr
      (by rw [Exec.tcgen05,other]) pr py)

end Lachesis.SparseAttention.Soft
#print axioms Lachesis.SparseAttention.Soft.Feed.of_barriers
