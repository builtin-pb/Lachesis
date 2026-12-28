import Kernels.DeepSeekRouter.Scan.Supply

/-! # Reconstructing a shuffle operand

An answered shuffle has a producer even if the producer is suspended
at its own wait. Its arrival suffices to recover every earlier operand.
The induction decreases the shuffle number, independently of the step
index at which a peer reaches that shuffle. -/

namespace Lachesis.Router.Cluster.Watch
open Front Exec Meet

variable {g : Gate} {S : Launches} {A B : Launched} {H : History g S A B}
    (D : Watch H) {V : Values A.ℓ} (hist : HistogramReads H V)
    {t : S.Thread} {i k n : Nat} {e : H.E} {x : Ev Location}

include hist

theorem hist_at (ht : t.1.val = 1) (ev : H.X.ev e = .own t (t,i) k x)
    (lim : i ≤ (D.path t).cut) (after : shufflesAt t A.ℓ (D.view t ht).d ≤ i) :
    ∀ r < 8, (D.view t ht).s.hist A.ℓ r = V.hist r (tid t) := by
  let Y := D.view t ht
  intro r hr
  unfold Sheet.hist histograms obtained
  by_cases live : 8*r < rows A.ℓ
  · rw [ite_eq_right (Nat.not_le.mpr live)]
    let j := peerAt A.ℓ (readAt t A.ℓ Y.d) r + 22 + min r 1
    have before : j < i := by
      have h := read_before hr live (readAt t A.ℓ Y.d)
      unfold shufflesAt releaseAt at after
      change peerAt A.ℓ (readAt t A.ℓ Y.d) 8 + 22 + 14 ≤ i at after
      unfold j
      omega
    let v := (Y.s.counts r).read
    have hit : (j,Dispatch.oneRead (Region.hist.word r (tid t)) v) ∈ Y.s.events t A.ℓ Y.d :=
      List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_right _ (mem_peers.mpr ⟨r,hr,live,rfl,rfl⟩)))))
    have recd := (Y.front.path.record hit).2.2
    obtain ⟨a,h⟩ := H.earlier ev (n:=0) (j:=0)
      (z:=.acc ⟨Region.hist.word r (tid t),.read .weak .ret v⟩) (.inl before)
      (by rw [ownAt,(D.path t).agree _ (before.trans_le lim),recd]; rfl)
    have eq := hist ht h
    have fit := V.hist_bound hr (limits H ht).2
    have tok := H.contract.tokens
    change v.loaded 4 _ = _
    rw [eq,Val.loaded,Nat.mod_eq_of_lt (by change V.hist _ _ < 2^32; omega)]
  rw [ite_eq_left (le_of_not_gt live)]
  exact (V.empty _ hr _ (limits H ht).2 (le_of_not_gt live)).symm

theorem sent (ht : t.1.val = 1) (hn : n < 5)
    (lt : shufflesAt t A.ℓ (D.view t ht).d + 4*n < (D.path t).cut)
    (done : ∀ ⦃z⦄, ownAt H.runs t (shufflesAt t A.ℓ (D.view t ht).d + 4*n) 1 0 = some z →
      ∃ a, H.X.ev a = .own t (t,shufflesAt t A.ℓ (D.view t ht).d + 4*n) 1 z) :
    (D.view t ht).s.Sent t V n := by
  induction n using Nat.strong_induction_on generalizing t with
  | ind n ih =>
    let Y := D.view t ht
    let src := source .up (tid t) (2^n) 0
    obtain ⟨a,ans⟩ := done (z:=.acc ⟨[(S.prog.env t).meet full (5+n)],
      .read .weak (.wait (.reached ((S.prog.env t).peers full))) ((Y.s.shots n).told.own 1)⟩)
      (by rw [ownAt,(D.path t).agree _ lt,Option.bind_some,(Y.shuffle hn).shape.stages.2]; rfl)
    obtain ⟨u,b,j,sm,w,o,y,hu,hc,hw,hj,offer,met,got⟩ :=
      H.at_lane ans ((Y.shuffle hn).actual lt) src
    have hu' := hu.trans ht
    let Z := D.view u hu'
    have schedule : Plan (D.path u) (site u) 10 :=
      scheduled fun m hm => Z.early_found (by omega)
    have previous : Through (D.path u) (5+n+1) := fun _ => D.clear u hu'
    have post := (match_step D.frame schedule (by omega) (previous.earlier (by omega))
      (previous.begins (by omega)) met ⟨_,_,_,offer⟩).2
    obtain ⟨rfl,rfl⟩ := (Z.shuffle hn).from_sent post
    have lim := post.le
    have hh := D.hist_at hist hu' offer lim (Nat.le_add_right _ _)
    have earlier (q : Nat) (hq : q < n) : Z.s.Sent u V q := by
      have prior : shufflesAt u A.ℓ Z.d + 4*q < shufflesAt u A.ℓ Z.d + 4*n := by omega
      exact ih q hq hu' (hq.trans hn) (prior.trans_le lim)
        (fun _ hit => H.earlier offer (.inl prior) hit)
    have lane : warp t*32 + src.val = tid u := by
      unfold warp tid; omega
    refine ⟨_,got,?_⟩
    change swept (Z.s.input A.ℓ) Z.s.shots n % 2^32 = V.scanValue (warp t * 32 + src.val) n
    rw [Sheet.sweep_eq H hu' Z.good hh hn.le earlier,lane,
      Nat.mod_eq_of_lt (V.scan_small H.contract (limits H hu').2 _)]

end Lachesis.Router.Cluster.Watch
