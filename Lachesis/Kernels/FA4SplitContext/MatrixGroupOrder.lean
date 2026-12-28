import Kernels.FA4SplitContext.MatrixLeaderSignal
import Kernels.FA4SplitContext.MatrixProduct

/-! # The matrix contributions to a given half of a block

The interval computed from the scheduler word fixes the number of
products. Their actual register operands remain available at every
cell for the numerical argument. -/
namespace Lachesis.FA4SplitContext.Tile.Matrix
open Front Flow Exec Prepare
open Dispatch (Location Record)
open Corr.Fix (Block)
open Soft.Feed (MatrixLane Commit Received Port)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {B : Block c} {x u j k i d : Nat}

variable {g : Groups H}

structure IssuedGroups (L : Leader H B t) (u : Nat) (g : Groups H) : Prop where
  q : ∀ j < Soft.size B, ∀ d < 12,
    Product H t (L.pos (Index.q u j d)) false (decide (d≠0)) (64*u) 64
      (qBytes t.2.1.val u d) (kBytes t.2.1.val ((2*j)%4) d) (g.qk j d)
  v : ∀ j < Soft.size B, ∀ d < 4,
    Product H t (L.pos (Index.v (iterations c t.2.1.val B.b) u j d))
      true (decide (j+d≠0)) (128+128*u) 128
      (cells t.2.1.val (32+64*u+8*d) 8) (vBytes t.2.1.val ((2*j+1)%4) d) (g.pv j d)

theorem Leader.groups (L : Leader H B t) (U : H.Units) (pt : H.Present t) (hu : u<2) :
    ∃ g, IssuedGroups L u g := by
  have q (j : Nat) (hj : j<Soft.size B) (d : Nat) (hd : d<12) :
      ∃ P, Product H t (L.pos (Index.q u j d)) false (decide (d≠0)) (64*u) 64
        (qBytes t.2.1.val u d) (kBytes t.2.1.val ((2*j)%4) d) P := by
    obtain ⟨_,get⟩ := Index.q_at (S.prog.env t) t.2.1.val hu (L.fits hj) hd
    obtain ⟨_,_,hr,sh⟩ := L.step get
    exact product U pt L.lane hr sh
  have v (j : Nat) (hj : j<Soft.size B) (d : Nat) (hd : d<4) :
      ∃ P, Product H t (L.pos (Index.v (iterations c t.2.1.val B.b) u j d))
        true (decide (j+d≠0)) (128+128*u) 128
        (cells t.2.1.val (32+64*u+8*d) 8) (vBytes t.2.1.val ((2*j+1)%4) d) P := by
    obtain ⟨_,get⟩ := Index.v_at (S.prog.env t) t.2.1.val hu (L.fits hj) hd
    obtain ⟨_,_,hr,sh⟩ := L.step get
    exact product U pt L.lane hr sh
  haveI : Nonempty (ProductEvents H) := (q 0 (by rw [← L.length]; omega) 0 (by decide)).nonempty
  choose! Q hQ using q
  choose! V hV using v
  exact ⟨⟨Q,V⟩,hQ,hV⟩

variable {L : Leader H B t}

private theorem IssuedGroups.taken (M : IssuedGroups L u g) (pt : H.Present t) (hu : u<2)
    (hj : j<Soft.size B) (h : Bool) :
    ∃ q, Soft.Feed.Received H t.2.1.val u (Leader.port h) j q ∧
      (∀ d < 4, (h=true → 2≤d) → H.X.BasePath q (g.pv j d).issue) ∧
      ∀ k < Soft.size B, j < k → ∀ d < 12, H.X.BasePath q (g.qk k d).issue := by
  obtain ⟨q,rcv,path⟩ := L.received pt hu hj h
  refine ⟨q,rcv,fun d hd ok => path (Index.after_v ok) (M.v j hj d hd).issue,?_⟩
  intro k hk lt d hd
  have earlier := Index.v_q (j:=j) (i:=d) hu (L.fits hk) (d:=2) (by decide) lt
  exact path ((Index.after_v (h:=h) (by omega)).trans earlier) (M.q k hk d hd).issue

theorem IssuedGroups.recorded (M : IssuedGroups L u g) (U : H.Units) (pt : H.Present t)
    (hu : u<2) : Recorded H B t.2.1.val u g where
  score j hj d hd := (M.q j hj d hd).atCell
  value j hj d hd := (M.v j hj d hd).atCell
  runningScore j hj d hd pos := (M.q j hj d hd).acc (decide_eq_true (by omega))
  runningValue j hj d hd pos := (M.v j hj d hd).acc (decide_eq_true (by omega))
  probability j hj d hd := (M.v j hj d hd).left
  scoreOrder j hj d hd k hk i hi lt :=
    H.po (M.q j hj d hd).issue (M.q k hk i hi).issue (.inl (L.strict (Index.q_mono hu hd hi lt)))
  valueOrder j hj d hd k hk i hi lt :=
    H.po (M.v j hj d hd).issue (M.v k hk i hi).issue
      (.inl (L.strict (Index.v_mono hu (L.fits hj) (L.fits hk) hd hi lt)))
  beforeScore k hk j lt d hd i hi :=
    H.po (M.v j (lt.trans hk) d hd).issue (M.q k hk i hi).issue
      (.inl (L.strict (Index.v_q hu (L.fits hk) hd lt)))
  posted j hj := by
    obtain ⟨e,q,sig,src,ev⟩ := L.posted pt U hu hj
    refine ⟨e,q,sig,src,fun d hd =>
      H.po (M.q j hj d hd).issue ev (.inl (L.strict (Index.q_post hd))),?_⟩
    intro k lt d hd
    have earlier := Index.v_q hu (L.fits hj) hd lt (i:=0)
    exact H.po (M.v k (lt.trans hj) d hd).issue ev
      (.inl (L.strict (earlier.trans (Index.q_post (by decide)))))
  lower j hj := by
    obtain ⟨q,h,v,w⟩ := M.taken pt hu hj false
    exact ⟨q,h,fun d hd => v d hd (by simp),w⟩
  upper j hj := by
    obtain ⟨q,h,v,w⟩ := M.taken pt hu hj true
    exact ⟨q,h,fun d hd h => v d hd (fun _ => h),w⟩

end Lachesis.FA4SplitContext.Tile.Matrix
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.IssuedGroups.recorded
