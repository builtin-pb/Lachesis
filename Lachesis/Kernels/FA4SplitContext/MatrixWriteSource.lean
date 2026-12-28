import Kernels.FA4SplitContext.MatrixSlotInverse
import Kernels.FA4SplitContext.MatrixGroupOrder
import Kernels.FA4SplitContext.MatrixLifetimeOwn
import Kernels.FA4SplitContext.MatrixLifetimeSource
import Kernels.FA4SplitContext.CorrChainRange
import Kernels.FA4SplitContext.SoftOrderRange

/-! # Only the listed products and lane stores write a tensor tile -/
namespace Lachesis.FA4SplitContext.Tile.Matrix
open Front Flow Exec Prepare
open Dispatch (Location Record)
open Corr.Fix (Block)
open Soft.Feed (MatrixLane Commit Received Port)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {B : Block c} {x u j k i d : Nat}

variable {g : Groups H} {L : Leader H B t} {w e : H.E} {row col n : Nat}

private theorem Product.writer {P : ProductEvents H} {col0 : Nat} {tm ac A K a pair ws b}
    (h : Product H t i tm ac col0 n A K P)
    (ev : H.X.ev e=.own t (t,i) 0 (.issue (.mma a pair ws)))
    (unit : H.X.ev w=.unit e b) (wr : H.X.Writes w)
    (mem : H.X.In w (some 1,.cell t.2.1.val row col)) :
    w=P.write ∧ col0 ≤ col ∧ col < col0+n := by
  obtain ⟨name,inj,_,hn,_⟩ := H.graph
  have uniq {q : H.E} {y} (eq : H.X.ev q=.own t (t,i) 0 y) : name q=.own t i 0 0 := by
    obtain ⟨_,j,idx,he,hj⟩ := Prog.own_name hn eq
    cases idx
    obtain ⟨r,hr,hs⟩ := Option.bind_eq_some_iff.mp h.single
    cases j
    · exact he
    simp [ownAt,hr,hs] at hj
  obtain rfl : e=P.issue := inj ((uniq ev).trans (uniq h.issue).symm)
  have eq := h.unique w (by rw [issueOf,unit]) wr
  rw [eq,In,fp_unit h.atCell.stored] at mem
  have lone : (Lachesis.ids S.Thread (Nat × Nat) (Nat × Nat) Location S.host).Lone
      (some 1,.cell t.2.1.val row col) := inferInstance
  exact ⟨eq,(Tensor.Seat.seat_mem (lone.mem.mp mem)).2.2⟩

private def Located (H : History c S p f a) (B : Block c) (col : Nat) (w : H.E)
    (which : Nat → Groups H → Prop) : Prop :=
  ∃ u<2, (col<128 ∧ 64*u≤col ∧ col<64*u+64 ∨ 128+128*u≤col ∧ col<128+128*u+128) ∧
    ∀ g, which u g → ((col<128 ∧ ∃ j<Soft.size B, ∃ d<12, w=(g.qk j d).write) ∨
      (128≤col ∧ ∃ j<Soft.size B, ∃ d<4, w=(g.pv j d).write))

variable (F : Frame H) (D : W15.Domains H) (G : W15.Setup H)
  (R : ∀ t : S.Thread, t.1.val=1 → Corr.Receipt H t) (U : H.Units)
  (K : Corr.Fix.Certified H) (C : Soft.Certified H) (pt : H.Present t)
  (owner : c.owner B.b (256*B.m) B.h B.s=t.2.1.val)
include F D G R U K C pt owner

private theorem Leader.writers (L : Leader H B t)
    (wr : H.X.Writes w) (mem : H.X.In w (some 1,.cell t.2.1.val row col)) :
    H.X.IsInit w ∨ H.X.IsThread w ∨ Writer H t.2.1.val (decide (col<128)) w ∨
      Located H B col w (IssuedGroups L) := by
  cases ev : H.X.ev w with
  | init => exact .inl ⟨_,_,ev⟩
  | own => exact .inr (.inl ⟨_,_,_,_,ev⟩)
  | unit e b =>
    obtain ⟨_,_,_,s,i,hs,cta,lane|prod⟩ := Tensor.Seat.source F ev mem
    · obtain ⟨h,store,iss,read,_⟩ := lane
      have yes : store=true := by
        by_contra no
        simp [Writes,acc?,ev,read (by simpa using no)] at wr
      rw [if_pos yes] at iss
      refine .inr (.inr (.inl ⟨s,i,e,b,hs,cta,?_,iss,ev⟩))
      rw [← cta] at mem
      rcases lt_or_ge s.2.2.val 256 with lt|ge
      · have small := Soft.Order.lane_range C U hs lt iss ev mem
        simpa [small] using lt
      have group : s.2.2.val/128=2 := by omega
      have large := Corr.Fix.store_range K U (owner.trans cta.symm) hs group iss ev mem
      simpa [large.not_gt] using group
    obtain ⟨hw,_,_,_,iss⟩ := prod
    obtain ⟨rfl,_,rfl,v,hv,j,le,hit⟩ := L.locate F D G R owner hs cta hw iss ev
    have hj : j<Soft.size B := by rw [← L.length]; omega
    obtain ⟨g,M⟩ := L.groups U pt hv
    refine .inr (.inr (.inr ⟨v,hv,?_⟩))
    rcases hit with ⟨d,hd,rfl⟩|⟨d,hd,rfl⟩
    · obtain ⟨_,lo,hi⟩ := (M.q j hj d hd).writer iss ev wr mem
      exact ⟨.inl ⟨by omega,lo,hi⟩,fun _ N =>
        .inl ⟨by omega,j,hj,d,hd,((N.q j hj d hd).writer iss ev wr mem).1⟩⟩
    obtain ⟨_,lo,hi⟩ := (M.v j hj d hd).writer iss ev wr mem
    exact ⟨.inr ⟨lo,hi⟩,fun _ N =>
      .inr ⟨by omega,j,hj,d,hd,((N.v j hj d hd).writer iss ev wr mem).1⟩⟩

theorem IssuedGroups.sources (M : IssuedGroups L u g) (hu : u<2) :
    Sources H B t.2.1.val u g where
  scores := by
    intro w row k hk wr mem
    rcases L.writers F D G R U K C pt owner wr mem with h|h|h|⟨v,hv,region,at_⟩
    · exact .inl h
    · exact .inr (.inl h)
    · rw [decide_eq_true (by omega : 64*u+k<128)] at h
      exact .inr (.inr (.inl h))
    obtain rfl : v=u := by omega
    exact .inr (.inr (.inr ((at_ g M).resolve_right (by rintro ⟨_,_⟩; omega)).2))
  values := by
    intro w row k hk wr mem
    rcases L.writers F D G R U K C pt owner wr mem with h|h|h|⟨v,hv,region,at_⟩
    · exact .inl h
    · exact .inr (.inl h)
    · rw [decide_eq_false (by omega : ¬128+128*u+k<128)] at h
      exact .inr (.inr (.inl h))
    obtain rfl : v=u := by omega
    exact .inr (.inr (.inr ((at_ g M).resolve_left (by rintro ⟨_,_⟩; omega)).2))

end Lachesis.FA4SplitContext.Tile.Matrix
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.IssuedGroups.sources
