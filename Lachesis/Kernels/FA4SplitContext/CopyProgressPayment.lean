import Kernels.FA4SplitContext.CopyProgressVisible

/-! # Visible credits and their corresponding completions -/
namespace Lachesis.FA4SplitContext.Tile.Loader.Progress
open Front Flow Prepare Exec
open Dispatch (Location Record)
open Corr.Fix (Block)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {σ : Stall c S p f a} {t : S.Thread} {B : Block c} {R : Runner σ.H B t}
  {j i k m n d pc idx tx : Nat} {r : Record}

private theorem credit (rnd : σ.Round 1) (clear : Clear σ R m)
    (rank : Rank (active c p f t B.b) (Runner.base c p f t B.b+j) n) (le : n≤ m)
    (hit : (Runner.body c p f t B)[j]?=some (release pc (shared t.2.1.val (fullOff k) 8) tx)) :
    ∃ e, R.Credit j k tx e := by
  obtain ⟨pt,r,a,hr,⟨v,rfl⟩,vis⟩ := clear.visible rnd rank le hit .arrive rfl
  obtain ⟨e,ev⟩ := vis (k:=0) (j:=0) (x:=.acc ⟨shared t.2.1.val (fullOff k) 8,
    .rmw (.strong (.relaxed,.release) .cta) (.mb 1 tx) (some .ret) v⟩) rfl
  exact ⟨e,_,v,pt,ev,by rw [hr];rfl⟩

private theorem report {z : σ.H.E} (U : σ.H.Units) (pt : R.Point i j)
    (hr : (σ.H.runs t)[i]?=some r)
    (issue : σ.H.X.ev z=.own t (t,i) 0 (.issue .bulkMb))
    (packet : Bank.Packet t.2.1.val (fullOff k) 8192 idx r) (index : idx=2+k%2) :
    ∃ e, R.Report j k e := by
  have payment : ∃ e v, σ.H.X.ev e=.unit z (.signal
      (shared t.2.1.val (fullOff k) 8) (.mb 0 (-8192)) v) := by
    cases packet
    · obtain ⟨_,_,e,_,v,_,_,ev,_⟩ := (Strip.moved U hr issue).events
      exact ⟨e,v,ev⟩
    obtain ⟨_,_,e,_,v,_,_,ev,_⟩ := (Strip.moved_indirect U hr issue).events
    exact ⟨e,v,ev⟩
  obtain ⟨e,v,ev⟩ := payment
  refine ⟨e,i,z,v,pt,issue,ev,?_⟩
  rw [← index]
  exact fun name hn => (packet.named hr issue ev name hn).2.2.2

theorem Clear.paid (clear : Clear σ R m) (rnd : σ.Round 1) (U : σ.H.Units)
    (hk : k<2*Soft.size B)
    (le : base B+(turn k+(Index.parts k+1))≤ m) : Paid R k := by
  intro d hd
  have bound := payment_rank R hk hd
  have less : base B+(turn k+(d+1))≤ m := by omega
  have pos : k/2 < Soft.size B := by omega
  suffices ex : ∃ e, if d=0 then R.Credit (Runner.payAt k d) k (8192*Index.parts k) e
      else R.Report (Runner.payAt k d) k e from ex.imp (fun _ have_ => ⟨hk,hd,have_⟩)
  obtain ⟨j,rfl|rfl⟩ : ∃ j, k=2*j ∨ k=2*j+1 := ⟨k/2,by omega⟩
  · have hj : j<Soft.size B := by omega
    rw [Runner.payAt,Index.even] at bound ⊢
    rw [Index.parts,if_pos (by omega : 2*j%2=0)] at hd ⊢
    cases d with
    | zero =>
      obtain ⟨_,hit⟩ := Index.k_charge (S.prog.env t) c p.ℓ f.ℓ t.2.1.val B.m B.h
        R.ordinary (Runner.rounds hj)
      simp only [if_true]
      exact credit rnd clear bound less hit
    | succ d =>
      simp only [if_neg (Nat.succ_ne_zero _)]
      rw [show 3+2*(d+1)=5+2*d by omega] at bound ⊢
      obtain ⟨_,hit⟩ := Index.k_at (S.prog.env t) c p.ℓ f.ℓ t.2.1.val B.m B.h
        (Runner.rounds hj) (by omega : d<3) R.ordinary
      obtain ⟨pt,r,a,hr,sh,vis⟩ := clear.visible rnd bound less hit .straight rfl
      obtain ⟨_,_,rfl⟩ := sh
      obtain ⟨_,ev⟩ := vis (k:=0) (j:=0) (x:=.issue .bulkMb) rfl
      exact report U pt hr ev (idx:=2) .direct (by omega)
  have hj : j<Soft.size B := by omega
  rw [Runner.payAt,Index.odd] at bound ⊢
  rw [Index.parts,if_neg (by omega : ¬(2*j+1)%2=0)] at hd ⊢
  cases d with
  | zero =>
    obtain ⟨_,hit⟩ := Index.v_charge (S.prog.env t) c p.ℓ f.ℓ t.2.1.val B.m B.h
      R.ordinary (Runner.rounds hj)
    simp only [if_true]
    exact credit rnd clear bound less hit
  | succ d =>
    simp only [if_neg (Nat.succ_ne_zero _)]
    rw [show 3+2*(d+1)=5+2*d by omega] at bound ⊢
    obtain ⟨_,lo,hi,hit⟩ := Index.v_at (S.prog.env t) c p.ℓ f.ℓ t.2.1.val B.m B.h
      R.ordinary (Runner.rounds hj) (by omega : d<2)
    obtain ⟨pt,r,a,hr,sh,vis⟩ := clear.visible rnd bound less hit .mapped rfl
    obtain ⟨_,_,_,⟨_,own,_⟩,_⟩ := sh
    obtain ⟨_,ev⟩ := vis (k:=0) (j:=0) (x:=.issue .bulkMb) (by rw [own];rfl)
    exact report U pt hr ev (Runner.mapped U pt hr ev lo hi hit) (by omega)

end Lachesis.FA4SplitContext.Tile.Loader.Progress
#print axioms Lachesis.FA4SplitContext.Tile.Loader.Progress.Clear.paid
