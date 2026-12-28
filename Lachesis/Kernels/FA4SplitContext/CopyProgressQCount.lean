import Kernels.FA4SplitContext.CopyProgressQPoint
import Kernels.FA4SplitContext.CopyProgressPayment

/-! # All four Q contributions are visible after their elections
The credit is a thread action, the three reports are different bulk
units. This gives lower bounds without any assumption on arrival order. -/
namespace Lachesis.FA4SplitContext.Tile.Loader.Progress
open Front Flow Prepare Exec Classical
open Corr.Fix (Block)
open Corr.Fix.Overlay (traffic traffic_iff)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {σ : Stall c S p f a} {t : S.Thread} {B : Block c} {R : Runner σ.H B t}
  {u d m : Nat}

theorem q_credit (rnd : σ.Round 1) (clear : Clear σ R (base B+12)) (hu : u<2) :
    ∃ e ∈ traffic σ.H t.2.1.val (8*u), σ.H.X.IsThread e := by
  have rank := query_rank R hu (d:=0) (by decide)
  have le : base B+(ask u+(0+1)) ≤ base B+12 := by unfold ask;omega
  obtain ⟨pt,r,a,hr,⟨v,rfl⟩,vis⟩ := clear.visible rnd rank le (q_charge p f t B hu) .arrive rfl
  obtain ⟨e,ev⟩ := vis (k:=0) (j:=0) (x:=.acc ⟨shared t.2.1.val (8*u) 8,
    .rmw (.strong (.relaxed,.release) .cta) (.mb 1 49152) (some .ret) v⟩) rfl
  exact ⟨e,traffic_iff.mpr (.inl ⟨t,_,1,49152,v,(main R).launch,rfl,
    .inl (.inl (by omega)),ev,by rw [hr];rfl⟩),_,_,_,_,ev⟩

private theorem reports (rnd : σ.Round 1) (U : σ.H.Units)
    (clear : Clear σ R (base B+12)) (hu : u<2) (hd : d<3) :
    ∃ e ∈ traffic σ.H t.2.1.val (8*u), ∃ z v,
      σ.H.X.ev z=.own t (t,R.pos (Index.query u+(5+2*d))) 0 (.issue .bulkMb) ∧
      σ.H.X.ev e=.unit z (.signal (shared t.2.1.val (8*u) 8) (.mb 0 (-16384)) v) := by
  have rank := query_rank R hu (d:=d+1) (by omega)
  rw [show 3+2*(d+1)=5+2*d by omega] at rank
  have le : base B+(ask u+(d+1+1)) ≤ base B+12 := by unfold ask;omega
  obtain ⟨_,hit⟩ := Index.q_at (S.prog.env t) c p.ℓ f.ℓ t.2.1.val B.m B.h
    (Partial.low c B.b B.s) (Partial.high c B.b B.s) B.b hu hd
  obtain ⟨pt,r,a,hr,sh,vis⟩ := clear.visible rnd rank le hit .straight rfl
  obtain ⟨_,_,rfl⟩ := sh
  obtain ⟨z,ev⟩ := vis (k:=0) (j:=0) (x:=.issue .bulkMb) rfl
  obtain ⟨_,_,e,_,v,_,_,sig,_⟩ := (Strip.moved U hr ev).events
  exact ⟨e,traffic_iff.mpr (.inr ⟨.inl (by omega),t,_,z,0,(-16384),v,.bulkMb,
    (main R).launch,rfl,sig,ev,.inl rfl⟩),z,v,ev,sig⟩

theorem q_lower (rnd : σ.Round 1) (U : σ.H.Units)
    (clear : Clear σ R (base B+12)) (hu : u<2) :
    4≤(traffic σ.H t.2.1.val (8*u)).card ∧
    1≤(traffic σ.H t.2.1.val (8*u)).sum (Corr.Fix.Overlay.Query.count σ.H) := by
  obtain ⟨e,he,owner⟩ := q_credit rnd clear hu
  constructor
  · let A := traffic σ.H t.2.1.val (8*u)
    have issued (d : Fin 3) := reports rnd U clear hu d.isLt
    choose f sends who using issued
    have maps : Set.MapsTo f (↑(Finset.univ : Finset (Fin 3))) (↑(A.erase e)) := by
      intro d _
      refine Finset.mem_erase.mpr ⟨?_,sends d⟩
      obtain ⟨_,_,_,sig⟩ := who d
      obtain ⟨_,_,_,_,own⟩ := owner
      intro same
      rw [same,own] at sig
      cases sig
    have inj : Set.InjOn f (↑(Finset.univ : Finset (Fin 3))) := by
      intro i _ j _ eq
      obtain ⟨_,_,ei,si⟩ := who i
      obtain ⟨_,_,ej,sj⟩ := who j
      rw [eq,sj] at si
      cases si
      have same := ei.symm.trans ej
      have idx := R.strict.injective (Prod.mk.inj (Event.own.inj same).2.1).2
      exact Fin.ext (by omega)
    have lo : 3 ≤ (A.erase e).card := by simpa using Finset.card_le_card_of_injOn f maps inj
    rw [Finset.card_erase_of_mem he] at lo
    omega
  have cost : Corr.Fix.Overlay.Query.count σ.H e=1 := if_pos owner
  exact cost.ge.trans (Finset.single_le_sum (f:=Corr.Fix.Overlay.Query.count σ.H) (fun _ _ => Nat.zero_le _) he)

end Lachesis.FA4SplitContext.Tile.Loader.Progress
#print axioms Lachesis.FA4SplitContext.Tile.Loader.Progress.q_lower
