import Kernels.FA4SplitContext.StreamAcross
import Kernels.FA4SplitContext.StreamWarp
import Kernels.FA4SplitContext.PrepareSafety
import Kernels.FA4SplitContext.CombineConflict

/-! # Global separation of the three kernels, including the dynamically assigned slots -/
namespace Lachesis.FA4SplitContext.Verification
open Front Exec
open Dispatch (Location)
variable {c : Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t u : S.Thread} {w r d e : H.E} {l : Location} {x j : Nat}
variable (V : Verification H)
include V
open Tile

theorem global_order {b : Loc} (ht : t.1.val=1) (hu : u.1.val=1) (warp : t.2.2.val/32≠15)
    (who : H.X.thOf w=some t) (other : H.X.thOf d=some u) (nw : ¬H.X.IsInit w) (nd : ¬H.X.IsInit d)
    (wr : H.X.Writes w) (mem : H.X.IsMemOp d) (hit : H.X.In w (none,b)) (there : H.X.In d (none,b)) :
    w=d ∨ H.X.AtomicWith w d ∨ H.X.Cause w d ∨ H.X.Cause d w := by
  rcases forwardWrite V.F (V.R t ht) ht who wr hit with
    ⟨tid,_⟩|⟨⟨j,hj,loc⟩,_⟩|⟨buf,hbuf,j,hj,loc⟩
  · omega
  · exact Input.maps_order V.F V.D V.G V.R V.U V.C V.K V.all ht hu who other wr mem hit there hj loc
  have wd := (Input.parts V.F V.D V.G V.R V.C V.K hu V.all (Input.unit V.F V.D V.G V.R V.U)
    other there buf hbuf j hj loc).1
  exact .inl (Input.unique V.F V.K hbuf hj loc wr nw hit wd nd there)

theorem race_free (cells : ∀ {t : S.Thread} {w : H.E} {b : Loc}, t.1.val=1 → t.2.2.val/32≠15 →
    H.X.thOf w=some t → H.X.Writes w → H.X.In w (some 1,b) → ¬H.X.RaceAt (some 1,b)) :
    ¬H.X.Race := by
  rintro ⟨l,bad⟩
  have saved := bad
  obtain ⟨w,d,wr,mem,ni,nd,hit,there,same,na,nb,nc,_⟩ := bad
  have ne := ne_of_conflict wr ni same na
  have exclude : w=d ∨ H.X.AtomicWith w d ∨ H.X.Cause w d ∨ H.X.Cause d w → False :=
    fun h => h.elim ne (fun h => h.elim na (fun h => h.elim nb nc))
  obtain ⟨t,who,cta⟩ := H.by_thread ni
  obtain ⟨u,other,cta'⟩ := H.by_thread nd
  rcases lt_trichotomy t.1.val u.1.val with lt|eq|gt
  · exact nb (V.across lt who other mem hit there)
  · rcases H.three t with ht|ht|ht
    · exact exclude (Prepare.no_conflict V.F ht (eq.symm.trans ht) who other wr mem hit there)
    · by_cases hw : t.2.2.val/32=15
      · exact V.scheduler_order ht hw who (cta'.trans (eq.symm.trans ht)) wr mem nd hit there saved na
      obtain ⟨κ,b⟩ := l
      rcases H.address_tag who hit with rfl|same'
      · exact exclude (V.global_order ht (eq.symm.trans ht) hw who other ni nd wr mem hit there)
      change κ = some t.1.val at same'
      rw [same',ht] at hit saved
      exact cells ht hw who wr hit saved
    exact exclude (Combine.no_conflict V.F V.supply V.U V.all ht (eq.symm.trans ht) who other
      wr mem hit there)
  exact nc (V.across gt other who (.inr wr) there hit)

end Lachesis.FA4SplitContext.Verification
#print axioms Lachesis.FA4SplitContext.Verification.race_free
