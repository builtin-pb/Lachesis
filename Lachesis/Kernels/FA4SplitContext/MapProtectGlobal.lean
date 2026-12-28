import Kernels.FA4SplitContext.MapProtect
import Kernels.FA4SplitContext.MapProtectOrigin
import Kernels.FA4SplitContext.MapProtectWarp
import Kernels.FA4SplitContext.W15Ticket
import Kernels.FA4SplitContext.W15First
import Kernels.FA4SplitContext.FCorr
import Kernels.FA4SplitContext.CorrPath
import Kernels.FA4SplitContext.StreamSource

/-! # Every write by forward to the shared allocation namespace

A unit cannot write to the heap. A thread can reach the scheduler's
counter only with the add of one in lane zero of W15. Every other
write lands in the CTA's V workspace or in one of the two partial
buffers. This assertion is independent of computed attention values. -/
namespace Lachesis.FA4SplitContext.Tile
open Front Flow Exec
variable {S : Launches} {t : S.Thread} {c : FA4SplitContext.Call} {p f a : Launched}
  {H : History c S p f a} {w : H.E} {l : Loc}

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1200000 in
theorem forwardWrite (F : Frame H) (R : Corr.Receipt H t) (ht : t.1.val = 1)
    (who : H.X.thOf w = some t) (wr : H.X.Writes w) (hit : H.X.In w (none,l)) :
    (t.2.2.val = 480 ∧ ∃ i v, H.X.ev w = .own t (t,i) 0 (W15.update c p v)) ∨
    ((∃ j < c.bytes .maps, AtByte f.ℓ (c.base .maps+j) (none,l)) ∧
      ∃ i k d, H.X.ev w = .own t (t,i) k (.acc d) ∧
        MapProtect.Raw (workspace c p.ℓ t.2.1.val) d ∧ t.2.2.val/32 = 14) ∨
    ∃ x ∈ [Buffer.part,.logs], ∃ j < c.bytes x,
      AtByte f.ℓ (c.base x+j) (none,l) := by
  cases ev : H.X.ev w with
  | init => simp [thOf,ev] at who
  | unit j d =>
    obtain ⟨u,_,_,_,_,_,issue⟩ := H.issuer ev
    have same : u = t := by simpa [thOf,ev,issue] using who
    subst u
    exact (unit_not_global H ht ev issue wr hit (by rw [H.graph.space]; rfl)).elim
  | own u q k y =>
    have same : u = t := by simpa [thOf,ev] using who
    subst u
    obtain ⟨j,b,s,r,z,d,rfl,rfl,hr,seed,kn,path,step,line,good⟩ := heap_step H F ht ev wr hit
    simp only [Effect.permitted,Bool.and_eq_true,Bool.or_eq_true,Nat.beq_eq,Nat.blt_eq,
      Nat.ble_eq,Bool.not_eq_true'] at good
    rcases good with (site|⟨⟨lo,hi⟩,map⟩)|⟨⟨lo,hi⟩,corr⟩
    · have warp := (atDispatch ht path seed kn).1 (by omega) (by omega)
      have code : lineAt s.pc = (none,W15.Check.addTicket) := by rw [site]; rfl
      rw [code] at line
      obtain ⟨v,lane,rfl,rfl⟩ := W15.ticketEvent ht warp path seed kn site line hr step ev
      exact .inl ⟨lane,j,v,rfl⟩
    · cases eq : lineAt s.pc with
      | mk g op =>
        rw [eq] at map line
        obtain ⟨_,eqd,raw⟩ := MapProtect.event H ht path seed kn lo hi line map step hr ev wr
        cases eqd
        obtain ⟨j,hj,at_⟩ := map_protected H ht path seed kn lo hi line map step hr ev wr hit
        have hx := (map_slot H ht).1
        exact .inr (.inl ⟨⟨128*t.2.1.val+j,by change _ < 128*c.slots; omega,
          by rwa [← Nat.add_assoc]⟩,_,_,_,rfl,raw,(atDispatch ht path seed kn).2 (by omega) (by omega)⟩)
    have fit := entersCorr ht path seed kn lo hi (Corr.path ht R)
    cases eq : lineAt s.pc with
    | mk g op =>
      rw [eq] at corr line
      change Corr.clean op = false at corr
      unfold Corr.clean at corr
      split at corr
      · exact .inr (.inr (Corr.confined H line step hr ev wr hit fit))
      contradiction

end Lachesis.FA4SplitContext.Tile

#print axioms Lachesis.FA4SplitContext.Tile.forwardWrite
