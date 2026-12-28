import Kernels.FA4SplitContext.PartialObserved
import Kernels.FA4SplitContext.PartialIdentity
import Kernels.FA4SplitContext.PartialCurrent
import Kernels.FA4SplitContext.PartialPiece
import Kernels.FA4SplitContext.Mass

/-! # From the forward words to the combine error hypothesis -/

namespace Lachesis.FA4SplitContext.Partial
set_option maxRecDepth 4096
open Front Finset
open FA4Causal (value greatest)
open Lachesis.Float (f32)
variable {S : Launches} {c : Call} {p f a : Launched} {b i h e s x l : Nat}

theorem Observed.accurate (o : Observed c f.ℓ b i h e s x l)
    (H : Host c p f a) (hb : b < c.batch) (hs : s < c.count b)
    (he : e < 128) (m : Moderate c f.ℓ b i h) :
    let κ := size c f.ℓ b i h
    let Z := ∑ j ∈ range (c.nk b), weight c f.ℓ b i h j
    let P := fun j => weight c f.ℓ b i h j / Z
    let V := fun j => number c f.ℓ .v (c.k b+j) h e
    let M := max (1/2^104) (greatest (c.nk b) fun j => |V j|)
    let B : ℝ := c.width b (c.count b)
    κ ≤ 2^10 → Error.Piece B κ M Z
      (∑ j ∈ c.piece b (c.count b) s, P j)
      (∑ j ∈ c.piece b (c.count b) s, P j * |V j|)
      (∑ j ∈ c.piece b (c.count b) s, P j * V j) l x := by
  intro κ Z P V M B hk
  obtain ⟨T,X,F,keys,row,ref,total,out,log⟩ := o
  obtain ⟨run,len,active,end',_⟩ := limits H hb hs
  have bounds := (H.block_bounds hb hs).2.2.2
  have sz : Size B κ M :=
    ⟨by unfold B; exact_mod_cast (show 1 ≤ c.width b (c.count b) from bounds.1),
      by unfold B; exact_mod_cast bounds.2.1,
      Combine.size_nonneg H hb, hk.trans (by norm_num),le_max_left _ _,Combine.vector_bound m he⟩
  have count : ((high c b s-low c b s:Nat):ℝ) ≤ B := by unfold B; exact_mod_cast len
  have after := row.after sz H.scale_pos run count active end' (keys.keys H hb hs m)
    (fun _ _ _ _ => column_bound m he _)
  have cur := after.current sz count
  have fref := after.reference.fin
  dsimp only at cur
  rw [←ref,←total] at cur
  rw [←ref] at fref
  have hn : stop c b s ≤ 65536 := (min_le_left _ _).trans (H.nk_bounds hb).2
  have hi : ∀ j ∈ Ico (64*low c b s) (stop c b s), score c f.ℓ b i h j ≤ κ :=
    fun _ hj => score_le H ((mem_Ico.mp hj).2.trans_le (min_le_left _ _))
  have lbound := log_exact sz.nonneg hn hi cur.ref cur.mass_min
  have pub := cur.piece (Error.whole H hb f.ℓ i h e).1 lbound (Float.f32_pos H.scale_pos).1 fref out log
  obtain ⟨D,A,O⟩ := identity c f.ℓ b i h e s (value f32 (f.ℓ.arg 12)*value f32 F.ref) Z
  dsimp only [P,V]
  rw [←D,←A,←O]
  exact pub

theorem accurate {H : History c S p f a}
    (pub : ∀ b < c.batch, ∀ i < c.nq b, ∀ h < 16, ∀ e < 128, ∀ s < c.count b, ∃ owner x l,
      Once f.ℓ H.X (1,owner) (c.base .part + 4*c.vector (c.q b+i) h e s) 4 x ∧
      Once f.ℓ H.X (1,owner) (c.base .logs + 4*c.logIndex (c.q b+i) h s) 4 l ∧
      Observed c f.ℓ b i h e s x l) :
    Combine.Accurate H := by
  intro b hb i hi h hh e he m κ Z P V M B hk s hs
  obtain ⟨owner,x,l,vec,log,observed⟩ := pub b hb i hi h hh e he s hs
  exact ⟨owner,x,l,vec,log,observed.accurate H.contract hb hs he m hk⟩

#print axioms accurate
end Lachesis.FA4SplitContext.Partial
