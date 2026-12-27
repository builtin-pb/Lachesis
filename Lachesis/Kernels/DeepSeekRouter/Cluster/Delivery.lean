import Kernels.DeepSeekRouter.Cluster.Completed

/-! # What a family of completed cluster walks leaves behind -/

namespace Lachesis.Router.Cluster
open Front

variable {g : Gate} {S : Launches} {A B : Launched} {H : History g S A B}
    {V : Values A.ℓ} {weight : Nat → Nat}

private theorem locatePad {e p : Nat} (c : Call g A B)
    (lo : stop A.ℓ V.expert e ≤ p) (hi : p < first A.ℓ V.expert (e+1)) :
    ∃ j < tilesOf A.ℓ V.expert e,
      tileStop A.ℓ (upTo A.ℓ V.expert e) (count A.ℓ V.expert e) j ≤ p ∧
      p < tileHi A.ℓ (upTo A.ℓ V.expert e) j := by
  have ht := tile_pos c
  have left : upTo A.ℓ V.expert e ≤ p / tile A.ℓ :=
    (Nat.le_div_iff_mul_le ht).mpr
      ((show first A.ℓ V.expert e ≤ stop A.ℓ V.expert e from Nat.le_add_right _ _).trans lo)
  have right := (Nat.div_lt_iff_lt_mul ht).mpr hi
  rw [V.up_succ] at right
  refine ⟨p / tile A.ℓ - upTo A.ℓ V.expert e,by omega,
    (min_le_right _ _).trans lo,?_⟩
  unfold tileHi
  exact (Nat.div_lt_iff_lt_mul ht).mp (by omega)

private theorem padding_final (last : StoresFinal H)
    (all : ∀ t : S.Thread, t.1.val = 1 → ∃ R : Trace t V weight, Complete H R)
    {e p : Nat} (he : e < 256) (lo : stop A.ℓ V.expert e ≤ p)
    (hi : p < first A.ℓ V.expert (e+1)) : Final A.ℓ H.X .tokenAt p 0xffffffff := by
  obtain ⟨j,hj,ll,hh⟩ := locatePad (V := V) H.contract lo hi
  obtain ⟨t,ht,rfl,hj'⟩ := owner H he j
  obtain ⟨R,issued⟩ := all t ht
  obtain ⟨⟨i,x,n⟩,⟨op,left,right⟩,_⟩ := R.tile.padding j ⟨hj',hj⟩ p ll hh
  change x ≤ p at left
  change p < x+n at right
  have src := Trace.Origin.pad (R := R) (l := p-x) op (by dsimp; omega)
  have h := src.final ht issued last (by change 4294967295 < 4294967296; decide)
  dsimp only at h
  rwa [Nat.add_sub_of_le left] at h

private theorem batches_final (last : StoresFinal H)
    (all : ∀ t : S.Thread, t.1.val = 1 → ∃ R : Trace t V weight, Complete H R)
    {e j : Nat} (he : e < 256) (hj : j < tilesOf A.ℓ V.expert e) :
    let u := upTo A.ℓ V.expert e + j
    Final A.ℓ H.X .batch u e ∧ Final A.ℓ H.X .limit u
      (min ((u+1)*tile A.ℓ) (stop A.ℓ V.expert e)) := by
  obtain ⟨t,ht,rfl,hj'⟩ := owner H he j
  obtain ⟨R,issued⟩ := all t ht
  obtain ⟨i,batch,_⟩ := R.tile.batch j ⟨hj',hj⟩
  obtain ⟨i',limit,_⟩ := R.tile.limit j ⟨hj',hj⟩
  refine ⟨(Trace.Origin.batch (R := R) batch).final ht issued last (by change _ < 4294967296; omega),
    (Trace.Origin.limit (R := R) limit).final ht issued last ?_⟩
  have top := (V.hi_le hj).trans (V.end_le he)
  have size := (Nat.mul_le_mul_right (tile A.ℓ) V.fits).trans (padLimit H.contract)
  change tileStop _ _ _ _ < 4294967296
  unfold first at top
  unfold tileStop
  omega

theorem routing (H : History g S A B) (V : Values A.ℓ) (weight : Nat → Nat)
    (ticket : Tickets A.ℓ V.expert V.ticket)
    (all : ∀ t : S.Thread, t.1.val = 1 → ∃ R : Trace t V weight, Complete H R)
    (last : StoresFinal H)
    (selected : ∀ t < rows A.ℓ, Regular g A.ℓ t →
      Chosen g A.ℓ t (fun j => V.expert (8*t+j)) (fun j => weight (8*t+j)))
    (ids : ∀ t < rows A.ℓ, (∀ j < 8, V.expert (8*t+j) < 256) ∨
      (∀ j < 8, V.expert (8*t+j) = 256))
    (packed : ∀ i < 8*rows A.ℓ, weight i < 65536 ∧
      Final A.ℓ H.X .packed i (weight i+65536*V.expert i))
    (scratch : ∀ i < 512, Final A.ℓ H.X .scratch i 0)
    (confined : Confined A.ℓ H.X g (upTo A.ℓ V.expert 256)) :
    ∃ back, Routing A.ℓ V.expert H.X g weight V.place back := by
  have rows_le := H.contract.tokens.2
  have ht := tile_pos H.contract
  obtain ⟨back,rev,inv⟩ := V.inverse rows_le ht ticket
  have top := (Nat.mul_le_mul_right (tile A.ℓ) V.fits).trans (padLimit H.contract)
  have live {i} (h : i < 8*rows A.ℓ) : i < 2048 := by omega
  refine ⟨back,selected,ids,?_,?_,?_,?_,fun _ he _ lo hi => padding_final last all he lo hi,
    fun _ he _ hj => batches_final last all he hj,?_,scratch,confined⟩
  · intro i hi
    obtain ⟨t,⟨ht',rfl⟩,_⟩ := H.cluster_slot (live hi)
    obtain ⟨R,issued⟩ := all t ht'
    obtain ⟨hw,h⟩ := packed _ hi
    exact ⟨hw,h,(Trace.Origin.weightStore (R := R) hi).final ht' issued last hw⟩
  · intro i hi
    obtain ⟨t,⟨ht',rfl⟩,_⟩ := H.cluster_slot (live hi)
    obtain ⟨R,issued⟩ := all t ht'
    apply (Trace.Origin.forward (R := R) hi).final ht' issued last
    change (if _ then _ else _) < 4294967296
    split
    · rename_i valid
      have le := (V.place_before hi rows_le valid).trans_le
        ((V.stop_le ht).trans (V.end_le valid))
      unfold first at le
      exact le.trans_le (top.trans (by decide))
    · decide
  · intro i hi ok
    exact ⟨V.place_after i,V.place_before hi rows_le ok,rev i ⟨hi,ok⟩⟩
  · intro e he p lo hi
    obtain ⟨small,eq,place⟩ := inv e he p lo hi
    refine ⟨small,eq,place,?_⟩
    obtain ⟨t,⟨ht',hs⟩,_⟩ := H.cluster_slot (live small)
    change slot t = back p at hs
    obtain ⟨R,issued⟩ := all t ht'
    have src := Trace.Origin.inverse (R := R) (hs.symm ▸ small) (by rw [hs,eq]; exact he)
    have word := src.final ht' issued last
      (by change slot t / 8 < 4294967296; rw [hs]; omega)
    rwa [hs,place] at word
  · obtain ⟨t,hw,lastWarp,won⟩ := winner H
    obtain ⟨R,issued⟩ := all t hw
    have cap := V.fits.trans (room H.contract)
    exact ⟨V.fits,(Trace.Origin.tiles (R := R) lastWarp won).final hw issued last
      (by change _ < 4294967296; omega),
      (Trace.Origin.padded (R := R) lastWarp won).final hw issued last (top.trans_lt (by change 65536 < 4294967296; decide))⟩

end Lachesis.Router.Cluster
#print axioms Lachesis.Router.Cluster.routing
