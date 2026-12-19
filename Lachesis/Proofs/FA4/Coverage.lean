import Proofs.FA4.Shape
import Proofs.FA4.Output.Proof

/-!
# From work indices to every logical output

The grid strides partition the work indices. The two dividers in turn partition
those indices into complete batches of heads of query blocks. Thus every logical
row has a tile, even in the last, possibly short, block. The map and LSE byte
premises of the tile estimate follow from the logical index bounds.
-/

namespace Lachesis.FA4

open Lachesis.Front

variable {ℓ : KLaunch} {d : KDecoded}

/-- Exactly one (CTA, pass) runs each work index, including for grids with idle CTAs. -/
theorem Contract.scheduled (hc : Contract ℓ d) (t : Nat) :
    t < tiles ℓ ↔ ∃! p : Nat × Nat,
      p.1 < ℓ.nctas ∧ p.2 < passes ℓ p.1 ∧ work ℓ p.1 p.2 = t := by
  rw [hc.grid_size]
  constructor
  · intro ht
    have hl := Nat.mod_lt t hc.admits.x_pos.1
    have he : work ℓ (t % ℓ.grid.1) (t / ℓ.grid.1) = t := Nat.mod_add_div ..
    refine ⟨(t % ℓ.grid.1,t / ℓ.grid.1),⟨hl,hc.work_lt.mp (he.symm ▸ ht),he⟩,?_⟩
    rintro ⟨c,i⟩ ⟨hc',_,hi⟩
    obtain ⟨h₁,h₂⟩ := work_inj hc' hl (hi.trans he.symm)
    exact Prod.ext h₁ h₂
  · rintro ⟨p,⟨_,hi,rfl⟩,_⟩
    exact hc.work_lt.mpr hi

/-- Why `Shape.wholeBatches` is needed. At a partial last batch the first
omitted index still decodes to a valid triple, with no earlier preimage. -/
theorem Contract.missing_last (hc : Contract ℓ d) (hn : ¬blocks ℓ * heads ℓ ∣ tiles ℓ) :
    let u := tiles ℓ
    query ℓ u < blocks ℓ ∧ head ℓ u < heads ℓ ∧ batch ℓ u < batches ℓ ∧
    ¬∃ t < tiles ℓ, query ℓ t = query ℓ u ∧ head ℓ t = head ℓ u ∧ batch ℓ t = batch ℓ u := by
  intro u
  refine ⟨hc.query_lt _,hc.head_lt _,?_,?_⟩
  · have hp : 0 < blocks ℓ * heads ℓ := Nat.mul_pos hc.dividers.1.1 hc.dividers.2.1
    have hr : u % (blocks ℓ * heads ℓ) ≠ 0 := fun h => hn (Nat.dvd_of_mod_eq_zero h)
    have he := Nat.mod_add_div u (blocks ℓ * heads ℓ)
    rw [Nat.mul_comm _ (u / _)] at he
    rw [batch,Nat.div_div_eq_div_mul,batches,← Nat.succ_le_iff,Nat.le_div_iff_mul_le hp,Nat.succ_mul]
    omega
  · rintro ⟨t,ht,hq,hh,hb⟩
    exact ht.ne (tile_inj hq hh hb)

namespace Out

theorem Shape.tile_count (hs : Shape ℓ d) (hc : Contract ℓ d) :
    tiles ℓ = ((seqQ ℓ + 255) / 256) * heads ℓ * batches ℓ := by
  obtain ⟨n,hn⟩ := hs.wholeBatches
  have hp : 0 < blocks ℓ * heads ℓ := Nat.mul_pos hc.dividers.1.1 hc.dividers.2.1
  rw [← hs.queryBlocks,batches_of_count hp hn]
  exact hn

/-- The inverse is q + blocks · (h + heads · b). -/
theorem Shape.triples (hs : Shape ℓ d) (hc : Contract ℓ d) (q h b : Nat) :
    q < (seqQ ℓ + 255) / 256 ∧ h < heads ℓ ∧ b < batches ℓ ↔
    ∃! t, t < tiles ℓ ∧ query ℓ t = q ∧ head ℓ t = h ∧ batch ℓ t = b := by
  rw [← hs.queryBlocks]
  constructor
  · rintro ⟨hq,hh,hb⟩
    have hblocks : 0 < blocks ℓ := hc.dividers.1.1
    have hheads : 0 < heads ℓ := hc.dividers.2.1
    let t := q + blocks ℓ * (h + heads ℓ * b)
    have h₁ : t / blocks ℓ = h + heads ℓ * b := by
      unfold t
      rw [Nat.add_mul_div_left _ _ hblocks, Nat.div_eq_of_lt hq, Nat.zero_add]
    have h₂ : t / blocks ℓ / heads ℓ = b := by
      rw [h₁,Nat.add_mul_div_left _ _ hheads,Nat.div_eq_of_lt hh,Nat.zero_add]
    have ht : t < tiles ℓ := by
      rw [hs.tile_count hc,← hs.queryBlocks,Nat.mul_comm _ (batches ℓ),
        ← Nat.div_lt_iff_lt_mul (Nat.mul_pos hblocks hheads),
        ← Nat.div_div_eq_div_mul,h₂]
      exact hb
    have hq' : query ℓ t = q := by
      unfold query t
      rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hq]
    have hh' : head ℓ t = h := by rw [head,h₁,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hh]
    refine ⟨t,⟨ht,hq',hh',h₂⟩,?_⟩
    rintro u ⟨_,hu,hv,hw⟩
    exact tile_inj (hu.trans hq'.symm) (hv.trans hh'.symm) (hw.trans h₂.symm)
  · rintro ⟨t,⟨ht,rfl,rfl,rfl⟩,_⟩
    exact ⟨hc.query_lt t,hc.head_lt t,hc.batch_lt ht⟩

/-- The count and bijection in terms of the host's independent sizes. -/
theorem _root_.Lachesis.FA4.Host.Range.coverage {x : Host} (hx : x.Range)
    (hd : decodeKernelText text = .ok d) :
    let ℓ := launch x
    tiles ℓ = ((x.sq + 255) / 256) * x.nh * x.nb ∧
    ∀ q h b, q < (x.sq + 255) / 256 ∧ h < x.nh ∧ b < x.nb ↔
      ∃! t, t < tiles ℓ ∧ query ℓ t = q ∧ head ℓ t = h ∧ batch ℓ t = b := by
  refine ⟨hx.tiles_eq,fun q h b => ?_⟩
  simpa only [hx.seqQ_eq,hx.heads_eq.1,hx.batches_eq] using (hx.shape hd).triples (hx.contract hd) q h b

theorem Shape.row (hs : Shape ℓ d) (hc : Contract ℓ d) {i h b : Nat}
    (hi : i < seqQ ℓ) (hh : h < heads ℓ) (hb : b < batches ℓ) :
    ∃ t < tiles ℓ, ∃ r < 256, 256 * query ℓ t + r = i ∧ head ℓ t = h ∧ batch ℓ t = b := by
  obtain ⟨t,⟨ht,hq,hh',hb'⟩,_⟩ := (hs.triples hc (i/256) h b).mp ⟨by omega,hh,hb⟩
  exact ⟨t,ht,i%256,Nat.mod_lt _ (by decide),by rw [hq,Nat.div_add_mod],hh',hb'⟩

open Lachesis.Float (f16 f32)

/-- Every logical O and LSE element has storage and a unique final word. Only
finiteness and accuracy need the size bound. No address hypotheses remain. -/
theorem Proof.final_words (hd : decodeKernelText text = .ok d) (hc : Contract ℓ d)
    (hs : Shape ℓ d) (hv : Values f16 ℓ d) {E : Type} {X : Exec (ids (Thread ℓ) Nat Nat Loc) E}
    (hx : CompleteExecution ℓ d X) (had : X.Admitted) {i e h b : Nat}
    (hi : i < seqQ ℓ) (he : e < 128) (hh : h < heads ℓ) (hb : b < batches ℓ) :
    ∃ os ls, oBytes ℓ d i e h b = some os ∧ bytesAt ℓ (lseAt ℓ i h b) 4 = some ls ∧
      ∃ o < 2^16, ∃ l < 2^32, (∀ w, Ends X os w ↔ w = o) ∧ (∀ w, Ends X ls w ↔ w = l) ∧
      ∀ κ M : ℝ, κ ≤ 2^10 → (∀ j < seqK ℓ, scale ℓ * size f16 0 ℓ d i j h b ≤ κ) →
        (∀ j < seqK ℓ, |input f16 ℓ d 7 j e h b| ≤ M) →
        (f16.ex false o).fin ∧ (f32.ex false l).fin ∧
        |val f16 o - attnO f16 ℓ d (seqK ℓ) i e h b| ≤
          Precision.half.error (keys ℓ) κ (meanAbsV f16 ℓ d (seqK ℓ) i e h b) M ∧
        |val f32 l - attnL f16 ℓ d (seqK ℓ) i h b| ≤ logError (keys ℓ) κ + |attnL f16 ℓ d (seqK ℓ) i h b| / 2^22 := by
  obtain ⟨runs,hrun,hcomp,hex⟩ := hx
  obtain ⟨ho,hl⟩ := Proof.output hd hc ⟨hv,hs.toTileShape⟩ hs.signed runs hrun hcomp E X hex had
  obtain ⟨t,ht,r,hr,hr',hh',hb'⟩ := hs.row hc hi hh hb
  obtain ⟨a,os,ha,hos⟩ := hs.output hc he hi hh hb
  have allocated : (bytesAt ℓ (lseAt ℓ i h b) 4).isSome :=
    mapM_isSome fun j hj => (hc.lse i hi h hh b hb).2.1 j (List.mem_range.mp hj)
  obtain ⟨ls,hls⟩ := Option.isSome_iff_exists.mp allocated
  have ob := ho t ht r hr e he a os
  have lb := hl t ht r hr ls
  rw [hr',hh',hb'] at ob lb
  obtain ⟨⟨o,ow,eo,uo⟩,bo⟩ := ob ha hos
  obtain ⟨⟨l,lw,el,ul⟩,bl⟩ := lb hi hls
  have hbytes : oBytes ℓ d i e h b = some os := by
    rw [oBytes,ha,Option.bind_some,hos]
  refine ⟨os,ls,hbytes,hls,o,ow,l,lw,fun w => ⟨uo w,fun e => e.symm ▸ eo⟩,
    fun w => ⟨ul w,fun e => e.symm ▸ el⟩,?_⟩
  intro κ M hk hk' hm
  obtain ⟨fo,ao⟩ := bo o ow eo κ hk hk'
  obtain ⟨fl,al⟩ := bl l lw el κ hk hk'
  exact ⟨fo,fl,ao M hm,al⟩

#print axioms Contract.scheduled
#print axioms Contract.missing_last
#print axioms Shape.tile_count
#print axioms Shape.triples
#print axioms Host.Range.coverage
#print axioms Proof.final_words

end Out
end Lachesis.FA4
