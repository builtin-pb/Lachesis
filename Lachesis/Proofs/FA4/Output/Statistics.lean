import Proofs.FA4.Output.Statistics.Path

/-! # The final statistics exchange

The two adjacent stores publish the sum and saved reference of the same row.
For each word use the exchange's actual reads-from edge, then invert the
correction lane's load to recover the destination register.
-/

namespace Lachesis.FA4.Out

open Lachesis.Front Lachesis.Flow Stats
open Lachesis.FA4.Matrix (Block Correction)

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)}
  {f : Profile ℓ runs} {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {t u : Thread ℓ} {x : ThreadTape d runs t} {y : ThreadTape d runs u}
  {rows rows' : List Cut.Row} {inspect : Cut.Inspection}
  {c i n : Nat} {b : Block ℓ c} {s : Row}

namespace Statistics

private theorem exchange (H : History d f G)
    (hp : Cut.Page (Cut.inspectAll (Cut.census d.body.toArray)) f x rows)
    (hp' : Cut.Page inspect f y rows') (hc : t.1 = u.1)
    {slot : Stats.Cell ℓ} (hw : slot.Uses t true) (hr : slot.Uses u false)
    {extra : Bool} (hi : i < (runs t).length) (hpos : f.pos t i = slot.point true)
    (hs : slot.point true = b.afterKey (write extra))
    (hl : slot.point false = b.afterKey (Normalize.start b.g + extra.toNat))
    (hv : (x.st i).regs (source d extra) = some n) (hn : n < 2^32) :
    ∃ j dst addr, j < (runs u).length ∧ f.pos u j = b.afterKey (Normalize.start b.g + extra.toNat) ∧
      d.body[Normalize.start b.g + extra.toNat]? = some (none,.ld .weak (.sp .shared) 4 [dst] addr) ∧
      (y.st (j+1)).regs dst = some n := by
  obtain ⟨adr,hst⟩ := store_line H.book.input.decode extra
  have hpc : (x.st i).pc = write extra := by rw [Softmax.location hp hi,hpos,hs]; rfl
  rw [← hpc] at hst
  obtain ⟨j,hj,hjpos⟩ := H.reached (H.statistics.prior hr)
  obtain ⟨dst,addr,hld⟩ := load_line H.book.input.decode b.hg extra
  refine ⟨j,dst,addr,hj,hjpos.trans hl,hld,?_⟩
  apply (H.channel hw hr hc).receive H.matrix.events H.matrix.admitted hi hpos hst hv hn hj hjpos
    (addr':=addr)
  rw [Softmax.location hp' hj,hjpos,hl]
  exact hld

end Statistics

open Statistics

/-- The same exchange can be read on any supplied page of the correction
lane, so its subsequent arithmetic can be followed on that very tape. -/
theorem Invariant.statistics_at (h : Invariant b f G x s) (H : History d f G) (hv : TileInputs ℓ d)
    (hp : Cut.Page (Cut.inspectAll (Cut.census d.body.toArray)) f x rows)
    (hz : b.z+1 = keys ℓ) (hu : u.1 = t.1) (hr : u.2.val = 256+t.2.val%128)
    (hp' : Cut.Page inspect f y rows') :
    ∃ i j d₁ d₂ addr₁ addr₂,
      i < (runs u).length ∧ f.pos u i = b.afterKey (Normalize.start b.g) ∧
      d.body[Normalize.start b.g]? = some (none,.ld .weak (.sp .shared) 4 [d₁] addr₁) ∧
      (y.st (i+1)).regs d₁ = some s.sum ∧
      j < (runs u).length ∧ f.pos u j = b.afterKey (Normalize.start b.g+1) ∧
      d.body[Normalize.start b.g+1]? = some (none,.ld .weak (.sp .shared) 4 [d₂] addr₂) ∧
      (y.st (j+1)).regs d₂ = some s.m := by
  have ht : Correction c u := ⟨(congrArg Fin.val hu).trans h.lane.cta,by omega⟩
  have ht' : t.2.val < 256 := by have := h.lane.group; have := b.hg; omega
  have hc : t.1 = u.1 := hu.symm
  let slot := fun extra => (⟨b.tile,keys ℓ,t.2,extra,(keys_range ℓ).1,le_rfl,fun _ => rfl,ht'⟩ : Stats.Cell ℓ)
  have hw (z) : (slot z).Uses t true := ⟨by rw [h.lane.cta]; exact b.ht,rfl⟩
  have hl (z) : (slot z).Uses u false :=
    ⟨by rw [ht.cta]; exact b.ht,hr⟩
  have pos (z) : (slot z).point true = b.afterKey (write z) := by
    simp [slot,Stats.Cell.point,Stats.Cell.request,Block.afterKey,Statistics.write,hz,Request.pc]
  have pos' (z) : (slot z).point false = b.afterKey (Normalize.start b.g + z.toNat) := by
    simp [slot,Stats.Cell.point,Stats.Cell.request,Block.afterKey,Normalize.start,hz,Request.pc,h.lane.group]
  obtain ⟨i,hi,hpi⟩ := H.reached (H.statistics.prior (hw false))
  obtain ⟨j,hj,hpj⟩ := H.reached (H.statistics.prior (hw true))
  have hij := Profile.adjacent hi hj (hpi.trans (pos false)) (hpj.trans (pos true))
  subst j
  obtain ⟨_,_,-,rowCalc⟩ := h.softmax
  have hreg := before_store H hp h.lane hz rowCalc.exit hi (hpi.trans (pos false))
  have keep : (x.st (i+1)).regs (source d true) = (x.st i).regs (source d true) := by
    obtain ⟨_,hs⟩ := store_line H.book.input.decode false
    obtain ⟨_,_,he,-,-,keep⟩ := x.next hj
    rw [Softmax.location hp hi,hpi,pos] at he
    cases he.symm.trans hs
    exact keep _ (by simp [Instr.dsts])
  obtain ⟨_,_,hs⟩ := rowCalc.total
  obtain ⟨p,d₁,a,hp₁,he₁,hd₁,hu₁⟩ := exchange H hp hp' hc (hw false) (hl false) hi hpi
    (pos false) (pos' false) (hreg false) (AluOp.gives_f32_lt hs)
  obtain ⟨q,d₂,a',hp₂,he₂,hd₂,hu₂⟩ := exchange H hp hp' hc (hw true) (hl true) hj hpj
    (pos true) (pos' true) (keep.trans (hreg true)) (h.maximum H hv hp).1.1
  exact ⟨p,q,d₁,d₂,a,a',hp₁,he₁,hd₁,hu₁,hp₂,he₂,hd₂,hu₂⟩

theorem Invariant.statistics (h : Invariant b f G x s) (H : History d f G) (hv : TileInputs ℓ d)
    (hp : Cut.Page (Cut.inspectAll (Cut.census d.body.toArray)) f x rows)
    (hz : b.z+1 = keys ℓ) :
    ∃ (u : Thread ℓ) (y : ThreadTape d runs u) (rows' : List Cut.Row),
    Correction c u ∧ u.2.val%128 = t.2.val%128 ∧
    Cut.Page (Cut.inspectAll (Cut.census d.body.toArray)) f y rows' ∧
    ∃ i j d₁ d₂ addr₁ addr₂,
      i < (runs u).length ∧ f.pos u i = b.afterKey (Normalize.start b.g) ∧
      d.body[Normalize.start b.g]? = some (none,.ld .weak (.sp .shared) 4 [d₁] addr₁) ∧
      (y.st (i+1)).regs d₁ = some s.sum ∧
      j < (runs u).length ∧ f.pos u j = b.afterKey (Normalize.start b.g+1) ∧
      d.body[Normalize.start b.g+1]? = some (none,.ld .weak (.sp .shared) 4 [d₂] addr₂) ∧
      (y.st (j+1)).regs d₂ = some s.m := by
  obtain ⟨u,hu,hr⟩ := H.matrix.of_cta t (256+t.2.val%128) (by omega)
  have ht : Correction c u := ⟨(congrArg Fin.val hu).trans h.lane.cta,by omega⟩
  obtain ⟨y,rows',hp'⟩ := H.book.pages u
  exact ⟨u,y,rows',ht,by omega,hp',h.statistics_at H hv hp hz hu hr hp'⟩

#print axioms Invariant.statistics

end Lachesis.FA4.Out
