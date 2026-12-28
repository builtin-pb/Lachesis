import Kernels.FA4Backward.Main.LoadReadSlice

/-! # The statistics value delivered to the compute warps

The source read unit loads 128 FP32 statistics. The destination copies
that actual read's value. The read and its copy can both be obtained
from the issuing record by `Prog.Executes.tile_events`. -/

namespace Lachesis.Backward.Main.Load
open Front Setup Exec

set_option maxHeartbeats 900000
set_option maxRecDepth 8192

variable {S : Launches} {D : Setup S} {t : S.Thread} {H : History S}
    {x : Buffer} {i j k p : Nat} {v : Val} {o r w : H.E}
    {q : S.Thread × Nat} {value : Nat → Nat}

/-- The address used by a given copy is an ordinary row in the
caller-visible statistics table. -/
theorem final_words {f : Nat → Nat → Nat → Nat} (h : Active D t) (hi : i < D.c.tiles)
    (fields : ∀ b < D.c.batch, ∀ a < D.c.channels .q, ∀ z < D.c.queries,
      Final D.A.ℓ H.X (statistic D.c x b a z) 4 (f b a z)) :
    ∀ j < 128, Final D.A.ℓ H.X (source D t x i + 4*j) 4
      (f (batch D t) (4*pack D t + j%4) (32*i+j/4)) := by
  intro j hj
  rw [word]
  obtain ⟨hp,hb⟩ := grid h
  refine fields _ hb _ ?_ _ ?_
  · simp only [Call.packs,Call.channels] at hp ⊢; omega
  unfold Call.tiles at hi
  omega

theorem statistic_part (h : Active D t) (hx : x = .dot ∨ x = .log₂) (hi : i < D.c.tiles)
    (own : H.X.ev o = .own t q k (.issue .bulkMb))
    (read : H.X.ev r = .unit o
      ⟨D.localBytes t (source D t x i) 512,.read .weak (.feed .src) v⟩)
    (prior : ∀ s, H.X.Writes s → ¬H.X.IsInit s → H.X.Overlap s r →
      ∃ u : S.Thread, H.X.thOf s = some u ∧ u.1.val = 0)
    (fin : ∀ j < 128, Final D.A.ℓ H.X (source D t x i + 4*j) 4 (value j))
    (hj : j < 128) : (H.X.rv r).part 32 j = some (value j) := by
  have upper := (inside h hx hi).1
  have lower : D.c.base x ≤ source D t x i := by unfold source origin; omega
  obtain ⟨_,ls,bytes,_⟩ := D.inv.buffer_bytes D.ls D.adm (x:=x)
    (o:=source D t x i - D.c.base x) (n:=512) (by decide) (by omega)
  rw [Nat.add_sub_of_le lower] at bytes
  refine final_part bytes ?_ ?_ ?_ ?_ fin hj
  · rw [fp_unit read]
    simp only [Setup.localBytes,bytes,Option.getD_some,D.inv.mapped_bytes D.ls bytes]
  · rw [Reads,acc?,read]; rfl
  · simp [Writes,acc?,read,Op.writes]
  intro s wr ne hit
  obtain ⟨u,who,pre⟩ := prior s wr ne hit
  exact visible h own read (local_global D t H _ _) who pre

theorem delivered (h : Active D t) (hx : x = .dot ∨ x = .log₂) (hi : i < D.c.tiles)
    (own : H.X.ev o = .own t q k (.issue .bulkMb))
    (read : H.X.ev r = .unit o
      ⟨D.localBytes t (source D t x i) 512,.read .weak (.feed .src) v⟩)
    (copy : H.X.ev w = .unit o ⟨sharedBytes (block t) p 512,.copy r⟩)
    (prior : ∀ s, H.X.Writes s → ¬H.X.IsInit s → H.X.Overlap s r →
      ∃ u : S.Thread, H.X.thOf s = some u ∧ u.1.val = 0)
    (fin : ∀ j < 128, Final D.A.ℓ H.X (source D t x i + 4*j) 4 (value j))
    (hj : j < 128) : (H.X.wv w).part 32 j = some (value j) := by
  have copied : H.X.wv w = H.X.rv r := by simp [wv,acc?,copy]
  rw [copied]
  exact statistic_part h hx hi own read prior fin hj

end Lachesis.Backward.Main.Load
#print axioms Lachesis.Backward.Main.Load.delivered
#print axioms Lachesis.Backward.Main.Load.final_words
