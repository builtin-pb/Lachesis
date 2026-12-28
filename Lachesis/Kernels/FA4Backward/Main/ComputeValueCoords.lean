import Kernels.FA4Backward.Main.ComputeValueTerms

/-! # The even issuer for a caller cell and contributor

Recover the operand coordinates from the caller's cell, the label,
and the rank holding the output. This works for each product in
the chain independently of its position in the issuer's program. -/

namespace Lachesis.Backward.Main.Issuer
open Front Setup

set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

variable {S : Launches} {D : Setup S} {t : S.Thread}
  {j p r b a : Nat} {y : Cell}

private theorem even_coords (hp : p < D.c.pairs) (ha : a < D.c.packs)
    (idx : block t+r = linearIndex (2*D.c.pairs,D.c.packs,D.c.batch) (2*p+r,a,b)) :
    block t%2 = 0 ∧ Load.batch D t = b ∧ Load.pack D t = a ∧ pairX D t = p := by
  have base : block t =
      linearIndex (2*D.c.pairs,D.c.packs,D.c.batch) (2*p+0,a,b) := by
    simp only [linearIndex] at idx ⊢
    omega
  obtain ⟨_,pair,pack,batch,even⟩ := D.pair_coords t hp (by decide : 0 < 2) ha base
  exact ⟨even,batch,pack,pair⟩

theorem query_coords (hy : y.Valid D.c) (hx : y.x = .q) (hp : p ∈ labels D.c y)
    (idx : block t+y.i%32/16 = writer D.c y p) :
    let m := y.i/32-firstQuery D.c (256*p)/32
    let r := 4*(y.i%16)+y.h%4
    block t%2 = 0 ∧ m < work D t ∧ y.b = Load.batch D t ∧
      y.h = 4*Load.pack D t+r%4 ∧
      y.i = 32*(firstTile D t+m)+16*(y.i%32/16)+r/4 ∧ p = pairX D t := by
  obtain ⟨_,pack,pair,_,lo,hi,_,_,_,cta,_⟩ := Strips.of_query D.inv.sizes hy hx hp
  obtain ⟨even,batch,head,key⟩ := even_coords pair pack (idx.trans cta)
  dsimp only
  rw [work,firstTile,key,batch,head]
  exact ⟨even,by omega,rfl,by omega,by omega,rfl⟩

theorem key_coords (hy : y.Valid D.c) (hx : y.x ≠ .q) (hp : p ∈ labels D.c y)
    (idx : block t+y.i%256/128 = writer D.c y p) :
    block t%2 = 0 ∧ depth D.c y = work D t ∧ y.b = Load.batch D t ∧
      y.h = Load.pack D t/2 ∧
      y.i = 256*pairX D t+128*(y.i%256/128)+y.i%128 ∧ p = Load.pack D t%2 := by
  obtain ⟨_,pack,pair,rank,_,_,_,_,lab,_,cta,_⟩ :=
    Strips.of_key D.inv.sizes (Layout.stored hy) hx hp
  obtain ⟨even,batch,head,key⟩ := even_coords pair pack (idx.trans cta)
  have row : y.i = 256*pairX D t+128*(y.i%256/128)+y.i%128 := by rw [key]; omega
  refine ⟨even,Product.Issued.key_depth y hx rank (by omega) row,batch.symm,?_,row,?_⟩
  · rw [head]
    have := (Strips.key_label hx).mp hp
    omega
  rw [head,lab]

theorem writer_rank (D : Setup S) (hy : y.Valid D.c) (hp : p ∈ labels D.c y) :
    writer D.c y p % 2 = (if y.x = .q then y.i%32/16 else y.i%256/128) := by
  by_cases hx : y.x = .q
  · rw [ite_eq_left hx,writer,ite_eq_left hx]
    simp only [Nat.mul_assoc]
    omega
  rw [ite_eq_right hx,writer,ite_eq_right hx]
  simp only [Nat.mul_assoc]
  omega

end Lachesis.Backward.Main.Issuer
#print axioms Lachesis.Backward.Main.Issuer.query_coords
#print axioms Lachesis.Backward.Main.Issuer.key_coords
