import Proofs.FA4.Output.Input

/-! # The descriptor transpose on V

Both layouts apply the swizzle after computing an element's address.
Compare these addresses directly, so the row-major map proof also
supplies the bytes of the transposed operand including clipped entries.
-/

namespace Lachesis.FA4.Out

open Lachesis.Front Lachesis.FA4.Matrix

/-- Recover the fields of an already accepted descriptor. -/
private theorem fields {off lead : Nat} {dc : Desc} (ho : off < 16384) (hl : lead < 16384)
    (h : Desc.of (cat 32 0x40004040 (65536*lead+off)) = some dc) :
    dc = ⟨16*off,16*lead,1024,0,128⟩ := by
  let v := cat 32 0x40004040 (65536*lead+off)
  have hv : v = 65536*lead+off+2^32*0x40004040 := by
    unfold v; rw [cat,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by decide)]
  have hm : bits v 61 3 = 2 := by unfold bits; omega
  change Desc.of v = _ at h
  simp only [Desc.of,hm,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq] at h
  obtain ⟨_,_,_,rfl,rfl⟩ := h
  congr 1 <;> unfold bits <;> omega

/-- Reading element (col,k) of the N-major piece is reading (16*j+k,col)
of the tensor tile. The bit offset in the operand still advances down k. -/
theorem transpose_byte {s j col k q : Nat} (c : Nat) (hs : s < 3)
    (hj : j < 8) (hc : col < 128) (hk : k < 16) (hq : q < 2) :
    (tileBytes c (nMajor (kvBase s) j) true)[32*col+2*k+q]? =
      (tileBytes c (kMajor (kvBase s) (col/16)) false)[32*(16*j+k)+2*(col%16)+q]? := by
  obtain ⟨d,hd,-⟩ := inTile.placed (v_in_tile hs hj)
  obtain ⟨e,he,-⟩ := inTile.placed (k_in_tile hs (by omega : col/16 < 8))
  let v := (1024+kvBase s)/16
  let a := v + j*128
  let b := v + col/16/4*1024 + col/16%4*2
  have ha : d = ⟨16*a,16384,1024,0,128⟩ := by
    apply fields (lead := 1024) (by unfold a v kvBase; omega) (by decide)
    simpa only [nMajor,a,v,Nat.add_assoc] using hd
  have hb : e = ⟨16*b,16,1024,0,128⟩ := by
    apply fields (lead := 1) (by unfold b v kvBase; omega) (by decide)
    simpa only [kMajor,b,v,Nat.add_assoc] using he
  subst d; subst e
  have hm := Desc.offsets_byte ⟨16*a,16384,1024,0,128⟩ .f16 true hc hk hq
  have hn := Desc.offsets_byte ⟨16*b,16,1024,0,128⟩ .f16 false
    (by omega : 16*j+k < 128) (by omega : col%16 < 16) hq
  change _[32*col+2*k+q]? = _ at hm
  change _[32*(16*j+k)+2*(col%16)+q]? = _ at hn
  simp only [tileBytes,hd,he,Option.toList_some,List.flatMap_singleton,List.getElem?_map,
    hm,hn,Desc.address,MmaKind.bytes,MmaKind.bits,Bool.false_eq_true,show (128 : Nat) ≠ 0 by decide,↓reduceIte]
  rw [show 16*a+2*(col%(128/2))+16384*(col/(128/2))+128*(k%8)+1024*(k/8) =
      16*b+1024*((16*j+k)/8)+128*((16*j+k)%8)+2*(col%16) by unfold a b; omega]

#print axioms transpose_byte

end Lachesis.FA4.Out
