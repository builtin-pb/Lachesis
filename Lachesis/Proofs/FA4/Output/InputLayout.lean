import Proofs.FA4.Addresses
import Proofs.FA4.Output.Statement
import Proofs.FA4.Matrix.Read
import Proofs.Kit.Value.Map

/-! # Agreement of a tensor map's bytes and an MMA's operand layout

The load and the descriptor both swizzle an absolute shared address. A load applies the permutation to every byte separately. The descriptor applies it to the start of the element before adding the byte index. The two presentations agree because a two-byte element is aligned and the swizzle leaves the low four bits untouched.
-/

namespace Lachesis.FA4.Out

open Lachesis.Front Lachesis.FA4.Matrix

variable {x y h b r k q sh c j base : Nat} {m : Tmap} {ps : List (Option Nat × Nat)}

private theorem sample_at (hr : r < 128) (hk : k < 64) :
    ((List.range 128).flatMap fun i => (List.range 64).map fun j => [j,i,0,0])[64*r+k]? =
      some [k,r,0,0] := by
  rw [range_flatMap_at _ hr hk,List.getElem?_map,List.getElem?_range hk]
  · rfl
  · intro; simp

/-- A negative row is clipped by the actual tensor map.
The row coordinate in a bulk-copy instruction is signed. -/
def address (m : Tmap) (x : Nat) (y : Int) (h b : Nat) : Option Nat :=
  if 0 ≤ y then elemAddr m [x,y.toNat,h,b] else none

theorem signed_tile_byte {y : Int} (ht : Tile m) (hm : m.span = 128 ∧ m.atom = 16)
    (hp : m.bytes [↑x,y,↑h,↑b] sh = some ps) (hr : r < 128) (hk : k < 64) (hq : q < 2) :
    let l := sh + 128*r + 2*k + q
    ((address m (x+k) (y+r) h b).map (· + q), l ^^^ l / 128 % 8 * 16) ∈ ps := by
  obtain ⟨a,a',a'',a''',ha,hst,ha₀,hs₀,ha₁,hs₁,ha₂,hs₂,ha₃,hs₃⟩ := ht.axes
  have pad := ht.unpadded (Tmap.bytes_ok hp).1
  have hpitch : m.pitch = 128 := by simp [Tmap.pitch, ha, ha₀, hs₀, hst, hm.1, pad]
  have pack := (Tmap.bytes_ok hp).1.pack_one (a := a) (by rw [ha]; rfl) pad (by simp [hst])
  unfold Tmap.bytes at hp
  simp only [ha,pack,Nat.cast_one,Int.ediv_one,List.modifyHead_cons,List.head?_cons,Option.bind_eq_bind,
    Option.bind_some,Option.pure_def] at hp
  obtain ⟨_,_,hp⟩ := Option.bind_eq_some_iff.mp hp
  obtain ⟨_,_,he⟩ := Option.bind_eq_some_iff.mp hp
  rw [← Option.some.inj he]
  simp only [List.foldr_cons,List.foldr_nil,ha₀,hs₀,ha₁,hs₁,ha₂,hs₂,ha₃,hs₃,Nat.add_sub_cancel,
    Nat.div_one,List.range_one,List.map_cons,List.map_nil,List.flatMap_singleton,List.flatMap_map,
    hst,hpitch,pad,Nat.add_zero]
  apply List.mem_flatMap.mpr
  refine ⟨_,mem_zipIdx_of_getElem? (sample_at hr hk),List.mem_map.mpr ⟨q,List.mem_range.mpr hq,?_⟩⟩
  have hi : (64*r+k)/64 = r := by omega
  have hj : (64*r+k)%64 = k := by omega
  by_cases hy : 0 ≤ y+r
  · simp [address,hy,elemAddr,ha,hs₀,hs₁,hs₂,hs₃,hm.1,hm.2,hi,hj,Nat.mul_comm r 128,
      Nat.mul_comm k 2,-Nat.cast_add,← Int.natCast_add]
  · simp [address,hy,hs₀,hs₁,hs₂,hs₃,hm.1,hm.2,hi,hj,Nat.mul_comm r 128,Nat.mul_comm k 2]

theorem tile_byte (ht : Tile m) (hm : m.span = 128 ∧ m.atom = 16)
    (hp : m.bytes [↑x,↑y,↑h,↑b] sh = some ps) (hr : r < 128) (hk : k < 64) (hq : q < 2) :
    let l := sh + 128*r + 2*k + q
    ((elemAddr m [x+k,y+r,h,b]).map (· + q), l ^^^ l / 128 % 8 * 16) ∈ ps := by
  simpa only [address,← Int.natCast_add,Int.natCast_nonneg,ite_true,Int.toNat_natCast] using signed_tile_byte ht hm hp hr hk hq

private theorem decode_desc {off lead : Nat} (ho : off < 16384) (hl : lead < 16384) :
    Desc.of (cat 32 0x40004040 (65536*lead+off)) = some ⟨16*off,16*lead,1024,0,128⟩ := by
  let v := cat 32 0x40004040 (65536*lead+off)
  have hv : v = 65536*lead + off + 2^32*0x40004040 := by
    unfold v; rw [cat,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by decide)]
  have hb₀ : bits v 14 2 = 0 := by unfold bits; omega
  have hb₁ : bits v 30 2 = 0 := by unfold bits; omega
  have hb₂ : bits v 46 3 = 1 := by unfold bits; omega
  have hb₃ : bits v 52 9 = 0 := by unfold bits; omega
  have hw : bits v 61 3 = 2 := by unfold bits; omega
  have hx : bits v 0 14 = off := by unfold bits; omega
  have hy : bits v 16 14 = lead := by unfold bits; omega
  have hz : bits v 32 14 = 64 := by unfold bits; omega
  have hb : bits v 49 3 = 0 := by unfold bits; omega
  change Desc.of v = _
  simp [Desc.of,hb₀,hb₁,hb₂,hb₃,hw,hx,hy,hz,hb,guard]

private theorem swizzle_byte (hx : x % 2 = 0) (hq : q < 2) :
    (x ^^^ (16 * ((x/128 + 8 - 0) % (128/16)))) + q =
      (x+q) ^^^ ((x+q)/128%8*16) := by
  have hc : 16 * ((x/128 + 8 - 0) % (128/16)) = (x+q)/128%8*16 := by omega
  rw [hc]
  generalize hm : (x+q)/128%8*16 = m
  have hm' : m % 2 = 0 := by omega
  have low (y : Nat) : (y ^^^ m) % 2 = y % 2 := by
    have h := Nat.xor_mod_two_pow (a := y) (b := m) (n := 1)
    simpa [hm'] using h
  have hdiv : ((x+q) ^^^ m) / 2 = (x ^^^ m) / 2 := by
    rw [Nat.xor_div_two, Nat.xor_div_two, show (x+q)/2 = x/2 by omega]
  have := low x
  have := low (x+q)
  omega

/-- The MMA's `k`-major descriptor reads the same shared address as the map for element `(16*j+k,r)`. -/
theorem kmajor_byte (c : Nat) (ha : base % 16 = 0) (hb : base+32768 ≤ 232448)
    (hj : j < 8) (hr : r < 128) (hk : k < 16) (hq : q < 2) :
    let l := 1024+(base+16384*(j/4)) + 128*r + 2*(16*(j%4)+k) + q
    (tileBytes c (kMajor base j) false)[32*r+2*k+q]? =
      some (shared c ((l ^^^ l/128%8*16)-1024)) := by
  let off := (1024+base)/16 + j/4*1024 + j%4*2
  have hdesc : Desc.of (kMajor base j) = some ⟨16*off,16,1024,0,128⟩ := by
    rw [kMajor,show 65536 + (1024+base)/16 + j/4*1024 + j%4*2 = 65536*1+off by unfold off; omega]
    exact decode_desc (by unfold off; omega) (by decide : 1 < 16384)
  simp only [tileBytes,hdesc,Option.toList_some,List.flatMap_singleton,List.getElem?_map]
  have hx := Desc.offsets_byte ⟨16*off,16,1024,0,128⟩ .f16 false hr hk hq
  change _[32*r+2*k+q]? = _ at hx
  rw [hx]
  simp only [Option.map_some,Desc.address,MmaKind.bytes,MmaKind.bits, Bool.false_eq_true,
    show (128 : Nat) ≠ 0 by decide,↓reduceIte]
  let l := 1024+(base+16384*(j/4)) + 128*r + 2*(16*(j%4)+k)
  have he : 16*off+1024*(r/8)+128*(r%8)+2*k = l := by unfold off l; omega
  rw [he,swizzle_byte (by unfold l; omega) hq]

/-- The kth word of the jth 16-element chunk, including negative
row coordinates. The MMA layout and tensor map share the swizzle. -/
theorem box_byte {ℓ : KLaunch} {d : KDecoded} {t : Thread ℓ}
    {src dst fill : List Loc} {base idx h b : Nat} {y : Int} {m : Tmap} {ps : List (Option Nat × Nat)}
    (ht : Tile m) (hs : m.span = 128 ∧ m.atom = 16)
    (hmap : mapAt ℓ d idx = some m)
    (hb : m.bytes [↑(64*(j/4)),y,↑h,↑b] (1024+(base+16384*(j/4))) = some ps)
    (hpair : ∀ {g a l}, (g,a) ∈ ps → (ℓ.env d t.1 t.2).locate (.sp .shared) 1 a = some l →
        match g with
        | some x => ∃ p : Nat, dst[p]? = some l ∧ ∃ v, src[p]? = some v ∧ ℓ.allocLoc 1 x = some v
        | none => l ∈ fill)
    (hal : (base+16384*(j/4))%128 = 0) (hbound : base+32768 ≤ 232448)
    (loc : ∀ n < 232448, (ℓ.env d t.1 t.2).locate (.sp .shared) 1 (1024+n) = some (shared t.1 n))
    (hj : j < 8) (hr : r < 128) (hk : k < 16) (hq : q < 2) :
    ∃ sh, (tileBytes t.1 (kMajor base j) false)[32*r+2*k+q]? = some (shared t.1 sh) ∧
      match (mapAt ℓ d idx).bind (address · (16*j+k) (y+r) h b) with
      | some a => ∃ p : Nat, dst[p]? = some (shared t.1 sh) ∧ ∃ l, src[p]? = some l ∧ ℓ.allocLoc 1 (a+q) = some l
      | none => shared t.1 sh ∈ fill := by
  have hm := signed_tile_byte ht hs hb hr (by omega : 16*(j%4)+k < 64) hq
  dsimp only at hm
  rw [show 64*(j/4)+(16*(j%4)+k) = 16*j+k by omega] at hm
  let l := 1024+(base+16384*(j/4)) + 128*r + 2*(16*(j%4)+k) + q
  let a := l ^^^ l/128%8*16
  have hmem : a ∈ ps.map Prod.snd := List.mem_map_of_mem hm
  obtain ⟨o,ho',ha⟩ := List.mem_map.mp ((ht.footprint hb (by omega)).mem_iff.mp hmem)
  rw [List.mem_range] at ho'
  have hl : (ℓ.env d t.1 t.2).locate (.sp .shared) 1 a = some (shared t.1 (a-1024)) := by
    have hx := loc (a-1024) (by omega)
    rwa [Nat.add_sub_of_le (by omega : 1024 ≤ a)] at hx
  refine ⟨a-1024,kmajor_byte t.1 (by omega) hbound hj hr hk hq,?_⟩
  have h := hpair hm hl
  rw [hmap,Option.bind_some]
  generalize address m _ _ _ _ = opt at h ⊢
  cases opt <;> exact h

end Lachesis.FA4.Out
