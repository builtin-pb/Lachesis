import Proofs.FA4.Schedule
import Proofs.Kit.TensorSeparation

/-!
# The two output footprints

Identify the unique store at each written global byte. For O it is the tile, the 128-row half and the 64-element part within the row. For LSE it is the tile and one row within it. The proof inspects actual in-bounds bytes of the maps, so O may share an allocation with an input and its stores may be empty.
-/

namespace Lachesis.FA4

open Lachesis.Front

variable {ℓ : KLaunch} {d : KDecoded} {t t' k k' u u' n j j' : Nat} {m : Tmap}

theorem Tile.axes (hm : Tile m) : ∃ a b c e : Axis, m.axes = [a,b,c,e] ∧
    a.stride = 2 ∧ a.box = 64 ∧ a.step = 1 ∧ b.box = 128 ∧ b.step = 1 ∧
      c.box = 1 ∧ c.step = 1 ∧ e.box = 1 ∧ e.step = 1 := by
  obtain ⟨hf, h, -⟩ := hm
  obtain ⟨a, as, ea, ha, h⟩ := List.map_eq_cons_iff.mp h
  obtain ⟨b, bs, eb, hb, h⟩ := List.map_eq_cons_iff.mp h
  obtain ⟨c, cs, ec, hc, h⟩ := List.map_eq_cons_iff.mp h
  obtain ⟨e, es, ee, he, h⟩ := List.map_eq_cons_iff.mp h
  simp only [List.map_eq_nil_iff] at h
  subst as bs cs es
  simp only [ea, List.head?_cons, Option.map_some, Option.some.injEq] at hf
  simp only [Prod.mk.injEq] at ha hb hc he
  exact ⟨a, b, c, e, ea, hf, ha.1, ha.2, hb.1, hb.2, hc.1, hc.2, he⟩

/-- An O tensor map receives the half-column, first row, head and batch. -/
def outputCoords (q h b k u : Nat) : List Int :=
  [↑(64*u),↑(256*q+128*k),↑h,↑b]

/-- The four coordinates at K:251, K:253, K:266 and K:267. -/
def oCoords (ℓ : KLaunch) (t k u : Nat) : List Int :=
  outputCoords (query ℓ t) (head ℓ t) (batch ℓ t) k u

theorem Tile.o_parts {q h b q' h' b' : Nat} {s s' z z' : Nat} {ps ps' : List (Option Nat × Nat)} (hm : Tile m)
    (hk : k < 2) (hk' : k' < 2)
    (hp : m.bytes (outputCoords q h b k u) s = some ps) (hp' : m.bytes (outputCoords q' h' b' k' u') s' = some ps')
    (hn : (some n,z) ∈ ps) (hn' : (some n,z') ∈ ps') :
    q = q' ∧ h = h' ∧ b = b' ∧ k = k' ∧ u = u' := by
  obtain ⟨a, y, c, e, he, ha, hx, _, hy, _, hh, _, hb, _⟩ := hm.axes
  have hw : ∀ a ∈ m.axes.head?, a.stride ≤ 16 := by simp [he, ha]
  have head {l : List Int} (y : Int) : ((y :: l).modifyHead (· / (m.pack : Int)))[0]? = some y := by
    simp [(Tmap.bytes_ok hp).1.pack_one (a := a) (by rw [he]; rfl)
      ((Tmap.bytes_ok hp).1.unpadded (a := a) (by rw [he]; rfl) (by simp [ha, hx])) (by simp [ha])]
  have h0 := Tmap.boxes_overlap hw hp hp' hn hn' (i := 0) (a := a) (by rw [he]; rfl)
    (x := ↑(64 * u)) (y := ↑(64 * u')) (head _) (head _)
  have h1 := Tmap.boxes_overlap hw hp hp' hn hn' (i := 1) (a := y) (by rw [he]; rfl)
    (x := ↑(256 * q + 128 * k)) (y := ↑(256 * q' + 128 * k')) rfl rfl
  have h2 := Tmap.boxes_overlap hw hp hp' hn hn' (i := 2) (a := c) (by rw [he]; rfl)
    (x := ↑(h)) (y := ↑(h')) rfl rfl
  have h3 := Tmap.boxes_overlap hw hp hp' hn hn' (i := 3) (a := e) (by rw [he]; rfl)
    (x := ↑(b)) (y := ↑(b')) rfl rfl
  exact ⟨by omega,by omega,by omega,by omega,by omega⟩

theorem Tile.o_inj {s s' z z' : Nat} {ps ps' : List (Option Nat × Nat)} (hm : Tile m)
    (hk : k < 2) (hk' : k' < 2)
    (hp : m.bytes (oCoords ℓ t k u) s = some ps) (hp' : m.bytes (oCoords ℓ t' k' u') s' = some ps')
    (hn : (some n,z) ∈ ps) (hn' : (some n,z') ∈ ps') :
    t = t' ∧ k = k' ∧ u = u' := by
  obtain ⟨q,h,b,r,e⟩ := hm.o_parts hk hk' hp hp' hn hn'
  exact ⟨tile_inj q h b,r,e⟩

/-- Which store. The LSE row is relative to its tile. -/
inductive Output where
  | o (tile half part : Nat)
  | lse (tile row : Nat)

/-- The global bytes of the kernel's output stores. -/
def Output.Writes (ℓ : KLaunch) (d : KDecoded) : Output → Nat → Prop
  | .o t k u, n => t < tiles ℓ ∧ k < 2 ∧ u < 2 ∧ ∃ m ∈ mapAt ℓ d 8, ∃ s ps z,
      m.bytes (oCoords ℓ t k u) s = some ps ∧ (some n, z) ∈ ps
  | .lse t r, n => t < tiles ℓ ∧ r < 256 ∧ 256 * query ℓ t + r < seqQ ℓ ∧
      ∃ j < 4, n = lseAt ℓ (256 * query ℓ t + r) (head ℓ t) (batch ℓ t) + j

namespace Contract

variable (hc : Contract ℓ d)

include hc

theorem tile_at {i : Nat} (hi : i ∈ [5,6,7,8]) (hm : m ∈ mapAt ℓ d i) : Tile m := by
  obtain ⟨m', hm', ht⟩ := hc.maps i hi
  have : m = m' := Option.some.inj (Eq.trans hm.symm hm')
  exact this.symm ▸ ht

theorem output_avoids {w : Output} (hw : Output.Writes ℓ d w n) {i : Nat} (hi : i ∈ [5,6,7])
    (hm : m ∈ mapAt ℓ d i) : ¬Reaches m n := by
  cases w with
  | o =>
    obtain ⟨-, -, -, o, ho, s, ps, z, hb, hn⟩ := hw
    exact (hc.output o ho).2 i hi m hm n ⟨_, _, _, _, hb, hn, rfl⟩
  | lse t r =>
    obtain ⟨ht, -, hr, j, hj, rfl⟩ := hw
    exact (hc.lse _ hr _ (hc.head_lt t) _ (hc.batch_lt ht)).2.2 i (by simp at hi ⊢; tauto) m hm j hj

theorem o_lse (hw : Output.Writes ℓ d (.o t k u) n)
    (hw' : Output.Writes ℓ d (.lse t' j) n) : False := by
  obtain ⟨-, -, -, o, ho, s, ps, z, hb, hn⟩ := hw
  obtain ⟨ht, -, hr, b, h, rfl⟩ := hw'
  exact (hc.lse _ hr _ (hc.head_lt t') _ (hc.batch_lt ht)).2.2 8 (by simp) o ho b h ⟨_, _, _, _, hb, hn, rfl⟩

theorem output_inj {w w' : Output} (hw : Output.Writes ℓ d w n) (hw' : Output.Writes ℓ d w' n) :
    w = w' := by
  cases w <;> cases w'
  case o.o =>
    obtain ⟨-, hk, -, m, hm, s, ps, z, hb, hn⟩ := hw
    obtain ⟨-, hk', -, m', hm', s', ps', z', hb', hn'⟩ := hw'
    have he : m = m' := Option.some.inj (Eq.trans hm.symm hm')
    subst m'
    obtain ⟨rfl, rfl, rfl⟩ := (hc.tile_at (by simp) hm).o_inj hk hk' hb hb' hn hn'
    rfl
  case o.lse => exact (hc.o_lse hw hw').elim
  case lse.o => exact (hc.o_lse hw' hw).elim
  case lse.lse t r t' r' =>
    obtain ⟨ht, hm, hr, j, hj, e⟩ := hw
    obtain ⟨ht', hm', hr', j', hj', e'⟩ := hw'
    have a := (hc.lse _ hr _ (hc.head_lt t) _ (hc.batch_lt ht)).1
    have b := (hc.lse _ hr' _ (hc.head_lt t') _ (hc.batch_lt ht')).1
    obtain ⟨eq, eh, eb⟩ := hc.lseDistinct _ hr _ (hc.head_lt t) _ (hc.batch_lt ht)
      _ hr' _ (hc.head_lt t') _ (hc.batch_lt ht') (by omega)
    have et : t = t' := tile_inj (by omega) eh eb
    have er : r = r' := by omega
    rw [et, er]

end Contract

end Lachesis.FA4
