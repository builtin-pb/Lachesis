import Kernels.FA4Backward.Main.LoadReadMatrix

/-! # Which host BF16 feeds an MMA operand

Express both the physical loader's coordinates and the value used by an
MMA in the even issuer's batch, key pair and four-head pack. Padded
source rows of K and V represent the zero in `input`. -/

namespace Lachesis.Backward.Main.Load
open Front Setup

set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

variable {S : Launches} {D : Setup S} {t u : S.Thread} {h m i j r z y q : Nat}
    {f : Tile.Plane} {s : Tile.Index} {n : Nat} {fp : List Place}

theorem peer_indices (D : Setup S) (even : block t%2 = 0) (cta : block u = block t+h)
    (hh : h < 2) :
    block u%2 = h ∧ batch D u = batch D t ∧ pack D u = pack D t ∧
      pairX D u = pairX D t := by
  have same : block u / 2 = block t / 2 := by omega
  exact ⟨by omega,by simp only [batch,← Nat.div_div_eq_div_mul,same],
    by simp only [pack,← Nat.div_div_eq_div_mul,same],
    by simp only [pairX,Nat.mod_mul_right_div_self,same]⟩

theorem AtByte.value (hit : AtByte D u f i j s fp n) (hi : i < D.c.tiles) :
    let a := f.load D u i j
    Tile.value D a s = (input D.c D.A.ℓ f.buf (batch D u) (a.channel s.1)
      (a.token s.1) (a.col+s.2.1)).field s.2.2 1 := by
  intro a
  unfold Tile.value
  split
  · rfl
  next no =>
    have plain : ¬f.packed := fun packed =>
      no (Tile.Plane.packed_live hi packed hit.index)
    have outside : (f.buf = .k ∨ f.buf = .v) ∧ D.c.keys ≤ a.token s.1 := by
      refine ⟨by cases f <;> simp [Tile.Plane.buf,Tile.Plane.packed] at plain ⊢,?_⟩
      exact Nat.le_of_not_gt fun inside => no (by
        rw [Tile.live,decide_eq_true_eq]
        change a.token s.1 < f.length D.c
        rwa [Tile.Plane.length,ite_eq_right plain])
    rw [input,ite_eq_left outside]
    simp [Nat.field]

theorem AtByte.issuer (hit : AtByte D u f i j s fp n) (hi : i < D.c.tiles)
    (even : block t%2 = 0) (cta : block u = block t+h) (hh : h < 2) :
    Tile.value D (f.load D u i j) s = (input D.c D.A.ℓ f.buf (batch D t)
      (if f.packed then 4*pack D t+s.1%4 else pack D t/2)
      (f.row h (pairX D t) i + (if f.packed then s.1/4 else s.1))
      (f.column h j+s.2.1)).field s.2.2 1 := by
  obtain ⟨rank,b,pk,pair⟩ := peer_indices D even cta hh
  rw [hit.value hi]
  by_cases bit : f.packed <;>
    simp only [Tile.Plane.load,Tile.channel,Tile.token,b,rank,pair,
      show block u / (2*D.c.pairs) % D.c.packs = pack D t from pk,bit,Bool.false_eq_true,↓reduceIte]

theorem AtByte.key (hit : AtByte D u f i ((16*m+z)/64) (r,(16*m+z)%64,y) fp n)
    (even : block t%2 = 0) (cta : block u = block t+h) (hh : h < 2)
    (plane : f = .k ∨ f = .v) (hi : i < D.c.tiles) :
    Tile.value D (f.load D u i ((16*m+z)/64)) (r,(16*m+z)%64,y) =
      (input D.c D.A.ℓ f.buf (batch D t) (pack D t/2) (256*pairX D t + 128*h + r)
        (16*m+z)).field y 1 := by
  rw [hit.issuer hi even cta hh]
  have col : 64*((16*m+z)/64) + (16*m+z)%64 = 16*m+z := Nat.div_add_mod _ _
  rcases plane with rfl|rfl <;>
    simp only [Tile.Plane.row,Tile.Plane.column,col] <;> rfl

theorem AtByte.query (hit : AtByte D u f i ((16*m+z)/64) (r,(16*m+z)%64,y) fp n)
    (even : block t%2 = 0) (cta : block u = block t+h) (hh : h < 2)
    (plane : f = .q ∨ f = .gt) (hi : i < D.c.tiles) :
    Tile.value D (f.load D u i ((16*m+z)/64)) (r,(16*m+z)%64,y) =
      (input D.c D.A.ℓ f.buf (batch D t) (4*pack D t+r%4) (32*i + 16*h + r/4)
        (16*m+z)).field y 1 := by
  rw [hit.issuer hi even cta hh]
  have col : 64*((16*m+z)/64) + (16*m+z)%64 = 16*m+z := Nat.div_add_mod _ _
  rcases plane with rfl|rfl <;>
    simp only [Tile.Plane.row,Tile.Plane.column,col] <;> rfl

theorem AtByte.packed (hit : AtByte D u f i 0 (16*m+z,r,y) fp n)
    (even : block t%2 = 0) (cta : block u = block t+h) (hh : h < 2)
    (plane : f = .g ∨ f = .qt) (hi : i < D.c.tiles) :
    Tile.value D (f.load D u i 0) (16*m+z,r,y) =
      (input D.c D.A.ℓ f.buf (batch D t) (4*pack D t+(16*m+z)%4)
        (32*i+(16*m+z)/4) (64*h+r)).field y 1 := by
  rw [hit.issuer hi even cta hh]
  rcases plane with rfl|rfl <;> rfl

theorem AtByte.keys (hit : AtByte D u .kt i 0 (128*q+16*m+z,r,y) fp n)
    (even : block t%2 = 0) (cta : block u = block t+h) (hh : h < 2)
    (hi : i < D.c.tiles) :
    Tile.value D (Tile.Plane.kt.load D u i 0) (128*q+16*m+z,r,y) =
      (input D.c D.A.ℓ .k (batch D t) (pack D t/2)
        (256*pairX D t+(128*q+16*m+z)) (64*h+r)).field y 1 := by
  rw [hit.issuer hi even cta hh] <;> rfl

end Lachesis.Backward.Main.Load
#print axioms Lachesis.Backward.Main.Load.AtByte.key
#print axioms Lachesis.Backward.Main.Load.AtByte.query
#print axioms Lachesis.Backward.Main.Load.AtByte.packed
#print axioms Lachesis.Backward.Main.Load.AtByte.keys
