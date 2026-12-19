import Proofs.FA4.Point

/-!
# FA4's matrix operands by instruction position

Count key blocks from zero. The product stream advances one K/V slot per product. QK writes S starting from zero at every block, PV accumulates O from one block to the next. The last two PV instructions run after a second wait, because the last quarter of P is released separately.

A lane's row is always its position in the warpgroup. The first two warpgroups act on disjoint halves, reading S in four loads and writing P in four stores. The correction warpgroup handles both halves, optionally rescaling O in place before a further PV, then reading O once to drain the tile.
-/

namespace Lachesis.FA4.Matrix

/-- Shared offsets relative to the dynamic array. -/
def qBase (g : Nat) : Nat := 68608 + 32768*g
def kvBase (s : Nat) : Nat := 134144 + 32768*s

def kMajor (base j : Nat) : Nat := cat 32 0x40004040 (65536 + (1024 + base)/16 + j/4*1024 + j%4*2)
def nMajor (base j : Nat) : Nat := cat 32 0x40004040 (67108864 + (1024 + base)/16 + j*128)

def shape (tr : Bool) : IDesc := ⟨1,0,0,false,tr,128,128,false⟩

def qk (g s j : Nat) (acc : Bool) : Mma :=
  ⟨shape false, .f16, false, 128*g, kMajor (qBase g) j, kMajor (kvBase s) j, acc, [], none⟩

def pv (g s j : Nat) (acc : Bool) : Mma :=
  ⟨shape true, .f16, true, 256 + 128*g, 64 + 128*g + 8*j, nMajor (kvBase s) j, acc, [], none⟩

/-- One of the eight instructions making up a product on one half-tile. -/
structure Part where
  isPV : Bool
  half : Nat
  j : Nat
  deriving DecidableEq, Repr

namespace Part

def code (a : Part) (edge : Bool) : Nat :=
  if a.isPV then
    (if edge then 1022 + 42*a.half else 778 + 112*a.half) + 3*a.j + (if a.j < 6 then 0 else 2)
  else (if edge then 666 + 61*a.half else 864 + 99*a.half) + a.j

def pc (a : Part) (B z : Nat) : Nat := a.code (if a.isPV then z+1 == B else z == 0)

def site (a : Part) (B i z : Nat) : Point := ⟨i+1, z + a.isPV.toNat, a.pc B z⟩

def ofPC (pc : Nat) : Part :=
  let o := fun base => (pc-base) / 3
  if pc < 727 then ⟨false,0,pc-666⟩ else
  if pc < 778 then ⟨false,1,pc-727⟩ else
  if pc < 864 then ⟨true,0,o 778⟩ else
  if pc < 890 then ⟨false,0,pc-864⟩ else
  if pc < 963 then ⟨true,1,o 890⟩ else
  if pc < 1022 then ⟨false,1,pc-963⟩ else
  if pc < 1064 then ⟨true,0,o 1022⟩ else ⟨true,1,o 1064⟩

def slot (a : Part) (B i z : Nat) : Nat := (2 * (i*B + z) + a.isPV.toNat) % 3

def op (a : Part) (B i z : Nat) : Mma :=
  if a.isPV then pv a.half (a.slot B i z) a.j (z != 0 || a.j != 0)
  else qk a.half (a.slot B i z) a.j (a.j != 0)

theorem ofPC_pc {a : Part} (hg : a.half < 2) (hj : a.j < 8) (B z : Nat) : ofPC (a.pc B z) = a := by
  have h : ∀ (tr : Bool) (g : Fin 2) (j : Fin 8) (e : Bool),
      let b : Part := ⟨tr,g,j⟩
      ofPC (b.code e) = b := by native_decide
  exact h a.isPV ⟨_,hg⟩ ⟨_,hj⟩ _

end Part

def key (p : Point) : Nat := p.inner - (Part.ofPC p.pc).isPV.toNat
def product (B : Nat) (p : Point) : Mma := (Part.ofPC p.pc).op B (p.outer-1) (key p)

def ProductSite (B : Nat) (p : Point) : Prop :=
  let a := Part.ofPC p.pc
  0 < p.outer ∧ a.half < 2 ∧ a.j < 8 ∧ key p < B ∧ p = a.site B (p.outer-1) (key p)

theorem product_at {a : Part} (hg : a.half < 2) (hj : a.j < 8) (B i z : Nat) :
    product B (a.site B i z) = a.op B i z := by
  simp [product, key, Part.site, Part.ofPC_pc hg hj]

inductive LaneOp where
  | score | pack | rescaleLd | rescaleSt | drain
  deriving DecidableEq, Repr

structure Lane where
  op : LaneOp
  half : Nat
  j : Nat
  deriving DecidableEq, Repr

namespace Lane

def pc (a : Lane) (z : Nat) : Nat :=
  match a.op with
  | .score => (if z = 0 then 1178 else 2533) + 17*a.j
  | .pack => (if z = 0 then 2355 else 3269) + 9*a.j + (if a.j = 3 then 4 else 0)
  | .rescaleLd => 3572 + 229*a.half + 26*a.j + (if a.j = 0 then 0 else 1)
  | .rescaleSt => 3572 + 229*a.half + 26*(a.j+1)
  | .drain => 4042 + 360*a.half + 43*a.j

def site (a : Lane) (i z : Nat) : Point :=
  ⟨i+1, z + (match a.op with | .score | .pack => 0 | _ => 1), a.pc z⟩

def ofPC (t pc : Nat) : Lane :=
  if pc < 2355 then ⟨.score,t/128,(pc-1178)/17⟩ else
  if pc < 2533 then ⟨.pack,t/128,(pc-2355)/9⟩ else
  if pc < 3269 then ⟨.score,t/128,(pc-2533)/17⟩ else
  if pc < 3572 then ⟨.pack,t/128,(pc-3269)/9⟩ else
  if pc < 4042 then
    let g := (pc-3572)/229
    let d := pc-3572-229*g
    if d = 0 ∨ d%26 = 1 then ⟨.rescaleLd,g,d/26⟩ else ⟨.rescaleSt,g,d/26-1⟩
  else ⟨.drain,(pc-4042)/360,(pc-4042)%360/43⟩

def col (a : Lane) : Nat :=
  match a.op with
  | .score => 128*a.half + 32*a.j
  | .pack => 128*a.half + 64 + 16*a.j
  | _ => 256 + 128*a.half + 16*a.j

def n (a : Lane) : Nat := if a.op = .score then 32 else 16

def store (a : Lane) : Bool := a.op == .pack || a.op == .rescaleSt

def valid (a : Lane) (B t z : Nat) : Prop :=
  z < B ∧ a.half < 2 ∧ match a.op with
    | .score | .pack => t/128 = a.half ∧ a.j < 4
    | .rescaleLd | .rescaleSt => t/128 = 2 ∧ a.j < 8 ∧ z+1 < B
    | .drain => t/128 = 2 ∧ a.j < 8 ∧ z+1 = B

end Lane

def laneCol (t pc : Nat) : Nat := (Lane.ofPC t pc).col
def laneAddr (t pc : Nat) : Nat := 2^16 * (32 * (t / 32 % 4)) + laneCol t pc
def laneN (pc : Nat) : Nat := (Lane.ofPC 0 pc).n
def laneStore (pc : Nat) : Bool := (Lane.ofPC 0 pc).store
def laneKey (p : Point) : Nat := if p.pc < 3572 then p.inner else p.inner-1

def LaneSite (B t : Nat) (p : Point) : Prop :=
  let a := Lane.ofPC t p.pc
  0 < p.outer ∧ a.valid B t (laneKey p) ∧ p = a.site (p.outer-1) (laneKey p)

end Lachesis.FA4.Matrix
