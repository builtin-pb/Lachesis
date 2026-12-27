import Kernels.GatedDelta.NumMeet
import Kernels.GatedDelta.NumDiagonal

/-! # The blocks below the diagonal: what the warps multiply

`Acc` is an access of a 64 by 64 matrix of two-byte entries, with the entry that each half of each register holds. -/

namespace Lachesis.GatedDelta
open Front Flow
open Lachesis.Float (bf16 f32 Arith)

/-! ## Products -/

theorem Product.congr {op : Numerics.Instr} {width n : Nat} {a b a' b' : Nat → Nat} {z w : Nat} (h : Product op width n a b z w)
    (ha : ∀ x < width*n, a x = a' x) (hb : ∀ x < width*n, b x = b' x) : Product op width n a' b' z w := by
  obtain ⟨r,h0,h1,h2⟩ := h
  refine ⟨r,h0,h1,fun t ht => ?_⟩
  have eq {f f' : Nat → Nat} (hf : ∀ x < width*n, f x = f' x) : ((List.range width).map fun j => f (width*t+j)) = (List.range width).map fun j => f' (width*t+j) :=
    List.map_congr_left fun j hj => hf _ (by have := List.mem_range.mp hj; calc width*t+j < width*(t+1) := by rw [Nat.mul_succ]; omega
                                                                            _ ≤ width*n := Nat.mul_le_mul_left _ ht)
  simpa only [eq ha,eq hb] using h2 t ht

theorem Product.lt {op : Numerics.Instr} {width n : Nat} {a b : Nat → Nat} {z w : Nat} (h : Product op width (n+1) a b z w) : w < 2^32 := by
  obtain ⟨r,-,rfl,h⟩ := h
  exact (h n (by omega)).1

/-- One product after another. -/
theorem Product.snoc {op : Numerics.Instr} {width n : Nat} {a b : Nat → Nat} {z y w : Nat} (h : Product op width n a b z y)
    (h' : Product op width 1 (fun x => a (width*n + x)) (fun x => b (width*n + x)) y w) : Product op width (n+1) a b z w := by
  obtain ⟨r,h0,h1,h2⟩ := h
  obtain ⟨s,s0,s1,s2⟩ := h'
  refine ⟨fun t => if t ≤ n then r t else w,by simp [h0],by simp,fun t ht => ?_⟩
  by_cases e : t < n
  · simpa only [show t+1 ≤ n by omega,show t ≤ n by omega,↓reduceIte] using h2 t e
  · obtain rfl : t = n := by omega
    have := s2 0 (by omega)
    simp only [Nat.mul_zero,Nat.zero_add,s0,s1] at this
    simpa only [show ¬t+1 ≤ t by omega,Nat.le_refl,↓reduceIte,h1] using this

/-! ## Accesses of a matrix -/

/-- The access at a line: by a thread of its own row (`none`), or by the warp with its tiles upright (`some false`) or turned (`some true`). -/
structure Acc where
  pc : Nat
  kind : Option Bool := none
  u : Nat → Nat
  i : Nat → Nat
  j : Nat → Nat
  regs : List Nat

/-- The entry that the half `h` of the register `x` of the thread `p` holds. -/
def Acc.at_ (a : Acc) (p x h : Nat) : Nat × Nat := match a.kind with
  | none => (a.i p,a.j p + 2*x + h)
  | some tr =>
    let q := 32*(p/32) + 8*x + if tr then 2*(p%4)+h else p%32/4
    (a.i q,a.j q + if tr then p%32/4 else 2*(p%4)+h)

/-- The registers hold the matrix's entries. -/
def Acc.Held (a : Acc) (V : Nat → Mat) (F : Nat → Nat → Nat) : Prop :=
  ∀ p < 128, ∀ x < a.regs.length, ∀ h < 2, bits (F p (a.regs.getD x 0)) (16*h) 16 = V (a.u p) (a.at_ p x h).1 (a.at_ p x h).2

/-- The MMAs of a list. -/
def dotsOf (as : List Code) : List (Nat × List Nat × List Nat × List Nat) := as.filterMap fun
  | .op _ (.dot width ds ab cs) => some (width,ds,ab,cs)
  | _ => none

/-- Each MMA of a warp is a product of the numbers that its lanes hold. -/
def Dots (as : List Code) (F : Nat → Nat → Nat) : Prop := ∀ o ∈ dotsOf as, ∀ w < 4, ∀ l < 32, ∀ j < 4,
  Product (.sync 16) o.1 1 (tileAt (fun q => F (32*w+q)) (fun x => o.2.2.1.getD (2*x + j/2) 0) (l/4))
    (tileAt (fun q => F (32*w+q)) (fun x => o.2.2.1.getD (o.1/4 + x) 0) (2*(l%4) + j%2)) (bits (F (32*w+l) (o.2.2.2.getD j 0)) 0 32) (F (32*w+l) (o.2.1.getD j 0))

namespace Inverse

noncomputable abbrev joinEdges := edgesAt (linesOf (joined 0 0))

set_option maxRecDepth 65536 in
theorem zero_reg : term joinEdges 3 (.reg 1318 0 32) = .leaf (.imm 0) := by decide +kernel

set_option maxRecDepth 65536 in
theorem terms8 : ∀ h < 2,
    term joinEdges 8 (.reg 1337 h 16) = .cast f32 bf16 (.two f32 .sub (.leaf (.imm 0)) (.leaf (.reg (1319+h) 0 32))) ∧
    term joinEdges 2 (.reg 1343 h 16) = .cast f32 bf16 (.leaf (.reg (1339+h) 0 32)) ∧
    term joinEdges 8 (.reg 1373 h 16) = .cast f32 bf16 (.two f32 .sub (.leaf (.imm 0)) (.leaf (.reg (1356+h) 0 32))) ∧
    term joinEdges 2 (.reg 1379 h 16) = .cast f32 bf16 (.leaf (.reg (1375+h) 0 32)) := by decide +kernel

/-- Where the negated products are, by the eight columns and the eight rows. -/
def neg16 (J I : Nat) : Nat := [1424,1425,1422,1423].getD (2*J+I) 0
def neg32 (J I : Nat) : Nat := [1557,1558,1555,1556,1579,1580,1577,1578].getD (2*J+I) 0

set_option maxRecDepth 65536 in
theorem terms16 : ∀ J < 2, ∀ I < 2, ∀ h < 2,
    term joinEdges 8 (.reg (neg16 J I) h 16) = .one bf16 .neg (.cast f32 bf16 (.leaf (.reg (1399+4*J+2*I+h) 0 32))) ∧
    term joinEdges 8 (.reg (1440+2*J+I) h 16) = .cast f32 bf16 (.leaf (.reg (1426+4*J+2*I+h) 0 32)) := by decide +kernel

set_option maxRecDepth 65536 in
theorem terms32 : ∀ J < 4, ∀ I < 2, ∀ h < 2,
    term joinEdges 8 (.reg (neg32 J I) h 16) = .one bf16 .neg (.cast f32 bf16 (.leaf (.reg (1503+4*J+2*I+h) 0 32))) ∧
    term joinEdges 8 (.reg ((if J < 2 then 1607 else 1610)+2*J+I) h 16) = .cast f32 bf16 (.leaf (.reg (1581+4*J+2*I+h) 0 32)) := by decide +kernel

/-- The accesses of the three rounds: of what the products were (`true`), or of what the inverse is. -/
def joinReads : List (Bool × Acc) :=
  let u := fun p => p/64
  let half (pc v m : Nat) (rs : List Nat) (side : Nat) (below : Bool) (tr : Bool) (reg : Nat) : Bool × Acc :=
    (m = 1,⟨pc,some tr,fun _ => v,fun p => 16*(p/32) + (if below then 8 else 0) + p%8,fun p => 16*(p/32) + side,reg :: rs⟩)
  [half 1423 0 0 [] 8 true false 1313, half 1427 0 1 [] 0 true true 1317, half 1441 0 0 [] 0 false true 1336, half 1446 0 0 [] 0 true false 1343,
   half 1454 1 0 [] 8 true false 1351, half 1458 1 1 [] 0 true true 1355, half 1470 1 0 [] 0 false true 1372, half 1475 1 0 [] 0 true false 1379,
   (false,⟨1485,some false,u,fun p => 32*(p/32%2) + 16 + p%16,fun p => 32*(p/32%2) + 16 + 8*(p/16%2),[1388,1389,1390,1391]⟩),
   (true,⟨1489,some true,u,fun p => 32*(p/32%2) + 16 + p%16,fun p => 32*(p/32%2) + 8*(p/16%2),[1395,1396,1397,1398]⟩),
   (false,⟨1493,some true,u,fun p => 32*(p/32%2) + p%16,fun p => 32*(p/32%2) + 8*(p/16%2),[1408,1409,1410,1411]⟩),
   (false,⟨1517,some false,u,fun p => 32*(p/32%2) + 16 + p%16,fun p => 32*(p/32%2) + 8*(p/16%2),[1440,1441,1442,1443]⟩),
   (false,⟨1526,some false,u,fun p => 32 + 16*(p/32%2) + p%16,fun p => 32 + 8*(p/16%2),[1451,1452,1453,1454]⟩),
   (false,⟨1532,some false,u,fun p => 32 + 16*(p/32%2) + p%16,fun p => 48 + 8*(p/16%2),[1460,1461,1462,1463]⟩),
   (true,⟨1536,some true,u,fun p => 32 + p%16,fun p => 8*(p/16%2),[1467,1468,1469,1470]⟩),
   (true,⟨1541,some true,u,fun p => 32 + p%16,fun p => 16 + 8*(p/16%2),[1475,1476,1477,1478]⟩),
   (true,⟨1542,some true,u,fun p => 48 + p%16,fun p => 8*(p/16%2),[1479,1480,1481,1482]⟩),
   (true,⟨1543,some true,u,fun p => 48 + p%16,fun p => 16 + 8*(p/16%2),[1483,1484,1485,1486]⟩),
   (false,⟨1569,some true,u,fun p => p%16,fun p => 8*(p/16%2),[1536,1537,1538,1539]⟩),
   (false,⟨1571,some true,u,fun p => p%16,fun p => 16 + 8*(p/16%2),[1541,1542,1543,1544]⟩),
   (false,⟨1572,some true,u,fun p => 16 + p%16,fun p => 8*(p/16%2),[1545,1546,1547,1548]⟩),
   (false,⟨1573,some true,u,fun p => 16 + p%16,fun p => 16 + 8*(p/16%2),[1549,1550,1551,1552]⟩),
   (false,⟨1604,some false,u,fun p => 32 + 16*(p/32%2) + p%16,fun p => 8*(p/16%2),[1607,1608,1609,1610]⟩),
   (false,⟨1610,some false,u,fun p => 32 + 16*(p/32%2) + p%16,fun p => 16 + 8*(p/16%2),[1614,1615,1616,1617]⟩)]

variable {F : Nat → Nat → Nat} {M U : Nat → Mat}

/-- A tile that lies as the lanes do: the lanes `4 g` to `4 g + 3` hold the row `g`. -/
theorem Acc.up {a : Acc} {V : Nat → Mat} (H : a.Held V F) (hk : a.kind = some false) (X : Nat) {w g x r u i j : Nat} (hw : w < 4) (hg : g < 8) (hX : X < a.regs.length)
    (hr : a.regs.getD X 0 = r) (hu : a.u (32*w + (4*g + x%8/2)) = u) (hi : a.i (32*w + 8*X + g) = i) (hj : a.j (32*w + 8*X + g) + x%8 = j) :
    bits (F (32*w + (4*g + x%8/2)) r) (16*(x%2)) 16 = V u i j := by
  rw [← hr,H _ (by omega) X hX _ (by omega),hu]
  unfold Acc.at_
  rw [hk]
  simp only [Bool.false_eq_true,↓reduceIte]
  rw [show 32*((32*w + (4*g + x%8/2))/32) + 8*X + (32*w + (4*g + x%8/2))%32/4 = 32*w + 8*X + g by omega,
    show 2*((32*w + (4*g + x%8/2))%4) + x%2 = x%8 by omega,hi,hj]

/-- A tile turned: they hold the column `g`. -/
theorem Acc.turned {a : Acc} {V : Nat → Mat} (H : a.Held V F) (hk : a.kind = some true) (X : Nat) {w g x r u i j : Nat} (hw : w < 4) (hg : g < 8) (hX : X < a.regs.length)
    (hr : a.regs.getD X 0 = r) (hu : a.u (32*w + (4*g + x%8/2)) = u) (hi : a.i (32*w + 8*X + x%8) = i) (hj : a.j (32*w + 8*X + x%8) + g = j) :
    bits (F (32*w + (4*g + x%8/2)) r) (16*(x%2)) 16 = V u i j := by
  rw [← hr,H _ (by omega) X hX _ (by omega),hu]
  unfold Acc.at_
  rw [hk]
  simp only [↓reduceIte]
  rw [show 32*((32*w + (4*g + x%8/2))/32) + 8*X + (2*((32*w + (4*g + x%8/2))%4) + x%2) = 32*w + 8*X + x%8 by omega,
    show (32*w + (4*g + x%8/2))%32/4 = g by omega,hi,hj]

abbrev four (d : Nat) := [d,d+1,d+2,d+3]
theorem four_get {d j : Nat} (h : j < 4) : (four d).getD j 0 = d + j := by
  interval_cases j <;> rfl
theorem four_half {d i h : Nat} (hj : 2*i+h < 4) : (four d).getD (2*i+h) 0 = d + 2*i + h := by rw [four_get hj,Nat.add_assoc]
theorem same_get {c j : Nat} (h : j < 4) : [c,c,c,c].getD j 0 = c := by
  interval_cases j <;> rfl

/-- The number that the lane `4 g + c` gets from an MMA for its element `j`. -/
theorem Dots.prod {as : List Code} (h : Dots as F) {width : Nat} {ds ab cs : List Nat} (ho : (width,ds,ab,cs) ∈ dotsOf as) {w g c j : Nat} (hw : w < 4) (hg : g < 8) (hc : c < 4) (hj : j < 4) {a b : Nat → Nat} {z d : Nat}
    (hd : ds.getD j 0 = d) (hz : bits (F (32*w + (4*g+c)) (cs.getD j 0)) 0 32 = z)
    (ha : ∀ x < width, bits (F (32*w + (4*g + x%8/2)) (ab.getD (2*(x/8) + j/2) 0)) (16*(x%2)) 16 = a x)
    (hb : ∀ x < width, bits (F (32*w + (4*(2*c + j%2) + x%8/2)) (ab.getD (width/4 + x/8) 0)) (16*(x%2)) 16 = b x) :
    Product (.sync 16) width 1 a b z (bits (F (32*w + (4*g+c)) d) 0 32) := by
  have p := h _ ho w hw (4*g+c) (by omega) j hj
  dsimp only at p
  rw [hz,hd,show (4*g+c)/4 = g by omega,show (4*g+c)%4 = c by omega] at p
  rw [show bits (F (32*w + (4*g+c)) d) 0 32 = F (32*w + (4*g+c)) d by unfold bits; rw [pow_zero,Nat.div_one,Nat.mod_eq_of_lt p.lt]]
  exact p.congr (fun x hx => ha x (by omega)) fun x hx => hb x (by omega)

/-- Settle a place in the matrix. -/
macro "place" : tactic => `(tactic| (dsimp only; omega))

/-- **The first round**: a warp for each of the four blocks of a chunk. -/
theorem correction8 {pc₁ pc₂ pc₃ pc₄ u rD rC rA rY d₁ rP rP' d₂ : Nat}
    (hD : Acc.Held ⟨pc₁,some false,fun _ => u,fun p => 16*(p/32) + 8 + p%8,fun p => 16*(p/32) + 8,[rD]⟩ U F)
    (hC : Acc.Held ⟨pc₂,some true,fun _ => u,fun p => 16*(p/32) + 8 + p%8,fun p => 16*(p/32) + 0,[rC]⟩ M F)
    (hA : Acc.Held ⟨pc₃,some true,fun _ => u,fun p => 16*(p/32) + 0 + p%8,fun p => 16*(p/32) + 0,[rA]⟩ U F)
    (hY : Acc.Held ⟨pc₄,some false,fun _ => u,fun p => 16*(p/32) + 8 + p%8,fun p => 16*(p/32) + 0,[rY]⟩ U F)
    (dots : Dots (joined 0 0) F) (zero : ∀ p < 128, bits (F p 1318) 0 32 = 0)
    (o₁ : (8,four d₁,[rD,rD,rC],[1318,1318,1318,1318]) ∈ dotsOf (joined 0 0))
    (o₂ : (8,four d₂,[rP,rP',rA],[1318,1318,1318,1318]) ∈ dotsOf (joined 0 0))
    (neg : ∀ p < 128, ∀ h < 2, ∃ v, Calc f32 .sub [0,bits (F p (d₁+h)) 0 32] v ∧ Cast f32 bf16 v (bits (F p rP) (16*h) 16))
    (out : ∀ p < 128, ∀ h < 2, Cast f32 bf16 (bits (F p (d₂+h)) 0 32) (bits (F p rY) (16*h) 16)) {t : Nat} (ht : t < 4) :
    Correction 8 (fun i j => U u (16*t+i) (16*t+j)) (fun i j => M u (16*t+8+i) (16*t+j)) (fun i j => U u (16*t+8+i) (16*t+8+j)) (fun i j => U u (16*t+8+i) (16*t+j)) := by
  refine ⟨fun i j => bits (F (32*t + (4*i+j%8/2)) rP) (16*(j%2)) 16,fun i hi j hj => ⟨?_,?_⟩⟩
  · obtain ⟨v,h1,h2⟩ := neg (32*t + (4*i+j%8/2)) (by omega) (j%2) (by omega)
    exact ⟨_,v,Dots.prod dots o₁ (c := j%8/2) (j := j%2) ht hi (by omega) (by omega) (four_get (by omega)) (by rw [same_get (by omega)]; exact zero _ (by omega))
      (fun x hx => Acc.up hD rfl 0 ht hi (by simp) (by rw [show 2*(x/8)+j%2/2 = 0 by omega]; rfl) rfl (by place) (by place))
      (fun x hx => Acc.turned hC rfl 0 ht (by omega) (by simp) (by rw [show 8/4+x/8 = 2 by omega]; rfl) rfl (by place) (by place)),h1,h2⟩
  · refine ⟨bits (F (32*t + (4*i+j%8/2)) (d₂+j%2)) 0 32,?_,?_⟩
    · exact Dots.prod dots o₂ (c := j%8/2) (j := j%2) ht hi (by omega) (by omega) (four_get (by omega)) (by rw [same_get (by omega)]; exact zero _ (by omega))
        (fun x hx => by rw [show 2*(x/8)+j%2/2 = 0 by omega]; rfl)
        (fun x hx => Acc.turned hA rfl 0 ht (by omega) (by simp) (by rw [show 8/4+x/8 = 2 by omega]; rfl) rfl (by place) (by place))
    · have := Acc.up hY rfl 0 (w := t) (g := i) (x := j) (i := 16*t+8+i) (j := 16*t+j) ht hi (by simp) rfl rfl (by place) (by place)
      dsimp only
      rw [← this]
      exact out _ (by omega) _ (by omega)

theorem nth_dots16 : ∀ J < 2, (16,four (1399+4*J),[1388,1389,1390,1391,1395+2*J,1396+2*J],[1318,1318,1318,1318]) ∈ dotsOf (joined 0 0) ∧
    (16,four (1426+4*J),[1424,1425,1422,1423,1408+2*J,1409+2*J],[1318,1318,1318,1318]) ∈ dotsOf (joined 0 0) := by
  intro J hJ
  interval_cases J <;> refine ⟨?_,?_⟩ <;> decide +kernel

theorem nth_dots32 : ∀ J < 4, (16,four (1487+4*J),[1451,1452,1453,1454,(if J < 2 then 1467 else 1471)+2*J,(if J < 2 then 1468 else 1472)+2*J],[1318,1318,1318,1318]) ∈ dotsOf (joined 0 0) ∧
    (16,four (1503+4*J),[1460,1461,1462,1463,1479+2*J,1480+2*J],four (1487+4*J)) ∈ dotsOf (joined 0 0) ∧
    (16,four (1559+4*J),[1557,1558,1555,1556,(if J < 2 then 1536 else 1537)+2*J,(if J < 2 then 1537 else 1538)+2*J],[1318,1318,1318,1318]) ∈ dotsOf (joined 0 0) ∧
    (16,four (1581+4*J),[1579,1580,1577,1578,1545+2*J,1546+2*J],four (1559+4*J)) ∈ dotsOf (joined 0 0) := by
  intro J hJ
  interval_cases J <;> refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem front {X a b c d e f : Nat} (h : X < 4) : [a,b,c,d,e,f].getD X 0 = [a,b,c,d].getD X 0 := by interval_cases X <;> rfl
theorem back {x a b c d e f : Nat} (h : x < 16) : [a,b,c,d,e,f].getD (16/4+x/8) 0 = [e,f].getD (x/8) 0 := by
  rcases (show x/8 = 0 ∨ x/8 = 1 by omega) with h | h <;> rw [h] <;> rfl
theorem next {x a b : Nat} (h : x < 16) (e : b = a + 1) : [a,b].getD (x/8) 0 = a + x/8 := by
  subst e
  rcases (show x/8 = 0 ∨ x/8 = 1 by omega) with h | h <;> rw [h] <;> rfl

/-- **The second round**: a warp for each of the two blocks of a chunk. -/
theorem correction16 (held : ∀ x ∈ joinReads, x.2.Held (if x.1 then M else U) F) (dots : Dots (joined 0 0) F) (zero : ∀ p < 128, bits (F p 1318) 0 32 = 0)
    (lines : ∀ p < 128, ∀ q ∈ linesOf (joined 0 0), eqAt (F p) q) {u t : Nat} (hu : u < 2) (ht : t < 2) :
    Correction 16 (fun i j => U u (32*t+i) (32*t+j)) (fun i j => M u (32*t+16+i) (32*t+j)) (fun i j => U u (32*t+16+i) (32*t+16+j)) (fun i j => U u (32*t+16+i) (32*t+j)) := by
  have hD := held _ (List.mem_of_getElem? (i := 8) rfl)
  have hC := held _ (List.mem_of_getElem? (i := 9) rfl)
  have hA := held _ (List.mem_of_getElem? (i := 10) rfl)
  have hY := held _ (List.mem_of_getElem? (i := 11) rfl)
  have w4 : 2*u+t < 4 := by omega
  refine ⟨fun i j => bits (F (32*(2*u+t) + (4*(i%8)+j%8/2)) (neg16 (j/8) (i/8))) (16*(j%2)) 16,fun i hi j hj => ?_⟩
  have g8 : i%8 < 8 := by omega
  have c4 : j%8/2 < 4 := by omega
  have j4 : 2*(i/8)+j%2 < 4 := by omega
  obtain ⟨T,T'⟩ := terms16 (j/8) (by omega) (i/8) (by omega) (j%2) (by omega)
  have o := nth_dots16 (j/8) (by omega)
  constructor
  · obtain ⟨v,⟨u',h,h1⟩,h2⟩ := made (lines (32*(2*u+t) + (4*(i%8)+j%8/2)) (by omega)) T
    cases h
    refine ⟨_,v,Dots.prod dots o.1 (c := j%8/2) (j := 2*(i/8)+j%2) w4 g8 c4 j4 (four_half j4) (by rw [same_get j4]; exact zero _ (by omega))
      (fun x hx => Acc.up hD rfl (2*(x/8)+i/8) w4 g8 (by change _ < 4; omega) ?_ (by place) (by place) (by place))
      (fun x hx => Acc.turned hC rfl (2*(j/8)+x/8) w4 (by omega) (by change _ < 4; omega) ?_ (by place) (by place) (by place)),by rw [ite_eq_right (by decide)]; exact ⟨h1,h2⟩⟩
    · rw [front (by omega),show 2*(x/8) + (2*(i/8)+j%2)/2 = 2*(x/8)+i/8 by omega]
    · rw [back hx,next hx (by omega),Nat.add_assoc]; exact four_get (d := 1395) (by omega)
  · refine ⟨_,Dots.prod dots o.2 (c := j%8/2) (j := 2*(i/8)+j%2) w4 g8 c4 j4 (four_half j4) (by rw [same_get j4]; exact zero _ (by omega))
      (fun x hx => ?_) (fun x hx => Acc.turned hA rfl (2*(j/8)+x/8) w4 (by omega) (by change _ < 4; omega) ?_ (by place) (by place) (by place)),?_⟩
    · rw [front (by omega),show 2*(x/8) + (2*(i/8)+j%2)/2 = 2*(x/8)+i/8 by omega]; rfl
    · rw [back hx,next hx (by omega),Nat.add_assoc]; exact four_get (d := 1408) (by omega)
    · obtain ⟨u',h,h1⟩ := made (lines (32*(2*u+t) + (4*(i%8)+j%8/2)) (by omega)) T'
      cases h
      have := Acc.up hY rfl (2*(j/8)+i/8) (w := 2*u+t) (g := i%8) (x := j) (u := u) (i := 32*t+16+i) (j := 32*t+j) (r := 1440+2*(j/8)+i/8) w4 g8
        (by change _ < 4; omega) (by rw [Nat.add_assoc]; exact four_get (d := 1440) (by omega)) (by place) (by place) (by place)
      dsimp only
      rw [ite_eq_right (by decide)] at this
      rw [← this]
      exact h1

/-- **The third round**: a chunk's block has two warps, a half of its rows each. -/
theorem correction32 (held : ∀ x ∈ joinReads, x.2.Held (if x.1 then M else U) F) (dots : Dots (joined 0 0) F) (zero : ∀ p < 128, bits (F p 1318) 0 32 = 0)
    (lines : ∀ p < 128, ∀ q ∈ linesOf (joined 0 0), eqAt (F p) q) {u : Nat} (hu : u < 2) :
    Correction 32 (U u) (fun i j => M u (32+i) j) (fun i j => U u (32+i) (32+j)) (fun i j => U u (32+i) j) := by
  have get := fun i {x} (h : joinReads[i]? = some x) => held x (List.mem_of_getElem? h)
  refine ⟨fun i j => bits (F (32*(2*u+i/16) + (4*(i%8)+j%8/2)) (neg32 (j/8) (i%16/8))) (16*(j%2)) 16,fun i hi j hj => ?_⟩
  have w4 : 2*u+i/16 < 4 := by omega
  have g8 : i%8 < 8 := by omega
  have c4 : j%8/2 < 4 := by omega
  have j4 : 2*(i%16/8)+j%2 < 4 := by omega
  obtain ⟨T,T'⟩ := terms32 (j/8) (by omega) (i%16/8) (by omega) (j%2) (by omega)
  have o := nth_dots32 (j/8) (by omega)
  constructor
  · obtain ⟨v,⟨u',h,h1⟩,h2⟩ := made (lines (32*(2*u+i/16) + (4*(i%8)+j%8/2)) (by omega)) T
    cases h
    refine ⟨_,v,Product.snoc (Dots.prod dots o.1 (c := j%8/2) (j := 2*(i%16/8)+j%2) w4 g8 c4 j4 (four_get j4) (by rw [same_get j4]; exact zero _ (by omega))
      (fun x hx => Acc.up (get 12 rfl) rfl (2*(x/8)+i%16/8) w4 g8 (by change _ < 4; omega) ?_ (by place) (by place) (by place))
      (fun x hx => ?_)) (Dots.prod dots o.2.1 (c := j%8/2) (j := 2*(i%16/8)+j%2) w4 g8 c4 j4 (four_half j4) (by rw [four_get j4])
      (fun x hx => Acc.up (get 13 rfl) rfl (2*(x/8)+i%16/8) w4 g8 (by change _ < 4; omega) ?_ (by place) (by place) (by place))
      (fun x hx => ?_)),by rw [ite_eq_right (by decide)]; exact ⟨h1,h2⟩⟩
    · rw [front (by omega),show 2*(x/8) + (2*(i%16/8)+j%2)/2 = 2*(x/8)+i%16/8 by omega]
    · rw [back hx,next hx (by split_ifs <;> omega)]
      by_cases c : j/8 < 2
      · rw [ite_eq_left c]
        exact Acc.turned (get 14 rfl) rfl (2*(j/8)+x/8) w4 (by omega) (by change _ < 4; omega) (by rw [Nat.add_assoc]; exact four_get (d := 1467) (by omega)) (by place) (by place) (by place)
      · rw [ite_eq_right c]
        exact Acc.turned (get 15 rfl) rfl (2*(j/8-2)+x/8) w4 (by omega) (by change _ < 4; omega) ((four_get (d := 1475) (by omega)).trans (by omega)) (by place) (by place) (by place)
    · rw [front (by omega),show 2*(x/8) + (2*(i%16/8)+j%2)/2 = 2*(x/8)+i%16/8 by omega]
    · rw [back hx,next hx (by omega)]
      by_cases c : j/8 < 2
      · exact Acc.turned (get 16 rfl) rfl (2*(j/8)+x/8) w4 (by omega) (by change _ < 4; omega) (by rw [Nat.add_assoc]; exact four_get (d := 1479) (by omega)) (by place) (by place) (by place)
      · exact Acc.turned (get 17 rfl) rfl (2*(j/8-2)+x/8) w4 (by omega) (by change _ < 4; omega) ((four_get (d := 1483) (by omega)).trans (by omega)) (by place) (by place) (by place)
  · refine ⟨_,Product.snoc (Dots.prod dots o.2.2.1 (c := j%8/2) (j := 2*(i%16/8)+j%2) w4 g8 c4 j4 (four_get j4) (by rw [same_get j4]; exact zero _ (by omega))
      (fun x hx => ?_) (fun x hx => ?_)) (Dots.prod dots o.2.2.2 (c := j%8/2) (j := 2*(i%16/8)+j%2) w4 g8 c4 j4 (four_half j4) (by rw [four_get j4])
      (fun x hx => ?_) (fun x hx => ?_)),?_⟩
    · rw [front (by omega),show 2*(x/8) + (2*(i%16/8)+j%2)/2 = 2*(x/8)+i%16/8 by omega]
      dsimp only [neg32]
      rcases (show x/8 = 0 ∨ x/8 = 1 by omega) with h | h <;> rcases (show i%16/8 = 0 ∨ i%16/8 = 1 by omega) with h' | h' <;> rw [h,h'] <;> rfl
    · rw [back hx,next hx (by split_ifs <;> omega)]
      by_cases c : j/8 < 2
      · rw [ite_eq_left c]
        exact Acc.turned (get 18 rfl) rfl (2*(j/8)+x/8) w4 (by omega) (by change _ < 4; omega) (by rw [Nat.add_assoc]; exact four_get (d := 1536) (by omega)) (by place) (by place) (by place)
      · rw [ite_eq_right c]
        exact Acc.turned (get 19 rfl) rfl (2*(j/8-2)+x/8) w4 (by omega) (by change _ < 4; omega) ((four_get (d := 1541) (by omega)).trans (by omega)) (by place) (by place) (by place)
    · rw [front (by omega),show 2*(x/8) + (2*(i%16/8)+j%2)/2 = 2*(x/8)+i%16/8 by omega]
      have e8 : (16*1+x)%8 = x%8 := by omega
      have e2 : (16*1+x)%2 = x%2 := by omega
      have e3 : (16*1+x)/8 = 2+x/8 := by omega
      dsimp only [neg32]
      rw [e8,e2,e3]
      rcases (show x/8 = 0 ∨ x/8 = 1 by omega) with h | h <;> rcases (show i%16/8 = 0 ∨ i%16/8 = 1 by omega) with h' | h' <;> rw [h,h'] <;> rfl
    · rw [back hx,next hx (by omega)]
      by_cases c : j/8 < 2
      · exact Acc.turned (get 20 rfl) rfl (2*(j/8)+x/8) w4 (by omega) (by change _ < 4; omega) (by rw [Nat.add_assoc]; exact four_get (d := 1545) (by omega)) (by place) (by place) (by place)
      · exact Acc.turned (get 21 rfl) rfl (2*(j/8-2)+x/8) w4 (by omega) (by change _ < 4; omega) ((four_get (d := 1549) (by omega)).trans (by omega)) (by place) (by place) (by place)
    · obtain ⟨u',h,h1⟩ := made (lines (32*(2*u+i/16) + (4*(i%8)+j%8/2)) (by omega)) T'
      cases h
      have rowAt : ∀ J < 2, 32 + 16*((32*(2*u+i/16) + 8*(2*J+i%16/8) + i%8)/32%2) + (32*(2*u+i/16) + 8*(2*J+i%16/8) + i%8)%16 = 32+i := by
        intro J hJ
        rw [show (32*(2*u+i/16) + 8*(2*J+i%16/8) + i%8)/32 = 2*u+i/16 by omega,show (32*(2*u+i/16) + 8*(2*J+i%16/8) + i%8)%16 = 8*(i%16/8)+i%8 by omega]
        omega
      by_cases c : j/8 < 2
      · have := Acc.up (get 22 rfl) rfl (2*(j/8)+i%16/8) (w := 2*u+i/16) (g := i%8) (x := j) (u := u) (i := 32+i) (j := j) (r := 1607+2*(j/8)+i%16/8) w4 g8
          (by change _ < 4; omega) (by rw [Nat.add_assoc]; exact four_get (d := 1607) (by omega)) (by place) (rowAt _ c) (by place)
        dsimp only
        rw [ite_eq_right (by decide)] at this
        rw [ite_eq_left c] at h1
        rw [← this]
        exact h1
      · have := Acc.up (get 23 rfl) rfl (2*(j/8-2)+i%16/8) (w := 2*u+i/16) (g := i%8) (x := j) (u := u) (i := 32+i) (j := j) (r := 1610+2*(j/8)+i%16/8) w4 g8
          (by change _ < 4; omega) ((four_get (d := 1614) (by omega)).trans (by omega)) (by place) (rowAt _ (by omega)) (by place)
        dsimp only
        rw [ite_eq_right (by decide)] at this
        rw [ite_eq_right c] at h1
        rw [← this]
        exact h1

end Inverse
end Lachesis.GatedDelta
#print axioms Lachesis.GatedDelta.Inverse.correction32
