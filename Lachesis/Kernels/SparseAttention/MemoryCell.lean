import Kernels.SparseAttention.MemoryOff

/-! # The Tensor Memory partition

An accumulating issue has two roles at the same destination.
The two score halves occupy columns 400 to 463. Forming either
product consumes the physical 128 lanes of its destination. -/

namespace Lachesis.SparseAttention.Memory
open Front

variable {k : KLaunch} {t : Thread k} {x : Option AsyncOperand} {b : Bool} {r : Rec}
    {tick : Option MbOp} {c h z n i j u w v a p I : Nat} {s : Cursor}

def queryPos (p i : Nat) :=
  if i < 2 then block 229408 (p+1) i else block 229400 (p+1) (i-2)

def scorePos (a i : Nat) :=
  if i < 2 then block 229536 (a+1) i else
    block (229488+16*(a%3)+8*((i-2)/8)) (a/3+1) ((i-2)%8)

def D (acc : Bool) (x : Option AsyncOperand) (b : Bool) :=
  (x = some .acc ∧ b = false ∧ acc = true) ∨ x = none ∧ b = true

inductive Cell (t : Thread k) (w p I h z : Nat) :
    Cursor → AsyncOp → Option AsyncOperand → Bool → Prop
  | copy {i : Nat} (hw : wp t = 8 ∧ elected t) (hi : i < 18)
      (inside : Layout.qCol i ≤ z ∧ z < Layout.qCol i+8) :
      Cell t w p I h z (queryPos p i) (.tcCp true) none true
  | query {i j : Nat} (hw : wp t = 8 ∧ elected t) (hj : j < tiles k w) (hi : i < 18)
      (inside : Layout.qCol i ≤ z ∧ z < Layout.qCol i+8) :
      Cell t w p I h z (scorePos (I+j) i) (.mma 400 (64,128) true) (some .tmem) false
  | score {i j : Nat} {x : Option AsyncOperand} {b : Bool} (hw : wp t = 8 ∧ elected t) (hj : j < tiles k w) (hi : i < 18)
      (inside : 400 ≤ z ∧ z < 464) (role : D (i != 0) x b) :
      Cell t w p I h z (scorePos (I+j) i) (.mma 400 (64,128) true) x b
  | product {i j u : Nat} {x : Option AsyncOperand} {b : Bool} (hw : wp t = 8 ∧ elected t) (hj : j < tiles k w) (hi : i < 4)
      (hu : u < 2) (inside : 128*u ≤ z ∧ z < 128*u+128)
      (role : D (j != 0 || i != 0) x b) :
      Cell t w p I h z (block 229552 (I+j+1) (2*i+u)) (.mma (128*u) (64,256) true) x b
  | fetch {j v : Nat} (hw : wp t < 4) (row : t.2.val = h) (hj : j < tiles k w) (hv : v < 2)
      (inside : 400+32*v ≤ z ∧ z < 400+32*v+32) :
      Cell t w p I h z (block (229576+8*((I+j)%3)) ((I+j)/3+1) v) .tcLd (some .tmem) false
  | scaleIn {j u : Nat} (hw : wp t < 4) (row : t.2.val = h) (hj : j < tiles k w) (nz : 0 < j)
      (hu : u < 8) (inside : 32*u ≤ z ∧ z < 32*u+32) :
      Cell t w p I h z (scaled (I+j) (2*u)) .tcLd (some .tmem) false
  | scaleOut {j u : Nat} (hw : wp t < 4) (row : t.2.val = h) (hj : j < tiles k w) (nz : 0 < j)
      (hu : u < 8) (inside : 32*u ≤ z ∧ z < 32*u+32) :
      Cell t w p I h z (scaled (I+j) (2*u+1)) .tcSt none true
  | finalIn {a : Nat} (hw : wp t < 4) (row : t.2.val = h) (ha : a < 4)
      (inside : 64*a ≤ z ∧ z < 64*a+64) :
      Cell t w p I h z (outPos t (I+tiles k w-1) true a) .tcLd (some .tmem) false

def Identified (t : Thread k) (w p I c h z : Nat) (s : Cursor)
    (r : Rec) (x : Option AsyncOperand) (b : Bool) :=
  c = t.1.val ∧ h < 128 ∧ ∃ op tail, r.own = [.issue op] :: tail ∧ Cell t w p I h z s op x b

private theorem score {stage : Nat} (hw : wp t = 8 ∧ elected t)
    (hj : j < tiles k w) (hi : i < 18)
    (ev : Effect none r (Tree.qk t.1 stage i .done))
    (hit : Piece r (.cell c h z) x b) :
    Identified t w p I c h z (scorePos (I+j) i) r x b := by
  have dest (inD : Loc.cell c h z ∈ Layout.dst t.1 400 128) (d : D (i != 0) x b) :
      Identified t w p I c h z (scorePos (I+j) i) r x b := by
    obtain ⟨cta,row,inside⟩ := cell_rectangle.mp ((Layout.mem_dst (.inl rfl)).mp inD)
    obtain ⟨_,_,_,_,rfl⟩ := ev
    exact ⟨cta,row,_,_,rfl,.score hw hj hi inside d⟩
  obtain ⟨_,_,_,_,rfl⟩ := ev
  rcases hit.product with ⟨inQ,rfl,rfl⟩|⟨key,_⟩|⟨inD,eq,e,acc⟩|⟨inD,eq,e⟩
  · obtain ⟨cta,row,inside⟩ := cell_rectangle.mp inQ
    exact ⟨cta,row,_,_,rfl,.query hw hj hi inside⟩
  · exact (shared_ne_cell key).elim
  · exact dest inD (.inl ⟨eq,e,acc⟩)
  · exact dest inD (.inr ⟨eq,e⟩)

theorem Matrix.cell (hw : wp t = 8 ∧ elected t) (site : Matrix t w p I s tick r)
    (hit : Piece r (.cell c h z) x b) : Identified t w p I c h z s r x b := by
  cases site with
  | commit _ ev =>
    obtain ⟨_,_,_,_,rfl⟩ := ev
    simp [Piece,Access.signal,mb,smBytesAt,sm] at hit
  | load _ e => exact (hit.noLoad e).elim
  | @copy _ i hi ev =>
    rcases hit.copy ev with ⟨key,_⟩|⟨inQ,rfl,rfl⟩
    · exact (shared_ne_cell key).elim
    obtain ⟨cta,row,inside⟩ := cell_rectangle.mp inQ
    obtain ⟨_,_,_,_,rfl⟩ := ev
    exact ⟨cta,row,_,_,rfl,.copy hw hi inside⟩
  | @rotary _ j i hj hi ev =>
    have d := score (p := p) (I := I) hw hj (by omega : i < 18) ev hit
    rwa [scorePos,ite_eq_left hi] at d
  | @main _ j u i hj hu hi ev =>
    have d := score (p := p) (I := I) hw hj (by omega : 2+8*u+i < 18) ev hit
    rwa [scorePos,ite_eq_right (by omega),show (2+8*u+i-2)/8 = u by omega,
      show (2+8*u+i-2)%8 = i by omega] at d
  | @product _ j u i hj hu hi ev =>
    have dest (inD : Loc.cell c h z ∈ Layout.dst t.1 (128*u) 256)
        (d : D (j != 0 || i != 0) x b) :
        Identified t w p I c h z (block 229552 (I+j+1) (2*i+u)) r x b := by
      obtain ⟨cta,row,inside⟩ := cell_rectangle.mp ((Layout.mem_dst (.inr rfl)).mp inD)
      obtain ⟨_,_,_,_,rfl⟩ := ev
      exact ⟨cta,row,_,_,rfl,.product hw hj hi hu inside d⟩
    obtain ⟨_,_,_,_,rfl⟩ := ev
    rcases hit.product with ⟨prob,_⟩|⟨val,_⟩|⟨inD,eq,e,acc⟩|⟨inD,eq,e⟩
    · exact (shared_ne_cell prob).elim
    · exact (shared_ne_cell val).elim
    · exact dest inD (.inl ⟨eq,e,acc⟩)
    · exact dest inD (.inr ⟨eq,e⟩)

end Lachesis.SparseAttention.Memory
#print axioms Lachesis.SparseAttention.Memory.Matrix.cell
