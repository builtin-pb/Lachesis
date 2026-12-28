import Kernels.FA4Backward.Main.ComputeValueCells
import Kernels.FA4Backward.Main.ComputeValueWrites
import Kernels.FA4Backward.Main.ComputeValueTable

/-! # dS spills for a dQ pass

A rank keeps its own half and sends the other. Index both halves
by the original score row and by the column within the half. This
is the layout before the dQ transpose. -/

namespace Lachesis.Backward.Main.Compute
open Front Setup Exec
open FA4Causal (spot sm)
open Reduction (shared_map)

set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

variable {S : Launches} {H : History S} {D : Setup S} {u : S.Thread}
  {a q turn : Nat} {e : H.E}

/-- A read gets the indicated rows of one swizzled 16 KiB tile.
The write can be a four-byte lane spill or an exchange. -/
def Spilled (H : History S) (e : H.E) (c base : Nat) (rows : Nat → Prop)
    (f : Nat → Nat → Nat) : Prop :=
  ∀ r < 128, rows r → ∀ j < 64, f r j < 2^16 ∧
    ∀ b < 2, let l : Place := (some 1,sm c (base+spot r j b))
             ∃ w k, H.X.rf w l e ∧ (H.X.fp w)[k]? = some l ∧
               (H.X.wv w).part 8 k = some ((f r j).field b 1)

/-- dS entry read by rank a from keys in rank q. -/
def derivative (T : Table) (D : Setup S) (u : S.Thread) (turn a q r j : Nat) :=
  T.ds (Load.batch D u) (4*Load.pack D u+(64*a+j)%4)
    (32*(firstTile D u+turn)+(64*a+j)/4) (256*pairX D u+128*q+r)

private theorem single (y z : Nat) {b : Nat} (hb : b < 2) :
    (Val.num y).part 8 (2*z+b) = some ((bits y (16*z) 16).field b 1) := by
  rw [Nat.field,show (256:Nat)^b = 2^(8*b) by rw [pow_mul]; rfl]
  change some (bits y (8*(2*z+b)) 8) = some (bits (bits y (16*z) 16) (8*b) 8)
  simp only [bits]
  rw [bits_mod _ 16 (8*b) 8 (by omega),Nat.div_div_eq_div_mul,← pow_add,
    show 16*z+8*b = 8*(2*z+b) by omega]

theorem spills (h : Active D u) (even : block u%2 = 0) (ht : turn < work D u)
    (ha : a < 2) (hq : q < 2) (rows : Nat → Prop)
    (all : S.prog.Executes H.runs H.X)
    (R : Producer D → Transfer) (pos : Producer D → Nat → Nat)
    (valid : ∀ p, (R p).Valid D p.t p.i)
    (present : ∀ p, ∃ m, ∀ j z, ((R p).records p.t p.i m []).reverse[j]? = some z →
      (H.runs p.t)[pos p j]? = some z)
    (T : Table) (stored : ∀ p : Producer D,
      let b := Load.batch D p.t
      let x := element D p.t p.i p.g p.j
      p.products (R p) = (T.prob b x.h x.i x.j,T.ds b x.h x.i x.j))
    (feed : ∀ p : Producer D, block p.t = block u+q → p.i = turn → p.g = a →
      rows (tid p.t%128) → ∀ w x y, H.X.ev w = .own p.t (p.t,pos p p.spillSite) 0
        (.acc ⟨sharedBytes (block p.t) x 4,.write .weak y⟩) →
        ∀ l ∈ sharedBytes (block p.t) x 4, H.X.rf w l e) :
    Spilled H e (block u+q) (if a=q then 181248+16384*q else 132096) rows
      (derivative T D u turn a q) := by
  intro r hr covered j hj
  obtain ⟨p,⟨loc,time,row,col⟩,_⟩ := at_cell h even ht hq hr (c:=64*a+j) (by omega)
  have half : p.g = a := by have := p.split.2.1; omega
  obtain ⟨m,seen⟩ := present p
  obtain ⟨w,x,y,wr,eq,addr⟩ := p.spill_event (valid p) all seen
  have paid := feed p loc time half (by rwa [row]) w x y wr
  obtain ⟨batch,point⟩ := p.coordinates h even hq loc
  have pair := stored p
  dsimp only at pair
  rw [batch,point,row,col,time] at pair
  have item : bits y (16*(p.column%2)) 16 = derivative T D u turn a q r j :=
    eq.trans (Prod.mk.inj pair).2
  rw [← item]
  refine ⟨Nat.mod_lt _ (by decide),?_⟩
  intro b hb l
  have site := addr b hb
  rw [p.split.2.2.2,row,col,show (64*a+j)%64 = j by omega,half,
    show block p.t%2 = q by omega] at site
  have posEq : x+(2*(p.column%2)+b) =
      (if a=q then 181248+16384*q else 132096)+spot r j b := by
    split_ifs at site ⊢ <;> omega
  have idx : (sharedBytes (block p.t) x 4)[2*(p.column%2)+b]? = some l := by
    rw [sharedBytes_get (by omega),posEq,loc]
  refine ⟨w,2*(p.column%2)+b,paid _ (List.mem_of_getElem? idx),?_,?_⟩
  · have fp : H.X.fp w = sharedBytes (block p.t) x 4 := by rw [fp_own wr]; exact shared_map S _ _ _
    rw [fp]
    exact idx
  have wv : H.X.wv w = .num y := by rw [Exec.wv,acc?,wr]; rfl
  rw [wv]
  exact single _ _ hb

end Lachesis.Backward.Main.Compute
#print axioms Lachesis.Backward.Main.Compute.spills
