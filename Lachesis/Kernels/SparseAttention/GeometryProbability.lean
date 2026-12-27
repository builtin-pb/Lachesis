import Kernels.SparseAttention.GeometryPacked
import Kernels.SparseAttention.GeometryWrites
import Kernels.SparseAttention.GeometryDot
import Proofs.Kit.Param

/-! # The A operand of PV
A lane stores the two rounded 16-bit probabilities of a pair together.
Positions 0–31 and 32–63 come from different lanes. -/

namespace Lachesis.SparseAttention.Layout
open Front

theorem word16_at {v i x : Nat} (hx : x < 2^16)
    (bytes : ∀ y < 2, (Val.num v).part 8 (2*i+y) = (Val.num x).part 8 y) :
    bits v (16*i) 16 = x := by
  have h := mod_of_bytes (v / 256 ^ (2*i)) x 2 (by
    intro y hy
    rw [Nat.div_div_eq_div_mul,← pow_add]
    exact Option.some.inj (by rw [←part_eight,←part_eight]; exact bytes y hy))
  rw [Nat.mod_eq_of_lt (show x < 256^2 from hx), show 256^(2*i) = 2^(16*i) by
    rw [show 256 = 2^8 from rfl,←pow_mul,show 8*(2*i) = 16*i by omega]] at h
  exact h

variable {k : KLaunch} {d : KDecoded} {E : Type} {X : Exec (ids (Thread k) Nat Nat Loc) E}
    {rd u : E} {v : Val} {c i h l e b : Nat} {q : Nat → Nat}

/-- Two neighboring positions share the writer. -/
def Published (X : Exec (ids (Thread k) Nat Nat Loc) E) (rd : E) (c h l : Nat)
    (q : Nat → Nat) : Prop :=
  let e := l%32
  ∃ t : Thread k, ∃ n wr, t.1 = c ∧ t.2.val%64 = h ∧ wp t/2 = l/32 ∧
    X.ev wr = .own t (t,n) 0
      (.acc ⟨smBytesAt t.1 (Soft.prob t (e/8)+(e%8/2)*4) 4,.write .weak (q (e/2)%2^32)⟩) ∧
    X.Cause wr rd ∧ ∀ y, X.Writes y → ¬X.IsInit y → X.Overlap y wr → y ≠ wr → ¬X.SameUnit rd y →
      X.Cause y wr ∨ X.Cause rd y

theorem Published.byte {z y : Nat} (pub : Published X rd c h (16*i+z) q)
    (ha : X.Admitted) (read : X.ev rd = .unit u ⟨probs c i,.read .weak (.feed .src) v⟩)
    (hh : h < 64) (hz : z < 16) (hy : y < 2) :
    let a := sm c (p h (16*i+z) y)
    ∃ wr j N, X.rf wr a rd ∧ X.wv wr = .num N ∧ (X.fp wr)[j]? = some a ∧
      (Val.num N).part 8 j = (Val.num (Soft.rounded q ((16*i+z)%32))).part 8 y := by
  obtain ⟨t,n,wr,rfl,rfl,bank,write,causal,last⟩ := pub
  have pos := Soft.prob_byte t (e := (16*i+z)%32) (by omega) hy
  rw [bank,Nat.div_add_mod] at pos
  have hr : X.Reads rd := by rw [Exec.Reads,Exec.acc?,read]; rfl
  have hw : X.Writes wr := by rw [Exec.Writes,Exec.acc?,write]; rfl
  have hn : ¬X.IsInit rd := by rintro ⟨_,_,eq⟩; rw [read] at eq; cases eq
  have hi : ¬X.IsInit wr := by rintro ⟨_,_,eq⟩; rw [write] at eq; cases eq
  have ne : wr ≠ rd := by rintro rfl; rw [write] at read; cases read
  let a := sm t.1 (p (t.2.val%64) (16*i+z) y)
  have inW : X.In wr a := by rw [Exec.In,Exec.fp,write]; exact List.mem_of_getElem? pos
  have inR : X.In rd a := by
    rw [Exec.In,Exec.fp,read]
    exact List.mem_of_getElem? (rows16_at (f := fun h z => p h (16*i+z)) hh hz hy)
  obtain ⟨x,edge⟩ := ha.wf.rf_total _ _ hr inR
  have eq := unit_source ha read edge hn hw inW hi ne causal
    (fun y wy iy ny ey => last y wy ny ⟨_,iy,inW⟩ ey)
  rw [eq] at edge
  refine ⟨wr,_,_,edge,?_,?_,Soft.prob_part q _ hy⟩
  · rw [Exec.wv,Exec.acc?,write]; rfl
  · rw [Exec.fp,write]; exact pos

theorem probabilities {q : Nat → Nat → Nat → Nat}
    (ha : X.Admitted) (space : X.space = d.V.spaceOf)
    (read : X.ev rd = .unit u ⟨probs c i,.read .weak (.feed .src) v⟩)
    (src : ∀ h < 64, ∀ z < 16, Published X rd c h (16*i+z) (q ((16*i+z)/32) h)) :
    ∃ V, v = .num V ∧ ∀ h < 64, ∀ z < 16,
      bits V (16*(16*h+z)) 16 = Soft.rounded (q ((16*i+z)/32) h) ((16*i+z)%32) := by
  obtain ⟨V,hV,sl⟩ := packed ha.wf read (by
    intro a hit
    simp only [probs,rows16,List.mem_flatMap,List.mem_map,List.mem_range] at hit
    obtain ⟨h,hh,z,hz,y,hy,rfl⟩ := hit
    obtain ⟨wr,_,N,edge,val,_⟩ := (src h hh z hz).byte ha read hh hz hy
    exact ⟨wr,N,edge,val⟩)
  refine ⟨V,hV,fun h hh z hz => word16_at (Nat.mod_lt _ (by decide)) fun y hy => ?_⟩
  obtain ⟨wr,j,N,edge,val,pos,eq⟩ := (src h hh z hz).byte ha read hh hz hy
  have s := sl _ _ _ _ _ edge val (rows16_at (f := fun h z => p h (16*i+z)) hh hz hy) pos
  rw [space] at s
  exact s.trans eq

end Lachesis.SparseAttention.Layout
