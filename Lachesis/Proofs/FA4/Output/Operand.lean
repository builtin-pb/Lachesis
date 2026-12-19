import Proofs.FA4.Output.Input
import Proofs.FA4.Output.Shared

/-! # From launch bytes to an MMA operand -/

namespace Lachesis.FA4.Out

open Lachesis.Front Staging
open Lachesis.FA4.Matrix (kMajor tileBytes)

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)}
  {f : Profile ℓ runs} {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {e i : E} {z j r k q : Nat} {b : Batch ℓ} {m : Matrix.Part}
  {t : Thread ℓ} {v : Val} {o : AsyncOperand} (H : History d f G) (hv : TileShape ℓ d)

/-- A staged row of map elements, in the order used as A or B. -/
def inputWord (d : KDecoded) (b : Batch ℓ) (c r k : Nat) : Nat :=
  word16 ℓ d b.src.idx [k,inputRow b c+r,head ℓ (work ℓ c b.i),batch ℓ (work ℓ c b.i)]

namespace History

include H hv

/-- For a byte in a tile, the operand layout enters only through the
index of the same shared address in the read footprint. -/
theorem sample_byte {pos : Nat} (h : Consume f G t b m z i e)
    (reads : G.Reads e)
    (index : (G.fp e)[pos]? = (tileBytes t.1 (kMajor b.base j) false)[32*r+2*k+q]?)
    (hj : j < 8) (hr : r < 128) (hk : k < 16) (hq : q < 2) :
    ∃ w, G.Delivers w e pos 8
      (match (mapAt ℓ d b.src.idx).bind (elemAddr · [16*j+k,inputRow b t.1+r,
        head ℓ (work ℓ t.1 b.i),batch ℓ (work ℓ t.1 b.i)]) with
      | some a => initByte ℓ d (a+q)
      | none => 0) := by
  obtain ⟨u,hc,hu⟩ := H.matrix.of_cta t 448 (by decide)
  obtain ⟨s,⟨hc',hs,hw⟩,-⟩ := f.unique u
  have c := hc'.trans hc
  have lane : s.2.val/32 = 14 := hs.trans (by rw [hu])
  have ht : b.i < passes ℓ s.1 := by rw [c]; exact h.tile
  have hbox : j/4 < 2 := by omega
  have ho : Occurs ℓ s (f.wins s) (b.load (j/4)) (.load b.src (j/4)) :=
    occurs ht ⟨lane,hw,b.valid,hbox⟩
  obtain ⟨n,r₀,hg,hp,hrec⟩ := H.staging.at_point ho (H.reached (H.staging.required ⟨_,ho⟩))
  change LoadBox ℓ d s.1 b.src.idx (b.base+16384*(j/4)) b.full r₀ at hrec
  obtain ⟨src,dst,fill,x,y,rfl,perm,hsrc⟩ := hrec
  have hn := (List.getElem?_eq_some_iff.mp hg).1
  obtain ⟨sh,hm,hs⟩ := input_byte H.book.input.decode H.book.input.contract hv H.coordinates
    hj hr hk hq ho hg hp
  rw [← c]
  have fp : (G.fp e)[pos]? = some (shared s.1 sh) := by rw [index,← c]; exact hm
  refine supply H.matrix.events H.matrix.admitted H.valid H.stable hg fp hs
    (fun hr => input_read b.src.idx_mem hr hsrc) ?_ ?_
  · intro w j rd hj hw₀ initial dest
    have fill := fill_copy ht lane hw hbox ⟨n,_,hn,hp,hj⟩ (by simp [Exec.asyncOp,hj]) hw₀ initial perm
    exact H.stage_rf fill h dest (List.mem_of_getElem? fp) reads
  · intro w j hj hw₀ dest
    have fill₀ := fill_zero (d := d) ht lane hw hbox ⟨n,_,hn,hp,hj⟩ (by simp [Exec.asyncOp,hj]) hw₀ perm
    exact H.stage_rf fill₀ h dest (List.mem_of_getElem? fp) reads

/-- Reassemble a map element at its actual position in either operand. -/
theorem sample_half {pos : Nat} {ls : List Loc} (h : Consume f G t b m z i e)
    (he : G.ev e = .unit i ⟨ls,.read .weak (.feed o) v⟩)
    (index : ∀ q < 2, ls[2*pos+q]? = (tileBytes t.1 (kMajor b.base j) false)[32*r+2*k+q]?)
    (hj : j < 8) (hr : r < 128) (hk : k < 16) :
    v.part 16 pos = some (inputWord d b t.1 r (16*j+k)) := by
  have reads : G.Reads e := by simp [Exec.Reads,Exec.acc?,he,Lachesis.Op.reads]
  have get (q : Nat) (hq : q < 2) :=
    H.sample_byte hv h reads (pos := 2*pos+q) (by rw [Exec.fp,he]; exact index q hq) hj hr hk hq
  unfold inputWord word16
  exact assemble H.matrix.admitted H.valid he get fun a ha => by obtain ⟨_,_,hx⟩ := h.ev; simp [he,ha] at hx

/-- Each MMA operand byte has a reads-from witness, including at an
out-of-bounds coordinate. The source of the latter is the zero write. -/
theorem operand_byte (h : Consume f G t b m z i e)
    (he : G.ev e = .unit i ⟨tileBytes t.1 (kMajor b.base j) false,.read .weak (.feed o) v⟩)
    (hj : j < 8) (hr : r < 128) (hk : k < 16) (hq : q < 2) :
    ∃ w, G.Delivers w e (32*r+2*k+q) 8
      (match (mapAt ℓ d b.src.idx).bind (elemAddr · [16*j+k,inputRow b t.1+r,
        head ℓ (work ℓ t.1 b.i),batch ℓ (work ℓ t.1 b.i)]) with
      | some a => initByte ℓ d (a+q)
      | none => 0) := by
  apply H.sample_byte hv h (by simp [Exec.Reads,Exec.acc?,he,Lachesis.Op.reads]) _ hj hr hk hq
  rw [Exec.fp,he]

/-- A k-major operand's half at a row and reduction coordinate is exactly
the word of the input map, with no assumption on unused high bits. -/
theorem operand (h : Consume f G t b m z i e)
    (he : G.ev e = .unit i ⟨tileBytes t.1 (kMajor b.base j) false,.read .weak (.feed o) v⟩)
    (hj : j < 8) (hr : r < 128) (hk : k < 16) :
    v.part 16 (16*r+k) = some (inputWord d b t.1 r (16*j+k)) := by
  apply H.sample_half hv h he _ hj hr hk
  intro q _
  rw [show 2*(16*r+k) = 32*r+2*k by omega]

#print axioms sample_byte
#print axioms sample_half
#print axioms operand_byte
#print axioms operand

end History
end Lachesis.FA4.Out
