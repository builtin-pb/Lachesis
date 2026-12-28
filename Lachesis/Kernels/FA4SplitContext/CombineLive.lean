import Kernels.FA4SplitContext.CombineTransfers
import Kernels.FA4SplitContext.CombineRows

/-! # Decoded transfers and the spare-slot clause of Accesses -/

namespace Lachesis.FA4SplitContext
open Front Flow Exec

namespace Combine

/-- Classify from the actual source list. A lane's copy spans one
logarithm or four components at its column within the output row. -/
inductive FromPiece (c : Call) (k : KLaunch) : List (Option Nat × Loc) → Prop where
  | log {b i h s} (hb : b < c.batch) (hi : i < c.nq b) (hh : h < 16) (hs : s < c.count b) :
      FromPiece c k (source c k .logs (4*c.logIndex (c.q b+i) h s) 4)
  | vector {b i h s lane} (hb : b < c.batch) (hi : i < c.nq b) (hh : h < 16) (hs : s < c.count b)
      (hl : lane < 32) :
      FromPiece c k (source c k .part (4*c.vector (c.q b+i) h (4*lane) s) 16)

end Combine

namespace Host

theorem disjoint {c : Call} {p f a : Launched} (H : Host c p f a) {x y : Buffer} {u v : Nat}
    {l : Option Nat × Loc} (ne : x ≠ y) (hu : u < c.bytes x) (hv : v < c.bytes y)
    (at_ : AtByte f.ℓ (c.base x+u) l) :
    ¬AtByte f.ℓ (c.base y+v) l := by
  intro other
  have eq := at_.address other
  have sep := H.separate x y ne
  unfold Apart at sep
  omega

end Host

namespace History
open Combine Prepare

variable {c : Call} {S : Launches} {p f a : Launched} (H : History c S p f a)
  {t : S.Thread} {b : Nat} {l : Option Nat × Loc} {ls : List (Option Nat × Loc)}
  {i y : H.E} {q : S.Thread × Nat} {k : Nat} {v : Val}

include H in
theorem live_copies (ht : t.1.val = 2) (hb : b < c.batch) (lo : 2*c.q b ≤ t.2.1.val)
    (hi : t.2.1.val < 2*c.q (b+1)) (R : Replies) :
    ∀ x ∈ R.suffix c p.ℓ t b (c.count b) (8*(t.2.1.val-2*c.q b)),
      Permitted (fun xs _ => FromPiece c p.ℓ xs) x := by
  obtain ⟨d,cap⟩ := H.contract.count_bounds b
  have lane := (H.combine_thread ht).1
  refine perm_suffix R d (cap.trans H.contract.splits_bounds.2) ?_ ?_
  · intro h
    obtain ⟨hh,hr,_⟩ := Combine.decode H.contract hb lo hi (w:=t.2.2.val%8) (by omega)
    exact .log hb hr hh h
  intro u s h
  obtain ⟨hh,hr,_⟩ := Combine.decode H.contract hb lo hi (w:=t.2.2.val/32) (by omega)
  exact .vector hb hr hh h (by omega)

theorem live_read (ht : t.1.val = 2) (live : FromPiece c p.ℓ ls)
    (issue : H.X.ev i = .own t q k (.issue .cpAsync))
    (rd : H.X.ev y = .unit i ⟨ls,.read .weak (.feed .src) v⟩) (atY : H.X.In y l)
    (published : ∀ b < c.batch, ∀ i < c.nq b, ∀ h < 16, ∀ s < c.count b, ∀ e < 128,
      ∃ x o z, Once f.ℓ H.X (1,x) (c.base .part + 4*c.vector (c.q b+i) h e s) 4 o ∧
        Once f.ℓ H.X (1,x) (c.base .logs + 4*c.logIndex (c.q b+i) h s) 4 z)
    (store : ∀ z, H.X.Writes z → ¬H.X.IsInit z → H.X.In z l → H.X.IsThread z) :
    ((H.X.ctaOf y).1 = 2 ∧ ∃ z, H.X.rf z l y ∧ ¬H.X.IsInit z ∧ (H.X.ctaOf z).1 = 1) ∧
    ∀ b < c.batch, ∀ i < c.nq b, ∀ h < 16, ∀ s < c.splits, c.count b ≤ s →
      (∀ j < 512, ¬AtByte f.ℓ (c.base .part + 4*c.vector (c.q b+i) h 0 s + j) l) ∧
      (∀ j < 4, ¬AtByte f.ℓ (c.base .logs + 4*c.logIndex (c.q b+i) h s + j) l) := by
  have C := H.contract
  cases live with
  | @log b r h s hb hr hh hs =>
    obtain ⟨x,_,z,_,log⟩ := published b hb r hr h hh s hs 0 (by decide)
    have bound := Call.logIndex_bound (C.query_lt hb hr) hh (hs.trans_le (C.count_bounds b).2)
    have all := H.partial_byte (.inl rfl) bound issue rd ht atY
      (by intro j hj; rw [show j = 0 by omega]; exact ⟨x,z,log⟩) store
    obtain ⟨⟨j,hj,at_⟩,rf⟩ := all
    refine ⟨rf,?_⟩
    intro b' hb' r' hr' h' hh' s' hs' unused
    refine ⟨?_,fun _ hj' => C.log_unused (count:=c.count) hb hr hh hj hs at_ hb' hr' hh' hj' unused⟩
    intro j' hj'
    have room := Call.vector_bound (C.query_lt hb' hr') hh' (show 127 < 128 by decide) hs'
    rw [Nat.add_assoc] at at_ ⊢
    exact C.disjoint (by decide) (by omega) (by unfold Call.vector at room ⊢; omega) at_
  | @vector b r h s lane hb hr hh hs hl =>
    have bound : 4*c.vector (c.q b+r) h (4*lane) s+16 ≤ c.bytes .part := by
      simpa only [Nat.mod_eq_of_lt hl] using vector_span (t:=lane) (C.query_lt hb hr)
        hh (hs.trans_le (C.count_bounds b).2)
    have all := H.partial_byte (.inr rfl) bound issue rd ht atY (by
      intro j hj
      obtain ⟨x,o,_,w,_⟩ := published b hb r hr h hh s hs (4*lane+j) (by omega)
      exact ⟨x,o,by convert w using 1; unfold Call.vector; omega⟩) store
    obtain ⟨⟨j,hj,at_⟩,rf⟩ := all
    refine ⟨rf,?_⟩
    intro b' hb' r' hr' h' hh' s' hs' unused
    constructor
    · have hit : AtByte f.ℓ (c.base .part + 4*c.vector (c.q b+r) h 0 s + (16*lane+j)) l := by
        convert at_ using 1
        unfold Call.vector
        omega
      exact fun _ hj' => C.part_unused (count:=c.count) hb hr hh (by omega) hs hit hb' hr' hh' hj' unused
    intro j' hj'
    have room := Call.logIndex_bound (C.query_lt hb' hr') hh' hs'
    rw [Nat.add_assoc] at at_ ⊢
    exact C.disjoint (by decide) (by omega) (by omega) at_

end History
end Lachesis.FA4SplitContext
