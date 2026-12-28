import Kernels.FA4SplitContext.CombineLoad
import Kernels.FA4SplitContext.CombineFilled
import Kernels.FA4SplitContext.CombineLive

/-! # Every copy in a script is supplied by the preceding launch -/

namespace Lachesis.FA4SplitContext.Combine
open Front Exec
open Dispatch (Location)
variable {S : Launches} {c : Call} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {i b n off : Nat} {src dst : List Location}
  {e w r : H.E} {l : Location} {v : Val}

variable (G : Supply H) (ht : t.1.val = 2) (live : FromPiece c p.ℓ src)
  (D : Filled H t i src dst v e r w)
include G ht live D

theorem Filled.words :
    ∃ x ∈ [Buffer.part,.logs], ∃ off n, (n = 4 ∨ n = 16) ∧ off+n ≤ c.bytes x ∧
      src = source c p.ℓ x off n ∧
      ∀ j < n/4, ∃ b w, Once f.ℓ H.X (1,b) (c.base x+off+4*j) 4 w := by
  obtain ⟨k,hk,_⟩ := H.started (by omega : 0 < t.1.val) D.issue (by simp)
  have C := H.contract
  cases live with
  | @log b s h d hb hi hh hd =>
    obtain ⟨x,_,z,_,log⟩ := G.posted ht k hk b hb s hi h hh d hd 0 (by decide)
    have bound := Call.logIndex_bound (C.query_lt hb hi) hh (hd.trans_le (C.count_bounds b).2)
    refine ⟨_,by simp,_,_,.inl rfl,bound,rfl,?_⟩
    intro j hj
    obtain rfl : j = 0 := by omega
    exact ⟨x,z,log⟩
  | @vector b s h d lane hb hi hh hd hl =>
    have bound : 4*c.vector (c.q b+s) h (4*lane) d+16 ≤ c.bytes .part := by
      simpa only [Nat.mod_eq_of_lt hl] using vector_span (t:=lane) (C.query_lt hb hi)
        hh (hd.trans_le (C.count_bounds b).2)
    refine ⟨_,by simp,_,_,.inr rfl,bound,rfl,?_⟩
    intro j hj
    obtain ⟨x,o,_,word,_⟩ := G.posted ht k hk b hb s hi h hh d hd (4*lane+j) (by omega)
    exact ⟨x,o,by convert word using 1; unfold Call.vector; omega⟩

theorem Filled.number : ∃ u, v = .num u := by
  obtain ⟨x,hx,off,n,size,bound,rfl,words⟩ := D.words G ht live
  obtain ⟨u,eq,_⟩ := G.loaded ht size hx bound D.issue D.read words
  exact ⟨u,eq⟩

theorem Filled.heap (hit : H.X.In r l) :
    ∃ x ∈ [Buffer.part,.logs], ∃ j < c.bytes x, AtByte f.ℓ (c.base x+j) l := by
  obtain ⟨x,hx,off,n,size,bound,rfl,words⟩ := D.words G ht live
  obtain ⟨j,hj,loc⟩ := (H.combine_bytes bound).2 r (fp_unit D.read) hit
  rw [Nat.add_assoc] at loc
  exact ⟨x,hx,off+j,by omega,loc⟩

theorem Filled.used (hit : H.X.In r l) :
    ((H.X.ctaOf r).1 = 2 ∧ ∃ z, H.X.rf z l r ∧ ¬H.X.IsInit z ∧ (H.X.ctaOf z).1 = 1) ∧
    ∀ b < c.batch, ∀ i < c.nq b, ∀ h < 16, ∀ s < c.splits, c.count b ≤ s →
      (∀ j < 512, ¬AtByte f.ℓ (c.base .part + 4*c.vector (c.q b+i) h 0 s + j) l) ∧
      (∀ j < 4, ¬AtByte f.ℓ (c.base .logs + 4*c.logIndex (c.q b+i) h s + j) l) := by
  obtain ⟨k,hk,_⟩ := H.started (by omega : 0 < t.1.val) D.issue (by simp)
  obtain ⟨x,hx,j,hj,loc⟩ := D.heap G ht live hit
  exact H.live_read ht live D.issue D.read hit (G.posted ht k hk) (G.store x hx j hj l loc)

end Lachesis.FA4SplitContext.Combine
