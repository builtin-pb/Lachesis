import Kernels.FA4SplitContext.CombineSupply

/-! # The exact words seen by a combine copy

A source returns a single number. Its four-byte slices are the
publications of the previous launch at the corresponding element.
-/

namespace Lachesis.FA4SplitContext.Combine
open Front Exec
variable {S : Launches} {c : Call} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {x : Buffer} {k off n b h s i : Nat} {e y : H.E} {v : Val}
  {q : S.Thread × Nat}

theorem source_bound
    (bound : off+n ≤ c.bytes x) {u}
    (rd : H.X.ev y = .unit e ⟨source c p.ℓ x off n,.read .weak (.feed .src) (.num u)⟩) :
    u < 2^(8*n) := by
  have fp : H.X.fp y = (arrayBytes c p.ℓ x off n).map (none,·) := by
    rw [fp_unit rd]
    exact H.heap_names (i:=2) (by simp [H.launches]) (fun _ => bytesAt.heap (H.bytes x bound))
  have bits : ∀ l ∈ (arrayBytes c p.ℓ x off n).map (none,·), (H.X.space l).bits = 8 := by
    intro l hl
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hl
    rw [H.graph.space]; rfl
  have read : H.X.Reads y := by rw [Reads,acc?,rd]; rfl
  have val : H.X.rv y = .num u := by rw [rv,acc?,rd]; rfl
  rcases H.ok.wf.rv_wf _ read with ⟨obj,_⟩|⟨⟨_,eq,fit⟩,_⟩
  · rw [val] at obj; cases obj
  cases val.symm.trans eq
  rw [fp,width_sum bits] at fit
  simpa only [arrayBytes,List.length_map,List.length_range] using fit

theorem Supply.loaded (G : Supply H) (ht : t.1.val = 2)
    (size : n = 4 ∨ n = 16) (hx : x ∈ [Buffer.part,.logs]) (bound : off+n ≤ c.bytes x)
    (issue : H.X.ev e = .own t q k (.issue .cpAsync))
    (rd : H.X.ev y = .unit e ⟨source c p.ℓ x off n,.read .weak (.feed .src) v⟩)
    (pub : ∀ j < n/4, ∃ b w, Once f.ℓ H.X (1,b) (c.base x+off+4*j) 4 w) :
    ∃ u, v = .num u ∧ u < 2^(8*n) ∧
      ∀ j < n/4, u.field (4*j) 4 = word H (c.base x+off+4*j) := by
  obtain ⟨u,rfl,yes⟩ := H.combine_value (w:=fun j => word H (c.base x+off+4*j))
    size bound issue rd ht (by
      intro j hj
      obtain ⟨b,w,one⟩ := pub j hj
      exact ⟨b,(word_eq one).symm ▸ one⟩) (G.confined hx bound rd)
  exact ⟨u,rfl,source_bound bound rd,yes⟩

theorem Supply.log (G : Supply H) (ht : t.1.val = 2) (hb : b < c.batch)
    (hi : i < c.nq b) (hh : h < 16) (hs : s < c.count b)
    (issue : H.X.ev e = .own t q k (.issue .cpAsync))
    (rd : H.X.ev y = .unit e ⟨source c p.ℓ .logs (4*c.logIndex (c.q b+i) h s) 4,
      .read .weak (.feed .src) v⟩) :
    v = .num (word H (c.base .logs + 4*c.logIndex (c.q b+i) h s) % 2^32) := by
  obtain ⟨a,ha,_⟩ := H.started (by omega : 0 < t.1.val) issue (by simp)
  obtain ⟨z,_,w,_,one⟩ := G.posted ht a ha b hb i hi h hh s hs 0 (by decide)
  have bound := Call.logIndex_bound (H.contract.query_lt hb hi) hh (hs.trans_le (H.contract.count_bounds b).2)
  obtain ⟨u,rfl,fit,yes⟩ := G.loaded ht (.inl rfl) (by simp) bound issue rd (by
    intro j hj
    obtain rfl : j = 0 := by omega
    exact ⟨z,w,one⟩)
  have eq := yes 0 (by decide)
  rw [show 4*0=0 by rfl,Nat.add_zero] at eq
  rw [← eq]
  unfold Nat.field
  congr 1
  omega

def halves (u : Nat → Nat) (j : Nat) := u j + 2^32*u (j+1)

theorem Supply.vector (G : Supply H) (ht : t.1.val = 2) (hb : b < c.batch)
    (hi : i < c.nq b) (hh : h < 16) (hs : s < c.count b)
    (issue : H.X.ev e = .own t q k (.issue .cpAsync))
    (rd : H.X.ev y = .unit e ⟨vector_source c p.ℓ (c.q b+i) h t.2.2.val s,
      .read .weak (.feed .src) v⟩) :
    let w := fun j => word H (c.base .part + 4*c.vector (c.q b+i) h (4*(t.2.2.val%32)) s + 4*j)
    ∃ u, v = .num u ∧ u < 2^128 ∧
      (∀ j < 4, u.field (4*j) 4 = w j) ∧ u.field 0 8 = halves w 0 ∧ u.field 8 8 = halves w 2 := by
  obtain ⟨a,ha,_⟩ := H.started (by omega : 0 < t.1.val) issue (by simp)
  have bound := vector_span (t:=t.2.2.val) (H.contract.query_lt hb hi) hh
    (hs.trans_le (H.contract.count_bounds b).2)
  obtain ⟨u,rfl,fit,yes⟩ := G.loaded ht (.inr rfl) (by simp) bound issue rd (by
    intro j hj
    obtain ⟨z,w,_,one,_⟩ := G.posted ht a ha b hb i hi h hh s hs (4*(t.2.2.val%32)+j) (by omega)
    exact ⟨z,w,by convert one using 1; unfold Call.vector; omega⟩)
  refine ⟨u,rfl,fit,yes,?_,?_⟩
  · rw [halves,←yes 0 (by decide),←yes (0+1) (by decide)]
    unfold Nat.field
    omega
  · rw [halves,←yes 2 (by decide),←yes (2+1) (by decide)]
    unfold Nat.field
    omega

end Lachesis.FA4SplitContext.Combine
