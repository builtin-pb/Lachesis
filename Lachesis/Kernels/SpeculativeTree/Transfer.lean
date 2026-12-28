import Kernels.SpeculativeTree.Store

/-! # Data flow between grids

The consumer follows a complete producer. All writes in other calls
are on one side of this pair. In this call, identical repeated writes
are ordered by the producing thread. -/
namespace Lachesis.SpeculativeTree.History
open Front Exec
variable {S : Launches} {n : Nat} {calls : Nat → Batch}
  {H : History S programs n calls} {t u d : S.Thread} {a : Tensor}
  {i j m z : Nat} {v : Val} {e f w : H.E}

theorem Stored.earlier_call (h : H.Stored f d j a i z)
    (prior : t.1.val/3 < d.1.val/3) (own : H.X.thOf e = some t) :
    H.X.Cause e f := by
  unfold Stored at h
  exact H.grid_cause (by omega) own h (by omega)
    (by simp [Exec.Plain,tcgen05,issueOf,h]) (proxy_own h)

theorem transfer {q k}
    (he : H.X.ev e = .own t q k (.acc ⟨arrayBytes (S:=S) S.launches[t.1].ℓ
      (calls (t.1.val/3)) t a (a.width*i) m,.read .weak .ret v⟩))
    (hi : i < (calls (t.1.val/3)).length a) (hp : 0 < m) (hm : m ≤ a.width)
    (hz : z < 256^m) (prev : u.1.val < t.1.val) (same : t.1.val/3 = u.1.val/3)
    (hw : H.LastStore u a i z w)
    (all : ∀ y, H.X.Writes y → ¬H.X.IsInit y → H.X.Overlap e y →
      ∃ (d : S.Thread) (l b : Nat), H.Stored y d l a i b ∧
        (t.1.val/3 = d.1.val/3 → d = u ∧ b = z)) : v = .num z := by
  obtain ⟨⟨j,put⟩,last⟩ := hw
  have i' : i < (calls (u.1.val/3)).length a := by rwa [← same]
  have past := past_array (H:=H) (by omega) he
    (Nat.mul_lt_mul_of_pos_left hi (hp.trans_le hm)) hp
  have cause := H.grid_cause prev put.thread he (fun _ => past)
    (by simp [Exec.Plain,tcgen05,issueOf,he]) (proxy_own he)
  apply H.load_store he put hi i' hm hz (.inl same) cause
  intro y hy ni ne ov
  obtain ⟨d,l,b,write,hit⟩ := all y hy ni ov
  rcases Nat.lt_trichotomy (t.1.val/3) (d.1.val/3) with lt|eq|lt
  · exact .inr (write.earlier_call lt (by simp [thOf,he]))
  · obtain ⟨rfl,rfl⟩ := hit eq
    exact .inl (last _ _ write ne)
  · exact .inl (put.earlier_call (lt.trans_eq same) write.thread)

variable (H) in
theorem overlap_word {q k op}
    (he : H.X.ev e = .own t q k (.acc ⟨arrayBytes (S:=S) S.launches[t.1].ℓ
      (calls (t.1.val/3)) t a (a.width*i) m,op⟩))
    (hi : i < (calls (t.1.val/3)).length a) (hm : m ≤ a.width)
    (hw : H.X.Writes f) (ni : ¬H.X.IsInit f) (ov : H.X.Overlap e f) :
    ∃ (d : S.Thread) (q' : S.Thread × Nat) (k' : Nat) (op' : Op Empty .thread),
      CanWrite d.1.val a ∧ i < (calls (d.1.val/3)).length a ∧
      (t.1.val/3 = d.1.val/3 ∨ a ∈ [Tensor.metadata,.sums,.valid]) ∧
      H.X.ev f = .own d q' k' (.acc ⟨arrayBytes (S:=S) S.launches[d.1].ℓ
        (calls (d.1.val/3)) d a (a.width*i) a.width,op'⟩) := by
  have bound : a.width*i+m ≤ (calls (t.1.val/3)).bytes a := by
    apply (Nat.add_le_add_left hm _).trans
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ hi
  obtain ⟨d,q',k',op',j,c,hj,l,r,s,hf⟩ := H.writer_overlapping he bound hw ni ov
  have ij : i = j := by
    rcases Nat.lt_trichotomy i j with lt|eq|lt
    · have h := Nat.mul_le_mul_left a.width lt
      rw [Nat.mul_succ] at h
      omega
    · exact eq
    · have h := Nat.mul_le_mul_left a.width lt
      rw [Nat.mul_succ] at h
      omega
  subst j
  exact ⟨d,q',k',op',c,hj,s,hf⟩
end Lachesis.SpeculativeTree.History
#print axioms Lachesis.SpeculativeTree.History.transfer
