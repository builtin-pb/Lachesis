import Kernels.DeepSeekRouter.Capacity

/-! # The tickets give a permutation of precisely the live rows

Rank prefixes separate the CTAs. Tile prefixes separate experts. Equality of
the finite cardinalities then gives surjectivity, as for Llama4Routing's maps. -/

namespace Lachesis.Router.Cluster.Values
open Front

variable {k : KLaunch} (V : Values k)

def Live (i : Nat) : Prop := i < 8 * rows k ∧ V.expert i < 256

theorem separated {e f : Nat} (ht : 0 < tile k) (h : e < f) :
    stop k V.expert e ≤ first k V.expert f :=
  (V.stop_le ht).trans (Nat.mul_le_mul_right _ (V.up_mono h))

theorem expert_eq (ht : 0 < tile k) {e f p : Nat}
    (he : first k V.expert e ≤ p) (he' : p < stop k V.expert e)
    (hf : first k V.expert f ≤ p) (hf' : p < stop k V.expert f) : e = f := by
  rcases lt_trichotomy e f with h|h|h
  · exact (he'.not_ge ((V.separated ht h).trans hf)).elim
  · exact h
  · exact (hf'.not_ge ((V.separated ht h).trans he)).elim

theorem rank_before {i j : Nat} (hi : V.Live i)
    (same : V.expert i = V.expert j) (lt : i/256 < j/256) : V.place i < V.place j := by
  have earlier := V.rank_mono (e := V.expert i) lt
  rw [V.rank_succ] at earlier
  have := V.issued i hi.1 hi.2
  simp only [place,base,← same]
  omega

theorem inj (hn : rows k ≤ 256) (ht : 0 < tile k) (ticket : Tickets k V.expert V.ticket)
    {i j : Nat} (hi : V.Live i) (hj : V.Live j) (eq : V.place i = V.place j) : i = j := by
  have same := V.expert_eq ht (V.place_after i) (V.place_before hi.1 hn hi.2)
    (eq.symm ▸ V.place_after j) (eq.symm ▸ V.place_before hj.1 hn hj.2)
  have rank : i / 256 = j / 256 := by
    rcases lt_trichotomy (i/256) (j/256) with h|h|h
    · exact ((V.rank_before hi same h).ne eq).elim
    · exact h
    · exact ((V.rank_before hj same.symm h).ne eq.symm).elim
  have := hi.1
  exact ticket.different (i/256) (by omega) _ hi.2 (mem_bucket.mpr ⟨hi.1,rfl,rfl⟩)
    (mem_bucket.mpr ⟨hj.1,rank.symm,same.symm⟩)
    (by simp only [place,base,same,rank,Nat.add_right_inj] at eq; exact eq)

theorem onto (hn : rows k ≤ 256) (ht : 0 < tile k) (ticket : Tickets k V.expert V.ticket)
    {e p : Nat} (he : e < 256) (lo : first k V.expert e ≤ p) (hi : p < stop k V.expert e) :
    ∃ i, i < 8 * rows k ∧ V.expert i = e ∧ V.place i = p := by
  let A := (Finset.range (8 * rows k)).filter (fun i => V.expert i = e)
  let o := first k V.expert e
  have within {i} (h : i ∈ A) :
      V.Live i ∧ o ≤ V.place i ∧ V.place i < o + count k V.expert e := by
    simp only [A,Finset.mem_filter,Finset.mem_range] at h
    obtain ⟨hi₁,rfl⟩ := h
    exact ⟨⟨hi₁,he⟩,V.place_after i,V.place_before hi₁ hn he⟩
  have image : A.image (fun i => V.place i - o) = Finset.range (count k V.expert e) := by
    apply Finset.eq_of_subset_of_card_le
    · intro u hu
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hu
      rw [Finset.mem_range]
      have := within hi
      omega
    · rw [Finset.card_range,Finset.card_image_of_injOn]
      · rw [count_eq,Nat.count_eq_card_filter_range]
      · intro i hi j hj eq
        obtain ⟨hi,lo,_⟩ := within hi
        obtain ⟨hj,lo',_⟩ := within hj
        exact V.inj hn ht ticket hi hj (by dsimp only at eq; omega)
  have mem : p - o ∈ A.image (fun i => V.place i - o) := by
    rw [image,Finset.mem_range]
    unfold stop at hi
    unfold o
    omega
  obtain ⟨i,hm,eq⟩ := Finset.mem_image.mp mem
  have h := (within hm).2.1
  simp only [A,Finset.mem_filter,Finset.mem_range] at hm
  exact ⟨i,hm.1,hm.2,by unfold o at *; omega⟩

theorem inverse (hn : rows k ≤ 256) (ht : 0 < tile k) (ticket : Tickets k V.expert V.ticket) :
    ∃ back : Nat → Nat,
      (∀ i, V.Live i → back (V.place i) = i) ∧
      ∀ e < 256, ∀ p, first k V.expert e ≤ p → p < stop k V.expert e →
        back p < 8 * rows k ∧ V.expert (back p) = e ∧ V.place (back p) = p := by
  classical
  let back (p : Nat) := if h : ∃ i, V.Live i ∧ V.place i = p then h.choose else 0
  have rev (i : Nat) (h : V.Live i) : back (V.place i) = i := by
    have q : ∃ j, V.Live j ∧ V.place j = V.place i := ⟨i,h,rfl⟩
    rw [show back (V.place i) = q.choose from dite_eq_left q]
    exact V.inj hn ht ticket q.choose_spec.1 h q.choose_spec.2
  refine ⟨back,rev,?_⟩
  intro e he p lo hi
  obtain ⟨i,hi₁,eq,rfl⟩ := V.onto hn ht ticket he lo hi
  rw [rev i ⟨hi₁,eq.symm ▸ he⟩]
  exact ⟨hi₁,eq,rfl⟩

end Lachesis.Router.Cluster.Values
#print axioms Lachesis.Router.Cluster.Values.inverse
