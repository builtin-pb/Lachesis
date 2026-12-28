import Kernels.SpeculativeTree.Walk

/-! # Indices used by an arbitrary walk

A path is simple by acyclicity. A repeated rejected label copies the
same input word every time. -/

namespace Lachesis.SpeculativeTree
variable {t : Tree} {u : Coins} {single acc n v p d : Nat}

theorem tryChildren_mem {a z : Nat} {cs : List Nat}
    (h : z ∈ (tryChildren t single acc u p a cs).1) : z ∈ cs.map t.token := by
  induction cs generalizing a with
  | nil => simp [tryChildren] at h
  | cons i is ih =>
    rw [tryChildren] at h
    dsimp only at h
    split at h
    · contradiction
    · simp only [List.map_cons,List.mem_cons] at h ⊢
      exact h.imp_right ih

structure PathFacts (p n v d : Nat) (w : Walk) : Prop where
  cap : w.accepted.length ≤ d
  stop : w.stop < n
  inside : ∀ i ∈ w.accepted, i < n
  simple : (p :: w.accepted).Nodup
  marks : ∀ q z, (q,z) ∈ w.rejected → q < n ∧ z < v ∧
    (q = w.stop → w.accepted.length < d)

theorem pathFacts (ht : t.Valid n v) (hp : p < n) :
    PathFacts p n v d (walk t single acc u d p) := by
  obtain ⟨rank,hr⟩ := ht.acyclic
  suffices ∀ d p, p < n →
      let w := walk t single acc u d p
      PathFacts p n v d w ∧ (∀ i ∈ w.accepted, rank p < rank i) ∧ rank p ≤ rank w.stop from
    (this d p hp).1
  intro d
  induction d with
  | zero => exact fun p hp => ⟨⟨le_rfl,hp,by simp [walk],by simp [walk],by simp [walk]⟩,by simp [walk],le_rfl⟩
  | succ d ih =>
    intro p hp
    rw [walk]
    generalize he : tryChildren t single acc u p 0 (t.children p) = pair
    obtain ⟨zs,c⟩ := pair
    have mark (q z) (hm : (q,z) ∈ zs.map (p,·)) : q = p ∧ z < v := by
      obtain ⟨a,ha,h⟩ := List.mem_map.mp hm
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      have hc : a ∈ (tryChildren t single acc u p 0 (t.children p)).1 := by rw [he]; exact ha
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp (tryChildren_mem hc)
      exact ⟨rfl,(hr _ hp _ hj).2.2.2⟩
    cases c with
    | none =>
      refine ⟨⟨Nat.zero_le _,hp,by simp,by simp,?_⟩,by simp,le_rfl⟩
      intro q z hm
      obtain ⟨rfl,hz⟩ := mark q z hm
      exact ⟨hp,hz,fun _ => Nat.succ_pos _⟩
    | some i =>
      have hi := (tryChildren_accept (congrArg Prod.snd he)).1
      obtain ⟨_,hin,hlt,_⟩ := hr p hp i hi
      obtain ⟨f,greater,last⟩ := ih i hin
      let w := walk t single acc u d i
      have lt : rank p < rank w.stop := hlt.trans_le last
      have inc : ∀ j ∈ i :: w.accepted, rank p < rank j := by
        intro j hj
        rcases List.mem_cons.mp hj with rfl|hj
        · exact hlt
        · exact hlt.trans (greater j hj)
      refine ⟨⟨Nat.succ_le_succ f.cap,f.stop,?_,
        List.nodup_cons.mpr ⟨fun h => (lt_irrefl _ (inc p h)),f.simple⟩,?_⟩,inc,lt.le⟩
      · intro j hj
        rcases List.mem_cons.mp hj with rfl|hj
        · exact hin
        · exact f.inside j hj
      · intro q z hm
        rcases List.mem_append.mp hm with hm|hm
        · obtain ⟨rfl,hz⟩ := mark q z hm
          exact ⟨hp,hz,fun e => (lt.ne (congrArg rank e)).elim⟩
        · obtain ⟨hq,hz,hl⟩ := f.marks _ _ hm
          exact ⟨hq,hz,fun e => Nat.succ_lt_succ (hl e)⟩

end Lachesis.SpeculativeTree
