import Kernels.SpeculativeTree.Spec

/-! Properties of a walk with arbitrary coins. No numerical error bound
is needed to locate a zero-weight emission in the output. -/

namespace Lachesis.SpeculativeTree

variable {t : Tree} {single acc : Nat} {u : Coins} {d p i a : Nat} {cs : List Nat}

theorem tryChildren_accept (h : (tryChildren t single acc u p a cs).2 = some i) :
    i ∈ cs ∧ below 0 (t.prob p (t.token i)) = true := by
  induction cs generalizing a with
  | nil => simp [tryChildren] at h
  | cons j js ih =>
    rw [tryChildren] at h
    dsimp only at h
    split at h
    · rename_i e
      obtain rfl : j = i := Option.some.inj h
      exact ⟨List.mem_cons_self, (Bool.and_eq_true_iff.mp e).1⟩
    · obtain ⟨hm, hq⟩ := ih h
      exact ⟨List.mem_cons_of_mem j hm, hq⟩

theorem tryChildren_none (h : (tryChildren t single acc u p a cs).2 = none) :
    (tryChildren t single acc u p a cs).1 = cs.map t.token := by
  induction cs generalizing a with
  | nil => simp [tryChildren]
  | cons j js ih =>
    rw [tryChildren] at h ⊢
    dsimp only at h ⊢
    split at h
    · contradiction
    · rename_i e
      rw [ite_eq_right e, List.map_cons]
      exact congrArg (List.cons _) (ih h)

variable {n v : Nat} {rank : Nat → Nat}

theorem walk_stop
    (hr : ∀ p < n, ∀ i ∈ t.children p, 0 < i ∧ i < n ∧ rank p < rank i ∧ t.token i < v)
    (hp : p < n) :
    (walk t single acc u d p).stop < n ∧ rank p ≤ rank (walk t single acc u d p).stop := by
  induction d generalizing p with
  | zero => exact ⟨hp, le_rfl⟩
  | succ d ih =>
    rw [walk]
    cases e : tryChildren t single acc u p 0 (t.children p) with
    | mk zs c =>
      cases c with
      | none => exact ⟨hp, le_rfl⟩
      | some i =>
        have hemi := (tryChildren_accept (congrArg Prod.snd e)).1
        obtain ⟨_, hi, hpi, _⟩ := hr p hp i hemi
        exact ⟨(ih hi).1, hpi.le.trans (ih hi).2⟩

theorem walk_last :
    let w := walk t single acc u d p
    (p :: w.accepted)[w.accepted.length]? = some w.stop := by
  induction d generalizing p with
  | zero => rfl
  | succ d ih =>
    rw [walk]
    cases tryChildren t single acc u p 0 (t.children p) with
    | mk zs c =>
      cases c with
      | none => rfl
      | some i => simpa only [List.length_cons, List.getElem?_cons_succ] using ih (p := i)

theorem walk_edge (ht : t.Valid n v) (hp : p < n) {j q : Nat}
    (h : (p :: (walk t single acc u d p).accepted)[j]? = some q)
    (hc : (walk t single acc u d p).accepted[j]? = some i) :
    q < n ∧ t.token i < v ∧ below 0 (t.prob q (t.token i)) = true := by
  obtain ⟨rank, hr⟩ := ht.acyclic
  induction d generalizing p j with
  | zero => simp [walk] at hc
  | succ d ih =>
    rw [walk] at h hc
    cases e : tryChildren t single acc u p 0 (t.children p) with
    | mk zs c =>
      rw [e] at h hc
      cases c with
      | none => simp at hc
      | some k =>
        obtain ⟨hk, hpos⟩ := tryChildren_accept (congrArg Prod.snd e)
        obtain ⟨_, hkn, _, hkv⟩ := hr p hp k hk
        cases j with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at h hc
          subst q i
          exact ⟨hp, hkv, hpos⟩
        | succ j =>
          simp only [List.getElem?_cons_succ] at h hc
          exact ih hkn h hc

end Lachesis.SpeculativeTree
