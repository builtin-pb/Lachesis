import Kernels.GemmListener.Ring.Loose

/-!
# The chain of updates that a read has behind it

`Loose.count_chain` finds the arrivals behind a read on the word's own chain, so where one is morally strong with the read it is observed (`Chain.obs`). Here also what each phase of a word of count 1 needs: an arrival, and the payment of its bytes.
-/

namespace Lachesis.GemmListener.Ring

open Exec

variable {I : Ids} [I.One] {E : Type} {G : Exec I E} {a b r z : E} {c : Nat}

theorem Chain.obs (hc : Chain G a r) (hm : G.MorallyStrong a r) : G.Obs a r := .inr ⟨hc, hm⟩

namespace Loose

/-- The arrivals before a read, when each signals once: as many as the phases it has seen need. -/
theorem came_chain (L : Loose G z c) (h : G.Admitted) (finite : Set.Finite {e | ¬G.IsInit e}) (hr : Plan.Reading G z r)
    (one : ∀ {a}, MbUpdate G z a → arrivals G a ≠ 0 → arrivals G a = 1) :
    ∃ S : Finset E, (∀ a ∈ S, MbUpdate G z a ∧ arrivals G a ≠ 0 ∧ G.Before a r ∧ (G.obj r → Chain G a r)) ∧
      (G.rv r).phase * c ≤ S.card := by
  classical
  obtain ⟨S, hS, hle⟩ := L.count_chain h finite hr
  refine ⟨S.filter (arrivals G · ≠ 0), fun a ha => ?_, hle.trans ?_⟩
  · obtain ⟨ha, hn⟩ := Finset.mem_filter.mp ha
    exact ⟨(hS a ha).1, hn, (hS a ha).2⟩
  · rw [← Finset.sum_filter_ne_zero, Finset.card_eq_sum_ones]
    refine (Finset.sum_congr rfl fun a ha => ?_).le
    obtain ⟨ha, hn⟩ := Finset.mem_filter.mp ha
    exact one (hS a ha).1 hn

/-- A phase of count 1 whose arrival brings 16 bytes to wait for ends only when they are paid: there are as many payments behind a read as phases it has seen. An undefined payment changes nothing and is counted, which only helps. -/
theorem paid (L : Loose G z 1) (h : G.Admitted) (finite : Set.Finite {e | ¬G.IsInit e}) (hr : Plan.Reading G z r)
    (upd : ∀ a, MbUpdate G z a → G.upd? a = some (.mb 1 16) ∨ G.upd? a = some (.mb 0 (-16))) :
    ∃ S : Finset E, (∀ a ∈ S, MbUpdate G z a ∧ G.upd? a = some (.mb 0 (-16)) ∧ G.Before a r ∧ (G.obj r → Chain G a r)) ∧
      (G.rv r).phase ≤ S.card := by
  classical
  let pay (S : Finset E) := S.filter (G.upd? · = some (.mb 0 (-16)))
  obtain ⟨s, S, hs, hQ, hS⟩ := L.along h finite
    (Q := fun s S => s.pending ≤ 1 ∧ s.tx ≤ 16 * (1 - s.pending) ∧ 16 * (s.phase + 1 - s.pending : Int) ≤ s.tx + 16 * (pay S).card)
    (by simp [pay]) (fun {a S s t} ha hn hc hs ht hQ => by
      obtain ⟨n, x, hu, hv⟩ := ha.2.2.2.2
      rw [ht, hs] at hv
      simp only [Upd.eval, Upd.mbStep] at hv
      have hcard : (pay (insert a S)).card = (pay S).card + if G.upd? a = some (.mb 0 (-16)) then 1 else 0 := by
        simp only [pay, Finset.filter_insert]
        split
        · rw [Finset.card_insert_of_notMem (by simp [hn])]
        · rfl
      rw [hcard]
      rcases upd a ha with hu' | hu' <;> rw [hu'] at hu ⊢ <;> cases hu <;> split at hv <;>
        simp only [MbState.step, Option.getD_some, Option.getD_none, Val.mbar.injEq] at hv <;>
        (try split at hv) <;> subst hv <;> simp_all <;> omega) hr
  refine ⟨pay S, fun a ha => ?_, by rw [hs]; simp only [Val.phase]; omega⟩
  obtain ⟨ha, hu⟩ := Finset.mem_filter.mp ha
  exact ⟨(hS a ha).1, hu, (hS a ha).2⟩

end Loose
end Lachesis.GemmListener.Ring
