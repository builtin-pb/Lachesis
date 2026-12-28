import Kernels.FA4Backward.Ring.Source
import Kernels.FA4Causal.Ring.History

/-!
# A shared barrier's coherence prefix

Use Seen and Seats from Kernels.FA4Causal.Ring.History. Extend its
construction to relaxed arrivals and phase-dependent seat counts. The whole chain contributes
to observation, and a release followed by a relaxed arrival can still be
the releasing endpoint of synchronization.
-/

namespace Lachesis.Exec.Ring.Plan

variable {I : Ids} {E W : Type}

structure Prefix (P : Plan W E) (shape : W → Nat → Mode) (G : Exec I E) (w : W)
    (s : E) (m : Nat) (S : Finset Nat) : Prop where
  seats : Seats (shape w m) S
  value : G.wv s = (shape w m).state m S
  members : ∀ {j p a}, P.arr w j p a → a = s ∨ G.co a s → Seen m S j p
  complete : ∀ {j p}, p < (shape w j).slots → Seen m S j p → ∃ a, P.arr w j p a ∧ (a = s ∨ G.co a s)
  links : ∀ {a}, P.Arr w a → G.co a s → G.Before a s ∧ Relation.TransGen (Link G) a s

namespace Protocol

variable {G : Exec I E} {P : Plan W E} {shape : W → Nat → Mode}
  {w : W} {a b q r s z : E} {m p j : Nat} {S : Finset Nat}

/-- All of phase j was seen. Its first seat locates the phase even when
it has a different number of seats from the current phase. -/
theorem full (H : P.Protocol shape G) (hs : Seats (shape w m) S)
    (hx : ∀ p, p < (shape w j).slots → Seen m S j p) : j < m := by
  rcases hx 0 (Mode.valid_slots (H.valid w j)) with hj | ⟨rfl,_⟩
  · exact hj
  exact hs.full hx

/-- Mode.step resets to an empty state. At that point alone the list
of transactions may change. -/
theorem advance (H : P.Protocol shape G) (hs : Seats (shape w m) S)
    (hp : p < (shape w m).slots) (hn : p ∉ S) :
    ∃ n T, Seats (shape w n) T ∧
      ((shape w m).upd p).eval ((shape w m).state m S) = some ((shape w n).state n T) ∧
      ∀ j r, r < (shape w j).slots → (Seen n T j r ↔ Seen m S j r ∨ j = m ∧ r = p) := by
  have hi := Finset.insert_subset (Finset.mem_range.mpr hp) hs.sub
  rw [Mode.step (H.valid w m) hs.sub hp hn]
  split
  · rename_i he
    have hall := Finset.eq_of_subset_of_card_le hi (by rw [he, Finset.card_range])
    refine ⟨m+1, ∅, .empty (H.valid _ _), ?_, fun j r hr => ?_⟩
    · rw [H.empty w m, H.empty w (m+1)]
    · have all (hj : j = m) : r = p ∨ r ∈ S := by
        subst j
        exact Finset.mem_insert.mp (by rw [hall]; exact Finset.mem_range.mpr hr)
      simp only [Seen, Finset.notMem_empty, and_false, or_false]
      grind
  · rename_i hn'
    have hle := Finset.card_le_card hi
    rw [Finset.card_range] at hle
    refine ⟨m, _, ⟨hi,lt_of_le_of_ne hle hn'⟩, rfl, fun j r _ => ?_⟩
    simp only [Seen, Finset.mem_insert]
    tauto

theorem initial (H : P.Protocol shape G) (h : G.Admitted) (hw : P.Word G w z) :
    P.Prefix shape G w z 0 ∅ := by
  have none : ∀ a, P.Arr w a → ¬G.co a z := fun a ha haz => h.co_cycle (H.init_co hw h ha) haz
  refine ⟨.empty (H.valid w 0), hw.value.trans (H.empty w 0 0).symm, ?_, ?_, fun ha hco => (none _ ha hco).elim⟩
  · rintro j p a ha (rfl | hco)
    · exact (hw.fresh (H.reading hw ⟨j,p,ha⟩).reads).elim
    · exact (none a ⟨j,p,ha⟩ hco).elim
  · simp [Seen]

theorem read (hh : P.Prefix shape G w s m S) (h : G.Admitted) (hw : P.Word G w z)
    (hr : P.Reading G z r) (hs : P.Source G w z r s) :
    G.rv r = (shape w m).state m S := by
  rw [value hs hw h hr (by simp [hh.value]), hh.value]

theorem order (H : P.Protocol shape G) (hh : P.Prefix shape G w s m S) (h : G.Admitted)
    (hw : P.Word G w z) (hr : P.Reading G z r) (hs : P.Source G w z r s)
    (ha : P.Arr w a) (has : a = s ∨ G.co a s) : G.Before a r ∧ Relation.TransGen (Link G) a r := by
  rcases hs.kind with rfl | hsa
  · rcases has with rfl | hco
    · exact (hw.fresh (H.reading hw ha).reads).elim
    · exact (h.co_cycle hco (H.init_co hw h ha)).elim
  obtain ⟨hbef, hop⟩ := before hs hw hr hsa
  rcases has with rfl | hco
  · exact ⟨hbef, .single hop⟩
  obtain ⟨hab,hobs⟩ := hh.links ha hco
  exact ⟨hab.trans hbef, hobs.tail hop⟩

theorem reached (H : P.Protocol shape G) (hh : P.Prefix shape G w s m S) (h : G.Admitted)
    (hw : P.Word G w z) (hq : P.Wait w q) (hs : P.Source G w z q s) : P.Observed shape G w m q := by
  intro j hj p hp
  obtain ⟨a,ha,has⟩ := hh.complete hp (j := j) (.inl hj)
  have ha' : P.Arr w a := ⟨_, _, ha⟩
  have hr := H.waiting h hw hq
  obtain ⟨hbef,hops⟩ := H.order hh h hw hr hs ha' has
  obtain ⟨_,hm⟩ := H.modifies ha'
  obtain ⟨_,hr'⟩ := H.returns h hq
  exact ⟨a,ha,hbef,fun hs => ⟨.inr ⟨hops, hs⟩, fun rel acq => .of_obs (.inr ⟨hops, hs⟩) rel hr'.head acq
    hs (fun e => hr'.readOnly (e ▸ hm.writes))⟩⟩

theorem push (H : P.Protocol shape G) (hh : P.Prefix shape G w s m S) (h : G.Admitted)
    (hw : P.Word G w z) (hs : P.Source G w z a s) (ha : P.arr w m p a) (hn : p ∉ S) :
    (∀ x ∈ G.acc? a, x.2.defined) ∧ ∃ n T, P.Prefix shape G w a n T := by
  have ha' : P.Arr w a := ⟨_, _, ha⟩
  have hr := H.reading hw ha'
  have hm := (H.update ha).modifies (Mode.upd_obj ..)
  obtain ⟨n,T,ht,he,hseen⟩ := H.advance hh.seats (H.bounds ha) hn
  rw [← read hh h hw hr hs] at he
  refine ⟨hm.defined (by rw [he]; rfl), n, T, ht, by rw [hm.value, he]; rfl, ?_, ?_, ?_⟩
  · intro j r b hb hba
    apply (hseen _ _ (H.bounds hb)).mpr
    rcases hba with rfl | hco
    · exact .inr (H.seat hb ha)
    exact .inl (hh.members hb ((H.prior hs hw h ha' ⟨_,_,hb⟩).mp hco))
  · intro j r hlt hj
    rcases (hseen j r hlt).mp hj with hj | ⟨rfl,rfl⟩
    · obtain ⟨b,hb,hbs⟩ := hh.complete hlt hj
      exact ⟨b,hb,.inr ((H.prior hs hw h ha' ⟨_,_,hb⟩).mpr hbs)⟩
    exact ⟨a,ha,.inl rfl⟩
  · intro b hb hco
    exact H.order hh h hw hr hs hb ((H.prior hs hw h ha' hb).mp hco)

end Protocol
end Lachesis.Exec.Ring.Plan
