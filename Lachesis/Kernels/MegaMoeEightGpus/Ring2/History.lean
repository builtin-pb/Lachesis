import Kernels.MegaMoeEightGpus.Ring2.Source

/-!
# The coherence prefix through a write

A prefix consists of complete phases and a proper subset of one phase.
Its seats correspond exactly to the updates in that coherence prefix.
The links field records the two consequences of the chain of reads-from:
execution precedence and observation. The former cuts circular reasoning,
the latter gives synchronization. Every hop uses moral strength even
between phases. No step needs the broader atomicity for mbarriers in
different scopes.
-/

namespace Lachesis.Exec.Ring2

def Seen (m : Nat) (S : Finset Nat) (j p : Nat) : Prop := j < m ∨ j = m ∧ p ∈ S

structure Seats (d : Mode) (S : Finset Nat) : Prop where
  sub : S ⊆ Finset.range d.slots
  lt : S.card < d.slots

theorem Seats.empty {d : Mode} (hd : d.Valid) : Seats d ∅ :=
  ⟨Finset.empty_subset _, by simpa using Mode.valid_slots hd⟩

theorem Seats.full {D : Nat → Mode} (hv : ∀ m, (D m).Valid) {S : Finset Nat} {m j : Nat}
    (hs : Seats (D m) S) (h : ∀ p, p < (D j).slots → Seen m S j p) : j < m := by
  by_contra hle
  obtain ⟨rfl, -⟩ := (h 0 (Mode.valid_slots (hv j))).resolve_left hle
  have hsub : Finset.range (D j).slots ⊆ S := fun p hp =>
    ((h p (Finset.mem_range.mp hp)).resolve_left hle).2
  exact hs.lt.not_ge (by simpa using Finset.card_le_card hsub)

/-- Insert one new seat. A full set becomes the empty set of the next phase. -/
theorem Seats.extend {D : Nat → Mode} (hD : ∀ m, (D m).Valid) (next : ∀ m, (D m).state (m+1) ∅ = (D (m+1)).state (m+1) ∅) {m : Nat} {S : Finset Nat} {p : Nat}
    (hs : Seats (D m) S) (hp : p < (D m).slots) (hn : p ∉ S) :
    ∃ n T, Seats (D n) T ∧ ((D m).upd p).eval ((D m).state m S) = some ((D n).state n T) ∧
      ∀ j r, r < (D j).slots → (Seen n T j r ↔ Seen m S j r ∨ j = m ∧ r = p) := by
  have hi := Finset.insert_subset (Finset.mem_range.mpr hp) hs.sub
  rw [Mode.step (hD m) hs.sub hp hn]
  split
  · rename_i he
    have hall := Finset.eq_of_subset_of_card_le hi (by rw [he, Finset.card_range])
    refine ⟨_, _, .empty (hD (m+1)), congrArg some (next m), fun j r hr => ?_⟩
    have : j = m → r ∈ insert p S := by rintro rfl; rw [hall]; exact Finset.mem_range.mpr hr
    simp only [Finset.mem_insert] at this
    simp only [Seen, Finset.notMem_empty, and_false, or_false]
    grind
  · rename_i hn'
    have hle := Finset.card_le_card hi
    rw [Finset.card_range] at hle
    refine ⟨_, _, ⟨hi,lt_of_le_of_ne hle hn'⟩, rfl, fun j r _ => ?_⟩
    simp only [Seen, Finset.mem_insert]
    tauto

namespace Plan

variable {I : Ids} {E W : Type} {G : Exec I E} {P : Plan W E}
  {w : W} {a b q r s z : E} {m p j : Nat} {S : Finset Nat}

structure History (P : Plan W E) (G : Exec I E) (w : W) (s : E) (m : Nat) (S : Finset Nat) : Prop where
  seats : Seats (P.mode w m) S
  value : G.wv s = (P.mode w m).state m S
  members : ∀ {j p a}, P.arr w j p a → a = s ∨ G.co a s → Seen m S j p
  complete : ∀ {j p}, p < (P.mode w j).slots → Seen m S j p → ∃ a, P.arr w j p a ∧ (a = s ∨ G.co a s)
  links : ∀ {a}, P.Arr w a → G.co a s → G.Before a s ∧ Relation.TransGen (Link G) a s

namespace History

theorem initial (H : P.Rules G) (h : G.Admitted) (hw : P.Word G w z) :
    P.History G w z 0 ∅ := by
  have none : ∀ a, P.Arr w a → ¬G.co a z := fun a ha haz => h.co_cycle (hw.init_co H h ha) haz
  refine ⟨.empty (H.valid w 0), hw.value, ?_, ?_, fun ha hco => (none _ ha hco).elim⟩
  · rintro j p a ha (rfl | hco)
    · exact (hw.fresh (H.reading hw ⟨j,p,ha⟩).reads).elim
    · exact (none a ⟨j,p,ha⟩ hco).elim
  · simp [Seen]

theorem read (hh : P.History G w s m S) (h : G.Admitted) (hw : P.Word G w z)
    (hr : Reading G z r) (hs : P.Source G w z r s) :
    G.rv r = (P.mode w m).state m S := by
  rw [hs.value hw h hr (by simp [hh.value]), hh.value]

theorem order (hh : P.History G w s m S) (H : P.Rules G) (h : G.Admitted)
    (hw : P.Word G w z) (hr : Reading G z r) (hs : P.Source G w z r s)
    (ha : P.Arr w a) (has : a = s ∨ G.co a s) : G.Before a r ∧ Relation.TransGen (Link G) a r := by
  rcases hs.kind with rfl | hsa
  · rcases has with rfl | hco
    · exact (hw.fresh (H.reading hw ha).reads).elim
    · exact (h.co_cycle hco (hw.init_co H h ha)).elim
  obtain ⟨hbef, hop⟩ := hs.before hw hr hsa
  rcases has with rfl | hco
  · exact ⟨hbef, .single hop⟩
  obtain ⟨hab,hobs⟩ := hh.links ha hco
  exact ⟨hab.trans hbef, hobs.tail hop⟩

theorem reached (hh : P.History G w s m S) (H : P.Rules G) (h : G.Admitted)
    (hw : P.Word G w z) (hq : P.Wait w q) (hs : P.Source G w z q s) : P.Reached G w m q := by
  intro j hj p hp
  obtain ⟨a,ha,has⟩ := hh.complete hp (j := j) (.inl hj)
  have ha' : P.Arr w a := ⟨_, _, ha⟩
  have hr := H.waiting h hw hq
  obtain ⟨hbef,hops⟩ := hh.order H h hw hr hs ha' has
  obtain ⟨_,hm⟩ := H.modifies ha'
  obtain ⟨_,hr'⟩ := H.returns h hq
  exact ⟨a,ha,hbef,fun hs => ⟨.inr ⟨hops, hs⟩, fun hrel hacq => .of_obs (.inr ⟨hops, hs⟩) hrel hr'.head hacq
    hs (fun e => hr'.readOnly (e ▸ hm.writes))⟩⟩

theorem push (hh : P.History G w s m S) (H : P.Rules G) (h : G.Admitted)
    (hw : P.Word G w z) (hs : P.Source G w z a s) (ha : P.arr w m p a) (hn : p ∉ S) :
    (∀ x ∈ G.acc? a, x.2.defined) ∧ ∃ n T, P.History G w a n T := by
  have ha' : P.Arr w a := ⟨_, _, ha⟩
  have hr := H.reading hw ha'
  have hm := (H.update ha).modifies (Mode.upd_obj ..)
  obtain ⟨n,T,ht,he,hseen⟩ := hh.seats.extend (H.valid _) (H.next _) (H.bounds ha) hn
  rw [← hh.read h hw hr hs] at he
  refine ⟨hm.defined (by rw [he]; rfl), n, T, ht, by rw [hm.value, he]; rfl, ?_, ?_, ?_⟩
  · intro j r b hb hba
    apply (hseen _ _ (H.bounds hb)).mpr
    rcases hba with rfl | hco
    · exact .inr (H.seat hb ha)
    exact .inl (hh.members hb ((hs.prior H hw h ha' ⟨_,_,hb⟩).mp hco))
  · intro j r hlt hj
    rcases (hseen j r hlt).mp hj with hj | ⟨rfl,rfl⟩
    · obtain ⟨b,hb,hbs⟩ := hh.complete hlt hj
      exact ⟨b,hb,.inr ((hs.prior H hw h ha' ⟨_,_,hb⟩).mpr hbs)⟩
    exact ⟨a,ha,.inl rfl⟩
  · intro b hb hco
    exact hh.order H h hw hr hs hb ((hs.prior H hw h ha' hb).mp hco)

end History
end Plan
end Lachesis.Exec.Ring2
