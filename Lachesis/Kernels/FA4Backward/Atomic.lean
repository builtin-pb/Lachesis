import Kernels.FA4Backward.Bulk

/-! # Two reductions of one accumulator word

The source reads can be different sizes. At the destination each element
is its own system-scope read-modify-write (S:21600–03). Agreement of the
four *raw* bytes gives both the same physical footprint and the same
address on a host mapping the allocation across launches.
-/

namespace Lachesis.Backward.Bulk
open Exec

variable {I : Ids} {E : Type} {G : Exec I E} {a b i u : E}
  {ld ld' raw : List I.Loc} {o o' : AtomOp} {v v' z z' : Val} {j k : Nat}

theorem update_mem (ha : G.ev a = .unit i (update ld o v z j)) :
    G.Reads a ∧ G.Writes a ∧ G.fp a = (word ld j).map I.byte := by
  refine ⟨?_, ?_, fp_unit ha⟩
  · simp [Exec.Reads, Exec.acc?, ha, update, Op.reads]
  · simp [Exec.Writes, Exec.acc?, ha, update, Op.writes]

theorem update_scope (ha : G.ev a = .unit i (update ld o v z j)) :
    G.scope? a = some .sys := by
  simp [Exec.scope?, Exec.acc?, ha, update, Op.scope?]

theorem update_proxy (ha : G.ev a = .unit i (update ld o v z j))
    (hi : G.asyncOp i = some .bulkGroup) :
    G.proxy a = if (word ld j).all (G.space · != .tmem) then .async else .generic := by
  simp [Exec.proxy, ha, update, Op.operand?, Op.obj, Upd.obj, hi,
    show AsyncOp.bulkGroup.asyncProxy = true from rfl]

theorem update_global (ha : G.ev a = .unit i (update ld o v z j))
    (hi : G.asyncOp i = some .bulkGroup) (hg : ∀ l ∈ word ld j, G.space l = .global) :
    G.proxy a = .async := by
  rw [update_proxy ha hi]
  exact ite_eq_left (List.all_eq_true.mpr fun l hl => by simp [hg l hl])

/-- Scope includes every contributor. Equal element addresses work even
for repeated updates from a single lane. No order of arrival is assumed. -/
theorem atomic (ha : G.ev a = .unit i (update ld o v z j)) (hi : G.asyncOp i = some .bulkGroup)
    (hb : G.ev b = .unit u (update ld' o' v' z' k)) (hu : G.asyncOp u = some .bulkGroup)
    (same : word ld j = word ld' k) : G.AtomicWith a b := by
  refine .inl ⟨.inr ⟨?_, ?_⟩, ?_, fun _ _ => ⟨?_, .inl ?_⟩⟩
  · simp [ScopeIncludes, update_scope ha]
  · simp [ScopeIncludes, update_scope hb]
  · rw [update_proxy ha hi, update_proxy hb hu, same]
  · simp [SameFp, In, (update_mem ha).2.2, (update_mem hb).2.2, same]
  · rw [address_unit ha, address_unit hb]
    exact congrArg I.host.address same

/-- Supply the membership and pairwise atomicity premises of
`Collect.final_word` from the contributors' event shapes. -/
theorem contributors {ps : List Nat} {ev : Nat → E}
    (events : ∀ p ∈ ps, ∃ i ld o v z j, G.ev (ev p) = .unit i (update ld o v z j) ∧
      G.asyncOp i = some .bulkGroup ∧ word ld j = raw) :
    (∀ p ∈ ps, G.Reads (ev p) ∧ G.Writes (ev p) ∧ G.fp (ev p) = raw.map I.byte) ∧
    ∀ p ∈ ps, ∀ q ∈ ps, G.AtomicWith (ev p) (ev q) := by
  constructor
  · intro p hp
    obtain ⟨_, _, _, _, _, _, he, _, hw⟩ := events p hp
    rw [← hw]
    exact update_mem he
  · intro p hp q hq
    obtain ⟨_, _, _, _, _, _, he, hi, hw⟩ := events p hp
    obtain ⟨_, _, _, _, _, _, he', hi', hw'⟩ := events q hq
    exact atomic he hi he' hi' (hw.trans hw'.symm)

/-- No race at a byte of this word. The optional clearing store precedes
all other noninitial writes. Read-only accesses belong to the later
converter. These two boundary conditions do not order any pair of updates. -/
theorem word_safe {l : I.Loc}
    (writes : ∀ e, G.Writes e → ¬G.IsInit e → G.In e l →
      (∀ d, e ≠ d → G.Writes d → ¬G.IsInit d → G.In d l → G.Cause e d) ∨
      ∃ i ld o v z j, G.ev e = .unit i (update ld o v z j) ∧
        G.asyncOp i = some .bulkGroup ∧ word ld j = raw)
    (reads : ∀ e d, G.Writes e → ¬G.IsInit e → G.In e l →
      G.Reads d → ¬G.Writes d → ¬G.IsInit d → G.In d l → G.Cause e d) :
    ¬G.RaceAt l := by
  rintro ⟨a, b, wa, mb, na, nb, la, lb, unit, apart, ab, ba, _⟩
  have ne := ne_of_conflict wa na unit apart
  by_cases wb : G.Writes b
  · rcases writes a wa na la with first | ⟨_, _, _, _, _, _, ha, hi, hw⟩
    · exact ab (first b ne wb nb lb)
    rcases writes b wb nb lb with first | ⟨_, _, _, _, _, _, hb, hu, hw'⟩
    · exact ba (first a ne.symm wa na la)
    exact apart (atomic ha hi hb hu (hw.trans hw'.symm))
  · exact ab (reads a b wa na la (mb.resolve_right wb) wb nb lb)

end Lachesis.Backward.Bulk
