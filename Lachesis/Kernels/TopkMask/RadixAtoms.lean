import Kernels.MegaMoeEightGpus.Told2

/-! # The histogram between a zero and a load

The same argument covers a shared bin (each lane adds one) and a global
bin (the blocks add their nonzero counts). The baseline can be the
allocation's individual initial bytes, a clearing instruction or an
earlier launch's reset. The model orders the updates by coherence.
`Exec.Summed` accounts for the additions in that order. -/

namespace Lachesis.TopkMask.Radix
open Exec

variable {I : Ids} {E : Type} {G : Exec I E} {fp : List I.Loc}
  {A : Finset E} {y : E → Nat} {r : E}

/-- Shared words, global words and the group counter all allow
individual byte sources. If every byte read was zero, the result is zero. -/
theorem read_zero (h : G.Admitted) {u : E} (hr : G.Reads u)
    (hb : ∀ l ∈ G.fp u, (G.space l).bits = 8)
    (hs : ∀ w l, G.rf w l u → ∀ i, (G.fp w)[i]? = some l → (G.wv w).part 8 i = some 0) :
    G.rv u = .num 0 := by
  rcases h.wf.rv_wf u hr with ⟨ho, w, l, hw, hv⟩ | ⟨⟨n, hn, hlt⟩, parts⟩
  · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp (h.wf.rf_wf _ _ _ hw).2.2.1
    have hit := (hs w l hw) i hi
    rw [hv] at ho
    cases e : G.wv w <;> simp [e, Val.obj, Val.part] at ho hit
  · rw [width_sum hb] at hlt
    rw [hn]
    apply congrArg Val.num
    refine num_eq_of_parts hlt (Nat.two_pow_pos _) fun i hi => ?_
    have hl : (G.fp u)[i]? = some (G.fp u)[i] := List.getElem?_eq_getElem hi
    obtain ⟨w, hw⟩ := h.wf.rf_total u _ hr (List.mem_of_getElem? hl)
    obtain ⟨q, hq⟩ := List.mem_iff_getElem?.mp (h.wf.rf_wf _ _ _ hw).2.2.1
    have hz := (hs w _ hw) q hq
    have width := hb (G.fp u)[i] (List.getElem_mem hi)
    have he := (parts w _ hw).2 i q 0 hl hq (by rw [width]; exact hz)
    rw [hn, width, Val.part, Option.some.injEq] at he
    simp [bits] at he ⊢
    exact he

/-- Every histogram increment and meeting mark uses one 32-bit add,
whether or not the instruction returns a result. -/
theorem add_word {a : E} {t q k ls s amount b v}
    (he : G.ev a = .own t q k (.acc ⟨ls, .rmw s (.atom (.alu (.add 32)) [amount] 4) b v⟩)) :
    G.Reads a ∧ G.Writes a ∧ ∀ n, G.rv a = .num n → G.wv a = .num ((n + amount) % 2^32) := by
  refine ⟨by simp [Reads, acc?, he, Op.reads], by simp [Writes, acc?, he, Op.writes], fun n hn => ?_⟩
  obtain rfl : v = .num n := by simpa [rv, acc?, he, Op.rv?, Op.mapR] using hn
  rw [show G.wv a =
      ((Upd.atom (.alu (.add 32)) [amount] 4).eval (.num n)).getD (.num n) by simp [wv, he, acc?]]
  change Val.num ((n % 2^32 + amount) % 2^32 % 2^32) = _
  rw [Nat.mod_mod, Nat.mod_add_mod]

/-- One load and the additions to its four-byte bin. No order between
different adds is required beyond atomicity. -/
structure Bin (G : Exec I E) (fp : List I.Loc) (A : Finset E) (y : E → Nat) (r : E) : Prop where
  length : fp.length = 4
  bytes : ∀ l ∈ fp, (G.space l).bits = 8
  add : ∀ a ∈ A, G.fp a = fp ∧ ∃ t q k ls s b v,
    G.ev a = .own t q k (.acc ⟨ls, .rmw s (.atom (.alu (.add 32)) [y a] 4) b v⟩)
  atomic : ∀ a ∈ A, ∀ b ∈ A, G.AtomicWith a b
  load : G.Reads r ∧ ¬G.Writes r ∧ G.fp r = fp

/-- One use of a bin. The baseline z is chosen separately for each byte,
so it need not have the footprint of the adds. -/
structure Phase (G : Exec I E) (fp : List I.Loc) (A : Finset E) (y : E → Nat) (r : E) : Prop
    extends Bin G fp A y r where
  after : ∀ a ∈ A, G.Cause a r
  cleared : ∀ l ∈ fp, ∃ z, G.Writes z ∧ G.In z l ∧ z ∉ A ∧
    (∀ i, (G.fp z)[i]? = some l → (G.wv z).part 8 i = some 0) ∧
    (G.IsInit z ∨ ∀ u, u ∈ A ∨ u = r → G.Cause z u) ∧
    ∀ w, G.Writes w → G.In w l → w ∉ A → w ≠ z →
      G.co w z ∨ ∀ u, u ∈ A ∨ u = r → G.Cause u w

namespace Phase

/-- Per-byte condition on a source outside this round's adds. -/
def baseline (G : Exec I E) (A : Finset E) (l : I.Loc) (w : E) : Prop :=
  (∀ i, (G.fp w)[i]? = some l → (G.wv w).part 8 i = some 0) ∧ ∀ a ∈ A, ¬G.co a w

private theorem facts (P : Phase G fp A y r) {a : E} (ha : a ∈ A) :
    G.Reads a ∧ G.Writes a ∧ ∀ n, G.rv a = .num n → G.wv a = .num ((n + y a) % 2^32) := by
  obtain ⟨_, _, _, _, _, _, _, _, he⟩ := P.add _ ha
  exact add_word he

/-- Every returned byte is from a phase add or the last preceding zero. -/
theorem source (P : Phase G fp A y r) (h : G.Admitted)
    {u w : E} (hu : u ∈ A ∨ u = r) {l : I.Loc} (hrf : G.rf w l u) :
    baseline G A l w ∨ w ∈ A := by
  obtain ⟨hw, -, hlw, hlu⟩ := h.wf.rf_wf w l u hrf
  have hf : G.fp u = fp := hu.elim (fun ha => (P.add u ha).1) (fun e => e.symm ▸ P.load.2.2)
  have hl : l ∈ fp := hf ▸ (show l ∈ G.fp u from hlu)
  obtain ⟨z, hz, hlz, hza, zero, first, rest⟩ := P.cleared _ hl
  have hzu : z ≠ u := by
    rintro rfl
    rcases hu with ha | rfl
    · exact hza ha
    · exact P.load.2.1 hz
  by_cases ha : w ∈ A
  · exact .inr ha
  left
  have eq : w = z := by
    by_contra ne
    rcases rest w hw hlw ha ne with past | future
    · rcases first with initial | early
      · exact h.co_cycle past (h.wf.co_init z w initial hw ⟨l, hlz, hlw⟩ (Ne.symm ne))
      · exact h.no_read_overwritten hrf hz hlz (Ne.symm ne) hzu (early u hu) past
    · exact h.not_cause_rf hrf (future u hu)
  subst w
  refine ⟨zero, fun a hA ha => ?_⟩
  rcases first with initial | early
  · have hit : G.In a l := by unfold In; rw [(P.add a hA).1]; exact hl
    exact h.co_cycle ha (h.wf.co_init z a initial (P.facts hA).2.1
      ⟨l, hlz, hit⟩ (fun e => hza (e.symm ▸ hA)))
  · exact h.cohCause a z (.inr (.inl ha)) (early a (.inl hA))

theorem sum (P : Phase G fp A y r) (h : G.Admitted) : G.Summed fp (baseline G A) A 0 y where
  ne := by have := P.length; rintro rfl; cases this
  bits := P.bytes
  base _ _ _ hz := hz.2
  start _ hr hf hs := by
    rw [Nat.zero_mod]
    exact read_zero h hr (by rw [hf]; exact P.bytes) (fun w l hw => (hs w l hw).1)
  rmw _ ha := ⟨(P.facts ha).1, (P.facts ha).2.1, (P.add _ ha).1⟩
  step _ ha := by rw [P.length]; exact (P.facts ha).2.2
  atomic := P.atomic
  src _ ha _ _ hr := P.source h (.inl ha) hr

/-- Every K536 or K580 load after the adds reads their sum, including
the case of a bin to which nobody contributed. -/
theorem read_sum (P : Phase G fp A y r) (h : G.Admitted) :
    G.rv r = .num ((∑ a ∈ A, y a) % 2 ^ 32) := by
  have last : ∀ a ∈ A, ∀ w l, G.rf w l r → ¬G.co w a := by
    intro a ha w l hrf co
    have hit : G.In a l := by
      unfold In
      rw [(P.add a ha).1, ← P.load.2.2]
      exact (h.wf.rf_wf w l r hrf).2.2.2
    have hn : a ≠ r := fun e => P.load.2.1 (e ▸ (P.facts ha).2.1)
    have hn' : a ≠ w := by rintro rfl; exact h.wf.co_irrefl _ co
    exact h.no_read_overwritten hrf (P.facts ha).2.1 hit hn' hn (P.after a ha) co
  have result := (P.sum h).after h P.load.1 P.load.2.2 (fun _ _ => P.source h (.inr rfl)) last
  rw [P.length, Nat.zero_add] at result
  exact result

end Phase
end Lachesis.TopkMask.Radix
