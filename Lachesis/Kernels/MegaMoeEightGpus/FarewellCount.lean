import Proofs.Kit.Counter

/-!
# A word that many add to, after others have written it

As `Exec.CountedFp` (`Proofs/Kit/Facts`), for a word that has been written before those who count add to it: by the calls before. -/

namespace Lachesis.Exec
open Classical

variable {I : Ids} {E : Type} {G : Exec I E}

/-- **A footprint counted in one call**: the bytes `fp` are written by the read-modify-writes `A`, each of the whole footprint and all atomic with each other, and otherwise only before all of them or after. -/
structure CountedOver (G : Exec I E) (fp : List I.Loc) (A : Finset E) : Prop where
  ne : fp ≠ []
  writes : ∀ w l, G.Writes w → l ∈ fp → G.In w l → (∀ a ∈ A, G.co w a) ∨ w ∈ A ∨ ∀ a ∈ A, G.co a w
  rmw : ∀ a ∈ A, G.Reads a ∧ G.Writes a ∧ G.fp a = fp ∧ ¬G.IsInit a
  atomic : ∀ a ∈ A, ∀ b ∈ A, G.AtomicWith a b
  uniform : ∃ k, ∀ l ∈ fp, (G.space l).bits = k

namespace CountedOver
variable {fp : List I.Loc} {A : Finset E}

theorem mem_fp (hc : G.CountedOver fp A) {a : E} (ha : a ∈ A) {l : I.Loc} : G.In a l ↔ l ∈ fp := by
  show l ∈ G.fp a ↔ _
  rw [(hc.rmw a ha).2.2.1]

/-- **What one reads, byte by byte**: from the one of `A` right before it in coherence, or, when none of `A` precedes it, from a write older than all of `A`. -/
theorem src (h : G.Admitted) (hc : G.CountedOver fp A) {a w : E} {l : I.Loc} (ha : a ∈ A) (hrf : G.rf w l a) :
    (w ∈ A ∧ G.co w a ∧ ∀ b ∈ A, G.co b a → b = w ∨ G.co b w) ∨ (w ∉ A ∧ ∀ b ∈ A, ¬G.co b a) := by
  obtain ⟨-, hwa, -, -⟩ := hc.rmw a ha
  obtain ⟨hww, -, hlw, hla⟩ := h.wf.rf_wf w l a hrf
  have hl : l ∈ fp := (hc.mem_fp ha).1 hla
  obtain ⟨hco, hat⟩ := h.rmw_source hrf hwa
  have hinA : ∀ b ∈ A, G.In b l := fun b hb => (hc.mem_fp hb).2 hl
  rcases hc.writes w l hww hl hlw with hold | hwA | hlate
  · exact .inr ⟨fun hw => h.wf.co_irrefl w (hold w hw), fun b hb hba => hat b (hc.atomic b hb a ha) ⟨hold b hb, hba⟩⟩
  · refine .inl ⟨hwA, hco, fun b hb hba => ?_⟩
    by_cases hbw : b = w
    · exact .inl hbw
    · rcases h.wf.co_total b w (hc.rmw b hb).2.1 hww ⟨l, hinA b hb, hlw⟩ hbw with h1 | h1
      · exact .inr h1
      · exact absurd ⟨h1, hba⟩ (hat b (hc.atomic b hb a ha))
  · exact (h.co_cycle (hlate a ha) hco).elim

/-- **One source for the whole footprint**: each reads every byte from its immediate coherence predecessor `p` in `A`
(those before it being `p` and those before `p`), or every byte from older writes, none in `A` before it. -/
theorem pred (h : G.Admitted) (hc : G.CountedOver fp A) {a : E} (ha : a ∈ A) :
    (∃ p ∈ A, G.co p a ∧ (∀ l, G.In a l → G.rf p l a) ∧
      A.filter (G.co · a) = insert p (A.filter (G.co · p)) ∧ p ∉ A.filter (G.co · p)) ∨
    ((∀ l w, G.rf w l a → w ∉ A) ∧ A.filter (G.co · a) = ∅) := by
  obtain ⟨hrd, hwa, -, hai⟩ := hc.rmw a ha
  obtain ⟨l0, hl0⟩ := List.exists_mem_of_ne_nil fp hc.ne
  have hla0 : G.In a l0 := (hc.mem_fp ha).2 hl0
  obtain ⟨p, hrf0⟩ := h.wf.rf_total a l0 hrd hla0
  rcases src h hc ha hrf0 with ⟨hpA, hpa, hpim⟩ | ⟨hpi, hnone⟩
  · refine .inl ⟨p, hpA, hpa, fun l hl => ?_, ?_, fun hm => h.wf.co_irrefl p (Finset.mem_filter.1 hm).2⟩
    · obtain ⟨w, hrf⟩ := h.wf.rf_total a l hrd hl
      rcases src h hc ha hrf with ⟨hwA, hwa', hwim⟩ | ⟨-, hnone⟩
      · rcases hwim p hpA hpa with rfl | h1
        · exact hrf
        · rcases hpim w hwA hwa' with rfl | h2
          · exact hrf
          · exact (h.co_cycle h1 h2).elim
      · exact (hnone p hpA hpa).elim
    · ext b
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨hb, hba⟩
        rcases hpim b hb hba with rfl | h1
        · exact .inl rfl
        · exact .inr ⟨hb, h1⟩
      · rintro (rfl | ⟨hb, hbp⟩)
        · exact ⟨hpA, hpa⟩
        · exact ⟨hb, h.wf.co_trans _ _ _ hbp hpa ⟨l0, (hc.mem_fp hb).2 hl0, hla0⟩⟩
  · refine .inr ⟨fun l w hrf => ?_, Finset.filter_eq_empty_iff.2 fun b hb hba => hnone b hb hba⟩
    rcases src h hc ha hrf with ⟨hwA, hwa', -⟩ | ⟨hwi, -⟩
    · exact (hnone w hwA hwa').elim
    · exact hwi

/-- **Each reads the value for the set before it**: where a read of the older writes is the value for none (`P ∅`)
and the write of one reading the value for the set before it is the value for that set and itself, each reads the
value for the set of those coherence-before it; the values are numbers of the footprint's width (`num`). -/
theorem count (h : G.Admitted) (hc : G.CountedOver fp A) {P : Finset E → Val → Prop}
    (num : ∀ S v, P S v → ∃ m, v = .num m ∧ m < 2 ^ (fp.map fun l => (G.space l).bits).sum)
    (h0 : ∀ a ∈ A, (∀ l w, G.rf w l a → w ∉ A) → P ∅ (G.rv a))
    (hstep : ∀ a ∈ A, P (A.filter (G.co · a)) (G.rv a) → P (insert a (A.filter (G.co · a))) (G.wv a)) :
    ∀ a ∈ A, P (A.filter (G.co · a)) (G.rv a) := by
  suffices H : ∀ m, ∀ a ∈ A, (A.filter (G.co · a)).card = m → P (A.filter (G.co · a)) (G.rv a) from
    fun a ha => H _ a ha rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro a ha hm
  rcases pred h hc ha with ⟨p, hpA, -, hall, hins, hpn⟩ | ⟨hinit, h0'⟩
  · have hcard : (A.filter (G.co · a)).card = (A.filter (G.co · p)).card + 1 := by
      rw [hins, Finset.card_insert_of_notMem hpn]
    have hp := hstep p hpA (ih _ (by omega) p hpA rfl)
    obtain ⟨m, hm, hlt⟩ := num _ _ hp
    have hrv : G.rv a = G.wv p := h.rv_eq (hc.rmw a ha).1 hall
      (by rw [(hc.rmw p hpA).2.2.1, (hc.rmw a ha).2.2.1])
      (by
        obtain ⟨k, hk⟩ := hc.uniform
        refine Or.inr ⟨m, k, hm, by rw [(hc.rmw a ha).2.2.1]; exact hk, ?_⟩
        rw [(hc.rmw a ha).2.2.1, ← width_sum hk]
        exact hlt)
    rw [hins, hrv]
    exact hp
  · rw [h0']
    exact h0 a ha hinit

/-- **An earlier one reaches a later one through the reads-from between them**, each step atomic (the chain of
`Obs`'s second arm). -/
theorem chain (h : G.Admitted) (hc : G.CountedOver fp A) :
    ∀ a ∈ A, ∀ b ∈ A, G.co a b → Relation.TransGen (fun a b => G.ReadsFrom a b ∧ G.AtomicWith a b) a b := by
  suffices H : ∀ m, ∀ b ∈ A, (A.filter (G.co · b)).card = m → ∀ a ∈ A, G.co a b →
      Relation.TransGen (fun a b => G.ReadsFrom a b ∧ G.AtomicWith a b) a b from
    fun a ha b hb => H _ b hb rfl a ha
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro b hb hm a ha hab
  obtain ⟨l0, hl0⟩ := List.exists_mem_of_ne_nil fp hc.ne
  rcases pred h hc hb with ⟨p, hpA, -, hall, hins, hpn⟩ | ⟨-, h0⟩
  · have hhop : G.ReadsFrom p b ∧ G.AtomicWith p b := ⟨⟨⟨l0, hall l0 ((hc.mem_fp hb).2 hl0)⟩, hall⟩, hc.atomic p hpA b hb⟩
    have hmem : a ∈ insert p (A.filter (G.co · p)) := hins ▸ Finset.mem_filter.2 ⟨ha, hab⟩
    rcases Finset.mem_insert.1 hmem with rfl | hap
    · exact .single hhop
    · have hcard : (A.filter (G.co · b)).card = (A.filter (G.co · p)).card + 1 := by
        rw [hins, Finset.card_insert_of_notMem hpn]
      exact .tail (ih _ (by omega) p hpA rfl a ha (Finset.mem_filter.1 hap).2) hhop
  · exact absurd (Finset.mem_filter.2 ⟨ha, hab⟩) (h0 ▸ Finset.notMem_empty a)

/-- One reaches a read of a later one's write through the reads-from between them. -/
theorem chain_read (h : G.Admitted) (hc : G.CountedOver fp A) {a b r : E} (ha : a ∈ A) (hb : b ∈ A)
    (hab : a = b ∨ G.co a b) (hrf : G.ReadsFrom b r) (hbr : G.AtomicWith b r) : Relation.TransGen (fun a b => G.ReadsFrom a b ∧ G.AtomicWith a b) a r := by
  rcases hab with rfl | hab
  · exact .single ⟨hrf, hbr⟩
  · exact .tail (chain h hc a ha b hb hab) ⟨hrf, hbr⟩
end CountedOver
end Lachesis.Exec
