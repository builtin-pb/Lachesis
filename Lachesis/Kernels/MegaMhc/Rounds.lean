import Proofs.Kit.RegisterRound

/-! # Rounds of a warp group's `setmaxnreg`

As `register_round`, where the threads come more than once, in each round at one line, and to a round only once all have come to the ones before. -/

namespace Lachesis.Exec

/-- **Rounds one after another**: every update is defined, and once each round that began is whole the last update closes one. -/
theorem register_rounds {I : Ids} {E : Type} {G : Exec I E} (h : G.Admitted) {l : I.Loc} [I.Lone l] {A : Finset E}
    {site : Nat → Nat} {mask : Nat} {bit late : E → Nat}
    (hi : ∀ w, G.IsInit w → G.In w l → G.wv w = .wg 0 0)
    (hw : ∀ w, G.Writes w → G.In w l → G.IsInit w ∨ w ∈ A)
    (ha : ∀ a ∈ A, ∃ t q k v, G.ev a = .own t q k (.acc ⟨[l], .rmw .weak (.wg (site (late a)) (bit a) mask) none v⟩))
    (hin : ∀ a ∈ A, mask.testBit (bit a))
    (hu : ∀ a ∈ A, ∀ b ∈ A, late a = late b → bit a = bit b → a = b)
    (hl : ∀ a₀ ∈ A, ∀ b ∈ A, late a₀ < late b → ∀ n, mask.testBit n → ∃ a ∈ A, late a = late a₀ ∧ bit a = n ∧ G.co a b) :
    (∀ a ∈ A, ∀ op ∈ G.acc? a, op.2.defined) ∧
    ((∀ a ∈ A, ∀ b, mask.testBit b → ∃ a' ∈ A, late a' = late a ∧ bit a' = b) → ∀ w ∈ A, (∀ w', ¬G.co w w') → G.wv w = .wg 0 0) := by
  classical
  have hc : G.CountedFp [l] A := CountedFp.of_word h hw fun a hm => by
    obtain ⟨t, q, k, v, he⟩ := ha a hm
    refine ⟨t, q, k, .weak, .wg (site (late a)) (bit a) mask, v, he, rfl, ?_⟩
    intro v'
    cases v' <;> simp [Upd.eval]
    split_ifs <;> simp
  have hinword {a} (hm : a ∈ A) : G.In a l := (hc.mem_fp hm).2 (List.mem_singleton_self l)
  have first {a b} (hma : a ∈ A) (hmb : b ∈ A) (hlt : late a < late b) : G.co a b := by
    obtain ⟨a', h1, h2, h3, h4⟩ := hl a hma b hmb hlt _ (hin a hma)
    rwa [hu a' h1 a hma h2 h3] at h4
  let before (a : E) := A.filter (G.co · a)
  let seen (S : Finset E) (b : Nat) := ∃ p ∈ S, bit p = b
  let full (S : Finset E) := ∀ b, mask.testBit b → seen S b
  let part (S : Finset E) (c : Nat) := S.filter (late · = c)
  let base (c : Nat) (T : Finset E) (v : Val) : Prop :=
    if T = ∅ ∨ full T then v = .wg 0 0
    else ∃ n, v = .wg (site c) n ∧ ∀ b, n.testBit b ↔ seen T b
  let state (S : Finset E) (v : Val) : Prop := ∃ c, (S = ∅ ∨ (part S c).Nonempty) ∧ (∀ p ∈ S, late p ≤ c) ∧ base c (part S c) v
  have hinit : ∀ a ∈ A, (∀ l' w, G.rf w l' a → G.IsInit w) → state ∅ (G.rv a) := by
    intro a hm hsrc
    obtain ⟨hrd, -, hfp, hai, -⟩ := hc.rmw a hm
    obtain ⟨w, hrf⟩ := h.wf.rf_total a l hrd (hinword hm)
    have hwl := (h.wf.rf_wf w l a hrf).2.2.1
    have hwi := hsrc l w hrf
    have hwv := hi w hwi hwl
    have hall : ∀ l', G.In a l' → G.rf w l' a := by
      intro l' hl'
      obtain rfl : l' = l := List.mem_singleton.1 ((hc.mem_fp hm).1 hl')
      exact hrf
    have hsame : G.fp w = G.fp a := by
      obtain ⟨l', v, he⟩ := hwi
      have hl' : l = l' := by simpa [Exec.In, Exec.fp, he] using hwl
      rw [hfp, hl']
      simp [Exec.fp, he]
    have hrv := h.rv_eq hrd hall hsame (Or.inl ⟨by simp [hwv, Val.obj], by rw [hfp]; simp⟩)
    exact ⟨0, .inl rfl, by simp, by simp [base, part, hrv, hwv]⟩
  have below : ∀ a ∈ A, ∀ p ∈ before a, late p ≤ late a := fun a hm p hp => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hp
    by_contra h3
    exact h.co_cycle (first hm h1 (by omega)) h2
  -- what is before an update of its own round
  have hown : ∀ a ∈ A, state (before a) (G.rv a) → base (late a) (part (before a) (late a)) (G.rv a) := by
    rintro a hm ⟨c, h1, h2, h3⟩
    have low := below a hm
    rcases h1 with h1 | ⟨p, hp⟩
    · simp only [h1, part, Finset.filter_empty, base, true_or, ite_true] at h3 ⊢; exact h3
    obtain ⟨hpb, rfl⟩ := Finset.mem_filter.1 hp
    rcases Nat.lt_or_ge (late p) (late a) with hlt | hge
    · have hf : full (part (before a) (late p)) := fun b hb => by
        obtain ⟨q, k1, k2, k3, k4⟩ := hl p (Finset.mem_filter.1 hpb).1 a hm hlt b hb
        exact ⟨q, Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨k1, k4⟩, k2⟩, k3⟩
      have he : part (before a) (late a) = ∅ := Finset.filter_eq_empty_iff.2 fun b hb hlb => by have := h2 b hb; omega
      have : G.rv a = .wg 0 0 := by simpa only [base, hf, or_true, ite_true] using h3
      simp only [base, he, true_or, ite_true, this]
    · rwa [Nat.le_antisymm hge (low p hpb)]
  have hstep : ∀ a ∈ A, state (before a) (G.rv a) →
      (∀ op ∈ G.acc? a, op.2.defined) ∧ base (late a) (insert a (part (before a) (late a))) (G.wv a) := by
    intro a hm hs
    replace hs := hown a hm hs
    have hT : ∀ p ∈ part (before a) (late a), p ∈ A ∧ G.co p a ∧ late p = late a := fun p hp => by
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hp
      obtain ⟨h3, h4⟩ := Finset.mem_filter.1 h1
      exact ⟨h3, h4, h2⟩
    generalize part (before a) (late a) = T at hs hT ⊢
    have hfresh : ¬seen T (bit a) := by
      rintro ⟨p, hp, hb⟩
      obtain ⟨hpA, hpa, hpl⟩ := hT p hp
      have he : p = a := hu p hpA a hm hpl hb
      exact h.wf.co_irrefl a (he ▸ hpa)
    have hpartial : ¬full T := fun hf => hfresh (hf _ (hin a hm))
    obtain ⟨s, n, hrv, hsite, hn⟩ : ∃ s n, G.rv a = .wg s n ∧ (n = 0 ∨ s = site (late a)) ∧
        (∀ b, n.testBit b ↔ seen T b) := by
      by_cases he : T = ∅
      · exact ⟨0, 0, by simpa [base, he] using hs, .inl rfl, by simp [seen, he]⟩
      · obtain ⟨n, hrv, hn⟩ : ∃ n, G.rv a = .wg (site (late a)) n ∧ (∀ b, n.testBit b ↔ seen T b) := by
          simpa [base, he, hpartial] using hs
        exact ⟨site (late a), n, hrv, .inr rfl, hn⟩
    let done := n ||| 2 ^ bit a
    have hbits (b : Nat) : done.testBit b ↔ seen (insert a T) b := by
      simp only [done, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq, hn,
        seen, Finset.mem_insert, or_and_right, exists_or, exists_eq_left, or_comm]
    have hclose : done = mask ↔ full (insert a T) := by
      refine ⟨fun he b hb => (hbits b).1 (he.symm ▸ hb), fun hf => Nat.eq_of_testBit_eq fun b => ?_⟩
      apply Bool.eq_iff_iff.2
      refine ⟨fun hb => ?_, fun hb => (hbits b).2 (hf b hb)⟩
      obtain ⟨p, hp, rfl⟩ := (hbits b).1 hb
      exact hin p (Finset.insert_subset hm (fun p hp => (hT p hp).1) hp)
    let v' : Val := if done = mask then .wg 0 0 else .wg (site (late a)) done
    have hev : (Upd.wg (site (late a)) (bit a) mask).eval (G.rv a) = some v' := by
      rw [hrv, Upd.eval, ite_eq_left ⟨hsite, fun hb => hfresh ((hn _).1 hb)⟩]
    obtain ⟨t, q, k, v, he⟩ := ha a hm
    have hread : v = G.rv a := by simp [Exec.rv, he, Exec.acc?, Op.rv?]
    have hwrite : G.wv a = v' := by simp [Exec.wv, he, Exec.acc?, hread, hev]
    refine ⟨?_, ?_⟩
    · intro op hop
      simp only [Exec.acc?, he, Op.rmw_mapR, Option.mem_some_iff] at hop
      subst op
      simp [Op.defined, hread, hev]
    · rw [hwrite]
      by_cases hf : full (insert a T)
      · simp [base, hf, v', hclose.2 hf]
      · simp only [base, (Finset.insert_nonempty a T).ne_empty, hf, or_false, ite_false, v', ite_eq_right (mt hclose.1 hf)]
        exact ⟨done, rfl, hbits⟩
  have split : ∀ a, insert a (part (before a) (late a)) = part (insert a (before a)) (late a) := fun a => by
    simp only [part, Finset.filter_insert, ite_true]
  have hnext : ∀ a ∈ A, state (before a) (G.rv a) → state (insert a (before a)) (G.wv a) := by
    intro a hm hs
    have h2 := (hstep a hm hs).2
    rw [split] at h2
    refine ⟨late a, .inr ⟨a, Finset.mem_filter.2 ⟨Finset.mem_insert_self _ _, rfl⟩⟩, fun p hp => ?_, h2⟩
    rcases Finset.mem_insert.1 hp with rfl | hp
    · exact le_rfl
    · exact below a hm p hp
  have harr := hc.count h (P := state) hinit hnext
  refine ⟨fun a hm => (hstep a hm (harr a hm)).1, ?_⟩
  intro hcover w hm hlast
  have hs := (hstep w hm (harr w hm)).2
  have hf : full (insert w (part (before w) (late w))) := fun b hb => by
    obtain ⟨a, ham, hla, hba⟩ := hcover w hm b hb
    refine ⟨a, ?_, hba⟩
    by_cases haw : a = w
    · exact Finset.mem_insert.2 (.inl haw)
    have hco := h.wf.co_total a w (hc.rmw a ham).2.1 (hc.rmw w hm).2.1
      ⟨l, hinword ham, hinword hm⟩ haw
    exact Finset.mem_insert.2 (.inr (Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨ham, hco.resolve_right (hlast a)⟩, hla⟩))
  simpa [base, hf] using hs

end Lachesis.Exec
#print axioms Lachesis.Exec.register_rounds
