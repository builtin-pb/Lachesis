import Proofs.Kit.Facts

/-! # One setmaxnreg round in any order of arrival -/

namespace Lachesis.Exec

/-- Each participating thread joins at the same line at most once. Every update is defined and when participation is complete the last update closes the round. -/
theorem register_round {I : Ids} {E : Type} {G : Exec I E} (h : G.Admitted) {l : I.Loc} [I.Lone l] {A : Finset E}
    {site mask : Nat} {bit : E → Nat}
    (hi : ∀ w, G.IsInit w → G.In w l → G.wv w = .wg 0 0)
    (hw : ∀ w, G.Writes w → G.In w l → G.IsInit w ∨ w ∈ A)
    (ha : ∀ a ∈ A, ∃ t q k v, G.ev a = .own t q k (.acc ⟨[l], .rmw .weak (.wg site (bit a) mask) none v⟩))
    (hin : ∀ a ∈ A, mask.testBit (bit a))
    (hu : Set.InjOn bit ↑A) :
    (∀ a ∈ A, ∀ op ∈ G.acc? a, op.2.defined) ∧
    ((∀ b, mask.testBit b → ∃ a ∈ A, bit a = b) → ∀ w ∈ A, (∀ w', ¬G.co w w') → G.wv w = .wg 0 0) := by
  classical
  have hc : G.CountedFp [l] A := CountedFp.of_word h hw fun a hm => by
    obtain ⟨t, q, k, v, he⟩ := ha a hm
    refine ⟨t, q, k, .weak, .wg site (bit a) mask, v, he, rfl, ?_⟩
    intro v'
    cases v' <;> simp [Upd.eval]
    split_ifs <;> simp
  have hinword {a} (hm : a ∈ A) : G.In a l := (hc.mem_fp hm).2 (List.mem_singleton_self l)
  let before (a : E) := A.filter (G.co · a)
  let seen (S : Finset E) (b : Nat) := ∃ p ∈ S, bit p = b
  let full (S : Finset E) := ∀ b, mask.testBit b → seen S b
  let state (S : Finset E) (v : Val) : Prop :=
    if S = ∅ ∨ full S then v = .wg 0 0
    else ∃ n, v = .wg site n ∧ ∀ b, n.testBit b ↔ seen S b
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
    simp [state, hrv, hwv]
  have hstep : ∀ a ∈ A, state (before a) (G.rv a) →
      (∀ op ∈ G.acc? a, op.2.defined) ∧ state (insert a (before a)) (G.wv a) := by
    intro a hm hs
    have hfresh : ¬seen (before a) (bit a) := by
      rintro ⟨p, hp, hb⟩
      obtain ⟨hpA, hpa⟩ := Finset.mem_filter.1 hp
      have he : p = a := hu hpA hm hb
      exact h.wf.co_irrefl a (he ▸ hpa)
    have hpartial : ¬full (before a) := fun hf => hfresh (hf _ (hin a hm))
    obtain ⟨s, n, hrv, hsite, hn⟩ : ∃ s n, G.rv a = .wg s n ∧ (n = 0 ∨ s = site) ∧
        (∀ b, n.testBit b ↔ seen (before a) b) := by
      by_cases he : before a = ∅
      · exact ⟨0, 0, by simpa [state, he] using hs, .inl rfl, by simp [seen, he]⟩
      · obtain ⟨n, hrv, hn⟩ : ∃ n, G.rv a = .wg site n ∧ (∀ b, n.testBit b ↔ seen (before a) b) := by
          simpa [state, he, hpartial] using hs
        exact ⟨site, n, hrv, .inr rfl, hn⟩
    let done := n ||| 2 ^ bit a
    have hbits (b : Nat) : done.testBit b ↔ seen (insert a (before a)) b := by
      simp only [done, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq, hn,
        seen, Finset.mem_insert, or_and_right, exists_or, exists_eq_left, or_comm]
    have hclose : done = mask ↔ full (insert a (before a)) := by
      refine ⟨fun he b hb => (hbits b).1 (he.symm ▸ hb), fun hf => Nat.eq_of_testBit_eq fun b => ?_⟩
      apply Bool.eq_iff_iff.2
      refine ⟨fun hb => ?_, fun hb => (hbits b).2 (hf b hb)⟩
      obtain ⟨p, hp, rfl⟩ := (hbits b).1 hb
      exact hin p (Finset.insert_subset hm (Finset.filter_subset _ _) hp)
    let v' : Val := if done = mask then .wg 0 0 else .wg site done
    have hev : (Upd.wg site (bit a) mask).eval (G.rv a) = some v' := by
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
      by_cases hf : full (insert a (before a))
      · simp [state, hf, v', hclose.2 hf]
      · simp only [state, Finset.insert_ne_empty, hf, or_false, ite_false, v', ite_eq_right (mt hclose.1 hf)]
        exact ⟨done, rfl, hbits⟩
  have harr := hc.count h (P := state) hinit fun a hm hs => (hstep a hm hs).2
  refine ⟨fun a hm => (hstep a hm (harr a hm)).1, ?_⟩
  intro hcover w hm hlast
  have he : insert w (before w) = A := by
    apply Finset.Subset.antisymm (Finset.insert_subset hm (Finset.filter_subset _ _))
    intro a ham
    by_cases haw : a = w
    · exact Finset.mem_insert.2 (.inl haw)
    have hco := h.wf.co_total a w (hc.rmw a ham).2.1 (hc.rmw w hm).2.1
      ⟨l, hinword ham, hinword hm⟩ haw
    exact Finset.mem_insert.2 (.inr (Finset.mem_filter.2 ⟨ham, hco.resolve_right (hlast a)⟩))
  have hs := (hstep w hm (harr w hm)).2
  rw [he] at hs
  have hf : full A := hcover
  simpa [state, hf] using hs

#print axioms register_round

end Lachesis.Exec
