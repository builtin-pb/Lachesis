import Kernels.MegaMoeEightGpus.BetweenKnown

/-! # What a read of one of the rank's own words finds: what the calls before have left, or a write of its launch -/

namespace Lachesis.MegaMoeEightGpus
open Front Exec

variable {k : Job} {C : Calls} {W : World k C}
namespace World

theorem mine_iff {e : W.E} : W.Mine e ↔ W.X.Of k.κ.val e := by
  constructor
  · rintro ⟨t, ht⟩; exact ⟨_, ht, rfl⟩
  · rintro ⟨⟨κ, t⟩, ht, hk⟩
    obtain rfl : κ = k.κ := Fin.ext hk
    exact ⟨t, ht⟩

/-- **A read of a private byte of the rank's** has it from the launch itself, or from a write older than all of the launch's, which has left what stood there. -/
theorem stands_old (U : W.X.Each Uses) {o n v b : Nat} (O : Stands W o n v) (hb : b < n) (ho : ¬Shared (o + b)) {a w : W.E} (ha : W.Mine a) (hw : W.H.rf w (buf k (o + b)) a) :
    W.Mine w ∨ LeavesAt W.X w (buf k (o + b)) (v / 256 ^ b % 256) ∧ ∀ x, W.Mine x → W.H.Writes x → W.H.In x (buf k (o + b)) → W.H.co w x := by
  have hr : k.r < 8 := W.set.gpu
  have oa := mine_iff.1 ha
  have hkc := kernel_call (j := k.j) hr
  have hk := W.set.number
  obtain ⟨z, hz⟩ := O b hb
  by_cases hm : W.Mine w
  · exact .inl hm
  obtain ⟨g1, ra, g3, la⟩ := W.ha.wf.rf_wf w _ a hw
  obtain ⟨pa, ta, -⟩ := (U k.κ W.set ⟨a, ha⟩).plain (e := a) ha (.inl ra) la
  have key : w = z := by
    have ne : a ≠ z := by
      rintro rfl
      rcases hz.old with i | ⟨n', a', -, d⟩
      · exact oa.not_init i
      · have := oa.unique a'; subst this; rw [hk, hkc.1] at d; omega
    rcases hz.read_after hw ne (hz.seen oa (by rw [hk]; exact hkc.2) (by rw [hk, hkc.1]) (no_start la) pa ta) with e | ⟨n', a', c, d⟩
    · exact e
    exfalso
    have iw := a'.not_init
    obtain ⟨i, hi⟩ := (Run.mine_only U hr ho w g1 g3).resolve_left iw
    obtain rfl := a'.unique hi
    rw [(kernel_call hr).1] at d
    rcases Nat.lt_or_eq_of_le d with lt | e
    · obtain ⟨κ', hκ'⟩ := hi.fin
      have mw := (Run.mine_iff (h := W.X.ksetup hκ' hr)).2 (hκ' ▸ hi)
      have pw := ((U κ' _ ⟨w, mw⟩).plain mw (.inr g1) g3).1
      exact W.ha.not_cause_rf hw (Run.cause oa a' (by rw [hk]; exact Run.earlier hr lt) (no_start g3) pw g1.proxy_ne)
    · exact hm (mine_iff.2 (by rw [hk, e]; exact a'))
  subst key
  refine .inr ⟨hz.leaves, fun x hx wx ix => ?_⟩
  exact hz.next (mine_iff.1 hx) (by rw [hk]; exact hkc.2) (by rw [hk, hkc.1]) wx ix ((U k.κ W.set ⟨x, hx⟩).plain hx (.inr wx) ix).1

/-- **A read of a private byte of the rank's** has it from the launch itself, or finds what stood there when the call began. -/
theorem stands_read (U : W.X.Each Uses) {o n v b : Nat} (O : Stands W o n v) (hb : b < n) (ho : ¬Shared (o + b)) {a : W.E} (ha : W.Mine a) (ra : W.H.Reads a) (la : W.H.In a (buf k (o + b))) :
    ∃ w, W.H.rf w (buf k (o + b)) a ∧ (W.Mine w ∨ ¬W.Mine w ∧ LeavesAt W.X w (buf k (o + b)) (v / 256 ^ b % 256) ∧ ∀ {N i : Nat}, W.H.rv a = .num N → (W.H.fp a)[i]? = some (buf k (o + b)) → N / 256 ^ i % 256 = v / 256 ^ b % 256) := by
  obtain ⟨w, hw⟩ := W.ha.wf.rf_total a _ ra la
  refine ⟨w, hw, ?_⟩
  by_cases hm : W.Mine w
  · exact .inl hm
  obtain ⟨lv, -⟩ := (stands_old U O hb ho ha hw).resolve_left hm
  exact .inr ⟨hm, lv, fun hN hi => lv.read (by rw [show W.H.space (buf k (o + b)) = .global from space_global _]; rfl) hw hN hi⟩

/-- **What the launch reads of a private word, where it has not written it**, is what stood there when the call began. -/
theorem stands_value (U : W.X.Each Uses) {o n v : Nat} (O : Stands W o n v) (ho : ∀ b < n, ¬Shared (o + b)) {r : W.E} (hm : W.Mine r) (hr : W.H.Reads r) (hf : W.H.fp r = wordAt k.r o n) (h0 : ∀ w l, W.H.rf w l r → ¬W.Mine w) : W.H.rv r = .num (v % 256 ^ n) := by
  have src : ∀ b < n, ∃ w, W.H.rf w (buf k (o + b)) r ∧ LeavesAt W.X w (buf k (o + b)) (v / 256 ^ b % 256) ∧ ∀ {N i : Nat}, W.H.rv r = .num N → (W.H.fp r)[i]? = some (buf k (o + b)) → N / 256 ^ i % 256 = v / 256 ^ b % 256 := fun b hb => by
    obtain ⟨w, h1, h2 | ⟨-, h2⟩⟩ := stands_read U O hb (ho b hb) hm hr (by rw [Exec.In, hf]; exact mem_word.2 ⟨b, hb, rfl⟩)
    exacts [(h0 _ _ h1 h2).elim, ⟨w, h1, h2⟩]
  obtain ⟨N, hN⟩ := (W.ha.wf.rv_wf r hr).number fun w l hw => by
    obtain ⟨-, -, -, g4⟩ := W.ha.wf.rf_wf w l r hw
    rw [Exec.In, hf] at g4
    obtain ⟨b, hb, rfl⟩ := mem_word.1 g4
    obtain ⟨z, h1, hz, -⟩ := src b hb
    obtain rfl := W.ha.wf.rf_unique _ _ _ _ hw h1
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hz.2.1
    have := hz.2.2 j hj
    cases hv : W.H.wv w <;> rw [hv] at this <;> first | rfl | cases this
  have lt : N < 256 ^ n := by
    have := W.ha.rv_num_lt hr hN
    rw [hf, width_sum (k := 8) fun l hl => Run.space_word l hl, word_length] at this
    calc N < 2 ^ (8 * n) := this
      _ = 256 ^ n := by rw [pow_mul]; rfl
  rw [hN, digits_eq lt fun b hb => ?_]
  obtain ⟨w, -, -, h⟩ := src b hb
  exact h hN (by rw [hf, wordAt, List.getElem?_map, List.getElem?_range hb]; rfl)

/-- **Another launch's write of a private byte** comes before all that the launch writes there, or after. -/
theorem other_write (U : W.X.Each Uses) {o : Nat} (ho : ¬Shared o) {w : W.E} (hw : W.H.Writes w) (hl : W.H.In w (buf k o)) (hm : ¬W.Mine w) :
    (∀ a, W.Mine a → W.H.Writes a → W.H.In a (buf k o) → W.H.co w a) ∨ ∀ a, W.Mine a → W.H.Writes a → W.H.In a (buf k o) → W.H.co a w := by
  have hr : k.r < 8 := W.set.gpu
  have hk := W.set.number
  have plain : ∀ {e : W.E} {n : Nat}, W.X.Of (kernel n k.r) e → W.H.Writes e → W.H.In e (buf k o) → W.H.Plain e := fun {e n} h1 h2 h3 => by
    obtain ⟨κ', hκ'⟩ := h1.fin
    have mw := (Run.mine_iff (h := W.X.ksetup hκ' hr)).2 (hκ' ▸ h1)
    exact ((U κ' _ ⟨e, mw⟩).plain mw (.inr h2) h3).1
  rcases Run.mine_only U hr ho w hw hl with i | ⟨i, hi⟩
  · exact .inl fun a ha h1 h2 => W.ha.wf.co_init w a i h1 ⟨_, hl, h2⟩ fun e => hm (e ▸ ha)
  · have oa : ∀ {a}, W.Mine a → W.X.Of (kernel k.j k.r) a := fun h => hk ▸ mine_iff.1 h
    rcases Nat.lt_trichotomy i k.j with h | rfl | h
    · exact .inl fun a ha h1 h2 => co_of (Run.cause hi (oa ha) (Run.earlier hr h) (no_start h2) (plain (oa ha) h1 h2) h1.proxy_ne) hw h1 hl h2 fun e => hm (e ▸ ha)
    · exact (hm (mine_iff.2 (hk ▸ hi))).elim
    · exact .inr fun a ha h1 h2 => co_of (Run.cause (oa ha) hi (Run.earlier hr h) (no_start hl) (plain hi hw hl) hw.proxy_ne) h1 hw h2 hl fun e => hm (e ▸ ha)
end World
end Lachesis.MegaMoeEightGpus
