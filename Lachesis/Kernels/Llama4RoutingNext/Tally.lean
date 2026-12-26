import Proofs.Kit.Facts

/-! # A word that additions raise from a base -/

namespace Lachesis.Llama4RoutingNext
open Exec Classical

variable {I : Ids} [I.One] {E : Type} {G : Exec I E}

/-- The one kind of addition. -/
def plusOp (n : Nat) (v : Val) : Op Empty .thread := .rmw (.strong (.relaxed, .relaxed) .gpu) (.atom (.alu (.add 32)) [n] 4) (some .ret) v

/-- Among writes of one byte, one comes last. -/
theorem last_write (ha : G.Admitted) {S : Finset E} (hne : S.Nonempty) {l : I.Loc} (hS : ∀ a ∈ S, G.Writes a ∧ G.In a l) : ∃ p ∈ S, ∀ b ∈ S, b ≠ p → G.co b p := by
  obtain ⟨p, hp, hmax⟩ := S.exists_max_image (fun a => (S.filter (G.co · a)).card) hne
  refine ⟨p, hp, fun b hb hbp => ?_⟩
  refine (ha.wf.co_total b p (hS b hb).1 (hS p hp).1 ⟨l, (hS b hb).2, (hS p hp).2⟩ hbp).resolve_right fun h => ?_
  have := hmax b hb
  refine absurd (Finset.card_lt_card (s := S.filter (G.co · p)) (t := S.filter (G.co · b)) ⟨fun x hx => ?_, fun hs => ?_⟩) (by omega)
  · obtain ⟨hx, hxp⟩ := Finset.mem_filter.1 hx
    exact Finset.mem_filter.2 ⟨hx, ha.wf.co_trans _ _ _ hxp h ⟨l, (hS x hx).2, (hS b hb).2⟩⟩
  · exact ha.wf.co_irrefl p (Finset.mem_filter.1 (hs (Finset.mem_filter.2 ⟨hp, h⟩))).2

/-- **The additions `S` of `n` to the word `fp`**, whose other writes are before all of them or read by none, and which stands at `v0` before them. -/
structure Tally (G : Exec I E) (fp : List I.Loc) (S : Finset E) (n : E → Nat) (v0 : Nat) : Prop where
  len : fp.length = 4
  bits : ∀ l ∈ fp, (G.space l).bits = 8
  adds : ∀ a ∈ S, ∃ t r v, G.ev a = .own t r 0 (.acc ⟨fp, plusOp (n a) v⟩)
  old : ∀ a ∈ S, ∀ w l, G.rf w l a → w ∉ S → ∀ b ∈ S, G.co w b
  base : ∀ a ∈ S, (∀ w l, G.rf w l a → w ∉ S) → G.rv a = .num v0
  small : v0 < 2 ^ 32

namespace Tally
variable {fp : List I.Loc} {S : Finset E} {n : E → Nat} {v0 : Nat} (T : Tally G fp S n v0) (ha : G.Admitted)
include T ha

/-- What the additions before `a` make of the word. -/
noncomputable def sum (G : Exec I E) (S : Finset E) (n : E → Nat) (a : E) : Nat := ∑ b ∈ S.filter (G.co · a), n b

omit ha in
theorem facts {a : E} (h : a ∈ S) : G.Reads a ∧ G.Writes a ∧ G.fp a = fp ∧ ∀ m, G.rv a = .num m → G.wv a = .num ((m + n a) % 2 ^ 32) := by
  obtain ⟨t, r, v, he⟩ := T.adds a h
  refine ⟨by simp [Exec.Reads, Exec.acc?, he, plusOp, Op.reads], by simp [Exec.Writes, Exec.acc?, he, plusOp, Op.writes], by simp [Exec.fp, he, Ev.fp], fun m hm => ?_⟩
  have : v = .num m := by simpa [Exec.rv, Exec.acc?, he, plusOp, Op.rv?] using hm
  subst this
  have : (Upd.atom (.alu (.add 32)) [n a] 4).eval (.num m) = some (.num ((m + n a) % 2 ^ 32)) := by
    simp only [Upd.eval, AtomOp.apply, AluOp.apply, Option.some.injEq, Val.num.injEq]; omega
  simp [Exec.wv, he, Exec.acc?, plusOp, this]

omit ha in
theorem atomic {a b : E} (h : a ∈ S) (h' : b ∈ S) : G.AtomicWith a b := by
  obtain ⟨t, r, v, he⟩ := T.adds a h
  obtain ⟨t', r', v', he'⟩ := T.adds b h'
  exact .inl (.of_acc he he' (.inr ⟨by simp [Exec.ScopeIncludes, Exec.scope?, Exec.acc?, he, plusOp, Op.scope?], by simp [Exec.ScopeIncludes, Exec.scope?, Exec.acc?, he', plusOp, Op.scope?]⟩) (by simp [plusOp]) (by simp [plusOp]))

omit ha in
theorem mem {a : E} (h : a ∈ S) {l : I.Loc} : G.In a l ↔ l ∈ fp := by change l ∈ G.fp a ↔ _; rw [(T.facts h).2.2.1]

theorem total {a b : E} (h : a ∈ S) (h' : b ∈ S) (hne : a ≠ b) : G.co a b ∨ G.co b a := by
  obtain ⟨l, hl⟩ := List.exists_mem_of_ne_nil fp (by intro e; have := T.len; simp [e] at this)
  exact ha.wf.co_total a b (T.facts h).2.1 (T.facts h').2.1 ⟨l, (T.mem h).2 hl, (T.mem h').2 hl⟩ hne

theorem trans {a b c : E} (h : a ∈ S) (h' : c ∈ S) (h1 : G.co a b) (h2 : G.co b c) : G.co a c := by
  obtain ⟨l, hl⟩ := List.exists_mem_of_ne_nil fp (by intro e; have := T.len; simp [e] at this)
  exact ha.wf.co_trans a b c h1 h2 ⟨l, (T.mem h).2 hl, (T.mem h').2 hl⟩

/-- A read of the whole word that has the additions `R` behind it, `p` the last, returns what `p` wrote. -/
theorem read_from {r p : E} (hr : G.Reads r) (hfp : G.fp r = fp) (hp : p ∈ S) (hall : ∀ w l, G.rf w l r → w = p) {m : Nat} (hm : G.rv p = .num m) : G.rv r = .num ((m + n p) % 2 ^ 32) := by
  obtain ⟨-, -, hpf, hw⟩ := T.facts hp
  rw [← hw m hm]
  refine ha.rv_eq hr (fun l hl => ?_) (by rw [hpf, hfp]) (.inr ⟨_, 8, hw m hm, fun l hl => T.bits l (hfp ▸ hl), by rw [hfp, T.len]; exact Nat.mod_lt _ (by norm_num)⟩)
  obtain ⟨w, hrf⟩ := ha.wf.rf_total r l hr hl
  rw [← hall w l hrf]; exact hrf

/-- **Each addition reads the sum of those before it.** -/
theorem value : ∀ a ∈ S, G.rv a = .num ((v0 + sum G S n a) % 2 ^ 32) := by
  suffices H : ∀ m, ∀ a ∈ S, (S.filter (G.co · a)).card = m → G.rv a = .num ((v0 + sum G S n a) % 2 ^ 32) from fun a h => H _ a h rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro a h hm
  obtain ⟨hr, hw, hf, -⟩ := T.facts h
  -- a source among the additions is the last before `a`
  have src {w l} (hrf : G.rf w l a) (hwS : w ∈ S) : G.co w a ∧ ∀ b ∈ S, G.co b a → b = w ∨ G.co b w := by
    obtain ⟨hco, hat⟩ := ha.rmw_source hrf hw
    refine ⟨hco, fun b hb hba => ?_⟩
    by_contra hn
    rw [not_or] at hn
    exact hat b (T.atomic hb h) ⟨(T.total ha hb hwS hn.1).resolve_left hn.2, hba⟩
  have none {w l} (hrf : G.rf w l a) (hwS : w ∉ S) : ∀ b ∈ S, ¬G.co b a := fun b hb hba =>
    (ha.rmw_source hrf hw).2 b (T.atomic hb h) ⟨T.old a h w l hrf hwS b hb, hba⟩
  by_cases hex : ∃ w l, G.rf w l a ∧ w ∈ S
  · obtain ⟨p, l, hrf, hp⟩ := hex
    obtain ⟨hpa, hpl⟩ := src hrf hp
    have hall : ∀ w l, G.rf w l a → w = p := fun w l hrf' => by
      by_cases hwS : w ∈ S
      · obtain ⟨h1, h2⟩ := src hrf' hwS
        rcases h2 p hp hpa with rfl | h2
        · rfl
        · rcases hpl w hwS h1 with rfl | h3
          · rfl
          · exact (ha.co_cycle h2 h3).elim
      · exact (none hrf' hwS p hp hpa).elim
    have hins : S.filter (G.co · a) = insert p (S.filter (G.co · p)) := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨hb, hba⟩
        exact (hpl b hb hba).imp_right fun h => ⟨hb, h⟩
      · rintro (rfl | ⟨hb, hbp⟩)
        · exact ⟨hp, hpa⟩
        · exact ⟨hb, T.trans ha hb h hbp hpa⟩
    have hnm : p ∉ S.filter (G.co · p) := fun hm => ha.wf.co_irrefl p (Finset.mem_filter.1 hm).2
    have hcard : (S.filter (G.co · a)).card = (S.filter (G.co · p)).card + 1 := by rw [hins, Finset.card_insert_of_notMem hnm]
    rw [T.read_from ha hr hf hp hall (ih _ (by omega) p hp rfl)]
    have : sum G S n a = n p + sum G S n p := by unfold sum; rw [hins, Finset.sum_insert hnm]
    rw [this]; congr 1; omega
  · have hall : ∀ w l, G.rf w l a → w ∉ S := fun w l h1 h2 => hex ⟨w, l, h1, h2⟩
    rw [T.base a h hall]
    obtain ⟨l, hl⟩ := List.exists_mem_of_ne_nil fp (by intro e; have := T.len; simp [e] at this)
    obtain ⟨w, hrf⟩ := ha.wf.rf_total a l hr ((T.mem h).2 hl)
    have : sum G S n a = 0 := by
      unfold sum
      rw [Finset.filter_eq_empty_iff.2 fun b hb => none hrf (hall w l hrf) b hb, Finset.sum_empty]
    rw [this, Nat.add_zero, Nat.mod_eq_of_lt T.small]

/-- The last of them reads the sum of the others. -/
theorem sum_last {p : E} (hp : p ∈ S) (last : ∀ b ∈ S, b ≠ p → G.co b p) : ∑ b ∈ S, n b = n p + sum G S n p := by
  have : S = insert p (S.filter (G.co · p)) := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_insert]
    exact ⟨fun hb => (Classical.em (b = p)).imp_right fun h => ⟨hb, last b hb h⟩, fun h => h.elim (fun h => h ▸ hp) (·.1)⟩
  have hn : p ∉ S.filter (G.co · p) := fun hm => ha.wf.co_irrefl p (Finset.mem_filter.1 hm).2
  conv_lhs => rw [this]
  rw [Finset.sum_insert hn, sum]

/-- The last of them writes the whole sum. -/
theorem written {p : E} (hp : p ∈ S) (last : ∀ b ∈ S, b ≠ p → G.co b p) : G.wv p = .num ((v0 + ∑ b ∈ S, n b) % 2 ^ 32) := by
  rw [(T.facts hp).2.2.2 _ (T.value ha p hp), T.sum_last ha hp last]; congr 1; omega

theorem last (hne : S.Nonempty) : ∃ p ∈ S, ∀ b ∈ S, b ≠ p → G.co b p := by
  obtain ⟨l, hl⟩ := List.exists_mem_of_ne_nil fp (by intro e; have := T.len; simp [e] at this)
  exact last_write ha hne fun a h => ⟨(T.facts h).2.1, (T.mem h).2 hl⟩

/-- **A read after them all returns the whole sum.** -/
theorem read {r : E} (hr : G.Reads r) (hfp : G.fp r = fp) (hrS : r ∉ S) (hne : S.Nonempty) (hc : ∀ a ∈ S, G.Cause a r)
    (hsrc : ∀ w l, G.rf w l r → w ∈ S ∨ ∀ b ∈ S, G.co w b) : G.rv r = .num ((v0 + ∑ b ∈ S, n b) % 2 ^ 32) := by
  obtain ⟨p, hp, last⟩ := T.last ha hne
  have hall : ∀ w l, G.rf w l r → w = p := fun w l hrf => by
    by_contra hwp
    have hl : l ∈ fp := by have := (ha.wf.rf_wf w l r hrf).2.2.2; rwa [Exec.In, hfp] at this
    have hco := ha.co_of_cause_rf hrf (T.facts hp).2.1 ((T.mem hp).2 hl) (Ne.symm hwp) (fun e => hrS (e ▸ hp)) (hc p hp)
    rcases hsrc w l hrf with h | h
    · exact ha.co_cycle hco (last w h hwp)
    · exact ha.co_cycle hco (h p hp)
  rw [T.read_from ha hr hfp hp hall (T.value ha p hp), T.sum_last ha hp last]; congr 1; omega

/-- An addition after another reads at least what that one made. -/
theorem sum_le {a b : E} (h : a ∈ S) (h' : b ∈ S) (hab : G.co a b) : sum G S n a + n a ≤ sum G S n b := by
  have hn : a ∉ S.filter (G.co · a) := fun hm => ha.wf.co_irrefl a (Finset.mem_filter.1 hm).2
  unfold sum
  rw [Nat.add_comm, ← Finset.sum_insert hn]
  refine Finset.sum_le_sum_of_subset fun x hx => ?_
  rcases Finset.mem_insert.1 hx with rfl | hx
  · exact Finset.mem_filter.2 ⟨h, hab⟩
  · obtain ⟨hx, hxa⟩ := Finset.mem_filter.1 hx
    exact Finset.mem_filter.2 ⟨hx, T.trans ha hx h' hxa hab⟩

theorem sum_top {a : E} (h : a ∈ S) : sum G S n a + n a ≤ ∑ b ∈ S, n b := by
  have hn : a ∉ S.filter (G.co · a) := fun hm => ha.wf.co_irrefl a (Finset.mem_filter.1 hm).2
  unfold sum
  rw [Nat.add_comm, ← Finset.sum_insert hn]
  exact Finset.sum_le_sum_of_subset fun x hx => (Finset.mem_insert.1 hx).elim (fun h' => h' ▸ h) fun h => (Finset.mem_filter.1 h).1
end Tally
#print axioms Tally.read
end Lachesis.Llama4RoutingNext
