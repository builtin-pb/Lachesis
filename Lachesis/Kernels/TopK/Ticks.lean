import Kernels.TopK.Memo

/-! # The atomics on a word stand in one line -/

namespace Lachesis.TopK
open Front Exec Classical

/-- One kind of atomic. -/
def atomOp (o : AtomOp) (a : Nat) (v : Val) : Op Empty .thread := .rmw (.strong (.relaxed, .relaxed) .gpu) (.atom o [a] 4) (some .ret) v

def numOf : Val → Nat | .num n => n | _ => 0

theorem Chain.snoc {op a} : ∀ {L v z}, Chain v L z → Chain v (L ++ [(op, a, z)]) (op.apply z [a] % 2 ^ 32)
  | [], v, z, h => by obtain rfl := h; exact ⟨rfl, rfl⟩
  | (o, b, x) :: L, v, z, ⟨h1, h2⟩ => ⟨h1, Chain.snoc h2⟩

theorem Chain.append : ∀ {L L' v y z}, Chain v L y → Chain y L' z → Chain v (L ++ L') z
  | [], _, _, _, _, h, h' => by obtain rfl := h; exact h'
  | (_, _, _) :: _, _, _, _, _, ⟨h1, h2⟩, h' => ⟨h1, Chain.append h2 h'⟩

variable {k : KLaunch} {E : Type} {G : Exec (ids (Thread k) Nat Nat Loc) E}

/-- **The atomics `S` on the word `fp`**, whose other writes are before all of them or read by none, and which stands at `v0` before them. -/
structure InLine (G : Exec (ids (Thread k) Nat Nat Loc) E) (fp : Fp) (S : Finset E) (D : E → AtomOp × Nat) (v0 : Nat) : Prop where
  len : fp.length = 4
  bits : ∀ l ∈ fp, (G.space l).bits = 8
  ops : ∀ a ∈ S, ∃ t r v, G.ev a = .own t r 0 (.acc ⟨fp, atomOp (D a).1 (D a).2 v⟩)
  old : ∀ a ∈ S, ∀ w l, G.rf w l a → w ∉ S → ∀ b ∈ S, G.co w b
  base : ∀ a ∈ S, (∀ w l, G.rf w l a → w ∉ S) → G.rv a = .num v0
  small : v0 < 2 ^ 32

namespace InLine
variable {fp : Fp} {S : Finset E} {D : E → AtomOp × Nat} {v0 : Nat} (T : InLine G fp S D v0) (ha : G.Admitted)
include T ha

/-- An atomic's entry. -/
noncomputable def entry (G : Exec (ids (Thread k) Nat Nat Loc) E) (D : E → AtomOp × Nat) (a : E) : AtomOp × Nat × Nat := ((D a).1, (D a).2, numOf (G.rv a))

omit ha in
theorem facts {a : E} (h : a ∈ S) : G.Reads a ∧ G.Writes a ∧ G.fp a = fp ∧ ∀ m, m < 2 ^ 32 → G.rv a = .num m → G.wv a = .num ((D a).1.apply m [(D a).2] % 2 ^ 32) := by
  obtain ⟨t, r, v, he⟩ := T.ops a h
  refine ⟨by simp [Exec.Reads, Exec.acc?, he, atomOp, Op.reads], by simp [Exec.Writes, Exec.acc?, he, atomOp, Op.writes], by simp [Exec.fp, he, Ev.fp], fun m hlt hm => ?_⟩
  have : v = .num m := by simpa [Exec.rv, Exec.acc?, he, atomOp, Op.rv?] using hm
  subst this
  have : (Upd.atom (D a).1 [(D a).2] 4).eval (.num m) = some (.num ((D a).1.apply m [(D a).2] % 2 ^ 32)) := by
    simp only [Upd.eval, Option.some.injEq, Val.num.injEq, show 8 * 4 = 32 from rfl, Nat.mod_eq_of_lt hlt]
  simp [Exec.wv, he, Exec.acc?, atomOp, this]

omit ha in
theorem atomic {a b : E} (h : a ∈ S) (h' : b ∈ S) : G.AtomicWith a b := by
  obtain ⟨t, r, v, he⟩ := T.ops a h
  obtain ⟨t', r', v', he'⟩ := T.ops b h'
  exact .inl (.of_acc he he' (.inr ⟨by simp [Exec.ScopeIncludes, Exec.scope?, Exec.acc?, he, atomOp, Op.scope?, Exec.deviceOf], by simp [Exec.ScopeIncludes, Exec.scope?, Exec.acc?, he', atomOp, Op.scope?, Exec.deviceOf]⟩) (by simp [atomOp]) (by simp [atomOp]))

omit ha in
theorem mem {a : E} (h : a ∈ S) {l : Loc} : G.In a l ↔ l ∈ fp := by change l ∈ G.fp a ↔ _; rw [(T.facts h).2.2.1]

omit ha in
theorem ex : ∃ l, l ∈ fp := List.exists_mem_of_ne_nil fp (by intro e; have := T.len; simp [e] at this)

theorem total {a b : E} (h : a ∈ S) (h' : b ∈ S) (hne : a ≠ b) : G.co a b ∨ G.co b a := by
  obtain ⟨l, hl⟩ := T.ex
  exact ha.wf.co_total a b (T.facts h).2.1 (T.facts h').2.1 ⟨l, (T.mem h).2 hl, (T.mem h').2 hl⟩ hne

theorem trans {a b c : E} (h : a ∈ S) (h' : c ∈ S) (h1 : G.co a b) (h2 : G.co b c) : G.co a c := by
  obtain ⟨l, hl⟩ := T.ex
  exact ha.wf.co_trans a b c h1 h2 ⟨l, (T.mem h).2 hl, (T.mem h').2 hl⟩

theorem read_from {r p : E} (hr : G.Reads r) (hfp : G.fp r = fp) (hp : p ∈ S) (hall : ∀ w l, G.rf w l r → w = p) {m : Nat} (hlt : m < 2 ^ 32) (hm : G.rv p = .num m) : G.rv r = .num ((D p).1.apply m [(D p).2] % 2 ^ 32) := by
  obtain ⟨-, -, hpf, hw⟩ := T.facts hp
  rw [← hw m hlt hm]
  refine ha.rv_eq hr (fun l hl => ?_) (by rw [hpf, hfp]) (.inr ⟨_, 8, hw m hlt hm, fun l hl => T.bits l (hfp ▸ hl), by rw [hfp, T.len]; exact Nat.mod_lt _ (by norm_num)⟩)
  obtain ⟨w, hrf⟩ := ha.wf.rf_total r l hr hl
  rw [← hall w l hrf]; exact hrf

/-- A source among the atomics is the last before. -/
theorem src {a w : E} {l : Loc} (h : a ∈ S) (hrf : G.rf w l a) (hwS : w ∈ S) : G.co w a ∧ ∀ b ∈ S, G.co b a → b = w ∨ G.co b w := by
  obtain ⟨hco, hat⟩ := ha.rmw_source hrf (T.facts h).2.1
  refine ⟨hco, fun b hb hba => ?_⟩
  by_contra hn
  rw [not_or] at hn
  exact hat b (T.atomic hb h) ⟨(T.total ha hb hwS hn.1).resolve_left hn.2, hba⟩

theorem none {a w : E} {l : Loc} (h : a ∈ S) (hrf : G.rf w l a) (hwS : w ∉ S) : ∀ b ∈ S, ¬G.co b a := fun b hb hba =>
  (ha.rmw_source hrf (T.facts h).2.1).2 b (T.atomic hb h) ⟨T.old a h w l hrf hwS b hb, hba⟩

theorem pred_insert {a p : E} {l : Loc} (h : a ∈ S) (hrf : G.rf p l a) (hp : p ∈ S) : S.filter (G.co · a) = insert p (S.filter (G.co · p)) ∧ p ∉ S.filter (G.co · p) := by
  obtain ⟨hpa, hpl⟩ := T.src ha h hrf hp
  refine ⟨?_, fun hm => ha.wf.co_irrefl p (Finset.mem_filter.1 hm).2⟩
  ext b
  simp only [Finset.mem_filter, Finset.mem_insert]
  constructor
  · rintro ⟨hb, hba⟩
    exact (hpl b hb hba).imp_right fun h => ⟨hb, h⟩
  · rintro (rfl | ⟨hb, hbp⟩)
    · exact ⟨hp, hpa⟩
    · exact ⟨hb, T.trans ha hb h hbp hpa⟩

/-- **Each reads what those before it make of the word.** -/
theorem value : ∀ a ∈ S, ∃ x L, G.rv a = .num x ∧ x < 2 ^ 32 ∧ L.Perm ((S.filter (G.co · a)).toList.map (entry G D)) ∧ Chain v0 L x := by
  suffices H : ∀ m, ∀ a ∈ S, (S.filter (G.co · a)).card = m → ∃ x L, G.rv a = .num x ∧ x < 2 ^ 32 ∧ L.Perm ((S.filter (G.co · a)).toList.map (entry G D)) ∧ Chain v0 L x from fun a h => H _ a h rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro a h hm
  obtain ⟨hr, hw, hf, -⟩ := T.facts h
  by_cases hex : ∃ w l, G.rf w l a ∧ w ∈ S
  · obtain ⟨p, l, hrf, hp⟩ := hex
    obtain ⟨hpa, hpl⟩ := T.src ha h hrf hp
    have hall : ∀ w l, G.rf w l a → w = p := fun w l hrf' => by
      by_cases hwS : w ∈ S
      · obtain ⟨h1, h2⟩ := T.src ha h hrf' hwS
        rcases h2 p hp hpa with rfl | h2
        · rfl
        · rcases hpl w hwS h1 with rfl | h3
          · rfl
          · exact (ha.co_cycle h2 h3).elim
      · exact (T.none ha h hrf' hwS p hp hpa).elim
    obtain ⟨hins, hnm⟩ := T.pred_insert ha h hrf hp
    have hcard : (S.filter (G.co · a)).card = (S.filter (G.co · p)).card + 1 := by rw [hins, Finset.card_insert_of_notMem hnm]
    obtain ⟨x, L, hx, hlt, hL, hch⟩ := ih _ (by omega) p hp rfl
    refine ⟨_, L ++ [((D p).1, (D p).2, x)], T.read_from ha hr hf hp hall hlt hx, Nat.mod_lt _ (by norm_num), ?_, hch.snoc⟩
    rw [hins]
    refine List.Perm.trans ?_ ((Finset.toList_insert hnm).map (entry G D)).symm
    rw [List.map_cons]
    refine (List.perm_append_singleton _ _).trans ?_
    rw [show entry G D p = ((D p).1, (D p).2, x) by simp [entry, hx, numOf]]
    exact hL.cons _
  · have hall : ∀ w l, G.rf w l a → w ∉ S := fun w l h1 h2 => hex ⟨w, l, h1, h2⟩
    refine ⟨v0, [], T.base a h hall, T.small, ?_, rfl⟩
    obtain ⟨l, hl⟩ := T.ex
    obtain ⟨w, hrf⟩ := ha.wf.rf_total a l hr ((T.mem h).2 hl)
    rw [Finset.filter_eq_empty_iff.2 fun b hb => T.none ha h hrf (hall w l hrf) b hb]; simp

/-- **All of them**, and the last one's result. -/
theorem all : ∃ z L, L.Perm (S.toList.map (entry G D)) ∧ Chain v0 L z ∧ z < 2 ^ 32 ∧ (S.Nonempty → ∃ p ∈ S, (∀ b ∈ S, b ≠ p → G.co b p) ∧ G.wv p = .num z) := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact ⟨v0, [], by simp, rfl, T.small, fun h => by simp at h⟩
  obtain ⟨p, hp, hmax⟩ := S.exists_max_image (fun a => (S.filter (G.co · a)).card) hne
  have last : ∀ b ∈ S, b ≠ p → G.co b p := fun b hb hbp => by
    refine (T.total ha hb hp hbp).resolve_right fun h => ?_
    refine absurd (Finset.card_lt_card (s := S.filter (G.co · p)) (t := S.filter (G.co · b)) ⟨fun x hx => ?_, fun hs => ?_⟩) (Nat.not_lt.2 (hmax b hb))
    · obtain ⟨hx, hxp⟩ := Finset.mem_filter.1 hx
      exact Finset.mem_filter.2 ⟨hx, T.trans ha hx hb hxp h⟩
    · exact ha.wf.co_irrefl p (Finset.mem_filter.1 (hs (Finset.mem_filter.2 ⟨hp, h⟩))).2
  obtain ⟨x, L, hx, hlt, hL, hch⟩ := T.value ha p hp
  have hS : S = insert p (S.filter (G.co · p)) := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_insert]
    exact ⟨fun hb => (Classical.em (b = p)).imp_right fun h => ⟨hb, last b hb h⟩, fun h => h.elim (fun h => h ▸ hp) (·.1)⟩
  have hn : p ∉ S.filter (G.co · p) := fun hm => ha.wf.co_irrefl p (Finset.mem_filter.1 hm).2
  refine ⟨_, L ++ [((D p).1, (D p).2, x)], ?_, hch.snoc, Nat.mod_lt _ (by norm_num), fun _ => ⟨p, hp, last, (T.facts hp).2.2.2 x hlt hx⟩⟩
  conv_rhs => rw [hS]
  refine List.Perm.trans ?_ ((Finset.toList_insert hn).map (entry G D)).symm
  rw [List.map_cons]
  refine (List.perm_append_singleton _ _).trans ?_
  rw [show entry G D p = ((D p).1, (D p).2, x) by simp [entry, hx, numOf]]
  exact hL.cons _
end InLine
end Lachesis.TopK
