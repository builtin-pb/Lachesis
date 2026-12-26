import Proofs.Kit.Facts
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # What a word holds that many add to

As `Proofs/Kit/Counter`, for a word that starts from any writes, and for numbers of any size. -/

namespace Lachesis.Exec
open Classical

variable {I : Ids} {E : Type} {G : Exec I E} {fp : List I.Loc} {B : I.Loc → E → Prop} {A : Finset E} {v : Nat} {g : E → Nat}

/-- The bytes `fp` start as number `v`, byte `l` by a write `B l`, and the updates `A` each add `g` to them; none of these reads another's write. -/
structure Summed (G : Exec I E) (fp : List I.Loc) (B : I.Loc → E → Prop) (A : Finset E) (v : Nat) (g : E → Nat) : Prop where
  ne : fp ≠ []
  bits : ∀ l ∈ fp, (G.space l).bits = 8
  base : ∀ l ∈ fp, ∀ w, B l w → ∀ a ∈ A, ¬G.co a w
  start : ∀ r, G.Reads r → G.fp r = fp → (∀ w l, G.rf w l r → B l w) → G.rv r = .num (v % 2 ^ (8 * fp.length))
  rmw : ∀ a ∈ A, G.Reads a ∧ G.Writes a ∧ G.fp a = fp
  step : ∀ a ∈ A, ∀ n, G.rv a = .num n → G.wv a = .num ((n + g a) % 2 ^ (8 * fp.length))
  atomic : ∀ a ∈ A, ∀ b ∈ A, G.AtomicWith a b
  src : ∀ a ∈ A, ∀ w l, G.rf w l a → B l w ∨ w ∈ A

namespace Summed
theorem one (T : G.Summed fp B A v g) (h : G.Admitted) {r : E} (hr : G.Reads r) (hf : G.fp r = fp) {S : Finset E} (hS : S ⊆ A) (hs : ∀ w l, G.rf w l r → B l w ∨ w ∈ S) (hl : ∀ a ∈ S, ∀ w l, G.rf w l r → ¬G.co w a) :
    (S = ∅ ∧ ∀ w l, G.rf w l r → B l w) ∨ ∃ m ∈ S, (∀ l, G.In r l → G.rf m l r) ∧ ∀ a ∈ S, a = m ∨ G.co a m := by
  have inn : ∀ {a l}, a ∈ S → G.In r l → G.In a l := fun ha hl => by unfold Exec.In at hl ⊢; rw [(T.rmw _ (hS ha)).2.2, ← hf]; exact hl
  rcases S.eq_empty_or_nonempty with he | ⟨a0, ha0⟩
  · exact .inl ⟨he, fun w l hrf => (hs w l hrf).resolve_right (by rw [he]; exact Finset.notMem_empty w)⟩
  have top : ∀ w l, G.rf w l r → w ∈ S ∧ ∀ a ∈ S, a = w ∨ G.co a w := fun w l hrf => by
    obtain ⟨hw, -, hwl, hrl⟩ := h.wf.rf_wf _ _ _ hrf
    have tot : ∀ a ∈ S, a = w ∨ G.co a w := fun a ha => by
      by_cases hne : a = w
      · exact .inl hne
      · exact .inr ((h.wf.co_total a w (T.rmw a (hS ha)).2.1 hw ⟨l, inn ha hrl, hwl⟩ hne).resolve_right (hl a ha w l hrf))
    refine ⟨(hs w l hrf).elim (fun hb => ?_) id, tot⟩
    rcases tot a0 ha0 with rfl | h1
    · exact ha0
    · exact absurd h1 (T.base l (by unfold Exec.In at hrl; rwa [hf] at hrl) w hb a0 (hS ha0))
  obtain ⟨l0, hl0⟩ := List.exists_mem_of_ne_nil fp T.ne
  obtain ⟨m, hm⟩ := h.wf.rf_total r l0 hr (by unfold Exec.In; rw [hf]; exact hl0)
  obtain ⟨m1, m2⟩ := top m l0 hm
  refine .inr ⟨m, m1, fun l hin => ?_, m2⟩
  obtain ⟨w, hw⟩ := h.wf.rf_total r l hr hin
  obtain ⟨w1, w2⟩ := top w l hw
  rcases m2 w w1 with rfl | h1
  · exact hw
  · rcases w2 m m1 with rfl | h2
    · exact hw
    · exact (h.co_cycle h1 h2).elim

theorem insert_last (T : G.Summed fp B A v g) (h : G.Admitted) {S : Finset E} (hS : S ⊆ A) {m : E} (hm : m ∈ S) (h1 : ∀ a ∈ S, a = m ∨ G.co a m) (h2 : ∀ b ∈ A, G.co b m → b ∈ S) : ∑ a ∈ S, g a = ∑ a ∈ A with G.co a m, g a + g m := by
  have : S = insert m (A.filter (G.co · m)) := by
    ext a; rw [Finset.mem_insert, Finset.mem_filter]
    exact ⟨fun ha => (h1 a ha).imp_right fun h3 => ⟨hS ha, h3⟩, fun ha => ha.elim (fun e => e ▸ hm) fun h3 => h2 a h3.1 h3.2⟩
  have h3 : m ∉ A.filter (G.co · m) := fun h3 => h.wf.co_irrefl m (Finset.mem_filter.1 h3).2
  rw [this, Finset.sum_insert h3, Nat.add_comm]

/-- What a read of one update's write finds. -/
theorem next (T : G.Summed fp B A v g) (h : G.Admitted) {r m : E} (hr : G.Reads r) (hf : G.fp r = fp) (hm : m ∈ A) (hall : ∀ l, G.In r l → G.rf m l r) {n x : Nat} (hn : G.rv m = .num (n % 2 ^ (8 * fp.length))) (hx : x = n + g m) : G.rv r = .num (x % 2 ^ (8 * fp.length)) := by
  have hw := T.step m hm _ hn
  rw [Nat.mod_add_mod, ← hx] at hw
  rw [h.rv_eq hr hall ((T.rmw m hm).2.2.trans hf.symm) (.inr ⟨_, 8, hw, by rw [hf]; exact T.bits, by rw [hf]; exact Nat.mod_lt _ (Nat.two_pow_pos _)⟩), hw]

/-- **Each update reads the start and what those before it added.** -/
theorem before (T : G.Summed fp B A v g) (h : G.Admitted) : ∀ a ∈ A, G.rv a = .num ((v + ∑ b ∈ A with G.co b a, g b) % 2 ^ (8 * fp.length)) := by
  suffices H : ∀ c, ∀ a ∈ A, (A.filter (G.co · a)).card = c → G.rv a = .num ((v + ∑ b ∈ A with G.co b a, g b) % 2 ^ (8 * fp.length)) from fun a ha => H _ a ha rfl
  intro c
  induction c using Nat.strong_induction_on with
  | _ c ih =>
  intro a ha hc
  obtain ⟨h1, h2, h3⟩ := T.rmw a ha
  obtain ⟨l0, hl0⟩ := List.exists_mem_of_ne_nil fp T.ne
  have over : ∀ {x y}, x ∈ A → y ∈ A → G.Overlap x y := fun {x y} hx hy => ⟨l0, by unfold Exec.In; rw [(T.rmw x hx).2.2]; exact hl0, by unfold Exec.In; rw [(T.rmw y hy).2.2]; exact hl0⟩
  rcases T.one h h1 h3 (Finset.filter_subset (G.co · a) A) (fun w l hrf => (T.src a ha w l hrf).imp_right fun hw => Finset.mem_filter.2 ⟨hw, (h.rmw_source hrf h2).1⟩)
    (fun b hb w l hrf hco => (h.rmw_source hrf h2).2 b (T.atomic b (Finset.mem_filter.1 hb).1 a ha) ⟨hco, (Finset.mem_filter.1 hb).2⟩) with ⟨he, hb⟩ | ⟨m, m1, m2, m3⟩
  · rw [he, Finset.sum_empty, Nat.add_zero]; exact T.start a h1 h3 hb
  · obtain ⟨m4, m5⟩ := Finset.mem_filter.1 m1
    have hs := T.insert_last h (Finset.filter_subset (G.co · a) A) m1 m3 fun b hb hbm => Finset.mem_filter.2 ⟨hb, h.wf.co_trans _ _ _ hbm m5 (over hb ha)⟩
    refine T.next h h1 h3 m4 m2 (ih _ ?_ m m4 rfl) (by rw [hs, Nat.add_assoc])
    rw [← hc]
    refine Finset.card_lt_card ⟨fun b hb => ?_, fun hsub => h.wf.co_irrefl m (Finset.mem_filter.1 (hsub m1)).2⟩
    obtain ⟨b1, b2⟩ := Finset.mem_filter.1 hb
    exact Finset.mem_filter.2 ⟨b1, h.wf.co_trans _ _ _ b2 m5 (over b1 ha)⟩

/-- **A read behind all updates reads their sum.** -/
theorem after (T : G.Summed fp B A v g) (h : G.Admitted) {r : E} (hr : G.Reads r) (hf : G.fp r = fp) (hs : ∀ w l, G.rf w l r → B l w ∨ w ∈ A) (hl : ∀ a ∈ A, ∀ w l, G.rf w l r → ¬G.co w a) : G.rv r = .num ((v + ∑ a ∈ A, g a) % 2 ^ (8 * fp.length)) := by
  rcases T.one h hr hf subset_rfl hs hl with ⟨he, hb⟩ | ⟨m, m1, m2, m3⟩
  · rw [he, Finset.sum_empty, Nat.add_zero]; exact T.start r hr hf hb
  · refine T.next h hr hf m1 m2 (T.before h m m1) ?_
    rw [T.insert_last h subset_rfl m1 m3 fun b hb _ => hb, Nat.add_assoc]
end Summed
end Lachesis.Exec
