import Kernels.MegaMoeEightGpus.Path

/-! # Which shared bytes a line touches -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec

set_option maxRecDepth 100000

theorem adr_def (c o : Nat) : adr c o = c % 2 * 2 ^ 24 + 1024 + o := by unfold adr; rfl
theorem sm_def {k : Job} (c o : Nat) : sm k c o = k.own (.byte smem (some (c, none)) o) := by unfold sm; rfl
theorem sm_inj {k : Job} {c o c' o' : Nat} (h : sm k c o = sm k c' o') : c = c' ∧ o = o' := by
  rw [sm_def, sm_def] at h; obtain ⟨-, h1, h2⟩ := Front.Loc.byte.inj (Prod.mk.inj h).2; exact ⟨(Prod.mk.inj (Option.some.inj h1)).1, h2⟩

namespace Setup
variable {k : Job} {C : Calls} (h : Setup k C) (t : Thread k)
include h

theorem locSm_inv {c u al x : Nat} {l : Front.Loc} (hl : (k.g.d.vars k.ℓ.dyn).locate c u .shared al x = some l) : ∃ o < smBytes, x = 1024 + o ∧ l = sm₀ c o := by
  rw [Vars.locate, h.alone.sharedVars] at hl
  simp [smemVar] at hl
  obtain ⟨⟨h1, h2⟩, h3⟩ := hl
  exact ⟨x - 1024, by omega, by omega, by simpa [sm₀] using h3.symm⟩

theorem own_inv {al v : Nat} {l : Loc} (hl : (env k t).locate (.sp .shared) al v = some l) : ∃ o < smBytes, v = adr t.1 o ∧ l = sm k t.1 o := by
  rw [env_at] at hl
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 hl
  replace hl := hp
  change (k.g.d.vars k.ℓ.dyn).locateIn k.ℓ.clusters t.1 t.2 (.sp .shared) al v = _ at hl
  simp only [Vars.locateIn, h.rank (h.cta t)] at hl
  split at hl
  · rename_i hv
    obtain ⟨o, h1, h2, rfl⟩ := h.locSm_inv hl
    refine ⟨o, h1, ?_, (sm_eq _ _).symm⟩
    rw [adr_def]; change v / 2 ^ 24 = _ at hv; change v % 2 ^ 24 = _ at h2; omega
  · cases hl

theorem both_inv {al v : Nat} {l : Loc} (hl : (env k t).locate .cluster al v = some l) : ∃ c o, ld c = ld t.1 ∧ c < 148 ∧ o < smBytes ∧ v = adr c o ∧ l = sm k c o := by
  rw [env_at] at hl
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 hl
  replace hl := hp
  change (k.g.d.vars k.ℓ.dyn).locateIn k.ℓ.clusters t.1 t.2 .cluster al v = _ at hl
  simp only [Vars.locateIn, show PTX.vol k.ℓ.clusters.shape = 2 from h.vol] at hl
  split at hl
  · rename_i hv
    rw [h.ctaOf (h.cta t) hv] at hl
    obtain ⟨o, h1, h2, rfl⟩ := h.locSm_inv hl
    change v / 2 ^ 24 < 2 at hv; change v % 2 ^ 24 = _ at h2
    have ht := h.cta t
    refine ⟨_, o, ?_, ?_, h1, ?_, (sm_eq _ _).symm⟩
    · change ld (ld t.1 + v / 2 ^ 24) = _; unfold ld; omega
    · change ld t.1 + v / 2 ^ 24 < 148; unfold ld; omega
    · change v = adr (ld t.1 + v / 2 ^ 24) o; rw [adr_def]; unfold ld; omega
  · cases hl

theorem global_ne {al v c o : Nat} : (env k t).locate (.sp .global) al v ≠ some (sm k c o) := by
  intro hl
  rw [h.global] at hl
  obtain ⟨l, hl, e⟩ := Option.map_eq_some_iff.1 hl
  unfold KLaunch.allocLoc at hl
  split at hl
  · obtain ⟨x, -, hx⟩ := List.exists_of_findSome?_eq_some hl
    simp only at hx
    split at hx
    · cases hx; rw [sm_def] at e; cases (Prod.mk.inj e).2
    · cases hx
  · cases hl

theorem param_ne {al v c o : Nat} : (env k t).locate (.sp .param) al v ≠ some (sm k c o) := by
  intro hl
  rw [env_at] at hl
  obtain ⟨l, hl, e⟩ := Option.map_eq_some_iff.1 hl
  change (k.g.d.vars k.ℓ.dyn).locateIn k.ℓ.clusters t.1 t.2 (.sp .param) al v = _ at hl
  simp only [Vars.locateIn, Vars.locate] at hl
  obtain ⟨x, hx1, hx⟩ := List.exists_of_findSome?_eq_some hl
  rw [List.mem_filter] at hx1
  have hs : x.space = .param := by simpa using hx1.2
  split at hx
  · cases hx
    rw [sm_def, hs] at e
    obtain ⟨-, e, -⟩ := Front.Loc.byte.inj (Prod.mk.inj e).2
    cases e
  · cases hx

theorem hmap : ∀ a r, a < 2 ^ 25 → r < 2 → (env k t).mapa a r = some (r * 2 ^ 24 + a % 2 ^ 24) := fun a r ha hr => by
  have := h.mapa t (c := a / 2 ^ 24) (r := r) (x := a % 2 ^ 24) (Nat.mod_lt _ (by decide)) hr
  rwa [show a / 2 ^ 24 % 2 * 2 ^ 24 + a % 2 ^ 24 = a by omega] at this
end Setup

theorem mem_bytes {e : Env Nat Loc} {sp : Win} {al k n : Nat} {ls : List Loc} (h : e.bytes sp al k n = some ls) {l : Loc} (hl : l ∈ ls) : ∃ j < k, e.locate sp 1 (n + j) = some l := by
  simp only [Env.bytes, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, -, h⟩ := h
  obtain ⟨j, h1, h2⟩ := mapM_mem h _ hl
  exact ⟨j, List.mem_range.1 h1, h2⟩

theorem mem_elems {e : Env Nat Loc} {sp : Win} {k m n : Nat} {ls : List (List Loc)} (h : e.elems sp k m n = some ls) {l : Loc} {fp : List Loc} (hf : fp ∈ ls) (hl : l ∈ fp) : ∃ j < k * m, e.locate sp 1 (n + j) = some l := by
  simp only [Env.elems, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, -, h⟩ := h
  obtain ⟨i, h1, h2⟩ := mapM_mem h _ hf
  obtain ⟨j, h3, h4⟩ := mapM_mem h2 _ hl
  rw [List.mem_range] at h1 h3
  refine ⟨i * k + j, ?_, by rw [← h4, Nat.add_assoc]⟩
  calc i * k + j < i * k + k := by omega
    _ = k * (i + 1) := by ring
    _ ≤ k * m := Nat.mul_le_mul_left _ h1

/-- An operand that is an address in a window of shared memory: how many bytes, whether of the pair, whether written. -/
structure Tp where
  src : Src Nat
  n : Nat
  pair : Bool
  wr : Bool

def taps : Instr Nat → List Tp
  | .ld _ (.sp .shared) k ds a => [⟨a, k * ds.length, false, false⟩]
  | .st _ (.sp .shared) k a xs => [⟨a, k * xs.length, false, true⟩]
  | .ld _ .cluster k ds a => [⟨a, k * ds.length, true, false⟩]
  | .st _ .cluster k a xs => [⟨a, k * xs.length, true, true⟩]
  | .atom _ (.sp .shared) k _ _ a _ => [⟨a, k, false, true⟩]
  | .atom _ .cluster k _ _ a _ => [⟨a, k, true, true⟩]
  | .red _ (.sp .shared) k m _ a _ => [⟨a, k * m, false, true⟩]
  | .red _ .cluster k m _ a _ => [⟨a, k * m, true, true⟩]
  | .spin _ (.sp .shared) k _ a _ _ _ => [⟨a, k, false, false⟩]
  | .spin _ .cluster k _ a _ _ _ => [⟨a, k, true, false⟩]
  | .mbInit a _ => [⟨a, 8, false, true⟩]
  | .arrive _ (.sp .shared) _ a _ _ => [⟨a, 8, false, true⟩]
  | .arrive _ .cluster _ a _ _ => [⟨a, 8, true, true⟩]
  | .waitLoop _ _ _ a _ _ _ _ _ _ => [⟨a, 8, false, false⟩]
  | .stAsync k a xs mb => [⟨a, k * xs.length, true, true⟩, ⟨mb, 8, true, true⟩]
  | _ => []

/-- The accesses of a record, its units' too. -/
def Holds (r : Rec) (fp : List Loc) (w : Bool) : Prop :=
  (∃ st ∈ r.own, ∃ b : Access Loc Empty .thread, Ev.acc b ∈ st ∧ b.fp = fp ∧ (b.op.writes = true ↔ w = true)) ∨ ∃ u ∈ r.unit, ∃ b ∈ u, b.fp = fp ∧ (b.op.writes = true ↔ w = true)

/-- The lines whose shared accesses `taps` does not list. -/
def special : Instr Nat → Bool
  | .ld _ sp .. | .st _ sp .. | .atom _ sp .. | .red _ sp .. | .spin _ sp .. | .arrive _ sp .. => match sp with | .sp .shared | .sp .global | .sp .param | .cluster => false | _ => true
  | .alu .. | .approx .. | .unpack .. | .policy .. | .bra .. | .fence .. | .mbInit .. | .waitLoop .. | .stAsync .. | .bar _ _ .sync | .cluArrive .. | .cluWait | .barWarp .. | .shfl .. | .vote .. | .redux .. | .elect .. | .mapa .. | .groupCommit .. | .launchDependents | .asyncWait .. | .tcWait .. | .setmaxnreg | .exit | .trap => false
  | _ => true

theorem meet_acc {e : Env Nat Loc} {s s' : State} {r : Rec} {i' : Instr Nat} {x : Nat} {ord : Bool} {told : Told} {pick : Pick} {rest : List (List (Ev Loc))} {so : Option State} {ok : Bool} (h : meetStep e s i' x ord told pick rest so ok = some (r, s')) {fp : List Loc} {w : Bool} (hh : Holds r fp w) : fp = [e.meet (i'.maskAt e s) s.meets] ∨ ∃ st ∈ rest, ∃ b : Access Loc Empty .thread, Ev.acc b ∈ st ∧ b.fp = fp ∧ (b.op.writes = true ↔ w = true) := by
  obtain ⟨-, h1, -⟩ := meetStep_read h
  dsimp only at h1
  have hu : r.unit = [] := by rw [← h1]; split <;> split <;> rfl
  rcases hh with ⟨st, hst, b, hb, h2, h3⟩ | ⟨u, hu', -⟩
  swap
  · rw [hu] at hu'; cases hu'
  have hs : st ∈ syncEvs e s (i'.maskAt e s) x ord told ∨ st ∈ rest ∨ st = [meetEv e s (i'.maskAt e s) x told.ins] ∨ st = [.fail] := by
    rw [← h1] at hst
    cases hk : (MeetOk s told.ins && ok) <;> cases so <;> simp only [hk, Bool.false_eq_true, ↓reduceIte, Option.isSome_none, Option.isSome_some] at hst
    all_goals simp only [StepOut.fail, List.mem_append, List.mem_singleton] at hst
    all_goals tauto
  rcases hs with hs | hs | rfl | rfl
  · simp only [syncEvs, meetEv, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl <;> simp at hb <;> subst hb <;> exact .inl h2.symm
  · exact .inr ⟨st, hs, b, hb, h2, h3⟩
  · simp [meetEv] at hb
  · simp at hb

variable {k : Job} {C : Calls} {ρ : Valuation} {s s' : State} {r : Rec} {t : Thread k}

/-- **Where a line touches shared memory.** -/
theorem tap_ok (h : Setup k C) (N : Nx (env k t) ρ s r s') {g : Guard Nat} {i : Instr Nat} (hl : line s.pc = (g, i)) (hk : special i = false) {fp : List Loc} {w : Bool} (hh : Holds r fp w) {c o : Nat} (hm : sm k c o ∈ fp) :
    ∃ x ∈ taps i, (w = true → x.wr = true) ∧ ∃ v j, s.val (env k t) x.src = some v ∧ j < x.n ∧ v + j = adr c o ∧ ld c = ld t.1 ∧ (x.pair = false → c = t.1) := by
  have none_ : r = ⟨[], []⟩ → False := fun hr => by
    rw [hr] at hh; rcases hh with ⟨_, h, -⟩ | ⟨_, h, -⟩ <;> cases h
  have hv : Valid (env k t) s r s' := by
    rcases N.next with hv | hf
    · exact hv
    · exfalso
      rw [(N.fails hl hf).1] at hh
      rcases hh with ⟨st, h1, b, h2, -⟩ | ⟨_, h, -⟩
      · rw [List.mem_singleton.1 h1] at h2; simp at h2
      · cases h
  unfold Valid at hv
  rw [N.fetch, hl] at hv
  obtain ⟨told, pick, hv⟩ := hv
  simp only [step, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
  obtain ⟨gb, -, hv⟩ := hv
  cases gb with
  | false => simp only [Bool.false_eq_true, ↓reduceIte, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hv; exact (none_ hv.1.symm).elim
  | true =>
  simp only [↓reduceIte] at hv
  -- a cell found through a window
  have cell : ∀ {sp : Win} {v : Nat}, (match sp with | .sp .shared | .sp .global | .sp .param | .cluster => false | _ => true) = false → (env k t).locate sp 1 v = some (sm k c o) → v = adr c o ∧ ld c = ld t.1 ∧ (sp = .sp .shared ∧ c = t.1 ∨ sp = .cluster) := fun {sp v} hs h4 => by
    rcases sp with _ | sp | _
    · cases hs
    · cases sp with
      | param => exact absurd h4 (h.param_ne t)
      | global => exact absurd h4 (h.global_ne t)
      | shared =>
        obtain ⟨o', -, h5, h6⟩ := h.own_inv t h4
        obtain ⟨rfl, rfl⟩ := sm_inj h6
        exact ⟨h5, rfl, .inl ⟨rfl, rfl⟩⟩
      | _ => cases hs
    · obtain ⟨c', o', hc, -, -, h5, h6⟩ := h.both_inv t h4
      obtain ⟨rfl, rfl⟩ := sm_inj h6
      exact ⟨h5, hc, .inr rfl⟩
  have byt : ∀ {sp : Win} {al n v : Nat} {ls : List Loc}, (match sp with | .sp .shared | .sp .global | .sp .param | .cluster => false | _ => true) = false → (env k t).bytes sp al n v = some ls → sm k c o ∈ ls → ∃ j < n, v + j = adr c o ∧ ld c = ld t.1 ∧ (sp = .sp .shared ∧ c = t.1 ∨ sp = .cluster) := fun hs h1 h2 => by
    obtain ⟨j, h3, h4⟩ := mem_bytes h1 h2
    exact ⟨j, h3, cell hs h4⟩
  have elm : ∀ {sp : Win} {n m v : Nat} {ls : List (List Loc)} {fp : List Loc}, (match sp with | .sp .shared | .sp .global | .sp .param | .cluster => false | _ => true) = false → (env k t).elems sp n m v = some ls → fp ∈ ls → sm k c o ∈ fp → ∃ j < n * m, v + j = adr c o ∧ ld c = ld t.1 ∧ (sp = .sp .shared ∧ c = t.1 ∨ sp = .cluster) := fun hs h1 h2 h3 => by
    obtain ⟨j, h3, h4⟩ := mem_elems h1 h2 h3
    exact ⟨j, h3, cell hs h4⟩
  have quiet : (∀ st ∈ r.own, ∀ b, Ev.acc b ∉ st) → r.unit = [] → False := fun h1 h2 => by
    rcases hh with ⟨st, h3, b, h4, -⟩ | ⟨u, h3, -⟩
    · exact h1 st h3 b h4
    · rw [h2] at h3; cases h3
  have meet0 : ∀ {i' : Instr Nat} {x ord told pick rest so ok}, meetStep (env k t) s i' x ord told pick rest so ok = some (r, s') → (∀ st ∈ rest, ∀ b : Access Loc Empty .thread, Ev.acc b ∈ st → sm k c o ∉ b.fp) → False := fun h1 h2 => by
    rcases meet_acc h1 hh with h3 | ⟨st, h3, b, h4, h5, -⟩
    · rw [h3] at hm
      have := List.mem_singleton.1 hm
      rw [env_meet, sm_def] at this; cases (Prod.mk.inj this).2
    · exact h2 st h3 b h4 (h5 ▸ hm)
  cases i with
  | cpBulk | commit | alloc | stmatrix | mma | tcCp | dealloc | tcLd | prefetchMap => cases hk
  | mbInit a n =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hv
    obtain ⟨v, hv1, ls, h1, _, -, _, -, rfl, -⟩ := hv
    rcases hh with ⟨st, h2, b, h3, rfl, -⟩ | ⟨_, h2, -⟩
    · simp only [List.mem_singleton] at h2; subst h2
      simp only [List.mem_singleton, Ev.acc.injEq] at h3; subst h3
      obtain ⟨j, h4, h5, h6, h7⟩ := byt rfl h1 hm
      exact ⟨_, List.mem_singleton.2 rfl, fun _ => rfl, v, j, hv1, h4, h5, h6, fun _ => (h7.resolve_right (by simp)).2⟩
    · cases h2
  | arrive sem sp x a n tx =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hv
    obtain ⟨v, hv1, ls, h1, _, -, _, -, _, -, rfl, -⟩ := hv
    rcases hh with ⟨st, h2, b, h3, rfl, -⟩ | ⟨_, h2, -⟩
    · simp only [List.mem_singleton] at h2; subst h2
      simp only [List.mem_singleton, Ev.acc.injEq] at h3; subst h3
      obtain ⟨j, h4, h5, h6, h7⟩ := byt hk h1 hm
      rcases h7 with ⟨rfl, h7⟩ | rfl
      · exact ⟨_, List.mem_singleton.2 rfl, fun _ => rfl, v, j, hv1, h4, h5, h6, fun _ => h7⟩
      · exact ⟨_, List.mem_singleton.2 rfl, fun _ => rfl, v, j, hv1, h4, h5, h6, fun h => by cases h⟩
    · cases h2
  | waitLoop o0 sc x a ph q body p pos hint =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hv
    obtain ⟨v, hv1, ls, h1, _, -, _, -, _, -, _, -, rfl, -⟩ := hv
    rcases hh with ⟨st, h2, b, h3, rfl, hw⟩ | ⟨_, h2, -⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
      have : b.fp = ls ∧ b.op.writes = false := by rcases h2 with rfl | rfl <;> simp only [List.mem_singleton, Ev.acc.injEq] at h3 <;> subst h3 <;> exact ⟨rfl, rfl⟩
      rw [this.1] at hm
      obtain ⟨j, h4, h5, h6, h7⟩ := byt rfl h1 hm
      exact ⟨_, List.mem_singleton.2 rfl, fun h => (by rw [← hw, this.2] at h; cases h), v, j, hv1, h4, h5, h6, fun _ => (h7.resolve_right (by simp)).2⟩
    · cases h2
  | stAsync n a xs mb =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hv
    obtain ⟨v, hv1, q, hq, _, -, ls, h1, ys, -, lm, h2, rfl, -⟩ := hv
    rcases hh with ⟨st, h3, b, h4, rfl, hw⟩ | ⟨u, h3, b, h4, rfl, hw⟩
    · simp only [List.mem_singleton] at h3; subst h3; simp at h4
    · simp only [List.mem_singleton] at h3; subst h3
      rcases List.mem_append.1 h4 with h4 | h4
      · obtain ⟨⟨l, y⟩, h5, rfl⟩ := List.mem_map.1 h4
        obtain ⟨j, h6, h7, h8, -⟩ := elm rfl h1 (List.of_mem_zip h5).1 hm
        exact ⟨_, List.mem_cons_self .., fun _ => rfl, v, j, hv1, h6, h7, h8, fun h => by cases h⟩
      · rw [List.mem_singleton.1 h4] at hm
        obtain ⟨j, h6, h7, h8, -⟩ := byt rfl h2 hm
        exact ⟨_, List.mem_cons_of_mem _ (List.mem_singleton.2 rfl), fun _ => rfl, q, j, hq, h6, h7, h8, fun h => by cases h⟩
  | ld sem sp n ds a =>
    simp only [Instr.step, loadStep, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hv
    obtain ⟨v, hv1, ls, h1, rfl, -⟩ := hv
    rcases hh with ⟨st, h2, b, h3, rfl, hw⟩ | ⟨_, h2, -⟩
    · simp only [List.mem_singleton] at h2; subst h2
      obtain ⟨⟨l, j⟩, h5, h6⟩ := List.mem_map.1 h3
      injection h6 with h6; subst h6
      obtain ⟨j, h4, h5, h6, h7⟩ := elm hk h1 (List.fst_mem_of_mem_zipIdx h5) hm
      have hw' : w ≠ true := fun h => by have := hw.2 h; cases this
      rcases h7 with ⟨rfl, h7⟩ | rfl
      · exact ⟨_, List.mem_singleton.2 rfl, fun h => absurd h hw', v, j, hv1, h4, h5, h6, fun _ => h7⟩
      · exact ⟨_, List.mem_singleton.2 rfl, fun h => absurd h hw', v, j, hv1, h4, h5, h6, fun h => by cases h⟩
    · cases h2
  | st sem sp n a xs =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hv
    obtain ⟨v, hv1, ls, h1, ys, -, rfl, -⟩ := hv
    rcases hh with ⟨st, h2, b, h3, rfl, hw⟩ | ⟨_, h2, -⟩
    · simp only [List.mem_singleton] at h2; subst h2
      obtain ⟨⟨l, j⟩, h5, h6⟩ := List.mem_map.1 h3
      injection h6 with h6; subst h6
      obtain ⟨j, h4, h5, h6, h7⟩ := elm hk h1 (List.of_mem_zip h5).1 hm
      rcases h7 with ⟨rfl, h7⟩ | rfl
      · exact ⟨_, List.mem_singleton.2 rfl, fun _ => rfl, v, j, hv1, h4, h5, h6, fun _ => h7⟩
      · exact ⟨_, List.mem_singleton.2 rfl, fun _ => rfl, v, j, hv1, h4, h5, h6, fun h => by cases h⟩
    · cases h2
  | atom sem sp n o0 x a xs =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hv
    obtain ⟨v, hv1, ls, h1, ys, -, _, -, rfl, -⟩ := hv
    rcases hh with ⟨st, h2, b, h3, rfl, hw⟩ | ⟨_, h2, -⟩
    · simp only [List.mem_singleton] at h2; subst h2
      simp only [List.mem_singleton, Ev.acc.injEq] at h3; subst h3
      obtain ⟨j, h4, h5, h6, h7⟩ := byt hk h1 hm
      rcases h7 with ⟨rfl, h7⟩ | rfl
      · exact ⟨_, List.mem_singleton.2 rfl, fun _ => rfl, v, j, hv1, h4, h5, h6, fun _ => h7⟩
      · exact ⟨_, List.mem_singleton.2 rfl, fun _ => rfl, v, j, hv1, h4, h5, h6, fun h => by cases h⟩
    · cases h2
  | red sem sp n m o0 a xs =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hv
    obtain ⟨v, hv1, ls, h1, ys, -, _, -, rfl, -⟩ := hv
    rcases hh with ⟨st, h2, b, h3, rfl, hw⟩ | ⟨_, h2, -⟩
    · simp only [List.mem_singleton] at h2; subst h2
      obtain ⟨⟨l, j⟩, h5, h6⟩ := List.mem_map.1 h3
      injection h6 with h6; subst h6
      obtain ⟨j, h4, h5, h6, h7⟩ := elm hk h1 (List.fst_mem_of_mem_zipIdx h5) hm
      rcases h7 with ⟨rfl, h7⟩ | rfl
      · exact ⟨_, List.mem_singleton.2 rfl, fun _ => rfl, v, j, hv1, h4, h5, h6, fun _ => h7⟩
      · exact ⟨_, List.mem_singleton.2 rfl, fun _ => rfl, v, j, hv1, h4, h5, h6, fun h => by cases h⟩
    · cases h2
  | spin sem sp n x a body p pos =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hv
    obtain ⟨v, hv1, ls, h1, _, -, _, -, rfl, -⟩ := hv
    rcases hh with ⟨st, h2, b, h3, rfl, hw⟩ | ⟨_, h2, -⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
      have : b.fp = ls ∧ b.op.writes = false := by rcases h2 with rfl | rfl <;> simp only [List.mem_singleton, Ev.acc.injEq] at h3 <;> subst h3 <;> exact ⟨rfl, rfl⟩
      rw [this.1] at hm
      obtain ⟨j, h4, h5, h6, h7⟩ := byt hk h1 hm
      have hw' : w ≠ true := fun h => by rw [← hw, this.2] at h; cases h
      rcases h7 with ⟨rfl, h7⟩ | rfl
      · exact ⟨_, List.mem_singleton.2 rfl, fun h => absurd h hw', v, j, hv1, h4, h5, h6, fun _ => h7⟩
      · exact ⟨_, List.mem_singleton.2 rfl, fun h => absurd h hw', v, j, hv1, h4, h5, h6, fun h => by cases h⟩
    · cases h2
  | trap => cases hv
  | alu | approx | unpack | policy | bra | mapa =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hv
    casesm* _ ∧ _, ∃ _, _ <;> exact (none_ (by simp_all)).elim
  | fence | groupCommit | launchDependents | asyncWait | exit =>
    simp only [Instr.step, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hv
    exact (quiet (by rw [← hv.1]; simp) (by rw [← hv.1])).elim
  | barWarp =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
    obtain ⟨_, -, _, -, hv⟩ := hv
    exact (meet0 hv (by simp)).elim
  | shfl | vote | redux | elect =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
    casesm* _ ∧ _, ∃ _, _ <;> exact (meet0 (by assumption) (by simp)).elim
  | tcWait => exact (meet0 hv (by simp)).elim
  | setmaxnreg =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
    obtain ⟨l, hl', hv⟩ := hv
    refine (meet0 hv fun st h1 b h2 h3 => ?_).elim
    simp only [List.mem_singleton] at h1; subst h1
    simp only [List.mem_singleton, Ev.acc.injEq] at h2; subst h2
    rw [env_wg] at hl'
    cases hl'
    have := List.mem_singleton.1 h3; rw [sm_def] at this; cases (Prod.mk.inj this).2
  | cluArrive | cluWait =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
    obtain ⟨_, -, hv⟩ := hv
    refine (meet0 hv fun st h1 b h2 h3 => ?_).elim
    simp only [List.mem_singleton] at h1; subst h1
    simp only [List.mem_singleton, Ev.acc.injEq] at h2; subst h2
    have := List.mem_singleton.1 h3
    rw [env_round, sm_def] at this; cases (Prod.mk.inj this).2
  | bar b n f =>
    cases f with
    | arrive | red => cases hk
    | sync =>
    simp only [Instr.step, Option.bind_eq_bind, Option.pure_def, Option.bind_some, Option.bind_eq_some_iff] at hv
    obtain ⟨id, -, _, -, _, -, hv⟩ := hv
    refine (meet0 hv fun st h1 b h2 h3 => ?_).elim
    have : b.fp = [(env k t).bar id] := by
      simp only [barEvs] at h1
      rcases List.mem_append.1 h1 with h1 | h1
      · simp only [List.mem_singleton] at h1; subst h1
        simp only [List.mem_singleton, Ev.acc.injEq] at h2; subst h2; rfl
      · split at h1
        · simp only [List.mem_singleton] at h1; subst h1
          simp only [List.mem_singleton, Ev.acc.injEq] at h2; subst h2; rfl
        · cases h1
    rw [this, env_bar] at h3
    have := List.mem_singleton.1 h3; rw [sm_def] at this; cases (Prod.mk.inj this).2
  | _ => cases hk
end Lachesis.MegaMoeEightGpus
