import Kernels.MegaMoeEightGpus.PlainS
import Kernels.MegaMoeEightGpus.GWho

/-! # A line's access of global memory is of global memory whole

The bytes of one access lie together, on their size: a generic access of 16 bytes at most is in the pair's shared window with all of them or with none. And what a poll waits for is defined on every number. -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

theorem window_num {b n v s j j' B S : Nat} (hs : s ∣ 16) (hb : 16 ∣ b) (hn : 16 ∣ n) (hv : v % s = 0) (hj : j < s) (hj' : j' < s) (h1 : b ≤ v + j) (h2 : v + j < b + n) (h3 : B ≤ v + j') (h4 : v + j' < B + S) (h5 : B + S ≤ b ∨ b + n ≤ B) : False := by
  obtain ⟨b, rfl⟩ := hb; obtain ⟨n, rfl⟩ := hn
  have h0 : 0 < s := by omega
  have : s = 1 ∨ s = 2 ∨ s = 4 ∨ s = 8 ∨ s = 16 := by
    have h6 := Nat.le_of_dvd (by decide) hs
    interval_cases s <;> first | (exfalso; revert hs; decide) | simp
  rcases this with rfl | rfl | rfl | rfl | rfl <;> omega

theorem shared_al {s v : Nat} (hs : s ∣ 16) (h1 : sharedGeneric ≤ v) (h2 : 1024 ≤ (v - sharedGeneric) % PTX.ctaSharedWindow) (h3 : s ∣ (v - sharedGeneric) % PTX.ctaSharedWindow - 1024) : v % s = 0 := by
  rw [show PTX.ctaSharedWindow = 16 * 2 ^ 20 from rfl] at *
  rw [show sharedGeneric = 16 * 2 ^ 36 from rfl] at *
  refine Nat.mod_eq_zero_of_dvd ?_
  have e : v = (v - 16 * 2 ^ 36) / (16 * 2 ^ 20) * (16 * 2 ^ 20) + ((v - 16 * 2 ^ 36) % (16 * 2 ^ 20) - 1024) + 1024 + 16 * 2 ^ 36 := by omega
  rw [e]
  exact (((hs.trans ((Nat.dvd_mul_right 16 (2 ^ 20)).mul_left _)).add h3).add (hs.trans (by decide))).add (hs.trans (Nat.dvd_mul_right ..))
theorem locate_al (h : Setup k C) {t : Thread k} {w : Win} (hw : glob w = true) {s v : Nat} (hs : s ∣ 16) (hl : ((env k t).locate w s v).isSome) : v % s = 0 := by
  obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1 hl
  have hal : ∀ {q}, k.ℓ.allocLoc s v = some q → v % s = 0 := fun h => by
    unfold KLaunch.allocLoc at h
    split at h
    · assumption
    · cases h
  rcases w with _ | sp | _
  · rw [env_at] at hl
    obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 hl
    change k.ℓ.locate k.g.d t.1 t.2 .generic s v = some p at hp
    unfold KLaunch.locate at hp
    dsimp only at hp
    split at hp
    · rename_i q hq
      cases hp
      have none_ : ∀ {V : KDecoded}, V.V.vars.filter (·.space != .shared) = pars → ∀ {n c u al m : Nat} {sp : Space}, sp ≠ .param → sp ≠ .shared → (V.vars n).locate c u sp al m = none := fun {V} h {n c u al m sp} h1 h2 => by
        rw [V.vars_locate _ h2, V.locate_none h par_space h1 h2]
      rw [Vars.locateIn_generic] at hq
      split_ifs at hq with h1 h2
      · rw [Vars.locate, h.alone.sharedVars] at hq
        simp [smemVar] at hq
        have e1 : PTX.ctaSharedWindow = 2 ^ 24 := rfl
        have e2 : sharedGeneric = 2 ^ 40 := rfl
        have h3 := hq.1.1
        have h4 := hq.1.2
        exact shared_al hs h1.1 h3.1.1 (Nat.dvd_of_mod_eq_zero h4)
      · rw [none_ h.dec.nonshared (by decide) (by decide)] at hq; cases hq
      · rw [none_ h.dec.nonshared (by decide) (by decide)] at hq; cases hq
    · exact hal hp
  · cases sp <;> first | (cases hw; done) | skip
    rw [h.global] at hl
    obtain ⟨p, hp, -⟩ := Option.map_eq_some_iff.1 hl
    exact hal hp
  · cases hw

/-- **An access on its size is of global memory with all its bytes or with none.** -/
theorem heap_together (h : Setup k C) {t : Thread k} {w : Win} (hw : glob w = true) {s v : Nat} (hs : s ∣ 16) (hl : ((env k t).locate w s v).isSome) {j j' i b : Nat} (hj : j < s) (hj' : j' < s) (h1 : (env k t).locate w 1 (v + j') = some (k.own (.heap i b))) {l : Loc} (h2 : (env k t).locate w 1 (v + j) = some l) : Hp k l := by
  have hal := locate_al h hw hs hl
  have hb := (locate_heap h1).2
  have fin : ∀ {q}, k.ℓ.allocLoc 1 (v + j) = some q → l = k.own q → Hp k l := fun h3 h4 => by
    obtain ⟨_, _, -, -, -, rfl⟩ := allocLoc_byte h3; exact ⟨_, _, h4⟩
  rcases w with _ | sp | _
  · rw [env_at] at h2
    obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 h2
    change k.ℓ.locate k.g.d t.1 t.2 .generic 1 (v + j) = some p at hp
    unfold KLaunch.locate at hp
    dsimp only at hp
    split at hp
    · rename_i q hq
      cases hp
      have none_ : ∀ {V : KDecoded}, V.V.vars.filter (·.space != .shared) = pars → ∀ {n c u al m : Nat} {sp : Space}, sp ≠ .param → sp ≠ .shared → (V.vars n).locate c u sp al m = none := fun {V} h {n c u al m sp} h1 h2 => by
        rw [V.vars_locate _ h2, V.locate_none h par_space h1 h2]
      rw [Vars.locateIn_generic] at hq
      split_ifs at hq with h3 h4
      · exfalso
        obtain ⟨_, A, hA, h5, h6, -⟩ := allocLoc_byte hb
        have h7 := h.admits.windows A (List.mem_of_getElem? hA) .shared _ _ rfl
        rw [show PTX.vol k.ℓ.cluster = 2 from h.vol] at h7
        rw [show PTX.vol k.ℓ.clusters.shape = 2 from h.vol] at h3
        exact window_num (b := sharedGeneric) (n := 2 * PTX.ctaSharedWindow) hs (by decide) (by decide) hal hj hj' h3.1 (by omega) h5 h6 h7
      · rw [none_ h.dec.nonshared (by decide) (by decide)] at hq; cases hq
      · rw [none_ h.dec.nonshared (by decide) (by decide)] at hq; cases hq
    · exact fin hp rfl
  · cases sp <;> first | (cases hw; done) | skip
    rw [h.global] at h2
    obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 h2
    exact fin hp rfl
  · cases hw

/-! ## What a poll waits for -/

/-- Operations that leave no result open. -/
def sure : AluOp → Bool | .and _ | .xor _ | .shl _ | .shr .. | .madLo _ | .setp .. | .mov | .selp | .add _ => true | _ => false
theorem sure_ok {o : AluOp} (h : sure o = true) (xs : List Nat) : o.unspec xs = none := by cases o <;> first | (cases h; done) | rfl

theorem closed_same {s s' : TState Nat} (h : ∀ r, (s.regs r).isSome = (s'.regs r).isSome) : ∀ {xs : List (Src Nat)} {ys : List Nat}, xs.mapM (closedVal s) = some ys → ∃ ys', xs.mapM (closedVal s') = some ys'
  | [], _, _ => ⟨[], rfl⟩
  | x :: xs, _, h1 => by
    rw [List.mapM_cons] at h1
    obtain ⟨y, h2, h1⟩ := bind_iff.1 h1
    obtain ⟨_, h3, -⟩ := bind_iff.1 h1
    obtain ⟨ys', h4⟩ := closed_same h h3
    obtain ⟨y', h5⟩ : ∃ y', closedVal s' x = some y' := by
      cases x <;> first | exact ⟨_, rfl⟩ | (cases h2; done) | skip
      rename_i r
      have : (s.regs r).isSome := by rw [show s.regs r = some y from h2]; rfl
      rw [h r] at this
      exact Option.isSome_iff_exists.1 this
    exact ⟨y' :: ys', by rw [List.mapM_cons, h5, Option.bind_eq_bind, Option.bind_some, h4]; rfl⟩

/-- A body of such operations runs from every number as from one. -/
theorem body_any : ∀ {b : LoopBody Nat} {s s' z : TState Nat}, (b.all fun x => sure x.1) = true → (∀ r, (s.regs r).isSome = (s'.regs r).isSome) → runBody closedVal s b = some z → ∃ z', runBody closedVal s' b = some z' ∧ ∀ r, (z.regs r).isSome = (z'.regs r).isSome
  | [], s, s', z, _, h, h1 => by cases h1; exact ⟨s', rfl, h⟩
  | (o, d, srcs) :: b, s, s', z, hs, h, h1 => by
    rw [List.all_cons, Bool.and_eq_true] at hs
    unfold runBody at h1 ⊢
    obtain ⟨xs, h2, h1⟩ := bind_iff.1 h1
    obtain ⟨_, h3, h1⟩ := bind_iff.1 h1
    obtain ⟨xs', h4⟩ := closed_same h h2
    obtain ⟨z', h5, h6⟩ := body_any (s' := s'.set d (o.apply xs')) hs.2 (fun r => by simp only [TState.set]; split <;> [rfl; exact h r]) h1
    refine ⟨z', ?_, h6⟩
    rw [h4]
    simp only [Option.bind_eq_bind, Option.bind_some]
    rw [show guard (srcs.length = o.arity ∧ (o.unspec xs').isNone = true) = (some () : Option Unit) from guard_iff.2 ⟨(guard_iff.1 h3).1, by rw [sure_ok hs.1]; rfl⟩]
    exact h5

theorem close_ops {ev : Env Nat Loc} {s : TState Nat} : ∀ {b : LoopBody Nat} {ws : List Nat} {c : LoopBody Nat}, closeBody ev s ws b = some c → (b.all fun x => sure x.1) = true → (c.all fun x => sure x.1) = true
  | [], _, _, h, _ => by cases h; rfl
  | (o, d, srcs) :: b, ws, c, h, hs => by
    unfold closeBody at h
    obtain ⟨_, -, h⟩ := bind_iff.1 h
    obtain ⟨c', h1, h⟩ := bind_iff.1 h
    cases h
    rw [List.all_cons, Bool.and_eq_true] at hs
    rw [List.all_cons, Bool.and_eq_true]
    exact ⟨hs.1, close_ops h1 hs.2⟩

/-- **A poll's condition that has an answer on one number has one on all.** -/
theorem loop_total {ev : Env Nat Loc} {s : TState Nat} {d p : Nat} {body : LoopBody Nat} {pos : Bool} {c : Cond} (hs : (body.all fun x => sure x.1) = true) (hc : Cond.loop ev s d body p pos = some c) {x0 : Nat} (h0 : (c.eval (.num x0)).isSome) (x : Nat) : (c.eval (.num x)).isSome := by
  unfold Cond.loop at hc
  obtain ⟨b, h1, hc⟩ := bind_iff.1 hc
  cases hc
  simp only [Cond.eval, Option.isSome_map] at h0 ⊢
  obtain ⟨v, h0⟩ := Option.isSome_iff_exists.1 h0
  obtain ⟨z, h2, h3⟩ := Option.bind_eq_some_iff.1 h0
  obtain ⟨z', h4, h5⟩ := body_any (s' := TState.set {} 0 x) (close_ops h1 hs) (fun r => by simp only [TState.set]; split <;> rfl) h2
  rw [h4, Option.bind_some, ← h5, h3]; rfl

/-- The lines at an operand in global memory have no guard, and a size of 1 to 16 bytes; and a poll's body is of such operations. -/
theorem taps_form : ((List.range len).all fun p => match line p with
  | (g, .ld _ sp n ds _) => !glob sp || g.isNone && [1, 2, 4, 8, 16].any (Nat.beq (n * ds.length))
  | (g, .st _ sp n _ xs) => !glob sp || g.isNone && [1, 2, 4, 8, 16].any (Nat.beq (n * xs.length))
  | (g, .atom _ sp n (.alu _) _ _ _) => !glob sp || g.isNone && [1, 2, 4, 8, 16].any (Nat.beq n)
  | (g, .red _ sp n m (.alu _) _ _) => !glob sp || g.isNone && [1, 2, 4, 8, 16].any (Nat.beq (n * m))
  | (g, .spin _ sp n _ _ b _ _) => !glob sp || g.isNone && ([1, 2, 4, 8, 16].any (Nat.beq n) && b.all fun x => sure x.1)
  | (_, .atom ..) | (_, .red ..) => false
  | _ => true) = true := by decide +kernel
theorem size16 {n : Nat} (h : [1, 2, 4, 8, 16].any (Nat.beq n) = true) : n ∣ 16 := by
  simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, Nat.beq_eq] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> decide

theorem unguarded {c P : Bool} {g : Guard Nat} (h : (!c || g.isNone && P) = true) (hc : c = true) : g = none ∧ P = true := by
  subst hc; rw [Bool.not_true, Bool.false_or, Bool.and_eq_true, Option.isNone_iff_eq_none] at h; exact h
/-- What a thread's own access of global memory may be: a load or a store, an update by an operation on numbers, or a poll whose condition has an answer on every number. -/
def Tapped (o : Op Empty .thread) : Prop :=
  (∃ sm v, o = .read sm .ret v) ∨ (∃ sm n, o = .write sm n) ∨ (∃ sm a xs n w v, o = .rmw sm (.atom (.alu a) xs n) w v ∧ (w = none ∨ w = some .ret)) ∨ ∃ sm c v, (o = .read sm (.test c) v ∨ o = .read sm (.wait c) v) ∧ c.obj = false ∧ ∀ x, (c.eval (.num x)).isSome

/-- **An access at an operand in global memory**: its shape; and it touches nothing else. -/
theorem tap_shape (h : Setup k C) {ρ : Valuation} {s z : State} {r : Rec} {t : Thread k} (N : Nx (env k t) ρ s r z) (hv : Valid (env k t) s r z) (hk : tapG (line s.pc).2 = true) {st : List (Ev Loc)} (hst : st ∈ r.own) {b : Access Loc Empty .thread} (hb : Ev.acc b ∈ st) :
    Tapped b.op ∧ ((∃ l ∈ b.fp, Hp k l) → ∀ l ∈ b.fp, Hp k l) := by
  have ht := List.all_eq_true.1 taps_form _ (List.mem_range.2 N.lt)
  obtain ⟨g, i, hl⟩ : ∃ g i, line s.pc = (g, i) := ⟨_, _, rfl⟩
  rw [hl] at hk ht
  have el : ∀ {sp : Win} {n m v : Nat} {ls : List (List Loc)} {fp : List Loc}, glob sp = true → n * m ∣ 16 → (env k t).elems sp n m v = some ls → fp ∈ ls → (∃ l ∈ fp, Hp k l) → ∀ l ∈ fp, Hp k l := fun {sp n m v ls fp} h1 h2 h3 h4 h5 l h6 => by
    obtain ⟨l0, h7, i0, b0, rfl⟩ := h5
    obtain ⟨j', j1, j2⟩ := mem_elems h3 h4 h7
    obtain ⟨j, j3, j4⟩ := mem_elems h3 h4 h6
    obtain ⟨_, h8, -⟩ := bind_iff.1 h3
    exact heap_together h h1 h2 (guard_iff.1 h8) j3 j1 j2 j4
  have by_ : ∀ {sp : Win} {n v : Nat} {fp : List Loc}, glob sp = true → n ∣ 16 → (env k t).bytes sp n n v = some fp → (∃ l ∈ fp, Hp k l) → ∀ l ∈ fp, Hp k l := fun {sp n v fp} h1 h2 h3 h5 l h6 => by
    obtain ⟨l0, h7, i0, b0, rfl⟩ := h5
    obtain ⟨j', j1, j2⟩ := mem_bytes h3 h7
    obtain ⟨j, j3, j4⟩ := mem_bytes h3 h6
    obtain ⟨_, h8, -⟩ := bind_iff.1 h3
    exact heap_together h h1 h2 (guard_iff.1 h8) j3 j1 j2 j4
  have go : ∀ {i : Instr Nat}, line s.pc = (g, i) → g = none → ∃ told pick, Instr.step (env k t) s told pick i = some (r, z) := fun h1 h2 => by subst h2; exact N.step_of h1 hv
  cases i with
  | ld sem sp n ds a =>
    have hk : glob sp = true := hk
    have ht := unguarded ht hk
    obtain ⟨told, pick, hv⟩ := go hl ht.1
    simp only [Instr.step, loadStep, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hv
    obtain ⟨v, -, ls, h1, rfl, -⟩ := hv
    simp only [List.mem_singleton] at hst; subst hst
    obtain ⟨⟨l, j⟩, h5, h6⟩ := List.mem_map.1 hb
    injection h6 with h6; subst h6
    exact ⟨.inl ⟨_, _, rfl⟩, el hk (size16 ht.2) h1 (List.fst_mem_of_mem_zipIdx h5)⟩
  | st sem sp n a xs =>
    have hk : glob sp = true := hk
    have ht := unguarded ht hk
    obtain ⟨told, pick, hv⟩ := go hl ht.1
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hv
    obtain ⟨v, -, ls, h1, ys, -, rfl, -⟩ := hv
    simp only [List.mem_singleton] at hst; subst hst
    obtain ⟨⟨l, j⟩, h5, h6⟩ := List.mem_map.1 hb
    injection h6 with h6; subst h6
    exact ⟨.inr (.inl ⟨_, _, rfl⟩), el hk (size16 ht.2) h1 (List.of_mem_zip h5).1⟩
  | atom sem sp n o0 x a xs =>
    have hk : glob sp = true := hk
    cases o0 with
    | alu o0 =>
      have ht := unguarded ht hk
      obtain ⟨told, pick, hv⟩ := go hl ht.1
      simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hv
      obtain ⟨v, -, ls, h1, ys, -, _, -, rfl, -⟩ := hv
      simp only [List.mem_singleton] at hst; subst hst
      simp only [List.mem_singleton, Ev.acc.injEq] at hb; subst hb
      exact ⟨.inr (.inr (.inl ⟨_, _, _, _, _, _, rfl, .inr rfl⟩)), by_ hk (size16 ht.2) h1⟩
    | _ => cases ht
  | red sem sp n m o0 a xs =>
    have hk : glob sp = true := hk
    cases o0 with
    | alu o0 =>
      have ht := unguarded ht hk
      obtain ⟨told, pick, hv⟩ := go hl ht.1
      simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hv
      obtain ⟨v, -, ls, h1, ys, -, _, -, rfl, -⟩ := hv
      simp only [List.mem_singleton] at hst; subst hst
      obtain ⟨⟨l, j⟩, h5, h6⟩ := List.mem_map.1 hb
      injection h6 with h6; subst h6
      exact ⟨.inr (.inr (.inl ⟨_, _, _, _, _, _, rfl, .inl rfl⟩)), el hk (size16 ht.2) h1 (List.fst_mem_of_mem_zipIdx h5)⟩
    | _ => cases ht
  | spin sem sp n x a body p pos =>
    have hk : glob sp = true := hk
    have ht := unguarded ht hk
    rw [Bool.and_eq_true] at ht
    obtain ⟨told, pick, hv⟩ := go hl ht.1
    simp only [Instr.step] at hv
    obtain ⟨v, -, hv⟩ := bind_iff.1 hv
    obtain ⟨ls, h1, hv⟩ := bind_iff.1 hv
    obtain ⟨c, h2, hv⟩ := bind_iff.1 hv
    obtain ⟨_, h3, hv⟩ := bind_iff.1 hv
    have h4 := (Prod.mk.inj (Option.some.inj hv)).1
    have h6 : c.obj = false := by have h7 := h2; unfold Cond.loop at h7; obtain ⟨_, -, h7⟩ := bind_iff.1 h7; cases h7; rfl
    have h5 := loop_total ht.2.2 h2 (x0 := pick.num 0) (by rw [(guard_iff.1 h3).2]; rfl)
    rw [← h4] at hst
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hst
    rcases hst with rfl | rfl <;> simp only [List.mem_singleton, Ev.acc.injEq] at hb <;> subst hb
    · exact ⟨.inr (.inr (.inr ⟨_, _, _, .inl rfl, h6, h5⟩)), by_ hk (size16 ht.2.1) h1⟩
    · exact ⟨.inr (.inr (.inr ⟨_, _, _, .inr rfl, h6, h5⟩)), by_ hk (size16 ht.2.1) h1⟩
  | _ => cases hk
end Lachesis.MegaMoeEightGpus
