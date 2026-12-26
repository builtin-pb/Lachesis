import Kernels.MegaMoeEightGpus.Plain2
import Kernels.MegaMoeEightGpus.Still
import Kernels.MegaMoeEightGpus.Params
import Kernels.MegaMoeEightGpus.Heap
import Kernels.MegaMoeEightGpus.Tm
import Proofs.Kit.Warp.Protect

/-! # The places that a kernel's threads name, and those of them that are safe by their kind

A thread names a byte of its block's shared array or the other block's, a cell of Tensor Memory, one of its two keepers, a byte of its launch's allocations, a parameter, or one of the words by which threads meet. The words of meetings and of named barriers count, whoever comes; the parameters are only loaded. -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

/-- A byte of a block's shared array, a cell of Tensor Memory, its allocator, or the byte by which a pair hands its columns over. -/
def Good (k : Job) (l : Loc) : Prop := (∃ c < 148, ∃ o < smBytes, l = sm k c o) ∨ (∃ c < 148, ∃ x < 128, ∃ y < 512, l = k.own (.cell c x y)) ∨ ∃ c < 148, l = k.own (.alloc c 2) ∨ l = k.own (.hand c)
/-- A byte of one of the launch's allocations, by its place in the list. -/
def InHeap (k : Job) (l : Loc) : Prop := ∃ i b, i < k.ℓ.allocs.length ∧ l = k.own (.heap i b)
/-- The words by which threads meet. -/
def isWord : Front.Loc → Bool | .meet .. | .bar .. | .cround .. | .wg .. => true | _ => false
/-- A byte of one of the launch's parameters. -/
def InPar (k : Job) (l : Loc) : Prop := ∃ q ∈ pars, ∃ j, l = k.own (.byte q.name none j)
/-- What a thread names. -/
def Kind (k : Job) (l : Loc) : Prop := Good k l ∨ InPar k l ∨ InHeap k l ∨ ∃ p, l = k.own p ∧ isWord p = true

theorem locate_kind (h : Setup k C) {t : Thread k} {w : Win} {al n : Nat} {l : Loc} (hl : (env k t).locate w al n = some l) :
    (w ≠ .sp .param → (∃ c < 148, ∃ o < smBytes, l = sm k c o) ∨ (∃ c < 148, ∃ x < 128, ∃ y < 512, l = k.own (.cell c x y)) ∨ InHeap k l) ∧ (w = .sp .param → InPar k l) := by
  have none_ : ∀ {V : KDecoded}, V.V.vars.filter (·.space != .shared) = pars → ∀ {n c u al m : Nat} {sp : Space}, sp ≠ .param → sp ≠ .shared → (V.vars n).locate c u sp al m = none := fun {V} h {n c u al m sp} h1 h2 => by
    rw [V.vars_locate _ h2, V.locate_none h par_space h1 h2]
  have hc := h.cta t
  have heap : ∀ {al m q}, (k.ℓ.allocLoc al m).map k.own = some q → InHeap k q := fun h => by
    obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨i, _, h1, -, -, rfl⟩ := allocLoc_byte hp
    exact ⟨_, _, (List.getElem?_eq_some_iff.1 h1).1, rfl⟩
  refine ⟨fun hw => ?_, ?_⟩
  · rcases w with _ | sp | _
    · rw [env_at] at hl
      obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 hl
      change k.ℓ.locate k.g.d t.1 t.2 .generic al n = some p at hp
      unfold KLaunch.locate at hp
      dsimp only at hp
      split at hp
      · rename_i q hq
        cases hp
        rw [Vars.locateIn_generic, show PTX.vol k.ℓ.clusters.shape = 2 from h.vol] at hq
        split_ifs at hq with h1 h2
        · have hv : (n - sharedGeneric) / PTX.ctaSharedWindow < 2 := Nat.div_lt_of_lt_mul (by omega)
          rw [h.ctaOf hc hv] at hq
          obtain ⟨o, h3, -, rfl⟩ := h.locSm_inv hq
          refine .inl ⟨_, ?_, o, h3, (sm_eq _ _).symm⟩
          change ld t.1 + _ < 148; unfold ld; omega
        · rw [none_ h.dec.nonshared (by decide) (by decide)] at hq; cases hq
        · rw [none_ h.dec.nonshared (by decide) (by decide)] at hq; cases hq
      · exact .inr (.inr (heap (by rw [hp]; rfl)))
    · cases sp with
      | shared => obtain ⟨o, h1, -, h2⟩ := h.own_inv t hl; exact .inl ⟨_, hc, o, h1, h2⟩
      | global => rw [h.global] at hl; exact .inr (.inr (heap hl))
      | tmem =>
        rw [env_at] at hl
        obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 hl
        change (k.g.d.vars k.ℓ.dyn).locateIn (k.ℓ.clusters) t.1 t.2 (.sp .tmem) al n = some p at hp
        simp only [Vars.locateIn] at hp
        split at hp
        · rename_i h1; cases hp; exact .inr (.inl ⟨_, hc, _, h1.1, _, h1.2, rfl⟩)
        · cases hp
      | param => exact absurd rfl hw
      | _ =>
        rw [env_at] at hl
        obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 hl
        replace hp : (k.g.d.vars k.ℓ.dyn).locate t.1 t.2 _ al n = some p := hp
        rw [none_ h.dec.nonshared (by decide) (by decide)] at hp; cases hp
    · obtain ⟨c, o, -, h1, h2, -, h3⟩ := h.both_inv t hl; exact .inl ⟨c, h1, o, h2, h3⟩
  · rintro rfl
    rw [env_at] at hl
    obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 hl
    replace hp : (k.g.d.vars k.ℓ.dyn).locate t.1 t.2 .param al n = some p := hp
    rw [k.g.d.vars_locate _ (sp := .param) (by decide)] at hp
    unfold Vars.locate at hp
    obtain ⟨x, hm, hx⟩ := List.exists_of_findSome?_eq_some hp
    obtain ⟨hm, hs⟩ := List.mem_filter.1 hm
    have hs : x.space = .param := by simpa using hs
    have hq : x ∈ pars := by rw [← h.dec.nonshared]; exact List.mem_filter.2 ⟨hm, by rw [hs]; rfl⟩
    split at hx
    · cases hx; exact ⟨x, hq, _, by simp only [hs]; rfl⟩
    · cases hx

/-- **What a thread names has one of these kinds.** -/
theorem kinds_shut (h : Setup k C) (t : Thread k) : Lie.Shut (env k t) (Kind k) where
  locate {w al n l} hl := by
    by_cases hw : w = .sp .param
    · exact .inr (.inl ((locate_kind h hl).2 hw))
    · rcases (locate_kind h hl).1 hw with h | h | h
      exacts [.inl (.inl h), .inl (.inr (.inl h)), .inr (.inr (.inl h))]
  multi f hf := by rw [(env_multi t).2 h.host.multi] at hf; cases hf
  bar b := by rw [env_bar]; exact .inr (.inr (.inr ⟨_, rfl, rfl⟩))
  round b := by rw [env_round]; exact .inr (.inr (.inr ⟨_, rfl, rfl⟩))
  meet m n := by rw [env_meet]; exact .inr (.inr (.inr ⟨_, rfl, rfl⟩))
  alloc l hl := by
    have hc := h.cta t
    rw [h.alloc_eq t] at hl; cases hl
    exact .inl (.inr (.inr ⟨_, by unfold ld; omega, .inl rfl⟩))
  wg l hl := by rw [env_wg] at hl; cases hl; exact .inr (.inr (.inr ⟨_, rfl, rfl⟩))
  hand p hp := by
    have hc := h.cta t
    rw [pair_hand (t := t) hp, h.even t]
    exact .inl (.inr (.inr ⟨_, by unfold ld; omega, .inr rfl⟩))
  peer p hp l l' hl hk := by
    rw [env_pair] at hp
    obtain ⟨p, hq, rfl⟩ := Option.map_eq_some_iff.1 hp
    have : (if k.g.d.paired then some (pairOf k.ℓ.clusters t.1) else none) = some p := hq
    split at this <;> cases this
    dsimp only at hl
    split at hl
    · rename_i hlo
      obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.1 hl
      cases hl2 : l.2 <;> rw [hl2] at hq <;> simp only [pairOf, reduceCtorEq, Option.map_eq_some_iff] at hq
      rename_i c x y
      obtain ⟨c', h1, rfl⟩ := hq
      obtain ⟨o, p⟩ := l
      obtain rfl : o = some k.κ.val := hlo
      obtain rfl : p = .cell c x y := hl2
      rcases hk with (⟨_, _, _, _, e⟩ | ⟨_, h2, _, hx, _, hy, e⟩ | ⟨_, _, e | e⟩) | ⟨_, _, _, e⟩ | ⟨_, _, _, e⟩ | ⟨p, e, hp⟩
      · rw [sm_def] at e; cases e
      · cases e
        rw [h.peer h2] at h1; cases h1
        exact .inl (.inr (.inl ⟨_, by unfold ld; omega, _, hx, _, hy, rfl⟩))
      · cases e
      · cases e
      · cases e
      · cases e
      · cases e; cases hp
    · cases hl

namespace World
/-- An event of the launch: a thread's own, or of what a thread's record issued. -/
theorem Mine.cases {e : W.E} (h : W.Mine e) : ∃ t : Thread k, (∃ i j y, W.H.ev e = .own t (t, i) j y) ∨ ∃ i0 b n x, W.H.ev e = .unit i0 b ∧ W.H.ev i0 = .own t (t, n) 0 x := by
  obtain ⟨t, ht⟩ := h
  refine ⟨t, ?_⟩
  cases hev : W.H.ev e with
  | init l v => simp [Exec.thOf, hev] at ht
  | own u r j y =>
    simp only [Exec.thOf, hev, Option.some.injEq] at ht; subst ht
    obtain ⟨i, _, _, rfl, -⟩ := own_pos hev
    exact .inl ⟨i, j, y, rfl⟩
  | unit i0 b =>
    simp only [Exec.thOf, hev] at ht
    cases h0 : W.H.ev i0 with
    | init l v => rw [h0] at ht; cases ht
    | unit i b => rw [h0] at ht; cases ht
    | own u r j y =>
      rw [h0] at ht; simp only [Option.some.injEq] at ht; subst ht
      obtain ⟨u, n, v, j', rc, b0, x, -, -, h3, -⟩ := unit_pos hev (.inr ⟨t, r, j, y, h0⟩)
      rw [h0] at h3; cases h3
      exact .inr ⟨i0, b, n, _, rfl, h0⟩
theorem Mine.not_init {e : W.E} (h : W.Mine e) : ¬W.H.IsInit e := by
  rintro ⟨l, v, hi⟩; obtain ⟨t, ht⟩ := h; simp [Exec.thOf, hi] at ht

/-- **An access of the launch, as its record has it**: an access of a step's own stages, or of its copies. -/
theorem Mine.access {e : W.E} (h : W.Mine e) (hm : W.H.IsMemOp e) : ∃ (t : Thread k) (i : Nat) (rc : Rec), (W.runs t)[i]? = some rc ∧ Valid (env k t) (W.st t i) rc (W.st t (i + 1)) ∧ W.Past t i ∧
    ((∃ (j : Nat) (b : Access Loc Empty .thread), W.H.ev e = .own t (t, i) j (.acc b) ∧ (∃ st ∈ rc.own, Ev.acc b ∈ st) ∧ W.H.fp e = b.fp.map k.byte) ∨
      ∃ (i0 : W.E) (b : Access Loc W.E .unit) (un : List (Access Loc Nat .unit)) (b0 : Access Loc Nat .unit), W.H.ev e = .unit i0 b ∧ un ∈ rc.unit ∧ b0 ∈ un ∧ W.H.fp e = b0.fp.map k.byte ∧ b.fp = b0.fp ∧
        (∀ s q w v, b.op = .rmw s q w v → b0.op = .rmw s q w v) ∧ (b.op.writes = b0.op.writes) ∧ (∀ s o v, b0.op = .read s o v ↔ b.op = .read s o v) ∧ (∀ s v, b0.op = .write s v ↔ b.op = .write s v)) := by
  obtain ⟨t, ⟨i, j, x, hev⟩ | ⟨i0, b, n, x, hev, h0⟩⟩ := h.cases
  · obtain ⟨i', n, rc, h1, hr, hx⟩ := own_pos hev
    cases h1
    cases x with
    | acc b =>
      obtain ⟨st, h1, h2⟩ := Option.bind_eq_some_iff.1 hx
      exact ⟨t, i, rc, hr, valid_of_ev hev (by simp) hr, past_of hev, .inl ⟨j, b, hev, ⟨st, List.mem_of_getElem? h1, List.mem_of_getElem? h2⟩, fp_own hev⟩⟩
    | _ => simp [Exec.IsMemOp, Exec.Reads, Exec.Writes, Exec.acc?, hev] at hm
  · obtain ⟨t', n', u, j, rc, b0, x', hr, h1, h2, -, h4, -, h6, h7, h8, h9⟩ := unit_pos hev (.inr ⟨t, _, _, _, h0⟩)
    rw [h0] at h2; cases h2
    obtain ⟨un, g1, g2⟩ := Option.bind_eq_some_iff.1 h1
    have N := W.nx hr
    refine ⟨t, n, rc, hr, ?_, past_of h0, .inr ⟨i0, b, un, b0, hev, List.mem_of_getElem? g1, List.mem_of_getElem? g2, by rw [fp_unit hev, h4], h4, h6, h7, h8, h9⟩⟩
    rcases N.next with hv | hf
    · exact hv
    · rw [(N.fails rfl hf).1] at g1; simp at g1

/-- **What an access of the launch names has one of the kinds**; and it touches the bytes that those places name. -/
theorem Mine.kind {e : W.E} (h : W.Mine e) (hm : W.H.IsMemOp e) {l : Loc} (hl : W.H.In e l) : ∃ l0, Kind k l0 ∧ l = k.byte l0 := by
  obtain ⟨t, i, rc, hr, hv, -, ⟨j, b, -, ⟨st, h1, h2⟩, hf⟩ | ⟨i0, b, un, b0, -, h1, h2, hf, -⟩⟩ := h.access hm
  all_goals
    unfold Exec.In at hl
    rw [hf] at hl
    obtain ⟨l0, h3, rfl⟩ := List.mem_map.1 hl
    refine ⟨l0, ?_, rfl⟩
  · exact (Lie.foot (kinds_shut W.set t) hv).2 st h1 b h2 l0 h3
  · exact (Lie.foot (kinds_shut W.set t) hv).1 un h1 b0 h2 l0 h3

/-- A place of the launch's own that is no byte is a machine's word. -/
theorem own_space {p : Front.Loc} : W.H.space (k.own p) = k.g.d.V.spaceOf p := by
  rw [W.he.space]
  change ((some k.κ.val).bind (k.S.launches[·]?)).elim Space.global (fun g => g.d.V.spaceOf p) = _
  rw [show (some k.κ.val).bind (k.S.launches[·]?) = some k.g from List.getElem?_eq_getElem k.κ.isLt]; rfl
theorem Counted.safe {l : Loc} [(ids k.Th (Nat × Nat) (Nat × Nat) Loc k.S.host).Lone l] (hC : W.H.Counted l) (hs : W.H.space l = .res) : W.H.Protected l (k.prog.Complete W.X.all) :=
  .resource hs hC.reads hC.atomic (fun _ hl _ h => hC.defined W.he W.ha hl h) (fun _ _ hw _ hl _ => hC.owed W.he W.ha hw hl)

/-- **The words of a warp's meetings.** -/
theorem safe_meet (W : World k C) (c w μ n : Nat) : W.H.Protected (k.own (.meet c w μ n)) (k.prog.Complete W.X.all) := Counted.safe (Crew.meet_counted W.later W.he c w μ n) (by rw [own_space]; rfl)

end World

/-- The lines that reach a parameter: a load of one; the others with that form name other windows, or start what reaches none. -/
theorem par_lines : ((List.range len).all fun p => match line p with
  | (none, .ld .weak (.sp .param) ..) | (none, .spin _ (.sp .global) ..) | (none, .waitLoop ..) | (none, .commit _ (some _)) | (none, .mma ..) | (none, .tcCp ..) => true
  | (_, i) => farPar i) = true := by decide +kernel

/-- **A parameter is only read, by a plain load** or for a product. -/
theorem par_read (h : Setup k C) {ρ : Valuation} {s s' : State} {r : Rec} {t : Thread k} (N : Nx (env k t) ρ s r s') (hv : Valid (env k t) s r s') {l : Loc} (hp : Par k l) :
    (∀ st ∈ r.own, ∀ b, Ev.acc b ∈ st → l ∈ b.fp → ∃ v, b.op = .read .weak .ret v) ∧ ∀ un ∈ r.unit, ∀ b ∈ un, l ∈ b.fp → ∃ o v, b.op = .read .weak (.feed o) v := by
  have wr : ∀ {fp}, Holds r fp true → l ∉ fp := fun hh hl => par_kept h N hv hh hl hp
  have hw := List.all_eq_true.1 par_lines s.pc (List.mem_range.2 N.lt)
  have far : (∀ g i, line s.pc = (g, i) → farPar i = true) → (∀ st ∈ r.own, ∀ b, Ev.acc b ∈ st → l ∉ b.fp) ∧ ∀ un ∈ r.unit, ∀ b ∈ un, l ∉ b.fp := fun hf => by
    obtain ⟨h1, h2⟩ := blind_foot h hv fun g i hc => hf g i (by rw [N.fetch] at hc; exact Option.some.inj hc)
    exact ⟨fun st h3 b h4 h5 => h2 st h3 b h4 l h5 hp, fun un h3 b h4 h5 => h1 un h3 b h4 l h5 hp⟩
  split at hw
  · rename_i hl
    obtain ⟨_, _, _, _, -, -, rfl, -⟩ := N.rec_ld hl hv
    refine ⟨fun st h1 b h2 _ => ?_, by simp⟩
    rw [List.mem_singleton] at h1; subst h1
    obtain ⟨_, -, h3⟩ := List.mem_map.1 h2
    injection h3 with h3; subst h3; exact ⟨_, rfl⟩
  · rename_i hl
    obtain ⟨told, pick, h1⟩ := N.step_of hl hv
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h1
    obtain ⟨v, -, ls, h1, _, -, _, -, rfl, -⟩ := h1
    refine ⟨fun st h2 b h3 h4 => ?_, by simp⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
    exfalso
    obtain ⟨j, -, h5⟩ := mem_bytes h1 (l := l) (by rcases h2 with rfl | rfl <;> (injection List.mem_singleton.1 h3 with h3; subst h3; exact h4))
    exact win_np h (by decide) h5 hp
  · rename_i hl
    obtain ⟨v, ls, vq, u0, u1, -, h1, -, rfl⟩ := N.rec_wait hl hv
    refine ⟨fun st h2 b h3 h4 => ?_, by simp⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
    exfalso
    obtain ⟨j, -, h5⟩ := mem_bytes h1 (l := l) (by rcases h2 with rfl | rfl <;> (injection List.mem_singleton.1 h3 with h3; subst h3; exact h4))
    exact win_np h (by decide) h5 hp
  · rename_i hl
    obtain ⟨told, pick, h1⟩ := N.step_of hl hv
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h1
    obtain ⟨_, -, _, -, _, -, us, hu, rfl, -⟩ := h1
    refine ⟨by simp, fun un h2 b h3 h4 => ?_⟩
    obtain ⟨⟨⟨dw, ad⟩, j⟩, -, hj⟩ := mapM_mem hu un h2
    simp only [Option.bind_eq_some_iff, Option.some.injEq] at hj
    obtain ⟨_, -, ls, hls, rfl⟩ := hj
    have h3' := h3
    rw [List.mem_singleton] at h3; subst h3
    exact (wr (.inr ⟨_, h2, _, h3', rfl, by simp [Access.signal, Op.writes]⟩) h4).elim
  · rename_i hl
    obtain ⟨x, ss, rs, ds, v, u, -, -, h2, h3⟩ := N.rec_mma hl hv
    have ho := h3
    refine ⟨fun st h4 b h5 => ?_, fun un h4 b h5 h6 => ?_⟩
    · rw [h3] at h4; simp at h4; subst h4; simp at h5
    · rw [h3] at h4
      have h7 := h4
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 h4
      rcases List.mem_append.1 h5 with h8 | h8
      · obtain ⟨_, -, rfl⟩ := List.mem_map.1 h8; exact ⟨_, _, rfl⟩
      · exfalso
        split at h8
        · cases h8
        · have h9 := List.mem_singleton.1 h8
          exact wr (.inr ⟨_, by rw [h3]; exact h7, b, h5, rfl, by rw [h9]; simp [Op.writes]⟩) h6
  · rename_i hl
    obtain ⟨_, _, _, _, -, -, -, -, h2, -, h3⟩ := N.rec_cp hl hv
    refine ⟨fun st h4 b h5 => ?_, fun un h4 b h5 h6 => ?_⟩
    · rw [h2] at h4; simp at h4; subst h4; simp at h5
    · obtain ⟨_, -, _, -, ls, cs, u, rfl, -⟩ := h3 un h4
      have h5' := h5
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h5
      rcases h5 with h5 | h5
      · exact ⟨_, _, by rw [h5]⟩
      · exact (wr (.inr ⟨_, h4, b, h5', rfl, by rw [h5]; simp [Op.writes]⟩) h6).elim
  · rename_i g i _ _ _ _ _ _ hl
    obtain ⟨h1, h2⟩ := far fun g' i' e => by rw [hl] at e; cases e; exact hw
    exact ⟨fun st h3 b h4 h5 => (h1 st h3 b h4 h5).elim, fun un h3 b h4 h5 => (h2 un h3 b h4 h5).elim⟩

namespace World
theorem par_event {e : W.E} {l : Loc} (hp : Par k l) (hi : ¬W.H.IsInit e) (hl : W.H.In e l) : W.H.Data e ∧ ¬W.H.Writes e := by
  obtain ⟨n, j, rfl⟩ := hp
  haveI : (ids k.Th (Nat × Nat) (Nat × Nat) Loc k.S.host).Lone (k.own (.byte n none j)) := lone_own k.S (by intro _ _ h; cases h)
  have hM : W.Mine e := by
    rcases mine hl with ⟨v, h⟩ | ⟨t, h, -⟩
    · exact absurd ⟨_, _, h⟩ hi
    · exact ⟨t, h⟩
  have hm : W.H.IsMemOp e := by
    obtain ⟨t, ⟨i, j, x, hev⟩ | ⟨i0, b, n, x, hev, -⟩⟩ := hM.cases
    · cases x with
      | acc b => obtain ⟨_, op⟩ := b; cases op <;> simp [Exec.IsMemOp, Exec.Reads, Exec.Writes, Exec.acc?, hev, Op.mapR, Op.reads, Op.writes]
      | meet l o y =>
        exfalso
        have h1 := (in_own hev).1 hl
        obtain ⟨i', n', rc, h2, hr, hx⟩ := own_pos hev
        cases h2
        have h2 := (meets_at hr ⟨_, _, hx⟩)
        obtain ⟨-, h2, -⟩ := h2
        simp only [Ev.fp, List.mem_singleton] at h1
        rw [h2] at h1; cases h1
      | _ => have h1 := (in_own hev).1 hl; cases h1
    · obtain ⟨_, op⟩ := b; cases op <;> simp [Exec.IsMemOp, Exec.Reads, Exec.Writes, Exec.acc?, hev, Op.reads, Op.writes]
  obtain ⟨t, i, rc, hr, hv, -, ⟨j', b, hev, ⟨st, h1, h2⟩, -⟩ | ⟨i0, b, un, b0, hev, h1, h2, -, h3, -, -, h6, -⟩⟩ := hM.access hm
  · obtain ⟨v, h3⟩ := (par_read W.set (W.nx hr) hv ⟨_, _, rfl⟩).1 st h1 b h2 ((in_own hev).1 hl)
    obtain ⟨fp, op⟩ := b
    simp only at h3; subst h3
    exact ⟨.read hev, by simp [Exec.Writes, Exec.acc?, hev, Op.mapR, Op.writes]⟩
  · obtain ⟨o, v, h4⟩ := (par_read W.set (W.nx hr) hv ⟨_, _, rfl⟩).2 un h1 b0 h2 (by rw [← h3]; exact (in_unit hev).1 hl)
    have h4 := (h6 _ _ _).1 h4
    obtain ⟨fp, op⟩ := b
    simp only at h4; subst h4
    exact ⟨.unit_read hev, by simp [Exec.Writes, Exec.acc?, hev, Op.writes]⟩

/-- **The parameters are only loaded.** -/
theorem safe_par (hx : k.prog.Executes W.X.all W.H) {q : Var} {m j : Nat} (hq : pars[m]? = some q) : W.H.Protected (k.own (.byte q.name none j)) (k.prog.Complete W.X.all) := by
  refine hx.read_only W.ha ⟨_, init_par k W.set hq j⟩ ?_ fun hi hl => par_event ⟨_, _, rfl⟩ hi hl
  rw [own_space]
  simp only [Vars.spaceOf]; split <;> simp
end World
end Lachesis.MegaMoeEightGpus
