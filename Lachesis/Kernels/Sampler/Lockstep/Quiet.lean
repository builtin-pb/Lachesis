import Kernels.Sampler.Lockstep.Follow

/-! # Nothing goes wrong in a view followed to its end -/
namespace Lachesis.Lockstep.View
open Front Exec Phased

variable {ℓ : KLaunch} {d : KDecoded} (v : View ℓ d) (plain : Plain d) {e a b : v.E} {l : Loc}

/-- Every access of the view, by its thread's record, is one the machine knows. -/
structure Known : Prop where
  clean : ∀ e t q k, v.G.ev e ≠ .own t q k .fail
  fed : ∀ {e t i fp k}, v.Access e t i fp k → (∀ n, k ≠ .write n) → v.Fed e
  apart : ∀ {e t i fp k}, v.Access e t i fp k → ∀ l ∈ fp, ∀ t' : Thread ℓ, t'.1 ≠ t.1 →
    ¬May (Honest ℓ d) (ℓ.env d t'.1 t'.2) false (ℓ.env d t'.1 t'.2).start l
  peace : ∀ {a b : v.E} {c : Fin ℓ.nctas} {u w : Fin ℓ.nthreads} {i j fp k fp' k'}, v.Access a (c, u) i fp k →
    v.Access b (c, w) j fp' k' → rnd (v.rs (c, u)) i = rnd (v.rs (c, w)) j → Compat u fp k w fp' k' ∨ Compat w fp' k' u fp k

theorem Access.live {t i fp k} (h : v.Access e t i fp k) (all : v.front t = (v.rs t).length) : i < v.front t := by
  obtain ⟨r, hr, -⟩ := h.acc; rw [all]; exact (List.getElem?_eq_some_iff.mp hr).1

include plain in
theorem known (all : ∀ t, v.front t = (v.rs t).length) {Q : Fin ℓ.nctas → Cfg ℓ.nthreads → Prop} {N : Nat}
    (ended : ∀ c, v.Ended c (Q c) N) : v.Known := by
  have at_ {e : v.E} {c u i fp k} (h : v.Access e (c, u) i fp k) : i < v.front (c, u) := h.live v (all _)
  refine ⟨?_, fun {e t i fp k} h hk => ?_, fun {e t i fp k} h => ?_, fun {a b c u w i j fp k fp' k'} h h' eq => ?_⟩
  · rintro e ⟨c, u⟩ q k he
    obtain ⟨i, j, r, rfl, -, hr, hx⟩ := v.place he
    have lt : i < v.front (c, u) := by rw [all]; exact (List.getElem?_eq_some_iff.mp hr).1
    obtain ⟨⟨_, _, _, _, A, le, -⟩, -⟩ := ended c
    obtain ⟨_, hr', -, hf⟩ := (A.good u i (lt.trans_le (le u).1) lt).step
    cases hr.symm.trans hr'
    obtain ⟨st, hs, h⟩ := Option.bind_eq_some_iff.mp hx
    exact Bool.noConfusion (hf.symm.trans (StepOut.fails_iff.mpr ⟨st, List.mem_of_getElem? hs, List.mem_of_getElem? h⟩))
  · obtain ⟨c, u⟩ := t
    obtain ⟨⟨C, cnt, base, n, A, le, -⟩, -⟩ := ended c
    have lt := at_ h
    cases k with
    | read => exact (A.good u i (lt.trans_le (le u).1) lt).fed h
    | write n => exact absurd rfl (hk n)
    | atom x k =>
      by_cases old : i < base u
      · exact A.older u i fp x k e old h
      push Not at old
      have he : ∃ u, base u ≤ v.front (c, u) := ⟨u, old.trans lt.le⟩
      obtain ⟨n0, h0⟩ := A.full u i fp x k old (lt.trans_le (le u).1) lt h.acc
      have peace : Peace v c n := fun {a b u w i j fp k fp' k'} ha hb hi hj =>
        A.peace u w i j fp k fp' k' ((at_ ha).trans_le (le u).1) (at_ ha) ((at_ hb).trans_le (le w).1) (at_ hb)
          (hi.trans hj.symm) ha.acc hb.acc
      intro w l hrf
      have ne : fp ≠ [] := List.ne_nil_of_mem (h.mem.mp (v.admitted.wf.rf_wf w l e hrf).2.2.2)
      obtain ⟨_, F⟩ := updates plain peace (A.mem he) ne h0 (fun t' j hc l hl wr => by
        obtain ⟨r0, hr0, ha0⟩ := h.acc
        exact (A.good u i (lt.trans_le (le u).1) lt).apart hr0 ha0 l hl t' hc (v.may plain wr))
        ⟨_, _, h, rfl, A.flat he u i old (lt.trans_le (le u).1).le (by omega)⟩
      exact F.fed w l hrf
  · obtain ⟨c, u⟩ := t
    obtain ⟨⟨C, cnt, base, n, A, le, -⟩, -⟩ := ended c
    have lt := at_ h
    obtain ⟨r, hr, ha⟩ := h.acc
    exact (A.good u i (lt.trans_le (le u).1) lt).apart hr ha
  · obtain ⟨⟨C, cnt, base, n, A, le, -⟩, -⟩ := ended c
    exact A.peace u w i j fp k fp' k' ((at_ h).trans_le (le u).1) (at_ h) ((at_ h').trans_le (le w).1) (at_ h') eq h.acc h'.acc

variable {v}

include plain in
/-- **No two accesses race.** -/
theorem Known.no_race (K : v.Known) : ¬v.G.Race := by
  rintro ⟨l, a, b, wa, mb, ia, ib, la, lb, -, nat, nab, nba, nsame⟩
  have mem (e : v.E) (m : v.G.IsMemOp e) (i : ¬v.G.IsInit e) : (∃ t i fp k, v.Access e t i fp k) ∨ ∃ t, v.Word e t := by
    rcases v.events plain e (K.clean e) with ⟨l, h⟩ | h | h | ⟨t, q, k, ⟨μ, l, o, ins, h⟩ | h⟩
    · exact absurd ⟨_, _, h⟩ i
    · exact .inl h
    · exact .inr h
    all_goals simp [Exec.IsMemOp, Exec.Reads, Exec.Writes, Exec.acc?, h] at m
  rcases mem a (.inr wa) ia with ⟨t, i, fp, k, ha⟩ | ⟨t, ha⟩ <;> rcases mem b mb ib with ⟨t', j, fp', k', hb⟩ | ⟨t', hb⟩
  · obtain ⟨c, u⟩ := t; obtain ⟨c', w⟩ := t'
    have hl := ha.mem.mp la
    have hl' := hb.mem.mp lb
    have hk := ha.writes.mp wa
    have hc : c = c' := by
      by_contra ne
      exact K.apart hb l hl' (c, u) ne (v.may plain (ha.wrote hk hl))
    subst hc
    obtain ⟨op, ea, da⟩ := id ha.ev
    obtain ⟨op', eb, db⟩ := id hb.ev
    obtain ⟨_, -, -, -, hro, -⟩ := v.index.part.events
    rcases Nat.lt_trichotomy (rnd (v.rs (c, u)) i) (rnd (v.rs (c, w)) j) with lt | eq | gt
    · exact nab (v.cause plain ha hb rfl lt)
    swap
    · exact nba (v.cause plain hb ha rfl gt)
    by_cases same : u = w ∧ i ≠ j
    · obtain ⟨rfl, ne⟩ := same
      rcases Nat.lt_or_gt_of_ne ne with lt | gt
      · exact nab (cause_of_po hro ea eb (.inl lt) (by cases da <;> simp) (by cases db <;> simp))
      · exact nba (cause_of_po hro eb ea (.inl gt) (by cases db <;> simp) (by cases da <;> simp))
    rcases Compat.meet (K.peace ha hb eq) hl hl' with q | ⟨rfl, rfl⟩ | ⟨rfl, ⟨n, rfl, rfl⟩ | ⟨⟨x, m, rfl⟩, x', m', rfl⟩⟩
    · exact hk q
    · obtain rfl : i = j := by by_contra ne; exact same ⟨rfl, ne⟩
      obtain ⟨r, hr, h⟩ := ha.acc
      obtain ⟨r', hr', h'⟩ := hb.acc
      rw [hr] at hr'; cases hr'
      exact hk (acc_read plain (((v.run (c, u)).step hr).valid h.ne) h' h)
    · refine nsame ⟨⟨wa, ?_⟩, ⟨hb.writes.mpr (by simp), ?_⟩, by rw [ha.fp_eq, hb.fp_eq], by rw [ha.value, hb.value], by rw [ha.value]⟩
      · rw [ha.reads]; exact fun h => h n rfl
      · rw [hb.reads]; exact fun h => h n rfl
    · exact nat (ha.atomic hb)
  · exact (hb.word lb).2.2 _ (ha.near _ (ha.mem.mp la))
  · exact (ha.word la).2.2 _ (hb.near _ (hb.mem.mp lb))
  · exact nat (.inr ⟨ha.obj.1, hb.obj.1, fun m => by rw [Exec.In, Exec.In, (ha.word la).1, (hb.word lb).1]⟩)

/-- What the barrier's and the meetings' words hold, and a data access reads. -/
theorem Known.value (plain : Plain d) (K : v.Known) : (∀ {t i fp k}, v.Access e t i fp k → (∀ n, k ≠ .write n) → ∃ q, v.G.rv e = .num q) ∧
    (∀ {t}, v.Word e t → v.G.Reads e → (∀ μ m, v.G.In e (.meet t.1 (t.2.val / 32) μ m) → ∃ q, v.G.rv e = .arrived q) ∧
      (v.G.In e (.bar t.1 0) → ∃ s : BarState, v.G.rv e = .bar s ∧ (s.arrived = 0 ∨ s.form = (0, none)))) := by
  constructor
  · intro t i fp k h hk
    have rd := h.reads.mpr hk
    rcases v.admitted.wf.rv_wf e rd with ⟨o, w, l, hrf, hv⟩ | ⟨⟨n, hn, -⟩, -⟩
    · obtain ⟨q, hq⟩ := K.fed h hk w l hrf
      rw [hv, hq] at o; simp [Val.obj] at o
    · exact ⟨n, hn⟩
  · intro t h rd
    refine ⟨fun μ m hm => ?_, fun hm => ?_⟩
    · have hi : ¬v.G.IsInit e := by
        rintro ⟨_, _, h'⟩; cases h <;> rename_i h <;> rw [h'] at h <;> cases h
      exact Exec.Counted.arrived (Warp.meet_counted (.unpaired plain.single) v.later v.index.part.events _ _ _ _) v.index.part.events v.admitted rd hi hm
    · have w := (v.rounds plain).word t
      rw [v.cta] at w
      exact w.rv_bar v.admitted rd hm

/-- A data write writes a number. -/
theorem Known.wrote (plain : Plain d) (K : v.Known) {t i fp k} (h : v.Access e t i fp k) (hw : v.G.Writes e) : ∃ q, v.G.wv e = .num q := by
  cases k with
  | read => exact absurd rfl (h.writes.mp hw)
  | write n => exact ⟨n, h.value⟩
  | atom x m =>
    obtain ⟨q, hq⟩ := (K.value plain).1 h (by simp)
    exact ⟨_, h.update hq⟩

/-- What the given event is not, by computation. -/
local macro "none_ " h:ident : tactic => `(tactic| (
  exact ⟨by simp [Exec.mbUpdate, Exec.upd?, Exec.acc?, $h:ident, Op.mapR], by simp [Exec.issueOf, $h:ident], by simp [Exec.asyncOp, $h:ident]⟩))

include plain in
/-- **Nothing goes wrong.** -/
theorem Known.right (K : v.Known) : ¬v.G.Wrong ∧ ¬v.G.OutsideLifetime ∧ ¬v.G.Leak := by
  obtain ⟨_, -, -, -, -, -, -, hsp, hhome, -⟩ := v.index.part.events
  -- what no event of a plain kernel is
  have kinds (e : v.E) : ¬v.G.mbUpdate e ∧ v.G.issueOf e = none ∧ (∀ c, v.G.asyncOp e ≠ some c) := by
    rcases v.events plain e (K.clean e) with ⟨l, h⟩ | ⟨t, i, fp, k, h⟩ | ⟨t, h⟩ | ⟨t, q, k, ⟨μ, l, o, ins, h⟩ | h⟩
    case inr.inl => obtain ⟨op, ev, hd⟩ := h.ev; cases hd <;> none_ ev
    case inr.inr.inl => cases h <;> rename_i ev <;> none_ ev
    all_goals none_ h
  have space {c l} (h : Near c l) : v.G.space l ≠ .local ∧ v.G.space l ≠ .tmem ∧ (v.G.space l = .shared → v.G.home l = c) := by
    rw [hsp, hhome]
    rcases h with h | ⟨_, _, rfl⟩
    · rcases d.V.spaceOf_gridByte h with h' | h' <;> simp [KLaunch.prog, h']
    · simp [KLaunch.prog, Vars.spaceOf, Loc.home]
  -- a write of an object's state is at an object's word
  have object {w : v.E} {l : Loc} (hw : v.G.Writes w) (hl : v.G.In w l) (ho : (v.G.wv w).obj = true) : ∀ c, ¬Near c l := by
    intro c hn
    rcases v.events plain w (K.clean w) with ⟨l', h⟩ | ⟨t, i, fp, k, h⟩ | ⟨t, h⟩ | ⟨t, q, k, ⟨μ, l, o, ins, h⟩ | h⟩
    · have : l = l' := by simpa [Exec.In, Exec.fp, h] using hl
      subst this
      have : v.G.wv w = ℓ.init d l := by simp [Exec.wv, h]
      rw [this] at ho
      rcases hn with h | ⟨_, _, rfl⟩
      · cases l <;> simp [Loc.ByteAt] at h
        · subst h; simp only [KLaunch.init, Loc.init] at ho; split at ho <;> [skip; split at ho] <;> simp [Val.obj] at ho
        · simp only [KLaunch.init, Loc.init] at ho; split at ho <;> simp [Val.obj] at ho
      · simp [KLaunch.init, Loc.init, Val.obj] at ho
    · obtain ⟨q, hq⟩ := K.wrote plain h hw
      rw [hq] at ho; cases ho
    · exact (h.word hl).2.2 c hn
    all_goals simp [Exec.Writes, Exec.acc?, h] at hw
  refine ⟨?_, ?_, ?_⟩
  · rintro (h | ⟨e, ho, w, l, hrf, hw⟩ | ⟨e, hu, -⟩ | h | ⟨i, w, l, rd, i₂, hi, -⟩ | ⟨e, t, q, k, fail⟩)
    · exact K.no_race plain h
    · have rd := (v.admitted.wf.rf_wf w l e hrf).2.1
      rcases v.events plain e (K.clean e) with ⟨l, h⟩ | ⟨t, i, fp, k, h⟩ | ⟨t, h⟩ | ⟨t, q, k, ⟨μ, l, o, ins, h⟩ | h⟩
      · simp [Exec.Reads, Exec.acc?, h] at rd
      · obtain ⟨q, hq⟩ := K.fed h (h.reads.mp rd) w l hrf
        rw [hq] at hw; cases hw.1
      · rw [h.obj.1] at ho; cases ho
      all_goals simp [Exec.Reads, Exec.acc?, h] at rd
    · exact (kinds e).1 hu
    · rcases h with ⟨e, a, hact, hdef⟩ | ⟨w, w', hco, -, hobj, hr⟩ | ⟨w, l, hst, hwl, hpl⟩
      · rcases v.events plain e (K.clean e) with ⟨l, h⟩ | ⟨t, i, fp, k, h⟩ | ⟨t, h⟩ | ⟨t, q, k, ⟨μ, l, o, ins, h⟩ | h⟩
        · simp [Exec.acc?, h] at hact
        · have val := (K.value plain).1 h
          obtain ⟨op, ev, hd⟩ := h.ev
          cases hd with
          | write n => simp [Exec.acc?, ev, Op.mapR] at hact; subst hact; simp [Op.defined] at hdef
          | read x =>
            obtain ⟨q, hq⟩ := val (by simp)
            simp [Exec.rv, Exec.acc?, ev, Op.mapR] at hq hact
            subst hact; subst hq; simp [Op.defined, Val.obj] at hdef
          | atom x m u =>
            obtain ⟨q, hq⟩ := val (by simp)
            simp [Exec.rv, Exec.acc?, ev, Op.mapR] at hq hact
            subst hact; subst hq; simp [Op.defined, Upd.eval] at hdef
        · have val := (K.value plain).2 h
          cases h with
          | arrive ev | wait ev =>
            obtain ⟨q, hq⟩ := (val (by simp [Exec.Reads, Exec.acc?, ev, Op.mapR, Op.reads])).1 _ _
              (by rw [Exec.In, Exec.fp, ev]; exact List.mem_singleton_self _)
            simp [Exec.rv, Exec.acc?, ev, Op.mapR] at hq hact
            subst hact; subst hq; simp [Op.defined, Upd.eval, Cond.eval] at hdef
          | bar ev | past ev =>
            obtain ⟨q, hq, hs⟩ := (val (by simp [Exec.Reads, Exec.acc?, ev, Op.mapR, Op.reads])).2
              (by rw [Exec.In, Exec.fp, ev]; exact List.mem_singleton_self _)
            simp [Exec.rv, Exec.acc?, ev, Op.mapR] at hq hact
            subst hact; subst hq
            rcases hs with hs | hs <;> simp [Op.defined, Upd.eval, Cond.eval, BarState.arrive, hs] at hdef
        all_goals simp [Exec.acc?, h] at hact
      · obtain ⟨hw, hw', l, hwl, hwl'⟩ := v.admitted.wf.co_wf w w' hco
        have far := object hw hwl hobj
        rcases v.events plain w' (K.clean w') with ⟨l', h⟩ | ⟨t, i, fp, k, h⟩ | ⟨t, h⟩ | ⟨t, q, k, ⟨μ, l, o, ins, h⟩ | h⟩
        · exact v.admitted.co_cycle hco (v.admitted.wf.co_init w' w ⟨_, _, h⟩ hw ⟨l, hwl', hwl⟩
            (by rintro rfl; exact v.admitted.wf.co_irrefl _ hco))
        · exact far _ (h.near _ (h.mem.mp hwl'))
        · cases h <;> rename_i ev <;> simp [Exec.Writes, Exec.Reads, Exec.acc?, ev, Op.mapR, Op.writes, Op.reads] at hw' hr
        all_goals simp [Exec.Writes, Exec.acc?, h] at hw'
      · rcases v.events plain w (K.clean w) with ⟨l', h⟩ | ⟨t, i, fp, k, h⟩ | ⟨t, h⟩ | ⟨t, q, k, ⟨μ, l, o, ins, h⟩ | h⟩
        · simp [Exec.strong, Exec.scope?, Exec.acc?, h] at hst
        · exact (space (h.near _ (h.mem.mp hwl))).1 hpl
        · rw [hsp] at hpl
          have hpl : d.V.spaceOf l = _ := hpl
          rw [(h.word hwl).2.1] at hpl; cases hpl
        all_goals simp [Exec.strong, Exec.scope?, Exec.acc?, h] at hst
    · rw [(kinds w).2.1] at hi; cases hi
    · exact K.clean e t q k fail
  · rintro ⟨y, l, ⟨m, hl, hs, ho⟩ | ⟨-, i, r, h, -⟩, -⟩
    swap
    · rw [(kinds y).2.1] at h; cases h
    rcases v.events plain y (K.clean y) with ⟨l', h⟩ | ⟨t, i, fp, k, h⟩ | ⟨t, h⟩ | ⟨t, q, k, ⟨μ, l, o, ins, h⟩ | h⟩
    · have : l = l' := by simpa [Exec.In, Exec.fp, h] using hl
      subst this
      exact ho (by simp [Exec.originCta, Exec.ctaOf, Exec.thOf, h])
    · obtain ⟨-, h2, h3⟩ := space (h.near _ (h.mem.mp hl))
      rcases hs with hs | hs
      · obtain ⟨op, ev, -⟩ := h.ev
        exact ho (by rw [h3 hs]; simp only [Exec.originCta, ev]; exact h.cta)
      · exact h2 hs
    · rw [hsp] at hs
      have hs : d.V.spaceOf l = _ ∨ d.V.spaceOf l = _ := hs
      rw [(h.word hl).2.1] at hs; rcases hs with h | h <;> cases h
    all_goals simp [Exec.IsMemOp, Exec.Reads, Exec.Writes, Exec.acc?, h] at m
  · rintro ⟨w, ho, -⟩
    have hw := Exec.writes_of_owed ho
    rcases v.events plain w (K.clean w) with ⟨l', h⟩ | ⟨t, i, fp, k, h⟩ | ⟨t, h⟩ | ⟨t, q, k, ⟨μ, l, o, ins, h⟩ | h⟩
    · have : v.G.wv w = ℓ.init d l' := by simp [Exec.wv, h]
      rw [this] at ho
      exact Bool.false_ne_true ((KLaunch.init_owed _ _ _).symm.trans ho)
    · obtain ⟨q, hq⟩ := K.wrote plain h hw
      rw [hq] at ho; cases ho
    · have val := (K.value plain).2 h
      cases h with
      | wait ev | past ev => simp [Exec.Writes, Exec.acc?, ev, Op.mapR, Op.writes] at hw
      | arrive ev =>
        obtain ⟨q, hq⟩ := (val (by simp [Exec.Reads, Exec.acc?, ev, Op.mapR, Op.reads])).1 _ _
          (by rw [Exec.In, Exec.fp, ev]; exact List.mem_singleton_self _)
        simp [Exec.rv, Exec.acc?, ev, Op.mapR] at hq
        subst hq; simp [Exec.wv, Exec.acc?, ev, Op.mapR, Upd.eval, Val.owed] at ho
      | bar ev =>
        obtain ⟨q, hq, hs⟩ := (val (by simp [Exec.Reads, Exec.acc?, ev, Op.mapR, Op.reads])).2
          (by rw [Exec.In, Exec.fp, ev]; exact List.mem_singleton_self _)
        simp [Exec.rv, Exec.acc?, ev, Op.mapR] at hq
        subst hq
        rcases hs with hs | hs <;> simp [Exec.wv, Exec.acc?, ev, Op.mapR, Upd.eval, BarState.arrive, hs, Val.owed] at ho
    all_goals simp [Exec.Writes, Exec.acc?, h] at hw

end Lachesis.Lockstep.View
