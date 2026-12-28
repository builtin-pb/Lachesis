import Kernels.AllReduceSglOneFence.Tally

/-! # Whoever goes on after a wait has heard every rank

A pass reads what one change left, and at least `θ`. The takes among the changes up to that one are those of the calls before (`source`), and no more has been taken than had come (`solvent`); so what had come is all that those calls sent and `θ` more (`enough`). That these are the arrivals waited for is not in the count: a fast rank's next arrival may stand for a slow rank's. But that fast rank had passed the wait before, and so on back, and two cannot have stood for each other, as base causality has no cycle. So behind every pass is each rank (`heard`), and behind a rank's pass over its own word each of its blocks (`joined`). -/

namespace Lachesis.AllReduceSglOneFence
open Front Flow Exec

namespace Hist
open Host (pay due Sends Looks Leads Heads isSum slot nums want)
variable {S : Launches} {h : Hist S} {t u v : S.Thread} {e e' f p s T : h.E} {a b i j k n m q c θ : Nat} {x y : Ev (Option Nat × Loc)}

/-- What publishes the arrival at label `b` of thread `u`: itself, or the fence before a rank's last ones. -/
def Pub (h : Hist S) (u : S.Thread) (b : Nat) (f : h.E) : Prop := ∃ l k x, h.At f u l k x ∧ 10 < l ∧ (l = b ∨ Heads u ∧ l = far + 14 ∧ l < b)

/-- The publication of an arrival up to `s` reaches whoever read `s`. -/
theorem published (hp : h.Pass t a c θ p) (hs : h.Step (t.1.val % 8) c s) (rf : h.X.ReadsFrom s p) (he : e ∈ h.upto (t.1.val % 8) c s) (A : h.Adds u b (t.1.val % 8) c 1 e) : ∃ f, h.Pub u b f ∧ h.X.BasePath f p := by
  obtain ⟨-, v, hp⟩ := hp
  obtain ⟨se, le⟩ := mem_upto.1 he
  obtain ⟨ord, w, d, hu⟩ := A
  have cn := h.counted (c := c) (show t.1.val % 8 < 8 by omega)
  have strongp : ∀ {a}, h.Step (t.1.val % 8) c a → h.X.MorallyStrong a p := fun ha => by
    obtain ⟨_, _, _, _, _, hu, hq, -, he⟩ := ha.ev
    exact strong he hp hq hu (fun _ => rfl) rfl rfl
  have ne : e ≠ p := by rintro rfl; have := (hu.is hp).2.2.1; omega
  have last : h.X.ReadsFrom s p ∧ h.X.AtomicWith s p := ⟨rf, (strongp hs).atomic⟩
  have obs : Relation.TransGen (fun a b => h.X.ReadsFrom a b ∧ h.X.AtomicWith a b) e p := by
    rcases le with rfl | co
    · exact .single last
    · exact .tail (cn.chain h.ok e (mem_steps.2 se) s (mem_steps.2 hs) co) last
  have O : h.X.Obs e p := .inr ⟨obs, strongp se⟩
  have ac : h.X.acq p = true := by simp [acq, acc?, hp.ev, Op.acq]
  have head := heads_own hp.ev rfl (fun _ => rfl)
  have rel_ : ord = .release → ∃ f, h.Pub u b f ∧ h.X.BasePath f p := fun o => by
    subst o
    have b1 : 10 < b := by
      have fr : far = 2 ^ 40 := rfl
      rcases d.kind with ⟨-, ⟨-, ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩⟩ | ⟨ne, -⟩⟩ <;> first | exact absurd rfl ne | omega
    exact ⟨e, ⟨b, 0, _, hu, b1, .inl rfl⟩, Sync.base (Sync.of_obs O (by simp [rel, acc?, hu.ev, Op.rel]) head ac (strongp se) ne) (not_restrictedFence_acc hu.ev) (not_restrictedFence_acc hp.ev)⟩
  obtain ⟨-, ⟨-, ⟨-, -, -, -, -, -, o⟩ | ⟨-, -, -, -, o⟩ | ⟨rfl, rfl, -, H⟩⟩ | ⟨ne, -⟩⟩ := d.kind
  · exact rel_ o
  · exact rel_ o
  · have lt : far + 14 < far + 21 + 2 * (t.1.val % 8) := by omega
    obtain ⟨f, hf⟩ := hu.before (.inl lt) (Host.Line.mem _ _ (.release H) (by decide)) (k := 0) rfl (List.mem_singleton_self _)
    have pat : h.X.RelPattern f e := by
      refine ⟨by simp [rel, hf.ev], .inr ⟨?_, .inl ⟨hf.po hu (.inl lt), .inl ?_⟩⟩⟩
      · simp [Exec.strong, scope?, acc?, hu.ev, Op.scope?]
      · simp [Writes, acc?, hf.ev]
    have mf : h.X.MorallyStrong f p := by
      refine ⟨.inr ⟨?_, ?_⟩, hf.plain.2.trans hp.plain.2.symm, ?_⟩
      · simp [ScopeIncludes, scope?, hf.ev]
      · simp [ScopeIncludes, scope?, hp.ev, acc?, Op.scope?, AllReduceSglOneFence.reach]
      · simp [IsMemOp, Exec.Reads, Writes, acc?, hf.ev]
    refine ⟨f, ⟨_, 0, _, hf, by omega, .inr ⟨H, rfl, lt⟩⟩, Sync.base ⟨.inr ⟨e, p, pat, O, head, ac, .inl rfl⟩, mf, ?_⟩ ?_ (not_restrictedFence_acc hp.ev)⟩
    · rintro rfl; have eq := (hf.is hp).2.2.2; cases eq
    · simp [IsRestrictedFence, hf.ev]
  · exact absurd rfl ne

/-- **Where a pass read**: one change, that left `θ` or more. What the rank took in the calls before is among those up to it, and what it takes from then on is not. -/
theorem source (hp : h.Pass t a c θ p) : ∃ s, h.Step (t.1.val % 8) c s ∧ h.X.ReadsFrom s p ∧ (∃ v, θ ≤ v ∧ h.X.wv s = .num v) ∧
    (∀ i T, h.Takes (t.1.val % 8) c i T → i < t.1.val / 24 → T ∈ h.upto (t.1.val % 8) c s) ∧ ∀ u n T, h.Adds u (pay c) (t.1.val % 8) c n T → t.1.val % 8 = u.1.val % 8 → (t.1.val < u.1.val ∨ t = u) → h.X.co s T := by
  obtain ⟨d, v, he⟩ := id hp
  obtain ⟨big, low, pos, top⟩ := d.lt
  have hc : c < 2 := d.isSum.2
  have cn := h.counted (c := c) (show t.1.val % 8 < 8 by omega)
  have fp' := fp_word he rfl (show t.1.val % 8 < 8 by omega)
  have rdp : h.X.Reads p := by simp [Exec.Reads, acc?, he.ev, Op.reads]
  have strongp : ∀ {a}, h.Step (t.1.val % 8) c a → h.X.MorallyStrong a p := fun ha => by
    obtain ⟨_, _, _, _, _, hu, hq, -, he'⟩ := ha.ev
    exact strong he' he hq hu (fun _ => rfl) rfl rfl
  have from_ : ∀ {w l}, h.X.rf w l p → h.X.IsInit w ∨ h.Step (t.1.val % 8) c w := fun rf => by
    obtain ⟨ww, -, lw, lp⟩ := h.ok.wf.rf_wf _ _ _ rf
    exact word_writes (by omega) (by rwa [In, fp'] at lp) ww lw
  have ans : (short θ).eval (h.X.rv p) = some true := by
    have := h.ok.blocks_answers he.ev rfl
    simpa [rv, acc?, he.ev, Op.rv?, Op.answers] using this
  have len : (cell (t.1.val % 8) c).length = 4 := by simp [cell, bytes]
  have some_ : ∃ s l, h.X.rf s l p ∧ h.Step (t.1.val % 8) c s := by
    by_contra no
    push Not at no
    obtain ⟨x, hx, eq⟩ := rv_of_inits h.ok rdp fp' 0 (fun w l rf => (from_ rf).resolve_right (no w l rf)) (fun j l v w hl hw => by
      have := cell_init (h := h) (by omega) (by omega) hl ⟨_, _, hw⟩ (by simp [In, Exec.fp, hw])
      simp only [wv, hw] at this
      simpa using this) fun l hl => by rw [cell_space hl]; rfl
    have lt := h.ok.rv_num_lt rdp hx
    rw [fp', width_sum (k := 8) fun l hl => by rw [cell_space hl]; rfl] at lt
    rw [len] at lt eq
    rw [hx, short_num (by omega) top] at ans
    omega
  obtain ⟨s, l0, rf0, ss⟩ := some_
  have whole : h.X.ReadsFrom s p := h.ok.readsFrom rf0 (strongp ss).atomic fun v l rf => (from_ rf).imp id fun sv => .inl (strongp sv).atomic
  have wvs := leaves (by omega) (by omega) ss
  have rv_ : h.X.rv p = h.X.wv s := h.ok.rv_eq rdp whole.2 (ss.fp.trans fp'.symm) (.inr ⟨_, 8, wvs, fun l hl => by rw [fp'] at hl; rw [cell_space hl]; rfl, by
    rw [fp', len]; exact Nat.mod_lt _ (by decide)⟩)
  refine ⟨s, ss, whole, ⟨_, ?_, wvs⟩, ?_, ?_⟩
  · rwa [rv_, wvs, short_num (Nat.mod_lt _ (by decide)) top] at ans
  · rintro i T hT lt
    have sT := hT.step
    obtain ⟨u, rfl, H, r, _, _, -, hT⟩ := hT
    have l : u.1.val < t.1.val := by have := sum_at H.1.1; have := sum_at d.isSum.1.1; omega
    have ca := seen hT.thOf he big l r
    have n0 : T ≠ p := by rintro rfl; obtain ⟨rfl, -⟩ := hT.is he; omega
    exact mem_upto.2 ⟨sT, or_iff_not_imp_left.2 fun ne => h.ok.co_of_cause_rf (whole.2 _ (by rw [In, fp']; exact cell_zero)) sT.writes (sT.in_ cell_zero) ne n0 ca⟩
  · rintro u n T hT same later
    have sT : h.Step (t.1.val % 8) c T := ⟨_, _, _, hT⟩
    obtain ⟨_, _, -, hT⟩ := hT
    have fr : far = 2 ^ 40 := rfl
    have bf : h.X.Before p T := by
      rcases later with lt | rfl
      · obtain ⟨w, g, po, aw, -⟩ := after he.thOf hT (by unfold pay; split <;> omega) lt same
        exact g.before.trans (g.holds aw (.inl po) (.inl (.inl sT.writes)))
      · exact .single (.inl (.inl ⟨.inl (by simp [blocks, acc?, he.ev, Op.blocks]), he.po hT (.inl low), .inl (by simp [acq, acc?, he.ev, Op.acq])⟩))
    have dep : h.X.Before s p := .single (.inr (.inr ⟨_, rf0⟩))
    have ne : s ≠ T := by rintro rfl; exact h.ok.noThinAir _ (dep.trans bf)
    refine (h.ok.wf.co_total s T ss.writes sT.writes (ss.overlap sT) ne).resolve_right fun co => ?_
    have ch := cn.chain h.ok T (mem_steps.2 sT) s (mem_steps.2 ss) co
    have : h.X.Before T s := Relation.TransGen.mono (fun _ _ e => .inr (.inr ⟨_, e.1.1.choose_spec⟩)) _ _ ch
    exact h.ok.noThinAir _ ((this.trans dep).trans bf)

/-- **No more has been taken than had come.** -/
theorem solvent : ∀ m {q s}, (h.upto q c s).card = m → h.Step q c s → due c * (h.tks q c s).card ≤ (h.arrs q c s).card := by
  classical
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro q s hm hs
  rcases (h.tks q c s).eq_empty_or_nonempty with z | ne
  · rw [z]; simp
  -- the last that was taken, and the change that its taker had read
  obtain ⟨T, hT, max⟩ := (h.tks q c s).exists_max_image (fun e => h.X.launchAt e / 24) ne
  obtain ⟨mT, i, tk⟩ := mem_tks.1 hT
  obtain ⟨u, rfl, H, rfl, A⟩ := id tk
  obtain ⟨_, _, d, hu⟩ := id A
  have hc := d.isSum.2.2
  obtain ⟨p, hp⟩ := went_on (Looks.call H hc) hu (by have fr : far = 2 ^ 40 := rfl; unfold pay; split <;> omega) rfl (.inr ⟨rfl, (Looks.call H hc).lt.2.1⟩)
  obtain ⟨s', ss, -, ⟨v, hv, wv⟩, old, late⟩ := source hp
  have co := late u _ T A rfl (.inr rfl)
  have ms : s' ∈ h.upto (u.1.val % 8) c s := upto_trans (mem_upto.2 ⟨ss, .inr co⟩) mT hs
  have sub : h.upto (u.1.val % 8) c s' ⊆ h.upto (u.1.val % 8) c s := fun e he => upto_trans he ms hs
  have small : (h.upto (u.1.val % 8) c s').card < m := hm ▸ Finset.card_lt_card (Finset.ssubset_iff_of_subset sub |>.2 ⟨T, mT, fun bad => by
    rcases (mem_upto.1 bad).2 with rfl | co'
    · exact h.ok.wf.co_irrefl _ co
    · exact h.ok.co_cycle co co'⟩)
  have I := ih _ small rfl ss
  have L := leaves_num (by omega) ss
  rw [wv] at L
  have L := Val.num.inj L
  have K : (h.tks (u.1.val % 8) c s).card ≤ (h.tks (u.1.val % 8) c s').card + 1 := by
    refine (Finset.card_le_card (t := insert T (h.tks (u.1.val % 8) c s')) fun e he => ?_).trans (Finset.card_insert_le _ _)
    obtain ⟨me, i, te⟩ := mem_tks.1 he
    have := max e he
    have ca : h.X.launchAt e / 24 = i := by obtain ⟨w, rfl, -, -, _, _, -, hw⟩ := id te; rw [hw.launchAt]
    simp only [ca, hu.launchAt] at this
    rcases Nat.lt_or_eq_of_le this with lt | rfl
    · exact Finset.mem_insert_of_mem (mem_tks.2 ⟨old i e te lt, i, te⟩)
    · rw [te.inj tk]; exact Finset.mem_insert_self _ _
  have M : (h.arrs (u.1.val % 8) c s').card ≤ (h.arrs (u.1.val % 8) c s).card := Finset.card_le_card fun e he => mem_arrs.2 ((mem_arrs.1 he).imp_left (sub ·))
  rcases (by omega : c = 0 ∨ c = 1) with rfl | rfl <;> simp only [due] at * <;> simp at * <;> omega

/-- A launch of a rank's before another. -/
theorem took (he : h.At e u b n y) (big : 10 < b) (s : isSum u) (hc : c < 2) (hi : i < u.1.val / 24) : ∃ T, h.Takes (u.1.val % 8) c i T := by
  have a1 := sum_at s
  obtain ⟨w, W, wl⟩ := h.head (j := i) (r := u.1.val % 8) (by omega) (by have := u.1.isLt; omega)
  have d := Sends.pay W hc
  obtain ⟨T, hT⟩ := ago he big (t := w) (by omega) (.inl (by omega)) (d.mem h.toHost) (k := 0) rfl (List.mem_singleton_self _)
  have r : w.1.val % 8 = u.1.val % 8 := by omega
  rw [r] at d hT
  exact ⟨T, w, by omega, W, r, _, _, d, hT⟩

/-- **A pass in call `j` counts all of the calls before, and `θ` more.** -/
theorem enough (hp : h.Pass t a c θ p) : ∃ s, h.Step (t.1.val % 8) c s ∧ due c * (t.1.val / 24) + θ ≤ (h.arrs (t.1.val % 8) c s).card ∧
    ∀ e ∈ h.upto (t.1.val % 8) c s, ∀ u b, h.Adds u b (t.1.val % 8) c 1 e → ∃ f, h.Pub u b f ∧ h.X.BasePath f p := by
  obtain ⟨s, ss, rf, ⟨v, hv, wv⟩, old, -⟩ := source hp
  refine ⟨s, ss, ?_, fun e he u b A => published hp ss rf he A⟩
  obtain ⟨d, _, he⟩ := hp
  have hc := d.isSum.2
  have K := tks_ge (h := h) (q := t.1.val % 8) (c := c) (s := s) (n := t.1.val / 24) fun i hi => let ⟨T, hT⟩ := took he d.lt.1 d.isSum.1.1 hc hi; ⟨T, old i T hT hi, hT⟩
  have I := solvent _ rfl ss
  have L := leaves_num (by omega) ss
  rw [wv] at L
  have L := Val.num.inj L
  rcases (by omega : c = 0 ∨ c = 1) with rfl | rfl <;> simp only [due] at * <;> simp at * <;> omega

/-- So arrival `b`, if the wait is for it, is there; or one that comes only after the same wait has been passed. -/
theorem someone (hp : h.Pass t a c θ p) (hb : b ∈ want (t.1.val % 8) c θ) : ∃ u l f, h.Pub u l f ∧ h.X.BasePath f p ∧ (∃ e, h.Adds u l (t.1.val % 8) c 1 e) ∧
    (u.1.val / 24 = t.1.val / 24 ∧ (slot u l c = b ∨ slot u l c ∉ want (t.1.val % 8) c θ) ∨ t.1.val / 24 < u.1.val / 24) := by
  classical
  obtain ⟨s, ss, many, path⟩ := enough hp
  obtain ⟨cw, sub⟩ := Host.card_want (show t.1.val % 8 < 8 by omega) hp.1
  by_contra no
  push Not at no
  have le := arrs_le (h := h) (q := t.1.val % 8) (c := c) (s := s) (V := Finset.range (t.1.val / 24) ×ˢ nums (t.1.val % 8) c ∪ {t.1.val / 24} ×ˢ (want (t.1.val % 8) c θ).erase b) fun e he i b' hA => by
    have mem := hA.mem
    obtain ⟨u, l, rfl, rfl, A⟩ := hA
    obtain ⟨f, hf, pf⟩ := path e he u l A
    obtain ⟨n1, n2⟩ := no u l f hf pf ⟨e, A⟩
    rcases Nat.lt_or_eq_of_le n2 with lt | eq
    · exact Finset.mem_union_left _ (Finset.mem_product.2 ⟨Finset.mem_range.2 lt, mem⟩)
    · obtain ⟨m1, m2⟩ := n1 eq
      exact Finset.mem_union_right _ (Finset.mem_product.2 ⟨Finset.mem_singleton.2 eq, Finset.mem_erase.2 ⟨m1, m2⟩⟩)
  have le := le.trans (Finset.card_union_le _ _)
  rw [Finset.card_product, Finset.card_product, Finset.card_range, Finset.card_singleton, Host.card_nums (by omega), Finset.card_erase_of_mem hb, cw, Nat.mul_comm] at le
  have := hp.1.lt
  omega

theorem passes_wf (h : Hist S) : WellFounded fun a b : {e // ¬h.X.IsInit e} => h.X.BasePath a.1 b.1 := by
  have fin : Finite {e // ¬h.X.IsInit e} := (h.graph.finite_own (Q := fun e => ¬h.X.IsInit e) fun e hi => by
    obtain ⟨t, a, k, x, he⟩ := (h.init_or_at e).resolve_left hi
    exact ⟨_, _, _, _, he.ev⟩).to_subtype
  have : IsTrans {e // ¬h.X.IsInit e} fun a b => h.X.BasePath a.1 b.1 := ⟨fun _ _ _ => .trans⟩
  have : Std.Irrefl fun a b : {e // ¬h.X.IsInit e} => h.X.BasePath a.1 b.1 := ⟨fun a p => h.ok.baseAcyclic _ p⟩
  exact Finite.wellFounded_of_trans_of_irrefl _

/-- **Behind every pass is each rank**: something of its sum in that call; and behind its last pass, the end of all that rank's blocks. -/
theorem heard (hp : h.Pass t a 0 θ p) (hb : b < 8) :
    ∃ u f l k x, h.At f u l k x ∧ 10 < l ∧ u.1.val = 24 * (t.1.val / 24) + 8 + b ∧ h.X.BasePath f p ∧ (a = 31 ∨ Heads u ∧ far + 12 < l) := by
  have ni : ¬h.X.IsInit p := by obtain ⟨-, _, he⟩ := hp; exact not_init_own he.ev
  generalize hP : (⟨p, ni⟩ : {e // ¬h.X.IsInit e}) = P
  induction P using h.passes_wf.induction generalizing t p with
  | _ P ih =>
  subst hP
  have fr : far = 2 ^ 40 := rfl
  obtain ⟨d, v, he⟩ := id hp
  have a1 := sum_at d.isSum.1.1
  have kind := d.kind
  -- another rank's pass of the same wait, and so the rank by it
  have by_ : ∀ {w p'}, h.Pass w a 0 θ p' → w.1.val / 24 = t.1.val / 24 → h.X.BasePath p' p → ∃ u f l k x, h.At f u l k x ∧ 10 < l ∧ u.1.val = 24 * (t.1.val / 24) + 8 + b ∧ h.X.BasePath f p ∧ (a = 31 ∨ Heads u ∧ far + 12 < l) := fun {w p'} hp' eq path => by
    have ni' : ¬h.X.IsInit p' := by obtain ⟨-, _, he⟩ := hp'; exact not_init_own he.ev
    obtain ⟨u, f, l, k, x, r1, r2, r3, r4, r5⟩ := ih ⟨p', ni'⟩ path hp' ni' rfl
    exact ⟨u, f, l, k, x, r1, r2, by rw [r3, eq], r4.trans path, r5⟩
  by_cases own : a = 31 ∧ b = t.1.val % 8
  · obtain ⟨rfl, rfl⟩ := own
    obtain ⟨f, hf⟩ := he.before (.inr ⟨rfl, Nat.zero_lt_one⟩) (d.mem h.toHost) (k := 0) rfl (List.mem_singleton_self _)
    exact ⟨t, f, _, _, _, hf, by decide, a1, hf.path he (.inr ⟨rfl, Nat.zero_lt_one⟩), .inl rfl⟩
  obtain ⟨u, l, f, ⟨l', k, x, hf, big, pl⟩, path, ⟨e, _, _, dd, hv⟩, why⟩ := someone hp (b := if a = 31 then b else 8 + b) (by
    rcases kind with ⟨rfl, -, rfl⟩ | ⟨rfl, rfl, -⟩
    · simp [want]; omega
    · simp [want, nums, due, pay, far]; omega)
  obtain ⟨su, ⟨-, dk⟩ | ⟨ne, -⟩⟩ := dd.kind
  swap; · exact absurd rfl ne
  have a2 := sum_at su
  rcases why with ⟨eq, why⟩ | later
  · rcases kind with ⟨rfl, -, rfl⟩ | ⟨rfl, rfl, -⟩
    · by_cases ex : l = 21
      · subst ex
        refine ⟨u, f, l', k, x, hf, big, ?_, path, .inl rfl⟩
        have : u.1.val % 8 = b := by
          rcases dk with ⟨-, -, k1, k2, k3, k4, -⟩ | ⟨k1, -⟩ | ⟨k1, -⟩ <;> [skip; omega; omega]
          simp [slot, want] at why; omega
        omega
      · -- a rank's last arrival comes after its own first wait
        have H : Heads u ∧ 31 < l' := by
          rcases dk with ⟨k1, -⟩ | ⟨-, k1, -⟩ | ⟨k1, -, -, k2⟩ <;> [exact absurd k1 ex; exact absurd k1 (by decide); exact ⟨k2, by omega⟩]
        obtain ⟨p', hp'⟩ := went_on (d.head H.1) hf big rfl (.inr ⟨rfl, H.2⟩)
        obtain ⟨-, _, he'⟩ := id hp'
        exact by_ hp' eq ((he'.path hf (.inl H.2)).trans path)
    · have big' : pay 0 - 1 ≠ 31 := by simp [pay, far]
      simp only [big', ite_false] at why ⊢
      rcases why with why | why
      · simp only [slot, ite_true] at why
        split at why
        · omega
        rcases dk with ⟨k1, -⟩ | ⟨-, k1, -⟩ | ⟨k1, -, -, k2⟩ <;> [contradiction; exact absurd k1 (by decide); skip]
        exact ⟨u, f, l', k, x, hf, big, by omega, path, .inr ⟨k2, by omega⟩⟩
      · exfalso; apply why
        have := (show h.Comes (t.1.val % 8) 0 _ _ e from ⟨u, l, rfl, rfl, _, _, dd, hv⟩).mem
        simpa [want, due] using this
  · -- a later call's comes after that rank's launch of this one
    obtain ⟨w, W, wl⟩ := h.head (j := t.1.val / 24) (r := u.1.val % 8) (by omega) (by have := u.1.isLt; omega)
    obtain ⟨p', hp'⟩ := went_on (d.head W) hf big (by omega) (.inl (by omega))
    obtain ⟨-, _, he'⟩ := id hp'
    obtain ⟨_, -, p1, p2⟩ := hands he' hf (by omega) (by omega) (by omega)
    exact by_ hp' (by omega) ((p1.trans p2).trans path)

/-- **Behind a rank's pass over its own word is each of its blocks.** -/
theorem joined (hp : h.Pass t a 1 θ p) (hb : b < 32) : ∃ u f k x, h.At f u (far + 11) k x ∧ u.1 = t.1 ∧ u.2.1.val = b ∧ h.X.BasePath f p := by
  have fr : far = 2 ^ 40 := rfl
  obtain ⟨d, v, he⟩ := id hp
  have a1 := sum_at d.isSum.1.1
  obtain ⟨-, k, -⟩ | ⟨rfl, rfl, H⟩ := d.kind
  · cases k
  obtain ⟨u, l, f, ⟨l', k, x, hf, big, pl⟩, path, ⟨e, _, _, dd, he'⟩, why⟩ := someone hp (b := b) (by simpa [want, nums, due] using hb)
  obtain ⟨su, ⟨-, dk⟩ | ⟨ne, -⟩⟩ := dd.kind
  swap; · exact absurd rfl ne
  have a2 := sum_at su
  obtain ⟨rfl, -, r, -⟩ : l = far + 11 ∧ 1 = 1 ∧ u.1.val % 8 = t.1.val % 8 ∧ True := by
    rcases dk with ⟨-, k, -⟩ | ⟨k1, -, k2, -⟩ | ⟨-, k, -⟩ <;> [cases k; exact ⟨k1, rfl, k2, trivial⟩; cases k]
  obtain rfl : l' = far + 11 := by omega
  rcases why with ⟨eq, why⟩ | later
  · refine ⟨u, f, k, x, hf, Fin.ext (by omega), ?_, path⟩
    refine why.resolve_right fun no => no ?_
    simpa [slot, want, nums, due] using h.toHost.block_lt u su
  · obtain ⟨_, -, p1, p2⟩ := hands he hf (by omega) (by omega) r.symm
    exact (h.ok.baseAcyclic _ ((p1.trans p2).trans path)).elim

end Hist
end Lachesis.AllReduceSglOneFence
