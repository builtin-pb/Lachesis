import Kernels.AllReduceSglOneFence.Word

/-! # Whoever goes on after a wait has heard every rank

`Pass t k p`: with `p`, thread `t` goes on from wait `k` of its launch: its take left nothing owed, or its look found that. The word then counts at least eight arrivals for each of the rank's waits so far (`enough`). That these are arrivals of eight different ranks is not in the count: a fast rank's next arrival may stand for a slow rank's. But that fast rank had passed the wait before, and so on back, and two cannot have stood for each other, as base causality has no cycle. So behind every pass is an arrival of each rank, for the same wait (`heard`). -/

namespace Lachesis.AllReduceSglOneFence
open Front Flow Exec

namespace Hist
open Host (sender post mode base stop isSum Takes Arrives wordOf)
variable {S : Launches} {h : Hist S} {t u : S.Thread} {e e' p s : h.E} {a b k n m q c : Nat} {x y : Ev (Option Nat × Loc)}

/-- The number of a wait among its rank's: two for each call. -/
def index (t : S.Thread) (k : Nat) : Nat := 2 * (t.1.val / 24) + k

/-- Rank `r`, too, has these launches: the same launch or an earlier one than `u`'s. -/
def Same (t u : S.Thread) : Prop := t.1.val % 8 = u.1.val % 8

/-- `t` goes on from its wait `k`. -/
def Pass (h : Hist S) (t : S.Thread) (k : Nat) (p : h.E) : Prop := ready (h.o t (base k + 2)) ∧ h.Tk t k p ∨ h.Lk t k p

theorem sign (x : Nat) (hx : x < 2 ^ 32) : toInt 32 x = if x < 2 ^ 31 then (x : Int) else x - 2 ^ 32 := by
  unfold toInt; rw [Nat.mod_eq_of_lt hx]

/-- `ready`, for any number taken away: the literal is large, and nothing may count down from it. -/
theorem gt_sign {x y : Nat} (lx : x < 2 ^ 32) (ly : y < 2 ^ 32) (hy : 2 ^ 31 ≤ y) (top : 2 ^ 32 ≤ y + 1) (r : AluOp.apply (.setp .gt 32 true) [x, y] ≠ 0) : x < 2 ^ 31 := by
  simp only [AluOp.apply] at r
  split at r
  · rename_i c
    have c : toInt 32 y < toInt 32 x := of_decide_eq_true c
    rw [sign _ lx, sign _ ly, ite_eq_right (Nat.not_lt.2 hy)] at c
    by_contra n
    rw [ite_eq_right n] at c
    omega
  · exact absurd rfl r

theorem loaded_num {v n : Nat} (hv : v < 2 ^ 32) : (Val.num v).loaded 4 n = v := Nat.mod_eq_of_lt hv
theorem add_apply (x y : Nat) : AluOp.apply (.add 32) [x, y] = (x + y) % 2 ^ 32 := rfl

/-- Nothing owed, in the word as a number. -/
theorem ready_num {w : Answer} {v : Nat} (hw : w.1.own 0 = .num v) (hv : v < 2 ^ 32) (r : ready w) : (v + 4294967288) % 2 ^ 32 < 2 ^ 31 := by
  unfold ready at r
  simp only [hw, loaded_num hv, add_apply] at r
  exact gt_sign (Nat.mod_lt _ (by decide)) (by decide) (by decide) (by decide) r

theorem owed_num {v : Nat} (hv : v < 2 ^ 32) (r : owed.eval (.num v) = some true) : v < 2 ^ 31 := by
  unfold owed at r
  rw [Cond.eval_cmp] at r
  have r : ¬toInt 32 v < toInt 32 0 := by
    intro c
    rw [show Cmp.on .lt 32 true v 0 = true from decide_eq_true c] at r
    cases r
  rw [sign _ hv, sign _ (by decide)] at r
  by_contra c
  rw [ite_eq_right c] at r
  omega

/-- What a rank did before is there if something later is; at one thread, or a launch before. -/
theorem ago (he : h.At e u b n y) (big : 10 < b) (same : Same t u) (lt : t.1.val < u.1.val ∨ t = u ∧ a < b) {r : Rec} {st} (m : (a, r) ∈ h.script t (h.o t)) (hs : r.own[k]? = some st) (hx : x ∈ st) :
    ∃ e', h.At e' t a k x := by
  rcases lt with lt | ⟨rfl, lt⟩
  · exact ended (past he big lt same) m hs hx
  · exact he.before (.inl lt) m hs hx

/-- An earlier operation of the same rank on its word is known to a later one. -/
theorem led (he : h.At e t a k x) (he' : h.At e' u b n y) (fx : x.fp = wordOf t) (fy : y.fp = wordOf u) (big : 10 < b) (same : Same t u) (lt : t.1.val < u.1.val ∨ t = u ∧ a < b) : h.X.Cause e e' := by
  rcases lt with lt | ⟨rfl, lt⟩
  · exact seen he.thOf he' big lt same
  · exact h.ok.base_cause (he.path he' (.inl lt)) he.plain.2 he'.plain.2 (by rw [address_own he.ev, address_own he'.ev, fx, fy])

/-- Where the earlier of two waits is, for threads at one word. -/
theorem index_lt (su : isSum u) (st : isSum t) (same : Same t u) (tid : t.2.2.val = u.2.2.val) (blk : t.2.1.val = u.2.1.val) (hk : k < 2) (hn : n < 2) (lt : index t k < index u n) :
    t.1.val < u.1.val ∨ t = u ∧ k = 0 ∧ n = 1 := by
  unfold index at lt; unfold Host.isSum at su st; unfold Same at same
  by_cases l : t.1.val < u.1.val
  · exact .inl l
  · exact .inr ⟨same_thread (Fin.ext (by omega)) blk tid, by omega, by omega⟩
theorem index_eq (su : isSum u) (st : isSum t) (same : Same t u) (tid : t.2.2.val = u.2.2.val) (blk : t.2.1.val = u.2.1.val) (hk : k < 2) (hn : n < 2) (eq : index t k = index u n) : t = u ∧ k = n := by
  unfold index at eq; unfold Host.isSum at su st; unfold Same at same
  exact ⟨same_thread (Fin.ext (by omega)) blk tid, by omega⟩
theorem base_lt (i j : Nat) (hi : i < 5) : base 0 + i < base 1 + j := by unfold Host.base far; simp; omega
theorem base_big (i : Nat) : 10 < base k + i := by unfold Host.base; split <;> omega

/-- **A pass is before every later take of its rank, in time.** -/
theorem Pass.before (hp : h.Lk t k p) (hs : h.Tk u n e) (same : Same t u) (blk : t.2.1.val = u.2.1.val) (lt : index t k < index u n) : h.X.Before p e := by
  obtain ⟨hk, T, v, hp⟩ := hp
  obtain ⟨hn, U, hs⟩ := hs
  rcases index_lt U.1 T.1 same (by rw [T.2, U.2]; exact same) blk hk hn lt with lt | ⟨rfl, rfl, rfl⟩
  · obtain ⟨w, g, po, aw, -⟩ := after hp.thOf hs (base_big _) lt same
    exact g.before.trans (g.holds aw (.inl po) (.inl (.inl (by simp [Writes, acc?, hs.ev, Op.writes]))))
  · exact .single (.inl (.inl ⟨.inl (by simp [blocks, acc?, hp.ev, Op.blocks]), hp.po hs (.inl (base_lt _ _ (by decide))), .inl (by simp [acq, acc?, hp.ev, Op.acq])⟩))

/-- The head of the release pattern for an arrival. In the first wait
one fence heads all 256 patterns. In the second each add is a release. -/
def Pub (h : Hist S) (u : S.Thread) (k : Nat) (a f : h.E) : Prop :=
  if k = 0 then h.At f (sender u k) 11 0 (.fence (.thread .release .sys)) else f = a

/-- The publication of an arrival up to `s` reaches whoever read or made `s`. -/
theorem reach {a : h.E} (hq : q < 8) (hs : h.Step q c s) (ha : a ∈ h.upto q c s) (harr : h.Arr u n a)
    (hp : p = s ∨ (∀ l ∈ cell q c, h.X.rf s l p)) (P : ∃ t j k y, h.At p t j k (.acc ⟨wordOf t, y⟩) ∧ Arrives t ∧ On t q c ∧ y.scope? = some .sys ∧ y.acq = true ∧ y.readOp = true ∧ (y.query = true → y.blocks = true)) :
    ∃ f, h.Pub u n a f ∧ h.X.BasePath f p := by
  obtain ⟨sa, le⟩ := mem_upto.1 ha
  obtain ⟨t, j, k, y, he, A, on, hy, acq_, rd, qb⟩ := P
  obtain ⟨hn, B, v, hu⟩ := harr
  have ne : a ≠ p := by
    rintro rfl
    obtain ⟨-, -, -, e⟩ := he.is hu
    injection e with e; injection e with _ e; subst e; simp [Op.acq] at acq_
  have onu : On u q c := by
    have f := fp_slot hu (Host.sender_launch u n) rfl B
    rw [sa.fp] at f
    have := congrArg List.head? f
    simp only [cell, bytes, List.range_succ_eq_map, List.map_cons, List.head?_cons, Option.some.injEq, Prod.mk.injEq, Loc.heap.injEq] at this
    exact ⟨by omega, by omega⟩
  have ms := word_strong hu he (Host.sender_launch u n) rfl B A onu on rfl hy
  have cn := h.counted (c := c) hq
  have fpp : h.X.fp p = cell q c := by rw [fp_word he rfl A, on.1, on.2]
  have obs : Relation.TransGen (fun a b => h.X.ReadsFrom a b ∧ h.X.AtomicWith a b) a p := by
    have st : a = s ∨ Relation.TransGen (fun a b => h.X.ReadsFrom a b ∧ h.X.AtomicWith a b) a s := le.imp id fun co => cn.chain h.ok a (mem_steps.2 sa) s (mem_steps.2 hs) co
    rcases hp with rfl | rf
    · exact st.resolve_left ne
    · have last : h.X.ReadsFrom s p ∧ h.X.AtomicWith s p := by
        refine ⟨⟨⟨_, rf _ (List.mem_map.2 ⟨0, by simp, rfl⟩)⟩, fun l hl => rf l (by rwa [In, fpp] at hl)⟩, ?_⟩
        obtain ⟨tt, r, o, m, bk, vv, -, hv⟩ := hs.ev
        exact (strong_of hv he.ev rfl hy (hs.fp.trans fpp.symm) (.inl ⟨rfl, rfl, fun eq => by subst eq; simp [address, hv, he.ev, Ev.fp, wordOf, on.1, on.2]⟩)).atomic
      rcases st with rfl | st
      · exact .single last
      · exact .tail st last
  have O : h.X.Obs a p := .inr ⟨obs, ms⟩
  have ac : h.X.acq p = true := by simp [acq, acc?, he.ev, acq_]
  have head := heads_own he.ev rd qb
  by_cases z : n = 0
  · subst n
    obtain ⟨f, hf⟩ := hu.before (.inl (Host.post_big _ _)) (Host.Line.mem _ _ (.release B.1 ⟨rfl, rfl⟩) (by decide)) (k := 0) rfl (List.mem_singleton_self _)
    have pat : h.X.RelPattern f a := by
      refine ⟨by simp [rel, hf.ev], .inr ⟨?_, .inl ⟨hf.po hu (.inl (Host.post_big _ _)), .inl ?_⟩⟩⟩
      · simp [strong, scope?, acc?, hu.ev, Op.scope?]
      · simp [Writes, acc?, hf.ev]
    have mf : h.X.MorallyStrong f p := by
      refine ⟨.inr ⟨?_, ?_⟩, hf.plain.2.trans he.plain.2.symm, ?_⟩
      · simp [ScopeIncludes, scope?, hf.ev]
      · simp [ScopeIncludes, scope?, he.ev, acc?, hy]
      · simp [IsMemOp, Exec.Reads, Writes, acc?, hf.ev]
    refine ⟨f, hf, Sync.base ⟨.inr ⟨a, p, pat, O, head, ac, .inl rfl⟩, mf, ?_⟩ ?_ (not_restrictedFence_acc he.ev)⟩
    · rintro rfl; have eq := (hf.is he).2.2.2; cases eq
    · simp [IsRestrictedFence, hf.ev]
  · refine ⟨a, by simp [Pub, z], ?_⟩
    exact Sync.base (Sync.of_obs O (by simp [rel, acc?, hu.ev, Op.rel, mode, z]) head ac ms ne) (not_restrictedFence_acc hu.ev) (not_restrictedFence_acc he.ev)

/-- **Where a pass read.** It is the last of the changes it knows of, or read it: nothing is owed there; the rank's take of this wait is among them, and none of a later one; the arrivals among them come before the pass. -/
theorem source (hp : h.Pass t k p) (hc : t.2.1.val = c) (hc32 : c < 32) : ∃ s, h.Step (t.1.val % 8) c s ∧ (∃ v < 2 ^ 31, h.X.wv s = .num v) ∧ (∃ T ∈ h.upto (t.1.val % 8) c s, h.Tk t k T) ∧
    (∀ a ∈ h.upto (t.1.val % 8) c s, ∀ u n, h.Arr u n a → ∃ f, h.Pub u n a f ∧ h.X.BasePath f p) ∧ ∀ u n T, h.Tk u n T → u.2.1.val = c → Same t u → index t k < index u n → h.X.co s T := by
  generalize hq : t.1.val % 8 = q
  have q8 : q < 8 := by omega
  rcases hp with ⟨rd, hk, T, he⟩ | ⟨hk, T, v, he⟩
  · have on : On t q c := ⟨by rw [T.2, hq], hc⟩
    have st : h.Step q c p := ⟨t, k, on, .inr ⟨hk, T, he⟩⟩
    have hv := holds q8 hc32 p (mem_steps.2 st)
    have own : (h.o t (base k + 2)).1.own 0 = h.X.rv p := by simp [rv, acc?, he.ev, Op.rv?]
    refine ⟨p, st, ⟨_, ready_num (own.trans hv) (Nat.mod_lt _ (by decide)) rd, ?_⟩, ⟨p, mem_upto.2 ⟨st, .inl rfl⟩, hk, T, he⟩, fun a ha u n hu => ?_, fun u n T' hT cu same lt => ?_⟩
    · rw [st.adds.leaves hv]
      have : h.X.adding p = 4294967288 := by simp [adding, he.ev]
      rw [this]; simp [cell, bytes]
    · exact reach q8 st ha hu (.inl rfl) ⟨t, _, _, _, he, T.arrives, on, rfl, rfl, rfl, by simp [Op.query]⟩
    · obtain ⟨hn, U, hT⟩ := hT
      have st' : h.Step q c T' := ⟨u, n, ⟨by rw [U.2, ← same, hq], cu⟩, .inr ⟨hn, U, hT⟩⟩
      have cause := led he hT rfl rfl (base_big _) same ((index_lt U.1 T.1 same (by rw [T.2, U.2]; exact same) (hc.trans cu.symm) hk hn lt).imp id fun ⟨e, k0, n1⟩ => ⟨e, by subst k0 n1; exact base_lt _ _ (by decide)⟩)
      have ov : h.X.Overlap p T' := by
        refine ⟨(none, .heap (8 + q) (128 * c + 4 + 0)), ?_, ?_⟩ <;> rw [In] <;> [rw [st.fp]; rw [st'.fp]] <;> exact List.mem_map.2 ⟨0, by simp, rfl⟩
      refine h.ok.co_of_cause (by simp [Writes, acc?, he.ev, Op.writes]) (by simp [Writes, acc?, hT.ev, Op.writes]) ov ?_ cause
      rintro rfl
      obtain ⟨rfl, e, -⟩ := he.is hT
      have := (base_inj hk hn 2 2 (by decide) (by decide) e).1
      subst this; exact lt_irrefl _ lt
  · have on : On t q c := ⟨by rw [T.2, hq], hc⟩
    have fp' : h.X.fp p = cell q c := by rw [fp_word he rfl T.arrives, on.1, on.2]
    have cn := h.counted (c := c) q8
    have rdp : h.X.Reads p := by simp [Exec.Reads, acc?, he.ev, Op.reads]
    have tk : ∃ T0, h.Tk t k T0 := by
      obtain ⟨T0, h0⟩ := he.before (.inl (show base k + 2 < base k + 3 by omega)) (Host.Line.mem _ _ (.take hk T) (by unfold Host.base; split <;> simp [far])) (k := 0) rfl (List.mem_singleton_self _)
      exact ⟨T0, hk, T, h0⟩
    obtain ⟨T0, h0⟩ := tk
    have s0 : h.Step q c T0 := ⟨t, k, on, .inr h0⟩
    have strongp : ∀ {a}, h.Step q c a → h.X.MorallyStrong a p := fun ha => by
      obtain ⟨tt, r, o, m, bk, vv, -, hv⟩ := ha.ev
      exact strong_of hv he.ev rfl rfl (ha.fp.trans fp'.symm) (.inl ⟨rfl, rfl, fun eq => by subst eq; simp [address, hv, he.ev, Ev.fp, wordOf, on.1, on.2]⟩)
    have inp : ∀ l ∈ cell q c, h.X.In p l := fun l hl => by rwa [In, fp']
    have cz : ((none, .heap (8 + q) (128 * c + 4 + 0)) : Option Nat × Loc) ∈ cell q c := List.mem_map.2 ⟨0, by simp, rfl⟩
    have po0 : h.X.po T0 p := h0.2.2.po he (.inl (by omega))
    have ca : h.X.Cause T0 p := led h0.2.2 he rfl rfl (base_big _) rfl (.inr ⟨rfl, by omega⟩)
    -- it read a change, and all four bytes from it
    have src : ∀ l ∈ cell q c, ∃ s, h.X.rf s l p ∧ h.Step q c s ∧ (T0 = s ∨ h.X.co T0 s) := fun l hl => by
      obtain ⟨s, rf⟩ := h.ok.wf.rf_total p l rdp (inp l hl)
      obtain ⟨ws, -, ls, -⟩ := h.ok.wf.rf_wf _ _ _ rf
      have w0 : h.X.Writes T0 := by simp [Writes, acc?, h0.2.2.ev, Op.writes]
      have i0 : h.X.In T0 l := by rwa [In, s0.fp]
      have n0 : T0 ≠ p := h.ok.po_ne po0
      have ss : h.Step q c s := (word_writes q8 hl ws ls).resolve_left fun hi => h.ok.no_read_init rf hi w0 i0 (not_init_own h0.2.2.ev) n0 ca
      exact ⟨s, rf, ss, or_iff_not_imp_left.2 fun ne => h.ok.co_of_cause_rf rf w0 i0 ne n0 ca⟩
    obtain ⟨s, rf0, ss, le⟩ := src _ cz
    have whole := h.ok.readsFrom rf0 (strongp ss).atomic fun v l rf => by
      obtain ⟨v', rf', sv, -⟩ := src l (by have := (h.ok.wf.rf_wf _ _ _ rf).2.2.2; rwa [In, fp'] at this)
      obtain rfl := h.ok.wf.rf_unique _ _ _ _ rf rf'
      exact .inr (.inl (strongp sv).atomic)
    have rfs : ∀ l ∈ cell q c, h.X.rf s l p := fun l hl => whole.2 l (inp l hl)
    have wvs := leaves q8 hc32 ss
    have rv_ : h.X.rv p = h.X.wv s := h.ok.rv_eq rdp (fun l hl => rfs l (by rwa [In, fp'] at hl)) (ss.fp.trans fp'.symm) (.inr ⟨_, 8, wvs, fun l hl => by rw [fp'] at hl; rw [cell_space hl]; rfl, by
      rw [fp']; simp only [cell, bytes, List.length_map, List.length_range]; exact Nat.mod_lt _ (by decide)⟩)
    refine ⟨s, ss, ⟨_, ?_, wvs⟩, ⟨T0, mem_upto.2 ⟨s0, le⟩, h0⟩, fun a ha u n hu => reach q8 ss ha hu (.inr rfs) ⟨t, _, _, _, he, T.arrives, on, rfl, rfl, rfl, by simp [Op.query, Op.blocks]⟩, fun u n T' hT cu same lt => ?_⟩
    · refine owed_num (Nat.mod_lt _ (by decide)) ?_
      have := h.ok.blocks_answers he.ev rfl
      rw [← wvs, ← rv_]
      simpa [rv, acc?, he.ev, Op.rv?, Op.answers] using this
    · have st' : h.Step q c T' := ⟨u, n, ⟨by rw [hT.2.1.2, ← same, hq], cu⟩, .inr hT⟩
      have bf : h.X.Before p T' := Pass.before ⟨hk, T, v, he⟩ hT same (hc.trans cu.symm) lt
      have dep : h.X.Before s p := .single (.inr (.inr ⟨_, rf0⟩))
      have ne : s ≠ T' := by rintro rfl; exact h.ok.noThinAir _ (dep.trans bf)
      refine (h.ok.wf.co_total s T' (cn.rmw s (mem_steps.2 ss)).2.1 (cn.rmw T' (mem_steps.2 st')).2.1 ⟨_, by rw [In, ss.fp]; exact cz, by rw [In, st'.fp]; exact cz⟩ ne).resolve_right fun co => ?_
      have ch := cn.chain h.ok T' (mem_steps.2 st') s (mem_steps.2 ss) co
      have : h.X.Before T' s := Relation.TransGen.mono (fun _ _ e => .inr (.inr ⟨_, e.1.1.choose_spec⟩)) _ _ ch
      exact h.ok.noThinAir _ ((this.trans dep).trans bf)

/-- Going on past a wait takes a pass. -/
theorem went_on (T : Takes u) (hn : n < 2) (he : h.At e t b k x) (big : 10 < b) (same : Same u t) (lt : u.1.val < t.1.val ∨ u = t ∧ base n + 3 < b) : ∃ p, h.Pass u n p ∧ ∃ a j y, h.At p u a j y ∧ a ≤ base n + 3 := by
  by_cases r : ready (h.o u (base n + 2))
  · obtain ⟨p, hp⟩ := ago he big same (lt.imp id fun ⟨e, l⟩ => ⟨e, (by omega : base n + 2 < b)⟩) (Host.Line.mem _ _ (.take hn T) (by unfold Host.base; split <;> simp [far])) (k := 0) rfl (List.mem_singleton_self _)
    exact ⟨p, .inl ⟨r, hn, T, hp⟩, _, _, _, hp, by omega⟩
  · obtain ⟨p, hp⟩ := ago he big same lt (Host.Line.mem _ _ (.look hn T r) (by unfold Host.base; split <;> simp [far])) (k := 1) rfl (List.mem_singleton_self _)
    exact ⟨p, .inr ⟨hn, T, _, hp⟩, _, _, _, hp, le_rfl⟩

theorem Tk.step (hT : h.Tk t k e) : h.Step (t.1.val % 8) t.2.1 e := ⟨t, k, ⟨hT.2.1.2, rfl⟩, .inr hT⟩
theorem Tk.is (hT : h.Tk t k e) (hU : h.Tk u n e) : t = u ∧ k = n := by
  obtain ⟨rfl, e, -⟩ := hT.2.2.is hU.2.2
  exact ⟨rfl, (base_inj hT.1 hU.1 2 2 (by decide) (by decide) e).1⟩
theorem Tk.not_arr (hT : h.Tk t k e) (hU : h.Arr u n e) : False := by
  obtain ⟨-, -, v, hU⟩ := hU
  obtain ⟨-, -, -, e⟩ := hT.2.2.is hU
  simp at e
theorem Arr.is (hT : h.Arr t k e) (hU : h.Arr u n e) : t = u ∧ k = n := by
  obtain ⟨hk, A, v, hT⟩ := hT; obtain ⟨hn, B, v', hU⟩ := hU
  obtain ⟨eq, ep, -⟩ := hT.is hU
  have l : t.1 = u.1 := by simpa using congrArg Sigma.fst eq
  have ct := h.toHost.block_lt t A.1; have cu := h.toHost.block_lt u B.1
  have at8 := A.2; have au8 := B.2
  rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl <;>
    simp [post, Host.startAt, base, far] at ep
  · exact ⟨same_thread l (by omega) (by omega), rfl⟩
  · omega
  · omega
  · exact ⟨eq, rfl⟩

/-- A thread, by its rank, block and number, for wait `i`. -/
theorem sum_thread (h : Hist S) {i r c v : Nat} (hr : r < 8) (hc : c < 32) (hv : v < 8) (lt : 24 * (i / 2) + 8 + r < S.launches.length) :
    ∃ u : S.Thread, u.1.val = 24 * (i / 2) + 8 + r ∧ Arrives u ∧ u.1.val % 8 = r ∧ On u v c ∧ index u (i % 2) = i := by
  have s : (24 * (i / 2) + 8 + r) % 24 / 8 = 1 := by omega
  obtain ⟨u, h1, h2, h3⟩ := h.thread ⟨_, lt⟩ (c := c) (u := v) (by unfold Host.blocks; rw [ite_eq_left s]; exact hc) (by unfold Host.threads; rw [ite_eq_left s]; omega)
  have h1 := congrArg Fin.val h1
  simp only at h1
  exact ⟨u, h1, ⟨by unfold Host.isSum; rw [h1]; exact s, by omega⟩, by omega, ⟨h3, h2⟩, by unfold index; omega⟩

theorem step_co (hs : h.Step q c e) (hs' : h.Step q c e') (ne : e ≠ e') (cause : h.X.Cause e e') : h.X.co e e' := by
  classical
  have cz : ((none, .heap (8 + q) (128 * c + 4 + 0)) : Option Nat × Loc) ∈ cell q c := List.mem_map.2 ⟨0, by simp, rfl⟩
  obtain ⟨_, _, _, _, _, _, -, he⟩ := hs.ev; obtain ⟨_, _, _, _, _, _, -, he'⟩ := hs'.ev
  exact h.ok.co_of_cause (by simp [Writes, acc?, he, Op.writes]) (by simp [Writes, acc?, he', Op.writes]) ⟨_, by rw [In, hs.fp]; exact cz, by rw [In, hs'.fp]; exact cz⟩ ne cause

theorem upto_trans (st : h.Step q c s) (hs : e ∈ h.upto q c e') (hs' : e' ∈ h.upto q c s) : e ∈ h.upto q c s := by
  obtain ⟨a, l⟩ := mem_upto.1 hs
  have cz : ((none, .heap (8 + q) (128 * c + 4 + 0)) : Option Nat × Loc) ∈ cell q c := List.mem_map.2 ⟨0, by simp, rfl⟩
  rcases (mem_upto.1 hs').2 with rfl | l'
  · exact hs
  · rcases l with rfl | l
    · exact mem_upto.2 ⟨a, .inr l'⟩
    · exact mem_upto.2 ⟨a, .inr (h.ok.wf.co_trans _ _ _ l l' ⟨_, by rw [In, a.fp]; exact cz, by rw [In, st.fp]; exact cz⟩)⟩

open Classical in
noncomputable def arrs (h : Hist S) (q c : Nat) (s : h.E) : Finset h.E := (h.upto q c s).filter fun a => ∃ u n, h.Arr u n a
open Classical in
noncomputable def tks (h : Hist S) (q c : Nat) (s : h.E) : Finset h.E := (h.upto q c s).filter fun a => ∃ u n, h.Tk u n a

/-- What a change leaves, by the two kinds of changes. -/
theorem leaves_num (hq : q < 8) (hc : c < 32) (st : h.Step q c s) : h.X.wv s = .num (((h.arrs q c s).card + (h.tks q c s).card * 4294967288) % 2 ^ 32) := by
  classical
  have eq : h.tks q c s = (h.upto q c s).filter fun a => ¬∃ u n, h.Arr u n a := by
    refine Finset.filter_congr fun a ha => ⟨fun ⟨u, n, hT⟩ ⟨_, _, hA⟩ => hT.not_arr hA, fun no => ?_⟩
    obtain ⟨u, n, -, hA | hT⟩ := (mem_upto.1 ha).1
    exacts [(no ⟨_, _, hA⟩).elim, ⟨_, _, hT⟩]
  rw [leaves hq hc st, ← Finset.sum_filter_add_sum_filter_not _ (fun a => ∃ u n, h.Arr u n a), ← eq]
  rw [Finset.sum_congr (g := fun _ => 1) rfl fun a ha => ?_, Finset.sum_congr (s₁ := h.tks q c s) (g := fun _ => 4294967288) rfl fun a ha => ?_]
  · simp only [Finset.sum_const, smul_eq_mul, mul_one]; rfl
  · obtain ⟨-, u, n, hT⟩ := Finset.mem_filter.1 ha
    simp only [adding, hT.2.2.ev]
  · obtain ⟨-, u, n, hA⟩ := Finset.mem_filter.1 ha
    obtain ⟨-, -, v, hA⟩ := hA
    simp only [adding, hA.ev]

/-- Nothing owed, so eight arrivals for each take, or more; if the takes are no more than one past what the arrivals pay. -/
theorem paid {A K v : Nat} (e : (A + K * 4294967288) % 2 ^ 32 = v) (hv : v < 2 ^ 31) (last : 8 * K ≤ A + 8) : 8 * K ≤ A := by
  omega

theorem sum_launch {i : Nat} (T : isSum t) (hi : i ≤ index t k) (hk : k < 2) : 24 * (i / 2) + 8 + t.1.val % 8 ≤ t.1.val := by
  unfold index at hi; unfold Host.isSum at T; omega

/-- A rank has made its takes one after another. -/
theorem take_at (hT : h.Tk t k e) (hc : t.2.1.val < 32) {i : Nat} (hi : i ≤ index t k) : ∃ u n T, h.Tk u n T ∧ u.2.1.val = t.2.1.val ∧ Same u t ∧ index u n = i ∧ T ∈ h.upto (t.1.val % 8) t.2.1 e := by
  rcases Nat.lt_or_eq_of_le hi with lt | rfl
  · have st := sum_launch hT.2.1.1 hi hT.1
    obtain ⟨u, h1, A, same, ⟨o1, o2⟩, ix⟩ := h.sum_thread (i := i) (r := t.1.val % 8) (c := t.2.1) (v := t.1.val % 8) (by omega) hc (by omega) (st.trans_lt t.1.isLt)
    have U : Takes u := ⟨A.1, by rw [o1, same]⟩
    have hn : i % 2 < 2 := by omega
    have il := index_lt hT.2.1.1 A.1 same (by rw [o1, hT.2.1.2]) o2 hn hT.1 (ix.trans_lt lt)
    have il' : u.1.val < t.1.val ∨ u = t ∧ base (i % 2) + 2 < base k + 2 := il.imp id fun ⟨e, k0, n1⟩ => ⟨e, by rw [k0, n1]; exact base_lt _ _ (by decide)⟩
    obtain ⟨T, h0⟩ := ago hT.2.2 (base_big _) same il' (Host.Line.mem _ _ (.take hn U) (by unfold Host.base; split <;> simp [far])) (k := 0) rfl (List.mem_singleton_self _)
    have hU : h.Tk u (i % 2) T := ⟨hn, U, h0⟩
    have s1 : h.Step (t.1.val % 8) t.2.1 T := by have := hU.step; rwa [same, o2] at this
    refine ⟨u, _, T, hU, o2, same, ix, mem_upto.2 ⟨s1, .inr (step_co s1 hT.step ?_ (led h0 hT.2.2 rfl rfl (base_big _) same il'))⟩⟩
    rintro rfl
    obtain ⟨rfl, e⟩ := hU.is hT
    rw [e] at ix; omega
  · exact ⟨t, k, e, hT, rfl, rfl, rfl, mem_upto.2 ⟨hT.step, .inl rfl⟩⟩

/-- **Up to a change of the word that its owner's take is behind, the takes are those of the waits so far**: one for each. -/
theorem takes_card (st : h.Step (t.1.val % 8) t.2.1 s) {T : h.E} (tk : h.Tk t k T) (hT : T ∈ h.upto (t.1.val % 8) t.2.1 s) (hc : t.2.1.val < 32)
    (late : ∀ u n a, h.Tk u n a → a ∈ h.upto (t.1.val % 8) t.2.1 s → u.2.1.val = t.2.1.val → Same u t → index u n ≤ index t k) : (h.tks (t.1.val % 8) t.2.1 s).card = index t k + 1 := by
  classical
  have key : ∀ i : Fin (index t k + 1), ∃ T' ∈ h.tks (t.1.val % 8) t.2.1 s, ∃ u n, h.Tk u n T' ∧ u.2.1.val = t.2.1.val ∧ Same u t ∧ index u n = i.val := fun i => by
    obtain ⟨u, n, T', h1, h2, h3, h4, h5⟩ := take_at tk hc (i := i) (by omega)
    exact ⟨T', Finset.mem_filter.2 ⟨upto_trans st h5 hT, u, n, h1⟩, u, n, h1, h2, h3, h4⟩
  choose f hf u n hu hb hs hi using key
  have inj : Function.Injective f := fun i j e => Fin.ext (by
    have := (hu i).is (e ▸ hu j)
    rw [← hi i, ← hi j, this.1, this.2])
  have : h.tks (t.1.val % 8) t.2.1 s = Finset.univ.image f := by
    ext a
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro ha
      obtain ⟨ha, u', n', hU⟩ := Finset.mem_filter.1 ha
      have sa := (mem_upto.1 ha).1
      have f1 := sa.fp
      rw [hU.step.fp] at f1
      have := congrArg List.head? f1
      simp only [cell, bytes, List.range_succ_eq_map, List.map_cons, List.head?_cons, Option.some.injEq, Prod.mk.injEq, Loc.heap.injEq] at this
      have e1 : Same u' t := show u'.1.val % 8 = t.1.val % 8 by omega
      have e2 : u'.2.1.val = t.2.1.val := by omega
      have small := late u' n' a hU ha e2 e1
      refine ⟨⟨index u' n', by omega⟩, ?_⟩
      have eq := hi ⟨index u' n', by omega⟩
      have hu0 := hu ⟨index u' n', by omega⟩
      obtain ⟨g1, g2⟩ := index_eq hU.2.1.1 hu0.2.1.1 ((hs _).trans e1.symm) (by rw [hu0.2.1.2, hU.2.1.2, e1]; exact hs _) ((hb _).trans e2.symm) hu0.1 hU.1 eq
      have h1 := hu0.2.2; have h2 := hU.2.2
      rw [g1, g2] at h1
      refine h1.same h2 fun r hr z hz => ?_
      obtain rfl := unique hr (Host.Line.mem _ _ (.take hU.1 hU.2.1) (by unfold Host.base; split <;> simp [far]))
      simp only [take, add, one, List.getElem?_cons_zero, Option.some.injEq] at hz
      subst hz; simp
    · rintro ⟨i, rfl⟩; exact hf i
  rw [this, Finset.card_image_of_injective _ inj, Finset.card_univ, Fintype.card_fin]

/-- **At a pass the word counts eight arrivals for each wait so far of the rank.** -/
theorem enough : ∀ w {t : S.Thread} {k p}, index t k = w → h.Pass t k p → t.2.1.val < 32 → ∃ s, h.Step (t.1.val % 8) t.2.1 s ∧ 8 * (w + 1) ≤ (h.arrs (t.1.val % 8) t.2.1 s).card ∧
    (∀ a ∈ h.upto (t.1.val % 8) t.2.1 s, ∀ u n, h.Arr u n a → ∃ f, h.Pub u n a f ∧ h.X.BasePath f p) ∧ ∀ u n T, h.Tk u n T → u.2.1.val = t.2.1.val → Same t u → w < index u n → h.X.co s T := by
  classical
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
  intro t k p ix hp hc
  obtain ⟨s, st, ⟨v, hv, wv⟩, ⟨T, hT, tk⟩, path, late⟩ := source hp rfl hc
  rw [ix] at late
  refine ⟨s, st, ?_, path, late⟩
  have K : (h.tks (t.1.val % 8) t.2.1 s).card = w + 1 := ix ▸ takes_card st tk hT hc fun u n a hU ha e2 e1 => by
    by_contra big
    have co := late u n a hU e2 e1.symm (by omega)
    rcases (mem_upto.1 ha).2 with rfl | le
    · exact h.ok.wf.co_irrefl _ co
    · exact h.ok.co_cycle co le
  -- the wait before had its arrivals
  have A : 8 * w ≤ (h.arrs (t.1.val % 8) t.2.1 s).card := by
    rcases w with _ | w
    · omega
    obtain ⟨u, n, T', hU, h2, h3, h4, -⟩ := take_at tk hc (i := w) (by omega)
    have lt : index u n < index t k := by omega
    obtain ⟨p', hp', -⟩ := went_on hU.2.1 hU.1 tk.2.2 (base_big _) h3 ((index_lt tk.2.1.1 hU.2.1.1 h3 (by rw [hU.2.1.2, tk.2.1.2]; exact h3) h2 hU.1 tk.1 lt).imp id fun ⟨e, k0, n1⟩ => ⟨e, by rw [k0, n1]; exact base_lt _ _ (by decide)⟩)
    obtain ⟨s', st', A', -, late'⟩ := ih w (by omega) h4 hp' (h2 ▸ hc)
    rw [h2, h3] at st' A'
    have co := late' t k T tk h2.symm h3 (by omega)
    refine le_trans A' (Finset.card_le_card fun a ha => ?_)
    obtain ⟨m, hA⟩ := Finset.mem_filter.1 ha
    exact Finset.mem_filter.2 ⟨upto_trans st (upto_trans tk.step m (mem_upto.2 ⟨st', .inr co⟩)) hT, hA⟩
  have wn := leaves_num (by omega) hc st
  rw [wv, K] at wn
  have := paid (Val.num.inj wn).symm hv (by omega)
  exact this

theorem Arr.step (hA : h.Arr t k e) : h.Step t.2.2 t.2.1 e := ⟨t, k, ⟨rfl, rfl⟩, .inl hA⟩

theorem Step.on (hs : h.Step q c e) (hA : h.Arr t k e) : On t q c := by
  have f := hs.fp
  rw [hA.step.fp] at f
  have := congrArg List.head? f
  simp only [cell, bytes, List.range_succ_eq_map, List.map_cons, List.head?_cons, Option.some.injEq, Prod.mk.injEq, Loc.heap.injEq] at this
  exact ⟨by omega, by omega⟩

/-- **No two arrivals are of one rank and one wait.** -/
theorem arrs_le {V : Finset (Nat × Nat)} (hV : ∀ a ∈ h.arrs q c s, ∀ u n, h.Arr u n a → (u.1.val % 8, index u n) ∈ V) : (h.arrs q c s).card ≤ V.card := by
  classical
  have key : ∀ a ∈ h.arrs q c s, ∃ v ∈ V, ∃ u n, h.Arr u n a ∧ v = (u.1.val % 8, index u n) := fun a ha =>
    let ⟨u, n, hA⟩ := (Finset.mem_filter.1 ha).2; ⟨_, hV a ha u n hA, u, n, hA, rfl⟩
  choose! f hf u n hA hv using key
  exact Finset.card_le_card_of_injOn f hf (by
    intro a ha a' ha' e
    have ha := Finset.mem_coe.1 ha; have ha' := Finset.mem_coe.1 ha'
    rw [hv a ha, hv a' ha'] at e
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    have o1 := (mem_upto.1 (Finset.mem_filter.1 ha).1).1.on (hA a ha)
    have o2 := (mem_upto.1 (Finset.mem_filter.1 ha').1).1.on (hA a' ha')
    have h1 := hA a ha; have h2 := hA a' ha'
    obtain ⟨g1, g2⟩ := index_eq h2.2.1.1 h1.2.1.1 e1 (o1.1.trans o2.1.symm) (o1.2.trans o2.2.symm) h1.1 h2.1 e2
    rw [g1, g2] at h1
    obtain ⟨hk, B, v, h1⟩ := h1; obtain ⟨-, -, v', h2⟩ := h2
    obtain ⟨r, m, st, hs, hx⟩ := h1.script
    obtain rfl := unique m (Host.Line.mem _ _ (.arrive hk B rfl) (h.toHost.post_np _ B _))
    obtain ⟨r, m', st', hs', hx'⟩ := h2.script
    obtain rfl := unique m' (Host.Line.mem _ _ (.arrive hk B rfl) (h.toHost.post_np _ B _))
    simp only [arrive, add, one, List.getElem?_cons_zero, Option.some.injEq] at hs hs'
    subst hs; subst hs'
    rw [List.mem_singleton.1 hx] at h1; rw [List.mem_singleton.1 hx'] at h2
    refine h1.same h2 fun r hr z hz => ?_
    obtain rfl := unique hr m
    simp only [arrive, add, one, List.getElem?_cons_zero, Option.some.injEq] at hz
    subst hz; simp)

/-- Of so many arrivals one is of rank `b` for wait `w` or later; or some rank is a wait ahead. -/
theorem someone {w : Nat} (many : 8 * (w + 1) ≤ (h.arrs q c s).card) (hb : b < 8) :
    ∃ a ∈ h.upto q c s, ∃ u n, h.Arr u n a ∧ (u.1.val % 8 = b ∧ w ≤ index u n ∨ w + 1 ≤ index u n) := by
  classical
  by_contra no
  push Not at no
  have le := arrs_le (h := h) (s := s) (q := q) (c := c) (V := ((Finset.range 8) ×ˢ (Finset.range (w + 1))).erase (b, w)) fun a ha u n hA => by
    have := no a (Finset.mem_filter.1 ha).1 u n hA
    refine Finset.mem_erase.2 ⟨fun e => ?_, Finset.mem_product.2 ⟨Finset.mem_range.2 (by omega), Finset.mem_range.2 (by omega)⟩⟩
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    have := this.1 e1; omega
  rw [Finset.card_erase_of_mem (Finset.mem_product.2 ⟨Finset.mem_range.2 hb, Finset.mem_range.2 (by simp)⟩), Finset.card_product, Finset.card_range, Finset.card_range] at le
  omega

/-- What a rank's thread did at one wait or launch after a pass of its rank's comes after the pass. -/
theorem behind (T : Takes u) (hn : n < 2) (hA : h.Arr t k e) (same : Same u t) (blk : u.2.1.val = t.2.1.val) (lt : index u n < index t k) :
    ∃ p, h.Pass u n p ∧ ∀ f, h.Pub t k e f → h.X.BasePath p f := by
  obtain ⟨hk, A, v, he⟩ := hA
  by_cases l : u.1.val < t.1.val
  · have lt' : u.1.val < (sender t k).1.val := by rwa [Host.sender_launch]
    have same' : Same u (sender t k) := by unfold Same; rw [Host.sender_launch]; exact same
    have big : 10 < post t k := Nat.lt_trans (by decide) (Host.post_big _ _)
    obtain ⟨p, hp, a, j, y, ha, le⟩ := went_on T hn he big same' (.inl lt')
    refine ⟨p, hp, fun f hf => ?_⟩
    unfold Pub at hf
    split at hf
    · obtain ⟨w, -, p1, p2⟩ := hands ha hf (by decide) lt' same'
      exact p1.trans p2
    · subst f
      obtain ⟨w, -, p1, p2⟩ := hands ha he (by omega) lt' same'
      exact p1.trans p2
  · have A1 := A.1; have T1 := T.1
    unfold index at lt; unfold Host.isSum at A1 T1; unfold Same at same
    have e1 : u.1 = t.1 := Fin.ext (by omega)
    obtain ⟨rfl, rfl⟩ : n = 0 ∧ k = 1 := by omega
    simp only [sender, post, show ¬ (1 : Nat) = 0 by decide, ite_false] at he
    have g : gate 0 < base 1 + 1 := by unfold gate Host.base far; decide
    obtain ⟨c, hc, path⟩ := beyond he A.1 (m := 0) (by decide) g ⟨A.1, e1, blk⟩
    obtain ⟨p, hp, a, j, y, ha, le⟩ := went_on T hn hc (by unfold gate; decide) rfl (.inr ⟨rfl, by unfold gate Host.base; decide⟩)
    refine ⟨p, hp, fun f hf => ?_⟩
    obtain rfl : f = e := hf
    exact (ha.path hc (.inl (le.trans_lt (by unfold gate Host.base; decide)))).trans path

theorem passes_wf (h : Hist S) : WellFounded fun a b : {e // ¬h.X.IsInit e} => h.X.BasePath a.1 b.1 := by
  have fin : Finite {e // ¬h.X.IsInit e} := (h.graph.finite_own (Q := fun e => ¬h.X.IsInit e) fun e hi => by
    obtain ⟨t, a, k, x, he⟩ := (h.init_or_at e).resolve_left hi
    exact ⟨_, _, _, _, he.ev⟩).to_subtype
  have : IsTrans {e // ¬h.X.IsInit e} fun a b => h.X.BasePath a.1 b.1 := ⟨fun _ _ _ => .trans⟩
  have : Std.Irrefl fun a b : {e // ¬h.X.IsInit e} => h.X.BasePath a.1 b.1 := ⟨fun a p => h.ok.baseAcyclic _ p⟩
  exact Finite.wellFounded_of_trans_of_irrefl _

theorem Pass.at_ (hp : h.Pass t k p) : k < 2 ∧ Takes t ∧ ∃ a j y, h.At p t a j y ∧ base k + 2 ≤ a ∧ a ≤ base k + 3 := by
  rcases hp with ⟨-, hk, T, hp⟩ | ⟨hk, T, v, hp⟩
  · exact ⟨hk, T, _, _, _, hp, by omega, by omega⟩
  · exact ⟨hk, T, _, _, _, hp, by omega, by omega⟩

/-- **Behind every pass is the publication of each rank for that wait**, in base causality. -/
theorem heard (hp : h.Pass t k p) (hc : t.2.1.val < 32) (hb : b < 8) :
    ∃ u a, h.Arr u k a ∧ u.1.val = 24 * (t.1.val / 24) + 8 + b ∧ u.2.1.val = t.2.1.val ∧ ∃ f, h.Pub u k a f ∧ h.X.BasePath f p := by
  have ni : ¬h.X.IsInit p := by obtain ⟨-, -, _, _, _, he, -⟩ := hp.at_; exact not_init_own he.ev
  generalize hP : (⟨p, ni⟩ : {e // ¬h.X.IsInit e}) = P
  induction P using h.passes_wf.induction generalizing t p with
  | _ P ih =>
  subst hP
  obtain ⟨s, -, many, path, -⟩ := enough _ rfl hp hc
  obtain ⟨hk, T, -⟩ := hp.at_
  have T1 := T.1
  have launch_of : ∀ {u : S.Thread} {n}, isSum u → n < 2 → index u n = index t k → n = k ∧ u.1.val = 24 * (t.1.val / 24) + 8 + u.1.val % 8 := fun U hn e => by
    unfold index at e; unfold Host.isSum at U T1; omega
  obtain ⟨a, ha, u, n, hA, why⟩ := someone many hb
  have on := (mem_upto.1 ha).1.on hA
  by_cases big : index t k < index u n
  · -- Any later publication, even from rank b, follows its own pass.
    have sl := sum_launch (i := index t k) hA.2.1.1 (by omega) hA.1
    obtain ⟨u3, h1, A3, sm, o3, ix⟩ := h.sum_thread (i := index t k) (r := u.1.val % 8) (c := t.2.1) (v := u.1.val % 8) (by omega) hc (by omega) (by have := u.1.isLt; omega)
    obtain ⟨e0, e⟩ := launch_of A3.1 (by omega) ix
    rw [e0] at ix
    obtain ⟨p', hp', q'⟩ := behind ⟨A3.1, o3.1.trans sm.symm⟩ hk hA sm (o3.2.trans on.2.symm) (by omega)
    have ni' : ¬h.X.IsInit p' := by obtain ⟨-, -, _, _, _, he, -⟩ := hp'.at_; exact not_init_own he.ev
    obtain ⟨f, hf, fp⟩ := path a ha u n hA
    have pp := (q' f hf).trans fp
    obtain ⟨u', a', r1, r2, r3, g, hg, r4⟩ := ih ⟨p', ni'⟩ pp hp' (o3.2.symm ▸ hc) ni' rfl
    exact ⟨u', a', r1, by rw [r2, e]; omega, r3.trans o3.2, g, hg, r4.trans pp⟩
  · obtain ⟨hr, le⟩ := why.resolve_right (by omega)
    obtain ⟨rfl, e⟩ := launch_of hA.2.1.1 hA.1 (by omega)
    exact ⟨u, a, hA, by rw [e, hr], on.2, path a ha u _ hA⟩

end Hist
end Lachesis.AllReduceSglOneFence
#print axioms Lachesis.AllReduceSglOneFence.Hist.heard
