import Kernels.Llama4RoutingNext.Ids
import Kernels.Llama4RoutingNext.Tally

/-! # The ticks of a block, and the sums over the blocks -/

namespace Lachesis.Llama4RoutingNext
open Front Classical

variable {k : KLaunch} {d : KDecoded} {runs : Thread k → List (StepOut Loc)} {E : Type} {G : Exec (ids (Thread k) Nat Nat Loc) E}
  {A : Thread k → Nat → List Nat} {ts : Thread k → List Tag} {F' : Thread k → List Entry}

section
variable (runs G A ts)
/-- `a` is a tick of expert `e` in CTA `c`'s iteration `it`: a thread's, for its token `q`. -/
def IsTick (c it e : Nat) (a : E) : Prop :=
  ∃ (t : Thread k) (i q : Nat), t.1.val = c ∧ q < 8 ∧ tk k t it q < (active k) ∧ Local k e ∧ e = ex k A t it q ∧ (ts t)[i]? = some (.did (base it + 4 + 2 * q)) ∧ rnd (runs t) i = Z c it + 1 ∧
    ∃ v, G.ev a = .own t (t, i) 0 (.acc ⟨sh countVar c e, plusOp 1 v⟩) ∧ Acc k A ts t i (sh countVar c e) (plusOp 1 v)

/-- `a` is the addition of a block's tokens of expert `e` to the global count. -/
def IsAdd (e : Nat) (a : E) : Prop :=
  ∃ (t : Thread k) (i it : Nat), t.2.val = e ∧ e < experts k ∧ blk k t.1 it < blocks (active k) ∧ (ts t)[i]? = some (.did (base it + 21)) ∧ rnd (runs t) i = Z t.1 it + 2 ∧
    ∃ v, G.ev a = .own t (t, i) 0 (.acc ⟨word k .counts (experts k + e), plusOp (ans (A t) (base it + 20) % 2 ^ 32) v⟩) ∧ Acc k A ts t i (word k .counts (experts k + e)) (plusOp (ans (A t) (base it + 20) % 2 ^ 32) v)
end

theorem Z_inj {c it it' : Nat} : (Z c it = Z c it' → it = it') ∧ Z c it ≠ Z c it' + 1 ∧ Z c it ≠ Z c it' + 2 ∧ Z c it ≠ Z c it' + 3 := by unfold Z; split <;> omega

theorem own_writes {a : E} {t : Thread k} {r j fp n v} (h : G.ev a = .own t r j (.acc ⟨fp, plusOp n v⟩)) : G.Writes a ∧ G.Reads a ∧ ¬G.IsInit a ∧ ∀ l, G.In a l ↔ l ∈ fp :=
  ⟨by simp [Exec.Writes, Exec.acc?, h, plusOp, Op.writes], by simp [Exec.Reads, Exec.acc?, h, plusOp, Op.reads], (by intro ⟨_, _, h'⟩; rw [h] at h'; cases h'), fun l => by simp [Exec.In, Exec.fp, h, Ev.fp]⟩

/-- The tokens of expert `e` in block `b`. -/
def inBlock (k : KLaunch) (b e : Nat) : Finset Nat := (Finset.range ((active k))).filter fun i => i / 1024 = b ∧ id_ k i = e

/-- What an addition adds. -/
def amount (G : Exec (ids (Thread k) Nat Nat Loc) E) (a : E) : Nat := match G.ev a with | .own _ _ _ (.acc ⟨_, .rmw _ (.atom _ [n] _) _ _⟩) => n | _ => 0

/-- The label of an event's record. -/
def labelOf (ts : Thread k → List Tag) (t : Thread k) (i : Nat) : Nat := match (ts t)[i]? with | some (.did σ) => σ | _ => 0
/-- The token of a tick, and the block of an addition. -/
def tokenOf (G : Exec (ids (Thread k) Nat Nat Loc) E) (ts : Thread k → List Tag) (it : Nat) (a : E) : Nat := match G.ev a with | .own t r _ _ => tk k t it ((labelOf ts t r.2 - (base it + 4)) / 2) | _ => 0

namespace World
variable (W : World k d runs G A ts F') {t t' : Thread k} {i i' it c e q : Nat} {a b w : E} {l : Loc}
include W

theorem fin_of {Q : E → Prop} (hQ : ∀ a, Q a → ∃ t r j x, G.ev a = .own t r j x) : ∃ S : Finset E, ∀ a, a ∈ S ↔ Q a :=
  ⟨(W.he.upTo.finite_own hQ).toFinset, fun a => by simp⟩

/-- A thread's tick has its event. -/
theorem tick_ran (hb : blk k t.1 it < blocks (active k)) (hq : q < 8) (hk : tk k t it q < (active k)) (hL : Local k (ex k A t it q)) (hg : (ts t)[i]? = some (.did (base it + 4 + 2 * q))) :
    ∃ a, IsTick runs G A ts t.1 it (ex k A t it q) a ∧ ∃ v, G.ev a = .own t (t, i) 0 (.acc ⟨sh countVar t.1 (ex k A t it q), plusOp 1 v⟩) ∧ Loaded 4 v (ans (A t) (base it + 4 + 2 * q)) := by
  obtain ⟨m, hx⟩ := tick_in W.set (A t) hb hq hk hL
  obtain ⟨a, v, hev, hv, hacc⟩ := W.ran_atom hx rfl hg
  exact ⟨a, ⟨t, i, q, rfl, hq, hk, hL, rfl, hg, W.round_of hx (.inl hg), v, hev, hacc⟩, v, hev, hv⟩

/-- Who writes a count. -/
theorem count_writer (hl : l ∈ sh countVar c e) (hw : G.Writes w) (hi : ¬G.IsInit w) (hwl : G.In w l) :
    ∃ (t : Thread k) (i it : Nat) (fp : Fp) (o : Op Empty .thread), t.1.val = c ∧ blk k c it < blocks (active k) ∧ G.ev w = .own t (t, i) 0 (.acc ⟨fp, o⟩) ∧ Acc k A ts t i fp o ∧
      ((t.2.val = e ∧ rnd (runs t) i = Z c it ∧ (ts t)[i]? = some (.did (base it + 1))) ∨ (rnd (runs t) i = Z c it + 1 ∧ IsTick runs G A ts c it e w)) := by
  obtain ⟨t, i, fp, o, hev, -, hacc, hu⟩ := W.use_at (s := .sh .count c e) hl hi hw hwl
  obtain ⟨rfl, rfl, it, hb, ⟨h1, h2, h3, rfl⟩ | ⟨q, hq, v, hk, hL, he, h2, h3, -, rfl⟩ | ⟨-, -, h⟩⟩ := at_count hu
  · exact ⟨t, i, it, _, _, rfl, hb, hev, hacc, .inl ⟨h1.symm, h2, h3⟩⟩
  · exact ⟨t, i, it, _, _, rfl, hb, hev, hacc, .inr ⟨h2, t, i, q, rfl, hq, hk, hL, he, h3, h2, v, hev, hacc⟩⟩
  · simp [Exec.Writes, Exec.acc?, hev, h] at hw

section
variable {S : Finset E} (hS : ∀ a, a ∈ S ↔ IsTick runs G A ts c it e a) (hb : blk k c it < blocks (active k))
include hS

theorem tick_old (ha : a ∈ S) (hrf : G.rf w l a) (hw : w ∉ S) : (G.IsInit w ∨ ∃ (t : Thread k) (i it' : Nat) (fp : Fp) (o : Op Empty .thread), t.1.val = c ∧ G.ev w = .own t (t, i) 0 (.acc ⟨fp, o⟩) ∧ Acc k A ts t i fp o ∧ rnd (runs t) i < Z c it + 1 ∧
      ((t.2.val = e ∧ rnd (runs t) i = Z c it' ∧ (ts t)[i]? = some (.did (base it' + 1))) ∨ rnd (runs t) i = Z c it' + 1)) ∧ ∀ b ∈ S, G.co w b := by
  obtain ⟨t, i, q, hc, hq, hk, hL, he, hg, hr, v, hev, hacc⟩ := (hS a).1 ha
  obtain ⟨hww, -, hwl, hal⟩ := W.ha.wf.rf_wf w l a hrf
  have hl := ((own_writes hev).2.2.2 l).1 hal
  by_cases hi : G.IsInit w
  · refine ⟨.inl hi, fun b hb => ?_⟩
    obtain ⟨t', i', q', -, -, -, -, -, -, -, v', hev', -⟩ := (hS b).1 hb
    have := own_writes hev'
    exact W.ha.wf.co_init w b hi this.1 ⟨l, hwl, (this.2.2.2 l).2 hl⟩ fun h => this.2.2.1 (h ▸ hi)
  obtain ⟨t2, i2, it2, fp, o, hc2, hb2, hev2, hacc2, h⟩ := W.count_writer hl hww hi hwl
  have hlt : rnd (runs t2) i2 < Z c it + 1 := by
    rcases Nat.lt_trichotomy (rnd (runs t2) i2) (Z c it + 1) with h1 | h1 | h1
    · exact h1
    · rcases h with ⟨-, h2, -⟩ | ⟨h2, h3⟩
      · exact absurd (h2.symm.trans h1) Z_inj.2.1
      · obtain rfl := (Z_inj (c := c)).1 (Nat.succ.inj (h2.symm.trans h1))
        exact absurd ((hS w).2 h3) hw
    · exact (W.ha.not_cause_rf hrf (W.cause_round hev hev2 (Fin.ext (hc.trans hc2.symm)) (by rw [hr]; exact h1) hacc hacc2)).elim
  refine ⟨.inr ⟨t2, i2, it2, fp, o, hc2, hev2, hacc2, hlt, h.imp_right (·.1)⟩, fun b hb => ?_⟩
  obtain ⟨t', i', q', hc', -, -, -, -, -, hr', v', hev', hacc'⟩ := (hS b).1 hb
  have := own_writes hev'
  exact W.ha.co_of_cause hww this.1 ⟨l, hwl, (this.2.2.2 l).2 hl⟩ (fun h => hw (h ▸ hb)) (W.cause_round hev2 hev' (Fin.ext (hc2.trans hc'.symm)) (by rw [hr']; exact hlt) hacc2 hacc')

include hb in
/-- The clear behind an iteration's ticks. -/
theorem clear_ran (he : e < experts k) (hc : t'.1.val = c) (hr : Z c it < rnd (runs t') i') : ∃ (u : Thread k) (x : Entry) (as : List Nat) (i : Nat), u.1.val = c ∧ u.2.val = e ∧ x ∈ trace k (active k) u (A u) ∧
    x.item = .act (.st (sh countVar c e) 0) as ∧ x.label = base it + 1 ∧ x.ph = Z c it ∧ (ts u)[i]? = some (.did (base it + 1)) := by
  have hE := W.set.host.experts_
  obtain ⟨u, hu1, hu2⟩ : ∃ u : Thread k, u.1 = t'.1 ∧ u.2.val = e := ⟨W.set.at t' (u := e) (by omega), rfl, rfl⟩
  subst hu2
  obtain rfl : u.1.val = c := by rw [hu1, hc]
  obtain ⟨m, hx⟩ := clear_in (t := u) W.set (A u) hb he
  obtain ⟨i, hi⟩ := W.done_by (t := u) (t' := t') hu1 hr hx rfl le_rfl
  exact ⟨u, _, _, i, rfl, rfl, hx, rfl, rfl, rfl, hi⟩

include hb in
/-- **An iteration's ticks raise the count from 0.** -/
theorem tick_tally : Tally G (sh countVar c e) S (fun _ => 1) 0 where
  len := rfl
  bits l hl := W.bits (s := .sh .count c e) l hl
  adds a ha := by
    obtain ⟨t, i, q, -, -, -, -, -, -, -, v, hev, -⟩ := (hS a).1 ha
    exact ⟨t, _, v, hev⟩
  old a ha w l hrf hw := (W.tick_old hS ha hrf hw).2
  small := by norm_num
  base a ha hall := by
    obtain ⟨t, i, q, hc, hq, hk, hL, he, hg, hr, v, hev, hacc⟩ := (hS a).1 ha
    have hE : e < experts k := by have := W.set.host.locals_; have := hL.2; omega
    obtain ⟨u, x, as, iu, hu1, hu2, hx, hxi, hxl, hxp, hgu⟩ := W.clear_ran hS hb hE hc (i' := i) (by omega)
    rw [← hxl] at hgu
    obtain ⟨z, hz⟩ := W.ran_st hx hxi hgu
    have haz : Acc k A ts u iu (sh countVar c e) (.write .weak 0) := .st hx hxi hgu
    have hrz := W.round_of hx (.inl hgu)
    have hzw : G.Writes z := by simp [Exec.Writes, Exec.acc?, hz, Op.writes]
    have hzl : ∀ l, G.In z l ↔ l ∈ sh countVar c e := fun l => by simp [Exec.In, Exec.fp, hz, Ev.fp]
    have hzi : ¬G.IsInit z := by intro ⟨_, _, h⟩; rw [hz] at h; cases h
    have hza : z ≠ a := by intro h; rw [h, hev] at hz; cases hz
    obtain ⟨haw, har, -, hal⟩ := own_writes hev
    have hcause : G.Cause z a := W.cause_round hz hev (Fin.ext (hu1.trans hc.symm)) (by omega) haz hacc
    have hwv : G.wv z = .num 0 := by simp [Exec.wv, hz, Exec.acc?]
    rw [← hwv]
    refine W.ha.rv_eq har (fun l hl => ?_) (by simp [Exec.fp, hz, hev, Ev.fp]) (.inr ⟨0, 8, hwv, fun l hl => W.bits (s := .sh .count c e) l ((hal l).1 hl), by positivity⟩)
    obtain ⟨w, hrf⟩ := W.ha.wf.rf_total a l har hl
    obtain ⟨hww, -, hwl, -⟩ := W.ha.wf.rf_wf w l a hrf
    have hzl' := (hzl l).2 ((hal l).1 hl)
    suffices w = z by rwa [this] at hrf
    by_contra hwz
    obtain ⟨hi | ⟨t2, i2, it2, fp, o, hc2, hev2, hacc2, hlt, h⟩, -⟩ := W.tick_old hS ha hrf (hall w l hrf)
    · exact W.ha.no_read_init hrf hi hzw hzl' hzi hza hcause
    · have hco := W.ha.co_of_cause_rf hrf hzw hzl' (Ne.symm hwz) hza hcause
      rcases Nat.lt_or_ge (rnd (runs t2) i2) (Z c it) with h1 | h1
      · exact W.ha.co_cycle hco (W.ha.co_of_cause hww hzw ⟨l, hwl, hzl'⟩ hwz (W.cause_round hev2 hz (Fin.ext (hc2.trans hu1.symm)) (by omega) hacc2 haz))
      · have h2 : rnd (runs t2) i2 = Z c it := by omega
        rcases h with ⟨h3, h4, h5⟩ | h3
        · obtain rfl := (Z_inj (c := c)).1 (h4.symm.trans h2)
          obtain rfl : t2 = u := Prod.ext (Fin.ext (hc2.trans hu1.symm)) (Fin.ext (h3.trans hu2.symm))
          rw [← hxl] at h5
          obtain rfl := W.once h5 hgu
          exact hwz (W.same_ev hx hxi hgu (.inl ⟨_, _, rfl⟩) hev2 hz)
        · exact Z_inj.2.1 (h2.symm.trans h3)

include hb in
/-- **An expert's thread loads the number of its ticks.** -/
theorem sum_told (hc : t.1.val = c) (he : t.2.val = e) (hE : e < experts k) (hg : (ts t)[i]? = some (.did (base it + 20))) : ans (A t) (base it + 20) = S.card % 2 ^ 32 := by
  subst hc he
  obtain ⟨m, hx, -⟩ := tally_in (t := t) W.set (A t) hb hE
  obtain ⟨r, v, hev, hv, hacc⟩ := W.ran_ld hx rfl hg (j := 0) rfl
  have hr := W.round_of hx (.inl hg)
  have hans : (A t (base it + 20)).getD 0 0 = ans (A t) (base it + 20) := by rw [ans, List.headD_eq_head?_getD, List.head?_eq_getElem?, ← List.getD_eq_getElem?_getD]
  rw [hans] at hv
  simp only at hr
  rcases S.eq_empty_or_nonempty with h0 | hne
  · obtain ⟨u, x, as, iu, hu1, hu2, hy, hyi, hyl, hyp, hgu⟩ := W.clear_ran hS hb hE rfl (i' := i) (by omega)
    obtain rfl : u = t := Prod.ext (Fin.ext hu1) (Fin.ext hu2)
    rw [← hyl] at hgu
    rw [h0]
    refine W.last (s := .sh .count u.1 u.2) hev hacc hv hy hyi hgu (by norm_num) rfl (by omega) (fun l hl => hl) rfl fun t2 i2 fp2 o2 hu ho => ?_
    obtain ⟨h1, -, it2, hb2, h⟩ := at_count hu
    refine ⟨Fin.ext h1.symm, ?_⟩
    rcases h with ⟨h2, h3, h4, -⟩ | ⟨q, hq, v, hk, hL, he, h2, h3, -, rfl⟩ | ⟨-, -, h⟩
    · rcases Nat.lt_trichotomy it2 it with h | rfl | h
      · exact .inl (by rw [h3, hyp]; unfold Z; omega)
      · exact .inr (.inr ⟨Prod.ext (Fin.ext h1.symm) (Fin.ext h2.symm), by rw [hyl]; exact h4⟩)
      · exact .inr (.inl (by rw [h3, hr]; unfold Z; omega))
    · rcases Nat.lt_trichotomy it2 it with h | rfl | h
      · exact .inl (by rw [h2, hyp]; unfold Z; omega)
      · exfalso
        obtain ⟨a, ha, -⟩ := W.tick_ran hb2 hq hk (he ▸ hL) h3
        rw [← h1, ← he] at ha
        have := (hS a).2 ha
        rw [h0] at this; cases this
      · exact .inr (.inl (by rw [h2, hr]; unfold Z; omega))
    · rw [ho] at h; cases h
  · have T := W.tick_tally hS hb
    have hrd : G.Reads r := by simp [Exec.Reads, Exec.acc?, hev, Op.reads]
    have hfp : G.fp r = sh countVar t.1 t.2 := by simp [Exec.fp, hev, Ev.fp]
    have := T.read W.ha hrd hfp ?_ hne (fun a ha => ?_) (fun w l hrf => ?_)
    · rw [Finset.sum_const, smul_eq_mul, Nat.mul_one, Nat.zero_add] at this
      have hrv : G.rv r = v := by simp [Exec.rv, hev, Exec.acc?, Op.rv?]
      rw [hrv] at this; subst this
      rw [hv]; exact Nat.mod_mod _ _
    · intro h
      obtain ⟨_, _, _, -, -, -, -, -, -, -, _, h, -⟩ := (hS r).1 h
      rw [hev] at h; cases h
    · obtain ⟨t', i', q', hc', -, -, -, -, -, hr', v', hev', hacc'⟩ := (hS a).1 ha
      exact W.cause_round hev' hev (Fin.ext hc') (by omega) hacc' hacc
    · obtain ⟨hww, -, hwl, hal⟩ := W.ha.wf.rf_wf w l r hrf
      have hl : l ∈ sh countVar t.1 t.2 := by rw [← hfp]; exact hal
      by_cases hw : w ∈ S
      · exact .inl hw
      refine .inr fun b hb' => ?_
      obtain ⟨t', i', q', hc', -, -, -, -, -, hr', v', hev', hacc'⟩ := (hS b).1 hb'
      have ho := own_writes hev'
      by_cases hi : G.IsInit w
      · exact W.ha.wf.co_init w b hi ho.1 ⟨l, hwl, (ho.2.2.2 l).2 hl⟩ fun h => ho.2.2.1 (h ▸ hi)
      obtain ⟨t2, i2, it2, fp, o, hc2, hb2, hev2, hacc2, h⟩ := W.count_writer hl hww hi hwl
      rcases Nat.lt_or_ge (rnd (runs t) i) (rnd (runs t2) i2) with h1 | h1
      · exact (W.ha.not_cause_rf hrf (W.cause_round hev hev2 (Fin.ext hc2.symm) h1 hacc hacc2)).elim
      · refine W.ha.co_of_cause hww ho.1 ⟨l, hwl, (ho.2.2.2 l).2 hl⟩ (fun h => hw (h ▸ hb')) (W.cause_round hev2 hev' (Fin.ext (hc2.trans hc'.symm)) ?_ hacc2 hacc')
        rcases h with ⟨-, h2, -⟩ | ⟨h2, h3⟩
        · have := (Z_inj (c := t.1.val) (it := it2) (it' := it)); omega
        · rcases Nat.lt_trichotomy it2 it with h | rfl | h
          · rw [h2, hr']; unfold Z; omega
          · exact absurd ((hS w).2 h3) hw
          · have : Z t.1.val it + 4 ≤ Z t.1.val it2 := by unfold Z; omega
            omega

/-- **The ticks are the block's tokens**, all of them once their round is over. -/
theorem ticks_card (hb : blk k c it < blocks (active k)) : S.card ≤ (inBlock k (blk k c it) e).card ∧
    ((∃ (t' : Thread k) (i' : Nat), t'.1.val = c ∧ Z c it + 1 < rnd (runs t') i') → Local k e → S.card = (inBlock k (blk k c it) e).card) := by
  have token {a} (ha : a ∈ S) : ∃ (t : Thread k) (i q : Nat), t.1.val = c ∧ q < 8 ∧ tk k t it q < (active k) ∧ Local k e ∧ e = ex k A t it q ∧ (ts t)[i]? = some (.did (base it + 4 + 2 * q)) ∧
      tokenOf G ts it a = tk k t it q ∧ ∃ v, G.ev a = .own t (t, i) 0 (.acc ⟨sh countVar c e, plusOp 1 v⟩) := by
    obtain ⟨t, i, q, hc, hq, hk, hL, he, hg, hr, v, hev, hacc⟩ := (hS a).1 ha
    refine ⟨t, i, q, hc, hq, hk, hL, he, hg, ?_, v, hev⟩
    simp only [tokenOf, hev, labelOf, hg]; congr 1; omega
  have maps : ∀ a ∈ S, tokenOf G ts it a ∈ inBlock k (blk k c it) e := fun a ha => by
    obtain ⟨t, i, q, rfl, hq, hk, hL, he, hg, htok, -⟩ := token ha
    rw [htok, inBlock, Finset.mem_filter, Finset.mem_range]
    have ht := W.set.tid t
    obtain ⟨m, hx⟩ := half_in (t := t) (it := it) W.set (A t) hb hq hk
    obtain ⟨j, -, hj⟩ := (W.path t).past trace_up hg rfl hx rfl (by simp only; omega)
    obtain ⟨h1, h2⟩ := W.ex_eq hb hq hk hj
    exact ⟨hk, by unfold tk tok; omega, by rw [he]; exact (h2 (h1.1 (he ▸ hL))).symm⟩
  have inj : ∀ a ∈ S, ∀ b ∈ S, tokenOf G ts it a = tokenOf G ts it b → a = b := fun a ha b hb' h => by
    obtain ⟨t, i, q, hc, hq, hk, hL, he, hg, htok, v, hev⟩ := token ha
    obtain ⟨t', i', q', hc', hq', hk', hL', he', hg', htok', v', hev'⟩ := token hb'
    subst hc
    have ht := W.set.tid t; have ht' := W.set.tid t'
    rw [htok, htok'] at h
    unfold tk tok at h
    rw [hc'] at h
    obtain rfl : t = t' := Prod.ext (Fin.ext hc'.symm) (Fin.ext (by omega))
    obtain rfl : q = q' := by omega
    obtain rfl := W.once hg hg'
    obtain ⟨m, hx⟩ := tick_in W.set (A t) hb hq hk (by rw [he] at hL; exact hL)
    exact W.same_ev hx rfl hg (.inr (.inl ⟨_, _, rfl⟩)) hev hev'
  refine ⟨Finset.card_le_card_of_injOn _ maps fun a ha b hb' h => inj a ha b hb' h, fun ⟨t', i', hc', hr⟩ hL => ?_⟩
  refine Finset.card_bij (fun a _ => tokenOf G ts it a) maps (fun a ha b hb' h => inj a ha b hb' h) fun n hn => ?_
  obtain ⟨hn0, hnb, hne⟩ := Finset.mem_filter.1 hn
  replace hn := Finset.mem_range.1 hn0
  obtain ⟨u, hu1, hu2⟩ : ∃ u : Thread k, u.1 = t'.1 ∧ u.2.val = n % 128 := ⟨W.set.at t' (u := n % 128) (by omega), rfl, rfl⟩
  obtain rfl : u.1.val = c := by rw [hu1, hc']
  obtain ⟨q, hq, hqn⟩ : ∃ q < 8, tk k u it q = n := ⟨n / 128 % 8, by omega, by unfold tk tok; omega⟩
  subst hqn
  obtain ⟨m, hx⟩ := half_in W.set (A u) hb hq hn
  obtain ⟨i, hi⟩ := W.done_by (t := u) (t' := t') (i' := i') (m := Z u.1 it + 1) hu1 hr hx rfl le_rfl
  obtain ⟨h1, h2⟩ := W.ex_eq hb hq hn hi
  have he : ex k A u it q = e := by rw [h2 (hne ▸ hL), hne]
  obtain ⟨m, hy⟩ := tick_in W.set (A u) hb hq hn (by rw [show (got k (active k) u.2 (A u) it (blk k u.1 it) q).1 = e from he]; exact hL)
  obtain ⟨j, hj⟩ := W.done_by (t := u) (t' := t') (i' := i') (m := Z u.1 it + 1) hu1 hr hy rfl le_rfl
  obtain ⟨a, ha, v, hev, -⟩ := W.tick_ran hb hq hn (he ▸ hL) hj
  rw [he] at ha
  refine ⟨a, (hS a).2 ha, ?_⟩
  simp only [tokenOf, hev, labelOf, hj]; congr 1; omega

end
/-! ## The global counts -/

section
variable {S : Finset E} (hS : ∀ a, a ∈ S ↔ IsAdd runs G A ts e a) (hE : e < experts k)
include hS hE

theorem add_tally : Tally G (word k .counts (experts k + e)) S (amount G) 0 := by
  have hc0 := given_counts W.set.host
  have hi : experts k + e < Arr.counts.len k := by change _ < 2 * _; omega
  obtain ⟨f, hf, hl⟩ := word_spec W.set hc0 hi
  have has : ∀ l ∈ word k .counts (experts k + e), (Spot.gl .counts (experts k + e)).Has k l := fun l hl => ⟨hc0, hi, hl⟩
  have init {a w l} (ha : a ∈ S) (hrf : G.rf w l a) (hw : w ∉ S) : G.IsInit w := by
    obtain ⟨t, i, it, -, -, -, -, -, v, hev, -⟩ := (hS a).1 ha
    obtain ⟨hww, -, hwl, hal⟩ := W.ha.wf.rf_wf w l a hrf
    by_contra h
    obtain ⟨t2, i2, fp, o, hev2, -, hacc2, hu⟩ := W.use_at (has l (((own_writes hev).2.2.2 l).1 hal)) h hww hwl
    rcases at_counts hu with ⟨h1, h2, -⟩ | ⟨it2, v2, hb2, h1, h2, h3, h4, -, h5, h6⟩
    · omega
    · refine hw ((hS w).2 ⟨t2, i2, it2, by omega, hE, hb2, h4, h3, v2, ?_⟩)
      obtain rfl : e = t2.2.val := by omega
      subst h5 h6
      exact ⟨hev2, hacc2⟩
  refine ⟨by rw [hf]; simp, fun l hl => W.bits l (has l hl), fun a ha => ?_, fun a ha w l hrf hw b hb => ?_, fun a ha hall => ?_, by norm_num⟩
  · obtain ⟨t, i, it, -, -, -, -, -, v, hev, -⟩ := (hS a).1 ha
    exact ⟨t, _, v, by rw [hev]; congr 3; simp [amount, hev, plusOp]⟩
  · obtain ⟨hww, -, hwl, hal⟩ := W.ha.wf.rf_wf w l a hrf
    obtain ⟨t, i, it, -, -, -, -, -, v, hev, -⟩ := (hS a).1 ha
    obtain ⟨t', i', it', -, -, -, -, -, v', hev', -⟩ := (hS b).1 hb
    have h1 := own_writes hev; have h2 := own_writes hev'
    exact W.ha.wf.co_init w b (init ha hrf hw) h2.1 ⟨l, hwl, (h2.2.2.2 l).2 ((h1.2.2.2 l).1 hal)⟩ fun h => h2.2.2.1 (h ▸ init ha hrf hw)
  · obtain ⟨t, i, it, -, -, -, -, -, v, hev, -⟩ := (hS a).1 ha
    have ho := own_writes hev
    have hfp : G.fp a = word k .counts (experts k + e) := by simp [Exec.fp, hev, Ev.fp]
    have hinit : ∀ (j : Nat) l v w, (word k .counts (experts k + e))[j]? = some l → G.ev w = .init l v → v = .num (0 / 256 ^ j % 256) := fun j l v w hl' hw => by
      rw [W.he.initial_value hw]
      rw [hf, List.getElem?_map] at hl'
      obtain ⟨j', hj', rfl⟩ := Option.map_eq_some_iff.1 hl'
      obtain ⟨hj4, rfl⟩ := List.getElem?_eq_some_iff.1 hj'
      simp only [List.length_range] at hj4
      rw [List.getElem_range]
      exact KLaunch.Holds.init W.set.admits (W.set.host.counts _ hE).2 hj4 (hl _ hj4)
    obtain ⟨y, hy, hm⟩ := rv_of_inits W.ha ho.2.1 hfp 0 (fun w l hrf => init ha hrf (hall w l hrf)) hinit (fun l hl => W.bits l (has l hl))
    · have := W.ha.rv_num_lt ho.2.1 hy
      rw [hfp, hf] at this
      have hb : ∀ l ∈ (List.range 4).map f, (G.space l).bits = 8 := fun l hl => W.bits l (has l (by rw [hf]; exact hl))
      rw [width_sum hb] at this
      rw [hf] at hm
      simp only [List.length_map, List.length_range] at hm this
      rw [hy]; congr 1
      omega
end
end World
#print axioms World.add_tally
end Lachesis.Llama4RoutingNext
