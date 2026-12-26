import Kernels.TopK.World
import Proofs.Kit.Round
import Proofs.Kit.Counter

/-! # What the barriers order -/

namespace Lachesis.TopK
open Front Exec Phased

variable {k : KLaunch} {d : KDecoded} {T0 : Thread k → Tree} {runs : Thread k → List Rec} {E : Type} {G : Exec (ids (Thread k) Nat Nat Loc) E} {n : Thread k → Nat}

/-- An event's thread's barriers before its record. -/
def ridx (runs : Thread k → List Rec) (G : Exec (ids (Thread k) Nat Nat Loc) E) (e : E) : Nat := match G.ev e with | .own t r _ _ => rnd (runs t) r.2 | _ => 0

/-- A row of blocks has 8,192 threads. -/
theorem _root_.Lachesis.TopK.Setup.row_card (h : Setup k d) {i : Nat} (hrow : i < rows k) : (Finset.univ.filter fun t : Thread k => rw_ k t.1 = i).card = 8192 := by
  have : (Finset.univ.filter fun t : Thread k => rw_ k t.1 = i) = (Finset.univ.filter fun c : Fin k.nctas => rw_ k c = i) ×ˢ Finset.univ := by ext ⟨c, q⟩; simp
  rw [this, Finset.card_product, Finset.card_univ, Fintype.card_fin]
  have : (Finset.univ.filter fun c : Fin k.nctas => rw_ k c = i).card = (Finset.univ : Finset (Fin 8)).card := by
    refine Finset.card_nbij' (fun c => ⟨rk k c, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq c.isLt h.nctas)⟩) (fun r => ⟨ctaOf k (i) r, by
        refine lt_of_lt_of_eq ?_ h.nctas.symm
        unfold ctaOf
        calc _ < rows k + rows k * r := by omega
          _ = rows k * (r + 1) := by rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
          _ ≤ _ := Nat.mul_le_mul_left _ r.isLt⟩) (fun _ _ => Finset.mem_univ _) (fun r _ => by simp [h.rw_ctaOf hrow]) (fun c hc => ?_) (fun r _ => ?_)
    · have := (Finset.mem_filter.1 hc).2
      apply Fin.ext; simp only; rw [← this]; exact ctaOf_self c
    · apply Fin.ext; simp only; exact h.rk_ctaOf hrow
  rw [this, Finset.card_univ, Fintype.card_fin]
  have := h.nthreads
  omega

namespace World
variable (W : World k d T0 runs G n)
include W

/-- A barrier's record, its arrival and its wait. -/
theorem bar_at {t : Thread k} {j : Nat} {r : Rec} (hj : (runs t)[j]? = some r) (hb : r.isBar = true) (hl : j < n t) :
    ∃ a b x y, G.Arrives (.bar t.1 0) 0 1024 1 t a ∧ G.WaitsOn (.bar t.1 0) (G.rv a).phase t b ∧ ridx runs G a = rnd (runs t) j ∧ G.ev a = .own t (t, j) 2 (.acc x) ∧ G.ev b = .own t (t, j) 3 (.acc y) := by
  have hd := W.desc hj
  have : ∃ site ins u0 w0 u w, r = barRec (env k d t) (mc (runs t) j) site ins u0 w0 u w := by
    rcases hd with hq | hd | hf | hb'
    · rw [hq.shape.2.2.2] at hb; cases hb
    · obtain ⟨s, rfl⟩ := (hd.shape (words W.set t)).2.2.2.1 hb
      cases hd; exact ⟨_, _, _, _, _, _, rfl⟩
    · subst hf; cases hb
    · rw [hb'.shape.2.2.2] at hb; cases hb
  obtain ⟨site, ins, u0, w0, u, w, rfl⟩ := this
  have e2 : ownAt runs t j 2 0 = some (.acc ⟨[.bar t.1 0], .rmw (.strong (.relaxed, .release) .cta) (.bar (0, none) 0 1024 1) none u⟩) := by
    simp [ownAt, hj, barRec, weight_one W.set, W.set.ctaSize, Warp.env_bar]
  have e3 : ownAt runs t j 3 0 = some (.acc ⟨[.bar t.1 0], .read (.strong .acquire .cta) (.wait (.past u.phase)) w⟩) := by
    simp [ownAt, hj, barRec, Warp.env_bar]
  obtain ⟨a, ha⟩ := W.event hl e2
  obtain ⟨b, hb'⟩ := W.event hl e3
  have hv : G.rv a = u := by simp [Exec.rv, Exec.acc?, ha, Op.rv?]
  exact ⟨a, b, _, _, ⟨_, _, _, ha⟩, ⟨_, _, _, by rw [hv]; exact hb'⟩, by simp [ridx, ha], ha, hb'⟩

theorem place {t : Thread k} {i k' : Nat} {x y : Ev Loc} {a b : E} (h : ownAt runs t i k' 0 = some x) (h1 : ∀ j y, ownAt runs t i k' j = some y → j = 0) (ha : G.ev a = .own t (t, i) k' x) (hb : G.ev b = .own t (t, i) k' y) : a = b := by
  obtain ⟨name, hinj, _, hn, -⟩ := id W.up
  obtain ⟨i1, j1, h1', n1, o1⟩ := Prog.own_name hn ha
  obtain ⟨i2, j2, h2', n2, o2⟩ := Prog.own_name hn hb
  obtain rfl := (Prod.mk.inj h1').2
  obtain rfl := (Prod.mk.inj h2').2
  exact hinj (by rw [n1, n2, h1 _ _ o1, h1 _ _ o2])

/-- An arrival's record. -/
theorem arrives {c : Nat} {t : Thread k} {a : E} (ha : G.Arrives (.bar c 0) 0 1024 1 t a) :
    ∃ i r x, t.1.val = c ∧ i ≤ n t ∧ (runs t)[i]? = some r ∧ r.isBar = true ∧ ridx runs G a = rnd (runs t) i ∧ G.ev a = .own t (t, i) 2 (.acc x) := by
  obtain ⟨-, -, hl, hi⟩ := Exec.BarWord.arr_ev ha
  obtain ⟨r, k', v, hev⟩ := ha
  obtain ⟨t', i, r', site, ins, u0, w0, u, w, ht, hle, hr, rfl, h2 | h3⟩ := W.at_bar hi hl
  · have := hev.symm.trans h2
    simp only [Event.own.injEq] at this
    obtain ⟨rfl, -, -, -⟩ := this
    exact ⟨i, _, _, ht, hle, hr, rfl, by simp [ridx, h2], h2⟩
  · have := hev.symm.trans h3; simp at this

open Classical in
/-- **The block's barrier word.** -/
theorem bar_word (c : Nat) (hc : c < k.nctas) : G.BarWord (.bar c 0) c 0 1024 (fun _ => 1) (ridx runs G) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, fun _ _ => Nat.zero_lt_one, ?_⟩
  · rintro a ⟨l, v, ha⟩ hl
    have : Loc.bar c 0 = l := by simpa [Exec.In, Exec.fp, ha] using hl
    subst this
    simp [Exec.wv, ha, W.up.initial_value ha, KLaunch.prog, KLaunch.init, Loc.init, Exec.acc?]
  · intro e hl hi
    obtain ⟨t, i, r, site, ins, u0, w0, u, w, ht, -, -, -, h2 | h3⟩ := W.at_bar hi hl
    · exact ⟨t, (W.cta t).trans ht, .inl ⟨_, _, _, h2⟩⟩
    · exact ⟨t, (W.cta t).trans ht, .inr ⟨_, _, _, _, h3⟩⟩
  · refine ⟨(Finset.univ.sup fun t => (runs t).length) + 1, fun t a ha => ?_⟩
    obtain ⟨i, _, _, -, -, hri, -, hrd, -⟩ := W.arrives ha
    have h1 : rnd (runs t) i ≤ i := (List.length_filter_le _ _).trans (by simp)
    have h2 := (List.getElem?_eq_some_iff.1 hri).1
    have h3 : (runs t).length ≤ Finset.univ.sup fun t => (runs t).length := Finset.le_sup (f := fun t => (runs t).length) (Finset.mem_univ t)
    omega
  · intro t a a' ha ha' hrd
    obtain ⟨i, r, x, -, hle, hri, hb, h1, hev⟩ := W.arrives ha
    obtain ⟨i', r', x', -, -, hri', hb', h1', hev'⟩ := W.arrives ha'
    obtain rfl := Phased.bar_unique hri hri' hb hb' (h1.symm.trans (hrd.trans h1'))
    obtain ⟨_, j, r0, h0, -, hr0, hx0, -⟩ := W.own hev
    obtain ⟨-, rfl⟩ := Prod.mk.inj h0
    obtain rfl := Option.some.inj (hri.symm.trans hr0)
    have one {j y} (hy : ownAt runs t i 2 j = some y) : j = 0 := by
      simp only [ownAt, hri, Option.bind_some] at hy
      unfold StepOut.isBar at hb
      split at hb
      · rename_i h; rw [h] at hy; rcases j with _ | j
        · rfl
        · simp at hy
      · cases hb
    obtain rfl := one (j := j) (by simpa [ownAt, hri] using hx0)
    exact W.place (by simpa [ownAt, hri] using hx0) (fun _ _ => one) hev hev'
  · intro t a ha hpos
    obtain ⟨i, r, x, htc, hle, hri, hb, h1, hev⟩ := W.arrives ha
    obtain ⟨j, hj, r', hrj, hb', hrd⟩ := Phased.bar_of_lt (rs := runs t) (i := i) (m := rnd (runs t) i - 1) (by omega)
    obtain ⟨a', b, x', y, ha', hbw, hi', h2, h3⟩ := W.bar_at hrj hb' (by omega)
    subst htc
    exact ⟨a', b, ha', by omega, hbw, (W.causalPo h2 h3 (.inr ⟨rfl, by decide⟩)).1, (W.causalPo h3 hev (.inl hj)).1⟩
  · have hsum : ∑ _ : Fin k.nthreads, (1 : Nat) = 1024 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, W.set.nthreads]; rfl
    refine Eq.trans ?_ hsum
    have mem t := @Finset.mem_filter _ (G.cta · = (c : Nat)) (fun _ => Classical.propDecidable _) Finset.univ t
    refine Finset.sum_nbij' (fun t => t.2) (fun q => (⟨c, hc⟩, q)) (fun _ _ => Finset.mem_univ _)
      (fun _ _ => (mem _).2 ⟨Finset.mem_univ _, W.cta _⟩) (fun t ht => ?_) (fun _ _ => rfl) (fun _ _ => rfl)
    have ht := ((mem _).1 ht).2
    rw [W.cta] at ht
    exact Prod.ext (Fin.ext ht.symm) rfl

/-- **Past a barrier, every thread of the block has come to it.** -/
theorem bar_all {t t' : Thread k} (hc : t.1 = t'.1) {i' m : Nat} (hi : i' ≤ n t') (hm : m < rnd (runs t') i') :
    ∃ i, i ≤ n t ∧ rnd (runs t) i = m ∧ ∃ a b x y j r, G.Arrives (.bar t'.1 0) 0 1024 1 t a ∧ G.WaitsOn (.bar t'.1 0) m t' b ∧ G.ev a = .own t (t, i) 2 (.acc x) ∧ G.ev b = .own t' (t', j) 3 (.acc y) ∧ j < i' ∧
      ridx runs G a = m ∧ (runs t)[i]? = some r ∧ r.isBar = true := by
  obtain ⟨j, hj, r, hrj, hb, hrd⟩ := Phased.bar_of_lt hm
  have bw := W.bar_word t'.1 t'.1.isLt
  obtain ⟨a', b, x', y, ha', hb', hra, -, heb⟩ := W.bar_at hrj hb (by omega)
  rw [bw.phase W.adm ha', hra, hrd] at hb'
  obtain ⟨a, ha, hia⟩ := bw.arrived W.adm hb' t (by rw [W.cta, hc])
  obtain ⟨i, r0, x, -, hle, hr0, hb0, hrnd, hea⟩ := W.arrives ha
  exact ⟨i, hle, by omega, a, b, x, y, j, r0, ha, hb', hea, heb, hj, hia, hr0, hb0⟩

/-- **An earlier phase's accesses reach a later one's**, within a block. -/
theorem base_bar {e e' : E} {t t' : Thread k} {i i' k1 k2 : Nat} {fp fp' : Fp} {o o' : Op Empty .thread} (he : G.ev e = .own t (t, i) k1 (.acc ⟨fp, o⟩)) (he' : G.ev e' = .own t' (t', i') k2 (.acc ⟨fp', o'⟩))
    (hk : k1 < 2) (hc : t.1 = t'.1) (h : rnd (runs t) i < rnd (runs t') i') : G.BasePath e e' := by
  have bw := W.bar_word t'.1 t'.1.isLt
  obtain ⟨i0, hle, hrd, a, b, x, y, j, r, ha, hb, hea, heb, hj, hia, hr0, hb0⟩ := W.bar_all hc (W.lim he') h
  have hlt : i ≤ i0 := by
    by_contra hn
    have := Phased.rnd_lt hr0 hb0 (Nat.not_le.1 hn)
    omega
  exact (W.causalPo (x := o) (y := x.op) he hea (by omega)).base.trans (((bw.sync W.adm ha hb hia.le).base (not_restrictedFence_acc hea) (not_restrictedFence_acc heb)).trans (W.causalPo (x := y.op) (y := o') heb he' (.inl hj)).base)

/-- The same for an issue. -/
theorem base_issue {e e' : E} {t t' : Thread k} {i i' k1 : Nat} {fp : Fp} {o : Op Empty .thread} (he : G.ev e = .own t (t, i) k1 (.acc ⟨fp, o⟩)) (he' : G.ev e' = .own t' (t', i') 0 (.issue .bulkMb))
    (hk : k1 < 2) (hc : t.1 = t'.1) (h : rnd (runs t) i < rnd (runs t') i') : G.BasePath e e' := by
  have bw := W.bar_word t'.1 t'.1.isLt
  obtain ⟨i0, hle, hrd, a, b, x, y, j, r, ha, hb, hea, heb, hj, hia, hr0, hb0⟩ := W.bar_all hc (W.lim he') h
  have hlt : i ≤ i0 := by
    by_contra hn
    have := Phased.rnd_lt hr0 hb0 (Nat.not_le.1 hn)
    omega
  have hpo : G.CausalPo b e' := by
    obtain ⟨_, _, _, _, hro, _⟩ := id W.up
    exact ⟨Prog.po_own hro heb he' (.inl hj), (W.plain (o := y.op) heb).2.2, .inl (by rw [(W.plain (o := y.op) heb).2.1]; simp only [Exec.tcgen05, he']; rfl)⟩
  exact (W.causalPo (x := o) (y := x.op) he hea (by omega)).base.trans (((bw.sync W.adm ha hb hia.le).base (not_restrictedFence_acc hea) (not_restrictedFence_acc heb)).trans hpo.base)

theorem cause_bar {e e' : E} {t t' : Thread k} {i i' k1 k2 : Nat} {fp fp' : Fp} {o o' : Op Empty .thread} (he : G.ev e = .own t (t, i) k1 (.acc ⟨fp, o⟩)) (he' : G.ev e' = .own t' (t', i') k2 (.acc ⟨fp', o'⟩))
    (hk : k1 < 2) (hc : t.1 = t'.1) (h : rnd (runs t) i < rnd (runs t') i') : G.Cause e e' :=
  W.adm.base_cause (W.base_bar he he' hk hc h) (W.generic he) (W.generic he')

/-! ## The cluster's barrier -/

/-- The waits before a record are half of the halves. -/
theorem cr_eq {t : Thread k} : ∀ {i : Nat}, cr (runs t) i = cc (runs t) i / 2
  | 0 => by simp [cr, cc]
  | i + 1 => by
    have ih := cr_eq (t := t) (i := i)
    cases hr : (runs t)[i]? with
    | none => 
      have e : (runs t).take (i + 1) = (runs t).take i := by rw [List.take_add_one, hr]; simp
      rw [cr, cc, e]; exact ih
    | some r =>
      rw [cr, cc, count_succ hr, count_succ hr]
      change cr _ _ + _ = (cc _ _ + _) / 2
      rcases W.desc hr with hq | hd | hf | hb
      · obtain ⟨-, h2, h3, -⟩ := hq.shape; simp [h2, h3, ih]
      · obtain ⟨-, h2, h3, -⟩ := hd.shape (words W.set t)
        cases ha : isArr r <;> cases hw : isAwait r <;> simp only [Bool.or_self, Bool.or_true, Bool.true_or, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Bool.or_false]
        · exact ih
        · obtain ⟨s, rfl⟩ := h3.1 hw; cases hd; omega
        · obtain ⟨s, rfl⟩ := h2.1 ha; cases hd; omega
        · obtain ⟨s, rfl⟩ := h2.1 ha; obtain ⟨s', h⟩ := h3.1 hw; cases h
      · subst hf; simp [failRec_shape.2.1, failRec_shape.2.2.1, ih]
      · obtain ⟨-, h2, h3, -⟩ := hb.shape; simp [h2, h3, ih]

/-- An arrival at a round, by its thread. -/
theorem arrive_one {t t' : Thread k} {c m : Nat} {a a' : E} (ha : G.Arrival (.cround c m) a) (ha' : G.Arrival (.cround c m) a') (ht : G.thOf a = some t) (ht' : G.thOf a' = some t') (h : t = t') : a = a' := by
  have go {a : E} {t : Thread k} (ha : G.Arrival (.cround c m) a) (ht : G.thOf a = some t) : ∃ i r u, rw_ k t.1 = c ∧ i ≤ n t ∧ (runs t)[i]? = some r ∧ cc (runs t) i / 2 = m ∧ cc (runs t) i % 2 = 0 ∧ isArr r = true ∧
      G.ev a = .own t (t, i) 2 (.acc ⟨[.cround c m], .rmw (.strong (.relaxed, .release) .cluster) .rendezvousArrive none u⟩) ∧ (r.own[2]?).map List.length = some 1 := by
    obtain ⟨t0, r0, k0, s, u, he⟩ := ha
    obtain ⟨t1, i, r, site, mt, u, h1, h2, h3, h4, ⟨h5, h6, h7⟩ | ⟨h5, h6, h7⟩⟩ := W.at_round (e := a) (not_init_own he) (show G.In a (.cround c m) by simp [Exec.In, Exec.fp, he, Ev.fp])
    · simp [Exec.thOf, h7] at ht; subst ht
      exact ⟨i, r, u, h1, h2, h3, h4, h5, by rw [h6]; simp [arrRec, meetRec, isArr, W.set.round], h7, by rw [h6]; simp [arrRec, meetRec]⟩
    · rw [he] at h7; simp at h7
  subst h
  obtain ⟨i, r, u, -, -, h3, h4, h5, h6, h7, h8⟩ := go ha ht
  obtain ⟨i', r', u', -, -, h3', h4', h5', h6', h7', -⟩ := go ha' ht'
  have hii : i = i' := by
    rcases Nat.lt_trichotomy i i' with h | h | h
    · have := count_lt (p := fun r => isArr r || isAwait r) h3 (by simp [h6]) h; change cc _ _ < cc _ _ at this; omega
    · exact h
    · have := count_lt (p := fun r => isArr r || isAwait r) h3' (by simp [h6']) h; change cc _ _ < cc _ _ at this; omega
  subst hii
  obtain ⟨_, j, r0, h0, -, hr0, hx0, -⟩ := W.own h7
  obtain ⟨-, rfl⟩ := Prod.mk.inj h0
  obtain rfl := Option.some.inj (h3.symm.trans hr0)
  have one {j y} (hy : ownAt runs t i 2 j = some y) : j = 0 := by
    simp only [ownAt, h3, Option.bind_some] at hy
    obtain ⟨st, hst, hy⟩ := Option.bind_eq_some_iff.1 hy
    rw [hst] at h8
    have := (List.getElem?_eq_some_iff.1 hy).1
    simp at h8; omega
  obtain rfl := one (j := j) (by simpa [ownAt, h3] using hx0)
  exact W.place (by simpa [ownAt, h3] using hx0) (fun _ _ => one) h7 h7'

theorem round_counted (c m : Nat) : G.Counted (.cround c m) := by
  refine ⟨?_, fun e hl hi => ?_⟩
  · rintro w' ⟨l', v, hw⟩ hwl
    simp only [Exec.In, Exec.fp, hw, List.mem_singleton] at hwl
    subst hwl
    simp [Exec.wv, hw, W.up.initial_value hw, KLaunch.prog, KLaunch.init, Loc.init, Exec.acc?]
  · obtain ⟨t, i, r, site, mt, u, -, -, -, -, ⟨-, -, h⟩ | ⟨-, -, h⟩⟩ := W.at_round hi hl
    · exact .inl ⟨_, _, _, _, _, h⟩
    · exact .inr (.inr ⟨_, _, _, _, _, _, h⟩)

/-- **Past a round of the cluster's barrier, every thread of the cluster has come to it**; and what each did before is before what follows. -/
theorem round_all {t' : Thread k} {i' m : Nat} (hi : i' ≤ n t') (hm : m < cr (runs t') i') : ∃ j b y, j < i' ∧ cr (runs t') j = m ∧ G.ev b = .own t' (t', j) 2 (.acc y) ∧
    ∀ t : Thread k, rw_ k t.1 = rw_ k t'.1 → ∃ i r a x, i ≤ n t ∧ (runs t)[i]? = some r ∧ isArr r = true ∧ cc (runs t) i = 2 * m ∧ G.ev a = .own t (t, i) 2 (.acc x) ∧ G.Sync a b := by
  classical
  obtain ⟨j, hj, r, hrj, hw, hjm⟩ := count_find (p := isAwait) hm
  change cr (runs t') j = m at hjm
  have hdr := W.desc hrj
  have : ∃ site mt u, cc (runs t') j % 2 = 1 ∧ r = awaitRec (env k d t') (mc (runs t') j) (cc (runs t') j / 2) site mt u := by
    rcases hdr with hq | hd | hf | hb'
    · rw [hq.shape.2.2.1] at hw; cases hw
    · obtain ⟨s, rfl⟩ := (hd.shape (words W.set t')).2.2.1.1 hw
      cases hd with | await hc => exact ⟨_, _, _, hc, rfl⟩
    · subst hf; cases hw
    · rw [hb'.shape.2.2.1] at hw; cases hw
  obtain ⟨site, mt, u, hodd, rfl⟩ := this
  have hc2 : cc (runs t') j / 2 = m := by rw [← W.cr_eq]; exact hjm
  have eb : ownAt runs t' j 2 0 = some (.acc ⟨[.cround (rw_ k t'.1) m], .read (.strong .acquire .cluster) (.wait (.reached 8192)) u⟩) := by
    simp [ownAt, hrj, awaitRec, meetRec, W.set.round, W.set.cluSize, hc2]
  obtain ⟨b, hb⟩ := W.event (by omega) eb
  refine ⟨j, b, _, hj, hjm, hb, ?_⟩
  set l := Loc.cround (rw_ k t'.1) m
  have hC := W.round_counted (rw_ k t'.1) m
  obtain ⟨A, hA⟩ : ∃ A : Finset E, ∀ a, a ∈ A ↔ G.Arrival l a :=
    ⟨(W.up.finite_own (Q := G.Arrival l) fun a ⟨th, r, k, s, u, he⟩ => ⟨th, r, k, _, he⟩).toFinset, fun _ => by simp⟩
  have hfp : G.CountedFp [l] A := Exec.CountedFp.of_word W.adm (fun w hw hl => (hC.writes hw hl).imp_right (hA w).2) fun a ha => by
    obtain ⟨_, _, _, _, u, he⟩ := (hA a).1 ha
    exact ⟨_, _, _, _, _, u, he, rfl, fun v => by cases v <;> simp [Upd.eval]⟩
  have hbr : G.Reads b := by simp [Exec.Reads, Exec.acc?, hb, Op.reads]
  have hbl : G.In b l := by simp [Exec.In, Exec.fp, hb, Ev.fp, l]
  obtain ⟨w, hrf⟩ := W.adm.wf.rf_total b l hbr hbl
  obtain ⟨hww, -, hlw, -⟩ := W.adm.wf.rf_wf w l b hrf
  have hrv := W.adm.rv_one (fun e l' h1 h2 => hC.one h1 h2) hrf
  have hans := W.adm.blocks_answers hb rfl
  have hu : G.rv b = u := by simp [Exec.rv, Exec.acc?, hb, Op.rv?]
  -- where a thread's arrival is
  have harr {a : E} (ha : a ∈ A) : ∃ t : Thread k, G.thOf a = some t ∧ rw_ k t.1 = rw_ k t'.1 ∧ ∃ i r x, i ≤ n t ∧ (runs t)[i]? = some r ∧ isArr r = true ∧ cc (runs t) i = 2 * m ∧ G.ev a = .own t (t, i) 2 (.acc x) := by
    obtain ⟨_, _, _, _, _, he⟩ := (hA a).1 ha
    obtain ⟨t, i, r, site, mt, u, h1, h2, h3, h4, ⟨h5, h6, h7⟩ | ⟨h5, h6, h7⟩⟩ := W.at_round (e := a) (not_init_own he) (by simp only [Exec.In, Exec.fp, he, Ev.fp]; exact List.mem_singleton_self l)
    · exact ⟨t, by simp [Exec.thOf, h7], h1, i, r, _, h2, h3, by rw [h6]; simp [arrRec, meetRec, isArr, W.set.round], by omega, h7⟩
    · rw [he] at h7; simp at h7
  have hN := W.set.row_card (W.set.rw_lt t'.1)
  have hwA : w ∈ A ∧ 8192 ≤ (A.filter (G.co · w)).card + 1 := by
    rcases hC.writes hww hlw with hwi | hwA
    · have h0 := hC.init w hwi hlw
      rw [h0] at hrv
      rw [← hu, hrv rfl] at hans
      simp [Op.answers, Cond.eval] at hans
    · have hwv := bar_count (A := A) W.adm (fun e l' h1 h2 => hC.one h1 h2) (fun w hw hl => (hC.writes hw hl).imp_right (hA w).2) (fun a ha => (hA a).1 ha) hC.init w ((hA w).2 hwA)
      rw [hwv] at hrv
      rw [← hu, hrv rfl] at hans
      exact ⟨(hA w).2 hwA, by simpa [Op.answers, Cond.eval] using hans⟩
  let th : E → Thread k := fun a => (G.thOf a).getD t'
  have hth {a : E} (ha : a ∈ A) : G.thOf a = some (th a) := by obtain ⟨t, h, -⟩ := harr ha; simp [th, h]
  have hinj : Set.InjOn th A := fun a ha a' ha' h => W.arrive_one ((hA a).1 ha) ((hA a').1 ha') (hth ha) (hth ha') h
  let B := insert w (A.filter (G.co · w))
  have hBA : B ⊆ A := Finset.insert_subset hwA.1 (Finset.filter_subset _ _)
  have hBc : 8192 ≤ B.card := by
    have hn : w ∉ A.filter (G.co · w) := fun h => W.adm.wf.co_irrefl _ (Finset.mem_filter.1 h).2
    exact hwA.2.trans_eq (Finset.card_insert_of_notMem hn).symm
  have himg : B.image th = Finset.univ.filter fun t : Thread k => rw_ k t.1 = rw_ k t'.1 := by
    refine Finset.eq_of_subset_of_card_le (fun t ht => ?_) ?_
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 ht
      obtain ⟨t, h, h1, -⟩ := harr (hBA ha)
      simp [th, h, h1]
    · rw [hN, Finset.card_image_of_injOn (hinj.mono hBA)]; exact hBc
  intro t ht
  obtain ⟨a, haB, hat⟩ := Finset.mem_image.1 (show t ∈ B.image th by rw [himg]; simp [ht])
  have haA := hBA haB
  obtain ⟨t1, h, h1, i, r, x, h2, h3, h4, h5, h6⟩ := harr haA
  obtain rfl : t1 = t := by rw [← hat]; simp [th, h]
  refine ⟨i, r, a, x, h2, h3, h4, h5, h6, ?_⟩
  obtain ⟨_, _, _, _, _, he⟩ := (hA a).1 haA
  have hea := he
  obtain ⟨t2, i2, r2, _, _, u2, -, -, -, -, ⟨-, -, h7⟩ | ⟨-, -, h7⟩⟩ := W.at_round (e := a) (not_init_own he) (by simp only [Exec.In, Exec.fp, he, Ev.fp]; exact List.mem_singleton_self l)
  swap
  · rw [he] at h7; simp at h7
  obtain rfl : t2 = t1 := by rw [h6] at h7; simp at h7; exact h7.1.symm
  have hms : G.MorallyStrong a b := by
    refine .of_acc h7 hb (.inr ⟨?_, ?_⟩)
    · simp [Exec.ScopeIncludes, Exec.scope?, h7, Exec.acc?, Op.scope?, W.cluOf h7, W.cluOf hb, h1]
    · simp [Exec.ScopeIncludes, Exec.scope?, hb, Exec.acc?, Op.scope?, W.cluOf h7, W.cluOf hb, h1]
  have hww' : G.AtomicWith w b := by
    obtain ⟨_, _, _, _, _, he'⟩ := (hA w).1 hwA.1
    exact Exec.AtomicWith.of_obj he' hb rfl rfl
  refine hfp.sync_read W.adm haA hwA.1 ?_ (.of_lone hrf fun _ hl => by simpa [Exec.In, Exec.fp, hb, Ev.fp] using hl) hww' hms ?_ ?_ hms ?_
  · rcases Finset.mem_insert.1 haB with h | h
    · exact .inl h
    · exact .inr (Finset.mem_filter.1 h).2
  · exact ⟨by simp [Exec.rel, Exec.acc?, h7, Op.rel], .inl rfl⟩
  · exact ⟨Exec.heads_own hb rfl (by simp [Op.query]), by simp [Exec.acq, Exec.acc?, hb, Op.acq], .inl rfl⟩
  · rintro rfl; rw [h7] at hb; simp at hb

/-- **An earlier step's accesses reach a later one's**, within a cluster. -/
theorem base_clu {e e' : E} {t t' : Thread k} {i i' k1 k2 : Nat} {fp fp' : Fp} {o o' : Op Empty .thread} (he : G.ev e = .own t (t, i) k1 (.acc ⟨fp, o⟩)) (he' : G.ev e' = .own t' (t', i') k2 (.acc ⟨fp', o'⟩))
    (hk : k1 < 2) (hc : rw_ k t.1 = rw_ k t'.1) (h2 : cc (runs t) i % 2 = 0) (h : cr (runs t) i < cr (runs t') i') : G.BasePath e e' := by
  obtain ⟨j, b, y, hj, -, hb, hall⟩ := W.round_all (W.lim he') h
  obtain ⟨i0, r, a, x, h3, h4, h5, h6, h7, hs⟩ := hall t hc
  have hlt : i ≤ i0 := by
    by_contra hn
    have := count_lt (p := fun r => isArr r || isAwait r) h4 (by simp [h5]) (Nat.not_le.1 hn)
    change cc _ _ < cc _ _ at this
    have := W.cr_eq (t := t) (i := i)
    omega
  exact (W.causalPo (y := x.op) he h7 (by omega)).base.trans ((hs.base (not_restrictedFence_acc h7) (not_restrictedFence_acc hb)).trans (W.causalPo (x := y.op) hb he' (.inl hj)).base)

theorem cause_clu {e e' : E} {t t' : Thread k} {i i' k1 k2 : Nat} {fp fp' : Fp} {o o' : Op Empty .thread} (he : G.ev e = .own t (t, i) k1 (.acc ⟨fp, o⟩)) (he' : G.ev e' = .own t' (t', i') k2 (.acc ⟨fp', o'⟩))
    (hk : k1 < 2) (hc : rw_ k t.1 = rw_ k t'.1) (h2 : cc (runs t) i % 2 = 0) (h : cr (runs t) i < cr (runs t') i') : G.Cause e e' :=
  W.adm.base_cause (W.base_clu he he' hk hc h2 h) (W.generic he) (W.generic he')

end World
end Lachesis.TopK
