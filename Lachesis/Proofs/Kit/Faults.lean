import Proofs.Kit.Copy
import Proofs.Kit.Phase
import Proofs.Kit.Round

/-!
# No fault and no hang, the general part

What a kernel's `¬Faulty` needs past its events' kinds, for any program; its seven arms are joined by
`Exec.not_faulty` (`Facts.lean`). Two arms follow from a table of orders: `Race`
from each write and each other access of a byte it touches, not of its unit, being atomic or ordered by causality
(`Exec.no_race_of`), and `ReadsLeftover` from each read of leftover initial contents having a write of the byte caused before
it (`Exec.no_leftover_of`). An mbarrier's arms (`UnwaitedPhase`, `Invalid` on its accesses, `Leak` on its states) need what each
read of the object returns, which a table of orders does not give: under `LemSync.mb_count`'s premises (the object's writes
`i0` and the updates `A`, each of `da` arrivals and `dt` transactions), every read of the object returns a state
(`Copy.tx_read`, through `Admitted.rv_src`), every update reads a state of the first phase the updates before it leave (`Copy.tx_state`), on which
it is defined (`Copy.tx_defined`), and a wait of parity 0 returns only where the updates together complete the phase
(`Copy.tx_wait`).

A hang (`Exec.HangAt`) is refuted in its admitted execution `H` of the done events, which has `G`'s events, values
included (`Exec.RestrictsTo.agree`, `RestrictsTo.unit_rmw`), and keeps a barrier word's structure (`Exec.BarWord.done`): a
wait at a counted word all of whose arrivals are done answers there (`Exec.Counted.answer`, `Round.lean`), and of an object's init and two updates caused after it and
atomic with each other, the coherence-later update read the other, which read the init, and is the object's last write
(`Copy.two_updates`).
-/

namespace Lachesis

open Exec

namespace Exec

variable {I : Ids} [I.One] {E : Type} {G : Exec I E} [DecidableEq E]

/-- **No race, from a table of orders**: where each write `a` and each other access `b` of a byte `a` touches, not of
`a`'s unit, are atomic or ordered by causality either way, no two accesses race (S:7116–7119). -/
theorem no_race_of (ht : ∀ a b l, a ≠ b → G.Writes a → G.IsMemOp b → ¬G.IsInit a → ¬G.IsInit b → G.In a l → G.In b l →
    ¬G.SameUnit a b → G.AtomicWith a b ∨ G.Cause a b ∨ G.Cause b a) : ¬G.Race := by
  rintro ⟨l, a, b, hw, hmb, hia, hib, hla, hlb, hsu, hat, hc1, hc2, -⟩
  rcases ht a b l (ne_of_conflict hia hsu hat) hw hmb hia hib hla hlb hsu with h | h | h
  exacts [hat h, hc1 h, hc2 h]

omit [DecidableEq E] in
/-- **No read of leftover contents, from a table**: where no write but an initial value writes leftover contents, and
each read of leftover initial contents that is no object's operation is not `ld.global.nc` and has a write of the byte
caused before it, no read returns leftover contents (`Admitted.no_read_init`). -/
theorem no_leftover_of (h : G.Admitted) (hwv : ∀ w, G.Writes w → ¬G.IsInit w → G.wv w ≠ .leftover)
    (hc : ∀ i w l, G.Reads i → ¬G.IsInit i → G.obj i = false → G.rf w l i → G.IsInit w → G.wv w = .leftover →
      ¬G.IsNc i ∧ ∃ x, G.Writes x ∧ G.In x l ∧ ¬G.IsInit x ∧ x ≠ i ∧ G.Cause x i) (i : E) : ¬G.ReadsLeftover i := by
  rintro ⟨hobj, w, l, hrf, hwv'⟩
  obtain ⟨hw, hr, -⟩ := h.wf.rf_wf w l i hrf
  by_cases hwi : G.IsInit w
  · obtain ⟨hn, x, hx, hxl, hxi, hxr, hcx⟩ := hc i w l hr hr.not_init hobj hrf hwi hwv'
    exact h.no_read_init hrf hn hwi hx hxl hxi hxr hcx
  · exact hwv w hw hwi hwv'

omit [DecidableEq E] in
/-- **A unit's read-modify-write of `G` is the execution's**, of the same issue. -/
theorem RestrictsTo.unit_rmw {D : E → Prop} {H : Exec I {e // D e}} (hp : G.RestrictsTo D H) {x : {e // D e}} {i : E}
    {fp : List I.Loc} {s : Strength (Rd × Wr)} {u : Upd} {v : Val} (h : G.ev x.1 = .unit i ⟨fp, .rmw s u none v⟩) :
    ∃ hi : D i, H.ev x = .unit ⟨i, hi⟩ ⟨fp, .rmw s u none v⟩ := by
  have h' := hp.1 x
  rw [h] at h'
  cases hH : H.ev x with
  | init l v => rw [hH] at h'; simp [Event.mapE] at h'
  | own t r k y => rw [hH] at h'; simp [Event.mapE] at h'
  | unit i' b =>
    rw [hH] at h'
    obtain ⟨fp, b⟩ := b
    cases b <;> simp [Event.mapE, Op.mapR] at h'
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h'
    exact ⟨i'.2, rfl⟩

end Exec

/-- **An mbarrier step leaves a state**: the next one, or where undefined the state it read (`Exec.wv`). -/
theorem Upd.mbStep_getD (a : Nat) (b : Int) (s : MbState) : ∃ s', (Upd.mbStep a b (.mbar s)).getD (.mbar s) = .mbar s' := by
  by_cases hc : a ≤ s.pending ∧ MbState.txOk b = true ∧ MbState.txOk (s.tx + b) = true ∧
    (s.tx ≤ 0 ∨ 0 ≤ s.tx + b ∨ a < s.pending)
  · exact ⟨_, by simp only [Upd.mbStep, hc, and_self, ↓reduceIte, Option.getD_some]; rfl⟩
  · exact ⟨s, by simp only [Upd.mbStep, hc, ite_false, Option.getD_none]⟩

namespace Copy

variable {I : Ids} [I.One] {E : Type} {G : Exec I E} [DecidableEq E] {A : Finset E} {i0 : E} {t0 : I.Th} {r0 : I.Rec}
  {k0 : Nat} {fp0 : List I.Loc} {c : MbCount} {da : E → Nat} {dt : E → Int}

/-- The step of an update `w` on the state the updates `S` leave: defined (`hok`), and completing the phase only where
`insert w S` count `c`'s arrivals and no transaction. -/
theorem tx_step_eq (hok : ∀ S ⊆ A, S.sum da ≤ c.1 ∧ MbState.txOk (S.sum dt) = true ∧ (0 ≤ S.sum dt ∨ ∀ x ∈ S, dt x ≤ 0)) {S : Finset E} {w : E} (hS : S ⊆ A) (hwA : w ∈ A) (hwS : w ∉ S) :
    Upd.mbStep (da w) (dt w) (.mbar ⟨c.1, 0, c.1 - S.sum da, S.sum dt⟩) =
      some (.mbar (MbState.step (da w) (dt w) ⟨c.1, 0, c.1 - S.sum da, S.sum dt⟩)) ∧
    ((MbState.step (da w) (dt w) ⟨c.1, 0, c.1 - S.sum da, S.sum dt⟩).phase ≠ 0 →
      (insert w S).sum da = c.1 ∧ (insert w S).sum dt = 0) := by
  obtain ⟨h1, h2, h3⟩ := hok _ (Finset.insert_subset hwA hS)
  have hx := (LemSync.no_cross hwS h3).imp_right (Or.inl (b := da w < c.1 - S.sum da))
  have e1 : (insert w S).sum da = da w + S.sum da := Finset.sum_insert hwS
  have e2 : (insert w S).sum dt = dt w + S.sum dt := Finset.sum_insert hwS
  rw [e1] at h1
  rw [e2] at h2
  have hdw : MbState.txOk (dt w) = true := by simpa using (hok {w} (Finset.singleton_subset_iff.2 hwA)).2.1
  have htx : MbState.txOk (S.sum dt + dt w) = true := by rwa [add_comm]
  refine ⟨by simp only [Upd.mbStep, show da w ≤ c.1 - S.sum da by omega, hdw, htx, hx, and_self, ite_true],
    fun hph => ?_⟩
  rw [e1, e2]
  simp only [MbState.step] at hph
  split_ifs at hph with hz
  · simp only [Bool.and_eq_true, beq_iff_eq] at hz
    constructor <;> omega
  · exact absurd rfl hph

/-- **Two updates after an init, in coherence order**: where the writes overlapping an object's init `i0` are initial
values, `i0` and two updates `a` and `b` of its footprint, each caused after `i0` and atomic with the other, `a`
coherence-before `b`, then `a` read `i0` (`Causality`: a source coherence-after `i0`), `b` read `a` (`Admitted.atomic`: no
atomic write between), and `b` is the coherence-last write of each byte, the only one. -/
theorem two_updates (h : G.Admitted) {a b : E} (hw : ∀ w, G.Writes w → G.Overlap w i0 → G.IsInit w ∨ w = i0 ∨ w = a ∨ w = b)
    (hiw : G.Writes i0) (hir : ¬G.Reads i0) (hii : ¬G.IsInit i0) {l0 : I.Loc} (hl0 : l0 ∈ G.fp i0)
    (ha : G.Reads a) (haw : G.Writes a) (hai : ¬G.IsInit a) (hfa : G.fp a = G.fp i0)
    (hb : G.Reads b) (hbw : G.Writes b) (hbi : ¬G.IsInit b) (hfb : G.fp b = G.fp i0)
    (hca : G.Cause i0 a) (hcb : G.Cause i0 b) (hat : G.AtomicWith a b) (hco : G.co a b)
    (hn0 : ((G.wv i0).obj = true ∧ G.fp a ≠ []) ∨
        ∃ m k, G.wv i0 = .num m ∧ (∀ l ∈ G.fp a, (G.space l).bits = k) ∧ m < 2 ^ (k * (G.fp a).length))
    (hna : G.rv a = G.wv i0 → (((G.wv a).obj = true ∧ G.fp b ≠ []) ∨
        ∃ m k, G.wv a = .num m ∧ (∀ l ∈ G.fp b, (G.space l).bits = k) ∧ m < 2 ^ (k * (G.fp b).length))) :
    G.rv a = G.wv i0 ∧ G.rv b = G.wv a ∧
      ∀ w l, G.Writes w → G.In w l → l ∈ G.fp i0 → ((∀ w', G.Writes w' → G.In w' l → ¬G.co w w') ↔ w = b) := by
  have hov : ∀ x, G.fp x = G.fp i0 → G.Overlap i0 x := fun x hx => ⟨l0, by simp [Exec.In, hl0], by simp [Exec.In, hx, hl0]⟩
  have hia : i0 ≠ a := by rintro rfl; exact hir ha
  have hib : i0 ≠ b := by rintro rfl; exact hir hb
  have hcoa : G.co i0 a := h.co_of_cause hiw haw (hov a hfa) hia hca
  have hcob : G.co i0 b := h.co_of_cause hiw hbw (hov b hfb) hib hcb
  -- a source of a byte of `i0`'s is coherence-after `i0` or is it
  have hsrc : ∀ r w l, G.Reads r → G.Writes r → ¬G.IsInit r → G.fp r = G.fp i0 → G.Cause i0 r → G.rf w l r →
      w = i0 ∨ w = a ∨ w = b := by
    intro r w l hr hrw hri hfr hcr hrf
    obtain ⟨hww, -, hwl, hrl⟩ := h.wf.rf_wf w l r hrf
    have hl : l ∈ G.fp i0 := by rw [← hfr]; exact hrl
    rcases hw w hww ⟨l, hwl, by simp [Exec.In, hl]⟩ with hwi | e | e | e
    · by_cases e : w = i0
      · exact .inl e
      · have hir' : i0 ≠ r := by rintro rfl; exact hir hr
        have := h.co_of_cause_rf hrf (not_nc_writes hrw) hiw (by simp [Exec.In, hl]) (Ne.symm e) hir' hcr
        exact (h.co_cycle this (h.wf.co_init w i0 hwi hiw ⟨l, hwl, by simp [Exec.In, hl]⟩ (Ne.symm e).symm)).elim
    · exact .inl e
    · exact .inr (.inl e)
    · exact .inr (.inr e)
  have hra : G.rv a = G.wv i0 := by
    refine h.rv_eq ha (fun l hl => ?_) hfa.symm hn0
    obtain ⟨w, hrf⟩ := h.wf.rf_total a l ha hl
    rcases hsrc a w l ha haw hai hfa hca hrf with rfl | rfl | rfl
    · exact hrf
    · exact (h.rf_self hrf hai).elim
    · exact (h.co_cycle (h.rmw_source hrf haw).1 hco).elim
  refine ⟨hra, h.rv_eq hb (fun l hl => ?_) (hfa.trans hfb.symm) (hna hra), fun w l hww hwl hl => ⟨fun hlast => ?_, ?_⟩⟩
  · obtain ⟨w, hrf⟩ := h.wf.rf_total b l hb hl
    rcases hsrc b w l hb hbw hbi hfb hcb hrf with rfl | rfl | rfl
    · exact ((h.rmw_source hrf hbw).2 a hat ⟨hcoa, hco⟩).elim
    · exact hrf
    · exact (h.rf_self hrf hbi).elim
  · have hlb : G.In b l := by simp [Exec.In, hfb, hl]
    rcases hw w hww ⟨l, hwl, by simp [Exec.In, hl]⟩ with hwi | rfl | rfl | rfl
    · by_cases e : w = b
      · exact e
      · exact (hlast b hbw hlb (h.wf.co_init w b hwi hbw ⟨l, hwl, hlb⟩ e)).elim
    · exact (hlast b hbw hlb hcob).elim
    · exact (hlast b hbw hlb hco).elim
    · rfl
  · rintro rfl w' hw' hl' hco'
    rcases hw w' hw' ⟨l, hl', by simp [Exec.In, hl]⟩ with hwi | rfl | rfl | rfl
    · exact h.co_cycle hco' (h.wf.co_init w' w hwi hww ⟨l, hl', hwl⟩ (fun e => hbi (e ▸ hwi)))
    · exact h.co_cycle hco' hcob
    · exact h.co_cycle hco' hco
    · exact h.wf.co_irrefl w' hco'

section Tx

variable (h : G.Admitted) (hw : ∀ w, G.Writes w → G.Overlap w i0 → G.IsInit w ∨ w = i0 ∨ w ∈ A)
  (hi0 : G.ev i0 = .own t0 r0 k0 (.acc ⟨fp0, .fresh c⟩)) {l0 : I.Loc} (hl0 : l0 ∈ fp0)
  (hci : ∀ b, G.Reads b → G.SameFp b i0 → ¬G.IsInit b → G.Cause i0 b)
  (harr : ∀ a ∈ A, G.Reads a ∧ G.Writes a ∧ ¬G.IsInit a ∧ G.SameFp a i0 ∧
    G.wv a = (Upd.mbStep (da a) (dt a) (G.rv a)).getD (G.rv a))
  (hs : ∀ a ∈ A, ∀ b, G.Reads b → G.SameFp b i0 → ¬G.IsInit b → G.MorallyStrong a b)
include h hw hi0 hl0 hci harr hs

/-- **A read of the object returns a state**: the init's fresh one, or an update's, which an update on a state leaves
(`Upd.mbStep`); by induction on the updates coherence-before it, each update reads one. -/
theorem tx_read {b : E} (hrd : G.Reads b) (hbl : G.SameFp b i0) (hbi : ¬G.IsInit b) (hbn : ¬G.IsNc b) :
    ∃ s, G.rv b = .mbar s := by
  classical
  have harr' : ∀ a ∈ A, G.Reads a ∧ G.Writes a ∧ ¬G.IsInit a ∧ G.SameFp a i0 := fun a ha =>
    let ⟨h1, h2, h3, h4, _⟩ := harr a ha; ⟨h1, h2, h3, h4⟩
  have hfresh : (G.wv i0).obj = true := by rw [(LemSync.mb_init hi0).2.2]; rfl
  -- a read of the object from `i0` or from updates that write states returns a state
  have hsrc : ∀ b, G.Reads b → G.SameFp b i0 → ¬G.IsInit b → ¬G.IsNc b →
      (∀ w ∈ A, ∀ l, G.rf w l b → ∃ s, G.wv w = .mbar s) → ∃ s, G.rv b = .mbar s := by
    intro b hrd hbl hbi hbn hA
    have hb0 : G.In b l0 := (hbl l0).2 (by simp [Exec.In, Exec.fp, hi0, Ev.fp, hl0])
    rcases LemSync.mb_src h hw hi0 hci harr' hs hrd hbl hbi hbn with hall | ⟨w, hwA, l, hrf, hall⟩
    · rw [h.rv_src hrd hall hb0 hfresh, (LemSync.mb_init hi0).2.2]
      exact ⟨_, rfl⟩
    · obtain ⟨s, hs'⟩ := hA w hwA l hrf
      rw [h.rv_src hrd hall (h.wf.rf_wf w l b hrf).2.2.2 (by rw [hs']; rfl), hs']
      exact ⟨s, rfl⟩
  have hwA : ∀ m, ∀ a ∈ A, (A.filter (G.co · a)).card = m → ∃ s, G.wv a = .mbar s := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
    intro a ha hm
    obtain ⟨hrd, hwa, hai, hal, hwv⟩ := harr a ha
    obtain ⟨s, hs'⟩ := hsrc a hrd hal hai (not_nc_writes hwa) fun w hwA' l hrf => by
      have hco : G.co w a := (h.rmw_source hrf hwa).1
      have hal' : G.In a l := (h.wf.rf_wf w l a hrf).2.2.2
      refine ih _ ?_ w hwA' rfl
      rw [← hm]
      refine Finset.card_lt_card ⟨fun x hx => ?_, fun hsub => ?_⟩
      · simp only [Finset.mem_filter] at hx ⊢
        exact ⟨hx.1, h.wf.co_trans _ _ _ hx.2 hco ⟨l, ((harr x hx.1).2.2.2.1 l).2 ((hal l).1 hal'), hal'⟩⟩
      · exact h.wf.co_irrefl w (Finset.mem_filter.1 (hsub (Finset.mem_filter.2 ⟨hwA', hco⟩))).2
    rw [hwv, hs']
    exact Upd.mbStep_getD _ _ _
  exact hsrc b hrd hbl hbi hbn fun w hw' _ _ => hwA _ w hw' rfl

variable (hok : ∀ S ⊆ A, S.sum da ≤ c.1 ∧ MbState.txOk (S.sum dt) = true ∧ (0 ≤ S.sum dt ∨ ∀ x ∈ S, dt x ≤ 0))
  (hlast : ∀ S ⊆ A, S.sum da = c.1 → S.sum dt = 0 → S = A)
include hok hlast

/-- **An update reads a first-phase state**: the one some set `S` of other updates leaves (`tx_read`, `LemSync.mb_count`). -/
theorem tx_state {a : E} (ha : a ∈ A) :
    ∃ S ⊆ A, a ∉ S ∧ G.rv a = .mbar ⟨c.1, 0, c.1 - S.sum da, S.sum dt⟩ := by
  obtain ⟨hrd, hwa, hai, hal, -⟩ := harr a ha
  obtain ⟨s, hs'⟩ := tx_read h hw hi0 hl0 hci harr hs hrd hal hai (not_nc_writes hwa)
  obtain ⟨S, hS, haS, rfl, -⟩ := LemSync.mb_count h hw hi0 hci harr hs hok hlast a ha s hs'
  exact ⟨S, hS, haS, hs'⟩

/-- **An update is defined** on the state it reads (`tx_state`, `hok`). -/
theorem tx_defined {a : E} (ha : a ∈ A) : (Upd.mbStep (da a) (dt a) (G.rv a)).isSome := by
  obtain ⟨S, hS, haS, hs'⟩ := tx_state h hw hi0 hl0 hci harr hs hok hlast ha
  rw [hs', (tx_step_eq hok hS ha haS).1]
  rfl

/-- **A first-phase wait returns only on a completed phase**: a wait of parity 0 that returns read the update
completing the phase (`LemSync.mb_src`, `tx_state`), so the updates together count `c`'s arrivals and no transaction. -/
theorem tx_wait {q : E} {t : I.Th} {r : I.Rec} {k : Nat} {fp : List I.Loc} {sq : Strength Rd} {v : Val}
    (hq : G.ev q = .own t r k (.acc ⟨fp, .read sq (.wait (.parity false)) v⟩)) (hql : G.SameFp q i0) :
    A.sum da = c.1 ∧ A.sum dt = 0 := by
  classical
  have harr' : ∀ a ∈ A, G.Reads a ∧ G.Writes a ∧ ¬G.IsInit a ∧ G.SameFp a i0 := fun a ha =>
    let ⟨h1, h2, h3, h4, _⟩ := harr a ha; ⟨h1, h2, h3, h4⟩
  have hrd : G.Reads q := by simp [Exec.Reads, Exec.acc?, hq, Op.reads]
  have hqi := not_init_own hq
  have hans := h.blocks_answers hq (by simp [Op.blocks])
  have hrv0 : G.rv q = v := by simp [Exec.rv, hq, Op.rv?, Exec.acc?]
  simp only [Exec.acc?, hq, Option.map_some, Option.getD_some, Op.answers, beq_iff_eq, Op.mapR] at hans
  have hq0 : G.In q l0 := (hql l0).2 (by simp [Exec.In, Exec.fp, hi0, Ev.fp, hl0])
  rcases LemSync.mb_src h hw hi0 hci harr' hs hrd hql hqi (not_nc_acc hq) with hall | ⟨w, hwA, l, hrf, hall⟩
  · rw [← hrv0, h.rv_src hrd hall hq0 (by rw [(LemSync.mb_init hi0).2.2]; rfl),
      (LemSync.mb_init hi0).2.2] at hans
    simp [Cond.eval, MbState.fresh] at hans
  · obtain ⟨-, -, -, -, hwv⟩ := harr w hwA
    obtain ⟨S, hS, hwS, hs'⟩ := tx_state h hw hi0 hl0 hci harr hs hok hlast hwA
    obtain ⟨he, hdone⟩ := tx_step_eq hok hS hwA hwS
    rw [hs', he, Option.getD_some] at hwv
    rw [← hrv0, h.rv_src hrd hall (h.wf.rf_wf w l q hrf).2.2.2 (by rw [hwv]; rfl), hwv] at hans
    have hph : (MbState.step (da w) (dt w) ⟨c.1, 0, c.1 - S.sum da, S.sum dt⟩).phase ≠ 0 := by
      intro h0; simp [Cond.eval, h0] at hans
    obtain ⟨h1, h2⟩ := hdone hph
    rw [← hlast _ (Finset.insert_subset hwA hS) h1 h2]
    exact ⟨h1, h2⟩

end Tx

end Copy

end Lachesis
