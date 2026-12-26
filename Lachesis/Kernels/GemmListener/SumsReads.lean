import Kernels.GemmListener.StagesHeld
import Kernels.GemmListener.TmemHeld
import Kernels.GemmListener.SumsTile

/-! # Which write a read takes its bytes from

The uses of a place are in order, so a product's read of a stage takes its bytes from its own step's copies, its read of a cell what the product before left there, and a storing thread's load what the square's last product left.
-/

namespace Lachesis.GemmListener.Sums
open Front Exec Quarter

variable {k : KLaunch} {d : KDecoded} {E : Type} {W : World k d E} {t u : Thread k} {i i' j j' v c c' p g : Nat} {x x' : Entry} {y y' : Ev Loc} {e a b r s w i0 : E} {l : Loc}

/-- A read's source is neither the start's, nor after it, nor before a write that the read comes after. -/
theorem source (hrf : W.H.rf w l r) (hl : W.H.In a l) (hw : W.H.Writes a) (hi : ¬W.H.IsInit a) (hne : a ≠ r) (hc : W.H.Cause a r) : ¬W.H.IsInit w ∧ ¬W.H.Cause r w ∧ (w ≠ a → ¬W.H.Cause w a) := by
  obtain ⟨hw', -, hwl, -⟩ := W.ha.wf.rf_wf _ _ _ hrf
  exact ⟨fun h => W.ha.no_read_init hrf h hw hl hi hne hc, W.ha.not_cause_rf hrf, fun h h' => W.ha.no_read_overwritten hrf hw hl h.symm hne hc (W.ha.co_of_cause hw' hw ⟨l, hwl, hl⟩ h h')⟩

/-- **A product reads what its own step's copies left in the stage.** -/
theorem stage_from (R : W.Right) (hc : c < k.nctas) (hp : 33792 ≤ p) (T : Stg.Takes W c p g r) (hrf : W.H.rf w (sm c p) r) : Stg.Fills W c p g w := by
  obtain ⟨hw, -, hwl, -⟩ := W.ha.wf.rf_wf _ _ _ hrf
  obtain ⟨a, F⟩ := T.filled R hc
  have hia : ¬W.H.IsInit a := by obtain ⟨-, -, -, -, -, -, he, -⟩ := F; rintro ⟨_, _, h⟩; rw [he] at h; cases h
  have hla : W.H.In a (sm c p) := by obtain ⟨-, -, -, -, -, -, he, -, h, -⟩ := F; simpa [Exec.In, Exec.fp, he] using h
  obtain ⟨s1, s2, s3⟩ := source hrf hla F.data.2.1 hia (by rintro rfl; exact T.data.2 F.data.2.1) (F.takes R hc T le_rfl rfl)
  rcases Stg.touches R s1 hwl hp with ⟨g', F'⟩ | ⟨g', T'⟩
  swap; · exact (T'.data.2 hw).elim
  have h8 : g % 8 = g' % 8 := Stg.Of.inj (F.of R) (F'.of R) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
  rcases Nat.lt_trichotomy g' g with h | rfl | h
  · refine (s3 ?_ (Stg.refill R F' F h h8.symm)).elim
    rintro rfl
    obtain ⟨D, hx, hg, -, -, -, he, -⟩ := F; obtain ⟨D', hx', hg', -, -, -, he', -⟩ := F'
    have := Stg.one_entry D D' he he'; subst this; omega
  · exact F'
  · exact (s2 (T.fills R F' h h8)).elim

/-! ## The cells -/

/-- Event `e` is the write of the square `v`'s product number `n` (four to a step) into block `c`'s cells. -/
def Prod (W : World k d E) (c v n : Nat) (e : E) : Prop := ∃ (t : Thread k) (i : Nat) (x : Entry) (rc : Rec) (b0 : Access Loc Nat .unit) (i0 : E) (b1 : Access Loc E .unit) (s : Nat) (acc : Bool) (q z : Nat),
  W.Unit t i x rc (rk k c % 2) (.mma (128 * (v % 4)) (256, 128)) b0 i0 e b1 ∧ x.act = .mma s (v % 4) acc q ∧ t.1.val = fst k c ∧ x.v = v + 1 ∧ 4 * x.j + q = n + 4 ∧ b1.op = .write .weak z

theorem prod_mem {l0 L V : Nat} {a : Nat → Nat} {q : Nat} (hr : rk k c % 2 = 0) (hv : v < V) (hj : j < steps k) (hq : q < 4) : ∃ m s acc, (⟨v + 1, j + 1, 894 + 19 * q, m, .mma s (v % 4) acc q, true⟩ : Entry) ∈ acts k c 0 l0 L a V := by
  have one {x : Entry} (h : x ∈ Stg.use1 k v j) : x ∈ acts k c 0 l0 L a V := Stg.use_mem hr hv hj h
  unfold Stg.use1 mul1 at one
  interval_cases q
  · exact ⟨_, _, _, one (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))⟩
  · exact ⟨_, _, _, one (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))⟩
  · exact ⟨_, _, _, one (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))⟩
  · exact ⟨_, _, _, one (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))⟩

/-- Before what the warp does later stands each product of the square, with its write of all the accumulator. -/
theorem prod_ex (R : W.Right) (hc : c < k.nctas) {q0 r0 m0 : Nat} (D : W.Do t i x j' y e) (hw : wp t = 0) (hl : ln t = el t) (hct : t.1.val = fst k c) (hv : v < W.sq (World.clu t)) (hj : j < steps k) (hq : q0 < 4) (hx : x.v = v + 1 ∧ (j + 1 < x.j ∨ j + 1 = x.j ∧ 894 + 19 * q0 < x.i))
    (hr : r0 < 128) (hm : m0 < 128) : ∃ a, Prod W c v (4 * j + q0) a ∧ W.H.In a (.cell c r0 (128 * (v % 4) + m0)) := by
  have he : rk k t.1 % 2 = 0 := by rw [hct]; exact even_fst W.set hc
  obtain ⟨m, s, acc, hmem⟩ := prod_mem (l0 := ln t) (L := el t) (a := W.ans (World.clu t)) he hv hj hq
  rw [← hw] at hmem
  obtain ⟨i1, rc, -, O⟩ := R.past D hmem (fun _ => hl) (by unfold Entry.lt; simp only; omega)
  obtain ⟨_, _, _, h0, hd⟩ := O.toRcd.said
  obtain ⟨p, n1, n, h1, h2⟩ : ∃ p n1 n : Nat, (rc.own[0]?).bind (·[p]?) = some (.issue (.mma (128 * (v % 4)) (256, 128))) ∧ (rc.unit[p]?).bind (·[n1]?) = some ⟨accFp c (v % 4), .write .weak n⟩ := by
    have hrt := W.set.rk_lt c
    have hcl : bl k t.1 (lead (rk k t.1) + rk k c % 2) = c := by
      rw [hct, rk_fst W.set hc, show lead (lead (rk k c)) + rk k c % 2 = rk k c by unfold lead; omega, bl_fst W.set hc hrt, W.set.bl_rk hc]
    cases hd with
    | bad hs => cases hs
    | loose hp => exact absurd h0 hp
    | mma _ hv0 hv1 =>
      rcases Nat.mod_two_eq_zero_or_one (rk k c) with hr | hr <;> rw [hr] at hcl
      · obtain ⟨_, _, _, vs, n, -, -, h, -⟩ := product hv0
        rw [Nat.add_zero] at hcl; rw [hcl] at h
        exact ⟨0, vs.length, n, rfl, h⟩
      · obtain ⟨_, _, _, vs, n, -, -, h, -⟩ := product hv1
        rw [hcl] at h
        exact ⟨1, vs.length, n, rfl, h⟩
  obtain ⟨i0, hi0⟩ := O.all h1
  obtain ⟨a, i2, b1, he1, hi2, nm, hb⟩ := W.units hi0 O.rec_ h1 h2
  have hop : b1.op = .write .weak n := by
    obtain ⟨fp, op⟩ := b1
    simp only [Access.mk.injEq] at hb
    cases op <;> simp [Op.mapR] at hb ⊢; exact hb.2
  have hla : W.H.In a (.cell c r0 (128 * (v % 4) + m0)) := by
    simp only [Exec.In, Exec.fp, he1, hb]; rw [show b1.fp = accFp c (v % 4) from congrArg Access.fp hb]
    exact mem_acc.2 ⟨r0, hr, m0, hm, rfl⟩
  refine ⟨a, ?_, hla⟩
  have same {t' : Thread k} {i' : Nat} {x' : Entry} {rc' : Rec} {n' : Nat} {c' : AsyncOp} {b0 : Access Loc Nat .unit} {i3 : E} {b2 : Access Loc E .unit} (U : W.Unit t' i' x' rc' n' c' b0 i3 a b2) : t = t' ∧ i1 = i' ∧ (⟨v + 1, j + 1, 894 + 19 * q0, m, .mma s (v % 4) acc q0, true⟩ : Entry) = x' ∧ b1 = b2 := by
    obtain ⟨rfl, rfl⟩ := Event.unit.inj (he1.symm.trans U.ev)
    obtain ⟨rfl, h, -⟩ := Event.own.inj (hi2.symm.trans U.issue)
    obtain ⟨-, rfl⟩ := Prod.mk.inj h
    exact ⟨rfl, rfl, Option.some.inj (O.tag.symm.trans U.rcd.tag), rfl⟩
  cases (World.cel_at R (by rintro ⟨_, _, h⟩; rw [he1] at h; cases h) hla).2.2 with
  | grant D | free D => have := D.ev.symm.trans he1; cases this
  | load U hx => obtain ⟨-, -, rfl, -⟩ := same U; cases hx
  | sum U hx hct' hv' hq' =>
    obtain ⟨rfl, rfl, rfl, rfl⟩ := same U
    obtain ⟨rfl, h4, rfl, rfl⟩ := Act.mma.inj hx
    rw [← h4] at U
    exact ⟨_, _, _, _, _, _, _, _, _, _, n, U, rfl, hct', rfl, by simp only; omega, hop⟩

theorem not_init_unit {b : Access Loc E .unit} (h : W.H.ev e = .unit i0 b) : ¬W.H.IsInit e := by rintro ⟨_, _, h'⟩; rw [h] at h'; cases h'

/-- **A read of a cell takes its bytes from a product**, if it comes after it and before, or in one unit with, every later one. -/
theorem cell_from (R : W.Right) (hc : c < k.nctas) {n r0 m0 : Nat} (P : Prod W c v n a) (hla : W.H.In a (.cell c r0 m0)) {b : Access Loc E .unit} (he : W.H.ev r = .unit i0 b) (hl : W.H.In r (.cell c r0 m0)) (hrd : ¬W.H.Writes r) (hb : W.H.BaseCause a r) (hrf : W.H.rf w (.cell c r0 m0) r)
    (late : ∀ {v' n' : Nat} {e : E}, Prod W c v' n' e → W.H.In e (.cell c r0 m0) → W.H.Writes e → v % 4 = v' % 4 → v < v' ∨ v = v' ∧ n < n' → W.H.BaseCause r e ∨ W.H.Dep r e) : Prod W c v n w := by
  obtain ⟨hw, -, hwl, -⟩ := W.ha.wf.rf_wf _ _ _ hrf
  have ir := not_init_unit he
  obtain ⟨t, i, x, rc, b0, i1, b1, s, acc, q, z, U, hx, hct, hv, hn, hop⟩ := id P
  have ia := not_init_unit U.ev
  have hwa : W.H.Writes a := by simp [Exec.Writes, acc?, U.ev, hop, Op.writes]
  have hne : a ≠ r := by rintro rfl; exact hrd hwa
  obtain ⟨s1, s2, s3⟩ := source hrf hla hwa ia hne (World.cel_cause R ia ir hla hl hb hne)
  have before (h : W.H.BaseCause w a) (hn : w ≠ a) : False := s3 hn (World.cel_cause R s1 ia hwl hla h hn)
  have hwr : r ≠ w := by rintro rfl; exact hrd hw
  have behind (h : W.H.BaseCause r w) : False := s2 (World.cel_cause R ir s1 hl hwl h hwr)
  have ca := (World.cel_at R ia hla).2.2
  have cr := (World.cel_at R ir hl).2.2
  obtain ⟨-, -, hC⟩ := World.cel_at R s1 hwl
  cases hC with
  | grant D h1 h2 h3 =>
    have hwa : a ≠ w := by rintro rfl; have := U.ev; rw [D.ev] at this; cases this
    exact (before (World.grant_lt R hc D h1 h2 h3 ca hwa) hwa.symm).elim
  | free D h1 h2 h3 h4 => exact (behind (World.free_gt R hc D h1 h4 cr ⟨_, _, he⟩ hl)).elim
  | load U' _ _ _ _ hop' => simp [Exec.Writes, acc?, U'.ev, hop', Op.writes] at hw
  | @sum t' i' x' rc' b0' i1' b1' s' q' v' acc' U' hx' hct' hv' hq' hop' =>
    obtain ⟨z', hop'⟩ : ∃ z, b1'.op = .write .weak z := by
      rcases hop' with h | ⟨-, _, h⟩
      · exact h
      · simp [Exec.Writes, acc?, U'.ev, h, Op.writes] at hw
    have hqa : 128 * (v % 4) ≤ m0 ∧ m0 < 128 * (v % 4) + 128 := by
      have h : Loc.cell c r0 m0 ∈ b0.fp := by rw [← U.fp]; simpa [Exec.In, Exec.fp, U.ev] using hla
      cases ca with
      | grant D | free D => have := D.ev.symm.trans U.ev; cases this
      | load U1 _ _ _ _ h1 => obtain ⟨rfl, rfl⟩ := Event.unit.inj (U.ev.symm.trans U1.ev); rw [hop] at h1; cases h1
      | sum U1 h1 _ h2 h3 =>
        obtain ⟨rfl, rfl⟩ := Event.unit.inj (U.ev.symm.trans U1.ev)
        obtain ⟨rfl, h, -⟩ := Event.own.inj (U.issue.symm.trans U1.issue)
        obtain ⟨-, rfl⟩ := Prod.mk.inj h
        cases U.rcd.tag.symm.trans U1.rcd.tag
        rw [show v = _ from Nat.succ.inj (hv.symm.trans h2)]; exact h3
    have h4 : v % 4 = v' % 4 := by omega
    obtain ⟨-, -, -, v1, -, j1, -, hq1, hp1, -⟩ := at_mma (R.mem U.doo).1 hx
    obtain ⟨-, -, -, v2, -, j2, -, hq2, hp2, -⟩ := at_mma (R.mem U'.doo).1 hx'
    have P' : Prod W c v' (4 * j2 + q') w := ⟨t', i', x', rc', b0', i1', b1', s', acc', q', z', U', hx', hct', hv', by omega, hop'⟩
    by_cases h1 : v = v' ∧ n = 4 * j2 + q'
    · obtain ⟨rfl, rfl⟩ := h1; exact P'
    by_cases h2 : v < v' ∨ v = v' ∧ n < 4 * j2 + q'
    · rcases late P' hwl hw h4 h2 with h | h
      · exact (behind h).elim
      · exact (W.ha.noThinAir w (.tail (.single (.inr (.inr ⟨_, hrf⟩))) (.inr h))).elim
    · obtain rfl := World.mult_ext R U.doo U'.doo hx hx' (hct.trans hct'.symm)
      have hlt : x'.lt x := by unfold Entry.lt; omega
      rw [← h4] at U'
      refine (before (World.sum_sum R U' U hlt (by rw [hop, hop']; simp [Op.operand?, pipes])) ?_).elim
      rintro rfl
      obtain ⟨rfl, rfl⟩ := Event.unit.inj (U.ev.symm.trans U'.ev)
      obtain ⟨-, h, -⟩ := Event.own.inj (U.issue.symm.trans U'.issue)
      obtain ⟨-, rfl⟩ := Prod.mk.inj h
      cases U.rcd.tag.symm.trans U'.rcd.tag
      exact Entry.lt_irrefl hlt

/-- **A product adds to what the product before left.** -/
theorem acc_from (R : W.Right) (hc : c < k.nctas) {rc : Rec} {b0 : Access Loc Nat .unit} {b1 : Access Loc E .unit} {s q0 n r0 m0 : Nat} {acc : Bool} {o : Val} (U : W.Unit t i x rc (rk k c % 2) (.mma (128 * (v % 4)) (256, 128)) b0 i0 r b1) (hx : x.act = .mma s (v % 4) acc q0) (hct : t.1.val = fst k c) (hv : x.v = v + 1)
    (hop : b1.op = .read .weak (.feed .acc) o) (hn : 4 * x.j + q0 = n + 1 + 4) (hr : r0 < 128) (hm : m0 < 128) (hl : W.H.In r (.cell c r0 (128 * (v % 4) + m0))) (hrf : W.H.rf w (.cell c r0 (128 * (v % 4) + m0)) r) : Prod W c v n w := by
  obtain ⟨hw, -, hle, v1, hv1, j, hj, hq, hp, -⟩ := at_mma (R.mem U.doo).1 hx
  obtain rfl : v1 = v := by omega
  obtain ⟨a, P, hla⟩ := prod_ex R hc (j := n / 4) (q0 := n % 4) U.doo hw ((R.mem U.doo).2 hle) hct hv1 (by omega) (by omega) ⟨hv, by omega⟩ hr hm
  rw [Nat.div_add_mod] at P
  have hrd : ¬W.H.Writes r := by simp [Exec.Writes, acc?, U.ev, hop, Op.writes]
  refine cell_from R hc P hla U.ev hl hrd ?_ hrf fun {v' n' e} P' hl' hw' h4 hlt => ?_
  · obtain ⟨t', i', x', rc', b0', i1, b1', s', acc', q', z, U', hx', hct', hv', hn', hop'⟩ := P
    obtain rfl := World.mult_ext R U'.doo U.doo hx' hx (hct'.trans hct.symm)
    obtain ⟨-, -, -, _, -, j', -, hq', hp', -⟩ := at_mma (R.mem U'.doo).1 hx'
    exact World.sum_sum R U' U (by unfold Entry.lt; omega) (by rw [hop, hop']; simp [Op.operand?, pipes])
  · obtain ⟨t', i', x', rc', b0', i1, b1', s', acc', q', z, U', hx', hct', hv', hn', hop'⟩ := P'
    obtain rfl := World.mult_ext R U.doo U'.doo hx hx' (hct.trans hct'.symm)
    obtain ⟨-, -, -, _, -, j', -, hq', hp', -⟩ := at_mma (R.mem U'.doo).1 hx'
    rw [← h4] at U'
    by_cases hlt : x.lt x'
    · exact .inl (World.sum_sum R U U' hlt (by rw [hop, hop']; simp [Op.operand?, pipes]))
    · obtain ⟨rfl, rfl⟩ := R.once U.doo U'.doo (by unfold Entry.lt at hlt; omega)
      exact .inr (.inl ⟨U.same U', hrd, hw'⟩)

/-- **A storing thread loads what the square's last product left.** -/
theorem load_from (R : W.Right) {rc : Rec} {n0 r0 m0 n : Nat} {b0 : Access Loc Nat .unit} {b1 : Access Loc E .unit} {o : Val} (U : W.Unit t i x rc n0 .tcLd b0 i0 r b1) {A : Nat} (hx : x.act = .tcld A) (hv : x.v = v + 1) (hop : b1.op = .read .weak (.feed .tmem) o) (hn : n + 1 = 4 * steps k)
    (hr : r0 < 128) (hm : m0 < 128) (hl : W.H.In r (.cell t.1 r0 (128 * (v % 4) + m0))) (hrf : W.H.rf w (.cell t.1 r0 (128 * (v % 4) + m0)) r) : Prod W t.1 v n w := by
  have hc := t.1.isLt
  obtain ⟨hw, v1, hv1, _, -, hp, -⟩ := at_tcld (R.mem U.doo).1 hx
  obtain rfl : v1 = v := by omega
  obtain ⟨_, _, _, _, -, -, -, h⟩ := World.summed R U.doo hw hv1 ⟨hv, .inr (by omega)⟩
  obtain ⟨g, n1, xc, ic, -, h1, h2, h3, h4, C, -, -⟩ := h v1 le_rfl rfl
  obtain ⟨a, P, hla⟩ := prod_ex R hc (j := steps k - 1) (q0 := 3) C h2 (by rw [el, h2]; exact h3) h1 (by rw [World.clu_of_fst W hc h1 rfl]; exact hv1) (by omega) (by decide) ⟨h4.1, by omega⟩ hr hm
  rw [show 4 * (steps k - 1) + 3 = n by omega] at P
  refine cell_from R hc P hla U.ev hl (by simp [Exec.Writes, acc?, U.ev, hop, Op.writes]) ?_ hrf fun {v' n' e} P' hl' hw' h4 hlt => ?_
  · obtain ⟨t', i', x', rc', b0', i1, b1', s', acc', q', z, U', hx', hct', hv', hn', hop'⟩ := P
    exact World.sum_load R U' hx' hv' (by rw [hop']; rfl) U hx hv (by rw [hop]; rfl) hct'.symm le_rfl rfl
  · obtain ⟨t', i', x', rc', b0', i1, b1', s', acc', q', z, U', hx', hct', hv', hn', hop'⟩ := P'
    obtain ⟨-, -, -, _, -, j', hj', hq', hp', -⟩ := at_mma (R.mem U'.doo).1 hx'
    obtain ⟨f, hF, h⟩ := World.to_mma R U'.doo rfl hx' hv' hct'.symm hw (by omega) h4
    exact .inl (((World.load_rep R hF U hx hp.1 (by rw [hop]; rfl)).trans (h hl (World.cell_space W))).path (World.edge U'.ev (by rw [hop']; rfl)))

end Lachesis.GemmListener.Sums
