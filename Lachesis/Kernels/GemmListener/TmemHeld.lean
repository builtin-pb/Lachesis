import Kernels.GemmListener.TmemOrder

/-! # The cells are used well -/

namespace Lachesis.GemmListener
open Front Exec Ring

variable {k : KLaunch} {d : KDecoded}

namespace World
variable {E : Type} {W : World k d E} {t u : Thread k} {i i' j j' m n c r q v v' : Nat} {x x' : Entry} {y : Ev Loc} {e a b i0 : E}

/-- **The first product of a square writes all of its accumulator**, before what its thread does behind it. -/
theorem first_sum (R : W.Right) (hc : c < k.nctas) (D : W.Do t i x j y e) (hw : wp t = 0) (hl : ln t = el t) (hct : t.1.val = fst k c) (hv : v < W.sq (clu t)) (hx : x.v = v + 1 ∧ (1 < x.j ∨ x.j = 1 ∧ 938 < x.i)) (hr : r < 128) (hq : 128 * (v % 4) ≤ q ∧ q < 128 * (v % 4) + 128) :
    ∃ a i1 x1 rc n0 b0 i0 b1 s n, W.Unit t i1 x1 rc n0 (.mma (128 * (v % 4)) (256, 128)) b0 i0 a b1 ∧ x1.act = .mma s (v % 4) false 0 ∧ x1.v = v + 1 ∧ x1.lt x ∧ b1.op = .write .weak n ∧ W.H.In a (.cell c r q) := by
  have he : rk k t.1 % 2 = 0 := by rw [hct]; exact even_fst W.set hc
  have hS : 0 < steps k := by have := W.set.host.depth.1; unfold steps; omega
  obtain ⟨-, -, h⟩ := in_mult (k := k) (c := t.1) (l := ln t) (W := el t) (a := W.ans (clu t)) hw he hv
  obtain ⟨-, ⟨m, hm⟩⟩ := h 0 hS
  obtain ⟨i1, rc, -, O⟩ := R.past D hm (fun _ => hl) (by unfold Entry.lt; simp only; omega)
  obtain ⟨_, _, _, h0, hd⟩ := O.toRcd.said
  obtain ⟨p, n1, n, y0, h1, h2, h3⟩ : ∃ (p n1 n : Nat) (y0 : AsyncOp), (rc.own[0]?).bind (·[p]?) = some (.issue y0) ∧ (rc.unit[p]?).bind (·[n1]?) = some ⟨accFp c (v % 4), .write .weak n⟩ ∧ y0 = .mma (128 * (v % 4)) (256, 128) := by
    have hrt := W.set.rk_lt c
    have hcl : bl k t.1 (lead (rk k t.1) + rk k c % 2) = c := by
      rw [hct, rk_fst W.set hc, show lead (lead (rk k c)) + rk k c % 2 = rk k c by unfold lead; omega, bl_fst W.set hc hrt, W.set.bl_rk hc]
    have last {c' h p0 p1 : Nat} {U : List (Access Loc Nat .unit)} {s a q0 : Nat} {acc : Bool} (hU : MmaSum c' h p0 p1 s a acc q0 U) : ∃ n1 n : Nat, U[n1]? = some ⟨accFp c' a, .write .weak n⟩ := by
      obtain ⟨A, B0, B1, vs, ws, f, -, rfl, -⟩ := hU
      obtain ⟨n1, h⟩ := List.mem_iff_getElem?.1 (List.mem_append_right (List.map (fun ((fp, op), v) => (⟨fp, .read .weak (.feed op) v⟩ : Access Loc Nat .unit)) ((readList A B0 B1 c' a acc).zip vs)) (List.mem_singleton_self (⟨accFp c' a, .write .weak (ws.foldr (fun w acc => w + 2 ^ 32 * acc) 0)⟩ : Access Loc Nat .unit)))
      exact ⟨n1, _, h⟩
    cases hd with
    | bad hs => cases hs
    | loose hp => exact absurd h0 hp
    | mma _ hv0 hv1 =>
      rcases Nat.mod_two_eq_zero_or_one (rk k c) with hr | hr <;> rw [hr] at hcl
      · obtain ⟨n1, n, h⟩ := last hv0
        rw [Nat.add_zero] at hcl; rw [hcl] at h
        exact ⟨0, n1, n, _, rfl, h, rfl⟩
      · obtain ⟨n1, n, h⟩ := last hv1
        rw [hcl] at h
        exact ⟨1, n1, n, _, rfl, h, rfl⟩
  subst h3
  obtain ⟨i0, hi0⟩ := O.all h1
  obtain ⟨a, i2, b1, he1, hi2, nm, hb⟩ := W.units hi0 O.rec_ h1 h2
  obtain ⟨t', i', x', rc', n0, c', b0, U⟩ := unit_ R he1
  have h4 := U.issue
  rw [hi2] at h4
  simp only [Event.own.injEq, Prod.mk.injEq, Ev.issue.injEq] at h4
  obtain ⟨rfl, ⟨-, rfl⟩, -, rfl⟩ := h4
  have := U.rcd.tag.symm.trans O.tag; cases this
  obtain ⟨fp, op1⟩ := b1
  simp only [Access.mk.injEq] at hb
  obtain ⟨rfl, hb⟩ := hb
  refine ⟨a, _, _, _, _, _, _, _, _, n, U, rfl, rfl, by unfold Entry.lt; simp only; omega, ?_, ?_⟩
  · cases op1 <;> simp [Op.mapR] at hb ⊢; exact hb
  · simp only [Exec.In, Exec.fp, he1]
    exact mem_acc.2 ⟨r, hr, q - 128 * (v % 4), by omega, by congr 1; omega⟩

/-- **What a use of a cell reads was written there before.** -/
theorem cel_source (R : W.Right) (hc : c < k.nctas) (hi : ¬W.H.IsInit e) (hu : W.IsUnit e) (hl : W.H.In e (.cell c r q)) (hrd : W.H.Reads e) : ∃ a, W.IsUnit a ∧ W.H.Writes a ∧ W.H.In a (.cell c r q) ∧ a ≠ e ∧ W.H.BaseCause a e := by
  obtain ⟨hr, -, hC⟩ := cel_at R hi hl
  have fin {a i0 : E} {b1 : Access Loc E .unit} {n : Nat} (he : W.H.ev a = .unit i0 b1) (hop : b1.op = .write .weak n) (hla : W.H.In a (.cell c r q)) (hp : W.H.BaseCause a e) : ∃ a, W.IsUnit a ∧ W.H.Writes a ∧ W.H.In a (.cell c r q) ∧ a ≠ e ∧ W.H.BaseCause a e :=
    ⟨a, ⟨_, _, he⟩, by simp [Exec.Writes, acc?, he, hop, Op.writes], hla, by rintro rfl; simp [Exec.Reads, acc?, he, hop, Op.reads, Op.rv?] at hrd, hp⟩
  cases hC with
  | grant D | free D => obtain ⟨_, _, h⟩ := hu; rw [D.ev] at h; cases h
  | @sum t i x rc b0 i0 b1 s q0 v acc U hx hct hv hq hop =>
    obtain ⟨hf, o, hop⟩ : ¬(x.j = 1 ∧ x.i = 938) ∧ ∃ o, b1.op = .read .weak (.feed .acc) o := by
      rcases hop with ⟨n, h⟩ | h
      · simp [Exec.Reads, acc?, U.ev, h, Op.reads, Op.rv?] at hrd
      · exact h
    obtain ⟨hw, -, hl', v2, hv2, j, hj, hq0, hp, -⟩ := at_mma (R.mem U.doo).1 hx
    obtain rfl : v2 = v := by omega
    obtain ⟨a, i1, x1, rc1, n0, b0', i0', b1', s', n, U', -, -, h1, h2, h3⟩ := first_sum R hc U.doo hw ((R.mem U.doo).2 hl') hct hv2 ⟨hv, by omega⟩ hr hq
    exact fin U'.ev h2 h3 (sum_sum R U' U h1 (by rw [h2, hop]; simp [Op.operand?, pipes]))
  | @load t i x rc n b0 i0 b1 v n0 o U hx hct hv hq hop =>
    obtain ⟨hw, v2, hv2, _, -, hp, -⟩ := at_tcld (R.mem U.doo).1 hx
    obtain rfl : v2 = v := by omega
    obtain ⟨_, _, _, _, -, -, -, h⟩ := summed R U.doo hw hv2 ⟨hv, .inr (by omega)⟩
    obtain ⟨g, n1, xc, ic, a', h1, h2, h3, h4, C, -, -⟩ := h v2 le_rfl rfl
    rw [hct] at h1
    obtain ⟨a, i1, x1, rc1, n2, b0', i0', b1', s', n3, U', h5, h6, -, h7, h8⟩ := first_sum R hc C h2 (by rw [el, h2]; exact h3) h1 (by rw [clu_of_fst W hc h1 hct]; exact hv2) ⟨h4.1, .inl (by have := W.set.host.depth.1; rw [h4.2.1]; unfold steps; omega)⟩ hr hq
    exact fin U'.ev h7 h8 (sum_load R U' h5 h6 (by rw [h7]; rfl) U hx hv (by rw [hop]; rfl) (by rw [hct, h1]) le_rfl rfl)

/-- Base causality of two uses of a cell is causality. -/
theorem cel_cause (R : W.Right) (ha : ¬W.H.IsInit a) (hb : ¬W.H.IsInit b) (hla : W.H.In a (.cell c r q)) (hlb : W.H.In b (.cell c r q)) (h : W.H.BaseCause a b) (hne : a ≠ b) : W.H.Cause a b := by
  have side {e : E} (hi : ¬W.H.IsInit e) (hl : W.H.In e (.cell c r q)) : W.H.proxy e ≠ .texture ∧ ∀ a, W.H.operand? e ≠ some (.map a) := by
    have hC := (cel_at R hi hl).2.2
    rcases hC.kind with hu | ⟨t, i, b0, o, D, -⟩ | ⟨t, i, x, o, D, -⟩
    · exact (hC.data hu).2.2
    · exact ⟨by rw [proxy_own D.ev]; simp, by simp [Exec.operand?, acc?, D.ev, Op.mapR, Op.operand?]⟩
    · exact ⟨by rw [proxy_own D.ev]; simp, by simp [Exec.operand?, acc?, D.ev, Op.mapR, Op.operand?]⟩
  exact h.on_cell hla hlb (cell_space W) hne (side ha hla).2 (side hb hlb).2 (side ha hla).1 (side hb hlb).1

/-- A grant finds its cells unheld. -/
theorem grant_cells (R : W.Right) (hc : c < k.nctas) {b0 : Nat} {o : Val} (D : W.Do t i grantAt 3 (.acc ⟨cells (fst k c) ++ cells (oth k (fst k c)), .rmw .weak (.alloc b0 16) none o⟩) e) (hw : wp t = 0) (h0 : ln t = 0) (hct : t.1.val = fst k c) : o = .unheld := by
  have hf := fst_lt W.set hc
  have mem {l : Loc} (hl : W.H.In e l) : ∃ c' r' q', l = .cell c' r' q' ∧ c' < k.nctas ∧ fst k c' = fst k c := by
    have hl : l ∈ cells (fst k c) ++ cells (oth k (fst k c)) := by simpa [Exec.In, Exec.fp, D.ev, Ev.fp] using hl
    rcases List.mem_append.1 hl with h | h <;> obtain ⟨r', -, q', -, h⟩ := mem_cells.1 h
    · exact ⟨_, _, _, h, hf, fst_fst W.set hc⟩
    · exact ⟨_, _, _, h, oth_lt W.set hf, (fst_oth W.set hf).trans (fst_fst W.set hc)⟩
  have hr := W.ha.read_initial (r := e) (v := .unheld) (by simp [Exec.Reads, acc?, D.ev, Op.reads]) (not_init_own D.ev) ⟨.cell (fst k c) 0 0, by simp only [Exec.In, Exec.fp, D.ev, Ev.fp]; exact List.mem_append_left _ (mem_cells.2 ⟨0, by decide, 0, by decide, rfl⟩)⟩ rfl
    (fun {y l} hy hl hl' => by
      obtain ⟨c', r', q', rfl, -⟩ := mem hl'
      rw [W.init_val hy hl]; rfl)
    (fun {y l} hw' hy hl hl' hne => by
      obtain ⟨c', r', q', rfl, h1, h2⟩ := mem hl'
      exact cel_cause R (not_init_own D.ev) hy hl' hl (grant_lt R h1 (by rw [h2]; exact D) hw h0 (by rw [h2]; exact hct) (cel_at R hy hl).2.2 hne) hne.symm)
  simpa [Exec.rv, acc?, D.ev, Op.mapR, Op.rv?] using hr

/-- The grant of a cell that is used by a unit, or given back. -/
theorem granted (R : W.Right) (hc : c < k.nctas) (hi : ¬W.H.IsInit e) (hl : W.H.In e (.cell c r q)) (hg : ∀ t i b o, W.Do t i grantAt 3 (.acc ⟨cells (fst k c) ++ cells (oth k (fst k c)), .rmw .weak (.alloc b 16) none o⟩) e → False) : ∃ a, W.H.Writes a ∧ ¬W.H.IsInit a ∧ W.H.In a (.cell c r q) ∧ a ≠ e ∧ W.H.Cause a e := by
  obtain ⟨hr, hq, hC⟩ := cel_at R hi hl
  have hM : W.Made (fst k c) := by
    cases hC with
    | grant D => exact (hg _ _ _ _ D).elim
    | @free t i x o D hx hw h0 hct =>
      have := made R D hw h0 (end_lt (at_dealloc (R.mem D).1 hx).2.1)
      rw [hct] at this
      obtain ⟨h⟩ := this
      exact ⟨by rw [pool_fst, fst_fst W.set hc]; exact h⟩
    | @sum t i x rc b0 i0 b1 s q0 v acc U hx hct hv hq hop =>
      have := made_mult R U.doo (at_mma (R.mem U.doo).1 hx).1 (.inl (by rw [hv]; exact Nat.succ_pos _))
      rwa [hct] at this
    | @load t i x rc n b0 i0 b1 v n0 o U hx hct hv hq hop =>
      obtain ⟨hw, v2, hv2, _, -, hp, -⟩ := at_tcld (R.mem U.doo).1 hx
      obtain ⟨_, _, _, _, -, -, -, h⟩ := summed R U.doo hw hv2 ⟨hp.1, .inr (by omega)⟩
      obtain ⟨g, n1, xc, ic, a', h1, h2, h3, h4, C, -, -⟩ := h v2 le_rfl rfl
      have := made_mult R C h2 (.inl (by rw [h4.1]; exact Nat.succ_pos _))
      rwa [h1, hct] at this
  obtain ⟨g, i, b0, -, u, -, a, h1, h2, h3, -, A⟩ := hM.ex
  rw [fst_fst W.set hc] at h1 A
  have hla : W.H.In a (.cell c r q) := by
    have hm : Loc.cell c r q ∈ cells c := mem_cells.2 ⟨r, hr, q, hq, rfl⟩
    simp only [Exec.In, Exec.fp, A.ev, Ev.fp]
    rcases Nat.mod_two_eq_zero_or_one (rk k c) with he | he
    · rw [fst_even W.set hc he]; exact List.mem_append_left _ hm
    · rw [← oth_odd W.set hc he, oth_oth W.set hc]; exact List.mem_append_right _ hm
  have hne : a ≠ e := by rintro rfl; exact hg _ _ _ _ A
  exact ⟨a, by simp [Exec.Writes, acc?, A.ev, Op.writes], not_init_own A.ev, hla, hne, cel_cause R (not_init_own A.ev) hi hla hl (grant_lt R hc A h2 h3 h1 hC hne.symm) hne⟩

/-- What is given back are numbers. -/
theorem free_cells (R : W.Right) (hc : c < k.nctas) {o : Val} (D : W.Do t i x 2 (.acc ⟨cells c, .rmw .weak (.dealloc (rk k c % 2) 0 16) none o⟩) e) (hx : x.act = .dealloc) (h0 : ln t = 0) (hct : t.1.val = c) : ∃ n, o = .num n := by
  have hr : ∃ n, W.H.rv e = .num n := by
    refine (W.ha.wf.rv_wf e (by simp [Exec.Reads, acc?, D.ev, Op.reads])).number fun y l hrf => ?_
    obtain ⟨hw, -, hyl, hl⟩ := W.ha.wf.rf_wf _ _ _ hrf
    have hl' : l ∈ cells c := by simpa [Exec.In, Exec.fp, D.ev, Ev.fp] using hl
    obtain ⟨r, hr, q, hq, rfl⟩ := mem_cells.1 hl'
    by_cases hi : W.H.IsInit y
    · obtain ⟨a, h1, h2, h3, h4, h5⟩ := granted R hc (not_init_own D.ev) hl fun _ _ _ _ D' => by have := D.ev.symm.trans D'.ev; simp at this
      exact (W.ha.no_read_init hrf hi h1 h3 h2 h4 h5).elim
    obtain ⟨-, -, hC⟩ := cel_at R hi hyl
    rcases hC.kind with hu | ⟨t', i1, b0, o', D', h1, h2, h3⟩ | ⟨t', i1, x1, o', D', hx', h1, h2, h3⟩
    · obtain ⟨n, hn⟩ := (hC.data hu).2.1 hw
      rw [hn]; rfl
    · obtain rfl := grant_cells R hc D' h1 h2 h3
      simp only [Exec.wv, acc?, D'.ev]; rfl
    · obtain rfl := back_one R D' D (.inr ⟨hx', hx⟩) h2 h0 (h3.trans hct.symm) fun _ _ _ h => by
        have a1 : Loc.cell c 0 0 ∈ cells c := mem_cells.2 ⟨0, by decide, 0, by decide, rfl⟩
        rw [h] at a1; cases List.mem_singleton.1 a1
      exact (W.ha.rf_self hrf hi).elim
  simpa [Exec.rv, acc?, D.ev, Op.mapR, Op.rv?] using hr
end World

theorem held_cells {E : Type} {W : World k d E} {c : Nat} (R : W.Right) (hc : c < k.nctas) {r q : Nat} : Held W.H (.cell c r q) W.Done := by
  have at_ {e : E} (hi : ¬W.H.IsInit e) (hl : W.H.In e (.cell c r q)) : W.Cel c q e := (World.cel_at R hi hl).2.2
  have cs {a b : E} (ha : ¬W.H.IsInit a) (hb : ¬W.H.IsInit b) (hla : W.H.In a (.cell c r q)) (hlb : W.H.In b (.cell c r q)) (h : W.H.BaseCause a b) (hne : a ≠ b) := World.cel_cause R ha hb hla hlb h hne
  refine ⟨fun {a b} hne hw _ hi hi' hl hl' hu => .inr ?_, fun {e w} hread hi ho hl hw hl' => ?_, fun hfed {e} hi _ hl op hop => ?_, fun {a b} hco hadj hobj hwo hi hl hl' => ?_, fun _ _ _ _ _ _ => by rw [World.cell_space W]; exact nofun, fun _ _ {a} hw hi hl _ => ?_⟩
  · exact (World.cel_order R hc (at_ hi hl) (at_ hi' hl') hl hl' hw hne hu).imp (fun h => cs hi hi' hl hl' h hne) fun h => .inl (cs hi' hi hl' hl h hne.symm)
  · have hu : W.IsUnit e := by
      rcases (at_ hi hl).kind with hu | ⟨t, i, b0, o, D, -⟩ | ⟨t, i, x, o, D, -⟩
      · exact hu
      · simp [Exec.obj, acc?, D.ev, Op.mapR, Op.obj, Upd.obj] at ho
      · simp [Exec.obj, acc?, D.ev, Op.mapR, Op.obj, Upd.obj] at ho
    obtain ⟨a, hua, hwa, hla, hne, hba⟩ := World.cel_source R hc hi hu hl hread
    have hia : ¬W.H.IsInit a := by obtain ⟨_, _, h⟩ := hua; rintro ⟨_, _, h'⟩; rw [h] at h'; cases h'
    have hca := cs hia hi hla hl hba hne
    by_cases hiw : W.H.IsInit w
    · exact .inr (.inr ⟨a, hwa, hla, W.ha.wf.co_init _ _ hiw hwa ⟨_, hl', hla⟩ (by rintro rfl; exact hia hiw), hne, hca⟩)
    rcases (at_ hiw hl').kind with huw | ⟨t, i, b0, o, D, h1, h2, h3⟩ | ⟨t, i, x, o, D, hx, h1, h2, h3⟩
    · exact .inl (((at_ hiw hl').data huw).2.1 hw)
    · have hne' : w ≠ a := by rintro rfl; obtain ⟨_, _, h⟩ := hua; rw [D.ev] at h; cases h
      exact .inr (.inr ⟨a, hwa, hla, W.ha.co_of_cause hw hwa ⟨_, hl', hla⟩ hne' (cs hiw hia hl' hla (World.grant_lt R hc D h1 h2 h3 (at_ hia hla) hne'.symm) hne'), hne, hca⟩)
    · have hne' : e ≠ w := by rintro rfl; obtain ⟨_, _, h⟩ := hu; rw [D.ev] at h; cases h
      exact .inr (.inl (cs hi hiw hl hl' (World.free_gt R hc D hx h3 (at_ hi hl) hu hl) hne'))
  · rcases (at_ hi hl).kind with hu | ⟨t, i, b0, o, D, h1, h2, h3⟩ | ⟨t, i, x, o, D, hx, h1, h2, h3⟩
    · obtain ⟨ho, -, hd⟩ := ((at_ hi hl).data hu).1
      exact hd op hop fun hr => hfed.value W.ha hr ho
    · obtain rfl := World.grant_cells R hc D h1 h2 h3
      simp [acc?, D.ev, Op.mapR] at hop; subst hop; rfl
    · obtain ⟨n, rfl⟩ := World.free_cells R hc D hx h2 h3
      simp [acc?, D.ev, Op.mapR] at hop; subst hop; rfl
  · -- a unit writes: before it is the grant, or a unit's number
    obtain ⟨hwa, -, -⟩ := W.ha.wf.co_wf _ _ hco
    have hub : W.IsUnit b := by
      rcases (at_ hi hl').kind with hu | ⟨t, i, b0, o, D, -⟩ | ⟨t, i, x, o, D, -⟩
      · exact hu
      · exact (hwo.2 (by simp [Exec.Reads, acc?, D.ev, Op.reads])).elim
      · exact (hwo.2 (by simp [Exec.Reads, acc?, D.ev, Op.reads])).elim
    by_cases hia : W.H.IsInit a
    · obtain ⟨a0, h1, h2, h3, h4, h5⟩ := World.granted R hc hi hl' fun _ _ _ _ D => by obtain ⟨_, _, h⟩ := hub; rw [D.ev] at h; cases h
      exact hadj a0 (W.ha.wf.co_init _ _ hia h1 ⟨_, hl, h3⟩ (by rintro rfl; exact h2 hia)) (W.ha.co_of_cause h1 hwo.1 ⟨_, h3, hl'⟩ h4 h5)
    rcases (at_ hia hl).kind with hu | ⟨t, i, b0, o, D, h1, h2, h3⟩ | ⟨t, i, x, o, D, hx, h1, h2, h3⟩
    · obtain ⟨n, hn⟩ := ((at_ hia hl).data hu).2.1 hwa
      rw [hn] at hobj; cases hobj
    · obtain rfl := World.grant_cells R hc D h1 h2 h3
      simp [Exec.wv, acc?, D.ev, Op.mapR, Upd.eval, Val.obj] at hobj
    · have hne : b ≠ a := by rintro rfl; exact W.ha.wf.co_irrefl _ hco
      exact W.ha.co_cycle hco (W.ha.co_of_cause hwo.1 hwa ⟨_, hl', hl⟩ hne (cs hi hia hl' hl (World.free_gt R hc D hx h3 (at_ hi hl') hub hl') hne))
  · rcases (at_ hi hl).kind with hu | ⟨t, i, b0, o, D, h1, h2, h3⟩ | ⟨t, i, x, o, D, hx, h1, h2, h3⟩
    · obtain ⟨n, hn⟩ := ((at_ hi hl).data hu).2.1 hw
      rw [hn]; rfl
    · obtain rfl := World.grant_cells R hc D h1 h2 h3
      simp only [Exec.wv, acc?, D.ev]; rfl
    · obtain ⟨n, rfl⟩ := World.free_cells R hc D hx h2 h3
      simp only [Exec.wv, acc?, D.ev]; rfl
end Lachesis.GemmListener
