import Kernels.GemmListener.StagesEvs

/-! # A stage, filling after filling

Three facts say how the uses of a stage's byte follow one another: `refill`, a filling comes before the next one; `Fills.takes`, a filling comes before the products that read it; `Takes.fills`, a product's read comes before the next filling. They name the byte, the events and the fillings, not who loads nor what orders it.
-/

namespace Lachesis.GemmListener.Stg
open Front Exec Ans World

variable {k : KLaunch} {d : KDecoded} {E : Type} {W : World k d E} {t m : Thread k} {i i' j j' c o o' u v s g g' n p : Nat} {ds : List Nat} {x x' : Entry} {y y' : Ev Loc} {e e' i0 q G sg f : E}

/-- Event `e` writes byte `p` of block `c`'s shared array, in filling `g` of the stages. -/
inductive Fills (W : World k d E) (c p g : Nat) (e : E) : Prop
  | mk {t : Thread k} {i u : Nat} {x : Entry} {i0 : E} {ds : List Nat} {o o' : Nat} {b : Arr} {X Y Z : Nat} {a : Access Loc E .unit} (D : W.Do t i x 0 (.issue .bulkMb) i0) (hx : x.act = .load ds o o' b X Y Z) (hg : x.g k = g) (hu : ds[u]? = some (rk k c)) (hi : W.name i0 = .own t i 0 u)
      (hc : bl k t.1 (rk k c) = c) (he : W.H.ev e = .unit i0 a) (ho : Puts a.op) (hl : sm c p ∈ a.fp) (hf : ∀ l ∈ a.fp, l ∈ by_ c o 8192)

/-- Event `e` reads byte `p` of block `c`'s shared array for a product of filling `g`. -/
inductive Takes (W : World k d E) (c p g : Nat) (e : E) : Prop
  | mk {t : Thread k} {i h s a n : Nat} {x : Entry} {i0 : E} {b : Bool} {α : Nat} {β : Nat × Nat} {fp : Fp} {z : Val} (D : W.Do t i x 0 (.issue (.mma α β)) i0) (hx : x.act = .mma s a b n) (hg : x.g k = g) (hh : h < 2) (hc : bl k t.1 (lead (rk k t.1) + h) = c)
      (he : W.H.ev e = .unit i0 ⟨fp, .read .weak (.feed .src) z⟩) (hl : sm c p ∈ fp) (hf : ∀ l ∈ fp, l ∈ by_ c (rowsAt s) 16384 ∨ l ∈ by_ c (colsAt s) 8192)

/-- Where a product stands. -/
theorem mma_step (R : W.Right) {a : Nat} {b : Bool} (D : W.Do t i x j' y e) (hx : x.act = .mma s a b n) : wp t = 0 ∧ rk k t.1 % 2 = 0 ∧ ln t = el t ∧ ∃ v < W.sq (World.clu t), ∃ j < steps k, x.v = v + 1 ∧ x.j = j + 1 ∧ 868 < x.i ∧ x.i < 955 ∧ s = (v * steps k + j) % 8 := by
  have ⟨hw, hl⟩ : wp t < 8 ∧ ln t < 32 := ⟨W.set.wp_lt t, ln_lt t⟩
  have h := at_acts hw hl (R.mem D).1
  unfold At at h; rw [hx] at h
  obtain ⟨h2, h2', v, hv, j, hj, h⟩ := h
  obtain ⟨h3, h4, h5, h6, h7, h8⟩ := mma_at h hx
  exact ⟨h2, h2', (R.mem D).2 h7, v, hv, j, hj, h3, h4, h5, h6, h8⟩

/-! ## Events at a stage -/

theorem lc {a : Access Loc E .unit} {cc : AsyncOp} (hi : W.H.ev i0 = .own t (t, i) j (.issue cc)) (hcc : cc.asyncProxy = true) (he : W.H.ev e = .unit i0 a) (ho : a.op.obj = false) (hm : ∀ b, a.op.operand? ≠ some (.map b)) (hr : (a.op.reads || a.op.writes) = true) (hl : sm c p ∈ a.fp) (hf : ∀ l ∈ a.fp, ∃ p, l = sm c p) : Lc W c e := by
  have h1 : ∀ l ∈ a.fp, W.H.space l = .shared ∧ W.H.home l = c := fun l hl => by obtain ⟨p, rfl⟩ := hf l hl; exact W.sp_sm c p
  have h2 : W.H.proxy e = .async := proxy_async he ho (by simp [asyncOp, hi]) hcc (fun l hl => by rw [(h1 l hl).1]; decide) hm
  have h3 : ∀ l, W.H.In e l → W.H.space l = .shared ∧ W.H.home l = c := fun l hl => h1 l (by simpa [Exec.In, Exec.fp, he] using hl)
  refine ⟨h2, ctaOf_shared h2 h3 fun h => ?_, ?_, h3⟩
  · rw [show a.fp = [] by simpa [Exec.fp, he] using h] at hl; cases hl
  · simpa [Exec.IsMemOp, Exec.Reads, Exec.Writes, acc?, he] using hr

theorem Puts.ops {op : Op E .unit} (h : Puts op) : op.obj = false ∧ (∀ b, op.operand? ≠ some (.map b)) ∧ op.reads = false ∧ op.writes = true := by
  unfold Puts at h; split at h
  · exact ⟨rfl, nofun, rfl, rfl⟩
  · exact ⟨rfl, nofun, rfl, rfl⟩
  · cases h

theorem Fills.lc (h : Fills W c p g e) : Lc W c e := by
  obtain ⟨D, -, -, -, -, -, he, ho, hl, hf⟩ := h
  exact Stg.lc D.ev rfl he ho.ops.1 ho.ops.2.1 (by simp [ho.ops]) hl fun l h => (mem_by.1 (hf l h)).imp fun _ h => h.1
theorem Takes.lc (h : Takes W c p g e) : Lc W c e := by
  obtain ⟨D, -, -, -, -, he, hl, hf⟩ := h
  exact Stg.lc D.ev rfl he rfl (by simp [Op.operand?]) rfl hl fun l h => (hf l h).elim (fun h => (mem_by.1 h).imp fun _ h => h.1) fun h => (mem_by.1 h).imp fun _ h => h.1

/-- Between two such accesses base causality is enough. -/
theorem Lc.cause (h : Lc W c e) (h' : Lc W c e') (hne : e ≠ e') (hb : W.H.BaseCause e e') : W.H.Cause e e' :=
  .inl (hb.one_proxy hne (h.proxy.trans h'.proxy.symm) (.inr (h.cta.trans h'.cta.symm)))

/-! ## The warp that multiplies -/

theorem as_use (hw : wp m = 0) (hr : rk k m.1 % 2 = 0) (hv : v < W.sq (World.clu m)) (hj : j < steps k) (h : x ∈ use1 k v j) : x ∈ W.prog m := by
  unfold prog; rw [hw]; exact use_mem hr hv hj h

/-- Behind the wait of its step, and the fence, the warp that multiplies knows that the stage is full. -/
theorem waited_full (R : W.Right) (D : W.Do m i x j' y e) (hw : wp m = 0) (hr : rk k m.1 % 2 = 0) (hv : v < W.sq (World.clu m)) (hj : j < steps k) (hxv : x.v = v + 1) (hxj : x.j = j + 1) (hi : 867 < x.i) :
    ∃ i' x' q G, i' < i ∧ W.Do m i' x' 0 (.fence (.restricted (.sharedCluster false))) G ∧ Back W m (fullAt ((v * steps k + j) % 8)) q .relaxed G ∧ W.bars.wait (.full m.1 ((v * steps k + j) % 8)) ((v * steps k + j) / 8 + 1) q := by
  obtain ⟨i1, r1, h1, O1⟩ := R.past D (as_use hw hr hv hj (.tail _ (.head _))) nofun (.inr ⟨hxv.symm, .inr ⟨hxj.symm, hi⟩⟩)
  obtain ⟨G, DG⟩ := O1.fence rfl
  obtain ⟨i', r, h, O⟩ := R.past DG (as_use hw hr hv hj (.head _)) nofun (lt_line rfl rfl (show 866 < 867 by decide))
  obtain ⟨z, q, Dq⟩ := O.wait rfl
  exact ⟨i1, _, q, G, h1, DG, .fence Dq DG h, ⟨m.1.isLt, Nat.mod_lt _ (by decide)⟩, m, i', _, _, _, _, _, Dq, rfl, Nat.succ_ne_zero _, by simp only [Nat.add_sub_cancel]; omega, .inl ⟨hw, hr⟩⟩

/-- Before it copies, the loader has come back from its wait until the stage is free, and past the fence. -/
theorem waited_empty (R : W.Right) {b : Arr} {X Y Z : Nat} (D : W.Do t i x 0 (.issue .bulkMb) i0) (hx : x.act = .load ds o o' b X Y Z) :
    ∃ q G, Back W t (emptyAt (x.g k % 8)) q .relaxed G ∧ W.bars.wait (.empty t.1 (x.g k % 8)) (x.g k / 8) q ∧ W.H.BasePath G i0 := by
  obtain ⟨hw, -, v, hv, j, hj, hxv, hxj, hln, -, -⟩ := load_step R D hx
  have hG : x.g k = v * steps k + j := by unfold Entry.g; rw [hxv, hxj, Nat.add_sub_cancel, Nat.add_sub_cancel]
  have hin {x' : Entry} (h : x' ∈ fill1 k t.1 (ln t) (el t) (W.ans (World.clu t)) v j) : x' ∈ W.prog t := by unfold prog; rw [hw]; exact fill_mem hv hj h
  obtain ⟨n, r, hn, O⟩ := R.past D (hin (List.mem_append_left _ (List.mem_append_left _ (.tail _ (.head _))))) nofun (.inr ⟨hxv.symm, .inr ⟨hxj.symm, hln⟩⟩)
  obtain ⟨G, DG⟩ := O.fence rfl
  obtain ⟨n', r', hn', O'⟩ := R.past DG (hin (List.mem_append_left _ (List.mem_append_left _ (.head _)))) nofun (lt_line rfl rfl (Nat.lt_succ_self _))
  obtain ⟨z, q, Dq⟩ := O'.wait rfl
  rw [hG]
  exact ⟨q, G, .fence Dq DG hn', ⟨⟨t.1.isLt, Nat.mod_lt _ (by decide)⟩, t, n', _, _, _, _, _, Dq, rfl, hw, Nat.succ_ne_zero _, by rw [ite_eq_left (Nat.succ_ne_zero _)]; simp only [Nat.add_sub_cancel]; omega⟩, W.path DG.ev D.ev (.inl hn)⟩

/-- The line of a copy, by its part. -/
theorem load_line (R : W.Right) {b : Arr} {X Y Z : Nat} (D : W.Do t i x j y e) (hx : x.act = .load ds o o' b X Y Z) : x.i = if x.j ≤ 8 then (if Wd.part x.i = 0 then 456 else 462) else if Wd.part x.i = 0 then 502 else 508 := by
  have h := R.stand D
  unfold Stand at h; rw [hx] at h
  obtain ⟨-, -, -, -, -, ⟨h, -⟩ | ⟨h, -⟩⟩ := h <;> rw [h] <;> by_cases h8 : x.j ≤ 8 <;> simp [h8, Wd.part]

/-- A copy's thread and entry are known by its block, its filling and its part. -/
theorem same_copy (R : W.Right) {i1 : E} {ds' : List Nat} {o1 o1' : Nat} {b b' : Arr} {X Y Z X' Y' Z' : Nat} (D : W.Do t i x 0 y i0) (hx : x.act = .load ds o o' b X Y Z) (D' : W.Do m i' x' 0 y' i1) (hx' : x'.act = .load ds' o1 o1' b' X' Y' Z') (ht : t.1.val = m.1.val) (hg : x.g k = x'.g k) (hn : Wd.part x.i = Wd.part x'.i) :
    t = m ∧ i = i' ∧ x = x' := by
  obtain ⟨hw, hle, v, -, j, hj, hxv, hxj, -⟩ := load_step R D hx
  obtain ⟨hw', hle', v', -, j', hj', hxv', hxj', -⟩ := load_step R D' hx'
  obtain rfl : t = m := thread_ext ht (hw.trans hw'.symm) (by rw [hle, hle', el, el, hw, hw', ht])
  unfold Entry.g at hg
  rw [hxv, hxj, hxv', hxj'] at hg
  obtain ⟨rfl, rfl⟩ := step_inj hj hj' hg
  exact ⟨rfl, (R.once D D' ⟨by omega, by omega, by rw [load_line R D hx, load_line R D' hx', hn, hxj, hxj']⟩)⟩

/-- **What fills a stage is there when a wait for it in its block is over.** -/
theorem Fills.near (R : W.Right) (F : Fills W c p g e) {rd : Rd} {M : Nat} (hm : m.1.val = c) (B : Back W m (fullAt (g % 8)) q rd G) (hq : W.bars.wait (.full m.1 (g % 8)) M q) (hg : g / 8 < M) : W.H.BaseCause e G := by
  have hl := F.lc
  obtain @⟨t, i, u, x, i0, ds, o, o', b, X, Y, Z, a, D, hx, hG, hu, hi, hc, he, ho, -, -⟩ := F
  subst hm
  have hrt := W.set.rk_lt t.1
  obtain ⟨-, -, v, -, j, -, -, -, -, -, hP⟩ := load_step R D hx
  obtain ⟨t', i', u', x', i1, sg, z, ds', o1, b', X', Y', Z', D', ht', h0, h0', hG', hn, hx', hu', hi', he', hp⟩ := heard_full R B hq hg (piece_to hP hrt hu).2.1
  have et : t'.1.val = t.1.val := by
    rw [ht']
    conv_lhs => rw [← hc]
    rw [W.set.bl_bl t.1.isLt (W.set.rk_lt _) hrt, W.set.bl_rk t.1.isLt]
  obtain ⟨rfl, rfl, rfl⟩ := same_copy R D' hx' D hx et (hG'.trans hG.symm) hn
  obtain ⟨rfl, -⟩ := Act.load.inj (hx.symm.trans hx')
  obtain rfl := piece_one hP hu hu'
  cases World.name_inj (hi.trans hi'.symm)
  have h1 : W.H.CompletedBy e sg := ⟨by simpa [Exec.obj, acc?, he] using ho.ops.1, .inl ⟨⟨i0, by simp [issueOf, he], by simp [issueOf, he']⟩, by simp [Exec.obj, acc?, he', Access.signal, Op.obj, Upd.obj]⟩⟩
  exact h1.reach.trans (hp e hl)

/-! ## The three facts -/

/-- An access has one issue, so one entry. -/
theorem one_entry {a a' : Access Loc E .unit} {i1 : E} (D : W.Do t i x j y i0) (D' : W.Do m i' x' j' y' i1) (h : W.H.ev e = .unit i0 a) (h' : W.H.ev e = .unit i1 a') : x = x' := by
  obtain ⟨rfl, -⟩ := Event.unit.inj (h.symm.trans h')
  obtain ⟨rfl, h, -⟩ := Event.own.inj (D.ev.symm.trans D'.ev)
  exact do_eq D D' (congrArg Prod.snd h)

/-- **The last filling of a stage lands before its next**: the listener of its block has waited for it and told the loader. -/
theorem refill (R : W.Right) (F : Fills W c p g e) (F' : Fills W c p g' e') (hg : g < g') (hs : g % 8 = g' % 8) : W.H.Cause e e' := by
  have hc := F.lc; have hc' := F'.lc
  obtain @⟨t, _, _, _, _, _, _, _, _, _, _, _, _, D, hx, rfl, hu, -, hb, he, ho, -, -⟩ := id F'
  obtain ⟨-, -, _, -, _, -, -, -, -, -, hP⟩ := load_step R D hx
  obtain ⟨hr, -, hr'⟩ := piece_to hP (W.set.rk_lt _) hu
  obtain ⟨q, G, B, hq, hp⟩ := waited_empty R D hx
  rw [← hs] at B hq
  obtain ⟨m, q', hm, B', hq', h⟩ := heard_landed R B hq (by omega) ⟨hr, hr'⟩
  rw [hb] at hm
  refine hc.cause hc' ?_ ((((F.near R hm B' hq' (Nat.lt_succ_self _)).trans (h e (by rwa [hm]))).path hp).path (IssueEdge.base ⟨by simpa [Exec.obj, acc?, he] using ho.ops.1, by simp [issueOf, he]⟩))
  rintro rfl
  obtain ⟨D1, -, rfl, -, -, -, h1, -⟩ := F
  exact absurd (one_entry D1 D h1 he ▸ hg) (lt_irrefl _)

/-- **A product's read comes before the next filling.** -/
theorem Takes.fills (R : W.Right) (T : Takes W c p g e) (F' : Fills W c p g' e') (hg : g < g') (hs : g % 8 = g' % 8) : W.H.Cause e e' := by
  have hc := T.lc; have hc' := F'.lc
  obtain @⟨t', _, _, _, _, _, _, _, _, _, _, _, _, D, hx, rfl, hu, -, hb, he, ho, -, -⟩ := id F'
  have hrc := W.set.rk_lt c
  obtain ⟨q, G, B, hq, hp⟩ := waited_empty R D hx
  rw [← hs] at B hq
  obtain ⟨m, im, xm, ic, sg, z, Dm, hwm, hlm, hm, ⟨⟨h1, h2⟩, h3, h4⟩, hgm, him, hsg, hpa⟩ := heard_used R B hq (by omega) (lead_lt W.set c)
  have hn : bl k c 0 = World.clu t' := by rw [← hb]; exact W.set.bl_bl t'.1.isLt hrc (by decide)
  obtain @⟨t, it, h, _, _, _, xt, _, _, α, β, _, _, Dt, hxt, hgt, hh, hct, het, -, -⟩ := T
  obtain ⟨hwt, hrt, hlt, v, hv, j, hj, hxv, hxj, -, hi, -⟩ := mma_step R Dt hxt
  have h5 := W.set.rk_lt t.1
  have ht : t.1.val = m.1.val := by
    rw [hm, ← W.set.bl_bl t'.1.isLt hrc (lead_lt W.set c).1, hb, ← hct, W.set.rk_bl t.1.isLt (by unfold lead; omega), W.set.bl_bl t.1.isLt (by unfold lead; omega) (by unfold lead; omega), show lead (lead (rk k t.1) + h) = rk k t.1 by unfold lead; omega, W.set.bl_rk t.1.isLt]
  obtain rfl : t = m := thread_ext ht (hwt.trans hwm.symm) (by rw [hlt, hlm, el, el, hwt, hwm, ht])
  have hgg : v * steps k + j = (xm.v - 1) * steps k + (xm.j - 1) := by unfold Entry.g at hgt hgm; rw [hxv, hxj, Nat.add_sub_cancel, Nat.add_sub_cancel] at hgt; omega
  obtain ⟨e1, e2⟩ := step_inj hj (by omega) hgg
  have hlt := (R.order Dt Dm).2 (.inr ⟨by omega, .inr ⟨by omega, by omega⟩⟩)
  have hb : W.H.BaseCause e sg := CompletedBy.reach (commit_reports (c := .mma α β) ⟨by simp [issueOf, het], by simp [asyncOp, Dt.ev]⟩ (by simp [Exec.obj, acc?, het, Op.obj]) rfl (W.po Dt.ev Dm.ev (.inl hlt)) (by simp [asyncOp, Dm.ev]) hsg)
  refine hc.cause hc' ?_ (((hb.trans (hpa c e hn hc)).path hp).path (IssueEdge.base ⟨by simpa [Exec.obj, acc?, he] using ho.ops.1, by simp [issueOf, he]⟩))
  rintro rfl
  exact absurd (one_entry Dt D het he ▸ hgt ▸ hg) (lt_irrefl _)

/-- The wait of a product's step: behind it stand its fence and that of Tensor Memory's instructions, then the product. -/
theorem Takes.waited (R : W.Right) (T : Takes W c p g e) : ∃ (m : Thread k) (q G : E), m.1.val = bl k c (lead (rk k c)) ∧ Of (g % 8) p ∧ Back W m (fullAt (g % 8)) q .relaxed G ∧ W.bars.wait (.full m.1 (g % 8)) (g / 8 + 1) q ∧ W.H.BasePath G e := by
  obtain @⟨t, _, h, _, _, _, x, _, _, _, _, _, _, D, hx, rfl, hh, hct, he, hl, hf⟩ := T
  obtain ⟨hw, hr, -, v, hv, j, hj, hxv, hxj, hi, -, rfl⟩ := mma_step R D hx
  have h4 := W.set.rk_lt t.1
  have hG : x.g k = v * steps k + j := by unfold Entry.g; rw [hxv, hxj, Nat.add_sub_cancel, Nat.add_sub_cancel]
  obtain ⟨iF, rF, hiF, OF⟩ := R.past D (as_use hw hr hv hj (.tail _ (.tail _ (.head _)))) nofun (.inr ⟨hxv.symm, .inr ⟨hxj.symm, hi⟩⟩)
  obtain ⟨F, DF⟩ := OF.fence rfl
  obtain ⟨iG, xG, q, G, hiG, DG, B, hq⟩ := waited_full R DF hw hr hv hj rfl rfl (by simp)
  rw [← hG] at B hq hf
  refine ⟨t, q, G, ?_, (hf _ hl).imp (fun h => (sm_mem.1 h).2) fun h => (sm_mem.1 h).2, B, hq, ?_⟩
  · rw [← hct, W.set.rk_bl t.1.isLt (by unfold lead; omega), W.set.bl_bl t.1.isLt (by unfold lead; omega) (by unfold lead; omega), show lead (lead (rk k t.1) + h) = rk k t.1 by unfold lead; omega, W.set.bl_rk t.1.isLt]
  · have h1 : W.H.CausalPo G F := .of (W.po DG.ev DF.ev (.inl hiG)) (.inr (.inr (.inl (by simp [tcAfterFence, DF.ev])))) (allocator_fence DG.ev)
    have h2 : W.H.CausalPo F _ := .of (W.po DF.ev D.ev (.inl hiF)) (.inl (by rw [tc_own DF.ev, tc_own D.ev]; rfl)) (allocator_fence DF.ev)
    exact (h1.base.trans h2.base).trans (IssueEdge.base ⟨by simp [Exec.obj, acc?, he, Op.obj], by simp [issueOf, he]⟩)

/-- **A filling comes before each product that reads it**, or a later one of the stage: in a pair's second block by way of its listener. -/
theorem Fills.takes (R : W.Right) (hcl : c < k.nctas) (F : Fills W c p g e) (T : Takes W c p g' e') (hg : g ≤ g') (hs : g % 8 = g' % 8) : W.H.Cause e e' := by
  obtain ⟨m, q, G, hm, -, B, hq, hp⟩ := T.waited R
  rw [← hs] at B hq
  have hrc := W.set.rk_lt c
  have hkm : rk k m.1 = lead (rk k c) := by rw [hm, W.set.rk_bl hcl (lead_lt W.set c).1]
  have hG : W.H.BaseCause e G := by
    by_cases hr : rk k c % 2 = 0
    · exact F.near R (by rw [hm, show lead (rk k c) = rk k c by unfold lead; omega, W.set.bl_rk hcl]) B hq (by omega)
    · obtain ⟨u, q', hu, B', hq', h⟩ := heard_mate R B hq (by omega) (by rw [hkm]; exact (lead_lt W.set c).2)
      have hu : u.1.val = c := by rw [hu, hkm, hm, W.set.bl_bl hcl (lead_lt W.set c).1 (by unfold lead; omega), show lead (rk k c) + 1 = rk k c by unfold lead; omega, W.set.bl_rk hcl]
      exact (F.near R hu B' hq' (Nat.lt_succ_self _)).trans (h e (by rw [hu]; exact F.lc))
  refine F.lc.cause T.lc ?_ (hG.path hp)
  rintro rfl
  obtain ⟨-, -, -, -, -, -, h, ho, -⟩ := F
  obtain ⟨-, -, -, -, -, h', -⟩ := T
  cases h.symm.trans h'; exact ho

end Lachesis.GemmListener.Stg
