import Kernels.Gemm.StagesEvs

/-! # A stage, filling after filling

Three facts say how the uses of a stage's byte follow one another: `refill`, a filling comes before the next one; `Fills.takes`, a filling comes before the products that read it; `Takes.fills`, a product's read comes before the next filling. They name the byte, the events and the fillings, not who loads nor what orders it.
-/

namespace Lachesis.Gemm.Stg
open Front Exec Ans World

variable {k : KLaunch} {d : KDecoded} {E : Type} {W : World k d E} {t m : Thread k} {i i' j j' c o o' u v s g g' n p : Nat} {ds : List Nat} {x x' : Entry} {y y' : Ev Loc} {e e' i0 q sg f : E}

/-- Event `e` writes byte `p` of block `c`'s shared array, in filling `g` of the stages. -/
inductive Fills (W : World k d E) (c p g : Nat) (e : E) : Prop
  | mk {t : Thread k} {i u : Nat} {x : Entry} {i0 : E} {ds : List Nat} {o o' : Nat} {b : Arr} {X Y Z : Nat} {a : Access Loc E .unit} (D : W.Do t i x 0 (.issue .bulkMb) i0) (hx : x.act = .load ds o o' b X Y Z) (hg : x.g k = g) (hu : ds[u]? = some (rk k c)) (hi : W.name i0 = .own t i 0 u)
      (hc : bl k t.1 (rk k c) = c) (he : W.H.ev e = .unit i0 a) (ho : Puts a.op) (hl : sm c p ∈ a.fp) (hf : ∀ l ∈ a.fp, l ∈ by_ c o 8192)

/-- Event `e` reads byte `p` of block `c`'s shared array for a product of filling `g`. -/
inductive Takes (W : World k d E) (c p g : Nat) (e : E) : Prop
  | mk {t : Thread k} {i h s a n : Nat} {x : Entry} {i0 : E} {b : Bool} {α : Nat} {β : Nat × Nat} {fp : Fp} {z : Val} (D : W.Do t i x 0 (.issue (.mma α β)) i0) (hx : x.act = .mma s a b n) (hg : x.g k = g) (hh : h < 2) (hc : bl k t.1 (lead (rk k t.1) + h) = c)
      (he : W.H.ev e = .unit i0 ⟨fp, .read .weak (.feed .src) z⟩) (hl : sm c p ∈ fp) (hf : ∀ l ∈ fp, l ∈ by_ c (rowsAt s) 16384 ∨ l ∈ by_ c (colsAt s) 8192)

/-- Where a product stands. -/
theorem mma_step (R : W.Right) {a : Nat} {b : Bool} (D : W.Do t i x j' y e) (hx : x.act = .mma s a b n) : wp t = 0 ∧ rk k t.1 % 2 = 0 ∧ ln t = el t ∧ ∃ v < W.sq (World.clu t), ∃ j < steps k, x.v = v + 1 ∧ x.j = j + 1 ∧ 910 < x.i ∧ x.i < 995 ∧ s = (v * steps k + j) % 8 := by
  have ⟨hw, hl⟩ : wp t < 8 ∧ ln t < 32 := ⟨W.set.wp_lt t, ln_lt t⟩
  have h := at_acts hw hl (R.mem D).1
  unfold At at h; rw [hx] at h
  obtain ⟨h2, h2', v, hv, j, hj, h⟩ := h
  obtain ⟨h3, h4, h5, h6, h7, h8⟩ := mma_at h hx
  exact ⟨h2, h2', (R.mem D).2 h7, v, hv, j, hj, h3, h4, h5, h6, h8⟩

/-! ## Events at a stage -/

/-- A unit's access to bytes of one block's shared memory. -/
structure Lc (W : World k d E) (c : Nat) (e : E) : Prop where
  proxy : W.H.proxy e = .async
  cta : W.H.ctaOf e = c
  mem : W.H.IsMemOp e
  home : ∀ l, W.H.In e l → W.H.space l = .shared ∧ W.H.home l = c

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

theorem as_use (hw : wp m = 0) (hr : rk k m.1 % 2 = 0) (hv : v < W.sq (World.clu m)) (hj : j < steps k) (h : x ∈ use1 k m.1 v j) : x ∈ W.prog m := by
  unfold prog; rw [hw]; exact use_mem hr hv hj h

/-- Behind the wait of its step a thread knows that the stage is full. -/
theorem waited_full (R : W.Right) (D : W.Do m i x j' y e) (hw : wp m = 0) (hr : rk k m.1 % 2 = 0) (hv : v < W.sq (World.clu m)) (hj : j < steps k) (hxv : x.v = v + 1) (hxj : x.j = j + 1) (hi : 909 < x.i) :
    ∃ i' x' z q, i' < i ∧ x'.v = v + 1 ∧ x'.j = j + 1 ∧ x'.i = 909 ∧ W.Do m i' x' 1 (.acc ⟨mb m.1 (fullAt ((v * steps k + j) % 8)), .read (.strong .acquire .cta) (.wait (.parity (odd ((v * steps k + j) / 8 + 1)))) z⟩) q ∧ W.bars.wait (.full m.1 ((v * steps k + j) % 8)) ((v * steps k + j) / 8 + 1) q := by
  obtain ⟨i', r, h, O⟩ := R.past D (as_use hw hr hv hj (.head _)) nofun (.inr ⟨hxv.symm, .inr ⟨hxj.symm, hi⟩⟩)
  obtain ⟨z, q, Dq⟩ := O.wait rfl
  exact ⟨i', _, z, q, h, rfl, rfl, rfl, Dq, ⟨m.1.isLt, hr, Nat.mod_lt _ (by decide)⟩, m, i', _, _, _, _, _, Dq, rfl, Nat.succ_ne_zero _, by simp only [Nat.add_sub_cancel]; omega, hw⟩

/-- The line of a copy, by its part. -/
theorem load_line (R : W.Right) {b : Arr} {X Y Z : Nat} (D : W.Do t i x j y e) (hx : x.act = .load ds o o' b X Y Z) : x.i = if x.j ≤ 8 then (if Wd.part x.i = 0 then 479 else if Wd.part x.i = 1 then 484 else 492) else if Wd.part x.i = 0 then 536 else if Wd.part x.i = 1 then 541 else 547 := by
  have h := R.stand D
  unfold Stand at h; rw [hx] at h
  obtain ⟨-, -, -, -, -, ⟨h, -⟩ | ⟨-, h, -⟩ | ⟨h, -⟩⟩ := h <;> rw [h] <;> by_cases h8 : x.j ≤ 8 <;> simp [h8, Wd.part]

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

/-- **What fills a stage is there when the wait for it is over.** -/
theorem Fills.full (R : W.Right) (F : Fills W c p g e) {M : Nat} {cd : Cond} {z' : Val} (hm : m.1.val = bl k c (lead (rk k c))) (Dq : W.Do m i' x' j' (.acc ⟨mb m.1 (fullAt (g % 8)), .read (.strong .acquire .cta) (.wait cd) z'⟩) q) (hq : W.bars.wait (.full m.1 (g % 8)) M q) (hg : g / 8 < M) : W.H.BaseCause e q := by
  obtain @⟨t, i, u, x, i0, ds, o, o', b, X, Y, Z, a, D, hx, hG, hu, hi, hc, he, ho, hl, hf⟩ := F
  have hrc := W.set.rk_lt c
  have hrt := W.set.rk_lt t.1
  have hL := (lead_lt W.set c).1
  have hcl : c < k.nctas := by rw [← hc]; exact W.set.bl_lt t.1.isLt hrc
  have hkm : rk k m.1 = lead (rk k c) := by rw [hm, W.set.rk_bl hcl hL]
  obtain ⟨-, -, v, -, j, -, -, -, -, -, hP⟩ := load_step R D hx
  obtain ⟨-, hs, -, -⟩ := piece_to hP hrt hu
  obtain ⟨t', i', u', rt', x', i1, sg, z, ds', o', b', X', Y', Z', D', ht', h0, h0', hG', hn, hx', hu', hi', hb, he', hp⟩ := heard_full R Dq hq hg (by rw [hkm]; exact hs)
  have et : t'.1.val = t.1.val := by
    rw [ht', hm, W.set.bl_bl hcl hL hrt]
    conv_lhs => rw [← hc]
    rw [W.set.bl_bl t.1.isLt hrc hrt, W.set.bl_rk t.1.isLt]
  obtain ⟨rfl, rfl, rfl⟩ := same_copy R D' hx' D hx et (hG'.trans hG.symm) hn
  obtain ⟨rfl, -⟩ := Act.load.inj (hx.symm.trans hx')
  have hrt' := (piece_to hP hrt hu').1
  have : lead rt' = lead (rk k c) := by rw [← hkm, ← hb, W.set.rk_bl t'.1.isLt (by unfold lead; omega)]
  obtain ⟨rfl, -⟩ := piece_one hP hrt hu hu' this.symm
  cases World.name_inj (hi.trans hi'.symm)
  have h1 : W.H.CompletedBy e sg := ⟨by simpa [Exec.obj, acc?, he] using ho.ops.1, .inl ⟨⟨i0, by simp [issueOf, he], by simp [issueOf, he']⟩, by simp [Exec.obj, acc?, he', Access.signal, Op.obj, Upd.obj]⟩⟩
  exact h1.reach.path hp

/-- **A stage is filled again only when the products are done with it**: the commit behind the products of filling `g` is before every copy of a later filling, and whatever is there of the block's own shared memory when that step begins goes on to the copy. -/
theorem turn (R : W.Right) {b : Arr} {X Y Z : Nat} (D : W.Do t i x 0 (.issue .bulkMb) i0) (hx : x.act = .load ds o o' b X Y Z) (hu : ds[u]? = some (rk k c)) (hc : bl k t.1 (rk k c) = c) (hg : g < x.g k) (hs : g % 8 = x.g k % 8) :
    ∃ (m : Thread k) (im : Nat) (xm : Entry) (ic sg : E) (z : Val), W.Do m im xm 0 (.issue .commit) ic ∧ wp m = 0 ∧ ln m = el m ∧ m.1.val = bl k c (lead (rk k c)) ∧ 0 < xm.v ∧ 0 < xm.j ∧ xm.j ≤ steps k ∧ xm.g k = g ∧ xm.i = 1006 ∧
      W.H.ev sg = .unit ic (.signal (mb t.1 (emptyAt (g % 8))) (.mb 1 0) z) ∧ W.H.BasePath sg i0 ∧
      ∃ (iq : Nat) (xq : Entry) (cd : Cond) (z' : Val) (q : E), W.Do m iq xq 1 (.acc ⟨mb m.1 (fullAt (g % 8)), .read (.strong .acquire .cta) (.wait cd) z'⟩) q ∧ W.bars.wait (.full m.1 (g % 8)) (g / 8 + 1) q ∧ ∀ e, Lc W c e → W.H.Along e q i0 := by
  have hrc := W.set.rk_lt c
  have hrt := W.set.rk_lt t.1
  have hL := lead_lt W.set c
  have hcl : c < k.nctas := by rw [← hc]; exact W.set.bl_lt t.1.isLt hrc
  obtain ⟨hw, hle, v, hv, j, hj, hxv, hxj, hln, rfl, hP⟩ := load_step R D hx
  obtain ⟨-, -, hodd, heven⟩ := piece_to hP hrt hu
  have hG : x.g k = v * steps k + j := by unfold Entry.g; rw [hxv, hxj, Nat.add_sub_cancel, Nat.add_sub_cancel]
  rw [hG] at hg hs
  -- the loader's own wait
  obtain ⟨ie, re, hie, Oe⟩ := R.past D (x' := ⟨v + 1, j + 1, (if j < 8 then 448 else 504) + 5, m0 2 + v * (steps k + 1) + j, .wait (emptyAt ((v * steps k + j) % 8)) (odd ((v * steps k + j) / 8)) .acquire .cluster, false⟩)
    (by unfold prog; rw [hw]; exact fill_mem hv hj (.head _)) nofun (.inr ⟨hxv.symm, .inr ⟨hxj.symm, hln⟩⟩)
  obtain ⟨ze, qe, De⟩ := Oe.wait rfl
  have hqe : W.bars.wait (.empty t.1 ((v * steps k + j) % 8)) ((v * steps k + j) / 8) qe := ⟨⟨t.1.isLt, Nat.mod_lt _ (by decide)⟩, t, ie, _, _, _, _, _, De, rfl, hw, Nat.succ_ne_zero _, by rw [ite_eq_left rfl]; simp only [Nat.add_sub_cancel]; omega⟩
  rw [← hs] at De hqe
  obtain ⟨m, im, xm, ic, sg, z, Dm, hwm, hlm, hm, ⟨⟨h1, h2⟩, h3, h4⟩, hgm, him, hsg, hob, hpa⟩ := heard_empty R De hqe (by omega) hL fun h => by
    by_cases h' : rk k c % 2 = 0
    · have := heven h'; omega
    · exact hodd (by omega)
  have hpe : W.H.BasePath qe i0 := W.path De.ev D.ev (.inl hie)
  have hbm : bl k t.1 (lead (rk k c)) = bl k c (lead (rk k c)) := by rw [← W.set.bl_bl t.1.isLt hrc hL.1, hc]
  have hkm : rk k m.1 = lead (rk k c) := by rw [hm, W.set.rk_bl t.1.isLt hL.1]
  have hcm : World.clu t = World.clu m := by unfold World.clu; rw [hm, W.set.bl_bl t.1.isLt hL.1 (by decide)]
  refine ⟨m, im, xm, ic, sg, z, Dm, hwm, hlm, hm.trans hbm, h1, h3, h4, hgm, him, hsg, hpa.trans hpe, ?_⟩
  -- its step's wait and fences
  have hgm' : (xm.v - 1) * steps k + (xm.j - 1) = g := hgm
  have hvm : xm.v - 1 < W.sq (World.clu m) := by omega
  have hjm : xm.j - 1 < steps k := by omega
  have hin {x'} := as_use (x := x') hwm (by rw [hkm]; exact hL.2) hvm hjm
  obtain ⟨iF, rF, hiF, OF⟩ := R.past Dm (hin (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) nofun (.inr ⟨by dsimp only; omega, .inr ⟨by dsimp only; omega, by rw [him]; simp⟩⟩)
  obtain ⟨F, DF⟩ := OF.fence rfl
  obtain ⟨iG, rG, hiG, OG⟩ := R.past Dm (hin (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) nofun (.inr ⟨by dsimp only; omega, .inr ⟨by dsimp only; omega, by rw [him]; simp⟩⟩)
  obtain ⟨G, DG⟩ := OG.fence rfl
  obtain ⟨iq, xq, zq, q, hiq, e1, e2, e3, Dq, hq⟩ := waited_full R DF hwm (by rw [hkm]; exact hL.2) hvm hjm rfl rfl (by simp)
  have hqG : iq < iG := (R.order Dq DG).2 (.inr ⟨e1, .inr ⟨e2, by rw [e3]; simp⟩⟩)
  rw [hgm'] at Dq hq
  refine ⟨iq, xq, _, zq, q, Dq, hq, fun e h => ?_⟩
  have sync {f : E} {i' : Nat} {x' : Entry} {fc : Fence} (Df : W.Do m i' x' 0 (.fence fc) f) (hi : i' < im) (hf : fc = .thread .release .cta ∧ t.1.val = m.1.val ∨ fc = .restricted (.sharedCta false)) : W.H.Sync f qe := by
    refine ⟨.inr ⟨sg, qe, ⟨?_, .inr ⟨by simp [Exec.strong, scope?, acc?, hsg, Access.signal, Op.scope?], .inr ⟨by simp [Exec.Writes, acc?, Df.ev], ic, by simp [issueOf, hsg], by simp [asyncOp, Dm.ev], W.po Df.ev Dm.ev (.inl hi)⟩⟩⟩, hob,
      ⟨heads_own De.ev rfl fun _ => rfl, by simp [Exec.acq, acc?, De.ev, Op.mapR, Op.acq], .inl rfl⟩⟩, ⟨.inr ⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
    · rcases hf with ⟨rfl, -⟩ | rfl <;> simp [Exec.rel, Df.ev]
    · rcases hf with ⟨rfl, h⟩ | rfl
      · simp [ScopeIncludes, scope?, Df.ev, W.cta_own Df.ev, W.cta_own De.ev, h]
      · simp [ScopeIncludes, scope?, Df.ev, W.clu_own Df.ev, W.clu_own De.ev, hcm]
    · simp [ScopeIncludes, scope?, acc?, De.ev, Op.mapR, Op.scope?, W.clu_own Df.ev, W.clu_own De.ev, hcm]
    · rw [proxy_own Df.ev, proxy_own De.ev]
    · intro h; simp [IsMemOp, Exec.Reads, Exec.Writes, acc?, Df.ev] at h
    · rintro rfl; have := Df.ev.symm.trans De.ev; cases this
  by_cases h' : rk k c % 2 = 0
  · -- the block is the multiplying warp's own, the loader is another's: the restricted fence
    have hmc : m.1.val = c := by rw [hm, hbm, show lead (rk k c) = rk k c by unfold lead; omega]; exact W.set.bl_rk hcl
    refine ((W.path Dq.ev DG.ev (.inl hqG)).along e).trans (.trans (.single (.inr (.inl ⟨sync DG hiG (.inr rfl), ?_, restricts_all (not_restrictedFence_acc De.ev) e⟩))) (hpe.along e))
    simp only [Restricts, DG.ev, W.cta_own DG.ev, hmc]
    exact ⟨h.mem, h.home⟩
  · -- the loader is in the block of the multiplying warp: the thread's fence
    have htm : t.1.val = m.1.val := by rw [hm, ← hodd (by omega)]; exact (W.set.bl_rk t.1.isLt).symm
    exact BasePath.along ((W.path Dq.ev DF.ev (.inl hiq)).trans (((sync DF hiF (.inl ⟨rfl, htm⟩)).base (by rintro ⟨_, _, _, _, h⟩; rw [DF.ev] at h; cases h) (not_restrictedFence_acc De.ev)).trans hpe)) e

/-! ## The three facts -/

/-- An access has one issue, so one entry. -/
theorem one_entry {a a' : Access Loc E .unit} {i1 : E} (D : W.Do t i x j y i0) (D' : W.Do m i' x' j' y' i1) (h : W.H.ev e = .unit i0 a) (h' : W.H.ev e = .unit i1 a') : x = x' := by
  obtain ⟨rfl, -⟩ := Event.unit.inj (h.symm.trans h')
  obtain ⟨rfl, h, -⟩ := Event.own.inj (D.ev.symm.trans D'.ev)
  exact do_eq D D' (congrArg Prod.snd h)

/-- **The last filling of a stage lands before its next.** -/
theorem refill (R : W.Right) (F : Fills W c p g e) (F' : Fills W c p g' e') (hg : g < g') (hs : g % 8 = g' % 8) : W.H.Cause e e' := by
  have hc := F.lc; have hc' := F'.lc
  obtain ⟨D, hx, rfl, hu, -, hb, he, ho, -, -⟩ := id F'
  obtain ⟨m, -, -, -, -, -, -, -, -, hm, -, -, -, -, -, -, -, iq, xq, cd, z, q, Dq, hq, h⟩ := turn R D hx hu hb hg hs
  refine hc.cause hc' ?_ (((F.full R hm Dq hq (Nat.lt_succ_self _)).trans (h e hc)).path (IssueEdge.base ⟨by simpa [Exec.obj, acc?, he] using ho.ops.1, by simp [issueOf, he]⟩))
  rintro rfl
  obtain ⟨D1, -, rfl, -, -, -, h1, -⟩ := F
  exact absurd (one_entry D1 D h1 he ▸ hg) (lt_irrefl _)

/-- **A product's read comes before the next filling.** -/
theorem Takes.fills (R : W.Right) (T : Takes W c p g e) (F' : Fills W c p g' e') (hg : g < g') (hs : g % 8 = g' % 8) : W.H.Cause e e' := by
  have hc := T.lc; have hc' := F'.lc
  obtain ⟨D, hx, rfl, hu, -, hb, he, ho, -, -⟩ := id F'
  obtain ⟨m, im, xm, ic, sg, z, Dm, hwm, hlm, hm, h1, h2, h3, hgm, him, hsg, hpa, -⟩ := turn R D hx hu hb hg hs
  obtain @⟨t, it, h, _, _, _, xt, _, _, α, β, _, _, Dt, hxt, hgt, hh, hct, het, -, -⟩ := T
  obtain ⟨hwt, hrt, hlt, v, hv, j, hj, hxv, hxj, -, hi, -⟩ := mma_step R Dt hxt
  have hL : lead (rk k t.1) = rk k t.1 := by unfold lead; omega
  have h4 := W.set.rk_lt t.1
  have ht : t.1.val = m.1.val := by
    rw [hm, ← hct, W.set.rk_bl t.1.isLt (by omega), W.set.bl_bl t.1.isLt (by omega) (by unfold lead; omega), show lead (lead (rk k t.1) + h) = rk k t.1 by unfold lead; omega, W.set.bl_rk t.1.isLt]
  obtain rfl : t = m := thread_ext ht (hwt.trans hwm.symm) (by rw [hlt, hlm, el, el, hwt, hwm, ht])
  have hgg : v * steps k + j = (xm.v - 1) * steps k + (xm.j - 1) := by unfold Entry.g at hgt hgm; rw [hxv, hxj, Nat.add_sub_cancel, Nat.add_sub_cancel] at hgt; omega
  obtain ⟨e1, e2⟩ := step_inj hj (by omega) hgg
  have hlt := (R.order Dt Dm).2 (.inr ⟨by omega, .inr ⟨by omega, by omega⟩⟩)
  have hb : W.H.BaseCause e sg := CompletedBy.reach (commit_reports (c := .mma α β) ⟨by simp [issueOf, het], by simp [asyncOp, Dt.ev]⟩ (by simp [Exec.obj, acc?, het, Op.obj]) rfl (W.po Dt.ev Dm.ev (.inl hlt)) (by simp [asyncOp, Dm.ev]) hsg)
  refine hc.cause hc' ?_ ((hb.path hpa).path (IssueEdge.base ⟨by simpa [Exec.obj, acc?, he] using ho.ops.1, by simp [issueOf, he]⟩))
  rintro rfl
  exact absurd (one_entry Dt D het he ▸ hgt ▸ hg) (lt_irrefl _)

/-- The wait of a product's step: behind it stands the fence of Tensor Memory's instructions, then the product. -/
theorem Takes.waited (R : W.Right) (T : Takes W c p g e) : ∃ (m : Thread k) (iq : Nat) (xq : Entry) (cd : Cond) (z' : Val) (q : E), m.1.val = bl k c (lead (rk k c)) ∧ Of (g % 8) p ∧
    W.Do m iq xq 1 (.acc ⟨mb m.1 (fullAt (g % 8)), .read (.strong .acquire .cta) (.wait cd) z'⟩) q ∧ W.bars.wait (.full m.1 (g % 8)) (g / 8 + 1) q ∧ W.H.BasePath q e := by
  obtain @⟨t, _, h, _, _, _, x, _, _, _, _, _, _, D, hx, rfl, hh, hct, he, hl, hf⟩ := T
  obtain ⟨hw, hr, -, v, hv, j, hj, hxv, hxj, hi, -, rfl⟩ := mma_step R D hx
  have h4 := W.set.rk_lt t.1
  have hG : x.g k = v * steps k + j := by unfold Entry.g; rw [hxv, hxj, Nat.add_sub_cancel, Nat.add_sub_cancel]
  obtain ⟨iF, rF, hiF, OF⟩ := R.past D (as_use hw hr hv hj (.tail _ (.head _))) nofun (.inr ⟨hxv.symm, .inr ⟨hxj.symm, hi⟩⟩)
  obtain ⟨F, DF⟩ := OF.fence rfl
  obtain ⟨iq, xq, zq, q, hiq, -, -, -, Dq, hq⟩ := waited_full R DF hw hr hv hj rfl rfl (by simp)
  rw [← hG] at Dq hq hf
  refine ⟨t, iq, xq, _, zq, q, ?_, (hf _ hl).imp (fun h => (sm_mem.1 h).2) fun h => (sm_mem.1 h).2, Dq, hq, ?_⟩
  · have hL : lead (rk k t.1) = rk k t.1 := by unfold lead; omega
    rw [← hct, W.set.rk_bl t.1.isLt (by omega), W.set.bl_bl t.1.isLt (by omega) (by unfold lead; omega), show lead (lead (rk k t.1) + h) = rk k t.1 by unfold lead; omega, W.set.bl_rk t.1.isLt]
  · have h1 : W.H.CausalPo q F := .of (W.po Dq.ev DF.ev (.inl hiq)) (.inr (.inr (.inl (by simp [tcAfterFence, DF.ev])))) (allocator_read Dq.ev)
    have h2 : W.H.CausalPo F _ := .of (W.po DF.ev D.ev (.inl hiF)) (.inl (by rw [tc_own DF.ev, tc_own D.ev]; rfl)) (allocator_fence DF.ev)
    exact (h1.base.trans h2.base).trans (IssueEdge.base ⟨by simp [Exec.obj, acc?, he, Op.obj], by simp [issueOf, he]⟩)

/-- **A filling comes before each product that reads it**, or a later one of the stage. -/
theorem Fills.takes (R : W.Right) (F : Fills W c p g e) (T : Takes W c p g' e') (hg : g ≤ g') (hs : g % 8 = g' % 8) : W.H.Cause e e' := by
  obtain ⟨m, iq, xq, cd, z, q, hm, -, Dq, hq, hp⟩ := T.waited R
  rw [← hs] at Dq hq
  refine F.lc.cause T.lc ?_ ((F.full R hm Dq hq (by omega)).path hp)
  rintro rfl
  obtain ⟨-, -, -, -, -, -, h, ho, -⟩ := F
  obtain ⟨-, -, -, -, -, h', -⟩ := T
  cases h.symm.trans h'; exact ho

end Lachesis.Gemm.Stg
