import Proofs.Small.MmaHandoff.Race

/-!
# The multiply hand-off: no read of leftover contents

`no_leftover` (`Exec.ReadsLeftover`), over an admitted execution of runs stopped anywhere (`Facts.lean`'s section
`Exec`): every read that is no object's step (`plain_read`) reads only writes of numbers:

- **A parameter load** (`param_src`): a parameter's bytes have no write but the launch's, its argument's bytes.
- **A load of the address word** (`taddr_src`): lane 0's store of the granted address is caused before the load, so
  the word's initial (leftover) value is no source, and the store is its only other write.
- **The multiply's read of a block byte** (`tile_src_num`): its lane's store (`tile_src`).
- **A lane's `tcgen05.ld` of its cell** (`ld_src`): the lane's wait on `full` returned, so thread 32 committed
  (`commit_of_wait`); both threads loaded the granted address (`taddr_val`), so the lane's cell is D's row `t`, column
  0 (`lane_cell`), which the multiply wrote before the read (`lane_rf`): its one source, a number.
-/

namespace Lachesis.MmaHandoff

open Lachesis Lachesis.Front Lachesis.Exec

section Exec

variable {d : KDecoded} {fill : Nat} {out : Alloc} {runs : Th fill out → List (StepOut Loc)}
  (hA : ∀ th, ∃ k s, ann ((launch fill out).env d th.1 th.2) th.2 k s (runs th))
  {E : Type} {X : Exec (ids (Th fill out) Nat Nat Loc) E} (hx : ((launch fill out).prog d).Executes runs X)
include hA hx

set_option maxHeartbeats 4000000 in
/-- **A read no object's step**: a parameter load (the fill word's, record 5, or the output pointer's), a load of the
address word (record `bp 0 t + 1`), the multiply's read of a block operand, or a warp-0 lane's `tcgen05.ld` read of a
cell. -/
theorem plain_read (hd : decodeKernelText text = .ok d) {i : E} (hr : X.Reads i) (hi : ¬X.IsInit i)
    (hobj : X.obj i = false) :
    (∃ (t : Th fill out) (v : Val), X.ev i = .own t (t, 4) 0 (.acc ⟨q4, .read .weak .ret v⟩)) ∨
    (∃ (t : Th fill out) (n : Nat) (v : Val), X.ev i = .own t (t, n) 0 (.acc ⟨p8, .read .weak .ret v⟩)) ∨
    (∃ (t : Th fill out) (n : Nat) (v : Val), n = bp 0 t.2 + 1 ∧
      X.ev i = .own t (t, n) 0 (.acc ⟨ta4, .read .weak .ret v⟩)) ∨
    (∃ (t32 : Th fill out) (j : E) (a : Nat) (fp : List Loc) (op : AsyncOperand) (v : Val), (t32.2 : Nat) = 32 ∧
      X.ev j = .own t32 (t32, 15) 0 (.issue (.mma a (128, 8) [])) ∧ X.ev i = .unit j ⟨fp, .read .weak (.feed op) v⟩ ∧
      ∀ l ∈ fp, ∃ jb < 128, l = tileB jb) ∨
    (∃ (t : Th fill out) (j : E) (l : Loc) (v : Val), (t.2 : Nat) < 32 ∧
      X.ev j = .own t (t, 17 + o0 t.2) 0 (.issue .tcLd) ∧ X.ev i = .unit j ⟨[l], .read .weak (.feed .tmem) v⟩) := by
  cases hev : X.ev i with
  | init l v => exact absurd ⟨l, v, hev⟩ hi
  | own t r k y =>
    clear hd
    obtain ⟨n, j, rfl, -, hsh⟩ := own_shape hA hx hev
    simp only [Shape, Shape0, Shape1, SyncEv, BarEv] at hsh
    cases_type* Or And Exists
    all_goals subst_vars
    all_goals first
      | (simp [Exec.Reads, Exec.acc?, hev, Op.reads] at hr; done)
      | (simp [Exec.obj, Exec.acc?, hev, Op.obj, Upd.obj, Cond.obj] at hobj; done)
      | exact .inl ⟨t, _, rfl⟩
      | exact .inr (.inl ⟨t, _, _, rfl⟩)
      | exact .inr (.inr (.inl ⟨t, _, _, by simp only [bp, ‹(t.2 : Nat) < 32›, ↓reduceIte]; omega, rfl⟩))
      | exact .inr (.inr (.inl ⟨t, _, _, by simp only [bp, show ¬(t.2 : Nat) < 32 by omega, ↓reduceIte], rfl⟩))
  | unit j b =>
    have h0 : ∀ t : Th fill out, (t.1 : Nat) = 0 := fun t => KLaunch.line_cta t.1
    obtain ⟨t, n, x, hxi, ⟨h32, rfl, a, rd, ds, vs, ws, hok, -, ⟨p, hp, rfl⟩ | ⟨-, rfl⟩⟩ | ⟨-, rfl, v, rfl⟩ |
      ⟨ht, rfl, a, ls, x', m, -, -, l, -, rfl⟩⟩ := unit_shape hA hx hev
    · obtain ⟨-, f, -, hrd, -⟩ := hok
      rw [h0 t] at hrd
      obtain ⟨n', j', hr', -, hsh⟩ := own_shape hA hx hxi
      obtain rfl := (Prod.mk.inj hr').2
      rw [h32] at hsh
      simp only [Shape, Shape1, BarEv, SyncEv, o32] at hsh
      obtain ⟨a', rfl⟩ : ∃ a', x = .issue (.mma a' (128, 8) []) := by
        clear hd hrd
        cases_type* Or And Exists <;> first | omega | (subst_vars; first | exact ⟨_, rfl⟩ | simp_all)
      exact .inr (.inr (.inr (.inl ⟨t, j, a', _, _, _, h32, hxi, rfl,
        mma_reads_tile hd hrd p.1 (List.of_mem_zip hp).1⟩)))
    · simp [Exec.Reads, Exec.acc?, hev, Op.reads] at hr
    · simp [Exec.obj, Exec.acc?, hev, Access.signal, Op.obj, Upd.obj] at hobj
    · obtain ⟨n', j', hr', -, hsh⟩ := own_shape hA hx hxi
      obtain rfl := (Prod.mk.inj hr').2
      obtain rfl : x = .issue .tcLd := by
        clear hd
        simp only [Shape, Shape0, Shape1, BarEv, SyncEv] at hsh
        cases_type* Or And Exists <;> omega
      exact .inr (.inr (.inr (.inr ⟨t, j, l, _, ht, hxi, rfl⟩)))

/-- **A parameter byte's source is its initial value, a number**: the byte has no other write (`param_init`), and the
launch starts it as its argument's byte (`KLaunch.init_locs`). -/
theorem param_src (hd : decodeKernelText text = .ok d) {w : E} {l : Loc} (hw : X.Writes w) (hwl : X.In w l)
    (hl : l ∈ q4 ∨ l ∈ p8) : ∃ n, X.wv w = .num n := by
  have key : ∀ (ps : List Loc) (a : Nat), (∀ j l, ps[j]? = some l → (launch fill out).init d l = .num (a / 256 ^ j % 256)) →
      (∀ l ∈ ps, ∃ nm jj, l = .byte nm none jj) → l ∈ ps → ∃ n, X.wv w = .num n := by
    intro ps a hps hnm hl
    obtain ⟨nm, jj, rfl⟩ := hnm l hl
    obtain ⟨l', v, he⟩ := param_init hA (fun _ => .refl) hx hd hw hwl
    have hl' : Loc.byte nm none jj = l' := by simpa [Exec.In, Exec.fp, he] using hwl
    subst hl'
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hl
    simp only [Exec.wv, he, hx.initial_value he, KLaunch.prog, hps j _ hj]
    exact ⟨_, rfl⟩
  rcases hl with hl | hl
  · exact key q4 fill (KLaunch.init_locs (q := params[1]) (k := 4)
      (by rw [(KDecoded.is_of decoded hd).params]; simp [params, launch, KLaunch.line]))
      (fun l hl => by simp only [q4, List.mem_map] at hl; obtain ⟨jj, -, rfl⟩ := hl; exact ⟨_, jj, rfl⟩) hl
  · exact key p8 out.base (KLaunch.init_locs (q := params[0]) (k := 8)
      (by rw [(KDecoded.is_of decoded hd).params]; simp [params, launch, KLaunch.line]))
      (fun l hl => by simp only [p8, List.mem_map] at hl; obtain ⟨jj, -, rfl⟩ := hl; exact ⟨_, jj, rfl⟩) hl

/-- **A load of the address word reads lane 0's store**, a number: lane 0's run passed its store (record 4), since it
arrived where the loading thread waited (`arr_at`, `run_alloc`); the store is caused before the load
(`BarWord.publish`), so the word's initial value is no source (`Exec.CohCause`), and the store is its only other
write (`ta4_writer`). -/
theorem taddr_src (hd : decodeKernelText text = .ok d) (h : X.Admitted) {t : Th fill out} {r : E} {n : Nat} {va : Val}
    (hn : n = bp 0 t.2 + 1) (hr : X.ev r = .own t (t, n) 0 (.acc ⟨ta4, .read .weak .ret va⟩)) {w : E} {l : Loc}
    (hrf : X.rf w l r) : ∃ n, X.wv w = .num n := by
  classical
  subst hn
  obtain ⟨hww, -, hwl, hrl⟩ := h.wf.rf_wf w l r hrf
  have hl4 : l ∈ ta4 := by simpa [Exec.In, Exec.fp, hr, Ev.fp] using hrl
  obtain ⟨t0, h00⟩ : ∃ t : Th fill out, (t.2 : Nat) = 0 :=
    ⟨(⟨0, by simp [KLaunch.nctas, KLaunch.line]⟩, ⟨0, by simp [KLaunch.nthreads, KLaunch.line]⟩), rfl⟩
  have hlt := hx.upTo.own_lt hr
  obtain ⟨-, bw, w', -, -, hbw'⟩ := bar_at hA (fun _ => .refl) hx hd h t (m := 0) (by norm_num) (by omega)
  obtain ⟨a0, ha0, hr0⟩ := arr_at hA (fun _ => .refl) hx hd h (m := 0) (by norm_num) ⟨_, _, _, hbw'⟩ t0 (.inr rfl)
  have hbp0 : bp 0 t0.2 = 13 := by simp [bp, o0, h00]
  rw [hbp0] at ha0
  obtain ⟨k0, s0, hs0⟩ := hA t0
  rw [h00] at hs0
  obtain ⟨i', j', hr', hp', -⟩ := own_shape hA hx ha0
  obtain rfl := (Prod.mk.inj hr').2
  obtain ⟨b, v, -, -, -, -, -, -, h44⟩ := run_alloc hs0 hp' (by norm_num)
  obtain ⟨g, hg⟩ := hx.own_event (ownAt_of_mem h44)
  have hbw := bar_word hA (fun _ => .refl) hx hd
  have hc : X.Cause g r := hbw.publish h ⟨_, _, _, ha0⟩ ⟨_, _, _, hbw'⟩ hr0.le
    (hx.access_order hg ha0 (.inl (by norm_num))) (hx.access_order hbw' hr (.inl (by omega)))
    (proxy_own hg) (proxy_own hr)
  by_cases hwi : X.IsInit w
  · have hgr : g ≠ r := fun e => by rw [e, hr] at hg; simp at hg
    exact absurd hwi (rf_not_init h (by simp [Exec.Writes, Exec.acc?, hg, Op.writes])
      (by simp [Exec.In, Exec.fp, hg, Ev.fp, hl4]) (not_init_own hg) hc (not_init_own hr) (not_nc_acc hr) hgr hrf)
  · obtain ⟨t', b', -, hw'⟩ := ta4_writer hA (fun _ => .refl) hx hd hww hwi hwl hl4
    simp [Exec.wv, Exec.acc?, hw']

/-- **The multiply's read of a block byte reads its lane's store**, a number (`tile_src`; one source per byte). -/
theorem tile_src_num (hd : decodeKernelText text = .ok d) (h : X.Admitted) {t32 : Th fill out}
    (h32 : (t32.2 : Nat) = 32) {j y : E} {a : Nat} {fp : List Loc} {op : AsyncOperand} {v : Val}
    (hj : X.ev j = .own t32 (t32, 15) 0 (.issue (.mma a (128, 8) [])))
    (hy : X.ev y = .unit j ⟨fp, .read .weak (.feed op) v⟩) (hfp : ∀ l ∈ fp, ∃ jb < 128, l = tileB jb) {w : E} {l : Loc}
    (hrf : X.rf w l y) : ∃ n, X.wv w = .num n := by
  obtain ⟨-, -, -, hyl⟩ := h.wf.rf_wf w l y hrf
  have hl : l ∈ fp := by simpa [Exec.In, Exec.fp, hy] using hyl
  obtain ⟨jb, -, rfl⟩ := hfp l hl
  obtain ⟨st, hst, -, hwv⟩ := tile_src hA hx hd h h32 hj hy hfp hl
  rw [h.wf.rf_unique w st _ y hrf hst, hwv]
  exact ⟨_, rfl⟩

omit hA hx in
/-- **A lane's `tcgen05.ld` reads cells at the address it loaded**: past its record `17 + o0 t`, the lane's record `bp 0 t + 1`
loaded `va` from `taddr`, and the load unit reads the `.32x32b` cells at that address (`UnitRec`). -/
theorem run_tld {env : Env Reg Loc} {t k : Nat} {s : TState Reg} {rs : List (StepOut Loc)} (hA : ann env t k s rs)
    (ht : t < 32) (hl : 18 + o0 t ≤ rs.length) :
    ∃ va a ls x m, Loaded 4 va a ∧ (bp 0 t + 1, 0, 0, Ev.acc ⟨ta4, .read .weak .ret va⟩) ∈ positions rs ∧
      env.tcCells .s32x32b false 1 (a % 2 ^ 32) 0 = some ls ∧ ∃ r, rs[17 + o0 t]? = some r ∧ r.unit = [tldU ls x m] := by
  have key : ∀ {a : Nat} {rs0 : List (StepOut Loc)} {r : StepOut Loc} {v w : Val}, B15 env t a rs0 →
      rs0 ++ [e, wt v w, fn .tcAfter, r] <+: rs →
      ((∃ i u0 w0 ls x m, r = tld env (a % 2 ^ 32) i u0 w0 ls x m) ∨ ∃ i ls x m, r = tldBad env (a % 2 ^ 32) i ls x m) →
      ∃ va a ls x m, Loaded 4 va a ∧ (bp 0 t + 1, 0, 0, Ev.acc ⟨ta4, .read .weak .ret va⟩) ∈ positions rs ∧
        env.tcCells .s32x32b false 1 (a % 2 ^ 32) 0 = some ls ∧ ∃ r, rs[17 + o0 t]? = some r ∧ r.unit = [tldU ls x m] := by
    rintro a _ r v w ⟨rs1, i, u0, w0, u, w', va, hF, hva, rfl⟩ hp hr
    have h := hF.shaped.2
    simp only [ht, ↓reduceIte] at h
    have hlen : (rs1 ++ [barRec env (m14 t) 13 i u0 w0 u w', ld ta4 va]).length = 14 + o0 t := by
      simp only [List.length_append, h, List.length_cons, List.length_nil]; omega
    have hpos : (bp 0 t + 1, 0, 0, Ev.acc ⟨ta4, .read .weak .ret va⟩) ∈ positions rs := by
      refine pos_of (rs0 := rs1 ++ [barRec env (m14 t) 13 i u0 w0 u w']) (by simpa using hp) ?_
      have : (rs1 ++ [barRec env (m14 t) 13 i u0 w0 u w']).length = bp 0 t + 1 := by
        simp only [List.length_append, h, List.length_cons, List.length_nil, bp, ht, ↓reduceIte]
      rw [this]; simp [posFrom, ld]
    have hr18 : rs[17 + o0 t]? = some r := by
      rw [prefix_get hp (by rw [List.length_append, hlen]; simp; omega), List.getElem?_append_right (by omega), hlen,
        show 17 + o0 t - (14 + o0 t) = 3 by omega]
      rfl
    have hu : r.unit ≠ [] := by
      rcases hr with ⟨_, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;> simp [tld, tldBad]
    rcases (shape hA).2 r (17 + o0 t) (List.mem_zipIdx_iff_getElem?.2 hr18) hu with
      ⟨h32, -⟩ | ⟨-, -, a', ls, x, m, hc, -, hrec⟩
    · omega
    · obtain rfl : a' = a % 2 ^ 32 := by
        rcases hr with ⟨i1, u1, w1, ls1, x1, m1, rfl⟩ | ⟨i1, ls1, x1, m1, rfl⟩ <;>
          rcases hrec with ⟨i2, u2, w2, h2⟩ | ⟨i2, h2⟩ <;>
          simp [tld, tldBad, sync] at h2 <;> cases_type* And <;> subst_vars <;> rfl
      exact ⟨va, a, ls, x, m, hva, hpos, hc, r, hr18, by rcases hrec with ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ <;> rfl⟩
  rcases (upto0 hA ht).l19 hl with ⟨a, m, rs0, ⟨rs2, v, w, i, u0, w0, ls, x, hB, -, -, rfl⟩, hp⟩ |
      ⟨a, rs0, v, w, i, ls, x, m, hB, rfl⟩
  · exact key hB hp (.inl ⟨i, u0, w0, ls, x, m, rfl⟩)
  · exact key hB (List.prefix_refl _) (.inr ⟨i, ls, x, m, rfl⟩)

/-- **A lane's `tcgen05.ld` reads the multiply's write**, a number: the lane's returned wait on `full` saw the commit's
arrive-on (`commit_of_wait`); both its and thread 32's address loads read lane 0's store of `32·b` (`taddr_val`), so
the lane's cell is one of D's (`lane_cell`), whose read reads the multiply's write (`lane_rf`; one source per byte). -/
theorem ld_src (hd : decodeKernelText text = .ok d) (h : X.Admitted) {t : Th fill out} (ht : (t.2 : Nat) < 32)
    {j y : E} {l : Loc} {v : Val} (hj : X.ev j = .own t (t, 17 + o0 t.2) 0 (.issue .tcLd))
    (hy : X.ev y = .unit j ⟨[l], .read .weak (.feed .tmem) v⟩) {w : E} (hrf : X.rf w l y) : ∃ n, X.wv w = .num n := by
  have hc : ∀ t : Th fill out, (t.1 : Nat) = 0 := fun t => KLaunch.line_cta t.1
  have h18 := hx.upTo.own_lt hj
  have hbpt : bp 0 t.2 = 12 + o0 t.2 := by simp [bp, ht]
  -- lane 0's init of `full` and store of the address
  obtain ⟨t0, i0, h00, hi0⟩ := lead_init hA hx hd h (t := t) (by omega)
  obtain ⟨k0, s0, hs0⟩ := hA t0
  rw [h00] at hs0
  obtain ⟨b, hg4, -⟩ := run_lead hs0 (by have := hx.upTo.own_lt hi0; omega)
  obtain ⟨g, hg⟩ := hx.own_event (ownAt_of_mem hg4)
  -- the lane's wait and fence; the commit its wait saw
  obtain ⟨k, s, hs⟩ := hA t
  obtain ⟨⟨w', hqp⟩, hfp⟩ := run_wait hs ht (by omega)
  obtain ⟨q, hq⟩ := hx.own_event (ownAt_of_mem hqp)
  obtain ⟨f, hf⟩ := hx.own_event (ownAt_of_mem hfp)
  obtain ⟨t32, ic, sg, v', h32, hic, hsg⟩ := commit_of_wait hA hx hd h hi0 h00 hq
  -- thread 32's address and multiply
  obtain ⟨k32, s32, hs32⟩ := hA t32
  rw [h32] at hs32
  obtain ⟨va32, a, rd, ds, vs, ws, w32, hva32, hok, h5, h16, -, hr16, -⟩ :=
    run_mma hs32 (by have := hx.upTo.own_lt hic; omega)
  obtain ⟨r32, hr32⟩ := hx.own_event (ownAt_of_mem h5)
  have e4 : bp 0 t32.2 + 1 = 4 := by simp [bp, h32]
  rw [← e4] at hr32
  obtain rfl : va32 = .num (32 * b) := taddr_val hA (fun _ => .refl) hx hd h h00 hg hr32
  -- the lane's address and the cells its record reads
  obtain ⟨va, a', ls, x, m, hva, hta, hls, r, hr, hu⟩ := run_tld hs ht (by omega)
  obtain ⟨r0, hr0⟩ := hx.own_event (ownAt_of_mem hta)
  obtain rfl : va = .num (32 * b) := taddr_val hA (fun _ => .refl) hx hd h h00 hg hr0
  obtain rfl : a = a' := by simp only [Loaded, Nat.reduceMul, Nat.reducePow] at hva hva32; omega
  -- the lane's cell is the one `y` reads
  have hl : l ∈ ls := by
    have hx' := hx
    obtain ⟨name, -, -, hn, -⟩ := hx'
    obtain ⟨t', n, u, j0, r', b0, -, hr', hb, hi, hbm⟩ := Prog.unit_name hn hy
    obtain ⟨x', hxi⟩ : ∃ x', X.ev j = .own t' (t', n) 0 x' := by
      have h' := hn j
      rw [hi] at h'
      simp only [Prog.evAt, Option.map_eq_some_iff] at h'
      obtain ⟨x', hx0, -⟩ := h'
      exact ⟨x', Prog.ev_own hn hi hx0⟩
    obtain ⟨rfl, rfl⟩ : t' = t ∧ n = 17 + o0 t.2 := by rw [hj] at hxi; cases hxi; exact ⟨rfl, rfl⟩
    obtain rfl : r' = r := Option.some.inj (hr'.symm.trans hr)
    rw [hu] at hb
    rcases u with _ | u
    · simp only [tldU, List.getElem?_cons_zero, Option.bind_some] at hb
      obtain ⟨⟨l', v'', k'⟩, hp, rfl⟩ := List.mem_map.1 (List.mem_of_getElem? hb)
      obtain ⟨hl', -⟩ := List.of_mem_zip hp
      have hll : [l] = [l'] := congrArg Access.fp hbm
      simpa [List.singleton_inj.1 hll] using hl'
    · simp at hb
  obtain ⟨-, fa, hfa, hrd, hds, -⟩ := hok
  obtain ⟨l', rfl, hl'⟩ := lane_cell (c := 0) ht (by simpa only [hc t] using hls) (by simpa only [hc t32] using hds)
  obtain rfl : l = l' := List.mem_singleton.1 hl
  have hld : l ∈ ds := List.mem_of_getElem? hl'
  obtain ⟨x, j', hxw, hj'⟩ := mma_event hA hx hr16 (ownAt_of_mem h16) (fun h' => by simp [h'] at hld)
  have hrfx := lane_rf hA hx hd h hi0 h00 h32 hj' hxw hld (mmaCells_cells hds l hld) hic hsg ht hq hf hj hy
  rw [h.wf.rf_unique w x l y hrf hrfx]
  simp [Exec.wv, Exec.acc?, hxw]

/-- **Every source of a read no object's step writes a number**: every such read (`plain_read`) is a parameter load,
whose writer is the launch's (`param_src`), a load of the address word (`taddr_src`), the multiply's read of a block
byte (`tile_src_num`) or a lane's read of a cell (`ld_src`). -/
theorem plain_src (hd : decodeKernelText text = .ok d) (h : X.Admitted) {i : E} (hr : X.Reads i) (hi : ¬X.IsInit i)
    (hobj : X.obj i = false) {w : E} {l : Loc} (hrf : X.rf w l i) : ∃ n, X.wv w = .num n := by
  obtain ⟨hww, -, hwl, hil⟩ := h.wf.rf_wf w l i hrf
  rcases plain_read hA hx hd hr hi hobj with ⟨t, v, he⟩ | ⟨t, n, v, he⟩ | ⟨t, n, v, hn, he⟩ |
      ⟨t32, j, a, fp, op, v, h32, hj, he, hfp⟩ | ⟨t, j, l', v, ht, hj, he⟩
  · exact param_src hA hx hd hww hwl (.inl (by simpa [Exec.In, Exec.fp, he, Ev.fp] using hil))
  · exact param_src hA hx hd hww hwl (.inr (by simpa [Exec.In, Exec.fp, he, Ev.fp] using hil))
  · exact taddr_src hA hx hd h hn he hrf
  · exact tile_src_num hA hx hd h h32 hj he hfp hrf
  · obtain rfl : l = l' := by simpa [Exec.In, Exec.fp, he] using hil
    exact ld_src hA hx hd h ht hj he hrf

/-- **No read reads a leftover value**: every source of a read no object's step writes a number (`plain_src`). -/
theorem no_leftover (hd : decodeKernelText text = .ok d) (h : X.Admitted) : ¬∃ i, X.ReadsLeftover i := by
  rintro ⟨i, hobj, w, l, hrf, hwv⟩
  have hr := (h.wf.rf_wf _ _ _ hrf).2.1
  obtain ⟨n, hn⟩ := plain_src hA hx hd h hr hr.not_init hobj hrf
  rw [hn] at hwv
  cases hwv

end Exec

#print axioms plain_read
#print axioms param_src
#print axioms taddr_src
#print axioms tile_src_num
#print axioms run_tld
#print axioms ld_src
#print axioms plain_src
#print axioms no_leftover

end Lachesis.MmaHandoff
