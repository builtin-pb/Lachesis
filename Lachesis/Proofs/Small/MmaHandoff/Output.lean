import Proofs.Small.MmaHandoff.Facts
import Proofs.Kit.LemLast

/-!
# The multiply hand-off: `output`

`output` says each warp-0 lane's output word holds `dot fill`, in an admitted execution of complete runs. Its steps,
over an admitted execution of runs stopped anywhere (`Facts.lean`'s section `Exec`), joined in `parts`:

- **The address word** (`taddr_val`): every thread's load of `taddr` (its record `bp 0 t + 1`, after its first
  `bar.sync 0`) returns lane 0's store of the granted address `32·b` (record 4): the store is the word's only write
  (`ta4_writer`), before lane 0's first arrival, which every thread's first wait follows (`BarWord.publish`), so the
  load returns it (`LemLast.rv_last`).
- **The parameters** (`fill_num`, `out_num`): a parameter's byte has no write but its initial one (`param_init`: the
  kernel's one global access writes allocation bytes, `KDecoded.Is.global_byte`), so its loads return the arguments.
- **The operands** (`tile_rf`, `tile_val`): each byte of the block the multiply reads, it reads from the warp-0 lane's
  store of that byte's word (record 9), the byte's only write (`tile_writer`): the store reaches the lane's proxy fence
  (record 10, `.shared::cta`), which reaches the lane's first arrival, with which thread 32's first wait synchronizes
  (`BarWord.sync`); the wait reaches thread 32's after-fence and the multiply's issue, whose read is an asynchronous
  proxy access of the block: so the store is caused before the read through the fence (`Exec.ProxyPreserved`, `tile_cause`),
  and the read's bytes are the fill word's (`tile_val`).
- **The value** (`output`): a lane's `.32x32b` cell is D's row `t`, column 0 (`lane_cell`), at the address both it and
  thread 32 loaded (`taddr_val`); its `tcgen05.ld` returns D's word there (`lane_val`: `lane_rf`, the words packed 32
  bits a cell, `bits_pack`); D's word there is the multiply's arithmetic on A's row `t` and B's column 0
  (`Mma.outs_get`), each of whose 16-bit elements is two bytes of the block (`mma_reads_at`: the descriptor's start
  1024, no offsets, K-major), so the fill's elements (`row_elts`), whatever the row: `dot fill`. Its output store, of
  that word, is the last write of the 4 bytes at `out + 4·t` and their only one but the initial values (`out_last`,
  `out_unique`: any other write of them is initial or a lane's store, whose bytes meet only its own). The multiply's and the load's unit events come from their records
  (`Prog.Executes.unit_event`).
-/

namespace Lachesis.MmaHandoff

open Lachesis Lachesis.Front Lachesis.Exec

set_option linter.unusedSectionVars false

/-- **A warp-0 lane's records around its block store**, where its run reaches its first `bar.sync 0`: its load of the
fill word (record 5), its store of the word loaded to its word of the block (record 9), its proxy fence (record 10). -/
theorem run_tile {env : Env Reg Loc} {t k : Nat} {s : TState Reg} {rs : List (StepOut Loc)} (hA : ann env t k s rs) (ht : t < 32)
    (hl : 12 + o0 t ≤ rs.length) :
    ∃ q n, Loaded 4 q n ∧ (4, 0, 0, Ev.acc ⟨q4, .read .weak .ret q⟩) ∈ positions rs ∧
      (8, 0, 0, Ev.acc ⟨tile4 t, .write .weak (n % 2 ^ 32)⟩) ∈ positions rs ∧
      (9, 0, 0, Ev.fence (.proxy (.sp .shared))) ∈ positions rs := by
  obtain ⟨rs0, hF, hp⟩ := (upto0 hA ht).f14 hl
  unfold F14 at hF
  simp only [ht, ↓reduceIte] at hF
  obtain ⟨rs1, q, n, hA4, hq, rfl⟩ := hF
  have hp' := (List.prefix_append _ _).trans hp
  have h5 := (hA4.shaped ht).2
  exact ⟨q, n, hq, pos_of hp' (by rw [h5]; simp [posFrom, ld, e, st, fn]),
    pos_of hp' (by rw [h5]; simp [posFrom, ld, e, st, fn]), pos_of hp' (by rw [h5]; simp [posFrom, ld, e, st, fn])⟩

/-- **A thread's load of the address word** (record `bp 0 t + 1`, right after its first `bar.sync 0`), where its run
passes it. -/
theorem run_taddr {env : Env Reg Loc} {t k : Nat} {s : TState Reg} {rs : List (StepOut Loc)} (hA : ann env t k s rs)
    (hl : bp 0 t + 2 ≤ rs.length) :
    ∃ va a, Loaded 4 va a ∧ (bp 0 t + 1, 0, 0, Ev.acc ⟨ta4, .read .weak .ret va⟩) ∈ positions rs := by
  have key : ∀ {a : Nat} {rs0 : List (StepOut Loc)}, B15 env t a rs0 → rs0 <+: rs →
      ∃ va a, Loaded 4 va a ∧ (bp 0 t + 1, 0, 0, Ev.acc ⟨ta4, .read .weak .ret va⟩) ∈ positions rs := by
    rintro a _ ⟨rs1, i, u0, w0, u, w, va, hF, hva, rfl⟩ hp
    have h := hF.shaped.2
    refine ⟨va, a, hva, pos_of (rs0 := rs1 ++ [barRec env (m14 t) 13 i u0 w0 u w]) (by simpa using hp) ?_⟩
    have : (rs1 ++ [barRec env (m14 t) 13 i u0 w0 u w]).length = bp 0 t + 1 := by
      rw [List.length_append, h]; unfold bp; split_ifs <;> first | (simp; done) | simp_all
    rw [this]; simp [posFrom, ld]
  by_cases ht : t < 32
  · obtain ⟨a, rs0, hB, hp⟩ := (upto0 hA ht).b15 (by simp only [bp, ht, ↓reduceIte] at hl; omega)
    exact key hB hp
  · obtain ⟨a, rs0, hB, hp⟩ := (upto1 hA (by omega)).b15 (by simp only [bp, ht, ↓reduceIte] at hl; omega)
    exact key hB hp

/-- The multiply has no mask: it writes all of D's 128 rows. -/
theorem xOf_masks (a : Nat) : (xOf a).masks = [] := rfl

/-- The multiply's D row `r` is TMEM lane `r` (M = 128). -/
theorem xOf_dRow (a r : Nat) : (xOf a).dRow r = r := by simp [Mma.dRow, xOf, IDesc.of, idesc, bits]

/-- **Lane `t`'s cell is D's row `t`, column 0**: a lane's `.32x32b` load of one column at `a` reads its lane's cell at
`a`'s column (`TcShape.off`, its warp's lane quarter, 0), which the multiply with D at `a` writes as its row `t`'s first
cell (`Env.mmaCells`: 128 rows of 8 cells, no mask), whichever thread of the CTA names it. -/
theorem lane_cell {d : KDecoded} {fill : Nat} {out : Alloc} {c t t' a : Nat} (ht : t < 32) {ls ds : List Loc}
    (hls : ((launch fill out).env d c t).tcCells .s32x32b false 1 (a % 2 ^ 32) 0 = some ls)
    (hds : ((launch fill out).env d c t').mmaCells (xOf a) = some ds) : ∃ l, ls = [l] ∧ ds[8 * t]? = some l := by
  have hloc : ∀ n, ((launch fill out).env d c t').locate (.sp .tmem) 1 n =
      ((launch fill out).env d c t).locate (.sp .tmem) 1 n := fun n => by
    simp only [KLaunch.env, Front.threadEnv, KLaunch.locate, Vars.locateIn]
  obtain ⟨hlen1, hget1⟩ := mapM_getElem? hls
  obtain ⟨l, hl⟩ : ∃ l, ls = [l] := by
    match ls, hlen1 with
    | [l], _ => exact ⟨l, rfl⟩
  subst hl
  have h0 := hget1 0
  simp only [List.range_one, List.getElem?_cons_zero, Option.bind_some, Env.lane, KLaunch.env, Front.threadEnv,
    Nat.mod_eq_of_lt ht, TcShape.off, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, one_mul, reduceCtorEq, false_and, add_zero] at h0
  obtain ⟨-, h0⟩ := Option.ite_none_right_eq_some.mp h0
  refine ⟨l, rfl, ?_⟩
  rw [Env.mmaCells_of_masks (xOf_masks a)] at hds
  simp only [xOf_m, xOf_n, Option.map_eq_some_iff, Mma.dAt, Nat.reduceBEq, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte, Option.bind_eq_bind, Option.bind_fun_some] at hds
  obtain ⟨zs, hzs, rfl⟩ := hds
  obtain ⟨hlen, hget⟩ := mapM_getElem? hzs
  have hz : ∀ z ∈ zs, z.length = 8 := fun z hz => by
    obtain ⟨r, hr, hrz⟩ := mapM_mem hzs z hz
    rw [(mapM_getElem? hrz).1, List.length_range]
  have := flatten_getElem? hz (r := t) (c := 0) (by norm_num)
  rw [Nat.add_zero] at this
  rw [this, ← hget t]
  simp only [List.getElem?_range (by omega : t < 128), Option.bind_some]
  cases hrow : (List.range 8).mapM (fun n => ((launch fill out).env d c t').locate (.sp .tmem) 1
      (tmemAt (xOf a).d ((xOf a).dRow t) n)) with
  | none =>
    have h' := hget t
    simp only [List.getElem?_range (by omega : t < 128), Option.bind_some, hrow] at h'
    have := List.getElem?_eq_none_iff.1 h'.symm
    simp at hlen
    omega
  | some z =>
    simp only [Option.bind_some]
    rw [← (mapM_getElem? hrow).2 0]
    simp only [List.getElem?_range (by norm_num : 0 < 8), Option.bind_some, xOf_dRow, hloc]
    rw [← h0]
    rfl

/-- **A warp-0 lane's reading side**, where its run reaches its output store: its load of the address word, its
acquiring wait for `full`'s phase 0, its after-fence, its `tcgen05.ld` (the issue, and the record whose unit reads its
cells `ls` at the address loaded), its output pointer's load, and its output store of the word loaded to the 4 bytes at
the pointer loaded plus `4·t`. -/
theorem run_ld {env : Env Reg Loc} {t k : Nat} {s : TState Reg} {rs : List (StepOut Loc)} (hA : ann env t k s rs) (ht : t < 32)
    (hl : 24 + o0 t ≤ rs.length) :
    ∃ va a w ii u0 w0 ls x m vp np ls', Loaded 4 va a ∧ env.tcCells .s32x32b false 1 (a % 2 ^ 32) 0 = some ls ∧
      Loaded 4 x m ∧ Loaded 8 vp np ∧ env.bytes (.sp .global) 4 4 ((np + t * 4) % 2 ^ 64) = some ls' ∧
      (bp 0 t + 1, 0, 0, Ev.acc ⟨ta4, .read .weak .ret va⟩) ∈ positions rs ∧
      (15 + o0 t, 1, 0, Ev.acc ⟨full8, .read (.strong .acquire .cta) (.wait (.parity false)) w⟩) ∈ positions rs ∧
      (16 + o0 t, 0, 0, Ev.fence .tcAfter) ∈ positions rs ∧ (17 + o0 t, 0, 0, Ev.issue .tcLd) ∈ positions rs ∧
      rs[17 + o0 t]? = some (tld env (a % 2 ^ 32) ii u0 w0 ls x m) ∧
      (19 + o0 t, 0, 0, Ev.acc ⟨p8, .read .weak .ret vp⟩) ∈ positions rs ∧
      (23 + o0 t, 0, 0, Ev.acc ⟨ls', .write .weak (m % 2 ^ 32)⟩) ∈ positions rs := by
  obtain ⟨a, m, rs1, i3, u3, w3, vp, np, ls', hL, hvp, hls', hp⟩ := (upto0 hA ht).out hl
  obtain ⟨rs2, vw, ww, i2, u2, w2, ls, x, hB, hls, hx, rfl⟩ := hL
  obtain ⟨rs3, i1, u1, w1, u1', w1', va, hF, hva, rfl⟩ := hB
  have h13 := hF.shaped.2
  simp only [ht, ↓reduceIte] at h13
  have hp' : rs3 ++ ([barRec env (m14 t) 13 i1 u1 w1 u1' w1', ld ta4 va] ++
      [e, wt vw ww, fn .tcAfter, tld env (a % 2 ^ 32) i2 u2 w2 ls x m] ++
      [twt env i3 u3 w3, ld p8 vp, e, e, e, st ls' (m % 2 ^ 32)]) <+: rs := by simpa using hp
  refine ⟨va, a, ww, i2, u2, w2, ls, x, m, vp, np, ls', hva, hls, hx, hvp, hls', ?_⟩
  have hget : rs[17 + o0 t]? = some (tld env (a % 2 ^ 32) i2 u2 w2 ls x m) := by
    rw [prefix_get hp' (by simp only [List.length_append, List.length_cons, List.length_nil, h13]; omega),
      List.getElem?_append_right (by omega), h13]
    by_cases h0 : t = 0 <;> simp [o0, h0]
  by_cases h0 : t = 0
  · subst h0
    exact ⟨pos_of hp' (by rw [h13]; simp [posFrom, bp, o0, barRec, ld, m14]),
      pos_of hp' (by rw [h13]; simp [posFrom, o0, barRec, ld, e, wt, m14]),
      pos_of hp' (by rw [h13]; simp [posFrom, o0, barRec, ld, e, wt, fn, m14]),
      pos_of hp' (by rw [h13]; simp [posFrom, o0, barRec, ld, e, wt, fn, tld, m14]), hget,
      pos_of hp' (by rw [h13]; simp [posFrom, o0, barRec, ld, e, wt, fn, tld, twt, sync, m14]),
      pos_of hp' (by rw [h13]; simp [posFrom, o0, barRec, ld, e, wt, fn, tld, twt, sync, st, m14])⟩
  · exact ⟨pos_of hp' (by rw [h13]; simp [posFrom, bp, o0, h0, ht, barRec, ld, m14]),
      pos_of hp' (by rw [h13]; simp [posFrom, o0, h0, ht, barRec, ld, e, wt, m14]),
      pos_of hp' (by rw [h13]; simp [posFrom, o0, h0, ht, barRec, ld, e, wt, fn, m14]),
      pos_of hp' (by rw [h13]; simp [posFrom, o0, h0, ht, barRec, ld, e, wt, fn, tld, m14]), hget,
      pos_of hp' (by rw [h13]; simp [posFrom, o0, h0, ht, barRec, ld, e, wt, fn, tld, twt, sync, m14]),
      pos_of hp' (by rw [h13]; simp [posFrom, o0, h0, ht, barRec, ld, e, wt, fn, tld, twt, sync, st, m14])⟩

/-- **Lane 0's address store and init** (record 4, stage 4; record 13), where its run reaches its first
`bar.sync 0`. -/
theorem run_lead {env : Env Reg Loc} {k : Nat} {s : TState Reg} {rs : List (StepOut Loc)} (hA : ann env 0 k s rs) (hl : 13 ≤ rs.length) :
    ∃ b, (3, 4, 0, Ev.acc ⟨ta4, .write .weak (32 * b)⟩) ∈ positions rs ∧
      (12, 0, 0, Ev.acc ⟨full8, .fresh c1⟩) ∈ positions rs := by
  obtain ⟨rs0, hF, hp⟩ := (upto0 hA (by norm_num)).f14 (by simpa [o0] using hl)
  unfold F14 at hF
  simp only [show (0 : Nat) < 32 by norm_num, ↓reduceIte] at hF
  obtain ⟨rs1, q, n, ⟨ii, u0, w0, b, v, u, cs, w, w', -, rfl⟩, hq, rfl⟩ := hF
  exact ⟨b, (positions_prefix hp (by simp [positions, posFrom, e, alloc, sync, grant])).1,
    (positions_prefix hp (by simp [positions, posFrom, e, alloc, sync, grant, ld, st, fn, ini])).1⟩

/-- **Thread 32's address load, multiply and commit** (records 5, 16, 17), the multiply's `MmaOk`, where its run
passes the commit. -/
theorem run_mma {env : Env Reg Loc} {k : Nat} {s : TState Reg} {rs : List (StepOut Loc)} (hA : ann env 32 k s rs) (hl : 17 ≤ rs.length) :
    ∃ va a rd ds vs ws w, Loaded 4 va a ∧ MmaOk env a rd ds vs ws ∧
      (4, 0, 0, Ev.acc ⟨ta4, .read .weak .ret va⟩) ∈ positions rs ∧
      (15, 0, 0, Ev.issue (.mma (a % 2 ^ 32) (128, 8))) ∈ positions rs ∧
      (16, 0, 0, Ev.issue .commit) ∈ positions rs ∧ rs[15]? = some (mmaR a rd ds vs ws) ∧ rs[16]? = some (commit w) := by
  obtain ⟨rs0, ⟨a, rs1, hB, hW⟩, hp⟩ := (upto1 hA (by norm_num)).w42 (by simpa [o32] using hl)
  rw [if_pos rfl] at hW
  obtain ⟨rd, ds, vs, ws, w, hok, rfl⟩ := hW
  obtain ⟨rs2, i1, u1, w1, u1', w1', va, hF, hva, rfl⟩ := hB
  unfold F14 at hF
  simp only [show ¬(32 : Nat) < 32 by norm_num, ↓reduceIte] at hF
  subst hF
  exact ⟨va, a, rd, ds, vs, ws, w, hva, hok,
    (positions_prefix hp (by simp [positions, posFrom, e, barRec, ld, fn, mmaR, commit])).1,
    (positions_prefix hp (by simp [positions, posFrom, e, barRec, ld, fn, mmaR, commit])).1,
    (positions_prefix hp (by simp [positions, posFrom, e, barRec, ld, fn, mmaR, commit])).1,
    by rw [prefix_get hp (by simp)]; simp, by rw [prefix_get hp (by simp)]; simp⟩

/-- **A row read from the block is the fill's elements**: the `r`th 256-bit row of a value whose byte `i` is the
fill word's byte `jb mod 4` wherever the read's byte `i` is the block's byte `jb`, laid out as `mma_reads_at` says. -/
theorem row_elts {fill n r : Nat} {fp : List Loc}
    (hn : ∀ i jb, fp[i]? = some (tileB jb) → n / 256 ^ i % 256 = fill / 256 ^ (jb % 4) % 256)
    (hfp : ∀ k j, k < 16 → j < 2 → fp[32 * r + (2 * k + j)]? = some (tileB (16 * (r % 8) + 2 * k % 16 + j))) :
    (List.range 16).map (fun k => bits (n / 2 ^ (256 * r) % 2 ^ 256) (16 * k) 16) = (elts fill).1 := by
  simp only [elts]
  apply List.map_congr_left
  intro k hk
  rw [List.mem_range] at hk
  have h0 := hn _ _ (hfp k 0 hk (by norm_num))
  have h1 := hn _ _ (hfp k 1 hk (by norm_num))
  rw [show (16 * (r % 8) + 2 * k % 16 + 0) % 4 = 2 * (k % 2) by omega] at h0
  rw [show (16 * (r % 8) + 2 * k % 16 + 1) % 4 = 2 * (k % 2) + 1 by omega] at h1
  simp only [bits]
  rw [bits_mod _ _ _ _ (by omega), Nat.div_div_eq_div_mul, ← Nat.pow_add,
    show 256 * r + 16 * k = 8 * (32 * r + (2 * k + 0)) by omega, half_bytes, h0,
    show 32 * r + (2 * k + 0) + 1 = 32 * r + (2 * k + 1) by omega, h1, show 16 * (k % 2) = 8 * (2 * (k % 2)) by omega,
    half_bytes]

/-- **Lane 0's allocation**, where its run reaches an event at stage 2 of record 4 or later: of one unit at `b`, on a
state it fits (`Val.fits`), at record 4, stage 2; the grant of the unit's cells (stage 3); the store of `32·b`
(stage 4). The allocation's failed meeting has no stage 2 and is the run's last record. -/
theorem run_alloc {env : Env Reg Loc} {k : Nat} {s : TState Reg} {rs : List (StepOut Loc)} (hA : ann env 0 k s rs)
    {i j : Nat} {y : Ev Loc} (hy : (i, 2, j, y) ∈ positions rs) (hi : 3 ≤ i) :
    ∃ b v cs u, v.fits b 1 = true ∧ env.span (32 * b) 128 32 = some cs ∧
      (3, 2, 0, Ev.acc ⟨[.alloc 0], .rmw .weak (.alloc b 1) (some (.wait (.room 1))) v⟩) ∈ positions rs ∧
      (3, 3, 0, Ev.acc ⟨cs, .rmw .weak (.alloc b 1) none u⟩) ∈ positions rs ∧
      (3, 4, 0, Ev.acc ⟨ta4, .write .weak (32 * b)⟩) ∈ positions rs := by
  have hl := (positions_prefix (List.prefix_refl _) hy).2
  rcases (upto0 hA (by norm_num)).a4 (by omega) with ⟨rs0, ⟨ii, u0, w0, b, v, u, cs, w, w', hc, rfl⟩, hp⟩ | ⟨ii, rfl⟩
  · exact ⟨b, v, cs, u, (hc rfl).1, (hc rfl).2,
      (positions_prefix hp (by simp [positions, posFrom, e, alloc, sync, grant])).1,
      (positions_prefix hp (by simp [positions, posFrom, e, alloc, sync, grant])).1,
      (positions_prefix hp (by simp [positions, posFrom, e, alloc, sync, grant])).1⟩
  · simp [positions, posFrom, e, met1] at hy

section Issued

variable {d : KDecoded} {fill : Nat} {out : Alloc} {runs issued : Th fill out → List (StepOut Loc)}
  (hA : ∀ th, ∃ k s, ann ((launch fill out).env d th.1 th.2) th.2 k s (runs th))
  (hT : ∀ th, Tail ((launch fill out).env d th.1 th.2) th.2 (runs th) (issued th))
  {E : Type} {X : Exec (ids (Th fill out) Nat Nat Loc) E} (hx : ((launch fill out).prog d).Executes issued X)
include hA hT hx

/-- **A write of the address word**: lane 0's store of the granted address (record 4, stage 4), a run's (`Shape`); no
record past a run writes it (`TailRec`), nor a unit (`unit_quiet`). -/
theorem ta4_writer (hd : decodeKernelText text = .ok d) {w : E} {l : Loc} (hw : X.Writes w) (hi : ¬X.IsInit w)
    (hl : X.In w l) (h4 : l ∈ ta4) :
    ∃ (t : Th fill out) (b : Nat), (t.2 : Nat) = 0 ∧ X.ev w = .own t (t, 3) 4 (.acc ⟨ta4, .write .weak (32 * b)⟩) := by
  cases hev : X.ev w with
  | init l v => exact absurd ⟨l, v, hev⟩ hi
  | own t r k y =>
    obtain ⟨name, -, -, hn, -⟩ := id hx
    obtain ⟨i, j, rfl, -, hj⟩ := Prog.own_name hn hev
    rcases pos_cases hA hT hj with ⟨-, hsh⟩ | ⟨r, -, -, hy, htr, -⟩
    · clear hd
      simp only [Exec.In, Exec.fp, Exec.Writes, Exec.acc?, hev] at hl hw
      simp only [ta4, List.mem_map, List.mem_range] at h4
      obtain ⟨jj, -, rfl⟩ := h4
      simp only [Shape, Shape0, Shape1, SyncEv, BarEv] at hsh
      cases_type* Or And Exists
      all_goals subst_vars
      all_goals first
        | (simp [Ev.fp, Op.mapR, Op.writes, full8, tile4, tileB, q4, p8, KLaunch.env, Front.threadEnv] at hl hw; done)
        | (exact absurd (KLaunch.bytes_plain _ _ _ _ _ _ _ ‹_› _ (by simpa [Ev.fp] using hl)) (by simp))
        | (exact absurd (span_cells ‹_› _ (by simpa [Ev.fp] using hl)) (by simp))
        | (exact ⟨t, _, by omega, rfl⟩)
    · obtain ⟨b, rfl⟩ : ∃ b, y = .acc b := by
        cases y <;> first | exact ⟨_, rfl⟩ | simp [Exec.Writes, Exec.acc?, hev] at hw
      have hw' : b.op.writes = true := by simpa [Exec.Writes, Exec.acc?, hev, Warp.writes_mapR] using hw
      have hl' : l ∈ b.fp := by simpa [Exec.In, Exec.fp, hev, Ev.fp] using hl
      exact absurd (.inl h4) ((htr.1 k j b hy).2 hw' l hl')
  | unit i b =>
    have hw' : b.op.writes = true := by simpa [Exec.Writes, Exec.acc?, hev] using hw
    have hl' : l ∈ b.fp := by simpa [Exec.In, Exec.fp, hev] using hl
    exact absurd (.inl h4) ((unit_quiet hA hT hx hd hev).2 hw' l hl')


/-- **Every thread's load of the address word returns the granted address**: lane 0's store of `32·b` (record 4) is
the word's only write (`ta4_writer`), before lane 0's first arrival (record 14); the loading thread's first wait
precedes its load (record `bp 0 t + 1`, its run's, `run_of_issued`) and every thread arrived where it waited
(`arr_at`), so the store is caused before the load (`BarWord.publish`),
which returns it (`LemLast.reads_last`) as its four bytes hold it, all of it: the allocation the store follows waited
for room (`.room 1`), so read a Tensor Memory state, which the unit fits (`run_alloc`): `b < 16`. -/
theorem taddr_val (hd : decodeKernelText text = .ok d) (h : X.Admitted) {t0 : Th fill out}
    (h00 : (t0.2 : Nat) = 0) {g : E} {b : Nat} (hg : X.ev g = .own t0 (t0, 3) 4 (.acc ⟨ta4, .write .weak (32 * b)⟩))
    {t : Th fill out} {r : E} {va : Val} (hr : X.ev r = .own t (t, bp 0 t.2 + 1) 0 (.acc ⟨ta4, .read .weak .ret va⟩)) :
    va = .num (32 * b) := by
  classical
  have hbw := bar_word hA hT hx hd
  obtain ⟨name, -, -, hn, -⟩ := id hx
  have hpos : ∀ {e : E} {t : Th fill out} {i k : Nat} {y : Ev Loc}, X.ev e = .own t (t, i) k y →
      i < bp 0 t.2 + 2 → ∃ j, (i, k, j, y) ∈ positions (runs t) := fun he hi => by
    obtain ⟨i', j, hr', -, hj⟩ := Prog.own_name hn he
    obtain rfl := (Prod.mk.inj hr').2
    exact ⟨j, run_of_issued hT hj hi⟩
  obtain ⟨j1, hp1⟩ := hpos hr (by omega)
  have hlt := (positions_prefix (List.prefix_refl _) hp1).2
  obtain ⟨-, bw, w, -, -, hbw'⟩ := bar_at hA hT hx hd h t (m := 0) (by norm_num) (by omega)
  obtain ⟨a0, ha0, hr0⟩ := arr_at hA hT hx hd h (m := 0) (by norm_num) ⟨_, _, _, hbw'⟩ t0 (.inl rfl)
  have hbp0 : bp 0 t0.2 = 13 := by simp [bp, o0, h00]
  rw [hbp0] at ha0
  -- lane 0's run passed its first arrival (record 14), so its allocation, whose wait answered on a Tensor Memory state
  -- the unit fits: `b < 16`
  obtain ⟨k0, s0, hs0⟩ := hA t0
  rw [h00] at hs0
  obtain ⟨j', hp'⟩ := hpos ha0 (by omega)
  have h14 := (positions_prefix (List.prefix_refl _) hp').2
  have hone : ∀ {w' : E} {b' : Nat}, X.ev w' = .own t0 (t0, 3) 4 (.acc ⟨ta4, .write .weak (32 * b')⟩) → w' = g :=
    fun hw'' => own_unique hA hT hx hw'' hg (by omega) 0 fun jj z hz _ => by
      simp only [Shape, Shape0, Shape1, SyncEv, BarEv, o0, h00, ↓reduceIte] at hz
      cases_type* Or And Exists <;> omega
  obtain ⟨b', v, -, -, hfit, -, h42, -, h44⟩ := run_alloc hs0 hp' (by norm_num)
  obtain ⟨g2, hg2⟩ := hx.own_event ((ownAt_prefix fun t => (hT t).1).1 (ownAt_of_mem h42))
  obtain ⟨g4, hg4⟩ := hx.own_event ((ownAt_prefix fun t => (hT t).1).1 (ownAt_of_mem h44))
  obtain rfl := (hone hg4).symm
  obtain rfl : b = b' := by rw [hg4] at hg; simp at hg; omega
  have hans := h.blocks_answers hg2 rfl
  have hb : b < 16 := by
    cases v <;> simp [Op.answers, Cond.eval, Val.fits, TmemState.fits, allocUnits, tmemCols, unitCols] at hans hfit; omega
  have hc : X.Cause g r := hbw.publish h ⟨_, _, _, ha0⟩ ⟨_, _, _, hbw'⟩ hr0.le
    (hx.access_order hg ha0 (.inl (by norm_num))) (hx.access_order hbw' hr (.inl (by omega)))
    (proxy_own hg) (proxy_own hr)
  have hrd : X.Reads r := by simp [Exec.Reads, Exec.acc?, hr, Op.reads]
  have hfp : X.fp g = X.fp r := by simp [Exec.fp, hg, hr, Ev.fp]
  have hlast : ∀ w', X.Writes w' → X.Overlap w' r → ¬X.IsInit w' → w' ≠ g → w' ≠ r → X.Cause w' g ∨ X.Cause r w' := by
    intro w' hw' ⟨l, hl', hlr⟩ hwi hne _
    have hl4 : l ∈ ta4 := by simpa [Exec.In, Exec.fp, hr, Ev.fp] using hlr
    obtain ⟨t', b', ht', hw''⟩ := ta4_writer hA hT hx hd hw' hwi hl' hl4
    obtain rfl : t' = t0 := KLaunch.line_th_eq (by omega)
    exact absurd (hone hw'') hne
  have hall : ∀ l, X.In r l → X.rf g l r := fun l hl => by
    obtain ⟨w, hrf⟩ := h.wf.rf_total r l hrd hl
    obtain rfl := LemLast.reads_last h hrf (not_init_own hr) (not_nc_acc hr)
      (by simp [Exec.Writes, Exec.acc?, hg, Op.writes]) (show l ∈ X.fp g from hfp ▸ hl) (not_init_own hg)
      (fun he => by rw [he, hr] at hg; simp at hg) hc fun w' hw' hl' => hlast w' hw' ⟨l, hl', hl⟩
    exact hrf
  have hk : ∀ l ∈ X.fp r, (X.space l).bits = 8 := fun l hl => by
    simp only [Exec.fp, hr, Ev.fp, ta4, List.mem_map] at hl
    obtain ⟨_, _, rfl⟩ := hl
    rw [hx.space]; rfl
  have hlen : (X.fp r).length = 4 := by simp [Exec.fp, hr, Ev.fp, ta4]
  rcases h.wf.rv_wf r hrd with ⟨ho,w,l,hw,hv⟩ | ⟨⟨n,hn',hnb⟩,hsl⟩
  · rw [hv, h.wf.rf_unique w g l r hw (hall l (h.wf.rf_wf w l r hw).2.2.2)] at ho
    simp [Exec.wv, Exec.acc?, hg, Val.obj] at ho
  rw [show va = X.rv r by simp [Exec.rv, Exec.acc?, hr, Op.rv?], hn']
  refine congrArg Val.num ?_
  rw [width_sum hk, hlen] at hnb
  refine num_eq_of_parts (k := 8) (len := 4) hnb (by omega) fun i hi => ?_
  have hi' : i < (X.fp r).length := by omega
  have hl : (X.fp r)[i]? = some (X.fp r)[i] := List.getElem?_eq_getElem hi'
  have h8 := hk _ (List.getElem_mem hi')
  have := (hsl g (X.fp r)[i] (hall _ (List.getElem_mem hi'))).2 i i (bits (32 * b) (8 * i) 8) hl (by rw [hfp]; exact hl)
    (by simp [Exec.wv, Exec.acc?, hg, h8, Val.part])
  rwa [hn', h8, Val.part, Option.some.injEq] at this

/-- **A parameter's byte has no write but its initial one**: no run's access writes it (`Shape`: the kernel's one global
access, the output store, writes an allocation's bytes, `KDecoded.Is.global_byte`), no record past a run (`TailRec`),
no unit (`unit_quiet`). -/
theorem param_init (hd : decodeKernelText text = .ok d) {w : E} {nm : String} {jj : Nat}
    (hw : X.Writes w) (hl : X.In w (.byte nm none jj)) : X.IsInit w := by
  have hD := KDecoded.is_of decoded hd
  by_contra hi
  cases hev : X.ev w with
  | init l v => exact hi ⟨l, v, hev⟩
  | own t r k y =>
    obtain ⟨name, -, -, hn, -⟩ := id hx
    obtain ⟨i, j, rfl, -, hj⟩ := Prog.own_name hn hev
    rcases pos_cases hA hT hj with ⟨-, hsh⟩ | ⟨r, -, -, hy, htr, -⟩
    · clear hd
      simp only [Exec.In, Exec.fp, Exec.Writes, Exec.acc?, hev] at hl hw
      simp only [Shape, Shape0, Shape1, SyncEv, BarEv] at hsh
      cases_type* Or And Exists
      all_goals subst_vars
      all_goals first
        | (simp [Ev.fp, Op.mapR, Op.writes, full8, ta4, tile4, tileB, KLaunch.env, Front.threadEnv] at hl hw; done)
        | (exact absurd (span_cells ‹_› _ (by simpa [Ev.fp] using hl)) (by rintro ⟨_, _, _, hc⟩; cases hc))
        | (exact absurd (hD.global_byte _ _ _ ‹_› (by simpa [Ev.fp] using hl))
            (by rintro ⟨_, _, _, _, _, _, he⟩; cases he))
    · obtain ⟨b, rfl⟩ : ∃ b, y = .acc b := by
        cases y <;> first | exact ⟨_, rfl⟩ | simp [Exec.Writes, Exec.acc?, hev] at hw
      have hw' : b.op.writes = true := by simpa [Exec.Writes, Exec.acc?, hev, Warp.writes_mapR] using hw
      have hl' : Loc.byte nm none jj ∈ b.fp := by simpa [Exec.In, Exec.fp, hev, Ev.fp] using hl
      exact (htr.1 k j b hy).2 hw' _ hl' (.inr ⟨nm, jj, rfl⟩)
  | unit i b =>
    have hw' : b.op.writes = true := by simpa [Exec.Writes, Exec.acc?, hev] using hw
    have hl' : Loc.byte nm none jj ∈ b.fp := by simpa [Exec.In, Exec.fp, hev] using hl
    exact (unit_quiet hA hT hx hd hev).2 hw' _ hl' (.inr ⟨nm, jj, rfl⟩)


/-- **A parameter load returns its argument**: its bytes have no write but their initial ones (`param_init`), each the
argument `a`'s byte (`hinit`), so the load returns `a` (`load_of_inits`). -/
theorem param_num (hd : decodeKernelText text = .ok d) (h : X.Admitted) {t : Th fill out} {r : E} {i : Nat}
    {ps : List Loc} {v : Val} {a : Nat} (hr : X.ev r = .own t (t, i) 0 (.acc ⟨ps, .read .weak .ret v⟩))
    (hps : ∀ l ∈ ps, ∃ nm jj, l = .byte nm none jj)
    (hinit : ∀ j l, ps[j]? = some l → (launch fill out).init d l = .num (a / 256 ^ j % 256)) :
    ∃ y, v = .num y ∧ y % 256 ^ ps.length = a % 256 ^ ps.length :=
  load_of_inits hx.upTo h hr hinit fun w l hrf => by
    obtain ⟨hw, -, hwl, hrl⟩ := h.wf.rf_wf w l r hrf
    obtain ⟨nm, jj, rfl⟩ := hps l (by simpa [Exec.In, Exec.fp, hr, Ev.fp] using hrl)
    exact param_init hA hT hx hd hw hwl

/-- **The output pointer's load returns the output address** (record `19 + o0 t`, `param_num`). -/
theorem out_num (hd : decodeKernelText text = .ok d) (h : X.Admitted) {t : Th fill out} {r : E} {i : Nat} {q : Val}
    {n : Nat} (hr : X.ev r = .own t (t, i) 0 (.acc ⟨p8, .read .weak .ret q⟩)) (hq : Loaded 8 q n) :
    n = out.base % 2 ^ 64 := by
  obtain ⟨y, rfl, hy⟩ := param_num hA hT hx hd h hr (a := out.base)
    (fun l hl => by simp only [p8, List.mem_map] at hl; obtain ⟨jj, -, rfl⟩ := hl; exact ⟨_, jj, rfl⟩)
    (KLaunch.init_locs (q := params[0]) (k := 8)
      (by rw [(KDecoded.is_of decoded hd).params]; simp [params, launch, KLaunch.line]))
  rw [show p8.length = 8 from rfl, show (256 : Nat) ^ 8 = 2 ^ 64 by norm_num] at hy
  rw [show n = y % 2 ^ 64 from hq, hy]

end Issued

section Exec

variable {d : KDecoded} {fill : Nat} {out : Alloc} {runs : Th fill out → List (StepOut Loc)}
  (hA : ∀ th, ∃ k s, ann ((launch fill out).env d th.1 th.2) th.2 k s (runs th))
  {E : Type} {X : Exec (ids (Th fill out) Nat Nat Loc) E} (hx : ((launch fill out).prog d).Executes runs X)
include hA hx

/-- **A write of the block's byte `jb`**: the store of warp-0 lane `jb / 4` to its word (record 9). -/
theorem tile_writer {w : E} {jb : Nat} (hw : X.Writes w) (hi : ¬X.IsInit w) (hl : X.In w (tileB jb)) :
    ∃ (t : Th fill out) (n : Nat), (t.2 : Nat) < 32 ∧ (t.2 : Nat) = jb / 4 ∧
      X.ev w = .own t (t, 8) 0 (.acc ⟨tile4 t.2, .write .weak n⟩) := by
  cases hev : X.ev w with
  | init l v => exact absurd ⟨l, v, hev⟩ hi
  | own t r k y =>
    simp only [Exec.In, Exec.fp, Exec.Writes, Exec.acc?, hev] at hl hw
    obtain ⟨i, j, rfl, -, hsh⟩ := own_shape hA hx hev
    simp only [Shape, Shape0, Shape1, SyncEv, BarEv] at hsh
    cases_type* Or And Exists
    all_goals subst_vars
    all_goals first
      | (simp [Ev.fp, Op.mapR, Op.writes, full8, ta4, tileB, q4, p8, KLaunch.env, Front.threadEnv] at hl hw; done)
      | (exact absurd (KLaunch.bytes_plain _ _ _ _ _ _ _ ‹_› _ (by simpa [Ev.fp] using hl)) (by simp [tileB]))
      | (exact absurd (span_cells ‹_› _ (by simpa [Ev.fp] using hl)) (by simp [tileB]))
      | (refine ⟨t, _, by omega, ?_, rfl⟩
         simp only [Ev.fp, tile4, tileB, List.mem_map, List.mem_range, Loc.byte.injEq, true_and] at hl
         obtain ⟨jj, hjj, rfl⟩ := hl
         omega)
  | unit i b =>
    simp only [Exec.In, Exec.fp, Exec.Writes, Exec.acc?, hev] at hl hw
    obtain ⟨t, n, x, hxi, ⟨-, rfl, a, rd, ds, vs, ws, hok, -, ⟨p, -, rfl⟩ | ⟨-, rfl⟩⟩ | ⟨h32, rfl, v, rfl⟩ |
      ⟨-, -, a, ls, x', m, -, -, l, -, rfl⟩⟩ := unit_shape hA hx hev
    · simp [Op.writes] at hw
    · obtain ⟨-, -, -, -, hds, -⟩ := hok
      obtain ⟨c', ln, col, hc⟩ := mmaCells_cells hds _ hl
      simp [tileB] at hc
    · simp [Access.signal, full8, tileB] at hl
    · simp [Op.writes] at hw

/-- **A warp-0 lane's store of its block word is caused before the multiply's read of the block**: the store (record
9) reaches the lane's proxy fence (record 10), a fence of the read's shared bytes in its CTA (`Exec.ProxyFence.shared`),
and the fence reaches the lane's first arrival (record `bp 0 t`, made where thread 32 waited,
`arr_at`), with which thread 32's first wait synchronizes (`BarWord.sync`); the wait reaches thread 32's after-fence (record 9) and the multiply's issue (record
16), whose read is the asynchronous proxy's (`Exec.proxy`): one crossing on the path (`Exec.ProxyPreserved.cross`). -/
theorem tile_cause (hd : decodeKernelText text = .ok d) (h : X.Admitted) {t : Th fill out} (ht : (t.2 : Nat) < 32)
    {st : E} {n : Nat} (hst : X.ev st = .own t (t, 8) 0 (.acc ⟨tile4 t.2, .write .weak n⟩))
    {t32 : Th fill out} (h32 : (t32.2 : Nat) = 32) {j y : E} {a : Nat} {fp : List Loc} {op : AsyncOperand} {v : Val}
    (hj : X.ev j = .own t32 (t32, 15) 0 (.issue (.mma a (128, 8))))
    (hy : X.ev y = .unit j ⟨fp, .read .weak (.feed op) v⟩) (hfp : ∀ l ∈ fp, ∃ jb < 128, l = tileB jb) :
    X.Cause st y := by
  classical
  have hro : X.ro = fun a b => a.1 = b.1 ∧ a.2 < b.2 := by obtain ⟨-, -, -, -, hro, -⟩ := hx; exact hro
  have hct : ∀ t : Th fill out, X.cta t = 0 := fun t => by
    obtain ⟨-, -, -, -, -, hcta, -⟩ := hx; rw [hcta]; exact KLaunch.one_cta t
  have hbw := bar_word hA (fun _ => .refl) hx hd
  -- thread 32's first wait and after-fence
  have h16 := hx.upTo.own_lt hj
  obtain ⟨-, bw, w, -, -, hbw'⟩ := bar_at hA (fun _ => .refl) hx hd h t32 (m := 0) (by norm_num)
    (by rw [show bp 0 t32.2 = 3 by simp [bp, h32]]; omega)
  obtain ⟨k32, s32, hs32⟩ := hA t32
  obtain ⟨f32, hf32⟩ := hx.own_event (ownAt_of_mem ((run_has hs32).1 h32 (by omega)))
  -- the lane's first arrival and proxy fence
  obtain ⟨a1, ha1, hr1⟩ := arr_at hA (fun _ => .refl) hx hd h (m := 0) (by norm_num) ⟨_, _, _, hbw'⟩ t (.inr rfl)
  have hbp : bp 0 t.2 = 12 + o0 t.2 := by simp [bp, ht]
  rw [hbp] at ha1
  have h13 := hx.upTo.own_lt ha1
  obtain ⟨k, s, hs⟩ := hA t
  obtain ⟨-, -, -, -, -, hfm⟩ := run_tile hs ht (by omega)
  obtain ⟨f, hf⟩ := hx.own_event (ownAt_of_mem hfm)
  have hbp32 : bp 0 t32.2 = 3 := by simp [bp, h32]
  rw [hbp32] at hbw'
  have hsync := hbw.sync h ⟨_, _, _, ha1⟩ ⟨_, _, _, hbw'⟩ hr1.le
  have hbase : X.BasePath f j :=
    .tail (.tail (.tail (.single (CausalPo.edge (.of (Prog.po_own hro hf ha1 (.inl (by omega)))
        (by simp [Exec.tcgen05, hf, ha1]) (Exec.allocator_fence hf))))
      (hsync.edge (not_restrictedFence_acc ha1) (not_restrictedFence_acc hbw')))
      (CausalPo.edge (.of (Prog.po_own hro hbw' hf32 (.inl (by norm_num)))
        (by simp [Exec.tcAfterFence, hf32]) (Exec.allocator_read hbw'))))
      (CausalPo.edge (.of (Prog.po_own hro hf32 hj (.inl (by norm_num)))
        (by simp [Exec.tcgen05, hf32, hj, AsyncOp.tcgen05, AsyncOp.committed]) (Exec.allocator_fence hf32)))
  have hsh : ∀ jb, X.space (tileB jb) = .shared ∧ X.home (tileB jb) = 0 := fun jb => by
    obtain ⟨-, -, -, -, -, -, -, hsp, hhome, -⟩ := hx
    rw [hsp, hhome]; simp [KLaunch.prog, tileB, Loc.home, Vars.spaceOf]
  obtain rfl : op = .src := by
    obtain ⟨t', _, _, hxi, ⟨-, -, _, rd, _, _, _, hok, -, ⟨p, hp, hb⟩ | ⟨-, hb⟩⟩ | ⟨-, -, _, hb⟩ |
      ⟨-, hn, _, _, _, _, -, -, _, -, -⟩⟩ := unit_shape hA hx hy
    · obtain ⟨-, -, -, hrd, -⟩ := hok
      rw [KLaunch.line_cta t'.1] at hrd
      obtain ⟨as, bs, rfl, -⟩ := mma_reads_at hd hrd
      rcases List.mem_pair.mp (List.of_mem_zip hp).1 with h | h <;> rw [h] at hb <;> cases hb <;> rfl
    · simp at hb
    · simp [Access.signal] at hb
    · simp only [hj, Event.own.injEq, Prod.mk.injEq] at hxi
      omega
  have hpy : X.proxy y = .async := by
    have hall : fp.all (X.space · != .tmem) = true := List.all_eq_true.2 fun l hl => by
      obtain ⟨jb, -, rfl⟩ := hfp l hl
      simp [(hsh jb).1]
    simp [Exec.proxy, hy, Exec.asyncOp, hj, AsyncOp.asyncProxy, AsyncOp.tcgen05, AsyncOp.committed, Op.operand?, Op.obj,
      hall]
  have hcov : X.ProxyFence f f y := by
    have hcf : X.ctaOf f = 0 := by simp [Exec.ctaOf, Exec.thOf, hf, hct]
    refine .shared hf hpy ?_ fun l hl => ?_
    · simp only [Exec.ctaOf, Exec.thOf, hy, hj, hf, hct]
      cases h' : fp.find? (X.space · = .shared) with
      | none => rfl
      | some l => obtain ⟨jb, -, rfl⟩ := hfp l (List.mem_of_find?_eq_some h'); exact (hsh jb).2
    · obtain ⟨jb, -, rfl⟩ := hfp l (by simpa [Exec.In, Exec.fp, hy] using hl)
      exact ⟨(hsh jb).1, (hsh jb).2.trans hcf.symm⟩
  have hsf : X.BasePath st f :=
    .single (CausalPo.edge (.of (Prog.po_own hro hst hf (.inl (by norm_num))) (by simp [Exec.tcgen05, hst, hf])
      (Exec.not_allocator (by simp [Exec.tcgen05, hst]))))
  exact .inl (.cross (fun he => by subst he; rw [hy] at hst; cases hst) hsf.reach (.inl (proxy_own hst)) (.inr hcov)
    (hbase.trans (Exec.IssueEdge.base ⟨Exec.obj_unit hy, by simp [Exec.issueOf, hy]⟩)))

/-- **The multiply reads each byte of the block from its lane's store**: the byte `jb`'s only write is warp-0 lane
`jb / 4`'s store (`tile_writer`), caused before the read (`tile_cause`), which so reads it (`Exec.rf_between`). -/
theorem tile_rf (hd : decodeKernelText text = .ok d) (h : X.Admitted) {t32 : Th fill out} (h32 : (t32.2 : Nat) = 32)
    {j y : E} {a : Nat} {fp : List Loc} {op : AsyncOperand} {v : Val}
    (hj : X.ev j = .own t32 (t32, 15) 0 (.issue (.mma a (128, 8))))
    (hy : X.ev y = .unit j ⟨fp, .read .weak (.feed op) v⟩) (hfp : ∀ l ∈ fp, ∃ jb < 128, l = tileB jb)
    {jb : Nat} (hl : tileB jb ∈ fp) {t : Th fill out} (ht : (t.2 : Nat) = jb / 4) {st : E} {n : Nat}
    (hst : X.ev st = .own t (t, 8) 0 (.acc ⟨tile4 t.2, .write .weak n⟩)) : X.rf st (tileB jb) y := by
  have ht32 : (t.2 : Nat) < 32 := by
    obtain ⟨jb', hjb', hjj⟩ := hfp _ hl
    obtain rfl : jb = jb' := by simpa [tileB] using hjj
    omega
  refine Exec.rf_between h (by simp [Exec.Reads, Exec.acc?, hy, Op.reads]) (by simpa [Exec.In, Exec.fp, hy] using hl)
    (fun ⟨_, _, h'⟩ => by rw [hy] at h'; cases h') (fun ⟨_, _, _, _, _, h'⟩ => by rw [hy] at h'; cases h')
    (by simp [Exec.Writes, Exec.acc?, hst, Op.mapR, Op.writes]) ?_ (not_init_own hst)
    (fun he => by subst he; rw [hy] at hst; cases hst) (tile_cause hA hx hd h ht32 hst h32 hj hy hfp) ?_
  · simp only [Exec.In, Exec.fp, hst, Ev.fp, tile4, tileB, List.mem_map, List.mem_range, Loc.byte.injEq, true_and]
    exact ⟨jb % 4, Nat.mod_lt _ (by norm_num), by omega⟩
  · intro w' hw' hwl hwi hne
    obtain ⟨t', n', -, ht', hw''⟩ := tile_writer hA hx hw' hwi hwl
    obtain rfl : t' = t := KLaunch.line_th_eq (by omega)
    exact absurd (own_unique hA (fun _ => .refl) hx hw'' hst (hx.upTo.own_lt hw'') 0 fun jj z hz _ => by
      simp only [Shape, Shape0, Shape1, SyncEv, BarEv] at hz
      unfold o0 o32 at hz
      split_ifs at hz <;> cases_type* Or And Exists <;> omega) hne

/-- **The fill load returns the fill word** (record 5, `param_num`). -/
theorem fill_num (hd : decodeKernelText text = .ok d) (h : X.Admitted) {t : Th fill out} {r : E} {q : Val} {n : Nat}
    (hr : X.ev r = .own t (t, 4) 0 (.acc ⟨q4, .read .weak .ret q⟩)) (hq : Loaded 4 q n) : n = fill % 2 ^ 32 := by
  obtain ⟨y, rfl, hy⟩ := param_num hA (fun _ => .refl) hx hd h hr (a := fill)
    (fun l hl => by simp only [q4, List.mem_map] at hl; obtain ⟨jj, -, rfl⟩ := hl; exact ⟨_, jj, rfl⟩)
    (KLaunch.init_locs (q := params[1]) (k := 4)
      (by rw [(KDecoded.is_of decoded hd).params]; simp [params, launch, KLaunch.line]))
  rw [show q4.length = 4 from rfl, show (256 : Nat) ^ 4 = 2 ^ 32 by norm_num] at hy
  rw [show n = y % 2 ^ 32 from hq, hy]

/-- **The block byte `jb`'s write the multiply reads**: lane `jb / 4`'s store (record 9) of the fill word, whose
bytes are `tile4 (jb / 4)` (`run_tile`, `fill_num`, `tile_rf`). -/
theorem tile_src (hd : decodeKernelText text = .ok d) (h : X.Admitted) {t32 : Th fill out} (h32 : (t32.2 : Nat) = 32)
    {j y : E} {a : Nat} {fp : List Loc} {op : AsyncOperand} {v : Val}
    (hj : X.ev j = .own t32 (t32, 15) 0 (.issue (.mma a (128, 8))))
    (hy : X.ev y = .unit j ⟨fp, .read .weak (.feed op) v⟩) (hfp : ∀ l ∈ fp, ∃ jb < 128, l = tileB jb)
    {jb : Nat} (hl : tileB jb ∈ fp) :
    ∃ st, X.rf st (tileB jb) y ∧ X.fp st = tile4 (jb / 4) ∧ X.wv st = .num (fill % 2 ^ 32) := by
  have hjb : jb < 128 := by
    obtain ⟨jb', hjb', hjj⟩ := hfp _ hl
    obtain rfl : jb = jb' := by simpa [tileB] using hjj
    exact hjb'
  let t : Th fill out := (⟨0, by simp [KLaunch.nctas, KLaunch.line]⟩,
    ⟨jb / 4, by simp only [KLaunch.nthreads, PTX.vol, KLaunch.line]; omega⟩)
  have h16 := hx.upTo.own_lt hj
  obtain ⟨-, bw, w, -, -, hbw'⟩ := bar_at hA (fun _ => .refl) hx hd h t32 (m := 0) (by norm_num)
    (by rw [show bp 0 t32.2 = 3 by simp [bp, h32]]; omega)
  obtain ⟨a1, ha1, -⟩ := arr_at hA (fun _ => .refl) hx hd h (m := 0) (by norm_num) ⟨_, _, _, hbw'⟩ t (.inr rfl)
  have h13 := hx.upTo.own_lt ha1
  have ht : (t.2 : Nat) < 32 := by show jb / 4 < 32; omega
  simp only [bp, ht, ↓reduceIte] at h13
  obtain ⟨k, s, hs⟩ := hA t
  obtain ⟨q, n, hq, hq5, hst9, -⟩ := run_tile hs ht (by omega)
  obtain ⟨r5, hr5⟩ := hx.own_event (ownAt_of_mem hq5)
  obtain ⟨st, hst⟩ := hx.own_event (ownAt_of_mem hst9)
  have hn : n = fill % 2 ^ 32 := fill_num hA hx hd h hr5 hq
  refine ⟨st, tile_rf hA hx hd h h32 hj hy hfp hl rfl hst, by simp [Exec.fp, hst, Ev.fp]; rfl, ?_⟩
  simp [Exec.wv, Exec.acc?, hst, Op.mapR, hn]

/-- **The multiply's block reads return the fill word's bytes**: the read's byte `i`, the block's byte `jb`, it reads
from lane `jb / 4`'s store of the fill word (`tile_src`), whose byte `jb mod 4` it so is (`Exec.Returns`). -/
theorem tile_val (hd : decodeKernelText text = .ok d) (h : X.Admitted) {t32 : Th fill out} (h32 : (t32.2 : Nat) = 32)
    {j y : E} {a : Nat} {fp : List Loc} {op : AsyncOperand} {v : Val}
    (hj : X.ev j = .own t32 (t32, 15) 0 (.issue (.mma a (128, 8))))
    (hy : X.ev y = .unit j ⟨fp, .read .weak (.feed op) v⟩) (hfp : ∀ l ∈ fp, ∃ jb < 128, l = tileB jb) :
    ∃ n, v = .num n ∧ ∀ i jb, fp[i]? = some (tileB jb) → n / 256 ^ i % 256 = fill / 256 ^ (jb % 4) % 256 := by
  have hrd : X.Reads y := by simp [Exec.Reads, Exec.acc?, hy, Op.reads]
  have hyi : ¬X.IsInit y := fun ⟨_, _, h'⟩ => by rw [hy] at h'; cases h'
  have hrv : X.rv y = v := by simp [Exec.rv, Exec.acc?, hy, Op.rv?]
  have hret := h.wf.rv_wf y hrd
  rw [hrv] at hret
  have hnobj : ∀ w l, X.rf w l y → (X.wv w).obj = false := fun w l hrf => by
    obtain ⟨-, -, -, hrl⟩ := h.wf.rf_wf w l y hrf
    have hl : l ∈ fp := by simpa [Exec.In, Exec.fp, hy] using hrl
    obtain ⟨jb, -, rfl⟩ := hfp l hl
    obtain ⟨st, hrf', -, hwv⟩ := tile_src hA hx hd h h32 hj hy hfp hl
    rw [h.wf.rf_unique w st _ y hrf hrf', hwv]
    rfl
  rcases hret with ⟨ho,a,m,ha,hv⟩ | ⟨⟨n,rfl,-⟩,hbytes⟩
  · rw [hv, hnobj a m ha] at ho; cases ho
  refine ⟨n, rfl, fun i jb hi => ?_⟩
  have hl : tileB jb ∈ fp := List.mem_of_getElem? hi
  obtain ⟨st, hrf, hfst, hwv⟩ := tile_src hA hx hd h h32 hj hy hfp hl
  have hbits : (X.space (tileB jb)).bits = 8 := by rw [hx.space]; rfl
  have hj4 : (X.fp st)[jb % 4]? = some (tileB jb) := by
    rw [hfst]
    simp only [tile4, tileB, List.getElem?_map, List.getElem?_range (Nat.mod_lt jb (by norm_num : 4 > 0)),
      Option.map_some, Option.some.injEq, Loc.byte.injEq, true_and]
    omega
  have := (hbytes st (tileB jb) hrf).2 i (jb % 4) _ (by simpa [Exec.fp, hy] using hi) hj4
    (by rw [hbits, hwv, part_eight])
  rw [hbits, part_eight] at this
  rw [Option.some.inj this]
  have hk : jb % 4 < 4 := Nat.mod_lt _ (by norm_num)
  generalize jb % 4 = k at hk ⊢
  interval_cases k <;> simp <;> omega

/-- **A warp-0 lane's output store**, where its run reaches it: at record `23 + o0 t`, to the 4 bytes at `out + 4·t`
(`run_ld`, `out_num`). -/
theorem out_store (hd : decodeKernelText text = .ok d) (h : X.Admitted) (t : Th fill out) (ht : (t.2 : Nat) < 32)
    (hl : 24 + o0 t.2 ≤ (runs t).length) :
    ∃ st ls m, ((launch fill out).env d t.1 t.2).bytes (.sp .global) 4 4 ((out.base + t.2 * 4) % 2 ^ 64) = some ls ∧
      X.ev st = .own t (t, 23 + o0 t.2) 0 (.acc ⟨ls, .write .weak (m % 2 ^ 32)⟩) := by
  obtain ⟨k, s, hs⟩ := hA t
  obtain ⟨va, a, w, ii, u0, w0, ls0, x, m, vp, np, ls, -, -, -, hvp, hls, -, -, -, -, -, hp8, hst⟩ := run_ld hs ht hl
  obtain ⟨r, hr⟩ := hx.own_event (ownAt_of_mem hp8)
  obtain ⟨st, hst'⟩ := hx.own_event (ownAt_of_mem hst)
  have hnp : np = out.base % 2 ^ 64 := out_num hA (fun _ => .refl) hx hd h hr hvp
  refine ⟨st, ls, m, ?_, hst'⟩
  rw [← Nat.mod_add_mod, ← hnp]
  exact hls

/-- **A write of an allocation's byte**: some warp-0 lane's output store (record `23 + o0 t`). -/
theorem alloc_writer {w : E} {a o : Nat} (hw : X.Writes w) (hi : ¬X.IsInit w)
    (hl : X.In w (.heap a o)) :
    ∃ (t : Th fill out) (y : Ev Loc), (t.2 : Nat) < 32 ∧ X.ev w = .own t (t, 23 + o0 t.2) 0 y := by
  cases hev : X.ev w with
  | init l v => exact absurd ⟨l, v, hev⟩ hi
  | own t r k y =>
    simp only [Exec.In, Exec.fp, Exec.Writes, Exec.acc?, hev] at hl hw
    obtain ⟨i, j, rfl, -, hsh⟩ := own_shape hA hx hev
    simp only [Shape, Shape0, Shape1, SyncEv, BarEv] at hsh
    cases_type* Or And Exists
    all_goals subst_vars
    all_goals first
      | (simp [Ev.fp, Op.mapR, Op.writes, full8, ta4, tile4, tileB, KLaunch.env, Front.threadEnv] at hl hw; done)
      | (exact absurd (span_cells ‹_› _ (by simpa [Ev.fp] using hl)) (by rintro ⟨_, _, _, hc⟩; cases hc))
      | (exact ⟨t, _, by omega, rfl⟩)
  | unit i b =>
    simp only [Exec.In, Exec.fp, Exec.Writes, Exec.acc?, hev] at hl hw
    obtain ⟨t, n, x, hxi, ⟨-, rfl, a, rd, ds, vs, ws, hok, -, ⟨p, -, rfl⟩ | ⟨-, rfl⟩⟩ | ⟨h32, rfl, v, rfl⟩ |
      ⟨-, -, a, ls, x', m, -, -, l, -, rfl⟩⟩ := unit_shape hA hx hev
    · simp [Op.writes] at hw
    · obtain ⟨-, -, -, -, hds, -⟩ := hok
      obtain ⟨c', ln, col, hc⟩ := mmaCells_cells hds _ hl
      simp at hc
    · simp [Access.signal, full8] at hl
    · simp [Op.writes] at hw

/-- **A warp-0 lane's output store is its bytes' only write but the initial values**: any other write of one of them
is a lane's output store (`alloc_writer`) to the 4 bytes at `out + 4·t'` (`out_store`), which meet the lane's only
where `t' = t` (`KDecoded.Is.global_byte`: the launch's one allocation), so it is the store itself (`own_unique`). -/
theorem out_unique (hd : decodeKernelText text = .ok d) (h : X.Admitted) {t : Th fill out} {st : E} {ls : List Loc}
    {m : Nat} (hls : ((launch fill out).env d t.1 t.2).bytes (.sp .global) 4 4 ((out.base + t.2 * 4) % 2 ^ 64) = some ls)
    (hst : X.ev st = .own t (t, 23 + o0 t.2) 0 (.acc ⟨ls, .write .weak (m % 2 ^ 32)⟩)) :
    ∀ w, X.Writes w → ¬X.IsInit w → X.Overlap w st → w = st := by
  have hD := KDecoded.is_of decoded hd
  intro w hw hwi ⟨l, hlw, hls'⟩
  have hlst : l ∈ ls := by simpa [Exec.In, Exec.fp, hst, Ev.fp] using hls'
  obtain ⟨j, hj, a, A, hAl, hb, rfl⟩ := hD.global_byte _ _ _ hls hlst
  obtain ⟨t', y', ht', hw'⟩ := alloc_writer hA hx hw hwi hlw
  obtain ⟨st', ls', m', hls'', hst'⟩ := out_store hA hx hd h t' ht' (by have := hx.upTo.own_lt hw'; omega)
  obtain rfl : w = st' := own_unique hA (fun _ => .refl) hx hw' hst' (hx.upTo.own_lt hw') 0 fun jj z hz _ => by
    simp only [Shape, Shape0, Shape1, SyncEv, BarEv] at hz
    unfold o0 o32 at hz
    split_ifs at hz <;> cases_type* Or And Exists <;> omega
  have hlst' : Loc.heap a ((out.base + t.2 * 4) % 2 ^ 64 + j - A.base) ∈ ls' := by
    simpa [Exec.In, Exec.fp, hst', Ev.fp] using hlw
  obtain ⟨j', hj', a', A', hA', hb', he⟩ := hD.global_byte _ _ _ hls'' hlst'
  have h1 : ∀ {a : Nat} {A : Alloc}, (launch fill out).allocs[a]? = some A → a = 0 ∧ A = out := fun {a A} hA => by
    obtain ⟨ha, hA⟩ := List.getElem?_eq_some_iff.1 hA
    have ha0 : a = 0 := by simp [KLaunch.line] at ha; omega
    subst ha0
    exact ⟨rfl, by simpa [KLaunch.line] using hA.symm⟩
  obtain ⟨rfl, hAo⟩ := h1 hAl
  obtain ⟨rfl, hAo'⟩ := h1 hA'
  rw [hAo] at hb he
  rw [hAo'] at hb' he
  have he' := (Loc.heap.inj he).2
  have htt : (t.2 : Nat) = t'.2 := by
    have h64 : (t.2 : Nat) < 64 := by have := t.2.isLt; simpa [KLaunch.nthreads, KLaunch.line] using this
    have e1 := Nat.mod_add_div (out.base + t.2 * 4) (2 ^ 64)
    have e2 := Nat.mod_add_div (out.base + t'.2 * 4) (2 ^ 64)
    generalize (out.base + t.2 * 4) / 2 ^ 64 = c at e1
    generalize (out.base + t'.2 * 4) / 2 ^ 64 = c' at e2
    generalize (out.base + t.2 * 4) % 2 ^ 64 = p at e1 he' hb
    generalize (out.base + t'.2 * 4) % 2 ^ 64 = p' at e2 he' hb'
    rw [show (2 : Nat) ^ 64 = 18446744073709551616 by norm_num] at e1 e2
    rcases Nat.lt_trichotomy c c' with hc | rfl | hc <;> omega
  obtain rfl : t = t' := KLaunch.line_th_eq htt
  exact own_unique hA (fun _ => .refl) hx hw' hst (hx.upTo.own_lt hw') 0 fun jj z hz _ => by
    simp only [Shape, Shape0, Shape1, SyncEv, BarEv] at hz
    unfold o0 o32 at hz
    split_ifs at hz <;> cases_type* Or And Exists <;> omega

/-- **A warp-0 lane's output store is the last write of its bytes**: an initial write is before it (`WF.co_init`), and
there is no other (`out_unique`). -/
theorem out_last (hd : decodeKernelText text = .ok d) (h : X.Admitted) {t : Th fill out} {st : E} {ls : List Loc}
    {m : Nat} (hls : ((launch fill out).env d t.1 t.2).bytes (.sp .global) 4 4 ((out.base + t.2 * 4) % 2 ^ 64) = some ls)
    (hst : X.ev st = .own t (t, 23 + o0 t.2) 0 (.acc ⟨ls, .write .weak (m % 2 ^ 32)⟩)) :
    ∀ w, X.Writes w → X.Overlap w st → w ≠ st → X.co w st := by
  intro w hw ho hne
  by_cases hwi : X.IsInit w
  · exact h.wf.co_init w st hwi (by simp [Exec.Writes, Exec.acc?, hst, Op.mapR, Op.writes]) ho hne
  · exact absurd (out_unique hA hx hd h hls hst w hw hwi ho) hne

/-- **A warp-0 lane's `tcgen05.ld` returns D's word at its cell, where its cell is D's `jj`th** (`hl`; `lane_cell`
gives it at `jj = 8·t`, joined in `output`): it reads its cell from the multiply's one write of D (`lane_rf`), whose
32 bits at the cell's index in D's cells are the word there (`bits_pack`), so the load's low 32 bits are that word
(`Exec.Returns`). -/
theorem lane_val (hd : decodeKernelText text = .ok d) (h : X.Admitted) {i0 : E} {t0 : Th fill out}
    (hi0 : X.ev i0 = .own t0 (t0, 12) 0 (.acc ⟨full8, .fresh c1⟩)) (h00 : (t0.2 : Nat) = 0)
    {t32 : Th fill out} (h32 : (t32.2 : Nat) = 32) {j x ic sg : E} {a : Nat} {ds : List Loc} {ws : List Nat}
    {v' : Val} (hj : X.ev j = .own t32 (t32, 15) 0 (.issue (.mma a (128, 8))))
    (hxw : X.ev x = .unit j ⟨ds, .write .weak (ws.foldr (fun w acc => w + 2 ^ 32 * acc) 0)⟩)
    (hws : ∀ w ∈ ws, w < 2 ^ 32)
    (hic : X.ev ic = .own t32 (t32, 16) 0 (.issue .commit)) (hsg : X.ev sg = .unit ic (.signal full8 (.mb 1 0) v'))
    {t : Th fill out} (ht : (t.2 : Nat) < 32) {q f i y : E} {w v : Val}
    (hq : X.ev q = .own t (t, 15 + o0 t.2) 1 (.acc ⟨full8, .read (.strong .acquire .cta) (.wait (.parity false)) w⟩))
    (hf : X.ev f = .own t (t, 16 + o0 t.2) 0 (.fence .tcAfter))
    (hi : X.ev i = .own t (t, 17 + o0 t.2) 0 (.issue .tcLd)) {l : Loc} (hcell : ∃ c ln col, l = .cell c ln col)
    (hy : X.ev y = .unit i ⟨[l], .read .weak (.feed .tmem) v⟩) {jj wj : Nat} (hl : ds[jj]? = some l)
    (hwj : ws[jj]? = some wj) : ∃ n, v = .num n ∧ n % 2 ^ 32 = wj := by
  have hrf := lane_rf hA hx hd h hi0 h00 h32 hj hxw (List.mem_of_getElem? hl) hcell hic hsg ht hq hf hi hy
  have hrd : X.Reads y := by simp [Exec.Reads, Exec.acc?, hy, Op.reads]
  have hyi : ¬X.IsInit y := fun ⟨_, _, h'⟩ => by rw [hy] at h'; cases h'
  have hrv : X.rv y = v := by simp [Exec.rv, Exec.acc?, hy, Op.rv?]
  have hret := h.wf.rv_wf y hrd
  rw [hrv] at hret
  have hwv : X.wv x = .num (ws.foldr (fun w acc => w + 2 ^ 32 * acc) 0) := by simp [Exec.wv, Exec.acc?, hxw]
  have hnobj : ∀ w l', X.rf w l' y → (X.wv w).obj = false := fun w l' hrf' => by
    obtain ⟨-, -, -, hrl⟩ := h.wf.rf_wf w l' y hrf'
    have hl' : l' = l := by simpa [Exec.In, Exec.fp, hy] using hrl
    subst hl'
    rw [h.wf.rf_unique w x _ y hrf' hrf, hwv]
    rfl
  rcases hret with ⟨ho,a,m,ha,hv⟩ | ⟨⟨n,rfl,-⟩,hbytes⟩
  · rw [hv, hnobj a m ha] at ho; cases ho
  have htm : X.space l = .tmem := by obtain ⟨c, ln, col, rfl⟩ := hcell; rw [hx.space]; rfl
  have := (hbytes x l hrf).2 0 jj wj (by simp [Exec.fp, hy]) (by simpa [Exec.fp, hxw] using hl)
    (by rw [htm, hwv]; exact congrArg some (bits_pack ws hws jj wj hwj))
  rw [htm] at this
  exact ⟨n, rfl, by simpa [Val.part, bits, Space.bits] using this⟩

/-- **A lane's `tcgen05.ld` unit read**, from its record: of its cell, issued by the load. -/
theorem ld_event {t : Th fill out} {n : Nat} {env : Env Reg Loc} {a : Nat} {ii : Offers} {u0 w0 : Val} {l : Loc}
    {xv : Val} {m : Nat} (hr : (runs t)[n]? = some (tld env a ii u0 w0 [l] xv m))
    (hix : ownAt runs t n 0 0 = some (.issue .tcLd)) :
    ∃ y i, X.ev y = .unit i ⟨[l], .read .weak (.feed .tmem) xv⟩ ∧ X.ev i = .own t (t, n) 0 (.issue .tcLd) := by
  obtain ⟨y, i, ⟨fp, op⟩, hy, hi, nm, hb⟩ := hx.unit_event hr (u := 0) (j := 0)
    (b0 := ⟨[l], .read .weak (.feed .tmem) xv⟩) (by simp [tld, tldU]) hix
  refine ⟨y, i, ?_, hi⟩
  rw [hy]
  cases op <;> simp_all [Op.mapR]

/-- **The multiply's write of D**, from thread 32's record: of D's cells, issued by the multiply. -/
theorem mma_event {t : Th fill out} {a : Nat} {rd : List (List Loc × AsyncOperand)} {ds : List Loc} {vs : List Val}
    {ws : List Nat} (hr : (runs t)[15]? = some (mmaR a rd ds vs ws))
    (hix : ownAt runs t 15 0 0 = some (.issue (.mma (a % 2 ^ 32) (128, 8)))) (hds : ds ≠ []) :
    ∃ x j, X.ev x = .unit j ⟨ds, .write .weak (ws.foldr (fun w acc => w + 2 ^ 32 * acc) 0)⟩ ∧
      X.ev j = .own t (t, 15) 0 (.issue (.mma (a % 2 ^ 32) (128, 8))) := by
  have he : ds.isEmpty = false := by cases ds <;> simp_all
  have hb : ((mmaR a rd ds vs ws).unit[0]?).bind (·[(rd.zip vs).length]?) =
      some ⟨ds, .write .weak (ws.foldr (fun w acc => w + 2 ^ 32 * acc) 0)⟩ := by
    simp [mmaR, he, List.getElem?_append_right]
  obtain ⟨x, j, ⟨fp, op⟩, hxe, hj, nm, hbb⟩ := hx.unit_event hr hb hix
  refine ⟨x, j, ?_, hj⟩
  rw [hxe]
  cases op <;> simp_all [Op.mapR]

/-- **The multiply's reads**, from thread 32's record: each of A's and B's, issued by the multiply. -/
theorem mma_read_event {t : Th fill out} {a : Nat} {rd : List (List Loc × AsyncOperand)} {ds : List Loc} {vs : List Val}
    {ws : List Nat} (hr : (runs t)[15]? = some (mmaR a rd ds vs ws))
    (hix : ownAt runs t 15 0 0 = some (.issue (.mma (a % 2 ^ 32) (128, 8)))) {k : Nat} {fp : List Loc}
    {op : AsyncOperand} {v : Val} (hk : (rd.zip vs)[k]? = some ((fp, op), v)) :
    ∃ y j, X.ev y = .unit j ⟨fp, .read .weak (.feed op) v⟩ ∧
      X.ev j = .own t (t, 15) 0 (.issue (.mma (a % 2 ^ 32) (128, 8))) := by
  have hlt : k < (rd.zip vs).length := (List.getElem?_eq_some_iff.1 hk).1
  have hb : ((mmaR a rd ds vs ws).unit[0]?).bind (·[k]?) = some ⟨fp, .read .weak (.feed op) v⟩ := by
    simp only [mmaR, List.getElem?_cons_zero, Option.bind_some]
    rw [List.getElem?_append_left (by rw [List.length_map]; exact hlt), List.getElem?_map, hk]
    rfl
  obtain ⟨y, j, ⟨fp', op'⟩, hy, hj, nm, hbb⟩ := hx.unit_event hr hb hix
  refine ⟨y, j, ?_, hj⟩
  rw [hy]
  cases op' <;> simp_all [Op.mapR]

/-- **The commit's arrive-on**, from thread 32's record, issued by the commit. -/
theorem commit_event {t : Th fill out} {w : Val} (hr : (runs t)[16]? = some (commit w))
    (hix : ownAt runs t 16 0 0 = some (.issue .commit)) :
    ∃ sg ic v', X.ev sg = .unit ic (.signal full8 (.mb 1 0) v') ∧ X.ev ic = .own t (t, 16) 0 (.issue .commit) := by
  obtain ⟨sg, ic, ⟨fp, op⟩, hs, hic, nm, hbb⟩ := hx.unit_event hr (u := 0) (j := 0)
    (b0 := Access.signal full8 (.mb 1 0) w) (by simp [commit]) hix
  refine ⟨sg, ic, w, ?_, hic⟩
  rw [hs]
  cases op <;> simp_all [Op.mapR, Access.signal]

end Exec

/-- **`output`: each warp-0 lane's output word is `dot fill`**: lane `t`'s output store, the last write of the 4 bytes
at `out + 4·t` and their only one but the initial values (`out_store`, `out_last`, `out_unique`), writes the word its `tcgen05.ld` returned (`run_ld`), D's word at row `t`, column 0
(`lane_cell`, `lane_val`), the lane and thread 32 both having read the granted address (`taddr_val`); that word is the
multiply's arithmetic on A's row `t` and B's column 0 (`MmaOk`, `Mma.outs_get`), whose elements the block's bytes give
(`mma_read_event`, `tile_val`, `mma_reads_at`, `row_elts`): `dot fill`, where that is a number. -/
theorem output {d : KDecoded} {fill : Nat} {out : Alloc} {runs : Th fill out → List (StepOut Loc)}
    (hF : ∀ th, Full ((launch fill out).env d th.1 th.2) th.2 (runs th))
    {E : Type} {X : Exec (ids (Th fill out) Nat Nat Loc) E} (hx : ((launch fill out).prog d).Executes runs X)
    (hd : decodeKernelText text = .ok d) (h : X.Admitted) (t : Th fill out) (ht : (t.2 : Nat) < 32) :
    ∃ st ls wj, ((launch fill out).env d t.1 t.2).bytes (.sp .global) 4 4 ((out.base + t.2 * 4) % 2 ^ 64) = some ls ∧
      X.ev st = .own t (t, 23 + o0 t.2) 0 (.acc ⟨ls, .write .weak wj⟩) ∧
      (∀ w, X.Writes w → X.Overlap w st → w ≠ st → X.co w st) ∧
      (∀ w, X.Writes w → ¬X.IsInit w → X.Overlap w st → w = st) ∧ ∀ o, dot fill = some (some o) → wj = o := by
  classical
  have hA : ∀ th, ∃ k s, ann ((launch fill out).env d th.1 th.2) th.2 k s (runs th) := fun th =>
    let ⟨s, hs⟩ := hF th; ⟨44, s, hs⟩
  have hc : ∀ t : Th fill out, (t.1 : Nat) = 0 := fun t => KLaunch.line_cta t.1
  obtain ⟨t0, h00⟩ : ∃ t : Th fill out, (t.2 : Nat) = 0 :=
    ⟨(⟨0, by simp [KLaunch.nctas, KLaunch.line]⟩, ⟨0, by simp [KLaunch.nthreads, KLaunch.line]⟩), rfl⟩
  obtain ⟨t32, h32⟩ : ∃ t : Th fill out, (t.2 : Nat) = 32 :=
    ⟨(⟨0, by simp [KLaunch.nctas, KLaunch.line]⟩, ⟨32, by simp [KLaunch.nthreads, KLaunch.line]⟩), rfl⟩
  obtain ⟨s0, hs0⟩ := hF t0
  have hl0 := full_len (hF t0)
  rw [h00] at hs0 hl0
  obtain ⟨s32, hs32⟩ := hF t32
  have hl32 := full_len (hF t32)
  rw [h32] at hs32 hl32
  -- lane 0's address store and init
  obtain ⟨b, hg4, hi13⟩ := run_lead hs0 (by simp [o0] at hl0; omega)
  obtain ⟨g, hg⟩ := hx.own_event (ownAt_of_mem hg4)
  obtain ⟨i0, hi0⟩ := hx.own_event (ownAt_of_mem hi13)
  -- thread 32's address, multiply and commit
  obtain ⟨va32, a, rd, ds, vs, ws, w32, hva32, hok, h5, h16, h17, hr16, hr17⟩ := run_mma hs32 (by simp [o32] at hl32; omega)
  obtain ⟨r32, hr32⟩ := hx.own_event (ownAt_of_mem h5)
  -- lane t's reading side
  have hlt := full_len (hF t)
  simp only [ht, ↓reduceIte] at hlt
  obtain ⟨st0, hst0⟩ := hF t
  obtain ⟨va, a', ww, ii, u0, w0, ls, xv, m, vp, np, ls', hva, hls, hxm, -, -, hta, hq16, hf17, hi18, hr18, -, hst24⟩ :=
    run_ld hst0 ht (by omega)
  obtain ⟨r, hr⟩ := hx.own_event (ownAt_of_mem hta)
  obtain ⟨q, hq⟩ := hx.own_event (ownAt_of_mem hq16)
  obtain ⟨f, hf⟩ := hx.own_event (ownAt_of_mem hf17)
  obtain ⟨st', hst'⟩ := hx.own_event (ownAt_of_mem hst24)
  -- both addresses are `32·b`
  have e5 : bp 0 t32.2 + 1 = 4 := by simp [bp, h32]
  rw [← e5] at hr32
  obtain rfl : va32 = .num (32 * b) := taddr_val hA (fun _ => .refl) hx hd h h00 hg hr32
  obtain rfl : va = .num (32 * b) := taddr_val hA (fun _ => .refl) hx hd h h00 hg hr
  obtain rfl : a = a' := by simp only [Loaded, Nat.reduceMul, Nat.reducePow] at hva hva32; omega
  -- the lane's cell is D's row `t`, column 0
  have hok' := hok
  obtain ⟨-, fa, hfa, hrd, hds, hvl, hwsl, hzip⟩ := hok'
  obtain ⟨l, rfl, hl⟩ := lane_cell (c := 0) ht (by simpa only [hc t] using hls) (by simpa only [hc t32] using hds)
  -- the unit events
  obtain ⟨y, i, hy, hi⟩ := ld_event hA hx hr18 (ownAt_of_mem hi18)
  obtain ⟨x, j, hxw, hj⟩ := mma_event hA hx hr16 (ownAt_of_mem h16) (fun h' => by simp [h'] at hl)
  obtain ⟨sg, ic, v', hsg, hic⟩ := commit_event hA hx hr17 (ownAt_of_mem h17)
  -- D's word at the lane's cell
  have hlen : 8 * (t.2 : Nat) < ws.length := by
    rw [hwsl]
    simp [Mma.outs, Mma.cells_of_masks (xOf_masks _), xOf_n, List.length_flatMap]
    omega
  obtain ⟨wj, hwj⟩ : ∃ wj, ws[8 * (t.2 : Nat)]? = some wj := ⟨_, List.getElem?_eq_getElem hlen⟩
  have hws := ws_lt hok
  have hcell := mmaCells_cells hds l (List.mem_of_getElem? hl)
  obtain ⟨n, rfl, hn⟩ := lane_val hA hx hd h hi0 h00 h32 hj hxw hws hic hsg ht hq hf hi hcell hy hl hwj
  -- the store
  obtain ⟨st, ls'', m'', hls'', hst⟩ := out_store hA hx hd h t ht (by omega)
  obtain rfl : st = st' := own_unique hA (fun _ => .refl) hx hst hst' (hx.upTo.own_lt hst) 0 fun jj z hz _ => by
    simp only [Shape, Shape0, Shape1, SyncEv, BarEv] at hz
    unfold o0 o32 at hz
    split_ifs at hz <;> cases_type* Or And Exists <;> omega
  -- the multiply's reads of A and B return the fill's bytes, laid out as the descriptor says
  rw [hc t32] at hrd
  have hrt := mma_reads_tile hd hrd
  obtain ⟨as, bs, rfl, -, -, hlay⟩ := mma_reads_at hd hrd
  obtain ⟨vA, vB, rfl⟩ : ∃ vA vB, vs = [vA, vB] := by
    rcases vs with _ | ⟨vA, _ | ⟨vB, _ | ⟨_, _⟩⟩⟩ <;> simp at hvl
    exact ⟨vA, vB, rfl⟩
  obtain ⟨yA, jA, hyA, hjA⟩ := mma_read_event hA hx hr16 (ownAt_of_mem h16) (k := 0) (fp := as) (op := .src)
    (v := vA) (by simp)
  obtain ⟨yB, jB, hyB, hjB⟩ := mma_read_event hA hx hr16 (ownAt_of_mem h16) (k := 1) (fp := bs) (op := .src)
    (v := vB) (by simp)
  obtain ⟨nA, rfl, hnA⟩ := tile_val hA hx hd h h32 hjA hyA (fun l hl => hrt (as, .src) (by simp) l hl)
  obtain ⟨nB, rfl, hnB⟩ := tile_val hA hx hd h h32 hjB hyB (fun l hl => hrt (bs, .src) (by simp) l hl)
  -- D's word at row `t`, column 0, is the arithmetic on two rows of the fill's elements: `dot fill`
  have hent : ((xOf a).outs fa [.num nA, .num nB])[8 * (t.2 : Nat)]? = some (fa [] [] (elts fill) (elts fill) 0) := by
    rw [show 8 * (t.2 : Nat) = (xOf a).n * t.2 + 0 by simp,
      Mma.outs_get rfl (xOf_masks a) rfl rfl rfl rfl (by simp; omega) (by simp)
        (by simpa only [show (xOf a).kind = .f16 from rfl, MmaKind.k, MmaKind.bits, Nat.reduceDiv, Nat.reduceMul]
          using (row_elts hnA fun k j hk hj => (hlay t.2 k j hk hj).1 (by omega)).symm)
        (by simpa only [show (xOf a).kind = .f16 from rfl, MmaKind.k, MmaKind.bits, Nat.reduceDiv, Nat.reduceMul]
          using (row_elts (r := 0) hnB fun k j hk hj => (hlay 0 k j hk hj).2 (by norm_num)).symm)]
  have hdot : dot fill = some (fa [] [] (elts fill) (elts fill) 0) := by
    have harch : ((launch fill out).env d t32.1 32).arch = 103 := rfl
    rw [harch] at hfa
    show ((xOf a).arith 103).map (fun f => f [] [] (elts fill) (elts fill) 0) = _
    rw [hfa]
    rfl
  have hz : (((xOf a).outs fa [.num nA, .num nB]).zip ws)[8 * (t.2 : Nat)]? =
      some (fa [] [] (elts fill) (elts fill) 0, wj) := List.getElem?_zip_eq_some.2 ⟨hent, hwj⟩
  have hall := (hzip _ (List.mem_of_getElem? hz)).2
  have hmw : m'' % 2 ^ 32 = wj := by
    have e1 : X.wv st = .num (m'' % 2 ^ 32) := by simp [Exec.wv, Exec.acc?, hst, Op.mapR]
    have e2 : X.wv st = .num (m % 2 ^ 32) := by simp [Exec.wv, Exec.acc?, hst', Op.mapR]
    simp only [Loaded, Nat.reduceMul] at hxm
    rw [e2, hxm, Nat.mod_mod, hn] at e1
    exact (Val.num.inj e1).symm
  refine ⟨st, ls'', wj, hls'', by rw [← hmw]; exact hst, out_last hA hx hd h hls'' hst, out_unique hA hx hd h hls'' hst,
    fun o ho => ?_⟩
  rw [hdot, Option.some.injEq] at ho
  rw [ho] at hall
  simp at hall
  omega

/-- **What the hand-off is proved to do, joined**: every run of every thread has at most 91 records (`bounded`; it
says nothing of termination); in every admitted execution of complete runs of the launch, each warp-0 lane's output
store is the last write of the 4 bytes at `out + 4·t`, their only one but the initial values, and writes `dot fill`
where that is a number (`output`). `MmaHandoff.stores` states it wherever the contract admits the launch. -/
theorem parts {d : KDecoded} (hd : decodeKernelText text = .ok d) {fill : Nat} {out : Alloc} :
    (∀ (th : Th fill out) {rs : List (StepOut Loc)} {s : TState Reg},
      Run ((launch fill out).env d th.1 th.2) ((launch fill out).env d th.1 th.2).start rs s → rs.length ≤ 89) ∧
    ∀ runs, ((launch fill out).prog d).Complete runs →
      ∀ (E : Type) (X : Exec (ids (Th fill out) Nat Nat Loc) E), ((launch fill out).prog d).Executes runs X →
        X.Admitted → ∀ t : Th fill out, (t.2 : Nat) < 32 →
          ∃ st ls wj, ((launch fill out).env d t.1 t.2).bytes (.sp .global) 4 4 ((out.base + t.2 * 4) % 2 ^ 64) =
              some ls ∧
            X.ev st = .own t (t, 23 + o0 t.2) 0 (.acc ⟨ls, .write .weak wj⟩) ∧
            (∀ w, X.Writes w → X.Overlap w st → w ≠ st → X.co w st) ∧
            (∀ w, X.Writes w → ¬X.IsInit w → X.Overlap w st → w = st) ∧ ∀ o, dot fill = some (some o) → wj = o := by
  refine ⟨fun th rs s g => bounded hd th g, fun runs hc E X hx h t ht => ?_⟩
  have hF : ∀ th, Full ((launch fill out).env d th.1 th.2) th.2 (runs th) := fun th => by
    obtain ⟨s, g, hxs | ⟨t', i, r, j, hcan, -⟩⟩ := hc th
    · exact th_full hd th g hxs
    · obtain ⟨s', g', -⟩ := hc t'
      have := (shape (th_ann hd t' g')).1 _ _ _ _ (ownAt_mem hcan)
      simp [Shape, Shape0, Shape1, SyncEv, BarEv] at this
  exact output hF hx hd h t ht

#print axioms taddr_val
#print axioms tile_cause
#print axioms tile_rf
#print axioms fill_num
#print axioms out_num
#print axioms tile_val
#print axioms out_unique
#print axioms lane_val
#print axioms lane_cell
#print axioms parts
#print axioms output

end Lachesis.MmaHandoff
