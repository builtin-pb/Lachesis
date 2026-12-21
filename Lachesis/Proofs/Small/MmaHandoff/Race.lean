import Proofs.Small.MmaHandoff.Faults
import Proofs.Kit.Faults

/-!
# The multiply hand-off: no data race

`no_race`, over an admitted execution of runs stopped anywhere (`Facts.lean`'s section `Exec`), from a table of
orders (`Exec.no_race_of`): each write and each other access of a location it touches, not of one unit, are atomic with
each other or ordered by causality, by the location's kind (`loc_kind`):

- **An object's word** (`no_race_word`): a barrier's, a warp instance's or the allocator's; every access of it is a
  step of the object of one word (`word_obj`), so any two are atomic with each other.
- **A global or parameter byte** (`no_race_glob`): a parameter has no write but the launch's (`param_init`); the output
  stores are warp-0 lanes' (`glob_acc`), each the last write of its bytes (`out_last`), so two never share one.
- **A shared byte** (`no_race_shared`): `full`'s (`no_race_full`: the init is caused before every read, the commit's
  arrive-on is morally strong with every read); the address's store is caused before every load (`ta4_cause`); a block
  word's store before the multiply's read (`tile_cause`); each store is its record's one event (`shared_acc`).
- **A Tensor Memory cell** (`no_race_cell`): its writes are the grant, the free and the multiply's write of D, its other
  reads the lanes' `tcgen05.ld` (`cell_reader`); the grant is caused before the free (program order), the multiply's
  write (`grant_cause`) and each lane's read (`grant_ld`); each lane's read before the free (`free_cause`); the
  multiply's write before each lane's read (`mma_ld`) and the free (`mma_free`), a wait on `full` that returned
  having seen the commit's arrive-on (`commit_of_wait`, `Copy.tx_wait`).
-/

namespace Lachesis.MmaHandoff

open Lachesis Lachesis.Front Lachesis.Exec

section Exec

variable {d : KDecoded} {fill : Nat} {out : Alloc} {runs : Th fill out → List (StepOut Loc)}
  (hA : ∀ th, ∃ k s, ann ((launch fill out).env d th.1 th.2) th.2 k s (runs th))
  {E : Type} {X : Exec (ids (Th fill out) Nat Nat Loc) E} (hx : ((launch fill out).prog d).Executes runs X)
include hA hx

set_option maxHeartbeats 4000000 in
/-- **An access of an object's word** (a barrier's, a warp instance's or the allocator's) is a step of the object
(`Op.obj`) whose footprint is one word: a warp's arrival or wait at a meeting, a thread's arrival or wait at a
`bar.sync 0`, lane 0's allocation or free; no unit reaches one. -/
theorem word_obj (hd : decodeKernelText text = .ok d) {e : E} {l : Loc} (hm : X.IsMemOp e) (hi : ¬X.IsInit e)
    (hl : X.In e l) (hk : (∃ c b, l = .bar c b) ∨ (∃ c w m, l = .meet c w m) ∨ ∃ c, l = .alloc c) :
    X.obj e = true ∧ ∃ l', X.fp e = [l'] := by
  cases hev : X.ev e with
  | init l v => exact absurd ⟨l, v, hev⟩ hi
  | own t r k y =>
    clear hd
    simp only [Exec.In, Exec.fp, hev] at hl
    simp only [Exec.IsMemOp, Exec.Reads, Exec.Writes, Exec.acc?, hev] at hm
    simp only [Exec.obj, Exec.fp, Exec.acc?, hev]
    obtain ⟨i, j, rfl, -, hsh⟩ := own_shape hA hx hev
    simp only [Shape, Shape0, Shape1, SyncEv, BarEv] at hsh
    cases_type* Or And Exists
    all_goals subst_vars
    all_goals first
      | (simp at hm; done)
      | (simp [Ev.fp, ta4, tile4, tileB, q4, p8, full8, KLaunch.env, Front.threadEnv] at hl; done)
      | (exact absurd (KLaunch.bytes_plain _ _ _ _ _ _ _ ‹_› _ (by simpa [Ev.fp] using hl)) (by simp))
      | (exact absurd (span_cells ‹_› _ (by simpa [Ev.fp] using hl)) (by simp))
      | (exact ⟨by simp [Op.mapR, Op.obj, Upd.obj, Cond.obj], _, rfl⟩)
  | unit i b' =>
    simp only [Exec.In, Exec.fp, hev] at hl
    have h0 : ∀ t : Th fill out, (t.1 : Nat) = 0 := fun t => KLaunch.line_cta t.1
    obtain ⟨t, n, x, hxi, ⟨-, rfl, a, rd, ds, vs, ws, hok, -, ⟨p, hp, rfl⟩ | ⟨-, rfl⟩⟩ | ⟨-, -, v, rfl⟩ |
      ⟨-, -, a, ls, x', m, hc, -, l', hl', rfl⟩⟩ := unit_shape hA hx hev
    · obtain ⟨-, f, -, hrd, -⟩ := hok
      rw [h0 t] at hrd
      obtain ⟨j', -, hj'⟩ := mma_reads_tile hd hrd p.1 (List.of_mem_zip hp).1 _ hl
      rcases hk with ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ <;> simp [tileB] at hj'
    · obtain ⟨-, -, -, -, hds, -⟩ := hok
      obtain ⟨c', ln, col, hc⟩ := mmaCells_cells hds _ hl
      rcases hk with ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ <;> simp at hc
    · rcases hk with ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ <;> simp [Access.signal, full8] at hl
    · obtain ⟨c', ln, col, rfl⟩ := tcCells_cells hc l' hl'
      rcases hk with ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ <;> simp at hl

/-- **No race at an object's word**: two accesses of it are steps of the object of the same footprint
(`word_obj`), so atomic with each other (`AtomicWith`'s second arm). -/
theorem no_race_word (hd : decodeKernelText text = .ok d) {a b : E} {l : Loc} (hma : X.IsMemOp a) (hmb : X.IsMemOp b)
    (hia : ¬X.IsInit a) (hib : ¬X.IsInit b) (hla : X.In a l) (hlb : X.In b l)
    (hk : (∃ c b, l = .bar c b) ∨ (∃ c w m, l = .meet c w m) ∨ ∃ c, l = .alloc c) : X.AtomicWith a b := by
  obtain ⟨oa, la, fa⟩ := word_obj hA hx hd hma hia hla hk
  obtain ⟨ob, lb, fb⟩ := word_obj hA hx hd hmb hib hlb hk
  have ha' : l = la := by simpa [Exec.In, fa] using hla
  have hb' : l = lb := by simpa [Exec.In, fb] using hlb
  subst ha' hb'
  exact .inr ⟨oa, ob, fun l' => by simp only [Exec.In, fa, fb]⟩

/-- **No race at `full`**: of a write and another access of one of its bytes, the init is caused before every read
(`init_cause`), the commit's arrive-on is morally strong with every read (`full_reader`, `cta_full`), and the two
writes are one each (`own_unique`, `commit_unique`) and the arrive-on reads. -/
theorem no_race_full (hd : decodeKernelText text = .ok d) (h : X.Admitted) {a b : E} {l : Loc} (hab : a ≠ b)
    (hwa : X.Writes a) (hmb : X.IsMemOp b) (hia : ¬X.IsInit a) (hib : ¬X.IsInit b) (hla : X.In a l) (hlb : X.In b l)
    (h8 : l ∈ full8) : X.AtomicWith a b ∨ X.Cause a b ∨ X.Cause b a := by
  classical
  have hsig : ∀ {e i : E} {v : Val}, X.ev e = .unit i (.signal full8 (.mb 1 0) v) →
      X.Reads e ∧ X.fp e = full8 ∧ ¬X.IsInit e := fun he =>
    ⟨by simp [Exec.Reads, Exec.acc?, he, Access.signal, Op.reads], by simp [Exec.fp, he, Access.signal],
      fun ⟨_, _, h'⟩ => by rw [he] at h'; cases h'⟩
  have hfr : X.Reads b → X.fp b = full8 := fun hrb => (full_reader hA hx hd hrb hib hlb h8).2.2
  rcases full_writer hA hx hwa hia hla h8 with ⟨t0, h00, ha⟩ | ⟨t32, ic, x, v, h32, hic, ha⟩
  · have hfa : X.fp a = full8 := by simp [Exec.fp, ha, Ev.fp]
    by_cases hrb : X.Reads b
    · exact .inr (.inl (init_cause hA hx hd h ha h00 b hrb (fun l' => by simp only [Exec.In, hfr hrb, hfa]) hib))
    rcases full_writer hA hx (hmb.resolve_left hrb) hib hlb h8 with ⟨t1, h10, hb⟩ | ⟨t1, ic', x', v', -, -, hb⟩
    · obtain rfl : t1 = t0 := KLaunch.line_th_eq (h10.trans h00.symm)
      exact absurd (own_unique hA (fun _ => .refl) hx ha hb (hx.upTo.own_lt ha) 0 fun jj z hz _ => by
        simp only [Shape, Shape0, Shape1, SyncEv, BarEv, o0, h00, ↓reduceIte] at hz
        cases_type* Or And Exists <;> omega) hab
    · exact absurd (hsig hb).1 hrb
  · obtain ⟨hra, hfa, -⟩ := hsig ha
    by_cases hrb : X.Reads b
    · obtain ⟨hsb, hpb, hfb⟩ := full_reader hA hx hd hrb hib hlb h8
      exact .inl (.inl (MorallyStrong.of_strong (by simp [Exec.strong, Exec.scope?, Exec.acc?, ha, Access.signal, Op.scope?])
        hsb ((cta_full hA hx hfa hia).trans (cta_full hA hx hfb hib).symm)
        (by rw [hpb]; simp [Exec.proxy, ha, Access.signal, Op.operand?, Op.obj, Upd.obj]) (hfa.trans hfb.symm)))
    rcases full_writer hA hx (hmb.resolve_left hrb) hib hlb h8 with ⟨t1, h10, hb⟩ | ⟨t1, ic', x', v', -, -, hb⟩
    · have hfb : X.fp b = full8 := by simp [Exec.fp, hb, Ev.fp]
      exact .inr (.inr (init_cause hA hx hd h hb h10 a hra (fun l' => by simp only [Exec.In, hfa, hfb]) hia))
    · exact absurd (hsig hb).1 hrb


omit hA hx in
/-- `ta4`'s bytes are of the variable `taddr`. -/
theorem ta4_name {nm : String} {p : Option (Nat × Option Nat)} {b : Nat} (h : Loc.byte nm p b ∈ ta4) :
    nm = "taddr" := by
  simp only [ta4, List.mem_map, List.mem_range, Loc.byte.injEq] at h
  obtain ⟨_, -, h', -⟩ := h
  exact h'.symm

omit hA hx in
/-- `tile4 t`'s bytes are the block's bytes `4·t` to `4·t + 3`. -/
theorem tile4_name {nm : String} {p : Option (Nat × Option Nat)} {b t : Nat} (h : Loc.byte nm p b ∈ tile4 t) :
    nm = "tile" ∧ b / 4 = t := by
  simp only [tile4, tileB, List.mem_map, List.mem_range, Loc.byte.injEq] at h
  obtain ⟨j, hj, h', -, rfl⟩ := h
  exact ⟨h'.symm, by omega⟩

/-- **Thread 32's multiply issue** (record 15): of the shape's instruction. -/
theorem mma_issue {i : E} {t : Th fill out} {x : Ev Loc} (hi : X.ev i = .own t (t, 15) 0 x) (h32 : (t.2 : Nat) = 32) :
    ∃ a, x = .issue (.mma a (128, 8) []) := by
  obtain ⟨ii, jj, hr, -, hsh⟩ := own_shape hA hx hi
  obtain rfl : (15 : Nat) = ii := (Prod.mk.inj hr).2
  simp only [Shape, Shape1, o32, h32, ↓reduceIte] at hsh
  rcases hsh with ⟨h1, -⟩ | ⟨-, h⟩
  · omega
  rcases h with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨-, h1, -⟩ | ⟨-, -, -, -, a'', rfl⟩ | ⟨-, h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩
  all_goals first | exact ⟨_, rfl⟩ | omega

/-- **A warp-0 lane's `tcgen05.ld` issue** (record `17 + o0 t`). -/
theorem ld_issue {i : E} {t : Th fill out} {x : Ev Loc} (hi : X.ev i = .own t (t, 17 + o0 t.2) 0 x)
    (ht : (t.2 : Nat) < 32) : x = .issue .tcLd := by
  obtain ⟨ii, jj, hr, -, hsh⟩ := own_shape hA hx hi
  obtain rfl := (Prod.mk.inj hr).2
  simp only [Shape, Shape0, Shape1, SyncEv, BarEv] at hsh
  unfold o0 at hsh
  split_ifs at hsh <;> cases_type* Or And Exists <;> first | omega | contradiction

/-- **An access of a global or parameter byte**: a read of a parameter's bytes (`q4`, `p8`), which writes nothing, or a
warp-0 lane's output store (record `23 + o0 t`). -/
theorem glob_acc (hd : decodeKernelText text = .ok d) {e : E} {l : Loc} (hb : l.ByteAt none) (hm : X.IsMemOp e)
    (hi : ¬X.IsInit e) (hl : X.In e l) :
    (¬X.Writes e ∧ (l ∈ q4 ∨ l ∈ p8)) ∨
    ∃ (t : Th fill out) (ls : List Loc) (n : Nat), (t.2 : Nat) < 32 ∧
      X.ev e = .own t (t, 23 + o0 t.2) 0 (.acc ⟨ls, .write .weak n⟩) := by
  cases hev : X.ev e with
  | init l v => exact absurd ⟨l, v, hev⟩ hi
  | own t r k y =>
    clear hd
    simp only [Exec.In, Exec.fp, hev] at hl
    simp only [Exec.IsMemOp, Exec.Reads, Exec.Writes, Exec.acc?, hev] at hm
    obtain ⟨i, j, rfl, -, hsh⟩ := own_shape hA hx hev
    simp only [Shape, Shape0, Shape1, SyncEv, BarEv] at hsh
    cases_type* Or And Exists
    all_goals subst_vars
    all_goals first
      | (simp at hm; done)
      | (simp [Ev.fp, ta4, tile4, tileB, full8, KLaunch.env, Front.threadEnv] at hl; done)
      | (simp only [Ev.fp, ta4, tile4, tileB, full8, List.mem_map] at hl
         obtain ⟨_, _, rfl⟩ := hl; simp at hb; done)
      | (simp only [Ev.fp, List.mem_singleton] at hl; subst l; simp [KLaunch.env, Front.threadEnv] at hb; done)
      | (simp only [Ev.fp] at hl
         rename_i hspan
         change ((launch fill out).env d t.1 t.2).span _ 128 32 = some _ at hspan
         obtain ⟨_, _, _, rfl⟩ := span_cells (d := d) (fill := fill) (out := out) (c := t.1) (t := t.2) hspan l hl
         exact False.elim hb)
      | (exact .inr ⟨t, _, _, by omega, rfl⟩)
      | (refine .inl ⟨?_, .inl ?_⟩
         · simp [Exec.Writes, Exec.acc?, hev, Op.writes, Op.mapR]
         · simpa [Ev.fp] using hl)
      | (refine .inl ⟨?_, .inr ?_⟩
         · simp [Exec.Writes, Exec.acc?, hev, Op.writes, Op.mapR]
         · simpa [Ev.fp] using hl)
  | unit i b' =>
    simp only [Exec.In, Exec.fp, hev] at hl
    have h0 : ∀ t : Th fill out, (t.1 : Nat) = 0 := fun t => KLaunch.line_cta t.1
    obtain ⟨t, n, x, hxi, ⟨-, rfl, a, rd, ds, vs, ws, hok, -, ⟨p, hp, rfl⟩ | ⟨-, rfl⟩⟩ | ⟨-, -, v, rfl⟩ |
      ⟨-, -, a, ls, x', m, hc, -, l', hl', rfl⟩⟩ := unit_shape hA hx hev
    · obtain ⟨-, f, -, hrd, -⟩ := hok
      rw [h0 t] at hrd
      obtain ⟨j', -, hj'⟩ := mma_reads_tile hd hrd p.1 (List.of_mem_zip hp).1 _ hl
      rw [hj'] at hb; simp [tileB] at hb
    · obtain ⟨-, -, -, -, hds, -⟩ := hok
      obtain ⟨c', ln, col, hc⟩ := mmaCells_cells hds _ hl
      subst l; simp at hb
    · simp only [Access.signal, full8, List.mem_map] at hl
      obtain ⟨_, _, rfl⟩ := hl
      simp at hb
    · obtain ⟨c', ln, col, rfl⟩ := tcCells_cells hc l' hl'
      simp only [List.mem_singleton] at hl
      subst l
      simp at hb

/-- **No race at a global or parameter byte**: a parameter has no write but its initial ones (`param_init`), and of two
output stores sharing a byte, each is the last write of its bytes (`out_last`), against coherence's order. -/
theorem no_race_glob (hd : decodeKernelText text = .ok d) (h : X.Admitted) {a b : E} {l : Loc} (hg : l.ByteAt none) (hab : a ≠ b) (hwa : X.Writes a) (hmb : X.IsMemOp b) (hia : ¬X.IsInit a)
    (hib : ¬X.IsInit b) (hla : X.In a l) (hlb : X.In b l) : False := by
  rcases glob_acc hA hx hd hg (.inr hwa) hia hla with ⟨hnw, -⟩ | ⟨t, ls, n, ht, ha⟩
  · exact hnw hwa
  rcases glob_acc hA hx hd hg hmb hib hlb with ⟨-, hp⟩ | ⟨t', ls', n', ht', hb⟩
  · obtain ⟨nm, j, rfl⟩ : ∃ nm j, l = .byte nm none j := by
      rcases hp with hp | hp <;> obtain ⟨j, -, rfl⟩ := List.mem_map.1 hp <;> exact ⟨_, j, rfl⟩
    exact hia (param_init hA (fun _ => .refl) hx hd hwa hla)
  · have hlast : ∀ {e : E} {t : Th fill out} {ls : List Loc} {n : Nat}, (t.2 : Nat) < 32 →
        X.ev e = .own t (t, 23 + o0 t.2) 0 (.acc ⟨ls, .write .weak n⟩) →
        ∀ w, X.Writes w → X.Overlap w e → w ≠ e → X.co w e := fun {e t ls n} ht he => by
      obtain ⟨st, ls', m, hls, hst⟩ := out_store hA hx hd h t ht (by have := hx.upTo.own_lt he; omega)
      obtain rfl : e = st := own_unique hA (fun _ => .refl) hx he hst (hx.upTo.own_lt he) 0 fun jj z hz _ => by
        simp only [Shape, Shape0, Shape1, SyncEv, BarEv] at hz
        unfold o0 o32 at hz
        split_ifs at hz <;> cases_type* Or And Exists <;> omega
      exact out_last hA hx hd h hls hst
    exact h.co_cycle (hlast ht ha b (by simp [Exec.Writes, Exec.acc?, hb, Op.writes, Op.mapR]) ⟨_, hlb, hla⟩ hab.symm)
      (hlast ht' hb a hwa ⟨_, hla, hlb⟩ hab)

/-- **An access of a shared byte**: `full`'s; a thread's load of the address (record `bp 0 t + 1`); lane 0's store of
it (record 3, stage 4); a warp-0 lane's store of its block word (record 8); or the multiply's read of an operand, of the
block's bytes (`mma_reads_tile`). -/
theorem shared_acc (hd : decodeKernelText text = .ok d) {e : E} {nm : String} {b : Nat} (hm : X.IsMemOp e)
    (hi : ¬X.IsInit e) (hl : X.In e (.byte nm (some (0, none)) b)) :
    Loc.byte nm (some (0, none)) b ∈ full8 ∨
    (∃ (t : Th fill out) (va : Val) (n : Nat), n = bp 0 t.2 + 1 ∧
      X.ev e = .own t (t, n) 0 (.acc ⟨ta4, .read .weak .ret va⟩)) ∨
    (∃ (t : Th fill out) (bb : Nat), (t.2 : Nat) = 0 ∧ X.ev e = .own t (t, 3) 4 (.acc ⟨ta4, .write .weak (32 * bb)⟩)) ∨
    (∃ (t : Th fill out) (n : Nat), (t.2 : Nat) < 32 ∧ X.ev e = .own t (t, 8) 0 (.acc ⟨tile4 t.2, .write .weak n⟩)) ∨
    ∃ (t32 : Th fill out) (j : E) (a : Nat) (fp : List Loc) (op : AsyncOperand) (v : Val), (t32.2 : Nat) = 32 ∧
      X.ev j = .own t32 (t32, 15) 0 (.issue (.mma a (128, 8) [])) ∧ X.ev e = .unit j ⟨fp, .read .weak (.feed op) v⟩ ∧
      ∀ l ∈ fp, ∃ jb < 128, l = tileB jb := by
  cases hev : X.ev e with
  | init l v => exact absurd ⟨l, v, hev⟩ hi
  | own t r k y =>
    clear hd
    simp only [Exec.In, Exec.fp, hev] at hl
    simp only [Exec.IsMemOp, Exec.Reads, Exec.Writes, Exec.acc?, hev] at hm
    obtain ⟨i, j, rfl, -, hsh⟩ := own_shape hA hx hev
    simp only [Shape, Shape0, Shape1, SyncEv, BarEv] at hsh
    cases_type* Or And Exists
    all_goals subst_vars
    all_goals first
      | (simp at hm; done)
      | (simp [Ev.fp, q4, p8, KLaunch.env, Front.threadEnv] at hl; done)
      | (exact absurd (KLaunch.bytes_plain _ _ _ _ _ _ _ ‹_› _ (by simpa [Ev.fp] using hl)) (by simp))
      | (exact absurd (span_cells ‹_› _ (by simpa [Ev.fp] using hl)) (by simp))
      | (exact .inl (by simpa [Ev.fp] using hl))
      | (exact .inr (.inl ⟨t, _, _, by unfold bp; split_ifs <;> omega, rfl⟩))
      | (exact .inr (.inr (.inl ⟨t, _, by omega, rfl⟩)))
      | (exact .inr (.inr (.inr (.inl ⟨t, _, by omega, rfl⟩))))
  | unit i b' =>
    simp only [Exec.In, Exec.fp, hev] at hl
    have h0 : ∀ t : Th fill out, (t.1 : Nat) = 0 := fun t => KLaunch.line_cta t.1
    obtain ⟨t, n, x, hxi, ⟨h32, rfl, a, rd, ds, vs, ws, hok, -, ⟨p, hp, rfl⟩ | ⟨-, rfl⟩⟩ | ⟨-, -, v, rfl⟩ |
      ⟨-, -, a, ls, x', m, hc, -, l', hl', rfl⟩⟩ := unit_shape hA hx hev
    · obtain ⟨-, f, -, hrd, -⟩ := hok
      rw [h0 t] at hrd
      obtain ⟨a', rfl⟩ := mma_issue hA hx hxi h32
      exact .inr (.inr (.inr (.inr ⟨t, i, a', p.1.1, p.1.2, p.2, h32, hxi, rfl,
        mma_reads_tile hd hrd p.1 (List.of_mem_zip hp).1⟩)))
    · obtain ⟨-, -, -, -, hds, -⟩ := hok
      obtain ⟨c', ln, col, hc⟩ := mmaCells_cells hds _ hl
      simp at hc
    · exact .inl (by simpa [Access.signal] using hl)
    · obtain ⟨c', ln, col, rfl⟩ := tcCells_cells hc l' hl'
      simp at hl

/-- **Lane 0's store of the address is caused before every load of it**: the store precedes lane 0's arrival at the
first `bar.sync 0`, with which each thread's wait there synchronizes, before its load (`BarWord.publish`). -/
theorem ta4_cause (hd : decodeKernelText text = .ok d) (h : X.Admitted) {t0 : Th fill out} (h00 : (t0.2 : Nat) = 0)
    {g : E} {bb : Nat} (hg : X.ev g = .own t0 (t0, 3) 4 (.acc ⟨ta4, .write .weak (32 * bb)⟩))
    {t : Th fill out} {r : E} {va : Val} (hr : X.ev r = .own t (t, bp 0 t.2 + 1) 0 (.acc ⟨ta4, .read .weak .ret va⟩)) :
    X.Cause g r := by
  classical
  have hbw := bar_word hA (fun _ => .refl) hx hd
  have hlt := hx.upTo.own_lt hr
  obtain ⟨-, bw, w, -, -, hbw'⟩ := bar_at hA (fun _ => .refl) hx hd h t (m := 0) (by norm_num) (by omega)
  obtain ⟨a0, ha0, hr0⟩ := arr_at hA (fun _ => .refl) hx hd h (m := 0) (by norm_num) ⟨_, _, _, hbw'⟩ t0 (.inr rfl)
  have hbp0 : bp 0 t0.2 = 13 := by simp [bp, o0, h00]
  rw [hbp0] at ha0
  exact hbw.publish h ⟨_, _, _, ha0⟩ ⟨_, _, _, hbw'⟩ hr0.le
    (hx.access_order hg ha0 (.inl (by norm_num))) (hx.access_order hbw' hr (.inl (by omega)))
    (proxy_own hg) (proxy_own hr)

/-- **No race at a shared byte**: `full`'s (`no_race_full`); the address's store is caused before every load
(`ta4_cause`) and is one event (`own_unique`); a block word's store is its lane's one event and is caused before the
multiply's read (`tile_cause`); the variables `taddr` and `tile` are apart. -/
theorem no_race_shared (hd : decodeKernelText text = .ok d) (h : X.Admitted) {a b : E} {nm : String} {bb : Nat}
    (hab : a ≠ b) (hwa : X.Writes a) (hmb : X.IsMemOp b) (hia : ¬X.IsInit a) (hib : ¬X.IsInit b)
    (hla : X.In a (.byte nm (some (0, none)) bb)) (hlb : X.In b (.byte nm (some (0, none)) bb)) :
    X.AtomicWith a b ∨ X.Cause a b ∨ X.Cause b a := by
  classical
  by_cases h8 : Loc.byte nm (some (0, none)) bb ∈ full8
  · exact no_race_full hA hx hd h hab hwa hmb hia hib hla hlb h8
  have hin : ∀ {e : E} {t : Th fill out} {r : Th fill out × Nat} {k : Nat} {fp : List Loc} {o : Op Empty .thread},
      X.ev e = .own t r k (.acc ⟨fp, o⟩) → X.In e (.byte nm (some (0, none)) bb) →
      Loc.byte nm (some (0, none)) bb ∈ fp := fun he hl => by simpa [Exec.In, Exec.fp, he, Ev.fp] using hl
  have htile : ∀ {e j : E} {fp : List Loc} {op : AsyncOperand} {v : Val}, X.ev e = .unit j ⟨fp, .read .weak (.feed op) v⟩ →
      (∀ l ∈ fp, ∃ jb < 128, l = tileB jb) → X.In e (.byte nm (some (0, none)) bb) → nm = "tile" := fun he hfp hl => by
    obtain ⟨jb, -, hjb⟩ := hfp _ (by simpa [Exec.In, Exec.fp, he] using hl)
    simp only [tileB, Loc.byte.injEq] at hjb
    exact hjb.1
  have hapart : "taddr" ≠ "tile" := by decide
  rcases shared_acc hA hx hd (.inr hwa) hia hla with h8' | ⟨t, va, n, -, ha⟩ | ⟨t0, g0, h00, ha⟩ | ⟨t, n, ht, ha⟩ |
      ⟨t32, j, a', fp, op, v, -, -, ha, -⟩
  · exact absurd h8' h8
  · exact absurd hwa (by simp [Exec.Writes, Exec.acc?, ha, Op.writes, Op.mapR])
  · -- lane 0's store of the address
    have hn := ta4_name (hin ha hla)
    rcases shared_acc hA hx hd hmb hib hlb with h8' | ⟨t, va, n, hn', hb⟩ | ⟨t1, g1, h10, hb⟩ | ⟨t, n, ht, hb⟩ |
        ⟨t32, j, a', fp, op, v, -, -, hb, hfp⟩
    · exact absurd h8' h8
    · subst hn'
      exact .inr (.inl (ta4_cause hA hx hd h h00 ha hb))
    · obtain rfl := KLaunch.line_th_eq (h10.trans h00.symm)
      exact absurd (own_unique hA (fun _ => .refl) hx ha hb (hx.upTo.own_lt ha) 0 fun jj z hz _ => by
        simp only [Shape, Shape0, Shape1, SyncEv, BarEv, o0, h00, ↓reduceIte] at hz
        cases_type* Or And Exists <;> omega) hab
    · exact absurd (hn.symm.trans (tile4_name (hin hb hlb)).1) hapart
    · exact absurd (hn.symm.trans (htile hb hfp hlb)) hapart
  · -- a lane's store of its block word
    obtain ⟨hn, hq⟩ := tile4_name (hin ha hla)
    rcases shared_acc hA hx hd hmb hib hlb with h8' | ⟨t', va, n', -, hb⟩ | ⟨t1, g1, h10, hb⟩ | ⟨t', n', ht', hb⟩ |
        ⟨t32, j, a', fp, op, v, h32, hj, hb, hfp⟩
    · exact absurd h8' h8
    · exact absurd ((ta4_name (hin hb hlb)).symm.trans hn) hapart
    · exact absurd ((ta4_name (hin hb hlb)).symm.trans hn) hapart
    · obtain rfl := KLaunch.line_th_eq (hq.symm.trans (tile4_name (hin hb hlb)).2)
      exact absurd (own_unique hA (fun _ => .refl) hx ha hb (hx.upTo.own_lt ha) 0 fun jj z hz _ => by
        simp only [Shape, Shape0, Shape1, SyncEv, BarEv] at hz
        unfold o0 at hz
        split_ifs at hz <;> cases_type* Or And Exists <;> omega) hab
    · exact .inr (.inl (tile_cause hA hx hd h ht ha h32 hj hb hfp))
  · exact absurd hwa (by simp [Exec.Writes, Exec.acc?, ha, Op.writes])


omit hA hx in
/-- **A warp-0 lane's wait loop and after-fence before its `tcgen05.ld`** (records `15 + o0 t`, stage 1, and
`16 + o0 t`), where its run reaches the load. -/
theorem run_wait {env : Env Reg Loc} {t k : Nat} {s : TState Reg} {rs : List (StepOut Loc)} (hR : ann env t k s rs)
    (ht : t < 32) (hl : 18 + o0 t ≤ rs.length) :
    (∃ w, (15 + o0 t, 1, 0, Ev.acc ⟨full8, .read (.strong .acquire .cta) (.wait (.parity false)) w⟩) ∈ positions rs) ∧
      (16 + o0 t, 0, 0, Ev.fence .tcAfter) ∈ positions rs := by
  rcases (upto0 hR ht).l19 hl with ⟨a, m, rs0, hL, hp⟩ | ⟨a, rs0, v, w, i, ls, x, m, hB, rfl⟩
  · obtain ⟨rs2, vw, ww, i2, u2, w2, ls, x, hB, -, -, rfl⟩ := hL
    have h15 := hB.shaped.2
    simp only [ht, ↓reduceIte] at h15
    exact ⟨⟨ww, pos_of hp (by rw [h15]; by_cases h0 : t = 0 <;> simp [posFrom, e, wt, fn, tld, o0, h0])⟩,
      pos_of hp (by rw [h15]; by_cases h0 : t = 0 <;> simp [posFrom, e, wt, fn, tld, o0, h0])⟩
  · have h15 := hB.shaped.2
    simp only [ht, ↓reduceIte] at h15
    exact ⟨⟨w, pos_of (List.prefix_refl _)
        (by rw [h15]; by_cases h0 : t = 0 <;> simp [posFrom, e, wt, fn, tldBad, o0, h0])⟩,
      pos_of (List.prefix_refl _) (by rw [h15]; by_cases h0 : t = 0 <;> simp [posFrom, e, wt, fn, tldBad, o0, h0])⟩

/-- **The grant is caused before each lane's `tcgen05.ld` read**: lane 0's grant (record 3), a synchronous `tcgen05`
instruction, starts a path (`CarriedBy`) at its arrival at the first `bar.sync 0`, with which the lane's wait there synchronizes (`BarWord.sync`); the wait precedes the lane's
after-fence (record `16 + o0 t`), which passes program order to the load's issue (`CausalPo`), whose read is the issue's
access (`IssueEdge`); both generic (`proxy_tmem`). -/
theorem grant_ld (hd : decodeKernelText text = .ok d) (h : X.Admitted) {g : E} {t0 : Th fill out} {b : Nat}
    {cs : List Loc} {u : Val} (hg : X.ev g = .own t0 (t0, 3) 3 (.acc ⟨cs, .rmw .weak (.alloc b 1) none u⟩))
    (h00 : (t0.2 : Nat) = 0) {t : Th fill out} (ht : (t.2 : Nat) < 32) {i y : E} {v : Val} {ly : Loc}
    (hi : X.ev i = .own t (t, 17 + o0 t.2) 0 (.issue .tcLd))
    (hy : X.ev y = .unit i ⟨[ly], .read .weak (.feed .tmem) v⟩) (hly : ∃ c ln col, ly = .cell c ln col) :
    X.Cause g y := by
  classical
  have hro : X.ro = fun a b => a.1 = b.1 ∧ a.2 < b.2 := by obtain ⟨-, -, -, -, hro, -⟩ := hx; exact hro
  have hbw := bar_word hA (fun _ => .refl) hx hd
  have h18 := hx.upTo.own_lt hi
  have hbpt : bp 0 t.2 = 12 + o0 t.2 := by simp [bp, ht]
  obtain ⟨-, bw, w, -, -, hbw'⟩ := bar_at hA (fun _ => .refl) hx hd h t (m := 0) (by norm_num) (by rw [hbpt]; omega)
  obtain ⟨a0, ha0, hr0⟩ := arr_at hA (fun _ => .refl) hx hd h (m := 0) (by norm_num) ⟨_, _, _, hbw'⟩ t0 (.inr rfl)
  have hbp0 : bp 0 t0.2 = 13 := by simp [bp, o0, h00]
  rw [hbp0] at ha0
  rw [hbpt] at hbw'
  obtain ⟨k1, s1, hs1⟩ := hA t
  obtain ⟨f, hf⟩ := hx.own_event (ownAt_of_mem (run_wait hs1 ht (by omega)).2)
  have hsync := hbw.sync h ⟨_, _, _, ha0⟩ ⟨_, _, _, hbw'⟩ hr0.le
  have hbase : X.BasePath a0 i :=
    .tail (.tail (.single (.inr (.inl ⟨hsync, not_restrictedFence_acc ha0, not_restrictedFence_acc hbw'⟩)))
      (.inl ⟨Prog.po_own hro hbw' hf (.inl (by omega)),
        by simp [Exec.tcAfterFence, hf]⟩))
      (.inl ⟨Prog.po_own hro hf hi (.inl (by omega)),
        by simp [Exec.tcgen05, hf, hi, AsyncOp.tcgen05, AsyncOp.committed]⟩)
  have htm : X.space ly = .tmem := by
    obtain ⟨c, ln, col, rfl⟩ := hly
    rw [hx.space]
    rfl
  exact .inl ⟨(fun he => by subst he; rw [hy] at hg; cases hg),
    .inl ⟨⟨a0, i, .single (.inr (.inr (.inr (.inr ⟨Prog.po_own hro hg ha0 (.inl (by norm_num)),
        by simp [Exec.syncTc, Exec.tcgen05, Exec.asyncOp, hg]⟩)))),
        .single (.inl ⟨Exec.obj_unit hy, by simp [Exec.issueOf, hy]⟩), .single hbase⟩,
      (proxy_own hg).trans (proxy_tmem (l := ly) (by simp [Exec.fp, hy]) htm
        (by simp [Exec.operand?, Exec.acc?, hy, Op.operand?])).symm, .inl (proxy_own hg)⟩⟩

set_option maxHeartbeats 4000000 in
/-- **A read of a Tensor Memory cell that writes nothing** is a warp-0 lane's `tcgen05.ld` read of that cell, issued
at record `17 + o0 t`; the grant and the free write, and no other event reaches a cell. -/
theorem cell_reader (hd : decodeKernelText text = .ok d) {e : E} {c ln col : Nat} (hr : X.Reads e) (hnw : ¬X.Writes e)
    (hi : ¬X.IsInit e) (hl : X.In e (.cell c ln col)) : ∃ (t : Th fill out) (i : E) (v : Val), (t.2 : Nat) < 32 ∧
      X.ev i = .own t (t, 17 + o0 t.2) 0 (.issue .tcLd) ∧
      X.ev e = .unit i ⟨[.cell c ln col], .read .weak (.feed .tmem) v⟩ := by
  cases hev : X.ev e with
  | init l v => exact absurd ⟨l, v, hev⟩ hi
  | own t r k y =>
    clear hd
    simp only [Exec.In, Exec.fp, Exec.Reads, Exec.Writes, Exec.acc?, hev] at hl hr hnw
    obtain ⟨i, j, rfl, -, hsh⟩ := own_shape hA hx hev
    simp only [Shape, Shape0, Shape1, SyncEv, BarEv] at hsh
    cases_type* Or And Exists
    all_goals subst_vars
    all_goals simp [Ev.fp, Op.mapR, Op.reads, Op.writes, ta4, tile4, tileB, full8, q4, p8, KLaunch.env, Front.threadEnv] at hl hr hnw
  | unit i b' =>
    simp only [Exec.In, Exec.fp, Exec.Writes, Exec.acc?, hev] at hl hnw
    have h0 : ∀ t : Th fill out, (t.1 : Nat) = 0 := fun t => KLaunch.line_cta t.1
    obtain ⟨t, n, x, hxi, ⟨-, rfl, a, rd, ds, vs, ws, hok, -, ⟨p, hp, rfl⟩ | ⟨-, rfl⟩⟩ | ⟨-, -, v, rfl⟩ |
      ⟨ht, rfl, a, ls, x', m, hc, -, l', hl', rfl⟩⟩ := unit_shape hA hx hev
    · obtain ⟨-, f, -, hrd, -⟩ := hok
      rw [h0 t] at hrd
      obtain ⟨j', -, hj'⟩ := mma_reads_tile hd hrd p.1 (List.of_mem_zip hp).1 _ hl
      simp [tileB] at hj'
    · simp [Op.writes] at hnw
    · simp [Access.signal, full8] at hl
    · simp only [List.mem_singleton] at hl
      subst hl
      exact ⟨t, i, x', ht, by rw [hxi, ld_issue hA hx hxi ht], rfl⟩

/-- **Lane 0's init exists** where a thread's run passed its first `bar.sync 0`: lane 0 arrived there (`arr_at`),
after its init (`run_lead`). -/
theorem lead_init (hd : decodeKernelText text = .ok d) (h : X.Admitted) {t : Th fill out}
    (hl : bp 0 t.2 + 2 ≤ (runs t).length) :
    ∃ (t0 : Th fill out) (i0 : E), (t0.2 : Nat) = 0 ∧ X.ev i0 = .own t0 (t0, 12) 0 (.acc ⟨full8, .fresh c1⟩) := by
  obtain ⟨-, bw, w, -, -, hbw⟩ := bar_at hA (fun _ => .refl) hx hd h t (m := 0) (by norm_num) hl
  obtain ⟨t0, h00⟩ : ∃ t : Th fill out, (t.2 : Nat) = 0 :=
    ⟨(⟨0, by simp [KLaunch.nctas, KLaunch.line]⟩, ⟨0, by simp [KLaunch.nthreads, KLaunch.line]⟩), rfl⟩
  obtain ⟨a0, ha0, -⟩ := arr_at hA (fun _ => .refl) hx hd h (m := 0) (by norm_num) ⟨_, _, _, hbw⟩ t0 (.inr rfl)
  have hbp0 : bp 0 t0.2 = 13 := by simp [bp, o0, h00]
  rw [hbp0] at ha0
  have h14 := hx.upTo.own_lt ha0
  obtain ⟨k0, s0, hs0⟩ := hA t0
  rw [h00] at hs0
  obtain ⟨b, -, hi13⟩ := run_lead hs0 (by omega)
  obtain ⟨i0, hi0⟩ := hx.own_event (ownAt_of_mem hi13)
  exact ⟨t0, i0, h00, hi0⟩

/-- **A wait on `full` that returned means the commit arrived**: without the commit's arrive-on, `full`'s only write
past the launch is its init (`full_writer`), whose first phase no update completes (`Copy.tx_wait` over none). -/
theorem commit_of_wait (hd : decodeKernelText text = .ok d) (h : X.Admitted) {i0 : E} {t0 : Th fill out}
    (hi0 : X.ev i0 = .own t0 (t0, 12) 0 (.acc ⟨full8, .fresh c1⟩)) (h00 : (t0.2 : Nat) = 0) {q : E} {t : Th fill out}
    {w : Val}
    (hq : X.ev q = .own t (t, 15 + o0 t.2) 1 (.acc ⟨full8, .read (.strong .acquire .cta) (.wait (.parity false)) w⟩)) :
    ∃ (t32 : Th fill out) (ic sg : E) (v : Val), (t32.2 : Nat) = 32 ∧
      X.ev ic = .own t32 (t32, 16) 0 (.issue .commit) ∧ X.ev sg = .unit ic (.signal full8 (.mb 1 0) v) := by
  classical
  by_cases hc : ∃ ic sg v, X.ev sg = .unit ic (.signal full8 (.mb 1 0) v)
  · obtain ⟨ic, sg, v, hsg⟩ := hc
    rcases full_writer hA hx (w := sg) (l := .byte "full" (some (0, none)) 0)
        (by simp [Exec.Writes, Exec.acc?, hsg, Access.signal, Op.writes])
        (fun ⟨_, _, h'⟩ => by rw [hsg] at h'; cases h')
        (by simp [Exec.In, Exec.fp, hsg, Access.signal, full8]) (by simp [full8]) with
      ⟨t', -, h'⟩ | ⟨t32, ic', x, v', h32, hic, hsg'⟩
    · rw [hsg] at h'; cases h'
    · rw [hsg] at hsg'
      injection hsg' with hii
      subst hii
      exact ⟨t32, ic, sg, v, h32, by rw [hic, commit_issue hA hx hic h32], hsg⟩
  · exfalso
    have hql : X.SameFp q i0 := fun l => by simp [Exec.In, Exec.fp, hq, hi0, Ev.fp]
    obtain ⟨h1, -⟩ := Copy.tx_wait (A := ∅) (da := fun _ => 1) (dt := fun _ => 0) h (fun w' hw' ⟨l, hlw, hl0⟩ => by
        by_cases hwi : X.IsInit w'
        · exact .inl hwi
        have hl8 : l ∈ full8 := by simpa [Exec.In, Exec.fp, hi0, Ev.fp] using hl0
        rcases full_writer hA hx hw' hwi hlw hl8 with ⟨t', ht', hw''⟩ | ⟨t', i', x', v'', ht', hi', hw''⟩
        · obtain rfl : t' = t0 := KLaunch.line_th_eq (by omega)
          refine .inr (.inl (own_unique hA (fun _ => .refl) hx hw'' hi0 (hx.upTo.own_lt hw'') 0 fun jj z hz _ => ?_))
          simp only [Shape, Shape0, Shape1, SyncEv, BarEv, o0, h00, ↓reduceIte] at hz
          cases_type* Or And Exists <;> omega
        · exact absurd ⟨i', w', v'', hw''⟩ hc)
      hi0 (l0 := .byte "full" (some (0, none)) 0) (by simp [full8]) (init_cause hA hx hd h hi0 h00)
      (fun a ha => by simp at ha) (fun a ha => by simp at ha)
      (fun S hS => by rw [Finset.subset_empty.1 hS]; simp [MbState.txOk, c1])
      (fun S hS _ _ => Finset.subset_empty.1 hS) hq hql
    simp [c1] at h1

/-- **`full`'s one update**: where the commit arrived, `full`'s writes past the launch are its init and the commit's
arrive-on (`full_writer`, `own_unique`, `commit_unique`), a step of one arrival, morally strong with every read of
`full` (`full_reader`, `cta_full`). -/
theorem full_ups (hd : decodeKernelText text = .ok d) {i0 : E} {t0 : Th fill out}
    (hi0 : X.ev i0 = .own t0 (t0, 12) 0 (.acc ⟨full8, .fresh c1⟩)) (h00 : (t0.2 : Nat) = 0)
    {t32 : Th fill out} (h32 : (t32.2 : Nat) = 32) {ic sg : E} {v' : Val}
    (hic : X.ev ic = .own t32 (t32, 16) 0 (.issue .commit)) (hsg : X.ev sg = .unit ic (.signal full8 (.mb 1 0) v')) :
    (∀ w, X.Writes w → X.Overlap w i0 → X.IsInit w ∨ w = i0 ∨ w ∈ ({sg} : Finset E)) ∧
    (∀ a ∈ ({sg} : Finset E), X.Reads a ∧ X.Writes a ∧ ¬X.IsInit a ∧ X.SameFp a i0 ∧
      X.wv a = (Upd.mbStep 1 0 (X.rv a)).getD (X.rv a)) ∧
    ∀ a ∈ ({sg} : Finset E), ∀ b, X.Reads b → X.SameFp b i0 → ¬X.IsInit b → X.MorallyStrong a b := by
  classical
  refine ⟨fun w' hw' ⟨l, hlw, hl0⟩ => ?_, fun a' ha' => ?_, fun a' ha' b hb hbl hbi => ?_⟩
  · by_cases hwi : X.IsInit w'
    · exact .inl hwi
    have hl8 : l ∈ full8 := by simpa [Exec.In, Exec.fp, hi0, Ev.fp] using hl0
    rcases full_writer hA hx hw' hwi hlw hl8 with ⟨t', ht', hw''⟩ | ⟨t', i', x', v'', ht', hi', hw''⟩
    · obtain rfl : t' = t0 := KLaunch.line_th_eq (by omega)
      refine .inr (.inl (own_unique hA (fun _ => .refl) hx hw'' hi0 (hx.upTo.own_lt hw'') 0 fun jj z hz _ => ?_))
      simp only [Shape, Shape0, Shape1, SyncEv, BarEv, o0, h00, ↓reduceIte] at hz
      cases_type* Or And Exists <;> omega
    · obtain rfl : t' = t32 := KLaunch.line_th_eq (by omega)
      have hic' : i' = ic := own_unique hA (fun _ => .refl) hx hi' hic (hx.upTo.own_lt hi') 0 fun jj z hz _ => by
        simp only [Shape, Shape0, Shape1, SyncEv, BarEv, o0, o32, h32, ↓reduceIte] at hz
        cases_type* Or And Exists <;> omega
      subst hic'
      exact .inr (.inr (Finset.mem_singleton.2 (commit_unique hA hx hw'' hsg hic h32)))
  · rw [Finset.mem_singleton] at ha'
    subst ha'
    exact ⟨by simp [Exec.Reads, Exec.acc?, hsg, Access.signal, Op.reads],
      by simp [Exec.Writes, Exec.acc?, hsg, Access.signal, Op.writes], (fun ⟨_, _, h⟩ => by rw [hsg] at h; cases h),
      fun l => by simp [Exec.In, Exec.fp, hsg, hi0, Access.signal, Ev.fp],
      by simp [Exec.wv, Exec.rv, Exec.acc?, hsg, Access.signal, Upd.eval, Op.rv?]⟩
  · rw [Finset.mem_singleton] at ha'
    subst ha'
    have hl0 : X.In b (.byte "full" (some (0, none)) 0) :=
      (hbl _).2 (by simp [Exec.In, Exec.fp, hi0, Ev.fp, full8])
    obtain ⟨hsb, hpb, hfb⟩ := full_reader hA hx hd hb hbi hl0 (by simp [full8])
    have hfs : X.fp a' = full8 := by simp [Exec.fp, hsg, Access.signal]
    exact MorallyStrong.of_strong (by simp [Exec.strong, Exec.scope?, Exec.acc?, hsg, Access.signal, Op.scope?])
      hsb ((cta_full hA hx hfs fun ⟨_, _, h⟩ => by rw [hsg] at h; cases h).trans (cta_full hA hx hfb hbi).symm)
      (by rw [hpb]; simp [Exec.proxy, hsg, Access.signal, Op.operand?, Op.obj, Upd.obj]) (hfs.trans hfb.symm)

/-- **The multiply's write of D is caused before each lane's `tcgen05.ld` read** (`handoff`): the lane's wait on
`full` returned (its run reaches the load, `run_wait`), so the commit arrived (`commit_of_wait`); lane 0's init exists
(`lead_init`). -/
theorem mma_ld (hd : decodeKernelText text = .ok d) (h : X.Admitted) {t32 : Th fill out} (h32 : (t32.2 : Nat) = 32)
    {j x : E} {a : Nat} {ds : List Loc} {n : Nat} {lx : Loc}
    (hj : X.ev j = .own t32 (t32, 15) 0 (.issue (.mma a (128, 8) []))) (hxw : X.ev x = .unit j ⟨ds, .write .weak n⟩)
    (hlx : lx ∈ ds) (hcell : ∃ c ln col, lx = .cell c ln col) {t : Th fill out} (ht : (t.2 : Nat) < 32) {i y : E}
    {v : Val} {ly : Loc} (hi : X.ev i = .own t (t, 17 + o0 t.2) 0 (.issue .tcLd))
    (hy : X.ev y = .unit i ⟨[ly], .read .weak (.feed .tmem) v⟩) (hly : ∃ c ln col, ly = .cell c ln col) :
    X.Cause x y := by
  have h18 := hx.upTo.own_lt hi
  have hbpt : bp 0 t.2 = 12 + o0 t.2 := by simp [bp, ht]
  obtain ⟨t0, i0, h00, hi0⟩ := lead_init hA hx hd h (t := t) (by omega)
  obtain ⟨k1, s1, hs1⟩ := hA t
  obtain ⟨⟨w, hqp⟩, hfp⟩ := run_wait hs1 ht (by omega)
  obtain ⟨q, hq⟩ := hx.own_event (ownAt_of_mem hqp)
  obtain ⟨f, hf⟩ := hx.own_event (ownAt_of_mem hfp)
  obtain ⟨t32', ic, sg, v', h32', hic, hsg⟩ := commit_of_wait hA hx hd h hi0 h00 hq
  obtain rfl : t32' = t32 := KLaunch.line_th_eq (h32'.trans h32.symm)
  exact handoff hA hx hd h hi0 h00 h32 hj hxw hlx hcell hic hsg hq hf hi hy hly

/-- **The multiply's write of D is caused before lane 0's free**: lane 0's run passed its wait on `full` and its
after-fence (`run_wait`), so the commit arrived (`commit_of_wait`); the commit's arrive-on reports the write
(`commit_reports`) and synchronizes with the wait (`LemSync.handoff_sync` over `full_ups`), which precedes the free
(record 28), a synchronous `tcgen05` instruction at the path's end (`EndEdge`; the after-fence between, record 17,
passes nothing on, D-ORD); both generic (`proxy_tmem`). -/
theorem mma_free (hd : decodeKernelText text = .ok d) (h : X.Admitted) {t32 : Th fill out} (h32 : (t32.2 : Nat) = 32)
    {j x : E} {a : Nat} {ds : List Loc} {n : Nat} {lx : Loc}
    (hj : X.ev j = .own t32 (t32, 15) 0 (.issue (.mma a (128, 8) []))) (hxw : X.ev x = .unit j ⟨ds, .write .weak n⟩)
    (hlx : lx ∈ ds) (hcell : ∃ c ln col, lx = .cell c ln col) {t0 : Th fill out} (h00 : (t0.2 : Nat) = 0) {g : E}
    {a' : Nat} {cs : List Loc} {u : Val}
    (hg : X.ev g = .own t0 (t0, 28) 2 (.acc ⟨cs, .rmw .weak (.dealloc a' 1) none u⟩)) : X.Cause x g := by
  classical
  have hro : X.ro = fun a b => a.1 = b.1 ∧ a.2 < b.2 := by obtain ⟨-, -, -, -, hro, -⟩ := hx; exact hro
  have h29 := hx.upTo.own_lt hg
  have ho : o0 t0.2 = 1 := by simp [o0, h00]
  have hbp0 : bp 0 t0.2 = 13 := by simp [bp, o0, h00]
  obtain ⟨k0, s0, hs0⟩ := hA t0
  obtain ⟨⟨w, hqp⟩, -⟩ := run_wait hs0 (by omega) (by omega)
  obtain ⟨q, hq⟩ := hx.own_event (ownAt_of_mem hqp)
  obtain ⟨t0', i0, h00', hi0⟩ := lead_init hA hx hd h (t := t0) (by omega)
  obtain ⟨t32', ic, sg, v', h32', hic, hsg⟩ := commit_of_wait hA hx hd h hi0 h00' hq
  obtain rfl : t32' = t32 := KLaunch.line_th_eq (h32'.trans h32.symm)
  obtain ⟨hw, harr, hs⟩ := full_ups hA hx hd hi0 h00' h32 hic hsg
  have hql : X.SameFp q i0 := fun l => by simp [Exec.In, Exec.fp, hq, hi0, Ev.fp]
  have hrd : X.Reads q := by simp [Exec.Reads, Exec.acc?, hq, Op.reads]
  have hsA : sg ∈ ({sg} : Finset E) := Finset.mem_singleton_self sg
  have hsync : X.Sync sg q := LemSync.handoff_sync (harr sg hsA).2.1
    (by simp [Exec.rel, Exec.acc?, hsg, Access.signal, Op.rel]) hq (by simp [Exec.acq, Exec.acc?, hq, Op.mapR, Op.acq])
    (LemSync.mb_obs_all (da := fun _ => 1) (dt := fun _ => 0) h hw hi0 (init_cause hA hx hd h hi0 h00') harr hs
      (fun S hS => ⟨by simpa [c1] using Finset.card_le_card hS, by simp [MbState.txOk], .inl (by simp)⟩)
      (fun S hS h1 _ => Finset.eq_of_subset_of_card_le hS (by
        rw [← Finset.card_eq_sum_ones] at h1; rw [Finset.card_singleton, h1]; decide)) hq hql sg hsA)
    (hs sg hsA q hrd hql (not_init_own hq))
  have hrep : X.CompletedBy x sg := commit_reports (c := .mma a (128, 8) []) ⟨by simp [Exec.issueOf, hxw], by simp [Exec.asyncOp, hj]⟩
    (Exec.obj_unit hxw) rfl (Prog.po_own hro hj hic (.inl (by norm_num))) (by simp [Exec.asyncOp, hic]) hsg
  have hns : ¬X.IsRestrictedFence sg := fun ⟨_, _, _, _, h'⟩ => by rw [hsg] at h'; cases h'
  have hbase : X.BasePath sg q := Sync.base hsync hns (not_restrictedFence_acc hq)
  have htm : X.space lx = .tmem := by
    obtain ⟨c, ln, col, rfl⟩ := hcell
    rw [hx.space]
    rfl
  have px : X.proxy x = .generic := proxy_tmem (l := lx) (by simpa [Exec.fp, hxw] using hlx) htm
    (by simp [Exec.operand?, Exec.acc?, hxw, Op.operand?])
  exact .inl ⟨(fun he => by subst he; rw [hg] at hxw; cases hxw),
    .inl ⟨⟨sg, q, .single (.inl hrep), .single (.inr ⟨Prog.po_own hro hq hg (.inl (by omega)),
      by simp [Exec.syncTc, Exec.tcgen05, Exec.asyncOp, hg]⟩), .single hbase⟩, px.trans (proxy_own hg).symm, .inl px⟩⟩

set_option maxHeartbeats 4000000 in
/-- **No race at a Tensor Memory cell**: of its writes and reads (`cell_writer`, `cell_reader`), the grant is caused
before the free (program order), the multiply's write of D (`grant_cause`) and each lane's read (`grant_ld`); each
lane's read before the free (`free_cause`); the multiply's write of D before each lane's read (`mma_ld`) and the free
(`mma_free`); the grant, the free and the multiply's write are one each (`own_unique`, `mma_write_unique`). -/
theorem no_race_cell (hd : decodeKernelText text = .ok d) (h : X.Admitted)
    {a b : E} {c ln col : Nat} (hab : a ≠ b) (hwa : X.Writes a) (hmb : X.IsMemOp b) (hia : ¬X.IsInit a)
    (hib : ¬X.IsInit b) (hla : X.In a (.cell c ln col)) (hlb : X.In b (.cell c ln col)) :
    X.AtomicWith a b ∨ X.Cause a b ∨ X.Cause b a := by
  classical
  have hro : X.ro = fun a b => a.1 = b.1 ∧ a.2 < b.2 := by obtain ⟨-, -, -, -, hro, -⟩ := hx; exact hro
  have kind : ∀ {e : E}, X.IsMemOp e → ¬X.IsInit e → X.In e (.cell c ln col) →
      (∃ (t : Th fill out) (bb : Nat) (cs : List Loc) (u : Val), (t.2 : Nat) = 0 ∧
        ((launch fill out).env d t.1 t.2).span (32 * bb) 128 32 = some cs ∧
        X.ev e = .own t (t, 3) 3 (.acc ⟨cs, .rmw .weak (.alloc bb 1) none u⟩)) ∨
      (∃ (t : Th fill out) (a : Nat) (cs : List Loc) (u : Val), (t.2 : Nat) = 0 ∧
        ((launch fill out).env d t.1 t.2).span a 128 32 = some cs ∧
        X.ev e = .own t (t, 28) 2 (.acc ⟨cs, .rmw .weak (.dealloc a 1) none u⟩)) ∨
      (∃ (t : Th fill out) (j : E) (a : Nat) (ds : List Loc) (n : Nat), (t.2 : Nat) = 32 ∧
        X.ev j = .own t (t, 15) 0 (.issue (.mma a (128, 8) [])) ∧ X.ev e = .unit j ⟨ds, .write .weak n⟩) ∨
      ∃ (t : Th fill out) (i : E) (v : Val), (t.2 : Nat) < 32 ∧ X.ev i = .own t (t, 17 + o0 t.2) 0 (.issue .tcLd) ∧
        X.ev e = .unit i ⟨[.cell c ln col], .read .weak (.feed .tmem) v⟩ := fun {e} hm hi hl => by
    by_cases hw : X.Writes e
    · rcases cell_writer hA hx hw hi hl with ⟨t, bb, cs, u, ht, hcs, he⟩ | ⟨t, a, cs, u, ht, hcs, he⟩ |
          ⟨t, j, x, a, rd, ds, vs, ws, h32, hj, -, -, he⟩
      · exact .inl ⟨t, bb, cs, u, ht, hcs, he⟩
      · exact .inr (.inl ⟨t, a, cs, u, ht, hcs, he⟩)
      · obtain ⟨a', rfl⟩ := mma_issue hA hx hj h32
        exact .inr (.inr (.inl ⟨t, j, a', ds, _, h32, hj, he⟩))
    · exact .inr (.inr (.inr (cell_reader hA hx hd (hm.resolve_right hw) hw hi hl)))
  have hlx : ∀ {e j : E} {ds : List Loc} {n : Nat}, X.ev e = .unit j ⟨ds, .write .weak n⟩ →
      X.In e (.cell c ln col) → Loc.cell c ln col ∈ ds := fun he hl => by simpa [Exec.In, Exec.fp, he] using hl
  rcases kind (.inr hwa) hia hla with ⟨t0, bb, cs, u, h00, hcs, ha⟩ | ⟨t0, a0, cs, u, h00, hcs, ha⟩ |
      ⟨t32, j, a', ds, n, h32, hj, ha⟩ | ⟨t, i, v, ht, hi, ha⟩
  · -- the grant
    rcases kind hmb hib hlb with ⟨t1, bb', cs', u', h10, hcs', hb⟩ | ⟨t1, a1, cs', u', h10, hcs', hb⟩ |
        ⟨t32, j, a'', ds, n, h32, hj, hb⟩ | ⟨t, i, v, ht, hi, hb⟩
    · obtain rfl := KLaunch.line_th_eq (h10.trans h00.symm)
      exact absurd (own_unique hA (fun _ => .refl) hx ha hb (hx.upTo.own_lt ha) 0 fun jj z hz _ => by
        simp only [Shape, Shape0, Shape1, SyncEv, BarEv, o0, h00, ↓reduceIte] at hz
        cases_type* Or And Exists <;> omega) hab
    · obtain rfl := KLaunch.line_th_eq (h10.trans h00.symm)
      exact .inr (.inl (cause_of_po hro ha hb (.inl (by norm_num))))
    · exact .inr (.inl (grant_cause hA hx hd h ha h00 h32 hj hb (hlx hb hlb) ⟨_, _, _, rfl⟩))
    · exact .inr (.inl (grant_ld hA hx hd h ha h00 ht hi hb ⟨_, _, _, rfl⟩))
  · -- the free
    rcases kind hmb hib hlb with ⟨t1, bb', cs', u', h10, hcs', hb⟩ | ⟨t1, a1, cs', u', h10, hcs', hb⟩ |
        ⟨t32, j, a'', ds, n, h32, hj, hb⟩ | ⟨t, i, v, ht, hi, hb⟩
    · obtain rfl := KLaunch.line_th_eq (h10.trans h00.symm)
      exact .inr (.inr (cause_of_po hro hb ha (.inl (by norm_num))))
    · obtain rfl := KLaunch.line_th_eq (h10.trans h00.symm)
      exact absurd (free_unique hA hx h00 hcs hcs' ha hb) hab
    · exact .inr (.inr (mma_free hA hx hd h h32 hj hb (hlx hb hlb) ⟨_, _, _, rfl⟩ h00 ha))
    · exact .inr (.inr (free_cause hA hx hd h ht hi hb ⟨_, _, _, rfl⟩ h00 ha))
  · -- the multiply's write of D
    rcases kind hmb hib hlb with ⟨t1, bb', cs', u', h10, hcs', hb⟩ | ⟨t1, a1, cs', u', h10, hcs', hb⟩ |
        ⟨t32', j', a'', ds', n', h32', hj', hb⟩ | ⟨t, i, v, ht, hi, hb⟩
    · exact .inr (.inr (grant_cause hA hx hd h hb h10 h32 hj ha (hlx ha hla) ⟨_, _, _, rfl⟩))
    · exact .inr (.inl (mma_free hA hx hd h h32 hj ha (hlx ha hla) ⟨_, _, _, rfl⟩ h10 hb))
    · obtain rfl : t32' = t32 := KLaunch.line_th_eq (h32'.trans h32.symm)
      obtain rfl : j' = j := own_unique hA (fun _ => .refl) hx hj' hj (hx.upTo.own_lt hj') 0 fun jj z hz _ => by
        simp only [Shape, Shape0, Shape1, SyncEv, BarEv, o0, o32, h32, ↓reduceIte] at hz
        cases_type* Or And Exists <;> omega
      exact absurd (mma_write_unique hA hx hj ha hb hwa (by simp [Exec.Writes, Exec.acc?, hb, Op.writes])) hab
    · exact .inr (.inl (mma_ld hA hx hd h h32 hj ha (hlx ha hla) ⟨_, _, _, rfl⟩ ht hi hb ⟨_, _, _, rfl⟩))
  · -- a lane's read writes nothing
    exact absurd hwa (by simp [Exec.Writes, Exec.acc?, ha, Op.writes])

/-- **No data race** (`Exec.no_race_of`): of a write and another access of a location, not of one unit, the two are
atomic with each other or ordered by causality, by the location's kind (`loc_kind`): a global or parameter byte
(`no_race_glob`), a shared byte (`no_race_shared`), a Tensor Memory cell (`no_race_cell`), an object's word
(`no_race_word`). -/
theorem no_race (hd : decodeKernelText text = .ok d) (h : X.Admitted) : ¬X.Race := by
  classical
  refine Exec.no_race_of fun a b l hab hwa hmb hia hib hla hlb _ => ?_
  rcases loc_kind hA hx hd hla hia with hg | ⟨nm, bb, rfl⟩ | ⟨ln, col, rfl⟩ | ⟨c, rfl | ⟨w, m, rfl⟩ | rfl⟩
  · exact (no_race_glob hA hx hd h hg hab hwa hmb hia hib hla hlb).elim
  · exact no_race_shared hA hx hd h hab hwa hmb hia hib hla hlb
  · exact no_race_cell hA hx hd h hab hwa hmb hia hib hla hlb
  · exact .inl (no_race_word hA hx hd (.inr hwa) hmb hia hib hla hlb (.inl ⟨c, 0, rfl⟩))
  · exact .inl (no_race_word hA hx hd (.inr hwa) hmb hia hib hla hlb (.inr (.inl ⟨c, w, m, rfl⟩)))
  · exact .inl (no_race_word hA hx hd (.inr hwa) hmb hia hib hla hlb (.inr (.inr ⟨c, rfl⟩)))

end Exec

#print axioms word_obj
#print axioms no_race_word
#print axioms no_race_full
#print axioms no_race_glob
#print axioms no_race_shared
#print axioms grant_ld
#print axioms commit_of_wait
#print axioms full_ups
#print axioms mma_ld
#print axioms mma_free
#print axioms cell_reader
#print axioms no_race_cell
#print axioms no_race

end Lachesis.MmaHandoff
