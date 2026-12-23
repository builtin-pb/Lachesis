import Proofs.Small.CopyHandoff.Kernel
import Proofs.Kit.Round
import Proofs.Kit.Phase
import Proofs.Kit.Shape
import Proofs.Kit.Warp.Sites

/-!
# The bulk copy hand-off's facts, for every launch of one CTA with a one-dimensional block of 1 to 1024 threads

`Kernel.lean`'s kernel, in every admitted execution of complete runs whose input is 16 initialized, 16-aligned bytes
and whose output, in another allocation, has a 4-aligned word per thread: each thread's output word holds the input's
word `tid % 4` (`output`). The copy's facts are `Proofs/Kit/Copy.lean`'s, for any program: its unit's events
(`Prog.Executes.tile_events`), its completion counted on the mbarrier with thread 0's `expect_tx` (`LemSync.mb_obs_all`), the
init before its signal (`Copy.init_signal`), and its write caused before each reader's load (`Exec.bulk_publishes`). What
is the kernel's own: which of its records access what (`Shape`), the barrier's word (`bar_word`), its mbarrier's
writes and reads, and its loads' values. `bounded`: no run has more than 41 records.

Over runs stopped anywhere (each thread's run from its start, `hrun`): every record is of a kind `Kind` lists
(`kinds`, from the annotation at any line), so every meeting offers line 5 (`meet_site`); a parameter load returns its
argument, records issued past failed lines included (`param_val`, as no step writes a parameter's byte); hence
`defined`: nothing is stuck. The section `Exec`'s facts hold over runs stopped anywhere (the
annotation at any line, `hA`): `Fault.lean` proves `no_fault` on them, and `Ends.lean` `no_hang`
(the program does not hang, `Prog.Hangs`).
-/

namespace Lachesis.CopyHandoff

open Lachesis Lachesis.Front Lachesis.Exec

set_option linter.unusedSectionVars false

/-! ## A complete run's events -/

/-- **A complete run's records**: the annotation at the exited line (`th_full`). -/
def Full (env : Env Reg Loc) (t : Nat) (rs : List (StepOut Loc)) : Prop := ∃ s, ann env t 20 s rs

/-- Thread 0's records after the barrier are two more than another's. -/
def off (t : Nat) : Nat := if t = 0 then 2 else 0

/-- **What a thread's event is**, by its position: its parameter loads; thread 0's `mbarrier.init`; the barrier's
meeting, its warp arrival and wait, its arrival at the barrier's word and its wait for a phase (record 5); thread 0's arrive and copy issue; the wait
loop's first attempt and wait; the slot load; the output store; the exit. -/
def Shape (env : Env Reg Loc) (t : Nat) (i k j : Nat) (x : Ev Loc) : Prop :=
  (i = 0 ∧ k = 0 ∧ j = 0 ∧ ∃ w0, x = .acc ⟨p0, .read .weak .ret w0⟩) ∨
  (i = 1 ∧ k = 0 ∧ j = 0 ∧ ∃ w1, x = .acc ⟨p1, .read .weak .ret w1⟩) ∨
  (t = 0 ∧ i = 4 ∧ k = 0 ∧ j = 0 ∧ x = .acc ⟨f8, .fresh c1⟩) ∨
  (i = 5 ∧ k = 0 ∧ j = 0 ∧ ∃ ins, x = .meet (env.meet 0) { site := 5, arg := 0 } ins) ∨
  (i = 5 ∧ k = 0 ∧ j = 1 ∧ ∃ u0, x = .acc ⟨[env.meet 0], .rmw .weak .rendezvousArrive none u0⟩) ∨
  (i = 5 ∧ k = 1 ∧ j = 0 ∧ ∃ w0, x = .acc ⟨[env.meet 0], .read .weak (.wait (.reached (env.peers))) w0⟩) ∨
  (i = 5 ∧ k = 2 ∧ j = 0 ∧ ∃ u, x = .acc ⟨[env.bar 0], .rmw (.strong (.relaxed, .release) .cta) (.bar (0, none) 0 env.ctaSize (weight env)) none u⟩) ∨
  (i = 5 ∧ k = 3 ∧ j = 0 ∧ ∃ q w, x = .acc ⟨[env.bar 0], .read (.strong .acquire .cta) (.wait (.past q)) w⟩) ∨
  (t = 0 ∧ i = 7 ∧ k = 0 ∧ j = 0 ∧ ∃ v, x = .acc ⟨f8, .rmw (.strong (.relaxed, .release) .cta) (.mb 1 16) (some .ret) v⟩) ∨
  (t = 0 ∧ i = 8 ∧ k = 0 ∧ j = 0 ∧ x = .issue .bulkMb) ∨
  (i = 7 + off t ∧ k = 0 ∧ j = 0 ∧ ∃ v, x = .acc ⟨f8, .read (.strong .relaxed .cta) (.test (.parity false)) v⟩) ∨
  (i = 7 + off t ∧ k = 1 ∧ j = 0 ∧ ∃ w, x = .acc ⟨f8, .read (.strong .acquire .cta) (.wait (.parity false)) w⟩) ∨
  (i = 12 + off t ∧ k = 0 ∧ j = 0 ∧ ∃ v, x = .acc ⟨(sw (t % 4)), .read .weak .ret v⟩) ∨
  (i = 15 + off t ∧ k = 0 ∧ j = 0 ∧ ∃ q ls n, env.bytes (.sp .global) 4 4 (gaddr q t % 2 ^ 64) = some ls ∧
    x = .acc ⟨ls, .write .weak n⟩) ∨
  (i = 16 + off t ∧ k = 0 ∧ j = 0 ∧ x = .exit)

set_option maxHeartbeats 4000000 in
/-- **A run's events by position**, in a run stopped anywhere (the annotation at any line `k`): each of its records'
events is of the shape `Shape` gives at its position. -/
theorem shape {env : Env Reg Loc} {t k : Nat} {s : TState Reg} {rs : List (StepOut Loc)} (hA : ann env t k s rs)
    {i k' j : Nat} {x : Ev Loc} (hp : (i, k', j, x) ∈ positions rs) : Shape env t i k' j x := by
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k
  all_goals simp only [ann, Mid] at hA
  all_goals try casesm* _ ∧ _, ∃ _, _, _ ∨ _
  all_goals try subst_vars
  all_goals simp only [positions, posFrom, pre, e, ld, ini, barRec, badRec, arr, cp, tileRec, List.isEmpty_nil, wt, st, ex,
    List.cons_append, List.nil_append, List.zipIdx_cons, List.zipIdx_nil, List.flatMap_cons, List.flatMap_nil,
    List.map_cons, List.map_nil, List.append_nil, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
    ↓reduceIte, zero_add, Nat.reduceAdd] at hp
  all_goals simp only [Shape, off, ↓reduceIte]
  all_goals try split_ifs at hp ⊢
  all_goals try simp only [List.zipIdx_cons, List.zipIdx_nil, List.flatMap_cons, List.flatMap_nil, List.map_cons,
    List.map_nil, List.append_nil, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, zero_add,
    List.nil_append, List.cons_append] at hp
  all_goals try casesm* _ ∨ _
  all_goals try casesm* _ ∧ _
  all_goals try subst_vars
  all_goals first | contradiction | (simp; done) | (simp; exact ⟨_, ‹_›⟩)

/-- A complete run's records start no unit but thread 0's copy (record 8), from the input pointer's 16 bytes. -/
theorem full_unit {env : Env Reg Loc} {t : Nat} {rs : List (StepOut Loc)} (hF : Full env t rs) {n : Nat} {r : StepOut Loc}
    (hr : rs[n]? = some r) (hu : r.unit ≠ []) :
    t = 0 ∧ n = 8 ∧ ∃ w0 q0 ls v w, Loaded 8 w0 q0 ∧ rs[0]? = some (ld p0 w0) ∧
      env.bytes (.sp .global) 16 16 (q0 % 2 ^ 64) = some ls ∧ r = cp ls v w := by
  obtain ⟨-, -, w0, q0, w1, q1, h0, -, ins, u0, w0', u, w, M, v, w', y, n', ls, hM, -, -, rfl⟩ := hF
  rcases hM with ⟨rfl, v1, ls1, v2, w2, hls1, rfl⟩ | ⟨ht, rfl⟩
  · refine ⟨rfl, ?_⟩
    rcases n with _ | _ | _ | _ | _ | _ | _ | _ | _ | n
    all_goals simp [pre, e, ld, ini, barRec, arr, cp, tileRec, wt, st, ex] at hr
    all_goals try (subst hr; simp at hu; done)
    · exact ⟨rfl, w0, q0, ls1, v2, w2, h0, by simp [pre], hls1, hr.symm⟩
    · rcases n with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | n
      all_goals simp at hr
      all_goals subst hr; simp at hu
  · exfalso
    rcases n with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | n
    all_goals simp [pre, ht, e, ld, barRec, wt, st, ex] at hr
    all_goals subst hr; simp at hu

/-- **What comes before a record past the barrier**, in a run stopped anywhere: the barrier's record 5 (`barRec`, not a
failed meeting, after which the run stops). -/
theorem stop_bar {env : Env Reg Loc} {t k : Nat} {s : TState Reg} {rs : List (StepOut Loc)} (hA : ann env t k s rs)
    {n : Nat} {r : StepOut Loc} (hn : 5 < n) (hr : rs[n]? = some r) :
    ∃ i u0 w0 u w, rs[5]? = some (barRec env 0 5 i u0 w0 u w) := by
  have hlen := (List.getElem?_eq_some_iff.1 hr).1
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k
  all_goals simp only [ann, Mid] at hA
  all_goals try casesm* _ ∧ _, ∃ _, _, _ ∨ _
  all_goals try subst_vars
  all_goals simp [pre, badRec] at hlen ⊢
  all_goals first | omega | exact ⟨_, _, _, _, _, rfl⟩

/-- **Thread 0's init before a record past it**, in a run stopped anywhere: record 4 is the `mbarrier.init`. -/
theorem stop_ini {env : Env Reg Loc} {k : Nat} {s : TState Reg} {rs : List (StepOut Loc)} (hA : ann env 0 k s rs)
    {n : Nat} {r : StepOut Loc} (hn : 4 < n) (hr : rs[n]? = some r) : rs[4]? = some ini := by
  have hlen := (List.getElem?_eq_some_iff.1 hr).1
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k
  all_goals simp only [ann, Mid] at hA
  all_goals try casesm* _ ∧ _, ∃ _, _, _ ∨ _
  all_goals try subst_vars
  all_goals try contradiction
  all_goals simp [pre, badRec] at hlen ⊢
  all_goals omega

/-- **The wait before a record past the wait loop**, in a run stopped anywhere: record `7 + off t` is the wait loop's. -/
theorem stop_wait {env : Env Reg Loc} {t k : Nat} {s : TState Reg} {rs : List (StepOut Loc)} (hA : ann env t k s rs)
    {n : Nat} {r : StepOut Loc} (hn : 7 + off t < n) (hr : rs[n]? = some r) : ∃ v w, rs[7 + off t]? = some (wt v w) := by
  have hlen := (List.getElem?_eq_some_iff.1 hr).1
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k
  all_goals simp only [ann, Mid] at hA
  all_goals try casesm* _ ∧ _, ∃ _, _, _ ∨ _
  all_goals try subst_vars
  all_goals simp only [off, ↓reduceIte] at hn ⊢
  all_goals try split_ifs at hn ⊢
  all_goals simp [pre, badRec] at hlen ⊢
  all_goals omega

/-- **A store's bytes**, in a run stopped anywhere: record `15 + off t` is the store, which writes the 4 global bytes at the
output word's address from the pointer record 1 loaded. -/
theorem stop_store {env : Env Reg Loc} {t k : Nat} {s : TState Reg} {rs : List (StepOut Loc)} (hA : ann env t k s rs)
    {r : StepOut Loc} (hr : rs[15 + off t]? = some r) :
    ∃ w1 q1 ls n, Loaded 8 w1 q1 ∧ rs[1]? = some (ld p1 w1) ∧
      env.bytes (.sp .global) 4 4 (gaddr q1 t % 2 ^ 64) = some ls ∧ r = st ls n := by
  have hlen := (List.getElem?_eq_some_iff.1 hr).1
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k
  all_goals simp only [ann, Mid] at hA
  all_goals try casesm* _ ∧ _, ∃ _, _, _ ∨ _
  all_goals try subst_vars
  all_goals simp only [off, ↓reduceIte] at hr hlen
  all_goals try split_ifs at hr hlen
  all_goals simp [pre, badRec, e, ld, ini, arr, cp, tileRec, wt, st, ex] at hlen hr ⊢
  all_goals first | omega | (subst hr; exact ⟨_, ‹_›, _, ‹_›, _, rfl⟩)

/-- **Thread 0's copy**, in a run stopped anywhere: its record 8, from the 16 global bytes at the input pointer record 0
loaded, follows its `mbarrier.init` (record 4) and its arrive (record 7). -/
theorem stop_copy {env : Env Reg Loc} {k : Nat} {s : TState Reg} {rs : List (StepOut Loc)} (hA : ann env 0 k s rs)
    {r : StepOut Loc} (hr : rs[8]? = some r) :
    ∃ q0 ls w0 v va w, env.bytes (.sp .global) 16 16 (q0 % 2 ^ 64) = some ls ∧ Loaded 8 w0 q0 ∧
      rs[0]? = some (ld p0 w0) ∧ rs[4]? = some ini ∧ rs[7]? = some (arr va) ∧ r = cp ls v w := by
  have hlen := (List.getElem?_eq_some_iff.1 hr).1
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k
  all_goals simp only [ann, Mid] at hA
  all_goals try casesm* _ ∧ _, ∃ _, _, _ ∨ _
  all_goals try subst_vars
  all_goals try contradiction
  all_goals simp [pre] at hlen hr ⊢
  all_goals first | omega | (subst hr; exact ⟨_, _, ‹_›, _, ‹_›, rfl, _, _, rfl⟩)

/-- **The kinds of a thread's records** (`ann`, any line): a register-only line's, a load, thread 0's init, arrive and
copy (from 16 global bytes), the wait loop's, a store to 4 global bytes, the exit, the barrier's and its failed
meeting's. -/
def Kind (env : Env Reg Loc) (r : StepOut Loc) : Prop :=
  r = e ∨ (∃ ls v, r = ld ls v) ∨ r = ini ∨ (∃ v, r = arr v) ∨
  (∃ a ls v w, env.bytes (.sp .global) 16 16 a = some ls ∧ r = cp ls v w) ∨ (∃ v w, r = wt v w) ∨
  (∃ a ls n, env.bytes (.sp .global) 4 4 a = some ls ∧ r = st ls n) ∨ r = ex ∨
  (∃ i u0 w0 u w, r = barRec env 0 5 i u0 w0 u w) ∨ ∃ i, r = badRec env 0 5 i

set_option maxHeartbeats 1000000 in
theorem kinds {env : Env Reg Loc} {t k : Nat} {s : TState Reg} {rs : List (StepOut Loc)} (hA : ann env t k s rs) :
    ∀ r ∈ rs, Kind env r := by
  intro r hr
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k
  all_goals simp only [ann, Mid] at hA
  all_goals try casesm* _ ∧ _, ∃ _, _, _ ∨ _
  all_goals try subst_vars
  all_goals simp only [pre, List.mem_cons, List.not_mem_nil, or_false, List.cons_append, List.nil_append] at hr ⊢
  all_goals try casesm* _ ∨ _
  all_goals try subst_vars
  all_goals first
    | exact .inl rfl
    | exact .inr (.inl ⟨_, _, rfl⟩)
    | exact .inr (.inr (.inr (.inl ⟨_, rfl⟩)))
    | exact .inr (.inr (.inr (.inr (.inl ⟨_, _, _, _, ‹_›, rfl⟩))))
    | exact .inr (.inr (.inr (.inr (.inr (.inl ⟨_, _, rfl⟩)))))
    | exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, _, _, ‹_›, rfl⟩))))))
    | exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))
    | exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, _, _, _, _, rfl⟩))))))))
    | exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨_, rfl⟩))))))))
    | (split_ifs <;> first | exact .inl rfl | exact .inr (.inr (.inl rfl)))


/-! ## The launch -/

/-- The launches: one CTA, its block `B` threads in one dimension, the input and output pointers. -/
abbrev launch (B src dst : Nat) (allocs : List Alloc) : KLaunch := KLaunch.line 1 B 0 [src, dst] allocs

/-- A launch's thread. -/
abbrev Th (B src dst : Nat) (allocs : List Alloc) :=
  Fin (launch B src dst allocs).nctas × Fin (launch B src dst allocs).nthreads

/-- The slot word's address in a window at 0. -/
theorem saddr_zero (t : Nat) : saddr 0 t = 1040 + 4 * (t % 4) := by
  have h3 : t &&& 3 = t % 4 := Nat.and_two_pow_sub_one_eq_mod t 2
  have h4 : t % 4 < 4 := Nat.mod_lt _ (by norm_num)
  have hm : Nat.min (2 % 2 ^ 32) 32 = 2 := by decide
  simp only [saddr, AluOp.apply, h3, zero_add, Nat.shiftLeft_eq, hm]
  omega

/-- The output word's address, inside the 64-bit range. -/
theorem gaddr_eq {q t : Nat} (ht : t < 2 ^ 32) (h : q + 4 * t < 2 ^ 64) : gaddr q t = q + 4 * t := by
  simp only [gaddr, AluOp.apply, product, ofInt, Bool.false_eq_true, ite_false, Nat.mod_eq_of_lt ht]
  have h4 : (4 : Nat) % 2 ^ 32 = 4 := rfl
  rw [h4]
  have : ((t * 4 : Nat) : Int) % 2 ^ (2 * 32) = ((t * 4 : Nat) : Int) := Int.emod_eq_of_lt (by omega) (by omega)
  rw [this]; simp; omega

/-- The shared variables' bytes, in a thread environment of CTA 0. -/
theorem bytes_sh {d : KDecoded} (hd : decodeKernelText text = .ok d) (ℓ : KLaunch) (t : Nat) :
    (ℓ.env d 0 t).bytes (.sp .shared) 8 8 ((ℓ.env d 0 t).window + 1024) = some f8 ∧
    (ℓ.env d 0 t).bytes (.sp .shared) 16 16 ((ℓ.env d 0 t).window + 1040) = some s16 ∧
    (ℓ.env d 0 t).bytes (.sp .shared) 4 4 (saddr (ℓ.env d 0 t).window t % 2 ^ 32) = some (sw (t % 4)) := by
  have h := decoded_s
  rw [hd] at h
  simp only [Except.toOption, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
  have hw := decoded_w
  rw [hd] at hw
  simp only [Except.toOption, Option.map_some, Option.some.injEq] at hw
  have hu := congrArg (·[t % 4]?) hw
  simp only [List.getElem?_map, List.getElem?_range (Nat.mod_lt t (show 0 < 4 by norm_num)), Option.map_some,
    Option.some.injEq, Prod.mk.injEq] at hu
  have hv : ∀ n, d.vars n = d.V := KDecoded.vars_none (by simpa [hd, Except.toOption] using decoded_ext)
  have ht : ∀ (K : Clusters) al n, d.V.locateIn K 0 t (.sp .shared) al n = d.V.locateIn ⟨(1, 1, 1), (1, 1, 1)⟩ 0 0 (.sp .shared) al n := fun K al n => by
    simp only [Vars.locateIn, Clusters.rank_zero, Vars.locate_shared_tid d.V 0 t 0]
  refine ⟨?_, ?_, ?_⟩
  · simp only [Env.bytes, KLaunch.env, Front.threadEnv, KLaunch.locate, hv, Clusters.rank_zero, Nat.zero_mul, Nat.zero_add, ht, h.1, h.2.1, guard, ite_true, pure_bind]
  · simp only [Env.bytes, KLaunch.env, Front.threadEnv, KLaunch.locate, hv, Clusters.rank_zero, Nat.zero_mul, Nat.zero_add, ht, h.2.2.1, h.2.2.2, guard, ite_true,
      pure_bind]
  · rw [show (ℓ.env d 0 t).window = 0 by simp [KLaunch.env, Front.threadEnv], saddr_zero,
      Nat.mod_eq_of_lt (by omega : 1040 + 4 * (t % 4) < 2 ^ 32)]
    simp only [Env.bytes, KLaunch.env, Front.threadEnv, KLaunch.locate, hv, ht, hu.1, hu.2, guard, ite_true, pure_bind]

section Launch

variable {d : KDecoded} (hd : decodeKernelText text = .ok d) {B src dst : Nat} {allocs : List Alloc}
include hd

/-- **Every thread's annotation**, at its `%tid.x`. -/
theorem th_annot (hB : B ≤ 1024) (th : Th B src dst allocs) :
    Annot ((launch B src dst allocs).env d th.1 th.2) (A ((launch B src dst allocs).env d th.1 th.2) th.2) μ := by
  refine KLaunch.line_th (Q := fun env _ t => env.bytes (.sp .shared) 8 8 (env.window + 1024) = some f8 →
    env.bytes (.sp .shared) 16 16 (env.window + 1040) = some s16 →
    env.bytes (.sp .shared) 4 4 (saddr env.window t % 2 ^ 32) = some (sw (t % 4)) → Annot env (A env t) μ)
    (fun _ _ hk _ ht hf hs hw => annot hk (KDecoded.is_of decoded hd) hf hs hw ht) (by norm_num) hB th ?_ ?_ ?_
  all_goals rw [KLaunch.line_cta th.1]
  exacts [(bytes_sh hd _ _).1, (bytes_sh hd _ _).2.1, (bytes_sh hd _ _).2.2]

/-- **A complete run's records**: a thread's run from its start to its exit is `Full`. -/
theorem th_full (hB : B ≤ 1024) (th : Th B src dst allocs) {rs : List (StepOut Loc)} {s : TState Reg}
    (g : Run ((launch B src dst allocs).env d th.1 th.2) ((launch B src dst allocs).env d th.1 th.2).start rs s)
    (hxs : Exited ((launch B src dst allocs).env d th.1 th.2) s) :
    Full ((launch B src dst allocs).env d th.1 th.2) th.2 rs := by
  obtain ⟨hle, hann⟩ := ((th_annot hd hB th).run g).1
  have hlen := KLaunch.line_th (Q := fun env _ _ => env.code.length = 20)
    (fun _ _ hk _ _ => by rw [hk.code_is (KDecoded.is_of decoded hd)]; simp [body]) (by norm_num) hB th
  have h20 : s.pc = 20 := by
    have := List.getElem?_eq_none_iff.1 hxs
    simp only [hlen] at this
    omega
  rw [h20] at hann
  exact ⟨s, hann⟩

omit hd in
/-- A thread's arrival at the barrier's word is its record 5's, stage 2. -/
theorem round_at {env : Env Reg Loc} {t i k j : Nat} {l : Loc} {q n w : Nat} {u : Val}
    (h : Shape env t i k j (.acc ⟨[l], .rmw (.strong (.relaxed, .release) .cta) (.bar (q, none) 0 n w) none u⟩)) :
    i = 5 ∧ k = 2 := by
  simp only [Shape] at h
  rcases h with ⟨-, -, -, v, h⟩ | ⟨-, -, -, v, h⟩ | ⟨-, -, -, -, h⟩ | ⟨-, -, -, ins, h⟩ | ⟨-, -, -, u0, h⟩ |
    ⟨-, -, -, v, h⟩ | ⟨h1, h2, -, v, h⟩ | ⟨-, -, -, q, v, h⟩ | ⟨-, -, -, -, v, h⟩ | ⟨-, -, -, -, h⟩ |
    ⟨-, -, -, v, h⟩ | ⟨-, -, -, v, h⟩ | ⟨-, -, -, v, h⟩ | ⟨-, -, -, q, ls, n, -, h⟩ | ⟨-, -, -, h⟩
  all_goals first | exact ⟨h1, h2⟩ | simp at h

omit hd in
/-- An access's index in its stage: 1 for the barrier's warp arrival, else 0. -/
theorem shape_acc_j {env : Env Reg Loc} {t i k j : Nat} {a : Access Loc Empty .thread} (h : Shape env t i k j (.acc a)) :
    j = if i = 5 ∧ k = 0 then 1 else 0 := by
  simp only [Shape] at h
  rcases h with ⟨rfl, rfl, rfl, -⟩ | ⟨rfl, rfl, rfl, -⟩ | ⟨-, rfl, rfl, rfl, -⟩ | ⟨-, -, -, ins, h⟩ | ⟨rfl, rfl, rfl, -⟩ |
    ⟨rfl, rfl, rfl, -⟩ | ⟨rfl, rfl, rfl, -⟩ | ⟨rfl, rfl, rfl, -⟩ | ⟨-, rfl, rfl, rfl, -⟩ | ⟨-, -, -, -, h⟩ |
    ⟨h1, rfl, rfl, -⟩ | ⟨h1, rfl, rfl, -⟩ | ⟨h1, rfl, rfl, -⟩ | ⟨h1, rfl, rfl, -⟩ | ⟨-, -, -, h⟩
  all_goals first | cases h | (simp; done) | (unfold off at h1; split at h1 <;> simp <;> omega)

/-- The input pointer's bytes start as its argument's. -/
theorem init_p0 : ∀ j l, p0[j]? = some l → (launch B src dst allocs).init d l = .num (src / 256 ^ j % 256) :=
  KLaunch.init_locs (q := params[0]) (k := 8)
    (by rw [(KDecoded.is_of decoded hd).params]; simp [params, launch, KLaunch.line])

/-- The output pointer's bytes start as its argument's. -/
theorem init_p1 : ∀ j l, p1[j]? = some l → (launch B src dst allocs).init d l = .num (dst / 256 ^ j % 256) :=
  KLaunch.init_locs (q := params[1]) (k := 8)
    (by rw [(KDecoded.is_of decoded hd).params]; simp [params, launch, KLaunch.line])

/-- **The input**: the 16 bytes at `src`, where it is byte `oi` of allocation `ai`, are that allocation's bytes `oi` to
`oi + 15`. -/
theorem src_bytes (hℓ : (launch B src dst allocs).Admits d) {ai oi : Nat} {Ai : Alloc} (hAi : allocs[ai]? = some Ai)
    (hsrc : src = Ai.base + oi) (hoi : oi + 16 ≤ Ai.size) (hsal : src % 16 = 0) (c' t : Nat) :
    ((launch B src dst allocs).env d c' t).bytes (.sp .global) 16 16 src =
      some ((List.range 16).map fun j => .heap ai (oi + j)) :=
  KLaunch.elem_bytes (KDecoded.is_of decoded hd) hℓ hAi hsrc hoi hsal (by norm_num) c' t

/-- **Thread `t`'s output word**: the 4 bytes at `dst + 4t`, where `dst` is byte `oo` of allocation `ao` with room for
`B` words, are that allocation's bytes `oo + 4t` to `oo + 4t + 3`. -/
theorem out_bytes (hℓ : (launch B src dst allocs).Admits d) {ao oo : Nat} {Ao : Alloc} (hAo : allocs[ao]? = some Ao)
    (hdst : dst = Ao.base + oo) (hoo : oo + 4 * B ≤ Ao.size) (hdal : dst % 4 = 0) (t : Th B src dst allocs) :
    ((launch B src dst allocs).env d t.1 t.2).bytes (.sp .global) 4 4 (gaddr dst t.2 % 2 ^ 64) =
      some ((List.range 4).map fun j => .heap ao (oo + 4 * t.2 + j)) := by
  have htB : (t.2 : Nat) < B := KLaunch.tid_lt t.2
  have hB := (KLaunch.line_shape hℓ).2.2.2
  have hbelow : Ao.base + Ao.size ≤ 2 ^ 64 := hℓ.2.2.2.2.1 Ao (List.mem_of_getElem? hAo)
  rw [gaddr_eq (by omega) (by omega), Nat.mod_eq_of_lt (by omega)]
  exact KLaunch.elem_bytes (KDecoded.is_of decoded hd) hℓ hAo (by omega) (by omega) (by omega)
    (by norm_num) t.1 t.2

/-! ## Executions of runs stopped anywhere -/

omit hd in
/-- A launch thread's barrier word and the threads its CTA's barrier counts: barrier 0's word of CTA 0, its `B` threads
in whole warps. -/
theorem bar_env (th : Th B src dst allocs) : ((launch B src dst allocs).env d th.1 th.2).bar 0 = .bar 0 0 ∧
    ((launch B src dst allocs).env d th.1 th.2).ctaSize = 32 * ((B + 31) / 32) := by
  have : (th.1 : Nat) = 0 := by have := th.1.isLt; simp [KLaunch.nctas, KLaunch.line] at this; omega
  simp [KLaunch.env, Front.threadEnv, KLaunch.nthreads, KLaunch.line, this]

omit hd in
/-- A launch thread's warp word: its warp's `bar.sync` meeting word, in CTA 0. -/
theorem meet_env (th : Th B src dst allocs) : ((launch B src dst allocs).env d th.1 th.2).meet 0 =
    .meet 0 (th.2 / 32) 0 := by
  simp [KLaunch.env, Front.threadEnv, KLaunch.line_cta th.1]

section Exec

variable (hB : B ≤ 1024) {runs : Th B src dst allocs → List (StepOut Loc)}
  (hA : ∀ th, ∃ k s, ann ((launch B src dst allocs).env d th.1 th.2) th.2 k s (runs th))
  {E : Type} {X : Exec (ids (Th B src dst allocs) Nat Nat Loc) E}
  (hx : ((launch B src dst allocs).prog d).Executes runs X)
include hA hx

omit hd hx in
/-- **What each event of the runs is**, by its position (`shape`, `shape_acc_j`). -/
theorem ev_shape : EvShape (fun (t : Th B src dst allocs) i k j x =>
    Shape ((launch B src dst allocs).env d t.1 t.2) t.2 i k j x) runs where
  shape t i k j x h := shape (hA t).choose_spec.choose_spec (ownAt_mem h)
  index h h' := (shape_acc_j h).trans (shape_acc_j h').symm

omit hd in
/-- **Every thread event is ordinary**: the kernel has no `tcgen05` instruction (`Shape`). -/
theorem own_plain {e : E} {t : Th B src dst allocs} {r : Th B src dst allocs × Nat} {k : Nat} {x : Ev Loc}
    (he : X.ev e = .own t r k x) : X.tcgen05 e = false := by
  obtain ⟨i, j, -, hsh⟩ := (ev_shape hA).own hx.upTo he
  simp only [Shape] at hsh
  casesm* _ ∨ _, _ ∧ _, ∃ _, _
  all_goals (subst x; simp [Exec.tcgen05, he, AsyncOp.tcgen05, AsyncOp.committed])

/-- Thread 0. -/
abbrev th0 (hB0 : 0 < B) : Th B src dst allocs := KLaunch.th B 0 [src, dst] allocs 0 hB0

omit hd in
/-- **Thread 0's records**: its parameter load, `mbarrier.init`, arrive and copy (records 0, 4, 7, 8). -/
theorem t0_recs (hF : ∀ th, Full ((launch B src dst allocs).env d th.1 th.2) th.2 (runs th)) (hB0 : 0 < B) : ∃ w0 q0 ls v v' w', Loaded 8 w0 q0 ∧
    ((launch B src dst allocs).env d 0 0).bytes (.sp .global) 16 16 (q0 % 2 ^ 64) = some ls ∧
    (runs (th0 hB0))[0]? = some (ld p0 w0) ∧ (runs (th0 hB0))[4]? = some ini ∧
    (runs (th0 hB0))[7]? = some (arr v) ∧ (runs (th0 hB0))[8]? = some (cp ls v' w') := by
  obtain ⟨-, -, w0, q0, w1, q1, hl0, -, ins, u0, w0', u, w, M, v, w', y, n, ls, hM, -, -, hrs⟩ := hF (th0 hB0)
  rcases hM with ⟨-, v1, ls1, v2, w2, hls1, rfl⟩ | ⟨ht, -⟩
  · refine ⟨w0, q0, ls1, v1, v2, w2, hl0, hls1, ?_⟩
    rw [hrs]; simp [pre, KLaunch.th]
  · exact absurd rfl ht

omit hd in
/-- **The copy's events**: thread 0's issue, and its unit's read of the input's 16 bytes, copy to `slot` and
complete-tx on `flag` (`Prog.Executes.tile_events`), every unit event of the execution one of the three. -/
theorem copy (hF : ∀ th, Full ((launch B src dst allocs).env d th.1 th.2) th.2 (runs th)) (hB0 : 0 < B) : ∃ ls v w j rd c sg, (runs (th0 hB0))[8]? = some (cp ls v w) ∧
    X.ev j = .own (th0 hB0) (th0 hB0, 8) 0 (.issue .bulkMb) ∧ X.ev rd = .unit j ⟨ls, .read .weak (.feed .src) v⟩ ∧
    X.ev c = .unit j ⟨s16, .copy rd⟩ ∧ X.ev sg = .unit j (.signal f8 (.mb 0 (-16)) w) ∧
    ∀ e i b, X.ev e = .unit i b → i = j ∧ (e = rd ∨ e = c ∨ e = sg) := by
  obtain ⟨-, -, ls, -, v, w, -, -, -, -, -, h8⟩ := t0_recs hA hx hF hB0
  obtain ⟨j, rd, c, sg, z, hj, hrd, hc, hsg, -, hju, hu⟩ := hx.tile_events (show (runs (th0 hB0))[8]? = some
    (tileRec ls s16 f8 [] 16 v w) from h8)
  simp only [ne_eq, not_true_eq_false, eq_self_iff_true, false_and, or_false] at hu
  refine ⟨ls, v, w, j, rd, c, sg, h8, hj, hrd, hc, hsg, fun e i b he => ?_⟩
  obtain ⟨t, n, r, x, hr, hur, hi⟩ := hx.unit_issuer he
  obtain ⟨ht, rfl, -⟩ := full_unit (hF t) hr hur
  obtain rfl : t = th0 hB0 := KLaunch.line_th_eq ht
  obtain rfl := hju i x hi
  exact ⟨rfl, hu e b he⟩

omit hd in
/-- **A thread's records around the hand-off**: its load of `dst` (record 1), its wait (record `7 + off`), its load of
the slot's word `t % 4` (record `12 + off`) and its store of what that returned through the pointer it loaded (record
`15 + off`). -/
theorem th_events (hF : ∀ th, Full ((launch B src dst allocs).env d th.1 th.2) th.2 (runs th)) (t : Th B src dst allocs) : ∃ r2 q ld st w1 q1 w x n ls,
    X.ev r2 = .own t (t, 1) 0 (.acc ⟨p1, .read .weak .ret w1⟩) ∧ Loaded 8 w1 q1 ∧
    X.ev q = .own t (t, 7 + off t.2) 1 (.acc ⟨f8, .read (.strong .acquire .cta) (.wait (.parity false)) w⟩) ∧
    X.ev ld = .own t (t, 12 + off t.2) 0 (.acc ⟨(sw (t.2 % 4)), .read .weak .ret x⟩) ∧ Loaded 4 x n ∧
    X.ev st = .own t (t, 15 + off t.2) 0 (.acc ⟨ls, .write .weak (n % 2 ^ 32)⟩) ∧
    ((launch B src dst allocs).env d t.1 t.2).bytes (.sp .global) 4 4 (gaddr q1 t.2 % 2 ^ 64) = some ls := by
  obtain ⟨-, -, w0, q0, w1, q1, -, h1, i, u0, w0', u, w, M, v, w', x, n, ls, hM, hn, hls, hrs⟩ := hF t
  rcases hM with ⟨ht, v1, ls1, v2, w2, -, rfl⟩ | ⟨ht, rfl⟩
  · have ho : off t.2 = 2 := by simp [off, ht]
    rw [ho]
    obtain ⟨r2, hr2⟩ := hx.own_event (t := t) (i := 1) (k := 0) (j := 0) (x := .acc ⟨p1, .read .weak .ret w1⟩)
      (by simp [ownAt, hrs, pre, ld])
    obtain ⟨q, hq⟩ := hx.own_event (t := t) (i := 9) (k := 1) (j := 0)
      (x := .acc ⟨f8, .read (.strong .acquire .cta) (.wait (.parity false)) w'⟩) (by simp [ownAt, hrs, pre, wt])
    obtain ⟨l, hl⟩ := hx.own_event (t := t) (i := 14) (k := 0) (j := 0)
      (x := .acc ⟨(sw (t.2 % 4)), .read .weak .ret x⟩) (by simp [ownAt, hrs, pre, ld])
    obtain ⟨s, hs⟩ := hx.own_event (t := t) (i := 17) (k := 0) (j := 0)
      (x := .acc ⟨ls, .write .weak (n % 2 ^ 32)⟩) (by simp [ownAt, hrs, pre, st])
    exact ⟨r2, q, l, s, w1, q1, w', x, n, ls, hr2, h1, hq, hl, hn, hs, hls⟩
  · have ho : off t.2 = 0 := by simp [off, ht]
    rw [ho]
    obtain ⟨r2, hr2⟩ := hx.own_event (t := t) (i := 1) (k := 0) (j := 0) (x := .acc ⟨p1, .read .weak .ret w1⟩)
      (by simp [ownAt, hrs, pre, ld])
    obtain ⟨q, hq⟩ := hx.own_event (t := t) (i := 7) (k := 1) (j := 0)
      (x := .acc ⟨f8, .read (.strong .acquire .cta) (.wait (.parity false)) w'⟩) (by simp [ownAt, hrs, pre, wt])
    obtain ⟨l, hl⟩ := hx.own_event (t := t) (i := 12) (k := 0) (j := 0)
      (x := .acc ⟨(sw (t.2 % 4)), .read .weak .ret x⟩) (by simp [ownAt, hrs, pre, ld])
    obtain ⟨s, hs⟩ := hx.own_event (t := t) (i := 15) (k := 0) (j := 0)
      (x := .acc ⟨ls, .write .weak (n % 2 ^ 32)⟩) (by simp [ownAt, hrs, pre, st])
    exact ⟨r2, q, l, s, w1, q1, w', x, n, ls, hr2, h1, hq, hl, hn, hs, hls⟩

/-! ### Who writes what -/

omit hd in
/-- **A unit's event** is of thread 0's copy, its record 8 (`Shape`), and one of its unit's three events
(`Prog.Executes.tile_events`): the read of the copy's 16 global bytes, the copy to `slot`, the complete-tx on `flag`. -/
theorem unit_of {u i : E} {bd : Access Loc E .unit} (he : X.ev u = .unit i bd) :
    ∃ (t0 : Th B src dst allocs) (ls : List Loc) (v w : Val) (rd c sg : E), (t0.2 : Nat) = 0 ∧
      (runs t0)[8]? = some (cp ls v w) ∧ (∀ l ∈ ls, l.ByteAt none) ∧
      X.ev i = .own t0 (t0, 8) 0 (.issue .bulkMb) ∧ X.ev rd = .unit i ⟨ls, .read .weak (.feed .src) v⟩ ∧
      X.ev c = .unit i ⟨s16, .copy rd⟩ ∧ X.ev sg = .unit i (.signal f8 (.mb 0 (-16)) w) ∧
      ∀ e' b', X.ev e' = .unit i b' → e' = rd ∨ e' = c ∨ e' = sg := by
  obtain ⟨t, n, r, x, hr, hur, hi⟩ := hx.unit_issuer he
  obtain ⟨k, s, hAt⟩ := hA t
  rcases kinds hAt r (List.mem_of_getElem? hr) with rfl | ⟨_, _, rfl⟩ | rfl | ⟨_, rfl⟩ | ⟨a, ls, v, w, hls, rfl⟩ |
    ⟨_, _, rfl⟩ | ⟨_, _, _, -, rfl⟩ | rfl | ⟨_, _, _, _, _, rfl⟩ | ⟨_, rfl⟩
  all_goals try (simp [e, ld, ini, arr, wt, st, ex, barRec, badRec] at hur; done)
  obtain ⟨j, rd, c, sg, z, hj, hrd, hc, hsg, -, hju, hu⟩ := hx.tile_events
    (show (runs t)[n]? = some (tileRec ls s16 f8 [] 16 v w) from hr)
  simp only [ne_eq, not_true_eq_false, eq_self_iff_true, false_and, or_false] at hu
  obtain rfl := hju i x hi
  obtain ⟨n', jj, hn', hsh⟩ := (ev_shape hA).own hx.upTo hj
  obtain rfl := (Prod.mk.inj hn').2
  have ht : (t.2 : Nat) = 0 ∧ n = 8 := by simp [Shape] at hsh; exact ⟨hsh.1, hsh.2.1⟩
  obtain ⟨ht0, rfl⟩ := ht
  exact ⟨t, ls, v, w, rd, c, sg, ht0, hr, KLaunch.bytes_plain _ _ _ _ _ _ _ hls, hj, hrd, hc, hsg, hu⟩

omit hd in
/-- **A thread past the barrier waited at its word**: a thread's event at a record past 5 means its record 5 is the
barrier's (`stop_bar`), whose wait for a phase (stage 3) is an event. -/
theorem bar_wait {y : E} {t : Th B src dst allocs} {i k : Nat} {x : Ev Loc} (hy : X.ev y = .own t (t, i) k x)
    (hi : 5 < i) :
    ∃ b q w, X.ev b = .own t (t, 5) 3 (.acc ⟨[.bar 0 0], .read (.strong .acquire .cta) (.wait (.past q)) w⟩) := by
  have hx' := hx
  obtain ⟨name, -, -, hn, -⟩ := hx'
  obtain ⟨n, j, hr, -, hj⟩ := Prog.own_name hn hy
  obtain rfl := (Prod.mk.inj hr).2
  simp only [ownAt, Option.bind_eq_some_iff] at hj
  obtain ⟨rr, hrr, -⟩ := hj
  obtain ⟨kk, s, hAt⟩ := hA t
  obtain ⟨ins, u0, w0, u, w, h5⟩ := stop_bar hAt hi hrr
  obtain ⟨b, hb⟩ := hx.own_event (t := t) (i := 5) (k := 3) (j := 0)
    (x := .acc ⟨[.bar 0 0], .read (.strong .acquire .cta) (.wait (.past u.phase)) w⟩)
    (by simp [ownAt, h5, barRec, (bar_env t).1])
  exact ⟨b, _, w, hb⟩

omit hd in
/-- **The barrier's word** (`Exec.BarWord`): its initial value is the first phase with no arrival; every other event at
it is a thread's arrival (record 5, stage 2), with its weight at the CTA's count, or its wait for a phase (stage 3),
each thread arriving once (index 0), the weights summing to the count (`KLaunch.line_one_weight_sum`). -/
theorem bar_word :
    X.BarWord (.bar 0 0) 0 0 (32 * ((B + 31) / 32)) (fun t => weight ((launch B src dst allocs).env d t.1 t.2)) (fun _ => 0) := by
  have hct : ∀ t : Th B src dst allocs, X.cta t = 0 := fun t => by
    obtain ⟨-, -, -, -, -, hcta, -⟩ := hx; rw [hcta]; exact KLaunch.one_cta t
  refine ⟨?_, ?_, ⟨1, fun _ _ _ => Nat.one_pos⟩, fun t a a' ha ha' _ => ?_, fun _ _ _ h => absurd h (lt_irrefl 0),
    fun _ _ => weight_pos _, by simp only [hct, eq_self, Finset.filter_true]; exact KLaunch.line_one_weight_sum⟩
  · rintro w ⟨l, v, he⟩ hl
    obtain rfl : Loc.bar 0 0 = l := by simpa [Exec.In, Exec.fp, he] using hl
    simp [Exec.wv, he, hx.initial_value he, KLaunch.prog, KLaunch.init, Loc.init, Exec.acc?]
  · intro e hl hi
    cases hev : X.ev e with
    | init l v => exact absurd ⟨l, v, hev⟩ hi
    | own t r k x =>
      obtain ⟨i, jj, rfl, hsh⟩ := (ev_shape hA).own hx.upTo hev
      refine ⟨t, hct t, ?_⟩
      simp only [Exec.In, Exec.fp, hev] at hl
      simp only [Shape, (bar_env t).1, (bar_env t).2] at hsh
      rcases hsh with ⟨rfl, rfl, rfl, v, rfl⟩ | ⟨rfl, rfl, rfl, v, rfl⟩ | ⟨ht, rfl, rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl, ins, rfl⟩ | ⟨rfl, rfl, rfl, u0, rfl⟩ | ⟨rfl, rfl, rfl, v, rfl⟩ | ⟨rfl, rfl, rfl, u, rfl⟩ |
        ⟨rfl, rfl, rfl, q, v, rfl⟩ | ⟨ht, rfl, rfl, rfl, v, rfl⟩ | ⟨ht, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, v, rfl⟩ |
        ⟨rfl, rfl, rfl, v, rfl⟩ | ⟨rfl, rfl, rfl, v, rfl⟩ | ⟨rfl, rfl, rfl, q, ls, n, hls, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
      all_goals try (simp [Ev.fp, p0, p1, f8, sw, KLaunch.env, Front.threadEnv] at hl; done)
      · exact .inl ⟨_, _, u, hev⟩
      · exact .inr ⟨q, _, _, v, hev⟩
      · have h := KLaunch.bytes_plain _ _ _ _ _ _ _ hls _ (by simpa [Ev.fp] using hl)
        simp at h
    | unit i b =>
      obtain ⟨-, ls, v, w, rd, c, sg, -, -, hls, -, hrd, hc, hsg, hu⟩ := unit_of hA hx hev
      rcases hu e b hev with rfl | rfl | rfl
      · have h := hls _ (by simpa [Exec.In, Exec.fp, hrd] using hl)
        simp at h
      · simp [Exec.In, Exec.fp, hc, s16] at hl
      · simp [Exec.In, Exec.fp, hsg, Access.signal, f8] at hl
  · obtain ⟨r, k, u, he⟩ := ha
    obtain ⟨r', k', u', he'⟩ := ha'
    obtain ⟨i, jj, rfl, hsh⟩ := (ev_shape hA).own hx.upTo he
    obtain ⟨i', jj', rfl, hsh'⟩ := (ev_shape hA).own hx.upTo he'
    obtain ⟨rfl, rfl⟩ := round_at hsh
    obtain ⟨rfl, rfl⟩ := round_at hsh'
    exact (ev_shape hA).acc_unique hx.upTo he he'

omit hd in
/-- **The barrier orders** a thread's access before it (a record below 5) before any thread's access after it (a
record above 5), both of the generic proxy (`BarWord.publish` at `bar_word`): the later thread waited at the word
(`bar_wait`), so every thread arrived (`BarWord.arrived`). -/
theorem bar_cause (h : X.Admitted) {x y : E} {t t' : Th B src dst allocs} {i i' k k' : Nat} {fp fp' : List Loc}
    {a1 a2 : Op Empty .thread} (hxe : X.ev x = .own t (t, i) k (.acc ⟨fp, a1⟩)) (hye : X.ev y = .own t' (t', i') k' (.acc ⟨fp', a2⟩))
    (hi : i < 5) (hi' : 5 < i') (px : X.proxy x = .generic) (py : X.proxy y = .generic) : X.Cause x y := by
  classical
  obtain ⟨b, q, w, hb⟩ := bar_wait hA hx hye hi'
  have hbw := bar_word hA hx
  obtain ⟨a, ⟨r, ka, u, ha⟩, -⟩ := hbw.arrived h ⟨_, _, _, hb⟩ t
    (by obtain ⟨-, -, -, -, -, hcta, -⟩ := hx; rw [hcta]; exact KLaunch.one_cta t)
  obtain ⟨ia, ja, rfl, hsh⟩ := (ev_shape hA).own hx.upTo ha
  obtain ⟨rfl, rfl⟩ := round_at hsh
  have plain {e t r k x} (he : X.ev e = .own t r k x) := own_plain hA hx he
  exact hbw.publish h ⟨_, _, _, ha⟩ ⟨_, _, _, hb⟩ (Nat.zero_le _)
    (hx.access_order hxe ha (.inl hi) ((plain hxe).trans (plain ha).symm) (hn := Exec.not_allocator (plain hxe)))
    (hx.access_order hb hye (.inl hi') ((plain hb).trans (plain hye).symm) (hn := Exec.not_allocator (plain hb))) px py

/-! ### The mbarrier -/

omit hd in
/-- **`flag`'s accesses**: thread 0's `mbarrier.init` and arrive (records 4 and 7), a copy's complete-tx, and a thread's
test and wait of parity 0 (record `7 + off`). -/
theorem f8_acc {b : E} {l : Loc} (hl : X.In b l) (hl8 : l ∈ f8) (hi : ¬X.IsInit b) :
    (∃ t : Th B src dst allocs, (t.2 : Nat) = 0 ∧ X.ev b = .own t (t, 4) 0 (.acc ⟨f8, .fresh c1⟩)) ∨
    (∃ (t : Th B src dst allocs) (va : Val), (t.2 : Nat) = 0 ∧
      X.ev b = .own t (t, 7) 0 (.acc ⟨f8, .rmw (.strong (.relaxed, .release) .cta) (.mb 1 16) (some .ret) va⟩)) ∨
    (∃ i w, X.ev b = .unit i (.signal f8 (.mb 0 (-16)) w)) ∨
    (∃ (t : Th B src dst allocs) (v : Val),
      X.ev b = .own t (t, 7 + off t.2) 0 (.acc ⟨f8, .read (.strong .relaxed .cta) (.test (.parity false)) v⟩)) ∨
    ∃ (t : Th B src dst allocs) (w : Val),
      X.ev b = .own t (t, 7 + off t.2) 1 (.acc ⟨f8, .read (.strong .acquire .cta) (.wait (.parity false)) w⟩) := by
  simp only [f8, List.mem_map] at hl8
  obtain ⟨jb, -, rfl⟩ := hl8
  cases hev : X.ev b with
  | init l v => exact absurd ⟨l, v, hev⟩ hi
  | own t r k x =>
    obtain ⟨i, jj, rfl, hsh⟩ := (ev_shape hA).own hx.upTo hev
    simp only [Exec.In, Exec.fp, hev] at hl
    simp only [Shape] at hsh
    rcases hsh with ⟨rfl, rfl, rfl, v, rfl⟩ | ⟨rfl, rfl, rfl, v, rfl⟩ | ⟨ht, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, ins, rfl⟩ | ⟨rfl, rfl, rfl, u0, rfl⟩ | ⟨rfl, rfl, rfl, v, rfl⟩ | ⟨rfl, rfl, rfl, u, rfl⟩ |
      ⟨rfl, rfl, rfl, q, v, rfl⟩ | ⟨ht, rfl, rfl, rfl, v, rfl⟩ | ⟨ht, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, v, rfl⟩ |
      ⟨rfl, rfl, rfl, v, rfl⟩ | ⟨rfl, rfl, rfl, v, rfl⟩ | ⟨rfl, rfl, rfl, q, ls, n, hls, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    all_goals try (simp [Ev.fp, p0, p1, sw, KLaunch.env, Front.threadEnv] at hl; done)
    · exact .inl ⟨t, ht, rfl⟩
    · exact .inr (.inl ⟨t, v, ht, rfl⟩)
    · exact .inr (.inr (.inr (.inl ⟨t, v, rfl⟩)))
    · exact .inr (.inr (.inr (.inr ⟨t, v, rfl⟩)))
    · have h := KLaunch.bytes_plain _ _ _ _ _ _ _ hls _ (by simpa [Ev.fp] using hl)
      simp at h
  | unit i b' =>
    obtain ⟨-, ls, v, w, rd, c, sg, -, -, hls, -, hrd, hc, hsg, hu⟩ := unit_of hA hx hev
    rcases hu b b' hev with rfl | rfl | rfl
    · have h := hls _ (by simpa [Exec.In, Exec.fp, hrd] using hl)
      simp at h
    · simp [Exec.In, Exec.fp, hc, s16] at hl
    · exact .inr (.inr (.inl ⟨i, w, hev.symm.trans hsg⟩))

omit hd in
/-- **The init is caused before each read of `flag`**: the barrier orders it before the arrive and every test and
wait (`bar_cause`), and it reaches the copy's issue in program order, so the complete-tx (D-INIT, `Copy.init_signal`):
no `fence.mbarrier_init` is asked for. -/
theorem f8_cause (h : X.Admitted) {t0 : Th B src dst allocs} {i0 : E} (ht0 : (t0.2 : Nat) = 0)
    (hi0 : X.ev i0 = .own t0 (t0, 4) 0 (.acc ⟨f8, .fresh c1⟩)) {b : E} (hr : X.Reads b) (hl : X.SameFp b i0)
    (hi : ¬X.IsInit b) : X.Cause i0 b := by
  classical
  have hro : X.ro = fun a b => a.1 = b.1 ∧ a.2 < b.2 := by obtain ⟨-, -, -, -, hro, -⟩ := hx; exact hro
  have hl0 : X.In b (.byte "flag" (some (0, none)) 0) := (hl _).2 (by simp [Exec.In, Exec.fp, hi0, Ev.fp, f8])
  rcases f8_acc hA hx hl0 (by simp [f8]) hi with ⟨t, -, hb⟩ | ⟨t, va, -, hb⟩ | ⟨j, w, hb⟩ | ⟨t, v, hb⟩ | ⟨t, w, hb⟩
  · simp [Exec.Reads, Exec.acc?, hb, Op.reads] at hr
  · exact bar_cause hA hx h hi0 hb (by norm_num) (by norm_num) (proxy_own hi0) (proxy_own hb)
  · obtain ⟨t1, -, -, -, -, -, -, ht1, -, -, hj, -, -, -, -⟩ := unit_of hA hx hb
    obtain rfl : t1 = t0 := KLaunch.line_th_eq (ht1.trans ht0.symm)
    exact Copy.init_signal hi0 hb rfl
      (CausalPo.base (.of (Prog.po_own hro hi0 hj (.inl (by norm_num))) (by simp [Exec.tcgen05, Exec.tcAfterFence, hi0, hj, AsyncOp.tcgen05, AsyncOp.committed])))
  · exact bar_cause hA hx h hi0 hb (by norm_num) (by omega) (proxy_own hi0) (proxy_own hb)
  · exact bar_cause hA hx h hi0 hb (by norm_num) (by omega) (proxy_own hi0) (proxy_own hb)

omit hd in
/-- **`flag`'s reads are strong, at CTA 0, of the generic proxy and `flag`'s footprint**, each with each other morally
strong (`MorallyStrong.of_strong`). -/
theorem f8_props {b : E} (hr : X.Reads b) (hl : X.In b (.byte "flag" (some (0, none)) 0)) (hi : ¬X.IsInit b) :
    X.strong b = true ∧ X.ctaOf b = 0 ∧ X.proxy b = .generic ∧ X.fp b = f8 := by
  have hx' := hx
  obtain ⟨-, -, -, -, -, -, -, hsp, hho, -⟩ := hx'
  have hca : ∀ {e : E} {t r k x}, X.ev e = .own t r k x → X.ctaOf e = 0 := fun he =>
    (hx.own_cta he).trans (KLaunch.one_cta _)
  rcases f8_acc hA hx hl (by simp [f8]) hi with ⟨t, -, hb⟩ | ⟨t, va, -, hb⟩ | ⟨j, w, hb⟩ | ⟨t, v, hb⟩ | ⟨t, w, hb⟩
  · simp [Exec.Reads, Exec.acc?, hb, Op.reads] at hr
  · exact ⟨by simp [Exec.strong, Exec.scope?, hb, Op.scope?, Exec.acc?], hca hb, proxy_own hb, by simp [Exec.fp, hb, Ev.fp]⟩
  · obtain ⟨t1, -, -, -, -, -, -, -, -, -, hj, -, -, -, -⟩ := unit_of hA hx hb
    exact ⟨by simp [Exec.strong, Exec.scope?, hb, Access.signal, Exec.acc?, Op.scope?], by
      simp [Exec.ctaOf, Exec.thOf, hb, hj, Access.signal, f8, hsp, hho, KLaunch.prog, List.range_succ_eq_map,
        Vars.spaceOf, Loc.home], by simp [Exec.proxy, hb, Access.signal, Op.operand?, Op.obj, Upd.obj],
      by simp [Exec.fp, hb, Access.signal]⟩
  · exact ⟨by simp [Exec.strong, Exec.scope?, hb, Op.scope?, Exec.acc?], hca hb, proxy_own hb, by simp [Exec.fp, hb, Ev.fp]⟩
  · exact ⟨by simp [Exec.strong, Exec.scope?, hb, Op.scope?, Exec.acc?], hca hb, proxy_own hb, by simp [Exec.fp, hb, Ev.fp]⟩

/-- An update's arrivals on `flag`: thread 0's arrive's one. -/
def arrOf {E : Type} (X : Exec (ids (Th B src dst allocs) Nat Nat Loc) E) (e : E) : Nat :=
  if X.upd? e = some (.mb 1 16) then 1 else 0

/-- An update's transactions on `flag`: the 16 bytes thread 0's arrive expects, the 16 the copy's complete-tx counts. -/
def txOf {E : Type} (X : Exec (ids (Th B src dst allocs) Nat Nat Loc) E) (e : E) : Int :=
  if X.upd? e = some (.mb 1 16) then 16 else if X.upd? e = some (.mb 0 (-16)) then -16 else 0

omit hd in
/-- **`flag`'s first phase is counted** (`LemSync.mb_count`'s premises): its writes but its initial values and the init
are its updates `A`, thread 0's arrive (one arrival, 16 bytes expected) and the copy's complete-tx (16 bytes),
whichever exist; every subset of them is legal, and only both complete the phase. -/
theorem f8_tx {t0 : Th B src dst allocs} {i0 : E} (ht0 : (t0.2 : Nat) = 0)
    (hi0 : X.ev i0 = .own t0 (t0, 4) 0 (.acc ⟨f8, .fresh c1⟩)) :
    ∃ A : Finset E, (∀ a, a ∈ A ↔ (∃ va, X.ev a = .own t0 (t0, 7) 0
        (.acc ⟨f8, .rmw (.strong (.relaxed, .release) .cta) (.mb 1 16) (some .ret) va⟩)) ∨ ∃ j w, X.ev a = .unit j (.signal f8 (.mb 0 (-16)) w)) ∧
      (∀ w, X.Writes w → X.Overlap w i0 → X.IsInit w ∨ w = i0 ∨ w ∈ A) ∧
      (∀ a ∈ A, X.Reads a ∧ X.Writes a ∧ ¬X.IsInit a ∧ X.SameFp a i0 ∧
        X.wv a = (Upd.mbStep (arrOf X a) (txOf X a) (X.rv a)).getD (X.rv a)) ∧
      (∀ a ∈ A, ∀ b, X.Reads b → X.SameFp b i0 → ¬X.IsInit b → X.MorallyStrong a b) ∧
      (∀ S ⊆ A, S.sum (arrOf X) ≤ c1.1 ∧ MbState.txOk (S.sum (txOf X)) = true ∧
        (0 ≤ S.sum (txOf X) ∨ ∀ x ∈ S, txOf X x ≤ 0)) ∧
      (∀ S ⊆ A, S.sum (arrOf X) = c1.1 → S.sum (txOf X) = 0 → S = A) := by
  classical
  have hsame : ∀ e, X.fp e = f8 → X.SameFp e i0 := fun e he l => by
    simp only [Exec.In]; rw [he]; simp [Exec.fp, hi0, Ev.fp]
  have hl0 : ∀ {b}, X.SameFp b i0 → X.In b (.byte "flag" (some (0, none)) 0) := fun hl =>
    (hl _).2 (by simp [Exec.In, Exec.fp, hi0, Ev.fp, f8])
  let P : E → Prop := fun a => (∃ va, X.ev a = .own t0 (t0, 7) 0
    (.acc ⟨f8, .rmw (.strong (.relaxed, .release) .cta) (.mb 1 16) (some .ret) va⟩)) ∨ ∃ j w, X.ev a = .unit j (.signal f8 (.mb 0 (-16)) w)
  -- the premises every set of `flag`'s updates meets
  have key : ∀ A : Finset E, (∀ a, a ∈ A ↔ P a) →
      (∀ w, X.Writes w → X.Overlap w i0 → X.IsInit w ∨ w = i0 ∨ w ∈ A) ∧
      (∀ a ∈ A, X.Reads a ∧ X.Writes a ∧ ¬X.IsInit a ∧ X.SameFp a i0 ∧
        X.wv a = (Upd.mbStep (arrOf X a) (txOf X a) (X.rv a)).getD (X.rv a)) ∧
      (∀ a ∈ A, ∀ b, X.Reads b → X.SameFp b i0 → ¬X.IsInit b → X.MorallyStrong a b) := by
    intro A hAc
    have hrd : ∀ a ∈ A, X.Reads a ∧ X.Writes a ∧ ¬X.IsInit a ∧ X.SameFp a i0 ∧
        X.wv a = (Upd.mbStep (arrOf X a) (txOf X a) (X.rv a)).getD (X.rv a) := by
      intro a ha
      rcases (hAc a).1 ha with ⟨va, h⟩ | ⟨j, w, h⟩
      · exact ⟨by simp [Exec.Reads, Exec.acc?, h, Op.reads], by simp [Exec.Writes, Exec.acc?, h, Op.writes],
          not_init_own h, hsame _ (by simp [Exec.fp, h, Ev.fp]),
          by simp [Exec.wv, Exec.rv, h, Op.rv?, Upd.eval, arrOf, txOf, Exec.upd?, c1, Exec.acc?]⟩
      · exact ⟨by simp [Exec.Reads, Exec.acc?, h, Access.signal, Op.reads],
          by simp [Exec.Writes, Exec.acc?, h, Access.signal, Op.writes],
          (fun ⟨_, _, h'⟩ => by rw [h] at h'; cases h'), hsame _ (by simp [Exec.fp, h, Access.signal]),
          by simp [Exec.wv, Exec.rv, h, Access.signal, Upd.eval, arrOf, txOf, Exec.upd?, Exec.acc?, Op.rv?]⟩
    refine ⟨fun w hw ⟨l, hl, hl'⟩ => ?_, hrd, fun a ha b hr hl hi => ?_⟩
    · by_cases hwi : X.IsInit w
      · exact .inl hwi
      have hl8 : l ∈ f8 := by simpa [Exec.In, Exec.fp, hi0, Ev.fp] using hl'
      rcases f8_acc hA hx hl hl8 hwi with ⟨t, ht, h⟩ | ⟨t, va, ht, h⟩ | ⟨j, w', h⟩ | ⟨t, v, h⟩ | ⟨t, w', h⟩
      · obtain rfl : t = t0 := KLaunch.line_th_eq (ht.trans ht0.symm)
        exact .inr (.inl ((ev_shape hA).acc_unique hx.upTo h hi0))
      · obtain rfl : t = t0 := KLaunch.line_th_eq (ht.trans ht0.symm)
        exact .inr (.inr ((hAc w).2 (.inl ⟨va, h⟩)))
      · exact .inr (.inr ((hAc w).2 (.inr ⟨j, w', h⟩)))
      all_goals simp [Exec.Writes, Exec.acc?, h, Op.writes] at hw
    · obtain ⟨ra, -, ia, la, -⟩ := hrd a ha
      obtain ⟨s1, c1', p1, f1⟩ := f8_props hA hx ra (hl0 la) ia
      obtain ⟨s2, c2, p2, f2⟩ := f8_props hA hx hr (hl0 hl) hi
      exact MorallyStrong.of_strong s1 s2 (c1'.trans c2.symm) (p1.trans p2.symm) (f1.trans f2.symm)
  -- the arrive and the complete-tx, each one at most
  have harr1 : ∀ {a a' va va'}, X.ev a = .own t0 (t0, 7) 0 (.acc ⟨f8, .rmw (.strong (.relaxed, .release) .cta) (.mb 1 16) (some .ret) va⟩) →
      X.ev a' = .own t0 (t0, 7) 0 (.acc ⟨f8, .rmw (.strong (.relaxed, .release) .cta) (.mb 1 16) (some .ret) va'⟩) → a = a' :=
    fun h h' => (ev_shape hA).acc_unique hx.upTo h h'
  have hsg1 : ∀ {a a' j j' w w'}, X.ev a = .unit j (.signal f8 (.mb 0 (-16)) w) →
      X.ev a' = .unit j' (.signal f8 (.mb 0 (-16)) w') → a = a' := by
    intro a a' j j' w w' h h'
    obtain ⟨t1, ls1, v1, w1, rd, c, sg, ht1, h9, -, hj, hrd, hc, -, hu⟩ := unit_of hA hx h
    obtain ⟨t1', -, -, -, -, -, -, ht1', -, -, hj', -, -, -, -⟩ := unit_of hA hx h'
    obtain rfl : t1' = t1 := KLaunch.line_th_eq (ht1'.trans ht1.symm)
    obtain ⟨j0, -, -, -, -, -, -, -, -, -, h1, -⟩ := hx.tile_events h9
    obtain rfl : j' = j := (h1 j' _ hj').trans (h1 j _ hj).symm
    have hone : ∀ e w'', X.ev e = .unit j' (.signal f8 (.mb 0 (-16)) w'') → e = sg := fun e w'' he => by
      rcases hu e _ he with rfl | rfl | rfl
      · rw [hrd] at he; simp [Access.signal] at he
      · rw [hc] at he; simp [Access.signal] at he
      · rfl
    exact (hone a w h).trans (hone a' w' h').symm
  have hval : ∀ {a va}, X.ev a = .own t0 (t0, 7) 0 (.acc ⟨f8, .rmw (.strong (.relaxed, .release) .cta) (.mb 1 16) (some .ret) va⟩) →
      arrOf X a = 1 ∧ txOf X a = 16 := fun h => by simp [arrOf, txOf, Exec.upd?, h, Exec.acc?]
  have hval' : ∀ {a j w}, X.ev a = .unit j (.signal f8 (.mb 0 (-16)) w) → arrOf X a = 0 ∧ txOf X a = -16 := fun h => by
    simp [arrOf, txOf, Exec.upd?, h, Access.signal, Exec.acc?]
  by_cases ham : ∃ am va, X.ev am = .own t0 (t0, 7) 0 (.acc ⟨f8, .rmw (.strong (.relaxed, .release) .cta) (.mb 1 16) (some .ret) va⟩)
  · obtain ⟨am, va, ham⟩ := ham
    by_cases hsg : ∃ sg j w, X.ev sg = .unit j (.signal f8 (.mb 0 (-16)) w)
    · obtain ⟨sg, j, w, hsg⟩ := hsg
      have hne : am ≠ sg := fun e => by rw [e, hsg] at ham; cases ham
      have hAc : ∀ a, a ∈ ({am, sg} : Finset E) ↔ P a := fun a => by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun h => h.elim (fun e => .inl ⟨va, e ▸ ham⟩) (fun e => .inr ⟨j, w, e ▸ hsg⟩),
          fun h => h.elim (fun ⟨_, h⟩ => .inl (harr1 h ham)) (fun ⟨_, _, h⟩ => .inr (hsg1 h hsg))⟩
      obtain ⟨a1, a2⟩ := hval ham
      obtain ⟨s1, s2⟩ := hval' hsg
      obtain ⟨k1, k2, k3⟩ := key _ hAc
      refine ⟨_, hAc, k1, k2, k3, fun S hS => ?_, fun S hS h1 h2 => ?_⟩
      · rw [Copy.sum_pair_sub hne hS, Copy.sum_pair_sub hne hS]
        by_cases m1 : am ∈ S <;> by_cases m2 : sg ∈ S <;> simp [m1, m2, a1, a2, s1, s2, c1, MbState.txOk]
        all_goals
          intro x hx
          rcases Finset.mem_insert.1 (hS hx) with rfl | h
          · exact absurd hx m1
          · rw [Finset.mem_singleton.1 h, s2]; norm_num
      · rw [Copy.sum_pair_sub hne hS] at h1 h2
        by_cases m1 : am ∈ S <;> by_cases m2 : sg ∈ S <;> simp [m1, m2, a1, a2, s1, s2, c1] at h1 h2
        exact Finset.Subset.antisymm hS (Finset.insert_subset m1 (Finset.singleton_subset_iff.2 m2))
    · have hAc : ∀ a, a ∈ ({am} : Finset E) ↔ P a := fun a => by
        simp only [Finset.mem_singleton]
        exact ⟨fun e => .inl ⟨va, e ▸ ham⟩,
          fun h => h.elim (fun ⟨_, h⟩ => harr1 h ham) (fun ⟨j, w, h⟩ => absurd ⟨a, j, w, h⟩ hsg)⟩
      obtain ⟨a1, a2⟩ := hval ham
      obtain ⟨k1, k2, k3⟩ := key _ hAc
      refine ⟨_, hAc, k1, k2, k3, fun S hS => ?_, fun S hS h1 h2 => ?_⟩
      · rcases Finset.subset_singleton_iff.1 hS with rfl | rfl <;> simp [a1, a2, c1, MbState.txOk]
      · rcases Finset.subset_singleton_iff.1 hS with rfl | rfl <;> simp [a1, a2, c1] at h1 h2
  · have hsg : ¬∃ sg j w, X.ev sg = .unit j (.signal f8 (.mb 0 (-16)) w) := by
      rintro ⟨sg, j, w, hsg⟩
      obtain ⟨t1, ls1, v1, w1, -, -, -, ht1, h8, -, -, -, -, -, -⟩ := unit_of hA hx hsg
      obtain rfl : t1 = t0 := KLaunch.line_th_eq (ht1.trans ht0.symm)
      obtain ⟨k, s, hAt⟩ := hA t1
      rw [show (t1.2 : Nat) = 0 from ht1] at hAt
      obtain ⟨-, -, -, -, va, -, -, -, -, -, h7, -⟩ := stop_copy hAt h8
      obtain ⟨am, h⟩ := hx.own_of h7 (k := 0) (j := 0) rfl
      exact ham ⟨am, va, h⟩
    have hAc : ∀ a, a ∈ (∅ : Finset E) ↔ P a := fun a => by
      simp only [Finset.notMem_empty, false_iff, P, not_or]
      exact ⟨fun ⟨va, h⟩ => ham ⟨a, va, h⟩, fun ⟨j, w, h⟩ => hsg ⟨a, j, w, h⟩⟩
    obtain ⟨k1, k2, k3⟩ := key _ hAc
    refine ⟨_, hAc, k1, k2, k3, fun S hS => ?_, fun S hS h1 h2 => ?_⟩
    · rw [Finset.subset_empty.1 hS]; simp [MbState.txOk]
    · rw [Finset.subset_empty.1 hS] at h1; simp [c1] at h1

section Copy

variable (hB0 : 0 < B) {i0 am j rd c sg : E} {va vr w' : Val} {ls0 : List Loc}
  (hi0 : X.ev i0 = .own (th0 hB0) (th0 hB0, 4) 0 (.acc ⟨f8, .fresh c1⟩))
  (ham : X.ev am = .own (th0 hB0) (th0 hB0, 7) 0 (.acc ⟨f8, .rmw (.strong (.relaxed, .release) .cta) (.mb 1 16) (some .ret) va⟩))
  (hj : X.ev j = .own (th0 hB0) (th0 hB0, 8) 0 (.issue .bulkMb))
  (hrd : X.ev rd = .unit j ⟨ls0, .read .weak (.feed .src) vr⟩) (hc : X.ev c = .unit j ⟨s16, .copy rd⟩)
  (hsg : X.ev sg = .unit j (.signal f8 (.mb 0 (-16)) w'))
  (hu : ∀ e i b, X.ev e = .unit i b → i = j ∧ (e = rd ∨ e = c ∨ e = sg))
  (hls0 : ∀ l ∈ ls0, l.ByteAt none)
include hi0 ham hj hrd hc hsg hu hls0

omit hd in
/-- **A write**: thread 0's `mbarrier.init` or arrive of `flag`, the copy's complete-tx of `flag` or write of
`slot`, a barrier arrival at a word, or a thread's store of global bytes. -/
theorem writer {w : E} (hw : X.Writes w) (hi : ¬X.IsInit w) :
    w = i0 ∨ w = am ∨ w = sg ∨ w = c ∨ (∃ l, X.fp w = [l] ∧ ∀ p, ¬l.ByteAt p) ∨
      ∃ (t : Th B src dst allocs) (q : Nat) (ls : List Loc) (n : Nat), X.ev w = .own t (t, 15 + off t.2) 0 (.acc ⟨ls, .write .weak n⟩) ∧
        ((launch B src dst allocs).env d t.1 t.2).bytes (.sp .global) 4 4 (gaddr q t.2 % 2 ^ 64) = some ls := by
  cases hev : X.ev w with
  | init l v => exact absurd ⟨l, v, hev⟩ hi
  | own t r k x =>
    obtain ⟨i, jj, rfl, hsh⟩ := (ev_shape hA).own hx.upTo hev
    simp only [Shape] at hsh
    rcases hsh with ⟨rfl, rfl, rfl, v, rfl⟩ | ⟨rfl, rfl, rfl, v, rfl⟩ | ⟨ht, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, ins, rfl⟩ | ⟨rfl, rfl, rfl, u0, rfl⟩ | ⟨rfl, rfl, rfl, v, rfl⟩ | ⟨rfl, rfl, rfl, u, rfl⟩ |
      ⟨rfl, rfl, rfl, q, v, rfl⟩ | ⟨ht, rfl, rfl, rfl, v, rfl⟩ | ⟨ht, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, v, rfl⟩ |
      ⟨rfl, rfl, rfl, v, rfl⟩ | ⟨rfl, rfl, rfl, v, rfl⟩ | ⟨rfl, rfl, rfl, q, ls, n, hls, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    all_goals try (simp [Exec.Writes, Exec.acc?, hev, Op.writes] at hw; done)
    · obtain rfl : t = th0 hB0 := KLaunch.line_th_eq ht
      exact .inl ((ev_shape hA).acc_unique hx.upTo hev hi0)
    · exact .inr (.inr (.inr (.inr (.inl ⟨((launch B src dst allocs).env d t.1 t.2).meet 0,
        by simp [Exec.fp, hev, Ev.fp], fun p h => by simp [KLaunch.env, Front.threadEnv] at h⟩))))
    · exact .inr (.inr (.inr (.inr (.inl ⟨((launch B src dst allocs).env d t.1 t.2).bar 0,
        by simp [Exec.fp, hev, Ev.fp], fun p h => by simp [KLaunch.env, Front.threadEnv] at h⟩))))
    · obtain rfl : t = th0 hB0 := KLaunch.line_th_eq ht
      exact .inr (.inl ((ev_shape hA).acc_unique hx.upTo hev ham))
    · exact .inr (.inr (.inr (.inr (.inr ⟨t, q, ls, n, rfl, hls⟩))))
  | unit i b =>
    obtain ⟨-, rfl | rfl | rfl⟩ := hu w i b hev
    · rw [hrd] at hev; cases hev; simp [Exec.Writes, Exec.acc?, hrd, Op.writes] at hw
    · exact .inr (.inr (.inr (.inl rfl)))
    · exact .inr (.inr (.inl rfl))

/-! ### The copy's completion -/

omit hd in
/-- **The copy's accesses are caused before what follows a wait that returned**: the wait observed the complete-tx
(`LemSync.mb_obs_all` over `flag`'s updates, `f8_tx`), which releases at cluster scope and is morally strong with it
(`LemSync.handoff_sync`); the copy's write and its source read are caused before what the wait reaches in program order
(`Exec.bulk_publishes`), with no `fence.proxy.async`. -/
theorem copy_cause (h : X.Admitted) {t : Th B src dst allocs} {q y : E} {w : Val} {i k : Nat} {fp : List Loc}
    {a : Op Empty .thread} (hq : X.ev q = .own t (t, 7 + off t.2) 1 (.acc ⟨f8, .read (.strong .acquire .cta) (.wait (.parity false)) w⟩))
    (hy : X.ev y = .own t (t, i) k (.acc ⟨fp, a⟩)) (hi : 7 + off t.2 < i) : X.Cause c y ∧ X.Cause rd y := by
  classical
  obtain ⟨A, hAc, hw, harr, hs, hok, hlast⟩ := f8_tx hA hx (t0 := th0 hB0) rfl hi0
  have hql : X.SameFp q i0 := fun l => by simp [Exec.In, Exec.fp, hq, hi0, Ev.fp]
  have hobs := LemSync.mb_obs_all h hw hi0 (fun b hr hl hi => f8_cause hA hx h rfl hi0 hr hl hi) harr hs hok hlast hq hql sg
    ((hAc sg).2 (.inr ⟨j, w', hsg⟩))
  have hms : X.MorallyStrong sg q := hs sg ((hAc sg).2 (.inr ⟨j, w', hsg⟩)) q
    (by simp [Exec.Reads, Exec.acc?, hq, Op.reads]) hql (not_init_own hq)
  have huc : X.issueOf c = some j := by simp [Exec.issueOf, hc]
  have hur : X.issueOf rd = some j := by simp [Exec.issueOf, hrd]
  have hnt : ∀ nm p b, X.space (.byte nm p b) ≠ .tmem := fun nm p b he => by
    have h8 : (X.space (.byte nm p b)).bits = 8 := by rw [hx.space]; simp [KLaunch.prog]
    rw [he] at h8; simp [Space.bits] at h8
  have hpub := fun x (hux : X.issueOf x = some j) (hkx : X.obj x = false) (hwx : ∀ l ∈ X.fp x, X.space l ≠ .tmem)
      (hmx : ∀ a ok, X.operand? x ≠ some (.map a ok)) =>
    Exec.bulk_publishes h (w := x) ⟨j, hux, by simp [Exec.asyncOp, hj, AsyncOp.bulk]⟩ hwx hmx
      ⟨hkx, .inl ⟨⟨j, hux, by simp [Exec.issueOf, hsg]⟩, (Exec.obj_unit hsg)⟩⟩
    (by simp [Exec.rel, hsg, Access.signal, Exec.acc?, Op.rel]) hobs hms hq (by simp [Exec.acq, hq, Op.acq, Exec.acc?]) (hx.access_order hq hy (.inl hi)
      ((own_plain hA hx hq).trans (own_plain hA hx hy).symm))
    (proxy_own hy)
  exact ⟨hpub c huc (Exec.obj_unit hc) (fun l hl => by
      simp only [Exec.fp, hc, s16, List.mem_map] at hl; obtain ⟨b, -, rfl⟩ := hl; exact hnt _ _ _)
      (by simp [Exec.operand?, Exec.acc?, hc, Op.operand?]),
    hpub rd hur (Exec.obj_unit hrd) (fun l hl => by
      simp only [Exec.fp, hrd] at hl
      rw [hx.space]
      rcases d.V.spaceOf_gridByte (hls0 l hl) with h | h <;> simp [KLaunch.prog, h])
      (by simp [Exec.operand?, Exec.acc?, hrd, Op.operand?])⟩

/-! ### The parameters -/

omit hd in
/-- **A parameter load reads initial values**: a thread's load before the barrier (`src`'s or `dst`'s, records 0 and 1)
takes every byte from its initial value: a parameter's byte is no byte of `flag` or `slot`, so its only writes are the
threads' stores, which follow the barrier (`bar_cause`). -/
theorem param_read (h : X.Admitted) {t : Th B src dst allocs} {r : E} {i : Nat} {ps : List Loc} {v : Val}
    (hr : X.ev r = .own t (t, i) 0 (.acc ⟨ps, .read .weak .ret v⟩)) (hi : i < 5) : ∀ w l, X.rf w l r → X.IsInit w := by
  intro w l hrf
  obtain ⟨i', jj, hti, hsh⟩ := (ev_shape hA).own hx.upTo hr
  obtain rfl : i = i' := (Prod.mk.inj hti).2
  have hps : ps = p0 ∨ ps = p1 := by
    simp only [Shape] at hsh
    rcases hsh with ⟨hi1, -, -, w0, h⟩ | ⟨hi1, -, -, w1, h⟩ | ⟨-, hi1, -, -, h⟩ | ⟨hi1, -, -, -, h⟩ |
      ⟨hi1, -, -, -, h⟩ | ⟨hi1, -, -, -, h⟩ | ⟨hi1, -, -, -, h⟩ | ⟨hi1, -, -, -, -, h⟩ | ⟨-, hi1, -, -, -, h⟩ |
      ⟨-, hi1, -, -, h⟩ | ⟨hi1, -, -, -, h⟩ | ⟨hi1, -, -, -, h⟩ | ⟨hi1, -, -, -, h⟩ | ⟨hi1, -, -, -, -, -, -, h⟩ |
      ⟨hi1, -, -, h⟩
    all_goals try (first | (cases h; done) | omega)
    · exact .inl (Access.mk.inj (Ev.acc.inj h)).1
    · exact .inr (Access.mk.inj (Ev.acc.inj h)).1
  by_contra hwi
  obtain ⟨hw, -, hwl, hrl⟩ := h.wf.rf_wf w l r hrf
  have hl' : l ∈ ps := by simpa [Exec.In, Exec.fp, hr, Ev.fp] using hrl
  have hlb : ∃ nm b, l = .byte nm none b := by
    rcases hps with rfl | rfl <;> simp only [p0, p1, List.mem_map] at hl' <;> obtain ⟨b, -, rfl⟩ := hl' <;>
      exact ⟨_, b, rfl⟩
  obtain ⟨nm, b, rfl⟩ := hlb
  rcases writer hA hx hB0 hi0 ham hj hrd hc hsg hu hls0 hw hwi with
    rfl | rfl | rfl | rfl | ⟨l', hfp, hl''⟩ | ⟨t', q', ls, n, hst, hls⟩
  · simp [Exec.In, Exec.fp, hi0, Ev.fp, f8] at hwl
  · simp [Exec.In, Exec.fp, ham, Ev.fp, f8] at hwl
  · simp [Exec.In, Exec.fp, hsg, Access.signal, f8] at hwl
  · simp [Exec.In, Exec.fp, hc, s16] at hwl
  · rw [Exec.In, hfp, List.mem_singleton] at hwl
    subst l'
    exact hl'' none rfl
  · exact h.not_cause_rf hrf (not_nc_acc hr)
      (bar_cause hA hx h hr hst hi (by omega) (proxy_own hr) (proxy_own hst))

omit hd in
/-- **A parameter load returns its argument**: where its 8 bytes start as the argument `a`'s (`init_p0`, `init_p1`), the
pointer it loads is `a` (`param_read`, `load_of_inits`). -/
theorem param_num (h : X.Admitted) {t : Th B src dst allocs} {r : E} {i : Nat} {ps : List Loc} {v : Val} {a : Nat}
    (hr : X.ev r = .own t (t, i) 0 (.acc ⟨ps, .read .weak .ret v⟩)) (hi : i < 5) (hlen : ps.length = 8)
    (hinit : ∀ j l, ps[j]? = some l → (launch B src dst allocs).init d l = .num (a / 256 ^ j % 256))
    (ha : a < 2 ^ 64) {q : Nat} (hq : Loaded 8 v q) : q = a := by
  obtain ⟨y, rfl, hy2⟩ := load_of_inits hx.upTo h hr hinit
    (param_read hA hx hB0 hi0 ham hj hrd hc hsg hu hls0 h hr hi)
  rw [hlen, show (256 : Nat) ^ 8 = 2 ^ 64 by norm_num, Nat.mod_eq_of_lt ha] at hy2
  rw [show q = y % 2 ^ 64 from hq]; exact hy2

/-! ### The values -/

/-- **A store writes its thread's output word**: its pointer is `dst` (`param_num`), so its bytes are `out_bytes`'. -/
theorem store_fp (h : X.Admitted) (hℓ : (launch B src dst allocs).Admits d) {ao oo : Nat} {Ao : Alloc}
    (hAo : allocs[ao]? = some Ao) (hdst : dst = Ao.base + oo) (hoo : oo + 4 * B ≤ Ao.size) (hdal : dst % 4 = 0)
    {t : Th B src dst allocs} {st : E} {ls : List Loc} {m : Nat}
    (hst : X.ev st = .own t (t, 15 + off t.2) 0 (.acc ⟨ls, .write .weak m⟩)) :
    ls = (List.range 4).map fun j => .heap ao (oo + 4 * t.2 + j) := by
  have hx' := hx
  obtain ⟨name, -, -, hn, -⟩ := hx'
  obtain ⟨n, jj, hr, -, hj⟩ := Prog.own_name hn hst
  obtain rfl := (Prod.mk.inj hr).2
  simp only [ownAt, Option.bind_eq_some_iff] at hj
  obtain ⟨rr, hrr, st', hst', hxj⟩ := hj
  obtain ⟨k0, s0, hAt⟩ := hA t
  obtain ⟨w1, q1, ls', n', hl1, h2, hls', rfl⟩ := stop_store hAt hrr
  simp only [CopyHandoff.st, List.getElem?_cons_zero, Option.some.injEq] at hst'
  subst hst'
  rcases jj with _ | jj
  · simp only [List.getElem?_cons_zero, Option.some.injEq, Ev.acc.injEq, Access.mk.injEq] at hxj
    obtain ⟨rfl, -⟩ := hxj
    have htB : (t.2 : Nat) < B := KLaunch.tid_lt t.2
    have hbelow : Ao.base + Ao.size ≤ 2 ^ 64 := hℓ.2.2.2.2.1 Ao (List.mem_of_getElem? hAo)
    obtain ⟨r2, hr2⟩ := hx.own_event (t := t) (i := 1) (k := 0) (j := 0) (x := .acc ⟨p1, .read .weak .ret w1⟩)
      (by simp [ownAt, h2, ld])
    have hq1 : q1 = dst := param_num hA hx hB0 hi0 ham hj hrd hc hsg hu hls0 h hr2 (by norm_num) (by simp [p1])
      (init_p1 hd) (by omega) hl1
    rw [hq1, out_bytes hd hℓ hAo hdst hoo hdal t] at hls'
    exact (Option.some.inj hls').symm
  · simp at hxj

/-- **The copy reads the input's initial bytes**: where its source is the input's 16 bytes, initialized, no write but
their initial values reaches them (the stores write the output allocation's bytes, `store_fp`), so it
returns a number whose byte `i` is the input's byte `i`. -/
theorem rd_byte (h : X.Admitted) (hℓ : (launch B src dst allocs).Admits d) {ai ao oi oo : Nat} {Ao : Alloc}
    (hAo : allocs[ao]? = some Ao) (hdst : dst = Ao.base + oo) (hoo : oo + 4 * B ≤ Ao.size) (hdal : dst % 4 = 0)
    (hne : ai ≠ ao) (hin0 : ls0 = (List.range 16).map fun j => .heap ai (oi + j))
    (hin : ∀ i < 16, ∃ x < 256, (launch B src dst allocs).init d (.heap ai (oi + i)) = .num x) :
    (∃ y, X.rv rd = .num y) ∧ ∀ i < 16, ∀ x, (launch B src dst allocs).init d (.heap ai (oi + i)) = .num x →
      x < 256 → (X.rv rd).part 8 i = some x := by
  have hrr : X.Reads rd := by simp [Exec.Reads, Exec.acc?, hrd, Op.reads]
  have hri : ¬X.IsInit rd := fun ⟨_, _, h'⟩ => by rw [hrd] at h'; cases h'
  have hsrc : ∀ w l, X.rf w l rd → X.IsInit w := fun w l hrf => by
    by_contra hwi
    obtain ⟨hw, -, hwl, hrl⟩ := h.wf.rf_wf w l rd hrf
    have hl' : l ∈ ls0 := by simpa [Exec.In, Exec.fp, hrd] using hrl
    rw [hin0, List.mem_map] at hl'
    obtain ⟨i, -, rfl⟩ := hl'
    rcases writer hA hx hB0 hi0 ham hj hrd hc hsg hu hls0 hw hwi with
      rfl | rfl | rfl | rfl | ⟨l', hfp, hl''⟩ | ⟨t', q', ls, n, hst, -⟩
    · simp [Exec.In, Exec.fp, hi0, Ev.fp, f8] at hwl
    · simp [Exec.In, Exec.fp, ham, Ev.fp, f8] at hwl
    · simp [Exec.In, Exec.fp, hsg, Access.signal, f8] at hwl
    · simp [Exec.In, Exec.fp, hc, s16] at hwl
    · rw [Exec.In, hfp, List.mem_singleton] at hwl
      subst l'
      exact hl'' none rfl
    · have hls := store_fp hd hA hx hB0 hi0 ham hj hrd hc hsg hu hls0 h hℓ hAo hdst hoo hdal hst
      subst hls
      simp only [Exec.In, Exec.fp, hst, Ev.fp, List.mem_map, List.mem_range] at hwl
      obtain ⟨jj, -, hjj⟩ := hwl
      exact hne ((Loc.heap.inj hjj).1).symm
  have hval : ∀ w l, X.rf w l rd → ∃ i x, l = .heap ai (oi + i) ∧ i < 16 ∧ x < 256 ∧
      X.ev w = .init l (.num x) := fun w l hrf => by
    obtain ⟨l', v', hw⟩ := hsrc w l hrf
    obtain ⟨-, -, hwl, hrl⟩ := h.wf.rf_wf w l rd hrf
    have hll : l = l' := by simpa [Exec.In, Exec.fp, hw] using hwl
    subst hll
    have hl' : l ∈ ls0 := by simpa [Exec.In, Exec.fp, hrd] using hrl
    rw [hin0, List.mem_map] at hl'
    obtain ⟨i, hi16, rfl⟩ := hl'
    rw [List.mem_range] at hi16
    obtain ⟨x, hx256, hxi⟩ := hin i hi16
    exact ⟨i, x, rfl, hi16, hx256, by rw [hw, hx.initial_value hw]; exact congrArg _ hxi⟩
  have hret := h.wf.rv_wf rd hrr
  have hnobj : ∀ w l, X.rf w l rd → (X.wv w).obj = false := fun w l hrf => by
    obtain ⟨i, x, -, -, -, hw⟩ := hval w l hrf
    simp [Exec.wv, hw, Val.obj, Exec.acc?]
  rcases hret with ⟨ho,a,m,ha,hv⟩ | ⟨⟨n,hn,-⟩,parts⟩
  · rw [hv,hnobj a m ha] at ho; cases ho
  refine ⟨⟨n,hn⟩, fun i hi x hxi hx256 => ?_⟩
  have hl : (X.fp rd)[i]? = some (.heap ai (oi + i)) := by
    simp [Exec.fp, hrd, hin0, hi]
  obtain ⟨w, hrf⟩ := h.wf.rf_total rd _ hrr (List.mem_of_getElem? hl)
  obtain ⟨i', x', hl', -, -, hw⟩ := hval w _ hrf
  have hii : i' = i := by have := (Loc.heap.inj hl').2; omega
  subst i'
  have hxx : x' = x := by
    have := hx.initial_value hw
    rw [show ((launch B src dst allocs).prog d).init = (launch B src dst allocs).init d from rfl, hxi] at this
    exact Val.num.inj this
  subst x'
  have hsp : (X.space (.heap ai (oi + i))).bits = 8 := by
    rw [hx.space]; rfl
  simpa [hsp] using (parts w _ hrf).2 i 0 x hl (by simp [Exec.fp, hw])
    (by rw [hsp]; simp [Exec.wv, hw, part_eight, Nat.mod_eq_of_lt hx256, Exec.acc?])

omit hd in
/-- **A thread's load of the slot returns the copy's bytes**: the copy's write is caused before it (`copy_cause`) and is
the only write of the slot's bytes but their initial values, so each byte is the copy's (`LemLast.reads_last`), which
is what the copy read. -/
theorem ld_byte (h : X.Admitted) (hrdn : ∃ y, X.rv rd = .num y) {t : Th B src dst allocs} {q ld : E} {w x : Val}
    (hq : X.ev q = .own t (t, 7 + off t.2) 1 (.acc ⟨f8, .read (.strong .acquire .cta) (.wait (.parity false)) w⟩))
    (hld : X.ev ld = .own t (t, 12 + off t.2) 0 (.acc ⟨(sw (t.2 % 4)), .read .weak .ret x⟩)) :
    (∃ y, X.rv ld = .num y) ∧ ∀ j < 4, (X.rv ld).part 8 j = (X.rv rd).part 8 (4 * (t.2 % 4) + j) := by
  have hcause := (copy_cause hA hx hB0 hi0 ham hj hrd hc hsg hu hls0 h hq hld (by omega)).1
  have hrr : X.Reads ld := by simp [Exec.Reads, Exec.acc?, hld, Op.reads]
  have hri := not_init_own hld
  have hsrc : ∀ w l, X.rf w l ld → w = c := fun w l hrf => by
    obtain ⟨-, -, -, hrl⟩ := h.wf.rf_wf w l ld hrf
    have hl : l ∈ sw (t.2 % 4) := by simpa [Exec.In, Exec.fp, hld, Ev.fp] using hrl
    simp only [sw, List.mem_map, List.mem_range] at hl
    obtain ⟨jj, hjj, rfl⟩ := hl
    refine LemLast.reads_last h hrf hri (not_nc_acc hld) (by simp [Exec.Writes, Exec.acc?, hc, Op.writes])
      (by simp [Exec.In, Exec.fp, hc, s16]; omega) (fun ⟨_, _, h'⟩ => by rw [hc] at h'; cases h')
      (fun h' => by rw [h', hld] at hc; cases hc) hcause ?_
    intro w' hw' hl' hi' hne _
    rcases writer hA hx hB0 hi0 ham hj hrd hc hsg hu hls0 hw' hi' with
      rfl | rfl | rfl | rfl | ⟨l', hfp, hl''⟩ | ⟨t', q', ls, n, hst, hls⟩
    · simp [Exec.In, Exec.fp, hi0, Ev.fp, f8] at hl'
    · simp [Exec.In, Exec.fp, ham, Ev.fp, f8] at hl'
    · simp [Exec.In, Exec.fp, hsg, Access.signal, f8] at hl'
    · exact absurd rfl hne
    · rw [Exec.In, hfp, List.mem_singleton] at hl'
      subst l'
      exact (hl'' _ rfl).elim
    · have h' := KLaunch.bytes_plain _ _ _ _ _ _ _ hls _ (by simpa [Exec.In, Exec.fp, hst, Ev.fp] using hl')
      simp at h'
  have hret := h.wf.rv_wf ld hrr
  obtain ⟨y, hy⟩ := hrdn
  have hnobj : ∀ w l, X.rf w l ld → (X.wv w).obj = false := fun w l hrf => by
    obtain rfl := hsrc w l hrf
    simp [Exec.wv, hc, hy, Val.obj, Exec.acc?]
  rcases hret with ⟨ho,a,m,ha,hv⟩ | ⟨⟨n,hn,-⟩,parts⟩
  · rw [hv,hnobj a m ha] at ho; cases ho
  refine ⟨⟨n,hn⟩, fun jj hjj => ?_⟩
  have hl : (X.fp ld)[jj]? = some (.byte "slot" (some (0, none)) (4 * (t.2 % 4) + jj)) := by
    simp [Exec.fp, hld, Ev.fp, sw, hjj]
  obtain ⟨w, hrf⟩ := h.wf.rf_total ld _ hrr (List.mem_of_getElem? hl)
  rw [hsrc w _ hrf] at hrf
  rw [hy]
  have hsp : (X.space (.byte "slot" (some (0, none)) (4 * (t.2 % 4) + jj))).bits = 8 := by
    rw [hx.space]; simp [KLaunch.prog]
  simpa [hsp, Val.part] using (parts c _ hrf).2 jj (4 * (t.2 % 4) + jj) _ hl
    (by simp only [Exec.fp, hc, s16, List.getElem?_map]
        rw [List.getElem?_range (by omega : 4 * (t.2 % 4) + jj < 16)]; rfl)
    (by rw [hsp]; simp [Exec.wv, hc, hy, part_eight, Exec.acc?, bits, pow_mul])

end Copy

end Exec

/-! ## The output -/

/-- **The output**: in every admitted execution of complete runs of every launch of one CTA and a 1-D block whose input pointer is
byte `oi` of allocation `ai`, 16-aligned, its 16 bytes initialized, and whose output pointer is byte `oo` of another
allocation `ao`, 4-aligned with room for the `B` words, thread `t`'s store writes bytes `oo + 4t` to `oo + 4t + 3` of
`ao` (record `15 + off`), its byte `j` the initial value of the input's byte `4 (t % 4) + j`, and it is those bytes'
only write but their initial values, and their last (coherence-after every other write of them). -/
theorem output (hℓ : (launch B src dst allocs).Admits d) {ai ao oi oo : Nat} {Ai Ao : Alloc}
    (hAi : allocs[ai]? = some Ai) (hsrc : src = Ai.base + oi) (hoi : oi + 16 ≤ Ai.size) (hsal : src % 16 = 0)
    (hin : ∀ i < 16, ∃ x < 256, (launch B src dst allocs).init d (.heap ai (oi + i)) = .num x)
    (hAo : allocs[ao]? = some Ao) (hdst : dst = Ao.base + oo) (hoo : oo + 4 * B ≤ Ao.size) (hdal : dst % 4 = 0)
    (hne : ai ≠ ao) {runs : Th B src dst allocs → List (StepOut Loc)}
    (hcomp : ((launch B src dst allocs).prog d).Complete runs) {E : Type}
    {X : Exec (ids (Th B src dst allocs) Nat Nat Loc) E} (hx : ((launch B src dst allocs).prog d).Executes runs X)
    (hadm : X.Admitted) (t : Th B src dst allocs) :
    ∃ st n, X.ev st = .own t (t, 15 + off t.2) 0
        (.acc ⟨((List.range 4).map fun j => .heap ao (oo + 4 * t.2 + j)), .write .weak n⟩) ∧
      (∀ j < 4, (launch B src dst allocs).init d (.heap ai (oi + 4 * (t.2 % 4) + j)) =
        .num (n / 256 ^ j % 256)) ∧
      (∀ w, X.Writes w → X.Overlap w st → w ≠ st → X.co w st) ∧
      ∀ w, X.Writes w → ¬X.IsInit w → X.Overlap w st → w = st := by
  classical
  obtain ⟨-, -, hB0, hB⟩ := KLaunch.line_shape hℓ
  have hF : ∀ th, Full ((launch B src dst allocs).env d th.1 th.2) th.2 (runs th) := fun th =>
    let ⟨_, g, hxs⟩ := hcomp.run (hcomp.not_cancels ((KDecoded.is_of decoded hd).noCancel (by simp [body]))) th; th_full hd hB th g hxs
  have hA : ∀ th, ∃ k s, ann ((launch B src dst allocs).env d th.1 th.2) th.2 k s (runs th) := fun th =>
    let ⟨s, h⟩ := hF th; ⟨20, s, h⟩
  have hbi : Ai.base + Ai.size ≤ 2 ^ 64 := hℓ.2.2.2.2.1 Ai (List.mem_of_getElem? hAi)
  -- thread 0's records: the copy and its unit, the parameter load, the init and the arrive
  obtain ⟨ls, v, w, j, rd, c, sg, h8, hj, hrd, hc, hsg, hu⟩ := copy hA hx hF hB0
  obtain ⟨w0, q0, ls', v0, v', w', hl0, hb0, h1, h4, h7, h8'⟩ := t0_recs hA hx hF hB0
  obtain rfl : ls = ls' := by
    rw [h8] at h8'; simp only [cp, tileRec, List.isEmpty_nil, ↓reduceIte, List.append_nil, Option.some.injEq,
      StepOut.mk.injEq] at h8'; simp at h8'; exact h8'.1.1
  obtain ⟨i0, hi0⟩ := hx.own_of h4 (k := 0) (j := 0) rfl
  obtain ⟨am, ham⟩ := hx.own_of h7 (k := 0) (j := 0) rfl
  obtain ⟨r1, hr1⟩ := hx.own_of h1 (k := 0) (j := 0) rfl
  have hls0 : ∀ l ∈ ls, l.ByteAt none := KLaunch.bytes_plain _ _ _ _ _ _ _ hb0
  have hq0 : q0 = src := param_num hA hx hB0 hi0 ham hj hrd hc hsg hu hls0 hadm hr1 (by norm_num) (by simp [p0])
    (init_p0 hd) (by omega) hl0
  have hin0 : ls = (List.range 16).map fun j => .heap ai (oi + j) := by
    have hs64 : src < 2 ^ 64 := by
      have := hℓ.2.2.2.2.1 Ai (List.mem_of_getElem? hAi); omega
    rw [hq0, Nat.mod_eq_of_lt hs64, src_bytes hd hℓ hAi hsrc hoi hsal] at hb0; exact (Option.some.inj hb0).symm
  -- thread `t`'s records: its wait, its load of the slot, its store
  obtain ⟨r2, q, ld, st, w1, q1, ww, x, n, lt, hr2, h1', hq, hld, hn, hst, hlt⟩ := th_events hA hx hF t
  have hlt' := store_fp hd hA hx hB0 hi0 ham hj hrd hc hsg hu hls0 hadm hℓ hAo hdst hoo hdal hst
  obtain ⟨hrdn, hrdb⟩ := rd_byte hd hA hx hB0 hi0 ham hj hrd hc hsg hu hls0 hadm hℓ hAo hdst hoo hdal hne hin0 hin
  obtain ⟨⟨y, hy⟩, hldb⟩ := ld_byte hA hx hB0 hi0 ham hj hrd hc hsg hu hls0 hadm hrdn hq hld
  have hxy : x = .num y := by rw [← hy]; simp [Exec.rv, hld, Op.rv?, Exec.acc?]
  subst hxy
  have hny : n = y % 2 ^ 32 := by simpa [Loaded] using hn
  -- the store is its bytes' only write but their initial values
  have huniq : ∀ w, X.Writes w → ¬X.IsInit w → X.Overlap w st → w = st := by
    rintro w hw hwi ⟨l, hl, hls⟩
    have hl' : l ∈ lt := by simpa [Exec.In, Exec.fp, hst, Ev.fp] using hls
    rw [hlt', List.mem_map] at hl'
    obtain ⟨jj, hjj, rfl⟩ := hl'
    rw [List.mem_range] at hjj
    rcases writer hA hx hB0 hi0 ham hj hrd hc hsg hu hls0 hw hwi with
      rfl | rfl | rfl | rfl | ⟨l', hfp, hl''⟩ | ⟨t', q', ls2, n2, hst2, -⟩
    · simp [Exec.In, Exec.fp, hi0, Ev.fp, f8] at hl
    · simp [Exec.In, Exec.fp, ham, Ev.fp, f8] at hl
    · simp [Exec.In, Exec.fp, hsg, Access.signal, f8] at hl
    · simp [Exec.In, Exec.fp, hc, s16] at hl
    · rw [Exec.In, hfp, List.mem_singleton] at hl
      subst l'
      exact (hl'' none rfl).elim
    · have h2 := store_fp hd hA hx hB0 hi0 ham hj hrd hc hsg hu hls0 hadm hℓ hAo hdst hoo hdal hst2
      subst h2
      simp only [Exec.In, Exec.fp, hst2, Ev.fp, List.mem_map, List.mem_range] at hl
      obtain ⟨j2, hj2, hj2e⟩ := hl
      have he := (Loc.heap.inj hj2e).2
      obtain rfl : t' = t := KLaunch.line_th_eq (by omega)
      exact (ev_shape hA).acc_unique hx.upTo hst2 hst
  refine ⟨st, n % 2 ^ 32, by rw [hst, hlt'], fun jj hjj => ?_,
    LemLast.co_last hadm (by simp [Exec.Writes, Exec.acc?, hst, Op.writes]) (not_init_own hst)
      (fun w' hw' hov hi' hne' => absurd (huniq w' hw' hi' hov) hne'), huniq⟩
  obtain ⟨xj, hxj, hinit⟩ := hin (4 * (t.2 % 4) + jj) (by omega)
  have hb := hrdb (4 * (t.2 % 4) + jj) (by omega) xj hinit hxj
  rw [← hldb jj hjj, hy] at hb
  simp only [part_eight, Option.some.injEq] at hb
  rw [Nat.add_assoc, hinit, ← hb, hny]
  apply congrArg Val.num
  interval_cases jj <;> simp only [pow_zero, pow_one, Nat.reducePow] <;> omega

/-- **Every run is bounded**, for every launch of one CTA and a 1-D block the contract admits: no thread's run from its
start has more than 41 records (`Annot.bound`, the annotation's measure `μ` at the start; not tight: thread 0's complete
run has 19, another thread's 17). -/
theorem bounded (hℓ : (launch B src dst allocs).Admits d) (th : Th B src dst allocs) {rs : List (StepOut Loc)}
    {s : TState Reg} (g : Run ((launch B src dst allocs).env d th.1 th.2) ((launch B src dst allocs).env d th.1 th.2).start rs s) :
    rs.length ≤ 41 := by
  have := (th_annot hd (KLaunch.line_shape hℓ).2.2.2 th).bound g
  simp only [μ, Env.start, Bool.false_eq_true, ite_false] at this
  omega

end Launch

/-! ## Runs stopped anywhere -/

section Stopped

variable {d : KDecoded} (hd : decodeKernelText text = .ok d) {B src dst : Nat} {allocs : List Alloc} (hB : B ≤ 1024)
  {runs : Th B src dst allocs → List (StepOut Loc)}
  (hrun : ∀ th, ∃ s, Run (((launch B src dst allocs).prog d).env th) (((launch B src dst allocs).prog d).env th).start
    (runs th) s)
include hd hB hrun

/-- **A stopped run's records** are of the kinds `Kind` lists. -/
theorem run_kind (th : Th B src dst allocs) {n : Nat} {r : StepOut Loc} (hr : (runs th)[n]? = some r) :
    Kind ((launch B src dst allocs).env d th.1 th.2) r :=
  let ⟨_, g⟩ := hrun th
  let ⟨_, hA⟩ := ((th_annot hd hB th).run g).1
  kinds hA r (List.mem_of_getElem? hr)

/-- **A meeting offers line 5 and barrier 0**, in stopped runs: meetings are the barrier's (`barRec`, `badRec` at line 5). -/
theorem meet_site {t : Th B src dst allocs} {i k j : Nat} {l : Loc} {o : Offer} {y : Offers}
    (h : ownAt runs t i k j = some (.meet l o y)) : o = { site := 5, arg := 0 } := by
  simp only [ownAt, Option.bind_eq_some_iff] at h
  obtain ⟨rr, hrr, st', hst, hxj⟩ := h
  rcases run_kind hd hB hrun t hrr with rfl | ⟨_, _, rfl⟩ | rfl | ⟨_, rfl⟩ | ⟨a, ls, v, w', -, rfl⟩ | ⟨_, _, rfl⟩ |
    ⟨a, ls, m, hls, rfl⟩ | rfl | ⟨_, _, _, _, _, rfl⟩ | ⟨_, rfl⟩
  all_goals rcases k with _ | _ | _ | _ | k
  all_goals simp only [e, ld, ini, arr, cp, tileRec, List.isEmpty_nil, ↓reduceIte, List.append_nil, wt, st, ex, barRec,
    badRec, List.getElem?_cons_zero,
    List.getElem?_cons_succ, List.getElem?_nil, Option.some.injEq, reduceCtorEq] at hst
  all_goals try subst hst
  all_goals rcases j with _ | _ | j
  all_goals simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, List.getElem?_nil, Option.some.injEq,
    reduceCtorEq, Ev.meet.injEq] at hxj
  all_goals obtain ⟨-, rfl, -⟩ := hxj; rfl


variable {E : Type} {X : Exec (ids (Th B src dst allocs) Nat Nat Loc) E}
  (hx : ((launch B src dst allocs).prog d).Executes runs X)
include hx

omit hB hrun in
/-- **A parameter load returns its argument**, in an admitted execution of records issued past failed lines too
(`Prog.Later`): no step writes a parameter's byte (`Warp.param_reads`), so its bytes' only writes are their initial
values. -/
theorem param_val (hL : ∀ th, Prog.Later (((launch B src dst allocs).prog d).env th)
      (((launch B src dst allocs).prog d).env th).start (runs th))
    (h : X.Admitted) {r : E} {t : Th B src dst allocs} {i : Nat} {v : Val} {q a : Nat} (nm : String)
    (hnm : nm ∈ params.map (·.name))
    (hinit : ∀ j l, ((List.range 8).map (.byte nm none))[j]? = some l →
      (launch B src dst allocs).init d l = .num (a / 256 ^ j % 256)) (ha : a < 2 ^ 64)
    (hr : X.ev r = .own t (t, i) 0 (.acc ⟨((List.range 8).map (.byte nm none)), .read .weak .ret v⟩))
    (hq : Loaded 8 v q) : q = a := by
  have hD := KDecoded.is_of decoded hd
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hnm
  have hsrc : ∀ w l, X.rf w l r → X.IsInit w := fun w l hrf => by
    have hl : l ∈ (List.range 8).map (.byte p.name none) := by
      simpa [Exec.In, Exec.fp, Ev.fp, hr] using (h.wf.rf_wf w l r hrf).2.2.2
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hl
    refine Warp.param_reads (by simpa [hd, Except.toOption] using names)
      (by rw [hD.body]; decide) hL hx.upTo h ?_ hrf
    rw [hx.space]
    exact Warp.param_space (by rw [hD.params]; exact hp) j
  obtain ⟨y, rfl, hy2⟩ := load_of_inits hx.upTo h hr hinit hsrc
  have h8 : (256 : Nat) ^ ((List.range 8).map (Loc.byte p.name none)).length = 2 ^ 64 := by simp
  rw [h8, Nat.mod_eq_of_lt ha] at hy2
  simp only [Loaded] at hq
  omega

end Stopped


/-- **Nothing is stuck**, for every launch of one CTA and a 1-D block the contract admits whose input names 16 aligned bytes of an
allocation and whose output has room for `B` aligned words of one: no run of the launch's threads, with records issued
past failed lines, meeting the instances read off them (`Prog.Met`), with an admitted execution, leaves a thread where
no step is valid (`¬Prog.Undefined`). Take the stuck lane with the fewest meetings: its meetings' instances hold only
the runs' records (`Prog.Stuck.prefix_meetings`). At the barrier a failed meeting needs an offer at another line, which
`Met` excludes (`Prog.Met.all`, `meet_site`); the
copy's source and the store's address are the pointers the parameter loads returned (`param_val`), whose bytes exist
(`src_bytes`, `out_bytes`); every other line steps for any value its reads return (`progress`). -/
theorem defined {d : KDecoded} (hd : decodeKernelText text = .ok d) {B src dst : Nat} {allocs : List Alloc}
    (hℓ : (launch B src dst allocs).Admits d) {ai ao oi oo : Nat} {Ai Ao : Alloc}
    (hAi : allocs[ai]? = some Ai) (hsrc : src = Ai.base + oi) (hoi : oi + 16 ≤ Ai.size) (hsal : src % 16 = 0)
    (hAo : allocs[ao]? = some Ao) (hdst : dst = Ao.base + oo) (hoo : oo + 4 * B ≤ Ao.size) (hdal : dst % 4 = 0) :
    ¬((launch B src dst allocs).prog d).Undefined := by
  rintro ⟨runs, hstuck, issued, hb, hmet, -, E, X, hx, hadm⟩
  obtain ⟨-, -, hB0, hB⟩ := KLaunch.line_shape hℓ
  have hs64 : src < 2 ^ 64 := by have := hℓ.2.2.2.2.1 Ai (List.mem_of_getElem? hAi); omega
  have hd64 : dst < 2 ^ 64 := by have := hℓ.2.2.2.2.1 Ao (List.mem_of_getElem? hAo); omega
  have hrun : ∀ th, ∃ s, Run (((launch B src dst allocs).prog d).env th)
      (((launch B src dst allocs).prog d).env th).start (runs th) s := fun th => let ⟨s, _, h, _⟩ := hb th; ⟨s, h⟩
  have hpre : ∀ th, runs th <+: issued th := fun th => let ⟨_, tl, _, he, _⟩ := hb th; ⟨tl, he.symm⟩
  have hL : ∀ th, Prog.Later (((launch B src dst allocs).prog d).env th)
      (((launch B src dst allocs).prog d).env th).start (issued th) :=
    fun th => let ⟨_, _, h, he, ht⟩ := hb th; Prog.issued_later h he ht
  -- the lowest stuck lane meets only the runs' records (`Prog.Stuck.prefix_meetings`)
  obtain ⟨th, s, hs, ⟨hxs, hns⟩, hmin⟩ := Prog.Stuck.prefix_meetings (P := (launch B src dst allocs).prog d)
    hstuck hb fun _ _ _ _ h => (Loc.meet.inj h).2.2
  have hAs := (th_annot hd hB th).inv.run hs
  suffices h : ∃ r s', Valid (((launch B src dst allocs).prog d).env th) s r s' from
    let ⟨r, s', hv⟩ := h; hns r s' hv
  have hins : (Offers.all (fun _ => some ({ site := 5, arg := 0 } : Offer)) (·.site == 5) = true ∧ Offers.all (fun _ => some ({ site := 5, arg := 0 } : Offer)) (·.arg == 0) = true) := by decide
  refine KLaunch.line_th (Q := fun env _ t => env.bytes (.sp .shared) 8 8 (env.window + 1024) = some f8 →
      env.bytes (.sp .shared) 16 16 (env.window + 1040) = some s16 →
      env.bytes (.sp .shared) 4 4 (saddr env.window t % 2 ^ 32) = some (sw (t % 4)) → A env t s (runs th) →
      ¬Exited env s → (s.pc = 5 → s.fault = false) →
      (s.pc = 8 → (env.bytes (.sp .global) 16 16 (s.num env (.disp 1 64 0))).isSome) →
      (s.pc = 17 → (env.bytes (.sp .global) 4 4 (s.num env (.disp 13 64 0))).isSome) → ∃ r s', Valid env s r s')
    (fun _ _ hk _ ht hf hs hw hA hxs h5 h8 h17 =>
      let ⟨r, s', hv, _⟩ := progress hk (KDecoded.is_of decoded hd) hf hs hw ht (fun _ => .num 0) _ hins (.num 0)
        (.num 0) (.num 0) (.num 0) (.num 0) (.num 0) hA hxs h5 h8 h17
      ⟨r, s', hv⟩) (by norm_num) hB th ?_ ?_ ?_ hAs hxs ?_ ?_ ?_
  · rw [KLaunch.line_cta th.1]; exact (bytes_sh hd _ _).1
  · rw [KLaunch.line_cta th.1]; exact (bytes_sh hd _ _).2.1
  · rw [KLaunch.line_cta th.1]; exact (bytes_sh hd _ _).2.2
  · -- a failed meeting's instance offers line 5 everywhere (`Met`)
    intro hpc
    obtain ⟨-, hA5⟩ := hAs
    rw [hpc] at hA5
    simp only [ann] at hA5
    obtain ⟨-, w0, q0, w1, q1, -, -, -, ⟨hf, -⟩ | ⟨-, i, hi, hrs⟩⟩ := hA5
    · exact hf
    · have hm := ownAt_of_mem (mem_positions (rs := runs th) (i := 5)
        (x := .meet (((launch B src dst allocs).env d th.1 th.2).meet 0) { site := 5, arg := 0 } i)
        (by rw [hrs]; simp [pre, badRec]))
      have hoff : ∀ t' i' k' j' o y, ownAt issued t' i' k' j' =
          some (.meet (((launch B src dst allocs).env d th.1 th.2).meet 0) o y) → o = { site := 5, arg := 0 } :=
        fun t' i' k' j' o y hy => meet_site hd hB hrun ((ownAt_prefix hpre).2 (hmin _ _ _ _ _ _ hm _ _ _ _ _ _ hy) hy)
      have h1 := hmet.all ((ownAt_prefix hpre).1 hm) (p := (·.site == 5)) fun _ _ _ _ _ _ hy => by
        simp [hoff _ _ _ _ _ _ hy]
      have h2 := hmet.all ((ownAt_prefix hpre).1 hm) (p := (·.arg == 0)) fun _ _ _ _ _ _ hy => by
        simp [hoff _ _ _ _ _ _ hy]
      rw [h1, h2] at hi; cases hi
  · -- the copy's source: the input pointer
    intro hpc
    obtain ⟨-, hA8⟩ := hAs
    rw [hpc] at hA8
    simp only [ann] at hA8
    obtain ⟨-, -, w0, q0, w1, q1, hl0, -, ⟨-, hr1, -, -, -⟩, i, u0, w0', u, w, v, hrs⟩ := hA8
    obtain ⟨r1, hr1e⟩ := hx.own_event ((ownAt_prefix hpre).1 (ownAt_of_mem (mem_positions (rs := runs th) (i := 0)
      (x := .acc ⟨p0, .read .weak .ret w0⟩) (by rw [hrs]; simp [pre, ld]))))
    have hq := param_val hd hx hL hadm "src" (by decide) (init_p0 hd) hs64 hr1e hl0
    rw [num_disp hr1, hq, Nat.mod_eq_of_lt hs64, src_bytes hd hℓ hAi hsrc hoi hsal]
    rfl
  · -- the store's address: the output pointer's word `tid`
    intro hpc
    obtain ⟨-, hA17⟩ := hAs
    rw [hpc] at hA17
    simp only [ann] at hA17
    obtain ⟨-, w0, q0, w1, q1, -, hl1, ⟨-, -, -, -⟩, h12, i, u0, w0', u, w, M, v, w', x, n, -, -, -, hrs⟩ := hA17
    obtain ⟨r2, hr2e⟩ := hx.own_event ((ownAt_prefix hpre).1 (ownAt_of_mem (mem_positions (rs := runs th) (i := 1)
      (x := .acc ⟨p1, .read .weak .ret w1⟩) (by rw [hrs]; simp [pre, ld]))))
    have hq := param_val hd hx hL hadm "dst" (by decide) (init_p1 hd) hd64 hr2e hl1
    rw [num_disp h12, hq, out_bytes hd hℓ hAo hdst hoo hdal th]
    rfl

end Lachesis.CopyHandoff

