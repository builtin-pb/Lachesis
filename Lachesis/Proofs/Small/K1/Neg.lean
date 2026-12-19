import Proofs.Small.K1.Theorem

/-!
# `kernels/k1-guarded-store.neg.ptx`, refuted from its text

The twin stores `v + 1` (`add.s32`) where `k1-guarded-store` stores `v`. For every 1-D launch the contract admits:
* `neg_store`: every admitted execution of every complete run is race-free, and no write of the word writes `v`: the
  property `K1.guarded_store` proves of the kernel fails for the twin in each of them;
* `refuted`: and such an execution exists (the twin's bad run: one where the kernel's property fails, not a racy or
  faulting run as a litmus test's `bad`): a complete run of every thread, meeting no warp instance, has an admitted
  execution (`Real.X`), in which no write of the word writes `v`.
The proof is `K1`'s with one more line, on `Proofs/Kit/Kit.lean` and `K1`'s parameter lemmas.
-/

namespace Lachesis.K1Neg

open Lachesis Lachesis.Exec
open Lachesis.Front hiding flag R
open Lachesis.K1 (launch word p0 p1 params e ld0 ld1 stw ex recs1 flag bytes_p0 bytes_p1 init_p0
  init_p1 bytes_word args_lt)

set_option linter.unusedSectionVars false

/-- The file's text. -/
def text : String := include_str "../../../../kernels/k1-guarded-store.neg.ptx"

/-- `K1.body` with `add.s32 %r5, %r4, 1` before the store, which stores `%r5`. -/
def body : List (Guard Reg × Instr Reg) :=
  [(none, .alu .mov 2 [.reg 0]), (none, .alu .mov 3 [.reg 1]), (none, .alu (.or 32) 4 [.reg 3, .reg 2]),
   (none, .alu (.setp .ne 32 true) 5 [.reg 4, .imm 0]), (some (5, true), .bra 10),
   (none, .ld .weak (.sp .param) 4 [6] (.imm (2 ^ 18))),
   (none, .ld .weak (.sp .param) 8 [7] (.imm (2 ^ 18 * 2))),
   (none, .alu .mov 8 [.reg 7]), (none, .alu (.add 32) 9 [.reg 6, .imm 1]),
   (none, .st .weak (.sp .global) 4 (.disp 8 64 0) [.reg 9]), (none, .exit), (none, .exit)]

/-- **The decode, from the file's text** (as `K1`'s). -/
theorem decoded : checkText text body [.ctaid .x, .tid .x] params = true := by native_decide

/-! ## The threads -/

def inc (n0 : Nat) : Nat := AluOp.apply (.add 32) [n0, 1]

/-- Thread `(0, 0)`'s complete run: the loads, two register lines, the store of `n0 + 1`. -/
def recs0 (u w : Val) (n0 : Nat) (ls : List Loc) : List (StepOut Loc) :=
  [e, e, e, e, e, ld0 u, ld1 w, e, e, stw ls (inc n0), ex]

/-- **The code's annotation** (`K1.ann` with the `add` at line 10). Line 12 is the exited state. -/
def ann (env : Env Reg Loc) (c t : Nat) : Nat → TState Reg → List (StepOut Loc) → Prop
  | 0, s, rs => rs = [] ∧ s.regs 0 = some c ∧ s.regs 1 = some t
  | 1, s, rs => rs = [e] ∧ s.regs 1 = some t ∧ s.regs 2 = some c
  | 2, s, rs => rs = [e, e] ∧ s.regs 2 = some c ∧ s.regs 3 = some t
  | 3, s, rs => rs = [e, e, e] ∧ s.regs 4 = some (AluOp.apply (.or 32) [t, c])
  | 4, s, rs => rs = [e, e, e, e] ∧ s.regs 5 = some (if c = 0 ∧ t = 0 then 0 else 1)
  | 5, _, rs => c = 0 ∧ t = 0 ∧ rs = [e, e, e, e, e]
  | 6, s, rs => c = 0 ∧ t = 0 ∧ ∃ u n0, Loaded 4 u n0 ∧ s.regs 6 = some n0 ∧ rs = [e, e, e, e, e, ld0 u]
  | 7, s, rs => c = 0 ∧ t = 0 ∧ ∃ u w n0 n1, Loaded 4 u n0 ∧ Loaded 8 w n1 ∧ s.regs 6 = some n0 ∧
      s.regs 7 = some n1 ∧ rs = [e, e, e, e, e, ld0 u, ld1 w]
  | 8, s, rs => c = 0 ∧ t = 0 ∧ ∃ u w n0 n1, Loaded 4 u n0 ∧ Loaded 8 w n1 ∧ s.regs 6 = some n0 ∧
      s.regs 8 = some n1 ∧ rs = [e, e, e, e, e, ld0 u, ld1 w, e]
  | 9, s, rs => c = 0 ∧ t = 0 ∧ ∃ u w n0 n1, Loaded 4 u n0 ∧ Loaded 8 w n1 ∧ s.regs 9 = some (inc n0) ∧
      s.regs 8 = some n1 ∧ rs = [e, e, e, e, e, ld0 u, ld1 w, e, e]
  | 10, _, rs => (c = 0 ∧ t = 0 ∧ ∃ u w n0 n1 ls, Loaded 4 u n0 ∧ Loaded 8 w n1 ∧
      env.bytes (.sp .global) 4 4 (n1 % 2 ^ 64) = some ls ∧ rs = [e, e, e, e, e, ld0 u, ld1 w, e, e, stw ls (inc n0)]) ∨
      (¬(c = 0 ∧ t = 0) ∧ rs = [e, e, e, e, e])
  | 12, _, rs => (c = 0 ∧ t = 0 ∧ ∃ u w n0 n1 ls, Loaded 4 u n0 ∧ Loaded 8 w n1 ∧
      env.bytes (.sp .global) 4 4 (n1 % 2 ^ 64) = some ls ∧ rs = recs0 u w n0 ls) ∨ (¬(c = 0 ∧ t = 0) ∧ rs = recs1)
  | _, _, _ => False

def μ (s : TState Reg) : Nat := 12 - s.pc


section Thread

variable {env : Env Reg Loc} {d : KDecoded} {vals : PTX.SReg → Nat} (hk : KEnv env d vals)
  (hD : d.Is body [.ctaid .x, .tid .x] params)
include hk hD

/-- **The annotation holds of every run**, each step lowering the lines left. -/
theorem annot (hc : vals (.ctaid .x) < 2 ^ 32) (ht : vals (.tid .x) < 2 ^ 32) : Annot env (KAnn 12 (ann env (vals (.ctaid .x)) (vals (.tid .x)))) μ := by
  have hcode := hk.code_is hD
  have hp0 := bytes_p0 hk hD
  have hp1 := bytes_p1 hk hD
  refine ⟨⟨rfl, by simp [Env.start, hk.entry], by simp [Env.start, hk.entry, ann, hk.initial_is hD]⟩, ?_⟩
  rintro s rs r s' ⟨hf, hle, hA⟩ hv
  obtain ⟨k, hpc⟩ : ∃ k, s.pc = k := ⟨_, rfl⟩
  rw [hpc] at hA hle
  interval_cases k
  all_goals try (simp [ann] at hA; done)
  all_goals kstep hcode hpc hv [KAnn, ann, μ, TState.adv, TState.set, TState.num, TState.val, e, ld0, ld1, stw, flag,
    recs0, recs1, body, inc]

/-- **Progress**: at every annotated state not exited a step is valid, its loads reading what `f` picks, the store's
where its address names bytes. -/
theorem progress (f : List Loc → Val) {s : TState Reg} {rs : List (StepOut Loc)}
    (hA : KAnn 12 (ann env (vals (.ctaid .x)) (vals (.tid .x))) s rs)
    (hx : ¬Exited env s) (hst : s.pc = 9 → (env.bytes (.sp .global) 4 4 (s.num env (.disp 8 64 0))).isSome) :
    ∃ r s', Valid env s r s' ∧ ReadsBy f r := by
  have hcode := hk.code_is hD
  have hp0 := bytes_p0 hk hD
  have hp1 := bytes_p1 hk hD
  obtain ⟨hf, hle, hA⟩ := hA
  obtain ⟨k, hpc⟩ : ∃ k, s.pc = k := ⟨_, rfl⟩
  rw [hpc] at hA hle
  interval_cases k
  all_goals try (simp [ann] at hA; done)
  all_goals kprog hcode hpc (ReadsBy f) [KAnn, ann, Exited, body]

end Thread

/-- **The kernel's threads** (`KThreads`): the annotation, and progress where the store's address names bytes. -/
theorem threads {d : KDecoded} (hD : d.Is body [.ctaid .x, .tid .x] params) :
    KThreads d 12 ann fun env s => s.pc = 9 → (env.bytes (.sp .global) 4 4 (s.num env (.disp 8 64 0))).isSome :=
  ⟨fun _ _ hk => by simp [hk.code_is hD, body], fun _ _ hk hc ht => (annot hk hD hc ht).inv,
    fun _ _ hk f _ _ hA hx hP => progress hk hD f hA hx hP⟩

/-- The records of a launch's thread are plain, and none but thread `(0, 0)` accesses memory. -/
theorem plain {ℓ : KLaunch} {d : KDecoded} {c t : Nat} {s : TState Reg} {rs : List (StepOut Loc)}
    (hA : KAnn 12 (ann (ℓ.env d c t) c t) s rs) :
    (∀ r ∈ rs, r.Plain) ∧ (¬(c = 0 ∧ t = 0) → ∀ r ∈ rs, r.own = [] ∨ r.own = [[.exit]]) := by
  obtain ⟨-, hle, hA⟩ := hA
  obtain ⟨k, hpc⟩ : ∃ k, s.pc = k := ⟨_, rfl⟩
  rw [hpc] at hA hle
  interval_cases k <;> simp only [ann] at hA
  all_goals try casesm* _ ∨ _, _ ∧ _, ∃ _, _
  all_goals subst_vars
  all_goals simp_all [StepOut.Plain, Ev.Plain, e, ld0, ld1, stw, ex, recs0, recs1, p0, p1]
  all_goals simpa using KLaunch.bytes_plain _ _ _ _ _ _ _ ‹_›

/-- The events of thread `(0, 0)`'s complete run, by position. -/
theorem pos0 (u w : Val) (n0 : Nat) (ls : List Loc) : positions (recs0 u w n0 ls) =
    [(5, 0, 0, .acc ⟨p0, .read .weak .ret u⟩), (6, 0, 0, .acc ⟨p1, .read .weak .ret w⟩),
     (9, 0, 0, .acc ⟨ls, .write .weak (inc n0 % 2 ^ (8 * 4))⟩), (10, 0, 0, .exit)] := rfl

/-! ## The launch -/

section Launch

variable {d : KDecoded} (hd : decodeKernelText text = .ok d) {G B v p : Nat} {allocs : List Alloc}
include hd

theorem th_annot (hG : G < 2 ^ 31) (hB : B ≤ 1024)
    (th : Fin (launch G B v p allocs).nctas × Fin (launch G B v p allocs).nthreads) :
    Annot ((launch G B v p allocs).env d th.1 th.2)
      (KAnn 12 (ann ((launch G B v p allocs).env d th.1 th.2) th.1 th.2)) μ :=
  KLaunch.line_th (Q := fun env c t => Annot env (KAnn 12 (ann env c t)) μ)
    (fun _ _ hk hc ht => annot hk (KDecoded.is_of decoded hd) hc ht) hG hB th

end Launch

/-- No write of the word writes `v` where the only non-initial write writes `v + 1`. -/
theorem no_v {Th E : Type} [DecidableEq Th] {X : Exec (ids Th Nat Nat Loc) E} {v a off : Nat} (hv : v < 2 ^ 32) {st : E}
    (hwv : X.wv st = .num (inc v % 2 ^ (8 * 4))) (honly : ∀ w, X.Writes w → ¬X.IsInit w → w = st) :
    ¬∃ w, X.Writes w ∧ X.fp w = word a off ∧ X.wv w = .num v := by
  rintro ⟨w, hw, hfp, hwv'⟩
  by_cases hi : X.IsInit w
  · obtain ⟨l, x, h⟩ := hi
    have := congrArg List.length hfp
    simp [Exec.fp, h, word] at this
  · rw [honly w hw hi, hwv] at hwv'
    simp [inc, AluOp.apply] at hwv'; omega

/-! ## The theorems -/

section Thm

variable {d : KDecoded} (hd : decodeKernelText text = .ok d) {G B v p : Nat} {allocs : List Alloc}
  (hℓ : (launch G B v p allocs).Admits d) {a off : Nat} {A' : Alloc} (hA : allocs[a]? = some A')
  (hp : p = A'.base + off) (ho : off + 4 ≤ A'.size) (hal : p % 4 = 0)
include hd hℓ hA hp ho hal

/-- **The twin fails `K1.guarded_store`'s property in every execution**, for every 1-D launch the contract admits whose second argument `p` points to a 4-byte-aligned word inside an allocation (`hA`, `hp`, `ho`, `hal`):
every admitted execution of every complete run is race-free, and no write of the word writes `v`. -/
theorem neg_store
    {runs : Fin (launch G B v p allocs).nctas × Fin (launch G B v p allocs).nthreads → List (StepOut Loc)}
    (hc : ((launch G B v p allocs).prog d).Complete runs) {E : Type}
    {X : Exec (ids (Fin (launch G B v p allocs).nctas × Fin (launch G B v p allocs).nthreads) Nat Nat Loc) E}
    (hx : ((launch G B v p allocs).prog d).Executes runs X) (hadm : X.Admitted) :
    ¬X.Race ∧ ¬∃ st, X.Writes st ∧ X.fp st = word a off ∧ X.wv st = .num v := by
  obtain ⟨hG0, hG, hB0, hB⟩ := KLaunch.line_shape hℓ
  have hD := KDecoded.is_of decoded hd
  obtain ⟨hv, hp64⟩ := args_lt hD hℓ hA hp ho hal
  have hs := (threads hD).solo hG hB plain hG0 hB0 hc.valid
  obtain ⟨s, g, hxs⟩ := hc.run (hc.not_cancels (hD.noCancel (by simp [body]))) (KLaunch.th0 hG0 hB0)
  rcases (threads hD).th_exited hG hB _ g hxs with ⟨-, -, u, w, n0, n1, ls, hn0, hn1, hls, hr⟩ | ⟨h, -⟩
  swap; · exact absurd ⟨rfl, rfl⟩ h
  obtain ⟨x0, rfl, hx0⟩ := Solo.read hx hs hadm (i := 5) (fp := p0) (u := u) (by rw [hr, pos0]; simp +contextual)
    (by rw [hr, pos0]; simp +contextual) v (init_p0 hD)
  obtain ⟨x1, rfl, hx1⟩ := Solo.read hx hs hadm (i := 6) (fp := p1) (u := w) (by rw [hr, pos0]; simp +contextual)
    (by rw [hr, pos0]; simp +contextual) p (init_p1 hD)
  have hn0' : n0 = v := by simp [Loaded, p0] at hn0 hx0 hv ⊢; omega
  have hn1' : n1 = p := by simp [Loaded, p1] at hn1 hx1 hp64 ⊢; omega
  subst hn0'
  rw [hn1', Nat.mod_eq_of_lt hp64, bytes_word hD hℓ hA hp ho hal] at hls
  cases hls
  obtain ⟨st, -, -, -, -, hwv, -, honly⟩ := Solo.write_only hx hs hadm (i := 9) (fp := word a off)
    (n := inc n0 % 2 ^ (8 * 4)) (by rw [hr, pos0]; simp +contextual) (by rw [hr, pos0]; simp +contextual)
  exact ⟨Solo.not_race hx hs, no_v hv hwv honly⟩

#print axioms neg_store

/-- **The twin is refuted**: for every 1-D launch the contract admits whose second argument `p` points to a 4-byte-aligned word inside an allocation (`hA`, `hp`, `ho`, `hal`), a complete run of every thread, meeting no warp
instance, has an admitted execution (`Real.X`) in which no write of the word writes `v`. -/
theorem refuted : ∃ runs, ((launch G B v p allocs).prog d).Complete runs ∧ ((launch G B v p allocs).prog d).Met runs ∧
    ∃ (E : Type) (X : Exec (ids (Fin (launch G B v p allocs).nctas × Fin (launch G B v p allocs).nthreads) Nat Nat Loc) E),
      ((launch G B v p allocs).prog d).Executes runs X ∧ X.Admitted ∧
      ¬∃ st, X.Writes st ∧ X.fp st = word a off ∧ X.wv st = .num v := by
  obtain ⟨hG0, hG, hB0, hB⟩ := KLaunch.line_shape hℓ
  have hD := KDecoded.is_of decoded hd
  obtain ⟨hv, hp64⟩ := args_lt hD hℓ hA hp ho hal
  have hf0 : (launch G B v p allocs).inits d p0 = .num v := KLaunch.inits_eq (init_p0 hD) (by simpa [p0] using hv)
  have hf1 : (launch G B v p allocs).inits d p1 = .num p := KLaunch.inits_eq (init_p1 hD) (by simpa [p1] using hp64)
  obtain ⟨runs, hc, hq⟩ := KLaunch.choose_runs (ℓ := launch G B v p allocs) (Q := ReadsBy ((launch G B v p allocs).inits d)) fun th => by
    obtain ⟨rs, s, g, hxs, -, hq⟩ := (th_annot hd hG hB th).exists_complete (ReadsBy ((launch G B v p allocs).inits d))
      fun s rs hAs hq hxs => (threads hD).th_progress hG hB th _ hAs hxs fun hpc => by
        obtain ⟨-, -, hA'⟩ := hAs
        rw [hpc] at hA'; simp only [ann] at hA'
        obtain ⟨-, -, u, w, n0, n1, -, hn1, -, h8, rfl⟩ := hA'
        obtain rfl : w = .num p := (hq (ld1 w) (by simp) p1 w rfl).trans hf1
        have : n1 = p := by simp [Loaded] at hn1 hp64 ⊢; omega
        rw [num_disp h8, this, Nat.mod_eq_of_lt hp64]; simp [bytes_word hD hℓ hA hp ho hal]
    exact ⟨rs, s, g, hxs, hq⟩
  have hs := (threads hD).solo hG hB plain hG0 hB0 hc.valid
  obtain ⟨s, g, hxs⟩ := hc.run (hc.not_cancels (hD.noCancel (by simp [body]))) (KLaunch.th0 hG0 hB0)
  rcases (threads hD).th_exited hG hB _ g hxs with ⟨-, -, u, w, n0, n1, ls, hn0, hn1, hls, hr⟩ | ⟨h, -⟩
  swap; · exact absurd ⟨rfl, rfl⟩ h
  have hmem : ∀ r ∈ recs0 u w n0 ls, ReadsBy ((launch G B v p allocs).inits d) r := hr ▸ hq _
  obtain rfl : u = .num v := (hmem (ld0 u) (by simp [recs0]) p0 u rfl).trans hf0
  obtain rfl : w = .num p := (hmem (ld1 w) (by simp [recs0]) p1 w rfl).trans hf1
  have hn0' : n0 = v := by simp [Loaded] at hn0 hv ⊢; omega
  have hn1' : n1 = p := by simp [Loaded] at hn1 hp64 ⊢; omega
  subst hn0'
  rw [hn1', Nat.mod_eq_of_lt hp64, bytes_word hD hℓ hA hp ho hal] at hls
  cases hls
  have hadm := Real.solo_admitted hs fun i fp u hm => by
    rw [hr, pos0] at hm; simp at hm
    rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ⟨by rw [hr, pos0]; simp +contextual, by simp [p0],
        (List.nodup_range).map fun _ _ h => by cases h; rfl, KLaunch.init_num (init_p0 hD), hf0.symm⟩
    · exact ⟨by rw [hr, pos0]; simp +contextual, by simp [p1],
        (List.nodup_range).map fun _ _ h => by cases h; rfl, KLaunch.init_num (init_p1 hD), hf1.symm⟩
  have hx := Real.executes (P := (launch G B n0 p allocs).prog d) fun t r hr => StepOut.Closed.of_nil (hs.plain t r hr).1
  obtain ⟨st, -, -, -, -, hwv, -, honly⟩ := Solo.write_only hx hs hadm (i := 9) (fp := word a off)
    (n := inc n0 % 2 ^ (8 * 4)) (by rw [hr, pos0]; simp +contextual) (by rw [hr, pos0]; simp +contextual)
  exact ⟨runs, hc, KLaunch.met_plain hs.plain, _, _, hx, hadm, no_v hv hwv honly⟩

#print axioms refuted

end Thm

end Lachesis.K1Neg
