import Proofs.Small.MmaHandoff.Facts
import Proofs.Kit.Finish

/-!
# The Blackwell multiply's hand-off: every line has a step

`Kernel.lean` gives each line of the kernel an invariant that every step keeps (`annot`); this module gives the
converse at every line: a thread not faulted whose loads so far decide no step away (`Steps`) has a step from every
annotated state it has not exited, one whose record reads what the hand-off gives (`progress`).

**What decides a step** (`Steps`, `fault_last`): a step chooses every value it reads, so whether one exists depends on
the thread's state alone. Earlier reads reach that state through the registers the loads of `taddr` (the `tcgen05.ld`'s
cells, the free's columns, the multiply's check, all at the address loaded) and of the output pointer (the output
store's bytes) fill; and a fault, after which no step is valid, comes only from a failed meeting, the run's last record,
whose instance holds an offer of another line or operand (`fault_last`). `Picks` implies both (`Picks.steps`,
`Picks.no_fault`).

**What the hand-off gives** (`Picks`): the loads `pick` (a parameter its argument's bytes, `taddr` the grant's address
`32·b`); no failed meeting; at a rendezvous its lane's count, then every participant's, at its line's instance
(`insOf`), at the allocation one more; at a barrier the CTA's word as the round order gives it (`Finish.pre`, `rndAt`);
the grant the allocator's and the cells' launch states (`aInit`, unheld), the free the grant's (`aHeld`); the
`tcgen05.ld` its lane's word of D (`cellW`), the free of the cells D's words (`pack`); the wait loop `full` complete
(`mDone`), the commit `full` initialized (`mInit`); the multiply the block's bytes (`opsV`, `tileV`) and D's words.
-/

namespace Lachesis.MmaHandoff

open Lachesis Lachesis.Front Lachesis.Exec

set_option linter.unusedSectionVars false

/-! ## What the hand-off gives -/

/-- A meeting's instance at line `c` offering `x`: every lane of warp `w` the CTA's `T` threads hold
(`KLaunch.lineIns` at `x = 0`). -/
def insOf (c x T w : Nat) : Offers := fun q => if 32 * w + q.val < T then some { site := c, arg := x } else none

theorem insOf_all (c x T w : Nat) : (insOf c x T w).all (·.site == c) = true := by
  simp only [Offers.all, List.all_eq_true]
  intro q _
  simp only [insOf]; split <;> simp

theorem insOf_args (c x T w : Nat) : (insOf c x T w).all (·.arg == x) = true := by
  simp only [Offers.all, List.all_eq_true]
  intro q _
  simp only [insOf]; split <;> simp

/-- The block's byte `j` holds byte `j mod 4` of the fill word (its lane `j / 4`'s store). -/
def tileV (fill : Nat) : Loc → Val
  | .byte _ _ j => .num (fill / 256 ^ (j % 4) % 256)
  | _ => .num 0

/-- What a load of the bytes `fp` reads: `taddr` the grant's address `32·b`, a parameter its argument's bytes. -/
def pick (ℓ : KLaunch) (d : KDecoded) (b : Nat) (fp : List Loc) : Val := if fp = ta4 then .num (32 * b) else ℓ.inits d fp

/-- The multiply's operand values: each operand's bytes as the block holds them. -/
def opsV (fill : Nat) (rd : List (List Loc × AsyncOperand)) : List Val :=
  rd.map fun p => .num (bytesNum (p.1.map (tileV fill)))

/-- The word D holds at the cell `l`: its word there (`ds` D's cells, `ws` its words, in order), 0 off D. -/
def cellW (ds : List Loc) (ws : List Nat) (l : Loc) : Nat := ((ds.zip ws).lookup l).getD 0

/-- Words packed 32 bits a cell, as an MMA's write of D packs them. -/
def pack (ws : List Nat) : Nat := ws.foldr (fun w acc => w + 2 ^ 32 * acc) 0

/-- `full`'s states: its initialization's (one arrival pending) and the commit's arrive-on's (phase 0 complete). -/
def mInit : Val := .mbar (MbState.fresh 1)

def mDone : Val := ((Upd.mb 1 0).eval mInit).getD mInit

/-- The allocator's states: at launch, and after its grant of unit `b`. -/
def aInit : Val := .tmem TmemState.init

def aHeld (b : Nat) : Val := ((Upd.alloc b 1).eval aInit).getD aInit

/-- The barrier's round at line `c`: the first `bar.sync 0` (line 14) round 0, the second (lines 27 and 42) round 1. -/
def rndAt (c : Nat) : Nat := if c = 13 then 0 else 1

/-- **What thread `t`'s record `r` reads in the hand-off**, in the launch `ℓ` filled with `fill`, the grant taking unit
`b`, D's cells `ds` holding the words `ws`: its loads `pick`; no failed meeting; at each rendezvous its lane's count,
then every participant's (at the allocation one more), at its line's instance; at a barrier the CTA's word as the
round order gives it; the grant the allocator's and the cells' launch states, the free the grant's state and D's words;
the `tcgen05.ld` its cell's word of D; the wait loop `full` complete, the commit `full` initialized; its unit's operand reads the block's
bytes, its write D's words `ws` at D's cells `ds`. -/
def Picks (ℓ : KLaunch) (d : KDecoded) (fill b : Nat) (ds : List Loc) (ws : List Nat) (env : Env Reg Loc) (t : Nat)
    (r : StepOut Loc) : Prop :=
  ReadsBy (pick ℓ d b) r ∧
  (∀ m c x i, r ≠ met1 env m c x i) ∧ (∀ a i ls x m, r ≠ tldBad env a i ls x m) ∧
  (∀ m c i u0 w0 u w, r = barRec env m c i u0 w0 u w → r = barRec env m c (insOf c 0 ℓ.nthreads (t / 32))
    (.arrived (t % 32)) (.arrived env.peers) (.bar (Finish.pre ℓ d 0 (rndAt c) t)) (.bar ⟨List.replicate (rndAt c + 1) 0, 0, (0, none), 0⟩)) ∧
  (∀ i u0 w0 b' v u cs w w', r = alloc env t i u0 w0 b' v u cs w w' → r = alloc env t (insOf 3 (Nat.pair 32 1160) ℓ.nthreads (t / 32))
    (.arrived (t % 32)) (.arrived env.peers) b aInit .unheld cs (.arrived env.peers) (.arrived (env.peers + 1))) ∧
  (∀ a i u0 w0 ls x m, r = tld env a i u0 w0 ls x m → r = tld env a (insOf 18 a ℓ.nthreads (t / 32))
    (.arrived (t % 32)) (.arrived env.peers) ls (.num ((ls.head?.map (cellW ds ws)).getD 0)) m) ∧
  (∀ i u0 w0, r = twt env i u0 w0 → r = twt env (insOf 19 0 ℓ.nthreads (t / 32)) (.arrived (t % 32))
    (.arrived env.peers)) ∧
  (∀ i u0 w0 a cs v u, r = dealloc env t i u0 w0 a cs v u → r = dealloc env t (insOf 28 (Nat.pair 32 a) ℓ.nthreads (t / 32))
    (.arrived (t % 32)) (.arrived env.peers) a cs (aHeld b) (.num (pack (cs.map (cellW ds ws))))) ∧
  (∀ v w, r = wt v w → v = mDone ∧ w = mDone) ∧
  (∀ u ∈ r.unit, ∀ fp v, (⟨fp, .read .weak (.feed .src) v⟩ : Access Loc Nat .unit) ∈ u →
    v = .num (bytesNum (fp.map (tileV fill)))) ∧
  (∀ u ∈ r.unit, ∀ fp n, (⟨fp, .write .weak n⟩ : Access Loc Nat .unit) ∈ u → fp = ds ∧ n = pack ws) ∧
  (∀ w, r = commit w → w = mInit)

/-- **What a read decides of the thread's later steps**, of its record `r`, the grant taking unit `b`: a load of `taddr`
or of the output pointer gives its register what `pick` gives. -/
def Steps (ℓ : KLaunch) (d : KDecoded) (b : Nat) (r : StepOut Loc) : Prop :=
  ∀ fp v n, fp ∈ [ta4, p8] → r = ld fp v → Loaded fp.length v n → Loaded fp.length (pick ℓ d b fp) n

theorem Picks.steps {ℓ : KLaunch} {d : KDecoded} {fill b : Nat} {ds : List Loc} {ws : List Nat} {env : Env Reg Loc}
    {t : Nat} {r : StepOut Loc} (h : Picks ℓ d fill b ds ws env t r) : Steps ℓ d b r :=
  fun fp v n _ hr hL => by rw [← h.1 fp v hr]; exact hL

/-- **A faulted thread's last record is its failed meeting** (`met1`, a failed `bar.sync 0`'s `badRec` among them, or
`tldBad`): offering line `c` and operand `x`, its instance holds an offer of another line or operand. -/
theorem fault_last {env : Env Reg Loc} {t : Nat} {s : TState Reg} {rs : List (StepOut Loc)} (hA : A env t s rs)
    (hf : s.fault = true) : ∃ rs0 m c x i, (i.all (·.site == c) && i.all (·.arg == x)) = false ∧
      (rs = rs0 ++ [met1 env m c x i] ∨ c = 18 ∧ ∃ ls y n, rs = rs0 ++ [tldBad env x i ls y n]) := by
  obtain ⟨hle, hA⟩ := hA
  obtain ⟨k, hpc⟩ : ∃ k, s.pc = k := ⟨_, rfl⟩
  rw [hpc] at hA hle
  by_cases hsp : k ∈ [3, 13, 18, 19, 26, 28, 41]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hsp
    rcases hsp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [ann] at hA
    · obtain ⟨-, -, -, -, ⟨hf', -⟩ | ⟨-, i, hc, rfl⟩⟩ := hA
      · simp [hf] at hf'
      · exact ⟨[e, e, e], 0, 3, Nat.pair 32 1160, i, by simpa [ArgOk] using hc, .inl rfl⟩
    · obtain ⟨-, -, -, ⟨hf', -⟩ | ⟨-, rs0, i, -, hc, rfl⟩⟩ := hA
      · simp [hf] at hf'
      · exact ⟨rs0, _, 13, 0, i, hc, .inl rfl⟩
    · obtain ⟨-, -, -, a, rs0, v, w, -, -, ⟨hf', -⟩ | ⟨-, i, ls, x, m, hc, -, -, rfl⟩⟩ := hA
      · simp [hf] at hf'
      · exact ⟨rs0 ++ [e, wt v w, fn .tcAfter], 0, 18, a % 2 ^ 32, i, by simpa [ArgOk] using hc, .inr ⟨rfl, ls, x, m, by simp⟩⟩
    · obtain ⟨-, -, -, a, m, -, -, ⟨hf', -⟩ | ⟨-, rs0, i, -, hc, rfl⟩⟩ := hA
      · simp [hf] at hf'
      · exact ⟨rs0, 3, 19, 0, i, by simp [hc], .inl rfl⟩
    · obtain ⟨-, -, a, -, ⟨hf', -⟩ | ⟨-, rs0, i, -, hc, rfl⟩⟩ := hA
      · simp [hf] at hf'
      · exact ⟨rs0, _, 26, 0, i, hc, .inl rfl⟩
    · obtain ⟨-, -, a, rs0, i, u0, w0, u, w, -, -, ⟨hf', -⟩ | ⟨-, i', hc, rfl⟩⟩ := hA
      · simp [hf] at hf'
      · exact ⟨rs0 ++ [barRec env 4 26 i u0 w0 u w, fn .tcAfter], 5, 28, Nat.pair 32 a, i', by simpa [ArgOk] using hc,
          .inl (by simp)⟩
    · obtain ⟨-, -, ⟨hf', -⟩ | ⟨-, rs0, i, -, hc, rfl⟩⟩ := hA
      · simp [hf] at hf'
      · exact ⟨rs0, _, 41, 0, i, hc, .inl rfl⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hsp
    interval_cases k
    all_goals try (simp at hsp; done)
    all_goals simp only [ann] at hA
    all_goals exact absurd hA.1 (by simp [hf])

/-- A thread whose records keep `Picks` is not faulted: it has no failed meeting (`fault_last`). -/
theorem Picks.no_fault {ℓ : KLaunch} {d : KDecoded} {fill b : Nat} {ds : List Loc} {ws : List Nat}
    {env : Env Reg Loc} {t : Nat} {s : TState Reg} {rs : List (StepOut Loc)} (hA : A env t s rs)
    (hq : ∀ r ∈ rs, Picks ℓ d fill b ds ws env t r) : s.fault = false := by
  cases hf : s.fault
  · rfl
  · obtain ⟨rs0, m, c, x, i, -, rfl | ⟨-, ls, y, n, rfl⟩⟩ := fault_last hA hf
    · exact absurd rfl ((hq _ (by simp)).2.1 m c x i)
    · exact absurd rfl ((hq _ (by simp)).2.2.1 x i ls y n)

/-- The address a thread loads from `taddr`, where its load decides no step away: the grant's `32·b`. -/
theorem B15_addr {ℓ : KLaunch} {d : KDecoded} {b : Nat} {env : Env Reg Loc} {t a : Nat} {rs : List (StepOut Loc)}
    (hb : b < 16) (hB : B15 env t a rs) (hq : ∀ r ∈ rs, Steps ℓ d b r) : a = 32 * b := by
  obtain ⟨rs0, i, u0, w0, u, w, va, -, hL, rfl⟩ := hB
  have h := (hq (ld ta4 va) (by simp)) ta4 va a (by simp) rfl hL
  rw [show ta4.length = 4 from rfl] at h
  simp only [pick, ↓reduceIte, Loaded] at h
  norm_num at h
  omega

section PlainPicks

variable {ℓ : KLaunch} {d : KDecoded} {fill b : Nat} {ds : List Loc} {ws : List Nat} {env : Env Reg Loc} {t : Nat}

/-- A record holding no rendezvous, barrier, `tcgen05` operation, wait loop, multiply or commit keeps `Picks` where its
load, if any, reads `pick`. -/
theorem picks_plain {r : StepOut Loc} (hr : ReadsBy (pick ℓ d b) r) (h2 : ∀ m c x i, r ≠ met1 env m c x i)
    (h3 : ∀ a i ls x m, r ≠ tldBad env a i ls x m)
    (h4 : ∀ m c i u0 w0 u w, r ≠ barRec env m c i u0 w0 u w) (h5 : ∀ i u0 w0 b' v u cs w w', r ≠ alloc env t i u0 w0 b' v u cs w w')
    (h6 : ∀ a i u0 w0 ls x m, r ≠ tld env a i u0 w0 ls x m) (h7 : ∀ i u0 w0, r ≠ twt env i u0 w0)
    (h8 : ∀ i u0 w0 a cs v u, r ≠ dealloc env t i u0 w0 a cs v u) (h9 : ∀ v w, r ≠ wt v w)
    (hu : r.unit = []) (h11 : ∀ w, r ≠ commit w) :
    Picks ℓ d fill b ds ws env t r :=
  ⟨hr, h2, h3, fun _ _ _ _ _ _ _ h => absurd h (h4 _ _ _ _ _ _ _), fun _ _ _ _ _ _ _ _ _ h => absurd h (h5 _ _ _ _ _ _ _ _ _),
    fun _ _ _ _ _ _ _ h => absurd h (h6 _ _ _ _ _ _ _), fun _ _ _ h => absurd h (h7 _ _ _),
    fun _ _ _ _ _ _ _ h => absurd h (h8 _ _ _ _ _ _ _), fun _ _ h => absurd h (h9 _ _),
    fun u h => by simp [hu] at h, fun u h => by simp [hu] at h, fun _ h => absurd h (h11 _)⟩

theorem picks_e : Picks ℓ d fill b ds ws env t ⟨[], []⟩ := by
  apply picks_plain <;> intros <;> simp [ReadsBy, met1, tldBad, barRec, alloc, sync, tld, twt, dealloc, wt,
    commit]

theorem picks_fn (f : Fence) : Picks ℓ d fill b ds ws env t ⟨[[.fence f]], []⟩ := by
  apply picks_plain <;> intros <;> simp [ReadsBy, met1, tldBad, barRec, alloc, sync, tld, twt, dealloc, wt,
    commit]

theorem picks_st (fp : List Loc) (n : Nat) : Picks ℓ d fill b ds ws env t ⟨[[.acc ⟨fp, .write .weak n⟩]], []⟩ := by
  apply picks_plain <;> intros <;> simp [ReadsBy, met1, tldBad, barRec, alloc, sync, tld, twt, dealloc, wt,
    commit]

theorem picks_ini (l : List Loc) (c : MbCount) : Picks ℓ d fill b ds ws env t ⟨[[.acc ⟨l, .fresh c⟩]], []⟩ := by
  apply picks_plain <;> intros <;> simp [ReadsBy, met1, tldBad, barRec, alloc, sync, tld, twt, dealloc, wt,
    commit]

theorem picks_ex : Picks ℓ d fill b ds ws env t ⟨[[.exit]], []⟩ := by
  apply picks_plain <;> intros <;> simp [ReadsBy, met1, tldBad, barRec, alloc, sync, tld, twt, dealloc, wt,
    commit]

/-- A load keeps `Picks` exactly where it reads `pick`. -/
theorem picks_ld (fp : List Loc) (v : Val) :
    Picks ℓ d fill b ds ws env t ⟨[[.acc ⟨fp, .read .weak .ret v⟩]], []⟩ ↔ v = pick ℓ d b fp := by
  constructor
  · intro h; exact h.1 fp v rfl
  · rintro rfl
    apply picks_plain (r := ld fp (pick ℓ d b fp)) <;> intros <;> simp_all [ReadsBy, ld, met1, tldBad, barRec, alloc, sync, tld, twt, dealloc,
      wt, commit]

/-- The wait loop keeps `Picks` exactly where its test and wait read `full` complete. -/
theorem picks_wt (v w : Val) : Picks ℓ d fill b ds ws env t
    ⟨[[.acc ⟨full8, .read (.strong .relaxed .cta) (.test (.parity false)) v⟩],
      [.acc ⟨full8, .read (.strong .acquire .cta) (.wait (.parity false)) w⟩]], []⟩ ↔ v = mDone ∧ w = mDone := by
  constructor
  · intro h; exact h.2.2.2.2.2.2.2.2.1 v w rfl
  · rintro ⟨rfl, rfl⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun v' w' h => ?_, ?_, ?_, ?_⟩
    on_goal 9 => simp [wt] at h; exact ⟨h.1.symm, h.2.symm⟩
    all_goals intros; simp_all [ReadsBy, met1, tldBad, barRec, alloc, sync, tld, twt, dealloc, commit]

/-- The barrier's record at the choices `Picks` names keeps it. -/
theorem picks_bar (m c : Nat) : Picks ℓ d fill b ds ws env t (barRec env m c (insOf c 0 ℓ.nthreads (t / 32))
    (.arrived (t % 32)) (.arrived env.peers) (.bar (Finish.pre ℓ d 0 (rndAt c) t)) (.bar ⟨List.replicate (rndAt c + 1) 0, 0, (0, none), 0⟩)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;>
    simp_all [ReadsBy, barRec, met1, tldBad, alloc, sync, tld, twt, dealloc, wt, commit,
      show ∀ a : Nat, (0 = Nat.pair 32 a) ↔ False from fun a => iff_false_intro (by have := Nat.left_le_pair 32 a; omega)]

/-- The allocation's record at the choices `Picks` names keeps it. -/
theorem picks_alloc (cs : List Loc) : Picks ℓ d fill b ds ws env t (alloc env t (insOf 3 (Nat.pair 32 1160) ℓ.nthreads (t / 32))
    (.arrived (t % 32)) (.arrived env.peers) b aInit .unheld cs (.arrived env.peers) (.arrived (env.peers + 1))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> by_cases ht0 : t = 0 <;>
    simp_all [ReadsBy, barRec, met1, tldBad, alloc, grant, sync, tld, twt, dealloc, wt, commit]

/-- The `tcgen05.ld`'s record, of one cell `l` read as D's word there, keeps `Picks`. -/
theorem picks_tld (a : Nat) (l : Loc) (m : Nat) : Picks ℓ d fill b ds ws env t (tld env a
    (insOf 18 a ℓ.nthreads (t / 32)) (.arrived (t % 32)) (.arrived env.peers) [l] (.num (cellW ds ws l)) m) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, fun a' i u0 w0 ls x m' h => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  on_goal 6 =>
    cases ls with
    | nil => simp [tld, tldU] at h
    | cons l' ls => simp_all [tld, tldU, sync]
  all_goals intros; simp_all [ReadsBy, barRec, met1, tldBad, alloc, sync, tld, tldU, twt, dealloc, wt, commit]

/-- The completion wait's record at the choices `Picks` names keeps it. -/
theorem picks_twt : Picks ℓ d fill b ds ws env t (twt env (insOf 19 0 ℓ.nthreads (t / 32)) (.arrived (t % 32))
    (.arrived env.peers)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;>
    simp_all [ReadsBy, barRec, met1, tldBad, alloc, sync, tld, twt, dealloc, wt, commit]

/-- The free's record at the choices `Picks` names keeps it. -/
theorem picks_dealloc (a : Nat) (cs : List Loc) : Picks ℓ d fill b ds ws env t (dealloc env t
    (insOf 28 (Nat.pair 32 a) ℓ.nthreads (t / 32)) (.arrived (t % 32)) (.arrived env.peers) a cs (aHeld b)
    (.num (pack (cs.map (cellW ds ws))))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> by_cases ht0 : t = 0 <;>
    simp_all [ReadsBy, barRec, met1, tldBad, alloc, sync, tld, twt, dealloc, wt, commit]

/-- The commit's record, reading `full` initialized, keeps `Picks`. -/
theorem picks_commit : Picks ℓ d fill b ds ws env t (commit mInit) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;>
    simp_all [ReadsBy, barRec, met1, tldBad, alloc, sync, tld, twt, dealloc, wt, commit, Access.signal]

/-- The multiply's record, its operands read as the block holds them and D's words `ws` written at D's cells, keeps
`Picks`. -/
theorem picks_mma (x : Nat) (mn : Nat × Nat) (rd : List (List Loc × AsyncOperand)) :
    Picks ℓ d fill b ds ws env t ⟨[[.issue (.mma x mn)]], [(rd.zip (opsV fill rd)).map (fun ((fp, op), v) => ⟨fp, .read .weak (.feed op) v⟩) ++
      if ds.isEmpty then [] else [⟨ds, .write .weak (ws.foldr (fun w acc => w + 2 ^ 32 * acc) 0)⟩]]⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun u hu fp v hx => ?_, fun u hu fp n hx => ?_, ?_⟩
  on_goal 10 =>
    simp only [List.mem_singleton] at hu
    subst hu
    rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨⟨⟨fp', op⟩, v'⟩, hm, he⟩ := List.mem_map.1 hx
      simp only [Access.mk.injEq, Op.read.injEq, Use.feed.injEq] at he
      obtain ⟨rfl, -, -, rfl⟩ := he
      exact mem_zip_map (g := fun (p : List Loc × AsyncOperand) => Val.num (bytesNum (p.1.map (tileV fill)))) hm
    · split at hx <;> simp at hx
  on_goal 10 =>
    simp only [List.mem_singleton] at hu
    subst hu
    rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨⟨⟨fp', op⟩, v'⟩, -, he⟩ := List.mem_map.1 hx
      simp at he
    · split at hx
      · simp at hx
      · simp only [List.mem_singleton, Access.mk.injEq, Op.write.injEq] at hx
        exact ⟨hx.1, by simp only [pack]; simp_all⟩
  all_goals intros; simp_all [ReadsBy, barRec, met1, tldBad, alloc, sync, tld, twt, dealloc, wt, commit]
end PlainPicks

section Thread

variable {env : Env Reg Loc} {d : KDecoded} {vals : PTX.SReg → Nat} (hk : KEnv env d vals)
  (hD : d.Is body [.tid .x] params) (hw : env.window = 0) (hlead : vals (.tid .x) < 32 → env.leads = decide (vals (.tid .x) = 0))
  (hta : env.bytes (.sp .shared) 4 4 1160 = some ta4) (hfull : env.bytes (.sp .shared) 8 8 1152 = some full8)
  (hfullc : env.bytes .cluster 8 8 1152 = some full8)
  (htile : vals (.tid .x) < 32 → env.bytes (.sp .shared) 4 4 (1024 + 4 * vals (.tid .x)) = some (tile4 (vals (.tid .x))))
  (halloc : env.alloc = some (.alloc 0))
include hk hD hw hlead hta hfull hfullc htile halloc

/-! ### The lines that meet, the multiply, the commit and the output store -/

/-- At a `bar.sync 0` line, unfaulted: the barrier's step, at the choices `Picks` names. -/
theorem prog_bar (ℓ : KLaunch) {fill b : Nat} {ds : List Loc} {ws : List Nat} {s : TState Reg} {c : Nat}
    (hc : body[c]? = some (none, .bar (.imm 0) (.imm 0) .sync)) (hpc : s.pc = c)
    (hf : s.fault = false) : ∃ r s', Valid env s r s' ∧ Picks ℓ d fill b ds ws env (vals (.tid .x)) r := by
  have hcode := hk.code_is hD
  have hc' : env.code[s.pc]? = some (none, .bar (.imm 0) (.imm 0) .sync) := by
    rwa [hcode, hpc]
  exact ⟨_, _, bar_valid hc' hf hpc rfl (insOf_all c 0 ℓ.nthreads (vals (.tid .x) / 32)) (insOf_args c 0 _ _) _ _ _ _,
    picks_bar _ _⟩

set_option maxHeartbeats 1000000 in
/-- Line 4, the allocation: the grant of unit `b` from the allocator's launch state. -/
theorem prog3 (ℓ : KLaunch) {fill b : Nat} {ds : List Loc} {ws : List Nat} (hb : b < 16)
    (hspan : vals (.tid .x) = 0 → (env.span (32 * b) 128 32).isSome) {s : TState Reg} {rs : List (StepOut Loc)}
    (hpc : s.pc = 3) (hA : ann env (vals (.tid .x)) 3 s rs) (hf : s.fault = false) :
    ∃ r s', Valid env s r s' ∧ Picks ℓ d fill b ds ws env (vals (.tid .x)) r := by
  have hcode := hk.code_is hD
  simp only [ann] at hA
  obtain ⟨h32, hm, -, -, -⟩ := hA
  have hc : env.code[s.pc]? = some (none, .alloc (.shared 1160) (.imm 32)) := by simp [hcode, hpc, body]
  have hok : (MeetOk s (insOf 3 (Nat.pair 32 1160) ℓ.nthreads (vals (.tid .x) / 32)) &&
      ArgOk (Nat.pair 32 1160) (insOf 3 (Nat.pair 32 1160) ℓ.nthreads (vals (.tid .x) / 32))) = true := by
    simp [MeetOk, ArgOk, hpc, insOf_all, insOf_args]
  have hfit : aInit.fits b 1 = true := by
    simp only [aInit, Val.fits]; interval_cases b <;> decide
  obtain ⟨cs, hcs⟩ : ∃ cs, vals (.tid .x) = 0 → env.span (32 * b) 128 32 = some cs := by
    by_cases ht0 : vals (.tid .x) = 0
    · obtain ⟨cs, h⟩ := Option.isSome_iff_exists.1 (hspan ht0); exact ⟨cs, fun _ => h⟩
    · exact ⟨[], fun h => absurd h ht0⟩
  refine ⟨_, { s with meets := s.meets + 1 }.adv, valid_of hc hf
    (c := ((insOf 3 (Nat.pair 32 1160) ℓ.nthreads (vals (.tid .x) / 32), .arrived (vals (.tid .x) % 32), .arrived env.peers), aInit, b, .unheld,
      .arrived env.peers, .arrived (env.peers + 1), .num 0, false)) ?_, picks_alloc cs⟩
  simp only [Instr.step, nUnits, halloc, TState.val, hw, hta, (hk.pair hD.paired), Env.sides, Side.own, Option.getD_some, Nat.zero_add,
    Option.bind_eq_bind, Option.bind_some, List.mem_cons, List.not_mem_nil, or_false, true_or, ite_true,
    Nat.div_self (by norm_num : 0 < 32), Nat.mul_one]
  rw [tcStep_some (rs' := if vals (.tid .x) = 0 then grant env b aInit .unheld cs (.arrived env.peers) else []) ?_ rfl
    (by simp [TState.val, full]) hok]
  · by_cases ht0 : vals (.tid .x) = 0 <;> simp [alloc, grant, sync, syncEvs, meetEv, hm, hpc, ht0]
  · rw [hlead h32]
    by_cases ht0 : vals (.tid .x) = 0
    · simp [ht0, hfit, hcs ht0, hta, grant, guard, hm]
    · simp [ht0]

set_option maxHeartbeats 1000000 in
/-- Line 19, `tcgen05.ld` at the grant's address: its cell's word of D. -/
theorem prog18 (ℓ : KLaunch) {fill b : Nat} {ds : List Loc} {ws : List Nat} (hb : b < 16)
    (htc : vals (.tid .x) < 32 → (env.tcCells .s32x32b false 1 (32 * b) 0).isSome) {s : TState Reg} {rs : List (StepOut Loc)}
    (hpc : s.pc = 18) (hA : ann env (vals (.tid .x)) 18 s rs) (hq : ∀ r ∈ rs, Steps ℓ d b r) (hf : s.fault = false) :
    ∃ r s', Valid env s r s' ∧ Picks ℓ d fill b ds ws env (vals (.tid .x)) r := by
  have hcode := hk.code_is hD
  simp only [ann] at hA
  obtain ⟨h32, hm, -, a, rs0, v, w, h7, hB, hA⟩ := hA
  obtain ⟨-, rfl⟩ := hA.resolve_right (by simp [hf])
  have ha : a = 32 * b := B15_addr hb hB fun r hr => hq r (by simp [hr])
  subst ha
  have hn : (32 * b + 0) % 2 ^ 32 = 32 * b := by rw [Nat.add_zero]; exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨ls, hls⟩ := Option.isSome_iff_exists.1 (htc h32)
  obtain ⟨l, rfl⟩ : ∃ l, ls = [l] := by simpa [List.length_eq_one_iff] using tcCells_length hls
  have hc : env.code[s.pc]? = some (none, .tcLd .s32x32b false [9] (.reg 7) 0 0) := by simp [hcode, hpc, body]
  have hok : (MeetOk s (insOf 18 (32 * b) ℓ.nthreads (vals (.tid .x) / 32)) &&
      ArgOk ((32 * b + 0) % 2 ^ 32) (insOf 18 (32 * b) ℓ.nthreads (vals (.tid .x) / 32))) = true := by
    rw [hn]; simp [MeetOk, ArgOk, hpc, insOf_all, insOf_args]
  obtain ⟨s', hst⟩ := tcLdStep_some (env := env) (s := s) (ds := [9]) (t := .reg 7) (ls := [l])
    (mt := (insOf 18 (32 * b) ℓ.nthreads (vals (.tid .x) / 32), .arrived (vals (.tid .x) % 32), .arrived env.peers))
    (cs := [(.num (cellW ds ws l), cellW ds ws l % 2 ^ 32)]) (by simp [TState.val, h7]) (by rw [hn]; exact hls) rfl
    (by simp [Loaded]) hok
  refine ⟨_, s', valid_of hc hf hst, ?_⟩
  have h := picks_tld (ℓ := ℓ) (d := d) (fill := fill) (b := b) (ds := ds) (ws := ws) (env := env) (t := vals (.tid .x))
    (32 * b) l (cellW ds ws l % 2 ^ 32)
  simp only [tld, tldU, sync, List.zip_cons_cons, List.zip_nil_left, List.map_cons, List.map_nil] at h
  rw [hn]
  simpa [syncEvs, meetEv, hm, hpc] using h

set_option maxHeartbeats 1000000 in
/-- Line 20, `tcgen05.wait::ld`. -/
theorem prog19 (ℓ : KLaunch) {fill b : Nat} {ds : List Loc} {ws : List Nat} {s : TState Reg} {rs : List (StepOut Loc)}
    (hpc : s.pc = 19) (hA : ann env (vals (.tid .x)) 19 s rs) (hf : s.fault = false) :
    ∃ r s', Valid env s r s' ∧ Picks ℓ d fill b ds ws env (vals (.tid .x)) r := by
  have hcode := hk.code_is hD
  simp only [ann] at hA
  obtain ⟨-, hm, -⟩ := hA
  have hc : env.code[s.pc]? = some (none, .tcWait false) := by simp [hcode, hpc, body]
  refine ⟨_, { s with meets := s.meets + 1 }.adv, valid_of hc hf
    (c := (insOf 19 0 ℓ.nthreads (vals (.tid .x) / 32), .arrived (vals (.tid .x) % 32), .arrived env.peers)) ?_, picks_twt⟩
  simp only [Instr.step, Bool.false_eq_true, ite_false]
  rw [meetStep_some (m := .imm full) rfl (by simp [TState.val, full])
    (by simp [MeetOk, hpc, insOf_all])]
  simp [twt, sync, syncEvs, meetEv, hm, hpc]

set_option maxHeartbeats 1000000 in
/-- Line 25, the output store: the output word's bytes. -/
theorem prog24 (ℓ : KLaunch) {fill b : Nat} {ds : List Loc} {ws : List Nat}
    (hout : vals (.tid .x) < 32 → ∀ np, Loaded 8 (ℓ.inits d p8) np →
      (env.bytes (.sp .global) 4 4 ((np + vals (.tid .x) * 4) % 2 ^ 64)).isSome)
    {s : TState Reg} {rs : List (StepOut Loc)}
    (hpc : s.pc = 24) (hA : ann env (vals (.tid .x)) 24 s rs) (hq : ∀ r ∈ rs, Steps ℓ d b r) :
    ∃ r s', Valid env s r s' ∧ Picks ℓ d fill b ds ws env (vals (.tid .x)) r := by
  have hcode := hk.code_is hD
  simp only [ann] at hA
  obtain ⟨hf, h32, hm, a, m, rs0, i, u0, w0, vp, np, h7, h9, hL, hLd, h13, rfl⟩ := hA
  have hne : p8 ≠ ta4 := by decide
  have hnp : Loaded 8 (ℓ.inits d p8) np := by
    have h := (hq (ld p8 vp) (by simp)) p8 vp np (by simp) rfl hLd
    simpa only [show p8.length = 8 from rfl, pick, hne, ↓reduceIte] using h
  obtain ⟨ls, hls⟩ := Option.isSome_iff_exists.1 (hout h32 np hnp)
  kprog hcode hpc (Picks ℓ d fill b ds ws env (vals (.tid .x))) [body, glob_addr, picks_st]

set_option maxHeartbeats 1000000 in
/-- Line 29, the free of the grant's unit: the grant's allocator state and D's words. -/
theorem prog28 (ℓ : KLaunch) {fill b : Nat} {ds : List Loc} {ws : List Nat} (hb : b < 16)
    (hspan : vals (.tid .x) = 0 → (env.span (32 * b) 128 32).isSome) {s : TState Reg} {rs : List (StepOut Loc)}
    (hpc : s.pc = 28) (hA : ann env (vals (.tid .x)) 28 s rs) (hq : ∀ r ∈ rs, Steps ℓ d b r) (hf : s.fault = false) :
    ∃ r s', Valid env s r s' ∧ Picks ℓ d fill b ds ws env (vals (.tid .x)) r := by
  have hcode := hk.code_is hD
  simp only [ann] at hA
  obtain ⟨h32, hm, a, rs0, i, u0, w0, u, w, h7, hS, hA⟩ := hA
  obtain ⟨-, rfl⟩ := hA.resolve_right (by simp [hf])
  obtain ⟨rs1, m, i1, u1, w1, vp, np, ls, hL, -, -, rfl⟩ := hS
  obtain ⟨rs2, v2, w2, i2, u2, w2', ls2, x2, hB, -, -, rfl⟩ := hL
  have ha : a = 32 * b := B15_addr hb hB fun r hr => hq r (by simp [hr])
  subst ha
  obtain ⟨cs, hcs⟩ : ∃ cs, vals (.tid .x) = 0 → env.span (32 * b) 128 32 = some cs := by
    by_cases ht0 : vals (.tid .x) = 0
    · obtain ⟨cs, h⟩ := Option.isSome_iff_exists.1 (hspan ht0); exact ⟨cs, fun _ => h⟩
    · exact ⟨[], fun h => absurd h ht0⟩
  have hc : env.code[s.pc]? = some (none, .dealloc (.reg 7) (.imm 32)) := by simp [hcode, hpc, body]
  have hok : (MeetOk s (insOf 28 (Nat.pair 32 (32 * b)) ℓ.nthreads (vals (.tid .x) / 32)) &&
      ArgOk (Nat.pair 32 (32 * b)) (insOf 28 (Nat.pair 32 (32 * b)) ℓ.nthreads (vals (.tid .x) / 32))) = true := by
    simp [MeetOk, ArgOk, hpc, insOf_all, insOf_args]
  refine ⟨_, { s with meets := s.meets + 1 }.adv, valid_of hc hf
    (c := ((insOf 28 (Nat.pair 32 (32 * b)) ℓ.nthreads (vals (.tid .x) / 32), .arrived (vals (.tid .x) % 32), .arrived env.peers), aHeld b,
      .num (pack (cs.map (cellW ds ws))), aHeld b, false)) ?_, picks_dealloc (32 * b) cs⟩
  simp only [Instr.step, nUnits, halloc, TState.val, h7, Option.getD_some, Env.peerWait_unpaired (hk.pair hD.paired),
    Option.bind_eq_bind, Option.bind_some, List.mem_cons, List.not_mem_nil, or_false, true_or, ite_true,
    Nat.div_self (by norm_num : 0 < 32), Nat.mul_one]
  rw [tcStep_some (rs' := if vals (.tid .x) = 0 then [[.acc ⟨[.alloc 0], .rmw .weak (.dealloc (32 * b) 1) none (aHeld b)⟩,
      .acc ⟨cs, .rmw .weak (.dealloc (32 * b) 1) none (.num (pack (cs.map (cellW ds ws))))⟩]] else []) ?_ rfl
    (by simp [TState.val, full]) hok]
  · by_cases ht0 : vals (.tid .x) = 0 <;> simp [dealloc, sync, syncEvs, meetEv, hm, hpc, ht0]
  · rw [hlead h32]
    by_cases ht0 : vals (.tid .x) = 0
    · simp [ht0, hcs ht0]
    · simp [ht0]

set_option maxHeartbeats 1000000 in
/-- Line 40, the multiply at the grant's address: the block's bytes read, D's words `ws` written. -/
theorem prog39 (ℓ : KLaunch) {fill b : Nat} {ds : List Loc} {ws : List Nat} (hb : b < 16)
    (hmma : vals (.tid .x) = 32 → ∃ rd, MmaOk env (32 * b) rd ds (opsV fill rd) ws) {s : TState Reg} {rs : List (StepOut Loc)}
    (hpc : s.pc = 39) (hA : ann env (vals (.tid .x)) 39 s rs) (hq : ∀ r ∈ rs, Steps ℓ d b r) :
    ∃ r s', Valid env s r s' ∧ Picks ℓ d fill b ds ws env (vals (.tid .x)) r := by
  have hcode := hk.code_is hD
  simp only [ann] at hA
  obtain ⟨hf, h32, hm, a, rs0, h7, hB, h15, h16, h17, rfl⟩ := hA
  have ha : a = 32 * b := B15_addr hb hB fun r hr => hq r (by simp [hr])
  subst ha
  obtain ⟨rd, hok, f, hf', hrd, hds, h1, h2, h3⟩ := hmma h32
  have hc : env.code[s.pc]? = some (none, .mma .f16 (.reg 7) 0 (.reg 15) none (.reg 15) (.reg 16) [] none (.reg 17)) := by
    simp [hcode, hpc, body]
  exact ⟨_, _, valid_of hc hf
    (mmaStep_some (hk.pair hD.paired) (mmaOf_eq h7 h15 h16 h17) hok hf' hrd hds h1 h2 h3), picks_mma _ _ rd⟩

set_option maxHeartbeats 1000000 in
/-- Line 41, the commit: `full` initialized. -/
theorem prog40 (ℓ : KLaunch) {fill b : Nat} {ds : List Loc} {ws : List Nat} {s : TState Reg} {rs : List (StepOut Loc)}
    (hpc : s.pc = 40) (hA : ann env (vals (.tid .x)) 40 s rs) :
    ∃ r s', Valid env s r s' ∧ Picks ℓ d fill b ds ws env (vals (.tid .x)) r := by
  have hcode := hk.code_is hD
  simp only [ann] at hA
  have hc : env.code[s.pc]? = some (none, .commit (.shared 1152) none) := by simp [hcode, hpc, body]
  refine ⟨_, s.adv, valid_of hc hA.1 (c := [mInit]) ?_,
    picks_commit⟩
  simp [Instr.step, TState.val, hw, hfullc, commit, Env.dests]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
/-- **Progress**: at every annotated state neither exited nor faulted whose loads decide no step away (`Steps`), a step
is valid, one whose record reads what the hand-off gives (`Picks`); where the grant takes a unit `b` below 16 whose
columns are cells and reach the `tcgen05.ld`'s, where the multiply at `32·b` checks (`MmaOk`) on the block's bytes and
D's words, and where the output words are bytes. -/
theorem progress (ht : vals (.tid .x) < 64) (ℓ : KLaunch) {fill b : Nat} {ds : List Loc} {ws : List Nat} (hb : b < 16)
    (hspan : vals (.tid .x) = 0 → (env.span (32 * b) 128 32).isSome)
    (htc : vals (.tid .x) < 32 → (env.tcCells .s32x32b false 1 (32 * b) 0).isSome)
    (hmma : vals (.tid .x) = 32 → ∃ rd, MmaOk env (32 * b) rd ds (opsV fill rd) ws)
    (hout : vals (.tid .x) < 32 → ∀ np, Loaded 8 (ℓ.inits d p8) np →
      (env.bytes (.sp .global) 4 4 ((np + vals (.tid .x) * 4) % 2 ^ 64)).isSome)
    {s : TState Reg} {rs : List (StepOut Loc)} (hA : A env (vals (.tid .x)) s rs)
    (hq : s.pc ∈ [18, 24, 28, 39] → ∀ r ∈ rs, Steps ℓ d b r) (hf : s.fault = false) (hx : ¬Exited env s) :
    ∃ r s', Valid env s r s' ∧ Picks ℓ d fill b ds ws env (vals (.tid .x)) r := by
  have hcode := hk.code_is hD
  have hq4 : env.bytes (.sp .param) 4 4 524288 = some q4 :=
    hk.bytes_is hD (q := params[1]) (by simp [params])
  have hp8 : env.bytes (.sp .param) 8 8 262144 = some p8 :=
    hk.bytes_is hD (q := params[0]) (by simp [params])
  have ht32 : vals (.tid .x) < 2 ^ 32 := by omega
  obtain ⟨hle, hA⟩ := hA
  obtain ⟨k, hpc⟩ : ∃ k, s.pc = k := ⟨_, rfl⟩
  rw [hpc] at hA hle
  by_cases hsp : k ∈ [3, 13, 18, 19, 24, 26, 28, 39, 40, 41]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hsp
    rcases hsp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prog3 hk hD hw hlead hta hfull hfullc htile halloc ℓ hb hspan hpc hA hf
    · exact prog_bar hk hD hw hlead hta hfull hfullc htile halloc ℓ (by rfl) hpc hf
    · exact prog18 hk hD hw hlead hta hfull hfullc htile halloc ℓ hb htc hpc hA (hq (by simp [hpc])) hf
    · exact prog19 hk hD hw hlead hta hfull hfullc htile halloc ℓ hpc hA hf
    · exact prog24 hk hD hw hlead hta hfull hfullc htile halloc ℓ hout hpc hA (hq (by simp [hpc]))
    · exact prog_bar hk hD hw hlead hta hfull hfullc htile halloc ℓ (by rfl) hpc hf
    · exact prog28 hk hD hw hlead hta hfull hfullc htile halloc ℓ hb hspan hpc hA (hq (by simp [hpc])) hf
    · exact prog39 hk hD hw hlead hta hfull hfullc htile halloc ℓ hb hmma hpc hA (hq (by simp [hpc]))
    · exact prog40 hk hD hw hlead hta hfull hfullc htile halloc ℓ hpc hA
    · exact prog_bar hk hD hw hlead hta hfull hfullc htile halloc ℓ (by rfl) hpc hf
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hsp
    clear hspan htc hmma hout hq
    interval_cases k
    all_goals try (simp at hsp; done)
    all_goals try (simp [ann] at hA; done)
    all_goals try (exfalso; apply hx; simp [Exited, hcode, hpc, body]; done)
    all_goals try (kprog hcode hpc (Picks ℓ d fill b ds ws env (vals (.tid .x)))
      [A, ann, Exited, body, gt_flag ht32, ne_flag ht32, iter, Exits, runBody, TState.set, gt, ne, F14, mbCount_one,
        (shl_t ht), (add_t ht), (mul_t ht), (tile_addr ht), m14, glob_addr, B15, picks_e, picks_fn, picks_st, picks_ini,
        picks_ex, picks_ld, pick]; done)
    kprog hcode hpc (Picks ℓ d fill b ds ws env (vals (.tid .x)))
      [A, ann, Exited, body, iter, Exits, runBody, TState.set, mbCount_one, B15, Phase.odd, picks_wt]

end Thread

/-! ## The warps' offers -/

/-- Warp `w`'s offers at its meetings in order, the grant taking unit `b`: warp 0's allocation, first barrier,
`tcgen05.ld` at the unit's address, `tcgen05.wait::ld`, second barrier and free; warp 1's two barriers. -/
def offers (b w : Nat) : List Offer :=
  if w = 0 then [⟨3, Nat.pair 32 1160⟩, ⟨13, 0⟩, ⟨18, 32 * b⟩, ⟨19, 0⟩, ⟨26, 0⟩, ⟨28, Nat.pair 32 (32 * b)⟩] else [⟨13, 0⟩, ⟨41, 0⟩]

/-! ## The launch: every unit the grant can give -/

section Launch

variable {d : KDecoded} {fill : Nat} {out : Alloc}

/-- D's cells at unit `b`: its 128 rows' 8 columns from column `32·b`, row by row. -/
def dCells (b : Nat) : List Loc := (List.range 128).flatMap fun r => (List.range 8).map fun n => .cell 0 r (32 * b + n)

/-- The multiply's operand reads at unit `b`, thread 32's (`Env.mmaReads`), and D's words there: the multiply's
arithmetic on the block's bytes (`Mma.outs` on `opsV`), 0 where it gives no number. -/
def rdOf (d : KDecoded) (fill : Nat) (out : Alloc) (b : Nat) : List (List Loc × AsyncOperand) :=
  (((launch fill out).env d 0 32).mmaReads (xOf (32 * b))).getD []

def wsOf (d : KDecoded) (fill : Nat) (out : Alloc) (b : Nat) : List Nat :=
  (((xOf (32 * b)).arith 103).map fun f =>
    ((xOf (32 * b)).outs f (opsV fill (rdOf d fill out b))).map (·.getD 0)).getD []

/-- A launch thread's Tensor Memory address within its 128 lanes and 512 columns is its CTA's cell there. -/
theorem tmem_loc {c t n : Nat} (h1 : n / 2 ^ 16 < 128) (h2 : n % 2 ^ 16 < 512) :
    ((launch fill out).env d c t).locate (.sp .tmem) 1 n = some (.cell c (n / 2 ^ 16) (n % 2 ^ 16)) := by
  simp only [Nat.reducePow] at h1 h2
  simp [KLaunch.env, Front.threadEnv, KLaunch.locate, Vars.locateIn, tmemLane, tmemCol, tmemCols, h1, h2]

/-- Lane `r`, column `n` past unit `b`'s address. -/
theorem tmemAt_unit {b r n : Nat} (hb : b < 16) (hr : r < 128) (hn : n < 32) :
    tmemAt (32 * b) r n / 2 ^ 16 = r ∧ tmemAt (32 * b) r n % 2 ^ 16 = 32 * b + n := by
  simp only [tmemAt, Nat.reducePow]; omega

/-- **The grant's columns are cells**: every lane's 32 columns from `32·b`. -/
theorem span_some {c t b : Nat} (hb : b < 16) : (((launch fill out).env d c t).span (32 * b) 128 32).isSome := by
  unfold Env.span
  apply mapM_isSome
  intro x hx
  simp only [List.mem_flatMap, List.mem_range, List.mem_map] at hx
  obtain ⟨r, hr, n, hn, rfl⟩ := hx
  obtain ⟨h1, h2⟩ := tmemAt_unit hb hr hn
  rw [tmem_loc (by omega) (by omega)]; rfl

/-- **A warp-0 lane's `tcgen05.ld` at the grant's address reaches its cell.** -/
theorem tc_some {t b : Nat} (ht : t < 32) (hb : b < 16) :
    (((launch fill out).env d 0 t).tcCells .s32x32b false 1 (32 * b) 0).isSome := by
  unfold Env.tcCells
  apply mapM_isSome
  intro j hj
  simp only [Bool.false_eq_true, ↓reduceIte, List.range_one, List.flatMap_cons, List.flatMap_nil, List.map_cons,
    List.map_nil, List.append_nil, List.mem_singleton] at hj
  subst hj
  have htid : ((launch fill out).env d 0 t).tid = t := rfl
  obtain ⟨h1, h2⟩ := tmemAt_unit (n := 0) hb (by omega : t < 128) (by norm_num)
  simp only [TcShape.off, Env.lane, htid, Nat.mod_eq_of_lt ht, tmemLane, ite_self, mul_zero, add_zero]
  rw [h1, show t / 32 = 0 by omega, show t % wgThreads / 32 = 0 by simp only [wgThreads]; omega]
  simp only [↓reduceIte]
  rw [tmem_loc (by omega) (by omega)]; rfl

/-- **D's cells at unit `b`** (`Env.mmaCells` of the multiply at `32·b`). -/
theorem cells_eq {t b : Nat} (hb : b < 16) :
    ((launch fill out).env d 0 t).mmaCells (xOf (32 * b)) = some (dCells b) := by
  have hd' : (xOf (32 * b)).d = 32 * b := by simp only [xOf_d]; omega
  have hdr : ∀ r, (xOf (32 * b)).dRow r = r := fun r => by simp [Mma.dRow, xOf, IDesc.of, idesc, bits]
  rw [Env.mmaCells_of_masks (x := xOf (32 * b)) rfl, xOf_m, xOf_n,
    mapM_some (g := fun r => (List.range 8).map fun n => Loc.cell 0 r (32 * b + n))]
  · simp [dCells, List.flatMap_def]
  · intro r hr
    rw [List.mem_range] at hr
    rw [mapM_some (g := fun n => Loc.cell 0 r (32 * b + n))]
    intro n hn
    rw [List.mem_range] at hn
    simp only [Mma.dAt, Nat.reduceBEq, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Option.bind_eq_bind,
      Option.bind_fun_some]
    obtain ⟨h1, h2⟩ := tmemAt_unit hb hr (by omega : n < 32)
    rw [hd', hdr, tmem_loc (by omega) (by omega), h1, h2]

/-- The multiply at every unit's address checks its form (`Mma.ok`). -/
theorem xOf_ok {b : Nat} (hb : b < 16) : (xOf (32 * b)).ok = true := by
  interval_cases b <;> native_decide

variable (hd : decodeKernelText text = .ok d)
include hd

/-- The block's bytes, at shared addresses 1024 to 1151, are locations for any thread. -/
theorem tile_some {t ad : Nat} (h1 : 1024 ≤ ad) (h2 : ad < 1152) :
    (((launch fill out).env d 0 t).locate (.sp .shared) 1 ad).isSome := by
  have hb := decoded_byte
  rw [hd] at hb
  simp only [Except.toOption, Option.map_some, Option.some.injEq, List.all_eq_true, List.mem_range, beq_iff_eq] at hb
  have he := decoded_ext
  rw [hd] at he
  have hv : ∀ n, d.vars n = d.V := KDecoded.vars_none (by simpa only [Except.toOption, Option.map_some,
    Option.some.injEq] using he)
  have hs : ∀ (K : Clusters) al n, d.V.locateIn K 0 t (.sp .shared) al n = d.V.locateIn ⟨(1, 1, 1), (1, 1, 1)⟩ 0 0 (.sp .shared) al n := fun K al n => by
    simp only [Vars.locateIn, Clusters.rank_zero, Vars.locate_shared_tid d.V _ t 0]
  have h4 := hb (ad - 1024) (by omega)
  rw [show 1024 + (ad - 1024) = ad by omega] at h4
  simp only [KLaunch.env, Front.threadEnv, KLaunch.locate, hv, hs, h4]; rfl

/-- **The multiply's operands are read**: its descriptors' bytes are the block's, for any thread. -/
theorem reads_some {t a : Nat} : (((launch fill out).env d 0 t).mmaReads (xOf a)).isSome := by
  have hw : ((launch fill out).env d 0 t).window = 0 := by simp [KLaunch.env, Front.threadEnv]
  have htA : (xOf a).transA = false := by simp [xOf, IDesc.of, idesc, bits]
  have htB : (xOf a).transB = false := by simp [xOf, IDesc.of, idesc, bits]
  have hsh : ∀ (m : Nat), (((List.range m).flatMap (fun r => (List.range (xOf a).kind.k).flatMap fun k =>
      (List.range (xOf a).kind.bytes).map fun j => ((launch fill out).env d 0 t).window +
        (⟨1024, 0, 0, 0, 0⟩ : Desc).address false (xOf a).kind.bytes r k + j)).mapM
          (((launch fill out).env d 0 t).locate (.sp .shared) 1)).isSome := by
    intro m
    apply mapM_isSome
    intro x hx
    simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hx
    obtain ⟨r, -, k, -, j, hj, rfl⟩ := hx
    rw [show (xOf a).kind.bytes = 2 by simp [xOf, MmaKind.bytes, MmaKind.bits]] at hj ⊢
    have := desc_addr false r k j hj
    rw [hw, Nat.zero_add]
    exact tile_some hd this.1 this.2
  obtain ⟨as, has⟩ := Option.isSome_iff_exists.1 (hsh (xOf a).m)
  obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.1 (hsh (xOf a).n)
  rw [Option.isSome_iff_exists]
  simp only [Env.mmaReads, MmaKind.filled (show (xOf a).kind.block = none from rfl), xOf_aTmem, show (xOf a).accumulate = false from rfl, show (xOf a).scales = none from rfl,
    show (xOf a).kind.k * (xOf a).kind.bits / 8 / (xOf a).kind.bytes = (xOf a).kind.k by simp [xOf, MmaKind.k, MmaKind.bits, MmaKind.bytes], List.append_nil, show (xOf a).a = desc from rfl,
    show (xOf a).b = desc from rfl, htA, htB, desc_of, Option.bind_some, Bool.false_eq_true, ↓reduceIte,
    Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Option.map_eq_some_iff,
    mapM_own, List.length_singleton, Nat.div_one, List.getElem?_cons_zero]
  exact ⟨_, _, ⟨as, has, rfl⟩, _, ⟨_, ⟨bs, hbs, rfl⟩, rfl⟩, rfl⟩

/-- **The multiply at every unit's address checks** (`MmaOk`), on the block's bytes, writing the words `wsOf` gives. -/
theorem mma_ok {b : Nat} (hb : b < 16) :
    MmaOk ((launch fill out).env d 0 32) (32 * b) (rdOf d fill out b) (dCells b) (opsV fill (rdOf d fill out b))
      (wsOf d fill out b) := by
  obtain ⟨rd, hrd⟩ := Option.isSome_iff_exists.1 (reads_some hd (fill := fill) (out := out) (t := 32) (a := 32 * b))
  have harith : ((xOf 0).arith 103).isSome = true := by native_decide
  obtain ⟨f, hf⟩ : ∃ f, (xOf (32 * b)).arith 103 = some f := by
    rw [arith_xOf]; exact Option.isSome_iff_exists.1 harith
  have hr : rdOf d fill out b = rd := by simp [rdOf, hrd]
  have hw : wsOf d fill out b = ((xOf (32 * b)).outs f (opsV fill rd)).map (·.getD 0) := by simp [wsOf, hf, hr]
  rw [hr, hw]
  exact ⟨xOf_ok hb, f, hf, hrd, cells_eq hb, by simp [opsV], List.length_map _, Mma.words hf _ 1⟩

/-- The output pointer's bytes start as its argument's. -/
theorem init_p8 : ∀ j l, p8[j]? = some l → (launch fill out).init d l = .num (out.base % 2 ^ 64 / 256 ^ j % 256) := by
  have hl := KLaunch.init_locs (ℓ := launch fill out) (d := d) (q := params[0]) (a := out.base) (k := 8)
    (by rw [(KDecoded.is_of decoded hd).params]; simp [params, launch, KLaunch.line])
  intro j l hj
  have hj8 : j < 8 := by
    have := (List.getElem?_eq_some_iff.1 hj).1; simpa [p8] using this
  rw [hl j l (by simpa [Var.locs, p8, params] using hj)]
  refine congrArg Val.num ?_
  rw [show (256 : ℕ) ^ j = 2 ^ (8 * j) by rw [pow_mul]; norm_num, show (256 : ℕ) = 2 ^ 8 by norm_num]
  exact (bits_mod out.base 64 (8 * j) 8 (by omega)).symm

/-- The output pointer's 8 bytes, read whole: its argument. -/
theorem inits_p8 : (launch fill out).inits d p8 = .num (out.base % 2 ^ 64) :=
  KLaunch.inits_eq (init_p8 hd)
    (by rw [show p8.length = 8 from rfl]; exact lt_of_lt_of_eq (Nat.mod_lt _ (by norm_num)) (by norm_num))

/-- **The output words**: an output allocation the contract admits (`KLaunch.Admits`), 4-aligned with room for 32 words,
has every warp-0 lane's word (`KLaunch.elem_bytes`). -/
theorem out_words (hℓ : (launch fill out).Admits d) (hroom : 128 ≤ out.size) (hal : out.base % 4 = 0) :
    ∀ t < 32, (((launch fill out).env d 0 t).bytes (.sp .global) 4 4 ((out.base + t * 4) % 2 ^ 64)).isSome := by
  intro t ht
  have hbelow : out.base + out.size ≤ 2 ^ 64 := hℓ.2.2.2.2.1 out (by simp [KLaunch.line])
  rw [Nat.mod_eq_of_lt (by omega), KLaunch.elem_bytes (KDecoded.is_of decoded hd) hℓ (a := 0) (A' := out)
    (off := t * 4) rfl rfl (by omega) (by omega) (by norm_num) 0 t]
  rfl

variable (hob : ∀ t < 32, (((launch fill out).env d 0 t).bytes (.sp .global) 4 4 ((out.base + t * 4) % 2 ^ 64)).isSome)
include hob

/-- **Every thread's progress, at every unit the grant can give**: a thread of the launch whose loads decide no step
away (`Steps`) for unit `b < 16` has a valid step, one whose record keeps `Picks` (D's cells `dCells b`, its words
`wsOf`), at every annotated state it has neither exited nor faulted, where the output allocation has every warp-0
lane's word. -/
theorem th_progress (th : Th fill out) {b : Nat} (hb : b < 16) {s : TState Reg} {rs : List (StepOut Loc)}
    (hA : A ((launch fill out).env d th.1 th.2) th.2 s rs)
    (hq : s.pc ∈ [18, 24, 28, 39] → ∀ r ∈ rs, Steps (launch fill out) d b r) (hf : s.fault = false)
    (hx : ¬Exited ((launch fill out).env d th.1 th.2) s) :
    ∃ r s', Valid ((launch fill out).env d th.1 th.2) s r s' ∧
      Picks (launch fill out) d fill b (dCells b) (wsOf d fill out b) ((launch fill out).env d th.1 th.2) th.2 r := by
  have ht : (th.2 : Nat) < 64 := KLaunch.tid_lt th.2
  obtain ⟨hta, hfull, hfullc, htile⟩ := env_sh hd (fill := fill) (out := out) th.2
  refine KLaunch.line_th (Q := fun env _ t => env.window = 0 → (t < 32 → env.leads = decide (t = 0)) →
      env.bytes (.sp .shared) 4 4 1160 = some ta4 → env.bytes (.sp .shared) 8 8 1152 = some full8 →
      env.bytes .cluster 8 8 1152 = some full8 →
      (t < 32 → env.bytes (.sp .shared) 4 4 (1024 + 4 * t) = some (tile4 t)) → env.alloc = some (.alloc 0) →
      t < 64 → (t = 0 → (env.span (32 * b) 128 32).isSome) → (t < 32 → (env.tcCells .s32x32b false 1 (32 * b) 0).isSome) →
      (t = 32 → ∃ rd, MmaOk env (32 * b) rd (dCells b) (opsV fill rd) (wsOf d fill out b)) →
      (t < 32 → ∀ np, Loaded 8 ((launch fill out).inits d p8) np →
        (env.bytes (.sp .global) 4 4 ((np + t * 4) % 2 ^ 64)).isSome) →
      ∀ s rs, A env t s rs → (s.pc ∈ [18, 24, 28, 39] → ∀ r ∈ rs, Steps (launch fill out) d b r) →
      s.fault = false →
      ¬Exited env s → ∃ r s', Valid env s r s' ∧ Picks (launch fill out) d fill b (dCells b) (wsOf d fill out b) env t r)
    (fun _ _ hk _ _ hw hl ha hfu hc htl hal ht hsp htc hmm hou s rs hA hq hf hx =>
      progress hk (KDecoded.is_of decoded hd) hw hl ha hfu hc htl hal ht _ hb hsp htc hmm hou hA hq hf hx)
    (by norm_num) (by norm_num) th (by simp only [KLaunch.env, Front.threadEnv, KLaunch.clusters, KLaunch.line, Clusters.rank_one, Nat.zero_mul]) ?_ ?_ ?_ ?_ ?_ ?_ ht ?_ ?_ ?_ ?_ s rs hA hq hf hx
  all_goals rw [KLaunch.line_cta th.1]
  · exact env_leads (d := d) _
  · exact hta
  · exact hfull
  · exact hfullc
  · exact fun h => htile _ h
  · rfl
  · exact fun _ => span_some hb
  · exact fun h => tc_some h hb
  · intro h; rw [h]; exact ⟨_, mma_ok hd hb⟩
  · intro h np hL
    rw [inits_p8 hd] at hL
    simp only [Loaded] at hL
    rw [hL, show 8 * 8 = 64 from rfl, Nat.mod_mod, Nat.mod_add_mod]
    exact hob _ h

end Launch

#print axioms progress
#print axioms th_progress

end Lachesis.MmaHandoff
