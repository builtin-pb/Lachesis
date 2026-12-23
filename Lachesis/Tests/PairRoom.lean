import Tools.Runner
import Tools.Cert
import Front.Litmus
import Proofs.Kit.Flow.Tape
import Proofs.Kit.Round
import Proofs.Kit.Step
import Proofs.Kit.Warp.LaneStep
import Proofs.Kit.Warp.Valid

/-! A paired allocation needs a common range, both in the step and at a stop.

In the shortened litmus program (`text`, `prog`), every complete run contains the third request's step
(`complete_reaches_third`). That step returns none if CTA 0's allocator input is full or has the low hole and CTA 1's
is full or has the high hole (`third_site_cannot_take`). In `Tests.PairRoom.Hang`,
`PairRoom.hangs` proves this program hangs and `Sample.full_stop` proves the full litmus hangs.
Here we also check cuts with a different guessed base, a missing or malformed allocator
value, a grant split in two, and two grants by the same lane. -/

namespace Lachesis.PairRoom

open Front

set_option maxHeartbeats 800000

/-- The litmus test `litmus/tcgen05/paired-alloc-256-complementary-holes-no-rescue.litmus` cut after the third request:
the late frees, the third cluster barrier and the address read are dropped, so the request is the second warps' last step. -/
def text : String := "name Paired 256-column request from complementary holes, cut after the request
records as litmus/tcgen05/paired-alloc-256-complementary-holes-no-rescue.litmus
status unrun
expect unseen
grid 2
cluster 2
block 64
local .shared .align 4 .b32 sAB;
local .shared .align 4 .b32 sC;
thread 0 0
  barrier.cluster.arrive;
  barrier.cluster.wait;
  tcgen05.alloc.cta_group::2.sync.aligned.shared::cta.b32 [sAB], 256;
  tcgen05.alloc.cta_group::2.sync.aligned.shared::cta.b32 [sAB], 256;
  barrier.cluster.arrive;
  barrier.cluster.wait;
  tcgen05.dealloc.cta_group::2.sync.aligned.b32 0, 256;
thread 0 32
  barrier.cluster.arrive;
  barrier.cluster.wait;
  barrier.cluster.arrive;
  barrier.cluster.wait;
  tcgen05.alloc.cta_group::2.sync.aligned.shared::cta.b32 [sC], 256;
thread 1 0
  barrier.cluster.arrive;
  barrier.cluster.wait;
  tcgen05.alloc.cta_group::2.sync.aligned.shared::cta.b32 [sAB], 256;
  tcgen05.alloc.cta_group::2.sync.aligned.shared::cta.b32 [sAB], 256;
  barrier.cluster.arrive;
  barrier.cluster.wait;
  tcgen05.dealloc.cta_group::2.sync.aligned.b32 256, 256;
thread 1 32
  barrier.cluster.arrive;
  barrier.cluster.wait;
  barrier.cluster.arrive;
  barrier.cluster.wait;
  tcgen05.alloc.cta_group::2.sync.aligned.shared::cta.b32 [sC], 256;
"

/-- The checker reaches the complementary stall with a one-program bound, stopping at the hang.
The search trims unused cells, so this is a test of the search. The progress
proofs below use the model directly. -/
theorem finds_hang : (Runner.testOf text).toOption.any (fun T =>
    (Id.run (Runner.searchOf T 400 1 (need := (·.hangs)))).hangs) := by native_decide

def decoded : LitmusRead :=
  (readLitmus text).toOption.get (by native_decide)

/-- The launch's clusters: one cluster of the grid's two CTAs. -/
def K : Clusters := ⟨(2, 1, 1), (2, 1, 1)⟩

/-- `K`'s ranks, CTAs and cluster names, for `pairOf K` and `Clusters.clu`. -/
private theorem K_facts : K.rank 0 = 0 ∧ K.rank 1 = 1 ∧ PTX.vol K.shape = 2 ∧ K.cta 0 0 = 0 ∧ K.cta 0 1 = 1 ∧
    K.cta 1 0 = 0 ∧ K.cta 1 1 = 1 ∧ K.clu 0 = 0 ∧ K.clu 1 = 0 := by native_decide

private theorem clusters_eq : decoded.d.clusters = K := by
  have hg : decoded.d.clusters.grid = (2, 1, 1) := by native_decide
  have hs : decoded.d.clusters.shape = (2, 1, 1) := by native_decide
  cases h : decoded.d.clusters with
  | mk g sh => rw [h] at hg hs; subst hg hs; rfl

private theorem four_threads : decoded.d.threads.length = 4 := by native_decide

private theorem decode_ok : readLitmus text = .ok decoded := by
  have h1 : (readLitmus text).toOption = some decoded := by unfold decoded; exact (Option.some_get _).symm
  revert h1
  cases readLitmus text <;> simp [Except.toOption]

private theorem passed {α : Type} {p : Prop} [Decidable p] {x y : Except String α} {r : α}
    (h : (if p then x else y) = .ok r) (hx : x ≠ .ok r) : y = .ok r := by
  split at h
  · exact (hx h).elim
  · exact h

theorem litmus_thread_layout {src : String} {d : LitmusRead} {t : Thr}
    (hd : readLitmus src = .ok d) (ht : t ∈ d.d.threads) :
    t.env.locate = d.V.locateIn d.d.clusters t.cta t.env.tid ∧
    t.env.meet = Loc.meet t.cta (t.env.tid / 32) ∧
    t.env.round = Loc.cround (d.d.clusters.clu t.cta) ∧
    t.env.alloc = some (.alloc t.cta) ∧
    ∀ p, t.env.pair = some p → p = pairOf d.d.clusters t.cta := by
  unfold readLitmus at hd
  simp only [bind, Except.bind, pure, Except.pure] at hd
  repeat' first | contradiction | split at hd | replace hd := passed hd (by intro h; cases h)
  all_goals
    simp only [Except.ok.injEq] at hd
    subst d
    obtain ⟨⟨⟨c, tid⟩, entry⟩, _, rfl⟩ := List.mem_map.mp ht
    cases entry
    all_goals
      refine ⟨rfl, rfl, rfl, rfl, ?_⟩
      intro p hp
      simp only [threadEnv, startAfter, reduceIte, Bool.false_eq_true] at hp
      split at hp
      · exact (Option.some.inj hp).symm
      · cases hp

def prog : Prog (Fin 4) Nat Nat Loc Reg where
  env t := (decoded.d.threads[t.val]'(by rw [four_threads]; exact t.isLt)).env
  cta t := (decoded.d.threads[t.val]'(by rw [four_threads]; exact t.isLt)).cta
  clu := decoded.d.clusters.clu
  init l := l.init
    (fun v b => ((decoded.d.bytes.lookup (.byte v none b)).join.map Val.num).getD .leftover)
    (fun _ _ => .leftover)
  space := decoded.V.spaceOf
  home := Loc.home
  answer := Front.clcAnswer decoded.d.clusters

theorem layout (t : Fin 4) :
    (prog.env t).locate = decoded.V.locateIn K (t.val / 2) (t.val % 2 * 32) ∧
    (prog.env t).meet = Loc.meet (t.val / 2) (t.val % 2) ∧
    (prog.env t).round = Loc.cround 0 ∧
    (prog.env t).alloc = some (.alloc (t.val / 2)) ∧
    (prog.env t).pair = some (pairOf K (t.val / 2)) := by
  have hplace : ∀ t : Fin 4, prog.cta t = t.val / 2 ∧ (prog.env t).tid = t.val % 2 * 32 := by native_decide
  have hpaired : ∀ t : Fin 4, (prog.env t).pair.isSome = true := by native_decide
  have hmem : decoded.d.threads[t.val]'(by rw [four_threads]; exact t.isLt) ∈ decoded.d.threads := List.getElem_mem _
  have hl := litmus_thread_layout decode_ok hmem
  change (prog.env t).locate = decoded.V.locateIn decoded.d.clusters (prog.cta t) (prog.env t).tid ∧
    (prog.env t).meet = Loc.meet (prog.cta t) ((prog.env t).tid / 32) ∧
    (prog.env t).round = Loc.cround (decoded.d.clusters.clu (prog.cta t)) ∧
    (prog.env t).alloc = some (.alloc (prog.cta t)) ∧
    ∀ p, (prog.env t).pair = some p → p = pairOf decoded.d.clusters (prog.cta t) at hl
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp (hpaired t)
  have hclu : K.clu (t.val / 2) = 0 := by
    have : t.val / 2 = 0 ∨ t.val / 2 = 1 := by have := t.isLt; omega
    rcases this with h | h <;> rw [h] <;> simp only [K_facts]
  have hw : t.val % 2 * 32 / 32 = t.val % 2 := by omega
  rw [clusters_eq, (hplace t).1, (hplace t).2, hclu, hw, hp] at hl
  exact ⟨hl.1, hl.2.1, hl.2.2.1, hl.2.2.2.1, hp.trans (congrArg some (hl.2.2.2.2 p rfl))⟩

inductive Line where
  | arrive | wait | alloc (dst : Nat) | free (base : Nat) | exit
  deriving DecidableEq

def Line.instr : Line → Instr Reg
  | .arrive => .cluArrive .release
  | .wait => .cluWait
  | .alloc dst => .alloc (.shared dst) (.imm 256)
  | .free base => .dealloc (.imm base) (.imm 256)
  | .exit => .exit

private def Line.read : Guard Reg × Instr Reg → Option Line
  | (none, .cluArrive .release) => some .arrive
  | (none, .cluWait) => some .wait
  | (none, .alloc (.shared dst) (.imm 256)) => some (.alloc dst)
  | (none, .dealloc (.imm base) (.imm 256)) => some (.free base)
  | (none, .exit) => some .exit
  | _ => none

private theorem Line.read_correct {p : Guard Reg × Instr Reg} {l : Line} (h : Line.read p = some l) :
    p = (none, l.instr) := by
  unfold Line.read at h
  split at h <;> first | contradiction | cases Option.some.inj h; rfl

def script (t : Fin 4) : List Line :=
  let pre := [.arrive, .wait]
  if t.val % 2 = 0 then pre ++ [.alloc 1024, .alloc 1024] ++ pre ++ [.free (128 * t.val), .exit]
  else pre ++ pre ++ [.alloc 1028, .exit]

private theorem script_read : ∀ t : Fin 4,
    (((prog.env t).code.drop (prog.env t).entry).take (script t).length).map Line.read =
      (script t).map some := by native_decide

theorem code_at (t : Fin 4) {i : Nat} {l : Line} (h : (script t)[i]? = some l) :
    (prog.env t).code[(prog.env t).entry + i]? = some (none, l.instr) := by
  have hi := (List.getElem?_eq_some_iff.mp h).1
  have hread := congrArg (fun xs : List (Option Line) => xs[i]?) (script_read t)
  simp only [List.getElem?_map, h, Option.map_some, List.getElem?_take_of_lt hi, List.getElem?_drop] at hread
  cases hx : (prog.env t).code[(prog.env t).entry + i]? with
  | none => simp [hx] at hread
  | some x => simpa [hx] using Line.read_correct (by simpa [hx] using hread : Line.read x = some l)

theorem third_site :
    (prog.env 1).code[(prog.env 1).entry + 4]? = some (none, .alloc (.shared 1028) (.imm 256)) ∧
    (prog.env 1).leads = true ∧ (prog.env 1).pair.isSome = true ∧
    (prog.env 1).rank (prog.env 1).window = some 0 :=
  ⟨code_at 1 (l := .alloc 1028) rfl, by native_decide, by native_decide, by native_decide⟩

theorem prefix_pc {t : Fin 4} {rs : List (StepOut Loc)}
    (x : Flow.Tape (prog.env t) rs) {i : Nat} (h : i < rs.length) :
    i < (script t).length ∧ (x.st i).pc = (prog.env t).entry + i := by
  induction i with
  | zero =>
    exact ⟨(show ∀ t : Fin 4, 0 < (script t).length by native_decide) t, congrArg TState.pc x.start⟩
  | succ i ih =>
    obtain ⟨hi, hp⟩ := ih (by omega)
    obtain ⟨l, hs⟩ : ∃ l, (script t)[i]? = some l := ⟨_, List.getElem?_eq_getElem hi⟩
    have hc := code_at t hs
    obtain ⟨_, g, instr, hline, hstep⟩ := Warp.stepFacts
      (x.step (List.getElem?_eq_getElem (show i < rs.length by omega)))
    rw [hp, hc] at hline
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hline).symm
    have hn := hstep.pc (x.fault_free h)
    have hnotExit : l ≠ .exit := by
      rintro rfl
      simp [Line.instr, Warp.nextPc, Guard.eval] at hn
      obtain ⟨_, _, _, he', _⟩ := Warp.stepFacts (x.step (List.getElem?_eq_getElem h))
      rw [← hn, List.getElem?_eq_none (Nat.le_refl _)] at he'
      contradiction
    have hlast : (script t)[(script t).length - 1]? = some .exit :=
      (show ∀ t : Fin 4, (script t)[(script t).length - 1]? = some .exit by native_decide) t
    have hip : i + 1 < (script t).length := by
      by_contra! hle
      have he : i = (script t).length - 1 := by omega
      have he' := hs
      rw [he, hlast] at he'
      exact hnotExit (Option.some.inj he').symm
    have hpc : (x.st (i + 1)).pc = (x.st i).pc + 1 := by
      change Warp.nextPc _ _ none l.instr = _ at hn
      cases l <;> first | exact (hnotExit rfl).elim | simpa [Line.instr, Warp.nextPc, Guard.eval] using hn.symm
    exact ⟨hip, by rw [hpc, hp, Nat.add_assoc]⟩

theorem bounded_runs (runs : Fin 4 → List (StepOut Loc)) (h : prog.Runs runs) :
    ∀ t, (runs t).length ≤ 8 := by
  intro t
  obtain ⟨s, hs⟩ := h.1 t
  obtain ⟨x, _⟩ := Flow.of_run hs
  have hmax := (show ∀ t : Fin 4, (script t).length ≤ 8 by native_decide) t
  by_contra! hLen
  have := (prefix_pc x hLen).1
  omega

private theorem meet_failed_pc {env : Env Reg Loc} {s z s' : TState Reg} {r : StepOut Loc}
    {i : Instr Reg} {n : Nat} {mt : Meet} {rest : List (List (Ev Loc))} {ok : Bool}
    (hz : z.fault = false) (hf : s'.fault = true)
    (h : meetStep env s i n false mt rest (some z) ok = some (r, s')) : s'.pc = s.pc := by
  simp only [meetStep, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at h
  obtain ⟨_, _, _, _, _, _, he⟩ := h
  split at he
  · have hst := (Prod.mk.inj (Option.some.inj he)).2
    rw [← hst] at hf
    simp [hz, TState.adv] at hf
  · exact (congrArg TState.pc (Prod.mk.inj (Option.some.inj he)).2).symm

/-- A cluster barrier line whose step faults leaves the thread at that line. -/
private theorem failed_pc {env : Env Reg Loc} {s s' : TState Reg} {r : StepOut Loc}
    {line : Line} (hk : line = .arrive ∨ line = .wait)
    (hc : env.code[s.pc]? = some (none, line.instr)) (hv : Valid env s r s')
    (hf : s'.fault = true) : s'.pc = s.pc := by
  have hs := hv.fault
  have hstep := hv
  unfold Valid at hstep
  rw [hc] at hstep
  obtain ⟨c, h⟩ := hstep
  have raw : Instr.step env s line.instr c = some (r, s') := by
    simpa [step, Guard.eval, hs] using h
  rcases hk with rfl | rfl
  all_goals
    obtain ⟨mt, v⟩ := c
    simp only [Line.instr, Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at raw
    obtain ⟨_, _, hw⟩ := raw
    exact meet_failed_pc (z := { s with clu := s.clu + 1 }) hs hf hw

private theorem no_cancels : ∀ t : Fin 4, (prog.env t).NoCancel := by
  let ordinary : Instr Reg → Bool := fun i => match i with | .tryCancel .. => false | _ => true
  have hc : ∀ t : Fin 4, (prog.env t).code.all (fun l => ordinary l.2) = true := by native_decide
  intro t g a m cm hm
  exact Bool.false_ne_true (List.all_eq_true.mp (hc t) _ hm)

/-- In any complete run of `prog`, record 4 of CTA 0's second warp is produced by the third request's allocation step. -/
theorem complete_reaches_third (runs : Fin 4 → List (StepOut Loc)) (hc : prog.Complete runs) :
    ∃ (s s' : TState Reg) (r : StepOut Loc)
      (c : Choice (.alloc (.shared 1028 : Src Reg) (.imm 256))),
      (runs 1)[4]? = some r ∧ Instr.step (prog.env 1) s (.alloc (.shared 1028) (.imm 256)) c = some (r, s') := by
  obtain ⟨s, hrun, hexit⟩ := hc.run (hc.not_cancels no_cancels) 1
  obtain ⟨x, hx⟩ := Flow.of_run hrun
  have hreach : 4 < (runs 1).length := by
    by_contra! hshort
    rw [← hx] at hexit
    cases hlen : (runs 1).length with
    | zero =>
      rw [hlen, x.start] at hexit
      have hw := hexit.symm.trans (code_at 1 (i := 0) (l := .arrive) rfl)
      cases hw
    | succ i =>
      have hsmall : i < 4 := by omega
      have hi : i < (runs 1).length := by omega
      have hp := (prefix_pc x hi).2
      have hl : ∃ line, (script 1)[i]? = some line ∧ (line = .arrive ∨ line = .wait) := by
        interval_cases i <;> first | exact ⟨.arrive, rfl, .inl rfl⟩ | exact ⟨.wait, rfl, .inr rfl⟩
      obtain ⟨line, hl, hk⟩ := hl
      have hcode : (prog.env 1).code[(x.st i).pc]? = some (none, line.instr) := hp ▸ code_at 1 hl
      have hvalid := x.step (List.getElem?_eq_getElem hi)
      cases hf : (x.st (i + 1)).fault with
      | true =>
        have hsame := failed_pc hk hcode hvalid hf
        rw [hlen] at hexit
        rw [Exited, hsame, hcode] at hexit
        cases hexit
      | false =>
        obtain ⟨_, _, _, hh, hd⟩ := Warp.stepFacts hvalid
        cases Option.some.inj (hh.symm.trans hcode)
        have hpc : (x.st (i + 1)).pc = (x.st i).pc + 1 := by
          have hn := hd.pc hf
          rcases hk with rfl | rfl <;> simpa [Line.instr, Warp.nextPc, Guard.eval] using hn.symm
        rw [hlen] at hexit
        have hn : ∃ line, (script 1)[i+1]? = some line := by
          exact ⟨_, List.getElem?_eq_getElem (show i+1 < (script 1).length by change i+1 < 6; omega)⟩
        obtain ⟨l, hl'⟩ := hn
        rw [Exited, hpc, hp, Nat.add_assoc] at hexit
        rw [code_at 1 hl'] at hexit
        cases hexit
  have hp := (prefix_pc x hreach).2
  have hv := x.step (List.getElem?_eq_getElem hreach)
  have hf := hv.fault
  unfold Valid at hv
  rw [hp, third_site.1] at hv
  obtain ⟨c, hinstr⟩ := hv
  exact ⟨x.st 4, x.st 5, _, c, List.getElem?_eq_getElem hreach, by simpa [step, Guard.eval, hf] using hinstr⟩

def fullState : TmemState := ⟨(TmemState.init.sizes.set 0 8).set 8 8, 8⟩

def lowHole : TmemState := { fullState with sizes := fullState.sizes.set 0 0 }

def highHole : TmemState := { fullState with sizes := fullState.sizes.set 8 0 }

theorem crossed_free_states :
    Upd.eval (.dealloc 0 8) (.tmem fullState) = some (.tmem lowHole) ∧
    Upd.eval (.dealloc 256 8) (.tmem fullState) = some (.tmem highHole) := by decide

theorem fits_eight {t : TmemState} {b : Nat} (h : t.fits b 8) : b = 0 ∨ b = 8 := by
  simp only [TmemState.fits, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    allocUnits, tmemCols, unitCols] at h
  omega

/-- A positive request has room exactly when the grant's step can choose a fitting base for all its allocators. -/
theorem room_iff (xs : List TmemState) (k : Nat) (hne : xs ≠ []) (hk : 0 < k) :
    Val.commonRoom (xs.map Val.tmem) k = true ↔ ∃ b, (xs.map Val.tmem).all (·.fits b k) = true := by
  simp only [Val.commonRoom, List.any_eq_true, List.mem_range, List.all_map, Function.comp_def,
    List.all_eq_true, Val.fits]
  refine ⟨fun ⟨b, _, hb⟩ => ⟨b, hb⟩, ?_⟩
  rintro ⟨b, hb⟩
  obtain ⟨t, ht⟩ := List.exists_mem_of_ne_nil _ hne
  have h := hb t ht
  simp only [TmemState.fits, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨b, by omega, hb⟩

/-- Guessing base zero would leave this request waiting. The upper half fits both allocators. -/
theorem common_high :
    highHole.fits 0 8 = false ∧ highHole.fits 8 8 = true ∧ TmemState.init.fits 8 8 = true ∧
    Val.commonRoom [.tmem highHole, .tmem TmemState.init] 8 = true := by decide

theorem disjoint_holes : Val.commonRoom [.tmem lowHole, .tmem highHole] 8 = false := by decide

theorem complementary_rooms :
    Cond.eval (.room 8) (.tmem lowHole) = some true ∧
    Cond.eval (.room 8) (.tmem highHole) = some true ∧
    ∀ b, ¬(lowHole.fits b 8 = true ∧ highHole.fits b 8 = true) := by
  refine ⟨by decide, by decide, ?_⟩
  rintro b ⟨hL, hH⟩
  rcases fits_eight hL with rfl | rfl
  · exact (by decide : highHole.fits 0 8 ≠ true) hH
  · exact (by decide : lowHole.fits 8 8 ≠ true) hL

theorem no_common_grant {left right : TmemState}
    (hl : left = fullState ∨ left = lowHole) (hr : right = fullState ∨ right = highHole) :
    ∀ b, ¬(Val.fits (.tmem left) b 8 = true ∧ Val.fits (.tmem right) b 8 = true) := by
  rintro b ⟨hL, hR⟩
  have full_does_not_fit : ∀ b, fullState.fits b 8 ≠ true := by
    intro b hb
    rcases fits_eight hb with rfl | rfl
    · exact (by decide : fullState.fits 0 8 ≠ true) hb
    · exact (by decide : fullState.fits 8 8 ≠ true) hb
  rcases hl with rfl | rfl
  · exact full_does_not_fit b hL
  rcases hr with rfl | rfl
  · exact full_does_not_fit b hR
  exact complementary_rooms.2.2 b ⟨hL, hR⟩

theorem first_two_fill {a b : Nat} {mid : Val}
    (first : Val.fits (.tmem TmemState.init) a 8 = true)
    (update : Upd.eval (.alloc a 8) (.tmem TmemState.init) = some mid)
    (second : Val.fits mid b 8 = true) :
    Upd.eval (.alloc b 8) mid = some (.tmem fullState) := by
  rcases fits_eight first with rfl | rfl
  · have he : mid = .tmem ⟨TmemState.init.sizes.set 0 8, 8⟩ := (Option.some.inj update).symm
    subst mid
    rcases fits_eight second with rfl | rfl
    · exact ((by decide : Val.fits (.tmem ⟨TmemState.init.sizes.set 0 8, 8⟩) 0 8 ≠ true) second).elim
    · decide
  · have he : mid = .tmem ⟨TmemState.init.sizes.set 8 8, 8⟩ := (Option.some.inj update).symm
    subst mid
    rcases fits_eight second with rfl | rfl
    · decide
    · exact ((by decide : Val.fits (.tmem ⟨TmemState.init.sizes.set 8 8, 8⟩) 8 8 ≠ true) second).elim

section Step

variable {R L : Type} [DecidableEq R] [DecidableEq L]

/-- Any leader step that takes both allocator words has a common base in the two values it chose. -/
theorem pair_step_fits (env : Env R L) (s : TState R) (dst : Src R)
    {r : StepOut L} {s' : TState R} (mt : Meet) (v : Val) (b : Nat) (u w w' peer : Val) (blk : Bool)
    (lead : env.leads = true) (paired : env.pair.isSome = true) (rank : env.rank env.window = some 0)
    (take : Instr.step env s (.alloc dst (.imm 256)) (mt, v, b, u, w, w', peer, blk) = some (r, s')) :
    v.fits b 8 = true ∧ peer.fits b 8 = true := by
  simp only [Instr.step, TState.val, show nUnits 256 = some 8 by decide, tcStep, lead,
    paired, rank, Option.any, Nat.zero_mod, Nat.reduceBEq, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
    Option.bind_eq_bind, Option.bind_eq_some_iff, Option.bind_some, Option.pure_def] at take
  obtain ⟨la, _, dst', _, ls, _, sides, hsides, rest, hrest, _⟩ := take
  have hpair : ∃ p, env.pair = some p := Option.isSome_iff_exists.mp paired
  obtain ⟨p, hp⟩ := hpair
  have hcount : sides.length = 2 := by
    simp [Env.sides, hp, rank, Option.bind_eq_bind] at hsides
    rw [← hsides]
    rfl
  simp only [hcount, show (List.take 2 [v, peer]) = [v, peer] by rfl, List.all_cons,
    List.all_nil, Bool.and_true, guard, Option.pure_def] at hrest
  split at hrest
  · simpa using ‹(v.fits b 8 && peer.fits b 8) = true›
  · simp at hrest

theorem third_step_cannot_take (env : Env R L) (s : TState R) (dst : Src R)
    (mt : Meet) (b : Nat) (u w w' : Val) (blk : Bool) (left right : TmemState)
    (lead : env.leads = true) (paired : env.pair.isSome = true) (rank : env.rank env.window = some 0)
    (hl : left = fullState ∨ left = lowHole) (hr : right = fullState ∨ right = highHole) :
    Instr.step env s (.alloc dst (.imm 256)) (mt, .tmem left, b, u, w, w', .tmem right, blk) = none := by
  cases h : Instr.step env s (.alloc dst (.imm 256)) (mt, .tmem left, b, u, w, w', .tmem right, blk) with
  | none => rfl
  | some x => exact (no_common_grant hl hr b (pair_step_fits env s dst mt _ b u w w' _ blk lead paired rank h)).elim

end Step

section History

open Exec

variable {I : Ids} [I.One] {E : Type} {G : Exec I E} {l : I.Loc} {p a : E}

/-- The value read by a singleton allocator update is the value of its coherence predecessor. -/
theorem read_predecessor (h : G.Admitted) (hr : G.Reads a) (hw : G.Writes a)
    (ha : G.fp a = [l]) (hp : G.fp p = [l]) (hobj : (G.wv p).obj = true) (hco : G.co p a)
    (hatom : G.AtomicWith p a ∨ ∀ x, ¬G.co x p)
    (cover : ∀ x, G.Writes x → G.In x l → G.co x a → x = p ∨ G.co x p) :
    G.rv a = G.wv p := by
  have ham : G.In a l := by simp [Exec.In, ha]
  obtain ⟨w, hrf⟩ := h.wf.rf_total a l hr ham
  obtain ⟨hww, _, hwm, _⟩ := h.wf.rf_wf w l a hrf
  obtain ⟨hwa, himmediate⟩ := h.rmw_source hrf hw
  have hwp : w = p := by
    rcases cover w hww hwm hwa with he | hbefore
    · exact he
    rcases hatom with hpa | hn
    · exact (himmediate p hpa ⟨hbefore, hco⟩).elim
    · exact (hn w hbefore).elim
  subst w
  refine h.rv_eq hr (fun loc hloc => ?_) (hp.trans ha.symm) (.inl ⟨hobj, by simp [ha]⟩)
  obtain rfl : loc = l := by simpa [Exec.In, ha] using hloc
  exact hrf

private structure AllocatorRmw (G : Exec I E) (l : I.Loc) (e : E) (upd : Upd) : Prop where
  event : ∃ t r k wait v, G.ev e = .own t r k (.acc ⟨[l], .rmw .weak upd wait v⟩)
  object : upd.obj = true

namespace AllocatorRmw

private theorem fp {e u} (h : AllocatorRmw G l e u) : G.fp e = [l] := by
  obtain ⟨_, _, _, _, _, he⟩ := h.event
  simp [Exec.fp, Ev.fp, he]

private theorem rw {e u} (h : AllocatorRmw G l e u) : G.Reads e ∧ G.Writes e ∧ ¬G.IsInit e := by
  obtain ⟨_, _, _, _, _, he⟩ := h.event
  exact ⟨by simp [Exec.Reads, Exec.acc?, Op.reads, he], by simp [Exec.Writes, Exec.acc?, Op.writes, he],
    not_init_own he⟩

private theorem value {e u} (h : AllocatorRmw G l e u) : G.wv e = (u.eval (G.rv e)).getD (G.rv e) := by
  obtain ⟨_, _, _, _, _, he⟩ := h.event
  simp [Exec.wv, Exec.rv, Exec.acc?, Op.rv?, he]

private theorem atomic {e e' u u'} (h : AllocatorRmw G l e u) (h' : AllocatorRmw G l e' u') :
    G.AtomicWith e e' := by
  obtain ⟨_, _, _, _, _, he⟩ := h.event
  obtain ⟨_, _, _, _, _, he'⟩ := h'.event
  exact AtomicWith.of_obj he he' (by simpa [Op.obj] using h.object) (by simpa [Op.obj] using h'.object)

private theorem reads {e e' u u'} (h : AllocatorRmw G l e u) (h' : AllocatorRmw G l e' u')
    (hadm : G.Admitted) (hobj : (G.wv e').obj = true) (hco : G.co e' e)
    (hc : ∀ x, G.Writes x → G.In x l → G.co x e → x = e' ∨ G.co x e') : G.rv e = G.wv e' :=
  read_predecessor hadm h.rw.1 h.rw.2.1 h.fp h'.fp hobj hco (.inl (h'.atomic h)) hc

end AllocatorRmw

/-- The allocator writes around the third request at one CTA, in an admitted execution. The early free can
fall on either side of the third request. The next cluster barrier puts every later free after it. -/
private structure Requests (G : Exec I E) (l : I.Loc) (z a b f c : E) (baseA baseB baseC free : Nat) : Prop where
  initial : G.ev z = .init l (.tmem TmemState.init)
  first : AllocatorRmw G l a (.alloc baseA 8)
  second : AllocatorRmw G l b (.alloc baseB 8)
  earlyFree : AllocatorRmw G l f (.dealloc free 8)
  third : AllocatorRmw G l c (.alloc baseC 8)
  firstFit : (G.rv a).fits baseA 8 = true
  secondFit : (G.rv b).fits baseB 8 = true
  begins : G.co z a
  next : G.co a b
  beforeFree : G.co b f
  beforeThird : G.co b c
  firstWrites : ∀ x, G.Writes x → G.In x l → G.co x a → x = z
  secondWrites : ∀ x, G.Writes x → G.In x l → G.co x b → x = z ∨ x = a
  earlyWrites : ∀ x, G.Writes x → G.In x l → G.co x f → x = z ∨ x = a ∨ x = b ∨ x = c
  thirdWrites : ∀ x, G.Writes x → G.In x l → G.co x c → x = z ∨ x = a ∨ x = b ∨ x = f

private theorem Requests.inputs {z a b f c : E} {baseA baseB baseC addr : Nat}
    (h : Requests G l z a b f c baseA baseB baseC addr) (hadm : G.Admitted) {hole : TmemState}
    (hf : Upd.eval (.dealloc addr 8) (.tmem fullState) = some (.tmem hole)) :
    G.rv c = .tmem fullState ∨ G.rv c = .tmem hole := by
  have hza := h.begins
  have hab := h.next
  have hmem {e upd} (he : AllocatorRmw G l e upd) : G.In e l := by simp [Exec.In, he.fp]
  have tr {x y e} (hxy : G.co x y) (hye : G.co y e) (hx : G.In x l) (he : G.In e l) : G.co x e :=
    hadm.wf.co_trans _ _ _ hxy hye ⟨l, hx, he⟩
  have hzv : G.wv z = .tmem TmemState.init := by simp [Exec.wv, h.initial]
  have hzf : G.fp z = [l] := by simp [Exec.fp, h.initial]
  have hzm : G.In z l := by simp [Exec.In, hzf]
  have hzfirst : ∀ x, ¬G.co x z := by
    intro x hx
    have hxa := tr hx hza (by
      obtain ⟨_, _, e, hxe, hze⟩ := hadm.wf.co_wf _ _ hx
      have : e = l := by simpa [Exec.In, hzf] using hze
      exact this ▸ hxe) (hmem h.first)
    obtain ⟨hw, _, e, he, hae⟩ := hadm.wf.co_wf _ _ hxa
    have he' : e = l := by simpa [Exec.In, h.first.fp] using hae
    have hzx := h.firstWrites x hw (he' ▸ he) hxa
    exact hadm.wf.co_irrefl z (hzx ▸ hx)
  have hra : G.rv a = .tmem TmemState.init :=
    (read_predecessor hadm h.first.rw.1 h.first.rw.2.1 h.first.fp hzf
      (by simp [hzv, Val.obj]) hza (.inr hzfirst) (fun x hw hm hx => .inl (h.firstWrites x hw hm hx))).trans hzv
  have haVal : ∃ mid : TmemState, Upd.eval (.alloc baseA 8) (.tmem TmemState.init) = some (.tmem mid) := by
    refine ⟨⟨TmemState.init.sizes.set baseA 8, 8⟩, ?_⟩
    rfl
  obtain ⟨mid, haVal⟩ := haVal
  have hwa : G.wv a = .tmem mid := by simp [h.first.value, hra, haVal]
  have hrb : G.rv b = .tmem mid := by
    rw [← hwa]
    refine h.second.reads h.first hadm (by simp [hwa, Val.obj]) hab ?_
    intro x hw hm hx
    rcases h.secondWrites x hw hm hx with rfl | rfl
    · exact .inr hza
    · exact .inl rfl
  have hwb : G.wv b = .tmem fullState := by
    have hA : Val.fits (.tmem TmemState.init) baseA 8 = true := by simpa only [hra] using h.firstFit
    have hB : Val.fits (.tmem mid) baseB 8 = true := by simpa only [hrb] using h.secondFit
    simp [h.second.value, hrb, first_two_fill hA haVal hB]
  have hzb := tr hza hab hzm (hmem h.second)
  have hof : G.co f c → G.wv f = .tmem hole := by
    intro hfc
    have hrf : G.rv f = G.wv b := by
      refine h.earlyFree.reads h.second hadm (by simp [hwb, Val.obj]) h.beforeFree ?_
      intro x hw hm hx
      rcases h.earlyWrites x hw hm hx with rfl | rfl | rfl | rfl
      · exact .inr hzb
      · exact .inr hab
      · exact .inl rfl
      · exact (hadm.co_cycle hx hfc).elim
    rw [h.earlyFree.value, hrf, hwb, hf, Option.getD_some]
  by_cases hfc : G.co f c
  · refine .inr ((h.third.reads h.earlyFree hadm (by simp [hof hfc, Val.obj]) hfc ?_).trans (hof hfc))
    intro x hw hm hx
    rcases h.thirdWrites x hw hm hx with rfl | rfl | rfl | rfl
    · exact .inr (tr hzb h.beforeFree hzm (hmem h.earlyFree))
    · exact .inr (tr hab h.beforeFree (hmem h.first) (hmem h.earlyFree))
    · exact .inr h.beforeFree
    · exact .inl rfl
  · refine .inl ((h.third.reads h.second hadm (by simp [hwb, Val.obj]) h.beforeThird ?_).trans hwb)
    intro x hw hm hx
    rcases h.thirdWrites x hw hm hx with rfl | rfl | rfl | rfl
    · exact .inr hzb
    · exact .inr hab
    · exact .inl rfl
    · exact (hfc hx).elim

end History

section ClusterBarrier

open Exec

variable {I : Ids} [I.One] {E : Type} {G : Exec I E} {l : I.Loc} {q a : E}

/-- Returning from a four-participant cluster barrier observes every release arrival of its round. -/
theorem cluster_barrier_sync (h : G.Admitted) (hc : G.Counted l) {A : Finset E}
    (cover : ∀ e, e ∈ A ↔ G.Arrival l e) (card : A.card ≤ 4)
    {t : I.Th} {r : I.Rec} {k : Nat} {v : Val}
    (wait : G.ev q = .own t r k (.acc ⟨[l], .read (.strong .acquire .cluster) (.wait (.reached 4)) v⟩))
    {ta : I.Th} {ra : I.Rec} {ka : Nat} {va : Val}
    (arrive : G.ev a = .own ta ra ka (.acc ⟨[l], .rmw (.strong (.relaxed, .release) .cluster)
      .rendezvousArrive none va⟩)) (same : G.cluOf a = G.cluOf q) : G.Sync a q := by
  classical
  have ha : a ∈ A := (cover a).2 ⟨_, _, _, _, _, arrive⟩
  obtain ⟨z, hz, hzq, hfull⟩ := hc.source h cover (by decide) wait
  have hno : z ∉ A.filter (G.co · z) := by
    intro he
    exact h.wf.co_irrefl z (Finset.mem_filter.mp he).2
  have hsub : A.filter (G.co · z) ⊆ A.erase z := by
    intro e he
    exact Finset.mem_erase.mpr ⟨fun eq => hno (eq ▸ he), (Finset.mem_filter.mp he).1⟩
  have hcards := Finset.card_erase_of_mem hz
  have hall : A.filter (G.co · z) = A.erase z := Finset.eq_of_subset_of_card_le hsub (by omega)
  have hco : a = z ∨ G.co a z := by
    by_cases eq : a = z
    · exact .inl eq
    have hm : a ∈ A.filter (G.co · z) := by rw [hall]; exact Finset.mem_erase.mpr ⟨eq, ha⟩
    exact .inr (Finset.mem_filter.mp hm).2
  have hwr : G.Writes a := by simp [Exec.Writes, Exec.acc?, arrive, Op.writes]
  have hrel : G.rel a = true := by simp [Exec.rel, Exec.acc?, arrive, Op.rel]
  have hacq : G.acq q = true := by simp [Exec.acq, Exec.acc?, wait, Op.acq]
  have hstrong : G.MorallyStrong a q := MorallyStrong.of_acc arrive wait (.inr ⟨
    by simpa [Exec.ScopeIncludes, Exec.scope?, Exec.acc?, Op.scope?, arrive] using same,
    by simpa [Exec.ScopeIncludes, Exec.scope?, Exec.acc?, Op.scope?, wait] using same.symm⟩)
  obtain ⟨tz, rz, kz, sz, vz, hez⟩ := (cover z).1 hz
  have finalHop : (∃ loc, G.rf z loc q) ∧ G.AtomicWith z q := ⟨⟨l, hzq⟩,
    AtomicWith.of_obj hez wait rfl rfl⟩
  have obs : G.Obs a q := by
    refine .inr ⟨?_, hstrong⟩
    rcases hco with rfl | hco
    · exact .single finalHop
    · have count := CountedFp.of_word h (fun w hw hl => (hc.writes hw hl).imp_right (cover w).2)
        (fun e he => let ⟨te, re, ke, se, ve, he⟩ := (cover e).1 he
          ⟨te, re, ke, se, .rendezvousArrive, ve, he, rfl, by intro v; cases v <;> simp [Upd.eval]⟩)
      exact .tail (count.chain h a ha z hz hco) finalHop
  refine Sync.of_obs obs hrel (heads_own wait rfl fun _ => rfl)
    hacq hstrong ?_
  intro eq
  have hwq : G.Writes q := eq ▸ hwr
  simp [Exec.Writes, Exec.acc?, Op.writes, wait] at hwq

end ClusterBarrier

/-- The third request's step returns none if CTA 0's input is full or has the low hole and CTA 1's input is full or
has the high hole. The two allocator inputs are hypotheses. -/
theorem third_site_cannot_take (s : TState Reg) (mt : Meet) (b : Nat) (u w w' : Val) (blk : Bool)
    (left right : TmemState) (hl : left = fullState ∨ left = lowHole)
    (hr : right = fullState ∨ right = highHole) :
    Instr.step (prog.env 1) s (.alloc (.shared 1028) (.imm 256))
      (mt, .tmem left, b, u, w, w', .tmem right, blk) = none :=
  third_step_cannot_take _ _ _ mt b u w w' blk left right third_site.2.1 third_site.2.2.1 third_site.2.2.2 hl hr

section Progress

variable {I : Ids} [I.One] {E : Type} {G : Exec I E} {D : E → Prop} {e : E}

/-- A cut cannot count just one allocator update of a grant as done. -/
theorem split_not_hang {peer : E} (done : D e) (waiting : ¬D peer) (grant : (G.grant? e).isSome)
    (same : G.grant? peer = G.grant? e) : ¬G.HangAt D := by
  intro hh
  exact waiting (hh.2.2.2.2.1 peer e done grant (by rw [same]))

/-- A missing allocator state cannot witness a failed room test. -/
theorem missing_state {peer : E} {g : (I.Th × I.Rec) × Nat} {H : Exec I {x // D x}}
    (grant : G.grant? e = some g) (same : G.grant? peer = some g)
    (missing : ∀ w l, G.In peer l → H.Writes w → H.In w l →
      ¬(∀ z, H.Writes z → H.In z l → ¬H.co w z)) :
    ¬G.Blocked D H e := by
  intro h
  simp only [Exec.Blocked, grant, Option.elim] at h
  obtain ⟨xs, cover, last, -⟩ := h
  obtain ⟨⟨p, v⟩, hmem, hp⟩ := List.mem_map.mp ((cover peer).mpr (by rw [same]; rfl))
  change p = peer at hp
  subst p
  obtain ⟨a, m, hm, hw, hi, hc⟩ := (last _ hmem).1
  exact missing a m hm hw hi hc

/-- A stopped step guessed base zero. If every allocator holds the upper half free, a grant may
still take that half. This uses the progress test on the grant, including its alternative base. -/
theorem guessed_zero {t : I.Th} {q : I.Rec} {i : Nat} {l : I.Loc} {v : Val} {H : Exec I {x // D x}}
    (he : G.ev e = .own t q i (.acc ⟨[l], .rmw .weak (.alloc 0 8) (some (.wait (.room 8))) v⟩))
    (free : ∀ x, (G.grant? x).map Prod.fst = some (t, q) → ∀ a l, G.In x l → H.Writes a → H.In a l →
      (∀ w, H.Writes w → H.In w l → ¬H.co a w) → H.wv a = .tmem highHole ∨ H.wv a = .tmem TmemState.init) :
    ¬G.Blocked D H e := by
  have ge : G.grant? e = some ((t, q), 8) := by simp [Exec.grant?, he]
  apply Exec.grant_not_blocked ge (show 8 ∈ List.range allocUnits by decide)
  intro x hg a m hm hw hi hc
  rcases free x hg a m hm hw hi hc with h | h
  · exact ⟨_, h, common_high.2.1⟩
  · exact ⟨_, h, common_high.2.2.1⟩

/-- The two updates together fail the grant's room test. Either update witnesses the same failure,
independent of the base and values guessed in the stopped step. -/
theorem complementary_blocked {H : Exec I {x // D x}} {peer : E} {t : I.Th} {q : I.Rec}
    {i j b : Nat} {l r : I.Loc} {v u : Val}
    (he : G.ev e = .own t q i (.acc ⟨[l], .rmw .weak (.alloc b 8) (some (.wait (.room 8))) v⟩))
    (hp : G.ev peer = .own t q j (.acc ⟨[r], .rmw .weak (.alloc b 8) (some (.wait (.room 8))) u⟩))
    (cover : ∀ x, (G.grant? x).map Prod.fst = some (t, q) → x = e ∨ x = peer)
    (leftLast : ∃ a, H.Writes a ∧ H.In a l ∧ (∀ w, H.Writes w → H.In w l → ¬H.co a w) ∧
      H.wv a = .tmem lowHole)
    (rightLast : ∃ a, H.Writes a ∧ H.In a r ∧ (∀ w, H.Writes w → H.In w r → ¬H.co a w) ∧
      (H.wv a = .tmem fullState ∨ H.wv a = .tmem highHole)) :
    G.Blocked D H e ∧ G.Blocked D H peer := by
  have last {x : E} {loc : I.Loc} {a : {x // D x}} {s : TmemState}
      (hx : G.In x loc) (hw : H.Writes a) (hi : H.In a loc)
      (hc : ∀ w, H.Writes w → H.In w loc → ¬H.co a w) (hv : H.wv a = .tmem s) :
      H.Returns (fun w l => G.In x l ∧ H.Writes w ∧ H.In w l ∧
        ∀ w', H.Writes w' → H.In w' l → ¬H.co w w') (G.fp x) (.tmem s) := by
    exact .inl ⟨rfl, a, loc, ⟨hx, hw, hi, hc⟩, hv.symm⟩
  obtain ⟨a, haw, hai, hac, hav⟩ := leftLast
  obtain ⟨c, hcw, hci, hcc, hcv⟩ := rightLast
  obtain ⟨s, hcv, noRoom⟩ : ∃ s, H.wv c = .tmem s ∧ Val.commonRoom [.tmem lowHole, .tmem s] 8 = false := by
    rcases hcv with h | h
    · exact ⟨fullState, h, by decide⟩
    · exact ⟨highHole, h, disjoint_holes⟩
  have ge : G.grant? e = some ((t, q), 8) := by simp [Exec.grant?, he]
  have gp : G.grant? peer = some ((t, q), 8) := by simp [Exec.grant?, hp]
  have blocked (x : E) (hx : G.grant? x = some ((t, q), 8)) : G.Blocked D H x := by
    simp only [Exec.Blocked, hx, Option.elim]
    refine ⟨[(e, .tmem lowHole), (peer, .tmem s)], ?_, ?_, noRoom⟩
    · intro y
      simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]
      exact ⟨by rintro (rfl | rfl) <;> simp [ge, gp], cover y⟩
    · intro y hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · exact ⟨⟨a, l, by simp [Exec.In, Exec.fp, he, Ev.fp], haw, hai, hac⟩,
          last (by simp [Exec.In, Exec.fp, he, Ev.fp]) haw hai hac hav⟩
      · exact ⟨⟨c, r, by simp [Exec.In, Exec.fp, hp, Ev.fp], hcw, hci, hcc⟩,
          last (by simp [Exec.In, Exec.fp, hp, Ev.fp]) hcw hci hcc hcv⟩
  exact ⟨blocked e ge, blocked peer gp⟩

end Progress

section Stall

open Exec

variable {Th Cta Clu L : Type} [DecidableEq Th] [DecidableEq Cta] [DecidableEq Clu] [DecidableEq L]
  [Inhabited Cta] [Inhabited Clu] [Inhabited L] {E : Type} {X : Exec (ids Th Cta Clu L) E}

/-- **The free is the allocator's last write.** In an admitted execution `H` of the events `D` of `X`, where one thread
made two 256-column grants at allocator `l` and then freed base 0 there, and `l` has no other write done but its initial
value, the free is coherence-last at `l` and left `lowHole`: the two grants filled the allocator (each reads its
coherence predecessor, an atomic step of one object), and the free emptied `[0, 256)`. -/
theorem free_last (hro : X.ro = fun a b => a.1 = b.1 ∧ a.2 < b.2) {D : E → Prop} {H : Exec (ids Th Cta Clu L) {e // D e}}
    (hp : X.RestrictsTo D H) (hH : H.Admitted) {l : L} {z a b f : E} {t : Th} {ia ib iF ka kb kf ba bb : Nat}
    {va vb vf : Val}
    (hz : X.ev z = .init l (.tmem TmemState.init))
    (ha : X.ev a = .own t (t, ia) ka (.acc ⟨[l], .rmw .weak (.alloc ba 8) (some (.wait (.room 8))) va⟩))
    (hfa : va.fits ba 8 = true)
    (hb : X.ev b = .own t (t, ib) kb (.acc ⟨[l], .rmw .weak (.alloc bb 8) (some (.wait (.room 8))) vb⟩))
    (hfb : vb.fits bb 8 = true)
    (hf : X.ev f = .own t (t, iF) kf (.acc ⟨[l], .rmw .weak (.dealloc 0 8) none vf⟩))
    (hab : ia < ib) (hbf : ib < iF) (Dz : D z) (Da : D a) (Db : D b) (Df : D f)
    (only : ∀ w, D w → X.Writes w → X.In w l → w = z ∨ w = a ∨ w = b ∨ w = f) :
    H.Writes ⟨f, Df⟩ ∧ H.In ⟨f, Df⟩ l ∧ (∀ w', H.Writes w' → H.In w' l → ¬H.co ⟨f, Df⟩ w') ∧
      H.wv ⟨f, Df⟩ = .tmem lowHole := by
  classical
  let Z : {e // D e} := ⟨z, Dz⟩
  let A : {e // D e} := ⟨a, Da⟩
  let B : {e // D e} := ⟨b, Db⟩
  let F : {e // D e} := ⟨f, Df⟩
  have hro' : H.ro = fun a b => a.1 = b.1 ∧ a.2 < b.2 := hp.2.1.trans hro
  have hA := (hp.own_iff (x := A)).mpr ha
  have hB := (hp.own_iff (x := B)).mpr hb
  have hF := (hp.own_iff (x := F)).mpr hf
  have rA : AllocatorRmw H l A (.alloc ba 8) := ⟨⟨_, _, _, _, _, hA⟩, rfl⟩
  have rB : AllocatorRmw H l B (.alloc bb 8) := ⟨⟨_, _, _, _, _, hB⟩, rfl⟩
  have rF : AllocatorRmw H l F (.dealloc 0 8) := ⟨⟨_, _, _, _, _, hF⟩, rfl⟩
  have hZi : H.IsInit Z := (hp.IsInit Z).2 ⟨_, _, hz⟩
  have hZw : H.Writes Z := (hp.Writes Z).2 (show X.Writes z by simp [Exec.Writes, hz])
  have hZf : H.fp Z = [l] := by rw [(hp.agree Z).1]; show X.fp z = [l]; simp [Exec.fp, hz]
  have hZv : H.wv Z = .tmem TmemState.init := by rw [hp.wv Z]; show X.wv z = _; simp [Exec.wv, hz]
  have inl {x : {e // D e}} (h : H.fp x = [l]) : H.In x l := by simp [Exec.In, h]
  have ov {x y : {e // D e}} (hx : H.fp x = [l]) (hy : H.fp y = [l]) : H.Overlap x y := ⟨l, inl hx, inl hy⟩
  have idx {x y : {e // D e}} {i j kx ky : Nat} {ux uy : Ev L} (hx : X.ev x.1 = .own t (t, i) kx ux)
      (hy : X.ev y.1 = .own t (t, j) ky uy) (hij : i < j) : x ≠ y := fun e => by
    subst e
    obtain ⟨-, h, -, -⟩ := Event.own.inj (hx.symm.trans hy)
    simp only [Prod.mk.injEq, true_and] at h
    omega
  have hneab : A ≠ B := idx ha hb hab
  have hnebf : B ≠ F := idx hb hf hbf
  have coAB : H.co A B := hH.co_of_cause rA.rw.2.1 rB.rw.2.1 (ov rA.fp rB.fp) hneab
    (cause_of_po hro' hA hB (.inl hab))
  have coBF : H.co B F := hH.co_of_cause rB.rw.2.1 rF.rw.2.1 (ov rB.fp rF.fp) hnebf
    (cause_of_po hro' hB hF (.inl hbf))
  have coAF : H.co A F := hH.wf.co_trans _ _ _ coAB coBF (ov rA.fp rF.fp)
  have coZ {x : {e // D e}} (hx : H.Writes x) (hl : H.fp x = [l]) (hn : x ≠ Z) : H.co Z x :=
    hH.wf.co_init Z x hZi hx (ov hZf hl) (Ne.symm hn)
  have hnZa : A ≠ Z := fun e => rA.rw.2.2 (e ▸ hZi)
  have hnZb : B ≠ Z := fun e => rB.rw.2.2 (e ▸ hZi)
  have hnZf : F ≠ Z := fun e => rF.rw.2.2 (e ▸ hZi)
  have coZA := coZ rA.rw.2.1 rA.fp hnZa
  have coZB := coZ rB.rw.2.1 rB.fp hnZb
  -- every write of `l` done is one of the four
  have four : ∀ x : {e // D e}, H.Writes x → H.In x l → x = Z ∨ x = A ∨ x = B ∨ x = F := by
    intro x hw hl
    rcases only x.1 x.2 ((hp.Writes x).1 hw) ((hp.In x l).1 hl) with h | h | h | h
    · exact .inl (Subtype.ext h)
    · exact .inr (.inl (Subtype.ext h))
    · exact .inr (.inr (.inl (Subtype.ext h)))
    · exact .inr (.inr (.inr (Subtype.ext h)))
  have zfirst : ∀ x, ¬H.co x Z := by
    intro x hx
    obtain ⟨hw, -, l', hxl, hzl⟩ := hH.wf.co_wf _ _ hx
    obtain rfl : l' = l := by simpa [Exec.In, hZf] using hzl
    rcases four x hw hxl with rfl | rfl | rfl | rfl
    · exact hH.wf.co_irrefl _ hx
    · exact hH.co_cycle hx coZA
    · exact hH.co_cycle hx coZB
    · exact hH.co_cycle hx (hH.wf.co_trans _ _ _ coZA coAF (ov hZf rF.fp))
  have hra : H.rv A = .tmem TmemState.init :=
    (read_predecessor hH rA.rw.1 rA.rw.2.1 rA.fp hZf (by simp [hZv, Val.obj]) coZA (.inr zfirst)
      (fun x hw hl hx => by
        rcases four x hw hl with rfl | rfl | rfl | rfl
        · exact .inl rfl
        · exact (hH.wf.co_irrefl _ hx).elim
        · exact (hH.co_cycle hx coAB).elim
        · exact (hH.co_cycle hx coAF).elim)).trans hZv
  have hsa : H.rv A = va := by simp [Exec.rv, Exec.acc?, Op.rv?, hA]
  have hva : va = .tmem TmemState.init := hsa.symm.trans hra
  subst hva
  have hwa : H.wv A = .tmem ⟨TmemState.init.sizes.set ba 8, 8⟩ := by
    rw [rA.value, hra]; rfl
  have hrb : H.rv B = H.wv A := rB.reads rA hH (by simp [hwa, Val.obj]) coAB (fun x hw hl hx => by
    rcases four x hw hl with rfl | rfl | rfl | rfl
    · exact .inr coZA
    · exact .inl rfl
    · exact (hH.wf.co_irrefl _ hx).elim
    · exact (hH.co_cycle hx coBF).elim)
  have hsb : H.rv B = vb := by simp [Exec.rv, Exec.acc?, Op.rv?, hB]
  have hvb : vb = .tmem ⟨TmemState.init.sizes.set ba 8, 8⟩ := hsb.symm.trans (hrb.trans hwa)
  subst hvb
  have hwb : H.wv B = .tmem fullState := by
    rw [rB.value, hrb, hwa, first_two_fill (mid := .tmem ⟨TmemState.init.sizes.set ba 8, 8⟩) hfa rfl hfb]; rfl
  have hrf : H.rv F = H.wv B := rF.reads rB hH (by simp [hwb, Val.obj]) coBF (fun x hw hl hx => by
    rcases four x hw hl with rfl | rfl | rfl | rfl
    · exact .inr coZB
    · exact .inr coAB
    · exact .inl rfl
    · exact (hH.wf.co_irrefl _ hx).elim)
  refine ⟨rF.rw.2.1, inl rF.fp, fun w' hw hl hco => ?_, ?_⟩
  · rcases four w' hw hl with rfl | rfl | rfl | rfl
    · exact hH.co_cycle hco (coZ rF.rw.2.1 rF.fp hnZf)
    · exact hH.co_cycle hco coAF
    · exact hH.co_cycle hco coBF
    · exact hH.wf.co_irrefl _ hco
  · rw [rF.value, hrf, hwb, crossed_free_states.1]; rfl

/-- The two successful grants and the free force the low hole. With the other allocator full or
free only in the upper half, both updates of the next grant are blocked. -/
theorem stall_blocked (hro : X.ro = fun a b => a.1 = b.1 ∧ a.2 < b.2) {D : E → Prop}
    {H : Exec (ids Th Cta Clu L) {e // D e}} (hp : X.RestrictsTo D H) (hH : H.Admitted)
    {l r : L} {z a b f c peer : E} {t t' : Th} {q : Th × Nat}
    {ia ib iF ka kb kf kc kp ba bb bc : Nat} {va vb vf vc vp : Val}
    (hc : X.ev c = .own t' q kc (.acc ⟨[l], .rmw .weak (.alloc bc 8) (some (.wait (.room 8))) vc⟩))
    (hpeer : X.ev peer = .own t' q kp (.acc ⟨[r], .rmw .weak (.alloc bc 8) (some (.wait (.room 8))) vp⟩))
    (cover : ∀ x, (X.grant? x).map Prod.fst = some (t', q) → x = c ∨ x = peer)
    (rightLast : ∃ a, H.Writes a ∧ H.In a r ∧ (∀ w, H.Writes w → H.In w r → ¬H.co a w) ∧
      (H.wv a = .tmem fullState ∨ H.wv a = .tmem highHole))
    (hz : X.ev z = .init l (.tmem TmemState.init))
    (ha : X.ev a = .own t (t, ia) ka (.acc ⟨[l], .rmw .weak (.alloc ba 8) (some (.wait (.room 8))) va⟩))
    (hfa : va.fits ba 8 = true)
    (hb : X.ev b = .own t (t, ib) kb (.acc ⟨[l], .rmw .weak (.alloc bb 8) (some (.wait (.room 8))) vb⟩))
    (hfb : vb.fits bb 8 = true)
    (hf : X.ev f = .own t (t, iF) kf (.acc ⟨[l], .rmw .weak (.dealloc 0 8) none vf⟩))
    (hab : ia < ib) (hbf : ib < iF) (Dz : D z) (Da : D a) (Db : D b) (Df : D f)
    (only : ∀ w, D w → X.Writes w → X.In w l → w = z ∨ w = a ∨ w = b ∨ w = f) :
    X.Blocked D H c ∧ X.Blocked D H peer := by
  exact complementary_blocked hc hpeer cover
    ⟨_, free_last hro hp hH hz ha hfa hb hfb hf hab hbf Dz Da Db Df only⟩ rightLast

end Stall

section Decode

/-! Per instruction: which events of a step write CTA 0's allocator. -/

/-- An access writing CTA 0's allocator. -/
def W0 (x : Ev Loc) : Prop := ∃ a, x = .acc a ∧ a.op.writes = true ∧ Loc.alloc 0 ∈ a.fp

/-- Stages none of whose events writes CTA 0's allocator. -/
def Clean (xs : List (List (Ev Loc))) : Prop := ∀ st ∈ xs, ∀ y ∈ st, ¬W0 y

theorem Clean.append {xs ys : List (List (Ev Loc))} (hx : Clean xs) (hy : Clean ys) : Clean (xs ++ ys) := by
  intro st hst y hy'
  rcases List.mem_append.mp hst with h | h
  · exact hx st h y hy'
  · exact hy st h y hy'

theorem Clean.cons {st : List (Ev Loc)} {xs : List (List (Ev Loc))} (hs : ∀ y ∈ st, ¬W0 y) (hx : Clean xs) :
    Clean (st :: xs) := by
  intro st' hst y hy
  rcases List.mem_cons.mp hst with rfl | h
  · exact hs y hy
  · exact hx st' h y hy

theorem Clean.nil : Clean [] := by intro st h; cases h

theorem not_w0_acc {fp : List Loc} {o : Op Empty .thread} (h : Loc.alloc 0 ∉ fp) : ¬W0 (.acc ⟨fp, o⟩) := by
  rintro ⟨a, ha, -, hl⟩
  cases ha
  exact h hl

theorem not_w0_read {fp : List Loc} {s : Strength Rd} {u : Use .thread} {v : Val} : ¬W0 (.acc ⟨fp, .read s u v⟩) := by
  rintro ⟨a, ha, hw, -⟩
  cases ha
  simp [Op.writes] at hw

theorem stage_mem {xs : List (List (Ev Loc))} {k j : Nat} {x : Ev Loc} (h : (xs[k]?).bind (·[j]?) = some x) :
    ∃ st ∈ xs, x ∈ st := by
  obtain ⟨st, hst, hx⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨st, List.mem_of_getElem? hst, List.mem_of_getElem? hx⟩

theorem Clean.none {xs : List (List (Ev Loc))} (hc : Clean xs) {k j : Nat} {x : Ev Loc}
    (h : (xs[k]?).bind (·[j]?) = some x) : ¬W0 x := by
  obtain ⟨st, hst, hx⟩ := stage_mem h
  exact hc st hst x hx

/-- In stages `S ++ P :: M` with `S` and `M` clean, an event writing CTA 0's allocator is in `P`. -/
theorem pick {S M : List (List (Ev Loc))} {P : List (Ev Loc)} {k j : Nat} {x : Ev Loc} (hS : Clean S) (hM : Clean M)
    (h : ((S ++ P :: M)[k]?).bind (·[j]?) = some x) (hx : W0 x) : k = S.length ∧ P[j]? = some x := by
  rcases lt_trichotomy k S.length with hk | rfl | hk
  · rw [List.getElem?_append_left hk] at h
    exact (hS.none h hx).elim
  · rw [List.getElem?_append_right (le_refl _), Nat.sub_self] at h
    exact ⟨rfl, by simpa using h⟩
  · rw [List.getElem?_append_right hk.le] at h
    obtain ⟨n, hn⟩ : ∃ n, k - S.length = n + 1 := ⟨k - S.length - 1, by omega⟩
    rw [hn] at h
    exact (hM.none (by simpa using h) hx).elim

theorem clean_sync {env : Env Reg Loc} {s : TState Reg} {x : Nat} {ord : Bool} {mt : Meet}
    (hmeet : ∀ n, env.meet n ≠ .alloc 0) : Clean (syncEvs env s x ord mt) := by
  have hm : Loc.alloc 0 ∉ [env.meet s.meets] := by simpa using (hmeet s.meets).symm
  refine Clean.cons ?_ (Clean.cons ?_ Clean.nil)
  · intro y hy
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · rintro ⟨a, ha, -⟩; cases ha
    · exact not_w0_acc hm
  · intro y hy
    simp only [List.mem_singleton] at hy
    subst hy
    exact not_w0_read

theorem clean_meetEv {env : Env Reg Loc} {s : TState Reg} {x : Nat} {o : Offers} :
    Clean [[meetEv env s x o]] := by
  refine Clean.cons ?_ Clean.nil
  intro y hy
  simp only [List.mem_singleton] at hy
  subst hy
  rintro ⟨a, ha, -⟩; cases ha

/-- The leader's write at CTA 0 and the positions of both updates waiting for room. -/
private theorem leader_facts {env : Env Reg Loc} {s s' : TState Reg} {dst : Nat} {r : StepOut Loc}
    {c : Choice (.alloc (.shared dst) (.imm 256) : Instr Reg)}
    (h : Instr.step env s (.alloc (.shared dst) (.imm 256)) c = some (r, s'))
    (lead : env.leads = true) (hpair : env.pair = some (pairOf K 0)) (rank : env.rank env.window = some 0)
    (halloc : env.alloc = some (.alloc 0)) (hmeet : ∀ n, env.meet n ≠ .alloc 0)
    (hbytes : ∀ a ls, env.bytes (.sp .shared) 4 4 a = some ls → Loc.alloc 0 ∉ ls)
    (hloc : ∀ a l, env.locate (.sp .tmem) 1 a = some l → ∃ x y, l = .cell 0 x y) :
    (r.unit = [] ∧ (s'.fault = false → ∃ b v, (r.own[2]?).bind (·[0]?) =
        some (.acc ⟨[.alloc 0], .rmw .weak (.alloc b 8) (some (.wait (.room 8))) v⟩) ∧ v.fits b 8 = true) ∧
    ∀ k j x, (r.own[k]?).bind (·[j]?) = some x → W0 x →
      k = 2 ∧ j = 0 ∧ ∃ b v, x = .acc ⟨[.alloc 0], .rmw .weak (.alloc b 8) (some (.wait (.room 8))) v⟩ ∧
        v.fits b 8 = true) ∧
    ∀ k j fp sem base n val,
      (0, k, j, Ev.acc ⟨fp, .rmw sem (.alloc base n) (some (.wait (.room 8))) val⟩) ∈ positions [r] →
        (k = 2 ∨ k = 3) ∧ j = 0 := by
  obtain ⟨mt, v, b, u, w, w', pv, blk⟩ := c
  simp only [Instr.step, TState.val, show nUnits 256 = some 8 by decide, halloc, hpair, rank,
    Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff] at h
  obtain ⟨by', hby, ss, hss, h⟩ := h
  simp only [Env.sides, hpair, rank, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq,
    List.map_cons, List.map_nil, Nat.zero_mod, beq_self_eq_true, ↓reduceIte] at hss
  subst hss
  obtain ⟨rs, hrs, h⟩ := tcStep_cases h
  simp only [lead, ↓reduceIte, Option.isSome_some, Option.any_some, Bool.true_and, Nat.zero_mod,
    Nat.reduceBEq, Bool.false_eq_true, List.length_cons, List.length_nil, Nat.reduceAdd,
    List.take_succ_cons, List.take_zero, Option.bind_eq_some_iff] at hrs
  obtain ⟨_, hg, ls, hls, cs, hcs, hrs⟩ := hrs
  simp [List.mapM_cons, pairOf, peerCta, K_facts, -PTX.vol] at hls
  subst hls
  have hfit : v.fits b 8 = true := by
    simp only [guard] at hg
    split at hg
    · simp_all
    · cases hg
  -- the cells are cells
  have hcells : Loc.alloc 0 ∉ cs.flatten := by
    intro hm
    obtain ⟨l, hl, hin⟩ := List.mem_flatten.mp hm
    obtain ⟨side, hside, hsome⟩ := mapM_mem hcs l hl
    obtain ⟨sp, hsp, hmap⟩ := Option.bind_eq_some_iff.mp hsome
    obtain ⟨l', hl', htm⟩ := mapM_mem hmap _ hin
    obtain ⟨a, -, hloc'⟩ := mapM_mem hsp l' hl'
    obtain ⟨x, y, rfl⟩ := hloc a l' hloc'
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hside
    rcases hside with rfl | rfl
    · cases htm
    · simp [pairOf, peerCta, K_facts] at htm
  have hmine : Loc.alloc 0 ∉ by' := hbytes _ _ hby
  have hm : Loc.alloc 0 ∉ [env.meet s.meets] := by simpa using (hmeet s.meets).symm
  have hh : Loc.alloc 0 ∉ [(pairOf K 0).hand] := by simp [pairOf]
  simp only [Option.pure_def, Option.some.injEq, List.zip_cons_cons, List.zip_nil_right, List.map_cons,
    List.map_nil, Option.toList_some, List.cons_append, List.nil_append, List.singleton_append] at hrs
  subst hrs
  let M : List (List (Ev Loc)) := [[.acc ⟨[.alloc 1], .rmw .weak (.alloc b 8) (some (.wait (.room 8))) pv⟩],
      [.acc ⟨cs.flatten, .rmw .weak (.alloc b 8) none u⟩],
      [.acc ⟨[(pairOf K 0).hand], .read (.strong .relaxed .cluster) (.wait (.cmp .eq 8 false 0 false)) (.num 0)⟩],
      [.acc ⟨[(pairOf K 0).hand], .write (.strong .relaxed .cluster) (b + 1)⟩],
      [.acc ⟨by', .write .weak (unitCols * b)⟩]] ++
      ((if blk = true then
        [[.acc ⟨[(pairOf K 0).hand], .read (.strong .relaxed .cluster) (.wait (.cmp .eq 8 false 0 false)) (.num 0)⟩]]
        else []) ++
      [[.acc ⟨[env.meet s.meets], .rmw .weak .rendezvousArrive none w⟩]]) ++
      [[.acc ⟨[env.meet s.meets], .read .weak (.wait (.reached (env.peers + 1))) w'⟩]]
  have hrest : Clean M := by
    have one {fp : List Loc} {o : Op Empty .thread} (hf : Loc.alloc 0 ∉ fp) : ∀ y ∈ [Ev.acc ⟨fp, o⟩], ¬W0 y := by
      intro y hy; simp only [List.mem_singleton] at hy; subst hy; exact not_w0_acc hf
    refine Clean.append (Clean.append ?_ (Clean.append ?_ ?_)) ?_
    · exact Clean.cons (one (by simp)) (Clean.cons (one hcells) (Clean.cons (one hh)
        (Clean.cons (one hh) (Clean.cons (one hmine) Clean.nil))))
    · split
      · exact Clean.cons (one hh) Clean.nil
      · exact Clean.nil
    · exact Clean.cons (one hm) Clean.nil
    · exact Clean.cons (one hm) Clean.nil
  rcases h with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
  · refine ⟨⟨rfl, ?_, ?_⟩, ?_⟩
    · intro _
      exact ⟨b, v, by simp [syncEvs], hfit⟩
    · intro k j x hx hw
      have hx' : ((syncEvs env s (Nat.pair 256 (env.window + dst)) false mt ++
          [.acc ⟨[.alloc 0], .rmw .weak (.alloc b 8) (some (.wait (.room 8))) v⟩] :: M)[k]?).bind (·[j]?) = some x := by
        cases blk <;> simpa [M] using hx
      obtain ⟨hk, hj⟩ := pick (clean_sync hmeet) hrest hx' hw
      have hlen : (syncEvs env s (Nat.pair 256 (env.window + dst)) false mt).length = 2 := rfl
      rcases j with _ | j
      · exact ⟨hk.trans hlen, rfl, b, v, by simpa using hj.symm, hfit⟩
      · simp at hj
    · intro k j fp sem base n val hpos
      cases blk <;> simp [positions, posFrom, List.zipIdx_cons, syncEvs, meetEv] at hpos <;>
        rcases hpos with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;> decide
  · refine ⟨⟨rfl, fun h => (by simp at h), fun k j x hx hw => (clean_meetEv.none hx hw).elim⟩, ?_⟩
    intro k j fp sem base n val hpos
    simp [positions, posFrom, List.zipIdx_cons, meetEv] at hpos

/-- **The leader's 256-column grant** writes CTA 0's allocator once, at its third stage, the update waiting for room
whose value read fits the base it takes. -/
theorem leader_w0 {env : Env Reg Loc} {s s' : TState Reg} {dst : Nat} {r : StepOut Loc}
    {c : Choice (.alloc (.shared dst) (.imm 256) : Instr Reg)}
    (h : Instr.step env s (.alloc (.shared dst) (.imm 256)) c = some (r, s'))
    (lead : env.leads = true) (hpair : env.pair = some (pairOf K 0)) (rank : env.rank env.window = some 0)
    (halloc : env.alloc = some (.alloc 0)) (hmeet : ∀ n, env.meet n ≠ .alloc 0)
    (hbytes : ∀ a ls, env.bytes (.sp .shared) 4 4 a = some ls → Loc.alloc 0 ∉ ls)
    (hloc : ∀ a l, env.locate (.sp .tmem) 1 a = some l → ∃ x y, l = .cell 0 x y) :
    r.unit = [] ∧ (s'.fault = false → ∃ b v, (r.own[2]?).bind (·[0]?) =
        some (.acc ⟨[.alloc 0], .rmw .weak (.alloc b 8) (some (.wait (.room 8))) v⟩) ∧ v.fits b 8 = true) ∧
    ∀ k j x, (r.own[k]?).bind (·[j]?) = some x → W0 x →
      k = 2 ∧ j = 0 ∧ ∃ b v, x = .acc ⟨[.alloc 0], .rmw .weak (.alloc b 8) (some (.wait (.room 8))) v⟩ ∧
        v.fits b 8 = true :=
  (leader_facts h lead hpair rank halloc hmeet hbytes hloc).1

/-- **The follower's 256-column call** writes no allocator: it waits for the hand-over byte, stores the address and
empties the byte. -/
theorem follower_clean {env : Env Reg Loc} {s s' : TState Reg} {dst : Nat} {r : StepOut Loc}
    {c : Choice (.alloc (.shared dst) (.imm 256) : Instr Reg)}
    (h : Instr.step env s (.alloc (.shared dst) (.imm 256)) c = some (r, s'))
    (hpair : env.pair = some (pairOf K 1)) (rank : env.rank env.window = some 1)
    (hmeet : ∀ n, env.meet n ≠ .alloc 0)
    (hbytes : ∀ a ls, env.bytes (.sp .shared) 4 4 a = some ls → Loc.alloc 0 ∉ ls) : r.unit = [] ∧ Clean r.own := by
  obtain ⟨mt, v, b, u, w, w', pv, blk⟩ := c
  simp only [Instr.step, TState.val, show nUnits 256 = some 8 by decide, hpair, rank,
    Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff] at h
  obtain ⟨la, hla, by', hby, ss, hss, h⟩ := h
  obtain ⟨rs, hrs, h⟩ := tcStep_cases h
  have hmine : Loc.alloc 0 ∉ by' := hbytes _ _ hby
  have hm : Loc.alloc 0 ∉ [env.meet s.meets] := by simpa using (hmeet s.meets).symm
  have hh : Loc.alloc 0 ∉ [(pairOf K 1).hand] := by simp [pairOf]
  have one {fp : List Loc} {o : Op Empty .thread} (hf : Loc.alloc 0 ∉ fp) : ∀ y ∈ [Ev.acc ⟨fp, o⟩], ¬W0 y := by
    intro y hy; simp only [List.mem_singleton] at hy; subst hy; exact not_w0_acc hf
  have hrs' : Clean rs := by
    by_cases hl : env.leads = true
    · simp only [hl, ↓reduceIte, Option.isSome_some, Option.any_some, Bool.true_and,
        Nat.one_mod, Nat.reduceBEq] at hrs
      simp only [Option.pure_def, Option.some.injEq, Option.toList_some, List.map_cons, List.map_nil,
        List.cons_append, List.nil_append] at hrs
      subst hrs
      exact Clean.cons (one hh) (Clean.cons (one hmine) (Clean.cons (one hh) (Clean.cons (one hm) Clean.nil)))
    · simp only [hl, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hrs
      subst hrs
      exact Clean.nil
  rcases h with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩
  · exact ⟨rfl, (clean_sync hmeet).append (hrs'.append (Clean.cons (one hm) Clean.nil))⟩
  · exact ⟨rfl, clean_meetEv⟩

/-- **A free of 256 columns at `base`** writes its own CTA's allocator once, at its third stage; the peer wait reads. -/
theorem free_w0 {env : Env Reg Loc} {s s' : TState Reg} {base : Nat} {la : Loc} {r : StepOut Loc}
    {c : Choice (.dealloc (.imm base) (.imm 256) : Instr Reg)}
    (h : Instr.step env s (.dealloc (.imm base) (.imm 256)) c = some (r, s'))
    (lead : env.leads = true) (halloc : env.alloc = some la) (hmeet : ∀ n, env.meet n ≠ .alloc 0)
    (hloc : ∀ a l, env.locate (.sp .tmem) 1 a = some l → l ≠ .alloc 0) :
    r.unit = [] ∧ (s'.fault = false → ∃ v, (r.own[2]?).bind (·[0]?) = some (.acc ⟨[la], .rmw .weak (.dealloc base 8) none v⟩)) ∧
    ∀ k j x, (r.own[k]?).bind (·[j]?) = some x → W0 x →
      la = .alloc 0 ∧ k = 2 ∧ j = 0 ∧ ∃ v, x = .acc ⟨[la], .rmw .weak (.dealloc base 8) none v⟩ := by
  obtain ⟨mt, v, u, w, blk⟩ := c
  simp only [Instr.step, TState.val, show nUnits 256 = some 8 by decide, halloc,
    Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff] at h
  obtain ⟨rs, hrs, h⟩ := tcStep_cases h
  simp only [lead, ↓reduceIte, Option.bind_eq_some_iff] at hrs
  obtain ⟨cs, hcs, hrs⟩ := hrs
  simp only [Option.pure_def, Option.some.injEq] at hrs
  subst hrs
  have hcells : Loc.alloc 0 ∉ cs := by
    intro hm
    obtain ⟨a, -, hl⟩ := mapM_mem hcs _ hm
    exact hloc a _ hl rfl
  have hm : Loc.alloc 0 ∉ [env.meet s.meets] := by simpa using (hmeet s.meets).symm
  have hpw : Clean (env.peerWait la blk (.freed base 8) w) := by
    intro st hst y hy
    simp only [Env.peerWait] at hst
    split at hst
    · simp at hst
      obtain ⟨p, -, rfl⟩ := hst
      simp only [List.mem_singleton] at hy
      subst hy
      exact not_w0_read
    · cases hst
  rcases h with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
  · refine ⟨rfl, ?_, ?_⟩
    · intro _
      exact ⟨v, by simp [syncEvs]⟩
    · intro k j x hx hw
      obtain ⟨hk, hj⟩ := pick (clean_sync hmeet) hpw (by simpa using hx) hw
      rcases j with _ | _ | j
      · simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
        subst hj
        obtain ⟨a, ha, -, hl⟩ := hw
        cases ha
        simp only [List.mem_singleton] at hl
        exact ⟨hl.symm, hk, rfl, v, rfl⟩
      · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hj
        subst hj
        exact (not_w0_acc hcells hw).elim
      · simp at hj
  · exact ⟨rfl, fun h => (by simp at h), fun k j x hx hw => (clean_meetEv.none hx hw).elim⟩

/-- A cluster barrier's arrival or wait writes no allocator. -/
theorem barrier_clean {env : Env Reg Loc} {s s' : TState Reg} {r : StepOut Loc} {i : Instr Reg}
    (hi : i = .cluArrive .release ∨ i = .cluWait) {c : Choice i}
    (h : Instr.step env s i c = some (r, s'))
    (hmeet : ∀ n, env.meet n ≠ .alloc 0) (hround : ∀ m, env.round m ≠ .alloc 0) : r.unit = [] ∧ Clean r.own := by
  have hr : Loc.alloc 0 ∉ [env.round (s.clu / 2)] := by simpa using (hround _).symm
  rcases hi with rfl | rfl
  all_goals
    obtain ⟨mt, u⟩ := c
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, -, h⟩ := h
    rcases meetStep_cases h with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩
    · refine ⟨rfl, (clean_sync hmeet).append (Clean.cons ?_ Clean.nil)⟩
      intro y hy
      simp only [List.mem_singleton] at hy
      subst hy
      exact not_w0_acc hr
    · exact ⟨rfl, clean_meetEv⟩

theorem exit_clean {env : Env Reg Loc} {s s' : TState Reg} {r : StepOut Loc} {c : Choice (.exit : Instr Reg)}
    (h : Instr.step env s .exit c = some (r, s')) : r.unit = [] ∧ Clean r.own := by
  simp only [Instr.step, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, -⟩ := h
  refine ⟨rfl, Clean.cons ?_ Clean.nil⟩
  intro y hy
  simp only [List.mem_singleton] at hy
  subst hy
  rintro ⟨a, ha, -⟩; cases ha

end Decode

section Program

/-! The stall on the program: the premises of `stall_blocked` decoded from the runs. -/

/-- No rendezvous word is an allocator. -/
theorem meet_ne (t : Fin 4) (n : Nat) : (prog.env t).meet n ≠ .alloc 0 := by
  intro h; rw [(layout t).2.1] at h; cases h

/-- No cluster barrier word is an allocator. -/
theorem round_ne (t : Fin 4) (m : Nat) : (prog.env t).round m ≠ .alloc 0 := by
  intro h; rw [(layout t).2.2.1] at h; cases h

/-- A shared address names a variable's byte, no allocator. -/
theorem shared_ne (t : Fin 4) {a : Nat} {l : Loc} (h : (prog.env t).locate (.sp .shared) 1 a = some l) :
    l ≠ .alloc 0 := by
  rw [(layout t).1] at h
  simp only [Vars.locateIn] at h
  split at h
  · simp only [Vars.locate] at h
    obtain ⟨v, -, hv⟩ := List.exists_of_findSome?_eq_some h
    split at hv
    · simp only [Option.some.injEq] at hv
      subst hv
      intro h'; cases h'
    · cases hv
  · cases h

/-- No shared word is an allocator. -/
theorem bytes_ne (t : Fin 4) : ∀ a ls, (prog.env t).bytes (.sp .shared) 4 4 a = some ls → Loc.alloc 0 ∉ ls := by
  intro a ls h hm
  simp only [Env.bytes, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, -, h⟩ := h
  obtain ⟨j, -, hj⟩ := mapM_mem h _ hm
  exact shared_ne t hj rfl

/-- A Tensor Memory address names a cell of the thread's own CTA. -/
theorem tmem_cell (t : Fin 4) {a : Nat} {l : Loc} (h : (prog.env t).locate (.sp .tmem) 1 a = some l) :
    ∃ x y, l = .cell (t.val / 2) x y := by
  rw [(layout t).1] at h
  simp only [Vars.locateIn] at h
  split at h
  · exact ⟨_, _, (Option.some.inj h).symm⟩
  · cases h

/-- Each thread leads its warp's collective calls (one lane per warp). -/
theorem leads_all : ∀ t : Fin 4, (prog.env t).leads = true := by native_decide

/-- A thread's rank in its CTA pair is its CTA's. -/
theorem rank_all : ∀ t : Fin 4, (prog.env t).rank (prog.env t).window = some (t.val / 2) := by native_decide

/-- **What a record writes at CTA 0's allocator.** A record of the program's runs starts no unit; only the even
CTA's first warp's two grants and its free (records 2, 3, 6) and its second warp's request (record 4) write CTA 0's
allocator, each at stage 2, event 0; and a grant of the first warp whose step did not fault took a base its read value
fits. -/
theorem rec_facts {runs : Fin 4 → List (StepOut Loc)} (hr : prog.Runs runs) (t : Fin 4) {i : Nat}
    {r : StepOut Loc} (hi : (runs t)[i]? = some r) :
    r.unit = [] ∧
    (∀ k j x, (r.own[k]?).bind (·[j]?) = some x → W0 x →
      k = 2 ∧ j = 0 ∧ ((t = 0 ∧ (i = 2 ∨ i = 3 ∨ i = 6)) ∨ (t = 1 ∧ i = 4))) ∧
    (t = 0 → (i = 2 ∨ i = 3) → i + 1 < (runs t).length → ∃ b v, (r.own[2]?).bind (·[0]?) =
      some (.acc ⟨[.alloc 0], .rmw .weak (.alloc b 8) (some (.wait (.room 8))) v⟩) ∧ v.fits b 8 = true) := by
  obtain ⟨s, hs⟩ := hr.1 t
  obtain ⟨x, -⟩ := Flow.of_run hs
  have hlt : i < (runs t).length := (List.getElem?_eq_some_iff.mp hi).1
  obtain ⟨hil, hpc⟩ := prefix_pc x hlt
  obtain ⟨l, hl⟩ : ∃ l, (script t)[i]? = some l := ⟨_, List.getElem?_eq_getElem hil⟩
  have hv := x.step hi
  have hf := hv.fault
  unfold Valid at hv
  rw [hpc, code_at t hl] at hv
  obtain ⟨c, hstep⟩ := hv
  have h : Instr.step (prog.env t) (x.st i) l.instr c = some (r, x.st (i + 1)) := by
    simpa [step, Guard.eval, hf] using hstep
  have hff : i + 1 < (runs t).length → (x.st (i + 1)).fault = false := fun h => x.fault_free h
  have hm := meet_ne t
  have hro := round_ne t
  have hb := bytes_ne t
  have hal := (layout t).2.2.2.1
  have hpa := (layout t).2.2.2.2
  have hle := leads_all t
  have hrk := rank_all t
  have hcell : ∀ a l, (prog.env t).locate (.sp .tmem) 1 a = some l → ∃ x y, l = .cell (t.val / 2) x y :=
    fun a l h => tmem_cell t h
  have hcell' : ∀ a l, (prog.env t).locate (.sp .tmem) 1 a = some l → l ≠ .alloc 0 := fun a l h => by
    obtain ⟨_, _, rfl⟩ := tmem_cell t h
    intro h'; cases h'
  clear hstep hpc hf
  generalize hT : t.val / 2 = T at hpa hrk hal hcell
  fin_cases t <;> (rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i) <;> simp [script] at hl <;> subst hl <;>
    simp at hT <;> subst hT
  all_goals first
    | (have hh := barrier_clean (h := h) (.inl rfl) hm hro
       obtain ⟨hu, hc⟩ := hh
       exact ⟨hu, fun k j x hx hw => (hc.none hx hw).elim, fun h1 h2 => by first | omega | exact absurd h1 (by decide)⟩)
    | (have hh := barrier_clean (h := h) (.inr rfl) hm hro
       obtain ⟨hu, hc⟩ := hh
       exact ⟨hu, fun k j x hx hw => (hc.none hx hw).elim, fun h1 h2 => by first | omega | exact absurd h1 (by decide)⟩)
    | (have hh := exit_clean h
       obtain ⟨hu, hc⟩ := hh
       exact ⟨hu, fun k j x hx hw => (hc.none hx hw).elim, fun h1 h2 => by omega⟩)
    | (have hh := follower_clean h hpa hrk hm hb
       obtain ⟨hu, hc⟩ := hh
       exact ⟨hu, fun k j x hx hw => (hc.none hx hw).elim, fun h1 h2 => by first | omega | exact absurd h1 (by decide)⟩)
    | (have hh := free_w0 h hle hal hm hcell'
       obtain ⟨hu, hex, hcl⟩ := hh
       exact ⟨hu, fun k j x hx hw => by
           first
           | exact ⟨(hcl k j x hx hw).2.1, (hcl k j x hx hw).2.2.1, by decide⟩
           | exact absurd (hcl k j x hx hw).1 (by decide),
         fun h1 h2 => by omega⟩)

    | (have hh := leader_w0 h hle hpa hrk hal hm hb hcell
       obtain ⟨hu, hex, hcl⟩ := hh
       exact ⟨hu, fun k j x hx hw => ⟨(hcl k j x hx hw).1, (hcl k j x hx hw).2.1, by decide⟩,
         fun _ _ hlen => hex (hff hlen)⟩)

end Program

#print axioms room_iff
#print axioms common_high
#print axioms disjoint_holes
#print axioms finds_hang
#print axioms complementary_rooms
#print axioms first_two_fill
#print axioms crossed_free_states
#print axioms third_site
#print axioms bounded_runs
#print axioms complete_reaches_third
#print axioms no_common_grant
#print axioms pair_step_fits
#print axioms third_step_cannot_take
#print axioms read_predecessor
#print axioms cluster_barrier_sync
#print axioms third_site_cannot_take
#print axioms split_not_hang
#print axioms missing_state
#print axioms guessed_zero
#print axioms complementary_blocked
#print axioms free_last
#print axioms stall_blocked
#print axioms leader_w0
#print axioms follower_clean
#print axioms free_w0
#print axioms barrier_clean
#print axioms rec_facts

end Lachesis.PairRoom

namespace Lachesis.PairRoom.Cut

open Front

/-! ## A paired request stopped after its rendezvous

One lane in the even CTA requests 32 columns. In the first two tests the odd CTA has the upper
half free, and the even CTA has the lower or upper half free. The stopped step guesses base
zero on two empty allocators in both runs. -/

def request : Instr Reg := .alloc (.imm 0) (.imm 32)

/-- The address goes to four shared bytes. For this small check the cells of each CTA all name
one place. The grant is pending in the paired cuts. In the unpaired example below the first
grant reads the initial unheld value there. -/
def lane : Env Reg Loc where
  code := [(none, request)]
  tid := 0
  locate
    | .sp .shared, _, a => some (.byte "dst" (some (0, none)) a)
    | .sp .tmem, _, _ => some (.cell 0 0 0)
    | _, _, _ => none
  mapa a q := if q = 0 then some a else none
  wgLanes := 1
  ctaSize := 32
  cluSize := 1
  bar := Loc.bar 0
  round := Loc.cround 0
  meet := Loc.meet 0 0
  alloc := some (.alloc 0)
  pair := some (pairOf K 0)

def P (left right : TmemState) : Prog (Fin 1) Nat Nat Loc Reg where
  env _ := lane
  cta _ := 0
  clu := K.clu
  init
    | .alloc 0 => .tmem left
    | .alloc 1 => .tmem right
    | l => l.init (fun _ _ => .leftover) (fun _ _ => .leftover)
  space := Vars.spaceOf ⟨[]⟩
  home := Loc.home
  answer _ := some none

/-- Sending the peer update back to the local allocator violates the launch premise. -/
theorem same_allocator :
    ¬({ P highHole highHole with env := fun _ =>
      { lane with pair := some { pairOf K 0 with peer := some } } } : Prog (Fin 1) Nat Nat Loc Reg).Launch := by
  intro h
  have ne : some (Loc.alloc 0) ≠ some (Loc.alloc 0) := (h 0).2.2.1
  exact ne rfl

def ins : Offers := fun q => if q = 0 then some ⟨0, Nat.pair 32 0⟩ else none

def pick (left : TmemState) : Pick Reg :=
  ⟨request, ((ins, .arrived 0, .arrived 1), .tmem left, 0, .unheld,
    .arrived 1, .arrived 2, .tmem TmemState.init, false)⟩

/-- The lane arrives on the empty word and reads its own arrival. -/
def w : Cert.Witness (Fin 1) Loc Reg where
  steps _ := [pick TmemState.init]
  rf := [(.init (.meet 0 0 0), .meet 0 0 0, .own 0 0 0 1),
    (.own 0 0 0 1, .meet 0 0 0, .own 0 0 1 0)]
  co := [(.init (.meet 0 0 0), .own 0 0 0 1)]
  sc := []

/-- All initial values, the meeting, the arrival and its wait. -/
def done : List (Name (Fin 1) Loc) :=
  (w.xs (Cert.runsIn (w.tab (P lowHole highHole)))).locs.map Name.init ++
    [.own 0 0 0 0, .own 0 0 0 1, .own 0 0 1 0]

def vals (left right : TmemState) : List (Name (Fin 1) Loc × Val) :=
  [(.own 0 0 2 0, .tmem left), (.own 0 0 3 0, .tmem right)]

/-- The request hangs despite each CTA having room for 32 columns. -/
theorem hangs : (P lowHole highHole).Hangs :=
  Cert.hangs_of (w := w) (done := done) (vals := vals lowHole highHole) (by native_decide)

/-- If both upper halves are free the certificate fails. The guessed base still fails on both
allocators, but base 8 fits both. -/
theorem common : highHole.fits 0 1 = false ∧ highHole.fits 8 1 = true ∧
    w.hangs (P highHole highHole) done (vals highHole highHole) = false := by native_decide

/-- Each allocator has only its initial write done. It suffices to check a common base on
all done writes, whatever coherence order the execution of the cut gives them. -/
private theorem room_at_eight {I : Ids} [I.One] {E : Type} {G : Exec I E} {D : E → Prop}
    (g : (I.Th × I.Rec) × Nat)
    (grant : ∀ b, G.WaitsAt D b → G.grant? b = some g)
    (room : ∀ x, (G.grant? x).map Prod.fst = some g.1 → ∀ a l, D a → G.In x l → G.Writes a → G.In a l →
      (match G.wv a with | .tmem s => s.fits 8 g.2 | _ => false) = true) : ¬G.HangAt D := by
  intro hh
  have waiting := hh.held
  obtain ⟨-, -, -, ⟨e, he, hn⟩, -, H, hr, -, blocked⟩ := hh
  obtain ⟨b, hb, -⟩ := waiting e he hn
  refine Exec.grant_not_blocked (grant b hb) (show 8 ∈ List.range allocUnits by decide) ?_ (blocked b hb trivial)
  intro x hx a l hm hw hi _
  rw [hr.wv]
  have fit := room x hx a.val l a.property hm ((hr.Writes a).mp hw) ((hr.In a l).mp hi)
  cases hv : G.wv a.val <;> rw [hv] at fit <;> first | cases fit | exact ⟨_, rfl, fit⟩

/-- The execution the checker tests cannot hang at this cut, for any candidate values.
The step guesses zero and the two initial writes allow base 8. -/
theorem common_cut : ¬(w.G (P highHole highHole)).HangAt (Cert.doneIn _ done) :=
  @room_at_eight _ ⟨rfl⟩ _ _ _ ((0, (0, 0)), 1) (by native_decide) (by native_decide)

/-- Even with the first CTA full, the checker needs a last value for the second update. -/
theorem missing :
    w.hangs (P fullState highHole) done (vals fullState highHole) = true ∧
    w.hangs (P fullState highHole) done [(.own 0 0 2 0, .tmem fullState)] = false := by native_decide

/-- The peer's last write is present, but an arrival count cannot answer a request for space. -/
theorem malformed_peer : ({ P highHole highHole with
    init := fun (l : Loc) => if l = Loc.alloc 1 then .arrived 0 else (P highHole highHole).init l } :
      Prog (Fin 1) Nat Nat Loc Reg).Hangs :=
  Cert.hangs_of (w := w) (done := done)
    (vals := [(.own 0 0 2 0, .tmem highHole), (.own 0 0 3 0, .arrived 0)]) (by native_decide)

/-- A proposed split grant. The first CTA takes unit zero from its low hole, reading the
initial state. The second CTA is full. -/
def half : Cert.Witness (Fin 1) Loc Reg where
  steps _ := [pick lowHole]
  rf := (.init (.alloc 0), .alloc 0, .own 0 0 2 0) :: w.rf
  co := (.init (.alloc 0), .own 0 0 2 0) :: w.co
  sc := []

/-- The cut before the grant passes. The cut after only the first allocator update fails
even though the second still has no room. -/
theorem split_grant :
    half.hangs (P lowHole fullState) done (vals lowHole fullState) = true ∧
    half.hangs (P lowHole fullState) (.own 0 0 2 0 :: done)
      [(.own 0 0 2 0, (Upd.eval (.alloc 0 1) (.tmem lowHole)).getD .leftover),
       (.own 0 0 3 0, .tmem fullState)] = false := by native_decide

#print axioms same_allocator
#print axioms hangs
#print axioms common
#print axioms common_cut
#print axioms missing
#print axioms malformed_peer
#print axioms split_grant

/-! ## Two requests by one warp

One unpaired lane allocates the last unit. Its next request of
the very same size must be able to wait with the first one done.
The two updates belong to different records of the same thread. -/

private def lastFree : TmemState := ⟨0 :: List.replicate (allocUnits - 1) 1, 1⟩

private def twice : Prog (Fin 1) Nat Nat Loc Reg := { P lastFree highHole with
  env := fun _ => { lane with pair := none, code := [(none, request), (none, request)] } }

private def repeatGrant : Cert.Witness (Fin 1) Loc Reg where
  steps _ := [pick lastFree, ⟨request, ((fun q => if q = 0 then some ⟨1, Nat.pair 32 0⟩ else none,
    .arrived 0, .arrived 1), .tmem TmemState.init, 0, .unheld, .arrived 1, .arrived 2,
    .tmem TmemState.init, false)⟩]
  rf := w.rf ++ [(.init (.alloc 0), .alloc 0, .own 0 0 2 0),
    (.init (.cell 0 0 0), .cell 0 0 0, .own 0 0 3 0),
    (.own 0 0 0 1, .meet 0 0 0, .own 0 0 5 0), (.own 0 0 5 0, .meet 0 0 0, .own 0 0 6 0),
    (.init (.meet 0 0 1), .meet 0 0 1, .own 0 1 0 1), (.own 0 1 0 1, .meet 0 0 1, .own 0 1 1 0)]
  co := w.co ++ [(.init (.alloc 0), .own 0 0 2 0), (.init (.cell 0 0 0), .own 0 0 3 0),
    (.init (.meet 0 0 0), .own 0 0 5 0), (.own 0 0 0 1, .own 0 0 5 0), (.init (.meet 0 0 1), .own 0 1 0 1)]
    ++ (List.range 4).map fun i => (.init (.byte "dst" (some (0, none)) i), .own 0 0 4 0)
  sc := []

private def past : List (Name (Fin 1) Loc) :=
  (repeatGrant.xs (Cert.runsIn (repeatGrant.tab twice))).locs.map Name.init ++
    [.own 0 0 0 0, .own 0 0 0 1, .own 0 0 1 0, .own 0 0 2 0, .own 0 0 3 0, .own 0 0 4 0,
     .own 0 0 5 0, .own 0 0 6 0, .own 0 1 0 0, .own 0 1 0 1, .own 0 1 1 0]

theorem second_waits : twice.Hangs :=
  Cert.hangs_of (w := repeatGrant) (done := past)
    (vals := [(.own 0 1 2 0, (Upd.eval (.alloc 0 1) (.tmem lastFree)).getD .leftover)]) (by native_decide)

#print axioms second_waits

end Lachesis.PairRoom.Cut
