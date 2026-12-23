import Model.Step
import Front.Decode
import Tools.Search

/-! # Warp instances decided on single steps of the thread step

Each rule the warp instances add to the thread step, decided on one step of one lane (`Instr.step`, `step`) against an
instance given by hand, as `Prog.Met` would read it off the runs, its record read as events (a wait's `Cond.reached`, a
CTA barrier arrival's `Upd.bar`, an exit's record its exit alone); each wrong reading the rule could plausibly have fails one
of the statements (named in its doc). The front end's address windows (`Front/Decode.lean`) are decided on one variable; the
proxy-fence rows are decided on the checker on events (`Rows.lean`). -/

namespace Lachesis.Warp

open Lachesis Lachesis.Front

/-- One instruction at pc 0 for the lane of `%tid.x` `t`; registers `Fin 3`; one CTA of six threads, lanes 0–5 of
warp 0 (its CTA barrier's count 32, its one warp's). -/
def envW (t : Nat) (i : Instr (Fin 3)) : Env (Fin 3) Nat :=
  { code := [(none, i), (none, .exit)], tid := t, locate := fun _ _ _ => none, wgLanes := 63, ctaSize := 32, cluSize := 6,
    round := fun m => m, bar := fun _ => 100, meet := fun k => 200 + k }

/-- An instance: the lanes present and their offers. -/
def inst (l : List (Nat × Offer)) : Offers := fun k => l.lookup k.val

/-- A meeting at instance `i`, its arrival and its wait reading no arrivals (a step reads no value of the word). -/
def met (i : Offers) : Meet := (i, .arrived 0, .arrived 0)

/-- The registers `d`, `p` after lane `t`'s step on choice `c`, or `none` where it has no step. -/
def regsAfter (t : Nat) (i : Instr (Fin 3)) (c : Choice i) : Option (Option Nat × Option Nat) :=
  (Instr.step (envW t i) {} i c).map fun (_, s) => (s.regs 0, s.regs 1)

/-- The fault flag after lane `t`'s step, and how many events its record holds. -/
def faultAfter (t : Nat) (i : Instr (Fin 3)) (c : Choice i) : Option (Bool × Nat) :=
  (Instr.step (envW t i) {} i c).map fun (r, s) => (s.fault, r.size)

/-- In the launch of lanes 0–5, lane 0 may report lanes 0 and 5. It cannot report lane 6 or omit itself
(S:28517–28524). -/
theorem activemask_bounds : regsAfter 0 (.activemask 0) 33 = some (some 33, none) ∧
    regsAfter 0 (.activemask 0) 65 = none ∧ regsAfter 0 (.activemask 0) 32 = none := by decide

/-! ## `shfl.sync` (S:17333–17338, S:17361–17390) -/

/-- `shfl.sync.idx d|p, 5, 3, 31, full` on lane 0, lane 3 offering 7: `d` is lane 3's operand, `p` set. Wrong
reading separated: a lane reads its own operand (5). -/
theorem shfl_source : regsAfter 0 (.shfl .idx 0 1 (.imm 5) (.imm 3) (.imm 31) (.imm full))
    (met (inst [(0, ⟨0, 5⟩), (3, ⟨0, 7⟩)])) = some (some 7, some 1) := by decide

/-- The same with lane 3 offering nothing (a lane outside the mask; an exited one never lets the wait answer, D-EX):
the rendezvous, then the fault (D-SH). Wrong readings separated: an absent source reads 0, the own operand or any
value, the lane proceeding. -/
theorem shfl_absent : faultAfter 0 (.shfl .idx 0 1 (.imm 5) (.imm 3) (.imm 31) (.imm full)) (met (inst [(0, ⟨0, 5⟩)])) =
    some (true, 3) := by decide

/-- `shfl.sync.up d|p, 5, 1, 0, full` on lane 0: the source is out of range, `d` is the lane's own operand, `p` clear
(S:17383–17390). Wrong reading separated: an out-of-range source read as an absent one (a fault). -/
theorem shfl_up_out : regsAfter 0 (.shfl .up 0 1 (.imm 5) (.imm 1) (.imm 0) (.imm full))
    (met (inst [(0, ⟨0, 5⟩)])) = some (some 5, some 0) := by decide

/-- Lane 2 shuffles up one place. The source must meet the clamp even when the subtraction does not
underflow (S:17377–17390). Checking only underflow or using `minLane` would accept lane 1 both times. -/
theorem shfl_up_clamp :
    let read := fun c => regsAfter 2 (.shfl .up 0 1 (.imm 5) (.imm 1) (.imm c) (.imm full))
      (met (inst [(1, ⟨0, 7⟩), (2, ⟨0, 5⟩)]))
    read 1 = some (some 7, some 1) ∧ read 2 = some (some 5, some 0) := by decide

/-- The high bits of `c` select two-lane segments (S:17364–17390). Lane 2 takes the low bit
of index 5 within its own segment. Reducing the clamp to zero excludes lane 3. -/
theorem shfl_idx_segment :
    let read := fun c => regsAfter 2 (.shfl .idx 0 1 (.imm 5) (.imm 5) (.imm c) (.imm full))
      (met (inst [(2, ⟨0, 5⟩), (3, ⟨0, 7⟩)]))
    read 0x1e01 = some (some 7, some 1) ∧ read 0x1e00 = some (some 5, some 0) := by decide

/-! ## The meeting's checks (D-WARP: `MeetOk`, `Instr.mask`) -/

/-- Lane 0's `shfl.sync` on the state `{ regs := m in register 2 }`, its mask register 2. -/
def maskStep (m : Nat) : Option Bool :=
  (Instr.step (envW 0 (.shfl .idx 0 1 (.imm 5) (.imm 1) (.imm 31) (.reg 2))) { regs := fun r => if r = 2 then some m else none }
    (.shfl .idx 0 1 (.imm 5) (.imm 1) (.imm 31) (.reg 2)) (met (inst [(0, ⟨0, 5⟩), (1, ⟨0, 6⟩)]))).map (·.2.fault)

/-- A membermask in a register holding the full warp: the step, no fault. -/
theorem mask_full : maskStep full = some false := by decide

/-- A membermask holding `3`, lanes 0 and 1 (every lane present in the instance), and one holding `2`, which leaves
lane 0 out: no step either way, undefined (D-WARP). Wrong readings separated: a partial mask taken as the lanes to wait
for (the layer before: a step on `3`), or checked only for the executing lane's bit (a step on `3`, a fault on `2`). -/
theorem mask_partial : maskStep 3 = none ∧ maskStep 2 = none := by decide

/-- A `shfl.sync` meeting a lane at another line: the meeting alone, then the fault. Wrong reading separated: only an
`.aligned` instance holds one line (the layer before: no fault). -/
theorem shfl_two_sites : faultAfter 0 (.shfl .idx 0 1 (.imm 5) (.imm 1) (.imm 31) (.imm full))
    (met (inst [(0, ⟨0, 5⟩), (1, ⟨7, 6⟩)])) = some (true, 1) := by decide

/-- `barrier.sync 0` meeting a lane at another line: the fault, the same for `bar.sync` and `barrier.sync`, aligned or
not (`.aligned` is no field of `Instr.bar`). Wrong reading separated: a barrier's lanes meet by name across lines (the
layer before, for `barrier.sync`). -/
theorem bar_two_sites : faultAfter 0 (.bar (.imm 0) (.imm 0) .sync) (met (inst [(0, ⟨0, 0⟩), (1, ⟨7, 0⟩)]), .num 0, .num 0) =
    some (true, 1) := by decide

/-- `bar.sync 0` with both lanes at its line: no fault; the warp's rendezvous (meeting, arrival, wait), then the barrier
word's arrival and wait. -/
theorem bar_one_site : faultAfter 0 (.bar (.imm 0) (.imm 0) .sync) (met (inst [(0, ⟨0, 0⟩), (1, ⟨0, 0⟩)]), .num 0, .num 0) =
    some (false, 5) := by decide

/-! ## `elect.sync` (S:28680–28683) and `vote.sync` (S:28388–28419) -/

/-- Lanes 2 and 5 present, lane 2 (the lowest) offering leader 2: lane 5 learns the leader 2 and is not it, whatever
it offers itself. Wrong reading separated: each lane elects itself. -/
theorem elect_other : regsAfter 5 (.elect 0 1 (.imm full)) (met (inst [(2, ⟨0, 2⟩), (5, ⟨0, 5⟩)]), 5) = some (some 2, some 0) := by
  decide

/-- Lane 2 is the leader. -/
theorem elect_self : regsAfter 2 (.elect 0 1 (.imm full)) (met (inst [(2, ⟨0, 2⟩), (5, ⟨0, 5⟩)]), 2) = some (some 2, some 1) := by
  decide

/-- Lane 2 offering leader 5: lane 5 is elected (S:28688–28689 names no rule). Wrong reading separated: the lowest lane
is always the leader. -/
theorem elect_higher : regsAfter 5 (.elect 0 1 (.imm full)) (met (inst [(2, ⟨0, 5⟩), (5, ⟨0, 5⟩)]), 5) = some (some 5, some 1) := by
  decide

/-- A leader offered that the launch does not hold (lane 7): no step on that choice. -/
theorem elect_absent : regsAfter 2 (.elect 0 1 (.imm full)) (met (inst [(2, ⟨0, 7⟩)]), 7) = none := by decide

/-- Lane 1 of a two-lane warp (`lanes = 3`) on the three-line body of
`litmus/collectives/elect-then-shfl-vs-elect-two-sites-bad`, at its second `elect.sync` (line 2) after a shared first
`elect.sync` (line 0) elected lane 0 (`elected = some 0`, `meets = 1`). -/
def lane1Env : Env (Fin 4) Nat :=
  { code := [(none, .elect 1 2 (.imm full)), (none, .shfl .idx 3 0 (.imm 7) (.imm 0) (.imm 31) (.imm full)),
             (none, .elect 3 2 (.imm full)), (none, .exit)],
    tid := 1, locate := fun _ _ _ => none, wgLanes := 3, ctaSize := 32, cluSize := 2,
    round := fun m => m, bar := fun _ => 100, meet := fun k => 200 + k }

def lane1At2 : TState (Fin 4) := { pc := 2, meets := 1, elected := some 0 }

/-- After a shared `elect.sync` fixes `elected = some 0`, lane 1's second `elect.sync` at line 2 meeting lane 0's
`shfl.sync` at line 1 offering 7 (`litmus/collectives/elect-then-shfl-vs-elect-two-sites-bad`): the step exists on lane
1's own offer 0, emits the meeting alone (`r.size = 1`) and faults (`MeetOk`, D-WARP), leaving lane 1 not exited with no
valid step (`Prog.Undefined`). Wrong reading separated: checking `s.elected` against the lowest lane's offer `l = 7`
before `MeetOk` (`guard (s.elected = none ∨ s.elected = some l)`), which gives `none` for every `x`. -/
theorem elect_two_sites :
    (step lane1Env lane1At2 none (.elect 3 2 (.imm full)) (met (inst [(0, ⟨1, 7⟩), (1, ⟨2, 0⟩)]), 0)).map
      (fun (r, s) => (s.fault, r.size)) = some (true, 1) ∧
    ¬Exited lane1Env { lane1At2 with fault := true } ∧
    ∀ r s', ¬Valid lane1Env { lane1At2 with fault := true } r s' := by
  refine ⟨by decide, by simp [Exited, lane1Env, lane1At2], fun r s' hv => ?_⟩
  simp [Valid, lane1Env, lane1At2, step] at hv

/-- Control (`litmus/collectives/elect-then-elect-shared-site-clean`): both lanes meet at the shared second `elect.sync`
at line 2 offering the first election's leader 0: no fault, the rendezvous (`r.size = 3`), and leader 0 kept (`d = 0`,
`p = 0`, `elected = some 0`). Wrong readings separated: faulting whenever `s.elected.isSome`, or comparing `s.elected`
with `env.lane`. -/
theorem elect_same_site :
    (step lane1Env lane1At2 none (.elect 3 2 (.imm full)) (met (inst [(0, ⟨2, 0⟩), (1, ⟨2, 0⟩)]), 0)).map
      (fun (r, s) => (s.fault, r.size, s.regs 3, s.regs 2, s.elected)) =
      some (false, 3, some 0, some 0, some 0) := by decide

/-- With `elected = some 0`, lane 1 cannot offer another live lane `1` at a later `elect.sync` (S:28688–28689), whether
lane 0 offers `1` or `0`. Wrong readings separated: dropping the `s.elected` guard (the first steps and re-elects `1`),
and gating `s.elected = some l` on `!MeetOk` (`guard (!MeetOk s mt.1 ∨ s.elected = none ∨ s.elected = some l)`, under
which the second steps with lane 1 offering `1 ≠ 0` because `l = 0`). -/
theorem elect_other_offer :
    Instr.step lane1Env lane1At2 (.elect 3 2 (.imm full)) (met (inst [(0, ⟨2, 1⟩), (1, ⟨2, 1⟩)]), 1) = none ∧
    Instr.step lane1Env lane1At2 (.elect 3 2 (.imm full)) (met (inst [(0, ⟨2, 0⟩), (1, ⟨2, 1⟩)]), 1) = none := by
  decide

/-- `vote.sync.ballot` over lanes 0, 1 and 4 with predicates 1, 0, 1: bits 0 and 4. Wrong reading separated: the
ballot counts absent lanes or reads the lane's own predicate alone. -/
theorem ballot : regsAfter 0 (.vote .ballot 0 (.imm 1) false (.imm full))
    (met (inst [(0, ⟨0, 1⟩), (1, ⟨0, 0⟩), (4, ⟨0, 1⟩)])) =
    some (some 17, none) := by decide

/-- `vote.sync.all` over the same: false, lane 1's predicate is 0. -/
theorem vote_all : regsAfter 0 (.vote .all 0 (.imm 1) false (.imm full))
    (met (inst [(0, ⟨0, 1⟩), (1, ⟨0, 0⟩), (4, ⟨0, 1⟩)])) =
    some (some 0, none) := by decide

/-- `redux.sync.add.u32` over lanes 0, 1 and 4 offering 10, 20 and `2^32 - 1`: their sum truncated to 32 bits, 29
(S:28573). Wrong readings separated: the sum untruncated, the lane's own value. -/
theorem redux_add : regsAfter 0 (.redux (.add 32) 0 0 (.imm 10) (.imm full))
    (met (inst [(0, ⟨0, 10⟩), (1, ⟨0, 20⟩), (4, ⟨0, 2 ^ 32 - 1⟩)])) =
    some (some 29, none) := by decide

/-- `redux.sync.min.s32` over 1 and `-1` gives `-1` (`0xffffffff`); `.min.u32` over the same, 1. Wrong reading
separated: `.s32` compared unsigned. -/
theorem redux_min_signed : regsAfter 0 (.redux (.min 32 true) (2 ^ 31 - 1) 0 (.imm 1) (.imm full))
      (met (inst [(0, ⟨0, 1⟩), (1, ⟨0, 2 ^ 32 - 1⟩)])) = some (some (2 ^ 32 - 1), none) ∧
    regsAfter 0 (.redux (.min 32 false) (2 ^ 32 - 1) 0 (.imm 1) (.imm full))
      (met (inst [(0, ⟨0, 1⟩), (1, ⟨0, 2 ^ 32 - 1⟩)])) = some (some 1, none) := by decide

/-! ## Barriers on the instance -/

/-- The count the wait of `bar.warp.sync full` waits for: the lanes the launch holds (`Env.peers`, S:26852–26854),
whoever the instance holds. -/
def warpWait (i : Offers) : Option (List Nat) :=
  (Instr.step (envW 0 (.barWarp (.imm full))) {} (.barWarp (.imm full)) (met i)).map fun (r, _) =>
    r.own.flatten.filterMap fun e => match e with
      | .acc ⟨_, .read _ (.wait (.reached k)) _⟩ => some k
      | _ => none

/-- Lanes 0 and 1 present of the six launched: 6. Wrong readings separated: the count is the instance's lanes (2), or
the mask's population (32). -/
theorem warp_sync_both : warpWait (inst [(0, {}), (1, {})]) = some [6] := by decide

/-- With lane 1 exited (absent from the instance) the wait still counts 6, so it never answers (D-EX). -/
theorem warp_sync_one : warpWait (inst [(0, {})]) = some [6] := by decide

/-- A counted barrier's arrival (`bar.sync 1, 64`) with lanes 0–5 launched: lane 0 (the lowest) adds 27, each other
lane 1: the warp's 32 (T895), whoever the instance holds (`weight`). Wrong readings separated: each lane adds 1 (a warp of six lanes
counting 6); the instance's lanes fixing the weight (lane 0 adding 31 with two present). -/
def added (t : Nat) (i : Offers) : Option Nat :=
  (Instr.step (envW t (.bar (.imm 1) (.imm 64) .sync)) {} (.bar (.imm 1) (.imm 64) .sync)
    (met i, .bar ⟨[], 0, (0, none), 0⟩, .bar ⟨[0], 0, (0, none), 0⟩)).bind
    fun (r, _) => r.own.flatten.findSome? fun e => match e with
      | .acc ⟨_, .rmw _ (.bar _ _ _ n) _ _⟩ => some n
      | _ => none

theorem count_leader : added 0 (inst [(0, { arg := 1 }), (1, { arg := 1 })]) = some 27 := by decide

theorem count_other : added 1 (inst [(0, { arg := 1 }), (1, { arg := 1 })]) = some 1 := by decide

/-! ## Exits and the cluster barrier -/

/-- An exiting lane that met one `shfl.sync.idx` instance of the two its warp reaches meets nothing: its record is its
exit alone; its mates' second instance never completes (D-EX, decided in `Ends.lean`). Wrong reading separated: an exit
meets the instances it has not reached, offering nothing. -/
theorem exit_alone : (Instr.step (envW 0 .exit) { meets := 1 } .exit
    ()).map (·.1) = some ⟨[[.exit]], []⟩ := by decide

/-- A second `barrier.cluster.arrive` before a wait has no step (D-CW, S:26918–26919), whatever the warp meetings
before it. Wrong reading separated: the cluster barrier's round read off the warp's meeting count. -/
theorem clu_arrive_twice : (Instr.step (envW 0 (.cluArrive .release)) { clu := 1 }
    (.cluArrive .release) (met (inst [(0, {})]), .num 0)).isNone = true := by decide

/-- A `barrier.cluster.wait` with no arrival before it has no step. -/
theorem clu_wait_first : (Instr.step (envW 0 .cluWait) {} .cluWait (met (inst [(0, {})]), .num 0)).isNone
    =
    true := by decide

/-- After one arrival, the wait steps. -/
theorem clu_wait_after : (Instr.step (envW 0 .cluWait) { clu := 1, meets := 5 } .cluWait
    (met (inst [(0, {})]), .num 0)).isSome = true := by decide

/-! ## The shared windows (`Front/Decode.lean`) -/

/-- One shared variable `t` of 16 bytes at 1024, a cluster of two CTAs. -/
def V : Vars := ⟨[{ name := "t", space := .shared, base := 1024, size := 16, align := 16 }]⟩

/-- A grid of one cluster of two CTAs along `x`. -/
def K2 : Clusters := ⟨(2, 1, 1), (2, 1, 1)⟩

/-- `mapa` of `t` to rank 1 from rank 0: the rank in bits 24–31 (T941, `mapa-address-rank-in-bits-24`). Wrong
reading separated: rank `r` at `(r + 1)·2^24`. -/
theorem mapa_rank1 : mapaOf 2 1024 1 = some (2 ^ 24 + 1024) := by decide

/-- That address through `.shared::cluster` from CTA 0 reaches CTA 1's byte 0; through `.shared` (`::cta`) nothing
(S:3283–3288, `hunt7-v3-ld-shared-cta-of-peer-address`). Wrong reading separated: the window is ignored. -/
theorem cluster_peer : V.locateIn K2 0 0 .cluster 4 (2 ^ 24 + 1024) = some (.byte "t" (some (1, none)) 0) := by decide

theorem cta_peer : V.locateIn K2 0 0 (.sp .shared) 4 (2 ^ 24 + 1024) = none := by decide

/-- CTA 1's own `t` is at `2^24 + 1024` (T941: a CTA's own shared address carries its rank): its operand's value
(`Src.shared`). Wrong reading separated: every CTA's variable at one address, which makes a rank-0 address ambiguous. -/
theorem own_address : TState.val { envW 0 .exit with window := 2 ^ 24 } {} (.shared 1024) = some (2 ^ 24 + 1024) := by
  decide

/-- From CTA 1, `mapa` to rank 0 gives `1024`: through `.shared::cluster` CTA 0's bytes, through `.shared` (`::cta`)
nothing (`hunt2/h2`: S:20553, `mapa` gives an address in CTA b). -/
theorem mapa_rank0 : mapaOf 2 (2 ^ 24 + 1024) 0 = some 1024 := by decide

theorem cluster_rank0 : V.locateIn K2 1 0 .cluster 4 1028 = some (.byte "t" (some (0, none)) 4) := by decide

theorem cta_rank0 : V.locateIn K2 1 0 (.sp .shared) 4 1028 = none := by decide

/-- Through `.shared` (`::cta`), CTA 1's own byte 4 at its own address. -/
theorem cta_own : V.locateIn K2 1 0 (.sp .shared) 4 (2 ^ 24 + 1028) = some (.byte "t" (some (1, none)) 4) := by decide

/-- `mapa` of a global address (`2^32` and above, T941's windows below it) or of a rank-2 address in a cluster of two:
none, so the program is undefined there (S:20546–20547: `a` holds a valid shared memory address; hunt4 `m2`, `m3`).
Wrong reading separated: `a`'s offset kept whatever lies above it. -/
theorem mapa_global : mapaOf 2 (2 ^ 32 + 1024) 0 = none := by decide

theorem mapa_rank_out : mapaOf 2 (2 * 2 ^ 24 + 1024) 0 = none := by decide

/-! ## A failed guard -/

/-- A state whose predicate register `%r2` holds 0. -/
def sP : TState (Fin 3) := { regs := fun r => if r = 2 then some 0 else none }

/-- `@%r2 bar.sync 0` (or `barrier.sync 0`: one instruction here) with `%r2` false: on to the next line with no event,
joining nothing, so mates that execute the barrier wait for the lane, a hang (S:26734–26737 calls that undefined;
`Ends.guard_false_split_hangs`), and a guard false for all is fine (`Ends.guard_false_uniform`). Wrong reading
separated: a skipped `.aligned` barrier undefined (D-AG of the layer before, hunt3 `b1`). -/
theorem guard_skipped : (step (envW 0 (.bar (.imm 0) (.imm 0) .sync)) sP (some (2, true)) (.bar (.imm 0) (.imm 0) .sync)
    (met (inst []), .num 0, .num 0)).map (fun (r, s) => (r.size, s.pc)) = some (0, 1) := by decide

#print axioms shfl_source
#print axioms shfl_absent
#print axioms shfl_up_out
#print axioms shfl_up_clamp
#print axioms shfl_idx_segment
#print axioms mask_full
#print axioms mask_partial
#print axioms shfl_two_sites
#print axioms bar_two_sites
#print axioms bar_one_site
#print axioms elect_other
#print axioms elect_self
#print axioms elect_higher
#print axioms elect_absent
#print axioms elect_two_sites
#print axioms elect_same_site
#print axioms elect_other_offer
#print axioms ballot
#print axioms vote_all
#print axioms redux_add
#print axioms redux_min_signed
#print axioms warp_sync_both
#print axioms warp_sync_one
#print axioms count_leader
#print axioms count_other
#print axioms exit_alone
#print axioms clu_arrive_twice
#print axioms clu_wait_first
#print axioms clu_wait_after
#print axioms mapa_rank1
#print axioms cluster_peer
#print axioms cta_peer
#print axioms own_address
#print axioms mapa_rank0
#print axioms cluster_rank0
#print axioms cta_rank0
#print axioms cta_own
#print axioms mapa_global
#print axioms mapa_rank_out
#print axioms guard_skipped

end Lachesis.Warp
