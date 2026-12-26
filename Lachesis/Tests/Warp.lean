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
  { code := [(none, i), (none, .exit)], tid := t, locate := fun _ _ _ => none, wgLanes := 63, ctaSize := 32, cluSize := 6, leader := fun _ => 0, policy := cachePolicies.contains,
    round := fun m => m, bar := fun _ => 100, meet := fun m k => 200 + Nat.pair m k }

/-- An instance: the lanes present and their offers. -/
def inst (l : List (Nat × Offer)) : Offers := fun k => l.lookup k.val

/-- A meeting at instance `i`, its arrival and its wait reading no arrivals (a step reads no value of the word). -/
def met (i : Offers) : Told := .all (.arrived 0) i

/-- The registers `d`, `p` after lane `t`'s step on what it is told, picking `n`, or `none` where it has no step. -/
def regsAfter (t : Nat) (i : Instr (Fin 3)) (told : Told := .all) (n : Nat := 0) : Option (Option Nat × Option Nat) :=
  (Instr.step (envW t i) {} told (.all n) i).map fun (_, s) => (s.regs 0, s.regs 1)

/-- Whether lane `t`'s step says that its line failed, and how many events its record holds, the failure among them. -/
def failsAfter (t : Nat) (i : Instr (Fin 3)) (told : Told) : Option (Bool × Nat) :=
  (Instr.step (envW t i) {} told .all i).map fun (r, _) => (r.fails, r.size)

/-- In the launch of lanes 0–5, lane 0 may report lanes 0 and 5. It cannot report lane 6 or omit itself
(S:28517–28524). -/
theorem activemask_bounds : regsAfter 0 (.activemask 0) (n := 33) = some (some 33, none) ∧
    regsAfter 0 (.activemask 0) (n := 65) = none ∧ regsAfter 0 (.activemask 0) (n := 32) = none := by decide

/-! ## `shfl.sync` (S:17333–17338, S:17361–17390) -/

/-- `shfl.sync.idx d|p, 5, 3, 31, full` on lane 0, lane 3 offering 7: `d` is lane 3's operand, `p` set. Wrong
reading separated: a lane reads its own operand (5). -/
theorem shfl_source : regsAfter 0 (.shfl .idx 0 1 (.imm 5) (.imm 3) (.imm 31) (.imm full))
    (met (inst [(0, ⟨0, 5⟩), (3, ⟨0, 7⟩)])) = some (some 7, some 1) := by decide

/-- The same with lane 3 offering nothing (a lane outside the mask; an exited one never lets the wait answer, D-EX):
the rendezvous, then the failure (D-SH). Wrong readings separated: an absent source reads 0, the own operand or any
value, the lane proceeding. -/
theorem shfl_absent : failsAfter 0 (.shfl .idx 0 1 (.imm 5) (.imm 3) (.imm 31) (.imm full)) (met (inst [(0, ⟨0, 5⟩)])) =
    some (true, 4) := by decide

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
    (met (inst [(0, ⟨0, 5⟩), (1, ⟨0, 6⟩)])) .all (.shfl .idx 0 1 (.imm 5) (.imm 1) (.imm 31) (.reg 2))).map (·.1.fails)

/-- A membermask in a register holding the full warp: the step, no failure. -/
theorem mask_full : maskStep full = some false := by decide

/-- A membermask holding `3`, lanes 0 and 1 of the six launched: the step, no failure. One holding `2`, which leaves lane
0 out: no step, undefined (S:17351). Wrong readings separated: only the full mask has a step (the layer before: no step
on `3`), or the executing lane's bit unchecked (a step on `2`). -/
theorem mask_partial : maskStep 3 = some false ∧ maskStep 2 = none := by decide

/-- The word at which lane `t`, `n` meetings made, meets on a `shfl.sync` line under membermask `m`, and the arrivals it
waits for there. -/
def meets (t m n : Nat) : Option (Nat × Nat) :=
  let i : Instr (Fin 3) := .shfl .idx 0 1 (.imm 5) (.imm t) (.imm 31) (.imm m)
  (Instr.step (envW t i) { meets := n } (met (inst [(t, ⟨0, 5⟩)])) .all i).bind fun (r, _) =>
    r.own.flatten.findSome? fun e => match e with
      | .acc ⟨[l], .read _ (.wait (.reached k)) _⟩ => some (l, k)
      | _ => none

/-- **Two disjoint membermasks at one line**: lanes 0 and 1 (mask 3) are at one word, lanes 2 and 3 (mask 12) at another,
and each waits for its own two lanes; under mask 0xF0 lane 4 waits for the two lanes of its four that the launch holds.
Wrong readings separated: one word for the warp's lanes at one count, a wait for the warp's six lanes, or for every lane
the mask names, launched or not. -/
theorem masks_disjoint : meets 0 3 0 = meets 1 3 0 ∧ meets 2 12 0 = meets 3 12 0 ∧
    (meets 0 3 0).map (·.1) ≠ (meets 2 12 0).map (·.1) ∧ (meets 0 3 0).map (·.2) = some 2 ∧
    (meets 2 12 0).map (·.2) = some 2 ∧ (meets 4 0xF0 0).map (·.2) = some 2 := by decide

/-- **One membermask at two counts**: lanes 0 and 1 under mask 3, lane 1 a meeting ahead, are at two words, so neither
meets the other (`Env.meet`). Wrong reading separated: the mask alone names the instance. -/
theorem mask_two_counts : (meets 0 3 0).map (·.1) ≠ (meets 1 3 1).map (·.1) := by decide

/-- A source lane that the membermask does not name, lane 2 under mask 3: the rendezvous of lanes 0 and 1, then the
failure (D-SH), as `shfl_absent`. Wrong readings separated: no step, or lane 2's operand read from another instance. -/
theorem mask_source : failsAfter 0 (.shfl .idx 0 1 (.imm 5) (.imm 2) (.imm 31) (.imm 3))
    (met (inst [(0, ⟨0, 5⟩), (1, ⟨0, 6⟩)])) = some (true, 4) := by decide

/-- `bar.warp.sync` keeps the full membermask: no step under 3, which names lane 0. -/
theorem mask_whole : Instr.step (envW 0 .exit) {} (met (inst [(0, {})])) .all (.barWarp (.imm 3)) = none := by decide

/-- A `shfl.sync` meeting a lane at another line: the meeting alone, then the failure. Wrong reading separated: only an
`.aligned` instance holds one line (the layer before: no failure). -/
theorem shfl_two_sites : failsAfter 0 (.shfl .idx 0 1 (.imm 5) (.imm 1) (.imm 31) (.imm full))
    (met (inst [(0, ⟨0, 5⟩), (1, ⟨7, 6⟩)])) = some (true, 2) := by decide

/-- `barrier.sync 0` meeting a lane at another line: the failure, the same for `bar.sync` and `barrier.sync`, aligned or
not (`.aligned` is no field of `Instr.bar`). Wrong reading separated: a barrier's lanes meet by name across lines (the
layer before, for `barrier.sync`). -/
theorem bar_two_sites : failsAfter 0 (.bar (.imm 0) (.imm 0) .sync) (met (inst [(0, ⟨0, 0⟩), (1, ⟨7, 0⟩)])) =
    some (true, 2) := by decide

/-- `bar.sync 0` with both lanes at its line: no failure; the warp's rendezvous (meeting, arrival, wait), then the barrier
word's arrival and wait. -/
theorem bar_one_site : failsAfter 0 (.bar (.imm 0) (.imm 0) .sync) (met (inst [(0, ⟨0, 0⟩), (1, ⟨0, 0⟩)])) =
    some (false, 5) := by decide

/-! ## `elect.sync` (S:28680–28683) and `vote.sync` (S:28388–28419) -/

/-- Lane `t` after `elect.sync` under membermask `m` in a warp of lanes 0 to 5, `lanes` its lanes, whose launch chooses the
`l`-th. -/
def electAfter (t l : Nat) (lanes : Nat := 63) (m : Nat := full) : Option (Option Nat × Option Nat) :=
  let i : Instr (Fin 3) := .elect 0 1 (.imm m)
  (Instr.step { envW t i with leader := fun _ => l, wgLanes := lanes } {} (met (inst [(2, ⟨0, 0⟩), (5, ⟨0, 0⟩)])) .all i).map fun (_, s) =>
    (s.regs 0, s.regs 1)

/-- Every lane learns the launch's leader, and only the leader's predicate is set. Wrong readings separated: each lane
elects itself; the lowest lane is always the leader (S:28688–28689 names no rule); a lane the launch does not hold is
elected (S:28680–28681). -/
theorem elect_leader : electAfter 5 2 = some (some 2, some 0) ∧ electAfter 2 2 = some (some 2, some 1) ∧
    electAfter 5 5 = some (some 5, some 1) ∧ electAfter 5 0 0b100100 = some (some 2, some 0) ∧
    electAfter 5 7 0b100100 = some (some 5, some 1) := by decide

/-- Under a partial membermask the leader is one of the lanes it names (S:28680–28681), here 2 and 3, and a lane it leaves
out has no step (S:28686). Wrong readings separated: a leader from the whole warp; the full mask alone. -/
theorem elect_partial : electAfter 3 0 63 0b1100 = some (some 2, some 0) ∧ electAfter 3 1 63 0b1100 = some (some 3, some 1) ∧
    electAfter 0 0 63 0b1100 = none := by decide

/-- Lane 1 of a two-lane warp (`lanes = 3`) on the three-line body of
`litmus/collectives/elect-then-shfl-vs-elect-two-sites-bad`, at its second `elect.sync` (line 2) after a shared first
`elect.sync` (line 0; `meets = 1`). -/
def lane1Env : Env (Fin 4) Nat :=
  { code := [(none, .elect 1 2 (.imm full)), (none, .shfl .idx 3 0 (.imm 7) (.imm 0) (.imm 31) (.imm full)),
             (none, .elect 3 2 (.imm full)), (none, .exit)],
    tid := 1, locate := fun _ _ _ => none, wgLanes := 3, ctaSize := 32, cluSize := 2, leader := fun _ => 0, policy := cachePolicies.contains,
    round := fun m => m, bar := fun _ => 100, meet := fun _ k => 200 + k }

def lane1At2 : TState (Fin 4) := { pc := 2, meets := 1 }

/-- After a shared `elect.sync`, lane 1's second one at line 2 meeting lane 0's `shfl.sync` at line 1
(`litmus/collectives/elect-then-shfl-vs-elect-two-sites-bad`): its record is the meeting alone and the failure
(`MeetOk`, D-WARP). -/
theorem elect_two_sites :
    (step lane1Env lane1At2 (met (inst [(0, ⟨1, 7⟩), (1, ⟨2, 0⟩)])) .all none (.elect 3 2 (.imm full))).map
      (fun (r, _) => (r.fails, r.size)) = some (true, 2) := by decide

/-- Control (`litmus/collectives/elect-then-elect-shared-site-clean`): both lanes meet at the second `elect.sync` at line
2: no failure, the rendezvous (`r.size = 3`), and the launch's leader 0 again. -/
theorem elect_same_site :
    (step lane1Env lane1At2 (met (inst [(0, ⟨2, 0⟩), (1, ⟨2, 0⟩)])) .all none (.elect 3 2 (.imm full))).map
      (fun (r, s) => (r.fails, r.size, s.regs 3, s.regs 2)) = some (false, 3, some 0, some 0) := by decide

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
  (Instr.step (envW 0 (.barWarp (.imm full))) {} (met i) .all (.barWarp (.imm full))).map fun (r, _) =>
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
  (Instr.step (envW t (.bar (.imm 1) (.imm 64) .sync)) {} (met i) .all (.bar (.imm 1) (.imm 64) .sync)).bind
    fun (r, _) => r.own.flatten.findSome? fun e => match e with
      | .acc ⟨_, .rmw _ (.bar _ _ _ n) _ _⟩ => some n
      | _ => none

theorem count_leader : added 0 (inst [(0, { arg := 1 }), (1, { arg := 1 })]) = some 27 := by decide

theorem count_other : added 1 (inst [(0, { arg := 1 }), (1, { arg := 1 })]) = some 1 := by decide

/-! ## Exits and the cluster barrier -/

/-- An exiting lane that met one `shfl.sync.idx` instance of the two its warp reaches meets nothing: its record is its
exit alone; its mates' second instance never completes (D-EX, decided in `Ends.lean`). Wrong reading separated: an exit
meets the instances it has not reached, offering nothing. -/
theorem exit_alone : (Instr.step (envW 0 .exit) { meets := 1 } .all .all .exit).map (·.1) = some ⟨[[.exit]], []⟩ := by decide

/-- A second `barrier.cluster.arrive` before a wait has no step (D-CW, S:26918–26919), whatever the warp meetings
before it. Wrong reading separated: the cluster barrier's round read off the warp's meeting count. -/
theorem clu_arrive_twice : (Instr.step (envW 0 (.cluArrive .release)) { clu := 1 }
    (met (inst [(0, {})])) .all (.cluArrive .release)).isNone = true := by decide

/-- A `barrier.cluster.wait` with no arrival before it has no step. -/
theorem clu_wait_first : (Instr.step (envW 0 .cluWait) {} (met (inst [(0, {})])) .all .cluWait).isNone = true := by decide

/-- After one arrival, the wait steps. -/
theorem clu_wait_after : (Instr.step (envW 0 .cluWait) { clu := 1, meets := 5 } (met (inst [(0, {})])) .all
    .cluWait).isSome = true := by decide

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
theorem guard_skipped : (step (envW 0 (.bar (.imm 0) (.imm 0) .sync)) sP (met (inst [])) .all (some (2, true))
    (.bar (.imm 0) (.imm 0) .sync)).map (fun (r, s) => (r.size, s.pc)) = some (0, 1) := by decide

#print axioms shfl_source
#print axioms shfl_absent
#print axioms shfl_up_out
#print axioms shfl_up_clamp
#print axioms shfl_idx_segment
#print axioms mask_full
#print axioms mask_partial
#print axioms masks_disjoint
#print axioms mask_two_counts
#print axioms mask_source
#print axioms mask_whole
#print axioms shfl_two_sites
#print axioms bar_two_sites
#print axioms bar_one_site
#print axioms elect_leader
#print axioms elect_partial
#print axioms elect_two_sites
#print axioms elect_same_site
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
