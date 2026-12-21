import Proofs.Kit.Commit
import Proofs.Kit.StepFacts
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

/-!
# Kernel proofs: an asynchronous bulk copy's unit, a tile load's and a tile store's

What a proof of a hand-off through `cp.async.bulk.shared::cta.global.mbarrier::complete_tx::bytes`, or through
`cp.async.bulk.tensor.Nd.shared::cta.global.mbarrier::complete_tx::bytes` (a tile load), needs of the copy, for any
program; `Proofs/Small/CopyHandoff/Facts.lean` is the first user.

* **The step** (`step_cpBulk`, `step_cpBulk_some`, through `copies_some` and `copies_none`), for a thread-level
  annotation: a `k`-byte copy's record is `tileRec` with no zeros, its issue and one unit of three events, the read of
  the source bytes, their copy to the destination bytes and the complete-tx of `k` on the mbarrier's bytes, each
  address's bytes `Env.bytes` gives; and when the step exists. A tile load's (`step_cpTile`, `step_cpTile_some`, and
  `step_cpTile_exists` with pointwise premises, the form a kernel discharges), from `.global` with no CTA mask or
  `.cta_group::2`: its pairs are the map's (`Tmap.bytes` of the map at the source address, the box at the coordinates'
  32-bit values, the shared side at the destination address), its record `tileRec`, with a fourth event where some
  destination byte has no source, the zeros' write (S:4522–4524), and a complete-tx of every byte of the box; it steps
  where the map's tensor is located, the destination is 128-byte aligned (D-TF), every byte is named and the
  destination and the mbarrier lie in one CTA (`Env.rank`). The zeros are a premise on the host's map: `Tmap` has no
  NaN fill (S:4529–4533), so a map the host made with one is outside what the step covers; an output proof states the
  map's fill.
  A tile store's (`step_cpTileStore`, `step_cpTileStore_some`), from `.shared::cta` to `.global` in the bulk
  async-group: its record `storeRec`, the read of the shared bytes of the box's elements in bounds and their copy to
  their global bytes, no signal; it steps where the map's tensor is located, the source is 128-byte aligned (D-TF), the
  coordinates are non-negative (S:22046–22049) and every byte is named.
* **The events** (`Prog.Executes.unit_events`, through `Events`' `Prog.unit_name`, `Prog.unit_ev` and `unit_issuer`),
  for a launch-level account of every event: where a record is an issue alone and one unit, an execution of the runs
  has the issue at the record's position and an event for each of the unit's accesses, a copy's source the event of the
  access it names, and no other event of the unit; `tile_events` (either copy on an mbarrier) and `store_events` read
  it off each copy's record, and `tileRec_closed`, `storeRec_closed` give the closed records `Real.executes` asks.
* **The count** (`LemSync.mb_src`, `LemSync.mb_step`, `LemSync.mb_count`, `LemSync.mb_obs_all`, `Copy.sum_pair_sub`): when
  the completion is counted, for the first phase of an mbarrier whose updates are arrivals and transaction counts in any
  order (an `expect_tx` before or after the copy's complete-tx): each update reads the state the earlier ones leave, and
  a wait of parity 0 that returned observed all of them. They take any update `Upd.mb da dt`, so a tile load's
  complete-tx unchanged, its `dt` minus the box's bytes, out of bounds included (`Tmap.bytes`' length, T1174).
  `Copy.tx_phase` discharges their `hok` and `hlast` for the common shape, one `expect_tx` of count 1 and the copies
  whose bytes it expects, on a count-1 barrier. A later phase, the barrier reused (a K loop, a ring), is `Phase`'s
  `Exec.TxWord`: the rounds in coherence order, a wait past a floor observing its round (`TxWord.wait_obs`), and
  `Copy.tx_rounds` its `ok`, `last` and `full` where each round is that shape.
* **The publication** (`Copy.unit_completes`, `Copy.init_signal`, `Exec.MorallyStrong.of_strong`), beside `Phase`'s
  `Exec.bulk_publishes`: each body access of either copy's unit, the zeros' write included, is bulk and completed by its
  complete-tx, what `bulk_publishes` asks of it; the init is caused before the complete-tx where it precedes the copy's
  issue (D-INIT, so no `fence.mbarrier_init`); moral strength between the complete-tx and a wait, which `bulk_publishes`
  asks to cause the copy's write before what follows the wait in program order, the completion being the proxy fence
  (`Cross`'s bulk arm, S:20841–20843), so no `fence.proxy.async`. To a `tcgen05.mma`'s (or `tcgen05.cp`'s) read of the
  copied bytes through its shared-memory descriptors (`Copy.mma_after`), both asynchronous (S:41415–41416): no
  crossing, but proxy preservation's same-block clause (`ProxyPreserved`, S:7350–7351), each performed in the CTA
  whose shared memory holds its bytes (`Exec.ctaOf`, S:20688–20691), along the complete-tx, the wait and the
  `tcgen05.fence::after_thread_sync` before the MMA's issue (`CausalPo`, S:41264–41265; `Exec.rep_after_fence`).

What another copy would add. A second copy on the same mbarrier: its own `tile_events`, its complete-tx in `A` with
`-k`, the `expect_tx` (or a second one) counting its bytes in `hok`/`hlast`; `LemSync.mb_obs_all` and `bulk_publishes` apply unchanged.
A later phase (the barrier reused): `Exec.TxWord` with `tx_rounds`, whose round order and floor the kernel proves from its waits. Two
limits of the count's premises:
`hlast` asks that no proper subset of the updates complete the phase, whatever their order, so a standalone
`mbarrier.expect_tx` followed by an arrive of count 1 fails it though program order rules the early completion out; and
`hs` asks every update to be morally strong with every reader of the word, so arrivals and waits from another CTA (a
cluster or multicast copy's), which `AtomicWith` still relates, need a version through atomicity. A multicast tile load
(`.multicast::cluster`, a CTA mask): one unit per destination (`Env.dests`), so a record of several units and their
events; with `.cta_group::2` its signal goes to the pair's member of the mbarrier's parity (`route`). A bulk-group copy
(`cp.async.bulk.global.shared::cta`, or a tile store, `AsyncOp.bulkGroup`): no mbarrier, so none of the count; its
completion is the group wait (`cp.async.bulk.wait_group`). Its source read before what follows a `.read` wait that
completes its group (`Copy.read_before`, an overwrite of the source among them) rests on D-RDF (`Exec.Cross`, open and
provisional); its writes' publication from a full `wait_group` is a lemma of its own, not yet written, not
`bulk_publishes`.
-/

namespace Lachesis

set_option linter.unusedSectionVars false

/-- **A copy's record** on an mbarrier (`step_cpBulk`, `step_cpTile`): its issue alone at stage 0 and one unit, the read
of the source bytes `ls` (returning `v`), their copy to the destination bytes `ld` (the unit's event 0's value), the
complete-tx of `k` bytes on the mbarrier's bytes `lm` (reading `w`) and, where some destination bytes `lf` have no
source (a tile's elements out of bounds, S:4522–4524), the zeros' write to them; a bulk copy's has none. -/
def tileRec {L : Type} (ls ld lm lf : List L) (k : Nat) (v w : Val) : StepOut L :=
  ⟨[[.issue .bulkMb]], [[⟨ls, .read .weak (.feed .src) v⟩, ⟨ld, .copy 0⟩, .signal lm (.mb 0 (-k)) w] ++
    if lf.isEmpty then [] else [⟨lf, .write .weak 0⟩]]⟩

/-- **A tile store's record** in the bulk async-group (`step_cpTileStore`): its issue alone and one unit, the read of
the shared bytes `ls` of the box's elements in bounds and their copy to their global bytes `ld`. -/
def storeRec {L : Type} (ls ld : List L) (v : Val) : StepOut L :=
  ⟨[[.issue .bulkGroup]], [[⟨ls, .read .weak (.feed .src) v⟩, ⟨ld, .copy 0⟩]]⟩

/-! ## The thread step of a copy -/

section Step

variable {R L : Type} [DecidableEq R] {env : Env R L} {s s' : TState R} {r : StepOut L}

/-- A `k`-byte copy's pairs (`Env.copies`) all have a source. -/
theorem copies_some (src dst : Nat) (l : List Nat) :
    (l.map fun j => ((some (src + j) : Option Nat), dst + j)).filter (·.1.isSome) =
      l.map fun j => (some (src + j), dst + j) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

/-- None of a `k`-byte copy's pairs (`Env.copies`) lacks a source. -/
theorem copies_none (src dst : Nat) (l : List Nat) :
    (l.map fun j => ((some (src + j) : Option Nat), dst + j)).filter (·.1.isNone) = [] := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

/-- **A bulk copy's step**, of `k` bytes, on an mbarrier and with no CTA mask (`Instr.cpBulk`): its record is its issue
alone and one unit, the read of the `k` source bytes, their copy to the `k` destination bytes and the complete-tx of `k`
on the mbarrier's 8 bytes, each address's bytes `Env.bytes` gives, `k` the size operand's 32 bits. -/
theorem step_cpBulk {dw sw : Win} {dst src k mb : Src R}
    {c : Choice (Instr.cpBulk dw sw dst src (.bytes k) (some mb) none false)}
    (h : Instr.step env s (.cpBulk dw sw dst src (.bytes k) (some mb) none false) c = some (r, s')) :
    ∃ ls ld lm v w, env.bytes sw 16 (s.num env k % 2 ^ 32) (s.num env src) = some ls ∧
      env.bytes dw 16 (s.num env k % 2 ^ 32) (s.num env dst) = some ld ∧ env.bytes dw 8 8 (s.num env mb) = some lm ∧
      r = tileRec ls ld lm [] (s.num env k % 2 ^ 32) v w ∧ s' = s.adv := by
  obtain ⟨nd, hnd⟩ : ∃ n, s.val env dst = some n := by
    cases hx : s.val env dst with
    | none => simp [Instr.step, hx] at h
    | some n => exact ⟨n, rfl⟩
  obtain ⟨ns, hns⟩ : ∃ n, s.val env src = some n := by
    cases hx : s.val env src with
    | none => simp [Instr.step, hnd, hx] at h
    | some n => exact ⟨n, rfl⟩
  obtain ⟨nm, hnm⟩ : ∃ n, s.val env mb = some n := by
    cases hx : s.val env mb with
    | none => simp [Instr.step, hnd, hns, hx] at h
    | some n => exact ⟨n, rfl⟩
  obtain ⟨nk, hnk⟩ : ∃ n, s.val env k = some n := by
    cases hx : s.val env k with
    | none => simp [Instr.step, Env.copies, hnd, hns, hnm, hx] at h
    | some n => exact ⟨n, rfl⟩
  rw [TState.num_of_val hnd, TState.num_of_val hns, TState.num_of_val hnm, TState.num_of_val hnk]
  rcases c with ⟨_ | _, _ | ⟨⟨v, w⟩, _ | ⟨_, _⟩⟩⟩
  · simp [Instr.step, Env.dests, Env.copies, hnd, hns, hnm, hnk] at h
  · simp [Instr.step, Env.dests, Env.copies, Option.bind_eq_some_iff, Option.or_none, copies_some, copies_none,
      Function.comp_def, hnd, hns, hnm, hnk] at h
    obtain ⟨-, ⟨hk, hs, hd⟩, ls, hls, ld, lm, ⟨hld, hlm⟩, rfl, rfl⟩ := h
    exact ⟨ls, ld, lm, v, w, by simp [Env.bytes, hs, hls], by simp [Env.bytes, hd, hld], hlm,
      by simp [tileRec, hk, hs, hd], rfl⟩
  all_goals simp [Instr.step, Env.dests, Env.copies, hnd, hns, hnm, hnk] at h

/-- **A bulk copy steps** where its size is a multiple of 16, its destination is not a cluster address of a `.shared`
source, and its three addresses name bytes: its unit reads what the choice `v` says and its complete-tx reads `w`. -/
theorem step_cpBulk_some {dw sw : Win} {dst src k mb : Src R} {ls ld lm : List L} (v w : Val)
    (hk : s.num env k % 2 ^ 32 % 16 = 0) (hw : ¬(sw = .sp .shared ∧ dw = .cluster))
    (hls : env.bytes sw 16 (s.num env k % 2 ^ 32) (s.num env src) = some ls)
    (hld : env.bytes dw 16 (s.num env k % 2 ^ 32) (s.num env dst) = some ld)
    (hlm : env.bytes dw 8 8 (s.num env mb) = some lm) (hr : ∀ x ∈ [dst, src, k, mb], (s.val env x).isSome) :
    Instr.step env s (.cpBulk dw sw dst src (.bytes k) (some mb) none false) (none, [(v, w)]) =
      some (tileRec ls ld lm [] (s.num env k % 2 ^ 32) v w, s.adv) := by
  have hg : sw = .sp .shared → dw = .cluster → env.locate (.sp .shared) 1 (s.num env dst) = none :=
    fun h1 h2 => absurd ⟨h1, h2⟩ hw
  simp [Env.bytes, Option.bind_eq_some_iff] at hls hld
  obtain ⟨hs, hls⟩ := hls
  obtain ⟨hd, hld⟩ := hld
  have hk' : s.num env k % 16 = 0 := by
    rw [← Nat.mod_mod_of_dvd _ (show 16 ∣ 2 ^ 32 by norm_num)]; exact hk
  simp [Instr.step, Env.dests, Env.copies, Option.or_none, copies_some, copies_none, Function.comp_def, hk', hs, hd,
    hls, hld, hlm, tileRec, TState.val_of_isSome (hr dst (by simp)), TState.val_of_isSome (hr src (by simp)),
    TState.val_of_isSome (hr k (by simp)), TState.val_of_isSome (hr mb (by simp))]
  rw [guard, ite_eq_left hg]; rfl

/-- The sources of a tile's pairs that have one. -/
theorem filterMap_filter_isSome {α β : Type} (ps : List (Option α × β)) :
    (ps.filter (·.1.isSome)).filterMap (·.1) = ps.filterMap (·.1) := by
  induction ps with
  | nil => rfl
  | cons p ps ih => rcases p with ⟨_ | a, b⟩ <;> simp [ih]

/-- The pairs with no source. -/
theorem not_comp_isSome {α β : Type} : (not ∘ fun x : Option α × β => x.1.isSome) = fun x => x.1.isNone := by
  funext x; rcases x with ⟨_ | a, b⟩ <;> rfl

/-- **A tile load's step**, from `.global` on an mbarrier, with no CTA mask or `.cta_group::2` (`Instr.cpBulk` of a
`Span.tile`) through a map the launch places (`ht`): its record is its issue alone and one unit, the read of the source
bytes of the map's bytes `ps` (`Tmap.bytes`, the map at the source address, the box at the coordinates' 32-bit values, the shared side at the
destination address), their copy to their destination bytes, the complete-tx of `ps`'s length, every byte of the box,
and the zeros' write to the destination bytes of the pairs with no source (`tileRec`). -/
theorem step_cpTile {dw : Win} {dst src mb : Src R} {cs : List (Src R)}
    {c : Choice (Instr.cpBulk dw (.sp .global) dst src (.tile cs) (some mb) none false)}
    (ht : (env.tmap (s.num env src)).isSome)
    (h : Instr.step env s (.cpBulk dw (.sp .global) dst src (.tile cs) (some mb) none false) c = some (r, s')) :
    ∃ m ps ls ld lf lm v w, env.tmap (s.num env src) = some m ∧
      m.bytes (cs.map fun x => toInt 32 (s.num env x)) (s.num env dst) = some ps ∧
      (ps.filterMap (·.1)).mapM (env.locate (.sp .global) 1) = some ls ∧
      (ps.filter (·.1.isSome)).mapM (fun p => env.locate dw 1 p.2) = some ld ∧
      (ps.filter (·.1.isNone)).mapM (fun p => env.locate dw 1 p.2) = some lf ∧
      env.bytes dw 8 8 (s.num env mb) = some lm ∧ r = tileRec ls ld lm lf ps.length v w ∧ s' = s.adv := by
  obtain ⟨ns, hns⟩ : ∃ n, s.val env src = some n := by
    cases hx : s.val env src with
    | none => simp [Instr.step, hx] at h
    | some n => exact ⟨n, rfl⟩
  obtain ⟨m0, hm0⟩ := Option.isSome_iff_exists.1 (TState.num_of_val hns ▸ ht)
  rcases c with ⟨_ | _, _ | ⟨⟨v, w⟩, _ | ⟨_, _⟩⟩⟩ <;> simp [Instr.step, Env.copies, Env.dests, Option.bind_eq_some_iff,
    Option.or_none, List.partition_eq_filter_filter, filterMap_filter_isSome, not_comp_isSome, hns, hm0] at h
  obtain ⟨nd, hnd, nm, hnm, -, -, ps, ⟨xs, hxs, hb, hd, hps⟩, ls, hls, ld, lf, lm, ⟨hld, hlf, hlm⟩, rfl, rfl⟩ := h
  have hxs' := Front.mapM_of_imp (g := fun c => some (toInt 32 (s.num env c)))
    (fun c y hy => by obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 hy; rw [TState.num_of_val hb]) hxs
  rw [Front.mapM_some (g := fun c => toInt 32 (s.num env c)) fun _ _ => rfl, Option.some.injEq] at hxs'
  subst hxs'
  rw [TState.num_of_val hnd, TState.num_of_val hns, TState.num_of_val hnm]
  exact ⟨m0, ps, ls, ld, lf, lm, v, w, hm0, hps, hls, hld, hlf, hlm, by simp [tileRec, hxs, hb, hd, hps], rfl⟩

/-- **A tile load steps** where the map at the source address is a tiled one whose first element names a byte, the
destination address is 128-byte aligned, the box at the coordinates has the bytes `ps` (`Tmap.bytes`), every source
and destination byte and the mbarrier's 8 bytes are named, and the destination and the mbarrier lie in one CTA
(`Env.rank`): its unit reads what the choice `v` says and its complete-tx reads `w`. -/
theorem step_cpTile_some {dw : Win} {dst src mb : Src R} {cs : List (Src R)} {m : Tmap}
    {ps : List (Option Nat × Nat)} {ls ld lf lm : List L} (v w : Val)
    (hm : env.tmap (s.num env src) = some m) (hb : (env.locate (.sp .global) 16 m.base).isSome)
    (hi : m.im2col = none) (hd : (env.locate dw 128 (s.num env dst)).isSome)
    (hps : m.bytes (cs.map fun x => toInt 32 (s.num env x)) (s.num env dst) = some ps)
    (hls : (ps.filterMap (·.1)).mapM (env.locate (.sp .global) 1) = some ls)
    (hld : (ps.filter (·.1.isSome)).mapM (fun p => env.locate dw 1 p.2) = some ld)
    (hlf : (ps.filter (·.1.isNone)).mapM (fun p => env.locate dw 1 p.2) = some lf)
    (hlm : env.bytes dw 8 8 (s.num env mb) = some lm) (hrk : env.rank (s.num env dst) = env.rank (s.num env mb))
    (hr : ∀ x ∈ dst :: src :: mb :: cs, (s.val env x).isSome) :
    Instr.step env s (.cpBulk dw (.sp .global) dst src (.tile cs) (some mb) none false) (none, [(v, w)]) =
      some (tileRec ls ld lm lf ps.length v w, s.adv) := by
  have hcs0 : cs.mapM (s.val env) = some (cs.map (s.num env)) :=
    Front.mapM_some fun x hx => TState.val_of_isSome (hr x (by simp [hx]))
  have hcs : cs.mapM (fun c => (s.val env c).map (toInt 32)) = some (cs.map fun x => toInt 32 (s.num env x)) :=
    Front.mapM_some fun x hx => by rw [TState.val_of_isSome (hr x (by simp [hx]))]; rfl
  have hrk' : ((env.rank (s.num env dst)).bind fun r => (env.rank (s.num env mb)).bind fun q => some (route false r q)) =
      env.rank (s.num env mb) := by
    rw [hrk]; cases env.rank (s.num env mb) <;> rfl
  simp [Instr.step, Env.copies, Env.dests, Option.or_none, List.partition_eq_filter_filter, filterMap_filter_isSome,
    not_comp_isSome, hcs0, hcs, hm, hb, hi, hd, hps, hls, hld, hlf, hlm, hrk', tileRec, TState.val_of_isSome (hr dst (by simp)),
    TState.val_of_isSome (hr src (by simp)), TState.val_of_isSome (hr mb (by simp))]

/-- **A tile load steps**, pointwise (`step_cpTile_some` with the bytes' lists found): where every source byte of the
map's pairs and every destination byte is named, and the mbarrier's 8 bytes are, a record of some bytes `ls`, `ld`,
`lf`, `lm` is the step's. -/
theorem step_cpTile_exists {dw : Win} {dst src mb : Src R} {cs : List (Src R)} {m : Tmap}
    {ps : List (Option Nat × Nat)} (v w : Val)
    (hm : env.tmap (s.num env src) = some m) (hb : (env.locate (.sp .global) 16 m.base).isSome)
    (hi : m.im2col = none) (hd : (env.locate dw 128 (s.num env dst)).isSome)
    (hps : m.bytes (cs.map fun x => toInt 32 (s.num env x)) (s.num env dst) = some ps)
    (hg : ∀ p ∈ ps, ∀ g, p.1 = some g → (env.locate (.sp .global) 1 g).isSome)
    (hsh : ∀ p ∈ ps, (env.locate dw 1 p.2).isSome) (hlm : (env.bytes dw 8 8 (s.num env mb)).isSome)
    (hrk : env.rank (s.num env dst) = env.rank (s.num env mb)) (hr : ∀ x ∈ dst :: src :: mb :: cs, (s.val env x).isSome) :
    ∃ ls ld lf lm, Instr.step env s (.cpBulk dw (.sp .global) dst src (.tile cs) (some mb) none false) (none, [(v, w)]) =
      some (tileRec ls ld lm lf ps.length v w, s.adv) := by
  obtain ⟨ls, hls⟩ := Option.isSome_iff_exists.1 (Front.mapM_isSome (l := ps.filterMap (·.1)) fun g h => by
    obtain ⟨p, hp, hpg⟩ := List.mem_filterMap.1 h; exact hg p hp g hpg)
  obtain ⟨ld, hld⟩ := Option.isSome_iff_exists.1 (Front.mapM_isSome (l := ps.filter (·.1.isSome))
    (f := fun p => env.locate dw 1 p.2) fun p hp => hsh p (List.mem_filter.1 hp).1)
  obtain ⟨lf, hlf⟩ := Option.isSome_iff_exists.1 (Front.mapM_isSome (l := ps.filter (·.1.isNone))
    (f := fun p => env.locate dw 1 p.2) fun p hp => hsh p (List.mem_filter.1 hp).1)
  obtain ⟨lm, hlm⟩ := Option.isSome_iff_exists.1 hlm
  exact ⟨ls, ld, lf, lm, step_cpTile_some v w hm hb hi hd hps hls hld hlf hlm hrk hr⟩

/-- A store's pairs (`Env.copies`), its box's elements in bounds, each global byte with its shared one as source: all
have a source, -/
theorem storePairs_some (ps : List (Option Nat × Nat)) :
    (ps.filterMap fun x => x.1.map fun y => (some x.2, y)).filter (·.1.isSome) =
      ps.filterMap fun x => x.1.map fun y => (some x.2, y) := by
  induction ps with
  | nil => rfl
  | cons p ps ih => rcases p with ⟨_ | g, a⟩ <;> simp [ih]

/-- none lacks one, -/
theorem storePairs_none (ps : List (Option Nat × Nat)) :
    (ps.filterMap fun x => x.1.map fun y => (some x.2, y)).filter (·.1.isNone) = [] := by
  induction ps with
  | nil => rfl
  | cons p ps ih => rcases p with ⟨_ | g, a⟩ <;> simp [ih]

/-- their sources are the shared bytes of the elements in bounds, -/
theorem storePairs_src (ps : List (Option Nat × Nat)) :
    (ps.filterMap fun x => x.1.map fun y => (some x.2, y)).filterMap (·.1) = ps.filterMap fun p => p.1.map fun _ => p.2 := by
  induction ps with
  | nil => rfl
  | cons p ps ih => rcases p with ⟨_ | g, a⟩ <;> simp [ih]

/-- and their destinations those elements' global bytes. -/
theorem storePairs_dst {β : Type} (f : Nat → Option β) (ps : List (Option Nat × Nat)) :
    (ps.filterMap fun x => x.1.map fun y => (some x.2, y)).mapM (fun p => f p.2) = (ps.filterMap (·.1)).mapM f := by
  induction ps with
  | nil => rfl
  | cons p ps ih => rcases p with ⟨_ | g, a⟩ <;> simp [ih, List.mapM_cons]

/-- **A tile store's step**, from `.shared::cta` to `.global` in the bulk async-group (`Instr.cpBulk` of a `Span.tile`
with no mbarrier) through a map the launch places (`ht`): its record is its issue alone and one unit, the read of the
shared bytes of the box's elements in bounds (`Tmap.bytes`, the map at the destination address, the shared side at the source address) and their copy to
their global bytes (`storeRec`). -/
theorem step_cpTileStore {dst src : Src R} {cs : List (Src R)}
    {c : Choice (Instr.cpBulk (.sp .global) (.sp .shared) dst src (.tile cs) none none false)}
    (ht : (env.tmap (s.num env dst)).isSome)
    (h : Instr.step env s (.cpBulk (.sp .global) (.sp .shared) dst src (.tile cs) none none false) c = some (r, s')) :
    ∃ m ps ls ld v, env.tmap (s.num env dst) = some m ∧
      m.bytes (cs.map fun x => toInt 32 (s.num env x)) (s.num env src) = some ps ∧
      (ps.filterMap fun p => p.1.map fun _ => p.2).mapM (env.locate (.sp .shared) 1) = some ls ∧
      (ps.filterMap (·.1)).mapM (env.locate (.sp .global) 1) = some ld ∧ r = storeRec ls ld v ∧ s' = s.adv := by
  obtain ⟨nd, hnd⟩ : ∃ n, s.val env dst = some n := by
    cases hx : s.val env dst with
    | none => simp [Instr.step, hx] at h
    | some n => exact ⟨n, rfl⟩
  obtain ⟨m0, hm0⟩ := Option.isSome_iff_exists.1 (TState.num_of_val hnd ▸ ht)
  rcases c with ⟨_ | _, _ | ⟨⟨v, w⟩, _ | ⟨_, _⟩⟩⟩ <;> simp [Instr.step, Env.copies, Env.dests, Option.bind_eq_some_iff,
    Option.or_none, List.partition_eq_filter_filter, not_comp_isSome, storePairs_some, storePairs_none, storePairs_src,
    storePairs_dst, hnd, hm0] at h
  obtain ⟨ns, hns, -, xs, ps, ⟨hxs, hb, hs, hps⟩, ls, hls, ld, hld, rfl, rfl⟩ := h
  have hxs' := Front.mapM_of_imp (g := fun c => some (toInt 32 (s.num env c)))
    (fun c y hy => by obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 hy; rw [TState.num_of_val hb]) hxs
  rw [Front.mapM_some (g := fun c => toInt 32 (s.num env c)) fun _ _ => rfl, Option.some.injEq] at hxs'
  subst hxs'
  rw [TState.num_of_val hnd, TState.num_of_val hns]
  exact ⟨m0, ps, ls, ld, v, hm0, hps, hls, hld, by simpa [storeRec, hxs, hb, hs.1, hps] using hs.2, rfl⟩

/-- **A tile store steps** where the map at the destination address is a tiled one whose first element names a byte, the
source address is 128-byte aligned, the coordinates are non-negative, the box at them has the bytes `ps`
(`Tmap.bytes`), and the shared and global bytes of its elements in bounds are named. -/
theorem step_cpTileStore_some {dst src : Src R} {cs : List (Src R)} {m : Tmap} {ps : List (Option Nat × Nat)}
    {ls ld : List L} (v w : Val) (hm : env.tmap (s.num env dst) = some m)
    (hb : (env.locate (.sp .global) 16 m.base).isSome) (hi : m.im2col = none)
    (hs : (env.locate (.sp .shared) 128 (s.num env src)).isSome)
    (hc : ∀ x ∈ cs, 0 ≤ toInt 32 (s.num env x))
    (hps : m.bytes (cs.map fun x => toInt 32 (s.num env x)) (s.num env src) = some ps)
    (hls : (ps.filterMap fun p => p.1.map fun _ => p.2).mapM (env.locate (.sp .shared) 1) = some ls)
    (hld : (ps.filterMap (·.1)).mapM (env.locate (.sp .global) 1) = some ld)
    (hr : ∀ x ∈ dst :: src :: cs, (s.val env x).isSome) :
    Instr.step env s (.cpBulk (.sp .global) (.sp .shared) dst src (.tile cs) none none false) (none, [(v, w)]) =
      some (storeRec ls ld v, s.adv) := by
  have hcs0 : cs.mapM (s.val env) = some (cs.map (s.num env)) :=
    Front.mapM_some fun x hx => TState.val_of_isSome (hr x (by simp [hx]))
  have hcs : cs.mapM (fun c => (s.val env c).map (toInt 32)) = some (cs.map fun x => toInt 32 (s.num env x)) :=
    Front.mapM_some fun x hx => by rw [TState.val_of_isSome (hr x (by simp [hx]))]; rfl
  have hc' : (∀ x ∈ cs, 0 ≤ toInt 32 (s.num env x)) = True := eq_true hc
  simp [Instr.step, Env.copies, Env.dests, Option.or_none, List.partition_eq_filter_filter, not_comp_isSome,
    storePairs_some, storePairs_none, storePairs_src, storePairs_dst, hcs0, hcs, hm, hb, hi, hs, hc', hps, hls, hld, storeRec,
    TState.val_of_isSome (hr dst (by simp)), TState.val_of_isSome (hr src (by simp))]

end Step

/-! ## The copy's events

An execution of runs names a unit's event by its record, unit and index (`Prog.evAt`): the unit's issuer is the record's
event of stage 0 at the unit's index, and a copy's source is its unit's event at the index the record gives. -/

section Events

variable {Th Cta Clu L R : Type} [DecidableEq Th] [DecidableEq Cta] [DecidableEq Clu] [DecidableEq L] [Inhabited Cta]
  [Inhabited Clu] [Inhabited L] {P : Prog Th Cta Clu L R} {runs : Th → List (StepOut L)} {E : Type}
  {G : Exec (ids Th Cta Clu L) E} {name : E → Name Th L}

/-- **A one-unit record's events**: where a thread's record `n` is its issue `x` alone and one unit `u`, an execution
of the runs has the issue, the record's one event at stage 0, and an event `ix m` for each access `m` of the unit,
issued by the issue, a copy's source the event of the access it names; and these are the unit's only events. -/
theorem Prog.Executes.unit_events (hx : P.Executes runs G) {t : Th} {n : Nat} {x : Ev L}
    {u : List (Access L Nat .unit)} (hr : (runs t)[n]? = some ⟨[[x]], [u]⟩) :
    ∃ (j : E) (ix : Nat → E), G.ev j = .own t (t, n) 0 x ∧ (∀ e y, G.ev e = .own t (t, n) 0 y → e = j) ∧
      (∀ m b, u[m]? = some b → G.ev (ix m) = .unit j ⟨b.fp, b.op.mapR ix⟩) ∧
      ∀ e b, G.ev e = .unit j b → ∃ m < u.length, e = ix m := by
  classical
  obtain ⟨name, hinj, hcov, hn, -⟩ := hx
  have hown : ownAt runs t n 0 0 = some x := by simp [ownAt, hr]
  obtain ⟨j, hj⟩ := hcov (.own t n 0 0) (by simp [Prog.evAt, hown])
  let ix : Nat → E := fun m => if h : ∃ e, name e = .unit t n 0 m then h.choose else j
  have hix : ∀ m e, name e = .unit t n 0 m → ix m = e := fun m e he => by
    have h : ∃ e, name e = .unit t n 0 m := ⟨e, he⟩
    simp only [ix, h, ↓reduceDIte]
    exact hinj (h.choose_spec.trans he.symm)
  refine ⟨j, ix, Prog.ev_own hn hj hown, fun e y he => ?_, fun m b hb => ?_, fun e b he => ?_⟩
  · obtain ⟨n', jj, hnn, hnm, hjj⟩ := Prog.own_name hn he
    obtain rfl : n' = n := (Prod.mk.inj hnn).2.symm
    obtain rfl : jj = 0 := by
      simp only [ownAt, hr, Option.bind_some, List.getElem?_cons_zero] at hjj
      rcases jj with _ | jj
      · rfl
      · simp at hjj
    exact hinj (hnm.trans hj.symm)
  · obtain ⟨e, he⟩ := hcov (.unit t n 0 m) (by simp [Prog.evAt, hr, hb])
    obtain ⟨i, b', hev, hi, hb'⟩ := Prog.unit_ev hn he hr (b0 := b) (by simp [hb])
    rw [hix m e he, hev, hinj (hi.trans hj.symm)]
    obtain ⟨fp, op⟩ := b'
    obtain ⟨fp0, op0⟩ := b
    cases op0 <;> cases op <;> simp_all [Op.mapR]
    exact (hix _ _ hb'.2).symm
  · obtain ⟨t', n', u', jj, r, b', hnm, hr', hb', hi', -⟩ := Prog.unit_name hn he
    rw [hj] at hi'
    simp only [Name.own.injEq] at hi'
    obtain ⟨rfl, rfl, -, rfl⟩ := hi'
    rw [hr] at hr'
    obtain rfl := Option.some.inj hr'
    simp only [List.getElem?_cons_zero, Option.bind_some] at hb'
    exact ⟨jj, (List.getElem?_eq_some_iff.1 hb').1, (hix jj e hnm).symm⟩

/-- **A copy's events** on an mbarrier, a bulk copy's or a tile load's: where a thread's record `n` is `tileRec`'s, an
execution of the runs has its issue, the record's one event at stage 0, and its unit's read, copy (of what the read
read), complete-tx and, where some destination byte has no source, the zeros' write, each issued by the issue and the
unit's only events (`unit_events`); with no such byte (`lf = []`, a bulk copy) the last is void. -/
theorem Prog.Executes.tile_events (hx : P.Executes runs G) {t : Th} {n k : Nat} {ls ld lm lf : List L} {v w : Val}
    (hr : (runs t)[n]? = some (tileRec ls ld lm lf k v w)) :
    ∃ j rd cp sg z, G.ev j = .own t (t, n) 0 (.issue .bulkMb) ∧ G.ev rd = .unit j ⟨ls, .read .weak (.feed .src) v⟩ ∧
      G.ev cp = .unit j ⟨ld, .copy rd⟩ ∧ G.ev sg = .unit j (.signal lm (.mb 0 (-k)) w) ∧
      (lf ≠ [] → G.ev z = .unit j ⟨lf, .write .weak 0⟩) ∧ (∀ e x, G.ev e = .own t (t, n) 0 x → e = j) ∧
      ∀ e b, G.ev e = .unit j b → e = rd ∨ e = cp ∨ e = sg ∨ (lf ≠ [] ∧ e = z) := by
  obtain ⟨j, ix, hj, h1, hev, hu⟩ := hx.unit_events hr
  refine ⟨j, ix 0, ix 1, ix 2, ix 3, hj, hev 0 _ rfl, hev 1 _ rfl, hev 2 _ rfl,
    fun hlf => hev 3 ⟨lf, .write .weak 0⟩ (by simp [hlf]), h1, fun e b he => ?_⟩
  obtain ⟨m, hm, rfl⟩ := hu e b he
  rcases m with _ | _ | _ | _ | m
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr (.inl rfl))
  · exact .inr (.inr (.inr ⟨fun h => by simp [h] at hm, rfl⟩))
  · split at hm <;> simp at hm <;> omega

/-- **A tile store's events**: where a thread's record `n` is `storeRec`'s, an execution of the runs has its issue in
the bulk async-group and its unit's read and copy (of what the read read), each issued by the issue and the unit's only
events (`unit_events`). -/
theorem Prog.Executes.store_events (hx : P.Executes runs G) {t : Th} {n : Nat} {ls ld : List L} {v : Val}
    (hr : (runs t)[n]? = some (storeRec ls ld v)) :
    ∃ j rd cp, G.ev j = .own t (t, n) 0 (.issue .bulkGroup) ∧ G.ev rd = .unit j ⟨ls, .read .weak (.feed .src) v⟩ ∧
      G.ev cp = .unit j ⟨ld, .copy rd⟩ ∧ (∀ e x, G.ev e = .own t (t, n) 0 x → e = j) ∧
      ∀ e b, G.ev e = .unit j b → e = rd ∨ e = cp := by
  obtain ⟨j, ix, hj, h1, hev, hu⟩ := hx.unit_events hr
  refine ⟨j, ix 0, ix 1, hj, hev 0 _ rfl, hev 1 _ rfl, h1, fun e b he => ?_⟩
  obtain ⟨m, hm, rfl⟩ := hu e b he
  rcases m with _ | _ | m
  · exact .inl rfl
  · exact .inr rfl
  · simp at hm

/-- **A copy's record is closed** (`StepOut.Closed`, `Real.executes`' premise): its issue is its one event of stage 0, and
its copy copies its read. -/
theorem tileRec_closed {L : Type} {ls ld lm lf : List L} {k : Nat} {v w : Val} : (tileRec ls ld lm lf k v w).Closed := by
  refine ⟨fun _ => ⟨.bulkMb, [], rfl⟩, fun bs hb j fp s hj => ?_⟩
  simp only [tileRec, List.mem_singleton] at hb
  subst hb
  rcases j with _ | _ | _ | _ | j
  · simp at hj
  · simp only [List.cons_append, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      Access.mk.injEq, Op.copy.injEq] at hj
    obtain ⟨-, rfl⟩ := hj
    exact ⟨ls, .src, v, rfl⟩
  · simp [Access.signal] at hj
  · split at hj <;> simp at hj
  · split at hj <;> simp at hj

/-- **A tile store's record is closed**: its issue is its one event of stage 0, and its copy copies its read. -/
theorem storeRec_closed {L : Type} {ls ld : List L} {v : Val} : (storeRec ls ld v).Closed := by
  refine ⟨fun _ => ⟨.bulkGroup, [], rfl⟩, fun bs hb j fp s hj => ?_⟩
  simp only [storeRec, List.mem_singleton] at hb
  subst hb
  rcases j with _ | _ | j
  · simp at hj
  · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Access.mk.injEq,
      Op.copy.injEq] at hj
    obtain ⟨-, rfl⟩ := hj
    exact ⟨ls, .src, v, rfl⟩
  · simp at hj

end Events

/-! ## The completion on the mbarrier

What a copy's completion does to its mbarrier (S:21281–21285, S:21326–21328): its signal is a complete-tx of the bytes,
an update of the object (`Upd.mb 0 (-k)`), counted with the phase's arrivals (S:28996–29003). For the first phase of the object
`mbarrier.init` `i0` of count `c` makes, whose non-initial writes are `i0` and the updates `A`, each `a` of `da a`
arrivals and `dt a` transactions (an `mbarrier.arrive.expect_tx` of count 1 and `tx`: 1 and `tx`; a copy's complete-tx
of `k`: 0 and `-k`), in any order, the object counts them as it counts arrivals: `LemSync.mb_src`, `mb_count` and
`mb_obs_all`, whose updates are any such `da` and `dt`. -/

namespace Copy

open Exec

variable {I : Ids} {E : Type} {G : Exec I E} [DecidableEq E] {A : Finset E} {i0 : E} {t0 : I.Th} {r0 : I.Rec}
  {k0 : Nat} {fp0 : List I.Loc} {c : MbCount} {da : E → Nat} {dt : E → Int}

/-- A subset of a pair sums its members' terms (for `hok` and `hlast` over two updates). -/
theorem sum_pair_sub {E M : Type} [DecidableEq E] [AddCommMonoid M] {a b : E} {S : Finset E} (hab : a ≠ b)
    (hS : S ⊆ {a, b}) (f : E → M) : S.sum f = (if a ∈ S then f a else 0) + (if b ∈ S then f b else 0) := by
  rw [← Finset.sum_pair hab (f := fun x => if x ∈ S then f x else 0),
    ← Finset.sum_subset hS (fun x _ hx => ite_eq_right hx)]
  exact Finset.sum_congr rfl fun x hx => (ite_eq_left hx).symm

/-- **One expect-tx and its copies make one phase** of a count-1 mbarrier: where the updates are an arrival `e`
expecting the bytes `T` of the copies `C` (`mbarrier.arrive.expect_tx` of count 1, `da = 1`, `dt = T`) and each copy's
complete-tx of its `k x > 0` bytes (`da = 0`, `dt = -k x`), `T` their sum below `2^20` (S:29010–29012), every subset
keeps the pending count and the tx-count in range (`mb_count`'s `hok`) and only all of them complete the phase
(`hlast`), in any order: what `LemSync.mb_obs_all` asks of a kernel's loads on one barrier. -/
theorem tx_phase {e : E} {C : Finset E} {k : E → Nat} (he : e ∉ C) (hk : ∀ x ∈ C, 0 < k x)
    (hT : C.sum k < 2 ^ 20) :
    (∀ S ⊆ insert e C, (S.sum fun x => if x = e then 1 else 0) ≤ 1 ∧
      MbState.txOk (S.sum fun x => if x = e then ((C.sum k : Nat) : Int) else -(k x : Int)) = true ∧
      (0 ≤ (S.sum fun x => if x = e then ((C.sum k : Nat) : Int) else -(k x : Int)) ∨
        ∀ x ∈ S, (if x = e then ((C.sum k : Nat) : Int) else -(k x : Int)) ≤ 0)) ∧
    ∀ S ⊆ insert e C, (S.sum fun x => if x = e then 1 else 0) = 1 →
      (S.sum fun x => if x = e then ((C.sum k : Nat) : Int) else -(k x : Int)) = 0 → S = insert e C := by
  have hda : ∀ S : Finset E, (S.sum fun x => if x = e then 1 else 0) = if e ∈ S then 1 else 0 := fun S =>
    Finset.sum_ite_eq' S e fun _ => 1
  have hsub : ∀ S ⊆ insert e C, S.erase e ⊆ C := fun S hS x hx => by
    rcases Finset.mem_insert.1 (hS (Finset.mem_of_mem_erase hx)) with rfl | h
    · exact absurd rfl (Finset.ne_of_mem_erase hx)
    · exact h
  have hdt : ∀ S : Finset E, (S.sum fun x => if x = e then ((C.sum k : Nat) : Int) else -(k x : Int)) =
      (if e ∈ S then ((C.sum k : Nat) : Int) else 0) - ((S.erase e).sum k : Nat) := fun S => by
    have hrest : ((S.erase e).sum fun x => if x = e then ((C.sum k : Nat) : Int) else -((k x : Nat) : Int)) =
        -(((S.erase e).sum k : Nat) : Int) := by
      push_cast
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun x hx => by simp [Finset.ne_of_mem_erase hx]
    by_cases h : e ∈ S
    · rw [← Finset.add_sum_erase _ _ h, hrest]; simp [h, sub_eq_add_neg]
    · rw [Finset.erase_eq_of_notMem h] at hrest ⊢; rw [hrest]; simp [h]
  refine ⟨fun S hS => ⟨by rw [hda]; split <;> omega, ?_, ?_⟩, fun S hS h1 h2 => ?_⟩
  · have : (S.erase e).sum k ≤ C.sum k := Finset.sum_le_sum_of_subset (hsub S hS)
    rw [hdt S]
    simp only [MbState.txOk, decide_eq_true_eq]
    split <;> omega
  · by_cases h : e ∈ S
    · have : (S.erase e).sum k ≤ C.sum k := Finset.sum_le_sum_of_subset (hsub S hS)
      exact .inl (by rw [hdt S, ite_eq_left h]; omega)
    · exact .inr fun x hx => by simp [show x ≠ e from fun h' => h (h' ▸ hx)]
  · have heS : e ∈ S := by by_contra h; simp [hda, h] at h1
    rw [hdt S, ite_eq_left heS, sub_eq_zero, Nat.cast_inj] at h2
    have hC : S.erase e = C := by
      by_contra hne
      obtain ⟨x, hx, hx'⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.2 ⟨hsub S hS, hne⟩)
      have : (S.erase e).sum k < C.sum k :=
        Finset.sum_lt_sum_of_subset (hsub S hS) hx hx' (hk x hx) fun _ _ _ => Nat.zero_le _
      omega
    rw [← hC, Finset.insert_erase heS]

/-- **Rounds of an expect-tx and its copies are counted**: on a word reused by rounds (`Exec.TxWord`, count 1), each
round `u` up to a step's being one expect-tx `e u` (one arrival, the bytes of its copies `C u`) and those copies'
complete-tx (none arriving, each its `k x` bytes) meets `TxWord`'s `ok`, `last` and `full`, by `tx_phase` round by
round: a ring's or a K loop's barrier. -/
theorem tx_rounds {A : Finset E} {rd da : E → Nat} {dt : E → Int} {e : Nat → E} {C : Nat → Finset E} {k : E → Nat}
    (hR : ∀ a ∈ A, ∀ u ≤ rd a, A.filter (rd · = u) = insert (e u) (C u)) (he : ∀ u, e u ∉ C u)
    (hk : ∀ u, ∀ x ∈ C u, 0 < k x) (hT : ∀ u, (C u).sum k < 2 ^ 20)
    (hda : ∀ x ∈ A, da x = if x = e (rd x) then 1 else 0)
    (hdt : ∀ x ∈ A, dt x = if x = e (rd x) then (((C (rd x)).sum k : Nat) : Int) else -(k x : Int)) :
    (∀ u, ∀ S ⊆ A.filter (rd · = u), S.sum da ≤ 1 ∧ MbState.txOk (S.sum dt) = true ∧
      (0 ≤ S.sum dt ∨ ∀ x ∈ S, dt x ≤ 0)) ∧
    (∀ u, ∀ S ⊆ A.filter (rd · = u), S.sum da = 1 → S.sum dt = 0 → S = A.filter (rd · = u)) ∧
    ∀ a ∈ A, ∀ u < rd a, (A.filter (rd · = u)).sum da = 1 ∧ (A.filter (rd · = u)).sum dt = 0 := by
  have hS : ∀ u, ∀ S ⊆ A.filter (rd · = u), (S.sum da = S.sum fun x => if x = e u then 1 else 0) ∧
      (S.sum dt = S.sum fun x => if x = e u then (((C u).sum k : Nat) : Int) else -(k x : Int)) := fun u S hS' =>
    ⟨Finset.sum_congr rfl fun x hx => by
      obtain ⟨hxA, rfl⟩ := Finset.mem_filter.1 (hS' hx); exact hda x hxA,
     Finset.sum_congr rfl fun x hx => by
      obtain ⟨hxA, rfl⟩ := Finset.mem_filter.1 (hS' hx); exact hdt x hxA⟩
  have hcase : ∀ u, A.filter (rd · = u) = ∅ ∨ A.filter (rd · = u) = insert (e u) (C u) := fun u => by
    rcases (A.filter (rd · = u)).eq_empty_or_nonempty with h0 | ⟨a, ha⟩
    · exact .inl h0
    · obtain ⟨haA, rfl⟩ := Finset.mem_filter.1 ha
      exact .inr (hR a haA _ le_rfl)
  refine ⟨fun u S hS' => ?_, fun u S hS' h1 h2 => ?_, fun a ha u hu => ?_⟩
  · rw [(hS u S hS').1, (hS u S hS').2]
    rcases hcase u with h0 | h0
    · rw [h0, Finset.subset_empty] at hS'
      subst hS'
      simp [MbState.txOk]
    · obtain ⟨h1, h2, h3⟩ := (tx_phase (he u) (hk u) (hT u)).1 S (h0 ▸ hS')
      refine ⟨h1, h2, h3.imp id fun h x hx => ?_⟩
      obtain ⟨hxA, hx'⟩ := Finset.mem_filter.1 (hS' hx)
      rw [hdt x hxA, hx']; exact h x hx
  · rw [(hS u S hS').1] at h1
    rw [(hS u S hS').2] at h2
    rcases hcase u with h0 | h0
    · rw [h0, Finset.subset_empty] at hS'
      subst hS'
      simp at h1
    · rw [h0] at hS' ⊢
      exact (tx_phase (he u) (hk u) (hT u)).2 S hS' h1 h2
  · have hne : ∀ x ∈ C u, x ≠ e u := fun x hx => ne_of_mem_of_not_mem hx (he u)
    rw [(hS u _ subset_rfl).1, (hS u _ subset_rfl).2, hR a ha u hu.le, Finset.sum_insert (he u),
      Finset.sum_insert (he u), ite_eq_left rfl, ite_eq_left rfl,
      Finset.sum_congr rfl fun x hx => ite_eq_right (hne x hx), Finset.sum_congr rfl fun x hx => ite_eq_right (hne x hx)]
    simp [Finset.sum_neg_distrib]

/-! ## What the copy's completion publishes -/

/-- **Morally strong** (S:7099–7108): two strong operations performed in one CTA, of one proxy and footprint, whatever
their scopes: a complete-tx, at cluster scope, with a CTA-scope arrive or wait on its mbarrier. -/
theorem _root_.Lachesis.Exec.MorallyStrong.of_strong {a b : E} (hsa : G.strong a = true) (hsb : G.strong b = true)
    (hc : G.ctaOf a = G.ctaOf b) (hp : G.proxy a = G.proxy b) (hf : G.fp a = G.fp b) : G.MorallyStrong a b := by
  exact ⟨.inr ⟨.of_cta hc hsa, .of_cta hc.symm hsb⟩, hp, fun _ _ l => by simp [Exec.In, hf]⟩

/-- **A copy's accesses are bulk and completed by its signal** (`Exec.IsBulk`, `Exec.CompletedBy`): a body access of a
unit of an issue that completes as a bulk copy (`AsyncOp.bulk`), with the unit's signal, as `Exec.bulk_publishes` asks
of its `w` and `s`: a bulk copy's or tile load's read, copy and zeros' write with its complete-tx (`tile_events`). -/
theorem unit_completes {j e sg : E} {t : I.Th} {r : I.Rec} {k : Nat} {c : AsyncOp} {a b : Access I.Loc E .unit}
    (hj : G.ev j = .own t r k (.issue c)) (hc : c.bulk = true) (he : G.ev e = .unit j a) (ha : a.op.obj = false)
    (hsg : G.ev sg = .unit j b) (hb : b.op.obj = true) : G.IsBulk e ∧ G.CompletedBy e sg :=
  ⟨⟨j, by simp [Exec.issueOf, he], by simp [Exec.asyncOp, hj, hc]⟩, (Exec.obj_unit he).trans ha,
    .inl ⟨⟨j, by simp [Exec.issueOf, he], by simp [Exec.issueOf, hsg]⟩, (Exec.obj_unit hsg).trans hb⟩⟩

/-- **A tile store's read before what follows its `.read` wait** (D-RDF, at `Exec.Cross`; S:23095–23100,
S:20841–20843): a bulk-group copy's read `x` of its source (a tile store's, `store_events`), outside the Tensor Memory,
reported by a `cp.async.bulk.wait_group.read n` `b` after its issue that completes its group (`CommitsBetween`), is
caused before each generic access `y` that `b` reaches by base causality (an overwrite of the source, in the thread or
past a barrier): the wait is the crossing (`Cross`'s bulk arm, the read's completion), so no `fence.proxy.async`. -/
theorem read_before {x j b y : E} {t : I.Th} {r : I.Rec} {k : Nat} {ls : List I.Loc} {v : Val}
    (hj : G.ev j = .own t r k (.issue .bulkGroup)) (hx : G.ev x = .unit j ⟨ls, .read .weak (.feed .src) v⟩)
    (hxt : ∀ l ∈ ls, G.space l ≠ .tmem) {tb : I.Th} {rb : I.Rec} {kb n : Nat}
    (hb : G.ev b = .own tb rb kb (.asyncWait (.groupRead n))) (hg : G.CommitsBetween true j b (n + 1))
    (hy : G.proxy y = .generic) (hby : G.BasePath b y) : G.Cause x y := by
  have hi : G.Issued x j .bulkGroup := ⟨by simp [Exec.issueOf, hx], by simp [Exec.asyncOp, hj]⟩
  have hpx : G.proxy x = .async := proxy_async hx rfl hi.2 rfl hxt
  have hcb : G.CompletedBy x b := ⟨Exec.obj_unit hx, .inr ⟨j, .bulkGroup, hi,
    by simp [Exec.TrackedByArm, hb, hg, Exec.operand?, Exec.acc?, hx, Op.operand?]⟩⟩
  have hne : G.proxy x ≠ G.proxy y := by rw [hpx, hy]; decide
  have hc : G.Cross b x y :=
    .of (by rw [hpx]; decide) (by rw [hy]; decide) (.inr ⟨⟨j, hi.1, by rw [hi.2]; rfl⟩, hcb⟩)
  exact .inl ⟨fun e => hne (e ▸ rfl), .inr (hc.fenced hne (.single hby) .refl)⟩

/-- **A copy's access before a `tcgen05` operation's read of shared memory** (S:41415–41416, S:20688–20691,
S:41264–41265): a body access `w` of a copy's unit outside the Tensor Memory and not its read of a map (a bulk copy's
or tile load's write, `tile_events`), whose complete-tx `sg` an acquiring parity wait `q` observes, morally strong with it, is caused before
each read `y` outside the Tensor Memory by the unit of a `tcgen05` operation issued at `i` after an after-fence `f` after
`q` (a `tcgen05.mma`'s read through its shared-memory descriptors), where `y` is performed in `w`'s CTA: both are
asynchronous (`proxy_async`), so proxy preservation's same-block clause orders them through the complete-tx, the wait
and the after-fence (`Exec.rep_after_fence`), with no `fence.proxy.async`. The wait's observation is the count's
(`LemSync.mb_obs_all` in the first phase). -/
theorem mma_after {w sg q f i y j : E} {tj : I.Th} {rj : I.Rec} {kj : Nat} {c c' : AsyncOp}
    {a a' : Access I.Loc E .unit} {lm : List I.Loc} {dt : Int} {v' : Val}
    (hj : G.ev j = .own tj rj kj (.issue c)) (hc : c.bulk = true) (hw : G.ev w = .unit j a) (ha : a.op.obj = false)
    (hwt : ∀ l ∈ a.fp, G.space l ≠ .tmem) (hsg : G.ev sg = .unit j (.signal lm (.mb 0 dt) v'))
    {t : I.Th} {r : I.Rec} {k : Nat} {fp : List I.Loc} {sq : Strength Rd} {odd : Bool} {v : Val}
    (hq : G.ev q = .own t r k (.acc ⟨fp, .read sq (.wait (.parity odd)) v⟩)) (hacq : G.acq q = true)
    (hobs : G.Obs sg q) (hs : G.MorallyStrong sg q) (hqf : G.po q f) {tf : I.Th} {rf : I.Rec} {kf : Nat}
    (hf : G.ev f = .own tf rf kf (.fence .tcAfter)) (hfi : G.po f i) (hy : G.ev y = .unit i a')
    (ha' : a'.op.obj = false) (hi : G.asyncOp i = some c') (hc' : c'.tcgen05 = true)
    (hyt : ∀ l ∈ a'.fp, G.space l ≠ .tmem) (hcta : G.ctaOf w = G.ctaOf y)
    (hwm : ∀ b ok, a.op.operand? ≠ some (.map b ok) := by simp [Op.operand?])
    (hym : ∀ b ok, a'.op.operand? ≠ some (.map b ok) := by simp [Op.operand?]) : G.Cause w y := by
  have hpw : G.proxy w = .async :=
    proxy_async (c := c) hw ha (by simp [Exec.asyncOp, hj]) (by simp [AsyncOp.asyncProxy, hc])
      hwt hwm
  have hpy : G.proxy y = .async :=
    proxy_async hy ha' hi (by simp [AsyncOp.asyncProxy, hc']) hyt hym
  have hne : w ≠ y := by
    rintro rfl
    obtain ⟨rfl, -⟩ := Event.unit.inj (hw.symm.trans hy)
    simp only [Exec.asyncOp, hj, Option.some.injEq] at hi
    subst hi
    cases c <;> simp_all [AsyncOp.bulk, AsyncOp.tcgen05, AsyncOp.committed]
  exact rep_after_fence (unit_completes hj hc hw ha hsg (by simp [Access.signal, Op.obj, Upd.obj])).2
    (LemSync.handoff_sync (by simp [Exec.Writes, Exec.acc?, hsg, Access.signal, Op.writes])
      (by simp [Exec.rel, Exec.acc?, hsg, Access.signal, Op.rel]) hq hacq hobs hs) (not_restrictedFence_acc hq)
    hqf hf hfi ((tcgen05_of_asyncOp hi).trans hc') ⟨(Exec.obj_unit hy).trans ha', by simp [Exec.issueOf, hy]⟩
    hne (hpw.trans hpy.symm)
    (.inr hcta)

/-- **An `mbarrier.init` precedes a signal on it** whose issue it precedes in base causality (D-INIT, `Exec.MbarInitSignal`):
a copy's complete-tx is not read before the object is made, with no `fence.mbarrier_init`. -/
theorem init_signal {sg j : E} {fs : List I.Loc} {st : Strength (Rd × Wr)} {u : Upd} {v : Val}
    (hi0 : G.ev i0 = .own t0 r0 k0 (.acc ⟨fp0, .fresh c⟩)) (hsg : G.ev sg = .unit j ⟨fs, .rmw st u none v⟩)
    (hu : u.obj = true) (hfp : G.SameFp i0 sg) (hb : G.BasePath i0 j) : G.Cause i0 sg :=
  .inr (.inr ⟨⟨t0, r0, k0, fp0, c, hi0⟩, (Exec.obj_unit hsg).trans hu, hfp,
    j, by simp [Exec.issueOf, hsg], i0, j, .refl, .refl, .single hb⟩)

end Copy

end Lachesis

#print axioms Lachesis.step_cpTile
#print axioms Lachesis.step_cpTile_some
#print axioms Lachesis.step_cpTile_exists
#print axioms Lachesis.Prog.Executes.unit_events
#print axioms Lachesis.Prog.Executes.tile_events
#print axioms Lachesis.Prog.Executes.store_events
#print axioms Lachesis.tileRec_closed
#print axioms Lachesis.storeRec_closed
#print axioms Lachesis.Copy.tx_phase
#print axioms Lachesis.Copy.tx_rounds
#print axioms Lachesis.Copy.unit_completes
#print axioms Lachesis.Copy.mma_after
#print axioms Lachesis.Copy.read_before
#print axioms Lachesis.step_cpTileStore
#print axioms Lachesis.step_cpTileStore_some
