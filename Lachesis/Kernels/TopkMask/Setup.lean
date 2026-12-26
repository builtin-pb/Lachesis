import Kernels.TopkMask.Signal
import Kernels.TopkMask.RadixVote
import Kernels.TopkMask.LanePivot

/-! # The initial radix meeting (K416–452)

After staging, the leader in each block installs the prefix zero
and the rank k. One leader per group zeros the auxiliary output
counter after the meeting. It is never read on this specialization. -/

namespace Lachesis.TopkMask.Setup
open Front Flow Radix.Election
variable {S : Launches} {t : S.Thread} {state n m k r i phase : Nat}
    {bad : Record → Prop} {tail : Route}

local notation "Walk" => Go (S.prog.env t) (fun _ _ => True)
  (Script.plan (A := Nat) (S.prog.env t) bad) (fun _ => True)

def zeroAux (t : S.Thread) (tail : Route) : Route :=
  if t.2.1.val % 3 = 0 ∧ t.2.2.val = 0 then
    Script.put 363 ⟨[[.fence (.thread .acqRel .gpu)]], []⟩ <|
    Script.put 366 (Action.writes (.strong .release .gpu) [stateWord t 3084] [0]) tail
  else tail

def publish (t : S.Thread) (phase : Nat) (tail : Route) : Route :=
  let env := S.prog.env t
  let rest := Bar.sync env Site.startWait (Bar.sync env Site.aux (zeroAux t tail))
  Bar.sync env Site.seed <|
    if t.2.2.val = 0 then Signal.mark t 352 (Signal.listen t 358 (3*(phase+1)) rest)
    else rest

def script (t : S.Thread) (k phase : Nat) (tail : Route) : Route :=
  let q := publish t phase tail
  Bar.sync (S.prog.env t) Site.keys <|
    if t.2.2.val = 0 then
      Script.put 348 (Action.writes .weak (pair t 2048) [0,k]) q
    else q

private theorem zero_go (H : History S) (hc : Call state t.1.val S.launches[t.1])
    (cont : Walk n 367 (m+2) (Lane.work t state i phase r) tail) :
    Walk (n+8) 359 m (Lane.work t state i phase r)
      (Bar.sync (S.prog.env t) Site.startWait (Bar.sync (S.prog.env t) Site.aux (zeroAux t tail))) := by
  have h := H.ofText t
  have hu := H.tid t
  let x := (t.2.1.val % 3) ||| t.2.2.val
  have hx : x < 1024 := Nat.or_lt_two_pow (n := 10) (by omega) hu
  refine Go.alu (pc := 359) (ns := [x,0]) h rfl rfl rfl rfl rfl (Reset.nonzero hx) ?_
  refine Bar.go (pc := Site.startWait) H rfl rfl ?_
  refine Bar.go (pc := Site.aux) H rfl rfl ?_
  rw [zeroAux]
  split
  · rename_i yes
    have he : x = 0 := Nat.or_eq_zero_iff.mpr yes
    obtain ⟨bd, mem⟩ := H.state_at hc (o := 3084) (by decide) rfl
    have elem : (S.prog.env t).elems (.sp .global) 4 1 (groupBase t state + 3084) =
        some [stateWord t 3084] := by rw [Env.elems_one, mem]; rfl
    refine Go.past (pc := 362) (w := ind (x ≠ 0)) h rfl rfl rfl (ind_zero (not_not.mpr he)) ?_
    refine Action.fence (pc := 363) (tag := some 363) h rfl rfl Script.puts ?_
    refine Go.alu (pc := 364) (ns := [groupBase t state,3084])
      (w := groupBase t state + 3084) h rfl rfl rfl rfl rfl
      ((a_add ..).trans (Nat.mod_eq_of_lt (by omega))) ?_
    refine Go.alu (pc := 365) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
    refine Action.store (pc := 366) (vs := [0]) (tag := some 366)
      h rfl rfl ?_ rfl elem Script.puts ?_
    · change some (ofInt 64 (((groupBase t state + 3084 : Nat) : Int) + 0)) = _
      rw [Int.add_zero, ofInt_nat (by omega)]
    exact Go.sel (Lane.Count.restore (bound := 173) 3 rfl rfl (Lane.live_work ..)) cont
  · rename_i no
    have he : x ≠ 0 := fun hx => no (Nat.or_eq_zero_iff.mp hx)
    refine Go.taken (pc := 362) (w := ind (x ≠ 0)) h rfl rfl rfl
      (by rw [ind_one he]; decide) ?_
    exact Go.sel (Lane.Count.restore (bound := 173) 1 rfl rfl (Lane.live_work ..))
      (cont.mono (by omega))

private theorem publish_go (H : History S) (hc : Call state t.1.val S.launches[t.1])
    (hs : phase ≤ 100)
    (cont : Walk n 367 (m+3) (Lane.work t state i phase r) tail) :
    Walk (n+18) 349 m (Lane.work t state i phase r) (publish t phase tail) := by
  have h := H.ofText t
  have hu := H.tid t
  have after := zero_go (m := m+1) H hc cont
  refine Go.alu (pc := 349) (ns := [t.2.2.val,0]) h rfl rfl rfl rfl rfl (Reset.nonzero hu) ?_
  refine Bar.go (pc := Site.seed) H rfl rfl ?_
  by_cases he : t.2.2.val = 0
  · rw [ite_eq_left he]
    have eq := ind_zero (not_not.mpr he)
    refine Go.past (pc := 351) h rfl rfl rfl eq ?_
    refine Signal.mark_go (pc := 352) (d := 296) H hc (.inr (.inl ⟨rfl,rfl⟩)) rfl ?_
    refine Go.alu (pc := 355) (ns := [t.2.2.val,0]) h rfl rfl rfl rfl rfl (Reset.nonzero hu) ?_
    refine Go.past (pc := 356) h rfl rfl rfl eq ?_
    refine Go.alu (pc := 357) (ns := [3,phase,3]) (w := 3*(phase+1))
      h rfl rfl rfl rfl rfl (by rw [a_mad]; omega) ?_
    refine Signal.listen_go (pc := 358) (d := 299) (threshold := 3*(phase+1))
      H hc (.inr (.inl ⟨rfl,rfl⟩)) rfl rfl (by omega) (by omega) ?_
    intro x y
    exact Go.sel (Lane.Count.restore (bound := 173) 6 rfl rfl (Lane.live_work ..)) after
  · rw [ite_eq_right he]
    have ne : ind (t.2.2.val ≠ 0) ≠ 0 := by rw [ind_one he]; decide
    refine Go.taken (pc := 351) h rfl rfl rfl ne ?_
    refine Go.alu (pc := 355) (ns := [t.2.2.val,0]) h rfl rfl rfl rfl rfl (Reset.nonzero hu) ?_
    refine Go.taken (pc := 356) h rfl rfl rfl ne ?_
    exact Go.sel (Lane.Count.restore (bound := 173) 2 rfl rfl (Lane.live_work ..))
      (after.mono (by omega))

theorem go (H : History S) (hc : Call state t.1.val S.launches[t.1])
    (hs : phase ≤ 100)
    (cont : Walk n 367 (m+4) (Lane.work t state i phase r) tail) :
    Walk (n+23) 344 m ((73,k)::Lane.work t state i phase r) (script t k phase tail) := by
  have h := H.ofText t
  have hu := H.tid t
  have after := publish_go (m := m+1) H hc hs cont
  refine Go.alu (pc := 344) (ns := [t.2.2.val,0]) h rfl rfl rfl rfl rfl (Reset.nonzero hu) ?_
  refine Bar.go (pc := Site.keys) H rfl rfl ?_
  by_cases he : t.2.2.val = 0
  · rw [ite_eq_left he]
    refine Go.past (pc := 346) h rfl rfl rfl (ind_zero (not_not.mpr he)) ?_
    refine Go.alu (pc := 347) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
    refine Action.store (pc := 348) (vs := [0,k]) (tag := some 348)
      h rfl rfl rfl rfl (pair_elems t H (Or.inl rfl)) Script.puts ?_
    exact Go.sel (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩) after
  · rw [ite_eq_right he]
    refine Go.taken (pc := 346) (w := ind (t.2.2.val ≠ 0)) h rfl rfl rfl
      (by rw [ind_one he]; decide) ?_
    exact Go.sel (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩) (after.mono (by omega))

end Lachesis.TopkMask.Setup
#print axioms Lachesis.TopkMask.Setup.go
