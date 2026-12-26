import Kernels.TopkMask.RadixFrame
import Kernels.TopkMask.Signal

/-! # K541–577. Prepare the next slot and wait for this one.

Only the first block clears the next slot. The block barrier at K553
orders both those stores and the current increments before release. -/

namespace Lachesis.TopkMask.Radix
open Front Flow
set_option Elab.async false

variable {S : Launches} (t : S.Thread)

def clear (j : Nat) (tail : Route) : Route :=
  if t.2.1.val % 3 = 0 ∧ t.2.2.val < 256 then
    Script.put 452 (Action.writes .weak [stateWord t (Scan.offset t j)] [0]) tail
  else tail

def wait (u : Nat) (tail : Route) : Route :=
  let e := S.prog.env t
  let after := Bar.sync e Site.binWait tail
  Bar.sync e Site.sent <|
    if t.2.2.val = 0 then Signal.mark t 456 (Signal.listen t 462 (3*(u+2)) after)
    else after

variable {t} {state i phase r d p rank n m : Nat} {bad : Record → Prop} {tail : Route}

local notation "Walk" => Go (S.prog.env t) (fun _ _ => True)
  (Script.plan (A := Nat) (S.prog.env t) bad) (fun _ => True)

theorem clear_go (H : History S) (hc : Call state t.1.val S.launches[t.1])
    (hi : i < 21) (hd : d < 4)
    (more : Walk n 453 m (addressed t state i phase r d p rank) tail) :
    Walk (n+10) 443 m (addressed t state i phase r d p rank)
      (clear t ((4*i+d+1)%3) tail) := by
  have h := H.ofText t
  let u := t.2.2.val
  let v := 4*i+d+1
  let j := v%3
  let base := groupBase t state
  let test := if t.2.1.val % 3 = 0 ∧ t.2.2.val < 256 then 0 else 1
  have hj : j < 3 := Nat.mod_lt _ (by decide)
  have hv : v < 85 := by unfold v; omega
  unfold clear
  split
  · rename_i yes
    have hu : u < 256 := yes.2
    let off := Scan.offset t j
    obtain ⟨bound, mem⟩ := H.state_at hc (o := off) (by unfold off Scan.offset; omega)
      (by unfold off Scan.offset; omega)
    have elem : (S.prog.env t).elems (.sp .global) 4 1 (base + off) =
        some [stateWord t off] := by rw [Env.elems_one, mem]; rfl
    have addr : AluOp.apply (.add 64) [base + u*4,1024*j] = base + off := by
      rw [a_add, show base + u*4 + 1024*j = base + off by unfold off Scan.offset u; omega,
        Nat.mod_eq_of_lt (by unfold base; omega)]
    let a := AluOp.apply (.mulHi 32 false) [v,2863311531]
    let b := AluOp.apply (.mulLo 32) [v/3,3]
    refine Go.past (pc := 443) (w := test) h rfl rfl rfl (ite_eq_left yes) ?_
    refine Go.alu (pc := 444) (ns := [4*i+d,1]) (w := v) h rfl rfl rfl rfl rfl
      ((a_add ..).trans (Nat.mod_eq_of_lt (by omega))) ?_
    refine Go.alu (pc := 445) (ns := [v,2863311531]) (w := a) h rfl rfl rfl rfl rfl rfl ?_
    refine Go.alu (pc := 446) (ns := [a,1]) (w := v/3) h rfl rfl rfl rfl rfl (slot_div v hv) ?_
    refine Go.alu (pc := 447) (ns := [v/3,3]) (w := b) h rfl rfl rfl rfl rfl rfl ?_
    refine Go.alu (pc := 448) (ns := [v,b]) (w := j) h rfl rfl rfl rfl rfl (slot_rem v hv) ?_
    refine Go.alu (pc := 449) (ns := [j,1024]) (w := 1024*j) h rfl rfl rfl rfl rfl
      ((a_wide (by omega) (by decide)).trans (Nat.mul_comm ..)) ?_
    refine Go.alu (pc := 450) (ns := [base+u*4,1024*j]) (w := base+off)
      h rfl rfl rfl rfl rfl addr ?_
    refine Go.alu (pc := 451) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
    refine Action.store (pc := 452) (vs := [0]) h rfl rfl ?_ rfl elem Script.puts ?_
    · change some (ofInt 64 (((base + off : Nat) : Int) + 0)) = _
      rw [Int.add_zero, ofInt_nat (by unfold base; omega)]
    exact Go.sel (Lane.Count.restore (bound := 363) 8 rfl rfl
      (addressed_live t state i phase r d p rank)) more
  · rename_i no
    have ne : test ≠ 0 := by unfold test; rw [ite_eq_right no]; decide
    exact Go.taken (pc := 443) (w := test) h rfl rfl rfl ne (more.mono (by omega))

theorem wait_go (H : History S) (hc : Call state t.1.val S.launches[t.1])
    (hs : phase ≤ 105) (hd : d < 4)
    (more : Walk (n+1) Site.readBins (m+2) (flagged t state i phase r d p rank) tail) :
    Walk (n+12) 453 m (addressed t state i phase r d p rank) (wait t (phase+d) tail) := by
  have h := H.ofText t
  let u := phase+d
  let test := ind (t.2.2.val ≠ 0)
  have next := Bar.go (pc := Site.binWait) (m := m+1) (n := n) H rfl rfl more
  refine Go.alu (pc := 453) (ns := [t.2.2.val,0]) (w := test)
    h rfl rfl rfl rfl rfl (Reset.nonzero (H.tid t)) ?_
  dsimp only [wait]
  refine Bar.go (pc := Site.sent) H rfl rfl ?_
  split
  · rename_i leader
    have zero : test = 0 := ind_zero (not_not.mpr leader)
    refine Go.past (pc := 455) (w := test) h rfl rfl rfl zero ?_
    refine Signal.mark_go (pc := 456) (d := 375) H hc (.inr (.inr ⟨rfl,rfl⟩)) rfl ?_
    refine Go.past (pc := 459) (w := test) h rfl rfl rfl zero ?_
    refine Go.alu (pc := 460) (ns := [u,2]) (w := u+2) h rfl rfl rfl rfl rfl
      ((a_add ..).trans (Nat.mod_eq_of_lt (by unfold u; omega))) ?_
    refine Go.alu (pc := 461) (ns := [u+2,3]) (w := 3*(u+2)) h rfl rfl rfl rfl rfl ?_ ?_
    · rw [a_mul, Nat.mod_eq_of_lt (by unfold u; omega), Nat.mul_comm]
    refine Signal.listen_go (pc := 462) (d := 378) (threshold := 3*(u+2))
      H hc (.inr (.inr ⟨rfl,rfl⟩)) rfl rfl (by omega) (by unfold u; omega) ?_
    intro x y
    exact Go.sel (Lane.Count.restore (bound := 375) 5 rfl rfl
      (flagged_live t state i phase r d p rank)) next
  · rename_i other
    have ne : test ≠ 0 := ind_ne.mpr other
    refine Go.taken (pc := 455) (w := test) h rfl rfl rfl ne ?_
    exact Go.taken (pc := 459) (w := test) h rfl rfl rfl ne (next.mono (by omega))

end Lachesis.TopkMask.Radix
#print axioms Lachesis.TopkMask.Radix.clear_go
#print axioms Lachesis.TopkMask.Radix.wait_go
