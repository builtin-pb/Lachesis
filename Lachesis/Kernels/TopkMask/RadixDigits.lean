import Kernels.TopkMask.RadixLocal
import Kernels.TopkMask.RadixJoin

/-! # The four passes of the ordinary path, K456–718

One counter indexes the current digit. A second counter starts at the
number of group meetings preceding this row. The 25 block barriers per
digit are independent of which keys match the prefix. -/

namespace Lachesis.TopkMask.Radix
open Front Flow
set_option Elab.async false

variable {S : Launches} {t : S.Thread} {state i phase r d n m : Nat}
  {bad : Record → Prop} {tail : Route}

/-- Each digit reads a fresh pair. The last continuation reads the
completed pivot at PC585. -/
def pass (t : S.Thread) (i phase d : Nat) (tail : Route) : Route :=
  Script.ask 374 fun m y k =>
    let p := (y.own 0).loaded 4 (k.num 0)
    let rank := (y.own 1).loaded 4 (k.num 1)
    (Action.reads (Election.pair t 2048) y, m,
      Local.script t d p (join t i phase d p rank tail))

def digits (t : S.Thread) (i phase : Nat) : Nat → Nat → Route → Route
  | _, 0, tail => tail
  | d, count+1, tail => pass t i phase d (digits t i phase (d+1) count tail)

local notation "Walk" => Go (S.prog.env t) (fun _ _ => True)
  (Script.plan (A := Nat) (S.prog.env t) bad) (fun _ => True)

theorem pass_go (H : History S) (hc : Call state t.1.val S.launches[t.1])
    (hi : i < 21) (hs : phase ≤ 105) (hd : d < 4)
    (more : Walk (n+1) (if d+1 = 4 then 584 else 369) (m+25)
      (carry t state i phase r (d+1)) tail) :
    Walk (n+1001) 369 m (carry t state i phase r d) (pass t i phase d tail) := by
  have h := H.ofText t
  refine digit_start h (H.tid t) hi hd rfl rfl rfl ?_
  refine Action.load (pc := 374) h rfl rfl rfl (Election.pair_elems t H (.inl rfl)) ?_
  intro y k
  refine ⟨some 374, _, Script.asked y k rfl, ?_⟩
  let p := (y.own 0).loaded 4 (k.num 0)
  let rank := (y.own 1).loaded 4 (k.num 1)
  refine slot (u := 4*i+d) h (by omega) rfl ?_
  have suffix := join_go (p := p) (rank := rank) (m := m+1) H hc hi hs hd more
  refine Go.sel ?_ ((Local.go (n := n+151) (m := m) H hd suffix).mono (by omega))
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, Lane.Count.restore (bound := 306) 11
    rfl rfl (carry_live t state i phase r d)⟩

private theorem loop_go (H : History S) (hc : Call state t.1.val S.launches[t.1])
    (hi : i < 21) (hs : phase ≤ 105) (count : Nat) (hd : d + count = 4)
    (more : Walk (n+1) 584 (m+25*count) (Lane.work t state i phase r) tail) :
    Walk (n+1000*count+1) (if d = 4 then 584 else 369) m (carry t state i phase r d)
      (digits t i phase d count tail) := by
  induction count generalizing d m with
  | zero =>
    rw [ite_eq_left (show d = 4 by omega), digits]
    exact Go.sel (Lane.Count.restore (bound := 173) 2 rfl rfl
      (Lane.live_work t state i phase r)) more
  | succ count ih =>
    have next := ih (d := d+1) (m := m+25) (by omega)
      (by rw [show m+25+25*count = m+25*(count+1) by omega]; exact more)
    rw [ite_eq_right (show d ≠ 4 by omega), digits,
      show n+1000*(count+1)+1 = n+1000*count+1001 by omega]
    exact pass_go H hc hi hs (by omega) next

theorem digits_go (H : History S) (hc : Call state t.1.val S.launches[t.1])
    (hi : i < 21) (hs : phase ≤ 105)
    (more : Walk (n+1) 584 (m+100) (Lane.work t state i phase r) tail) :
    Walk (n+4003) 367 m (Lane.work t state i phase r) (digits t i phase 0 4 tail) := by
  have h := H.ofText t
  refine Go.alu (pc := 367) (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 368) (ns := [phase]) (w := phase) h rfl rfl rfl rfl rfl rfl ?_
  exact loop_go (d := 0) (m := m) H hc hi hs 4 rfl more

end Lachesis.TopkMask.Radix
#print axioms Lachesis.TopkMask.Radix.digits_go
