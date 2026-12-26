import Kernels.TopkMask.RadixPublish
import Kernels.TopkMask.RadixPrepare
import Kernels.TopkMask.RadixElection

/-! # From the completed local histogram to the next pass -/

namespace Lachesis.TopkMask.Radix
open Front Flow
set_option Elab.async false

variable {S : Launches} {state i phase r d p rank n m : Nat}
  {t : S.Thread} {bad : Record → Prop} {tail : Route}

def join (t : S.Thread) (i phase d p rank : Nat) (tail : Route) : Route :=
  let j := 4*i+d
  publish t (j%3) <|
  clear t ((j+1)%3) <|
  wait t (phase+d) <|
  Scan.copy t (j%3) <|
  Scan.script t (Election.script t d p rank tail) 0 8

local notation "Walk" => Go (S.prog.env t) (fun _ _ => True)
  (Script.plan (A := Nat) (S.prog.env t) bad) (fun _ => True)

/-- PC433–583. Three barriers before the copy, two around the copy,
sixteen during the scan and three during the election. -/
theorem join_go (H : History S) (hc : Call state t.1.val S.launches[t.1])
    (hi : i < 21) (hs : phase ≤ 105) (hd : d < 4)
    (more : Walk (n+1) (if d+1 = 4 then 584 else 369) (m+24)
      (carry t state i phase r (d+1)) tail) :
    Walk (n+152) Site.localBins m (frame t state i phase r d p rank) (join t i phase d p rank tail) := by
  have hb := scan_inputs t state i phase r d p rank
  refine publish_go (n := n+141) H hc ?_
  refine clear_go H hc hi hd ?_
  refine wait_go (n := n+120) H hc hs hd ?_
  refine Scan.copy_go (n := n+115) H hc hb (Nat.mod_lt _ (by decide)) rfl rfl ?_
  refine Scan.go (n := n+27) (a := 0) H hb 8 (by decide) ?_
  refine Election.go (n := n) (u := phase+d) H hb hd (by omega) rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel ?_ more
  exact ⟨rfl, rfl, Lane.Count.restore (bound := 173) 13 rfl rfl
    (Lane.live_work t state i phase r)⟩

end Lachesis.TopkMask.Radix
#print axioms Lachesis.TopkMask.Radix.join_go
