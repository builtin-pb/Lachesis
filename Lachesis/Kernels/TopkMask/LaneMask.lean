import Kernels.TopkMask.LaneSingle

/-! # From the pivot to the end of the masked row

All admitted spans are multiples of four. The cursor for the scalar
remainder is at least the span, so PC676 branches directly to PC752.
The next row inherits a phase counter advanced by five.
-/

namespace Lachesis.TopkMask.Lane
open Front Flow
variable {S : Launches} {state i phase r n m : Nat} {bad : Record → Prop}

def maskPass (t : S.Thread) (r : Nat) (tail : Route) : Route :=
  pivot t fun v => masked t r (Radix.unkey (v%2^32)) tail 0

private theorem finish (H : History S) {t : S.Thread} {tail : Route} (hp : phase ≤ 100)
    (cont : Go (S.prog.env t) (fun _ _ => True) (Script.plan (S.prog.env t) bad)
        (fun _ => True) n 752 m (rowRegs t state i (phase+5)) tail) :
    Go (S.prog.env t) (fun _ _ => True) (Script.plan (S.prog.env t) bad)
        (fun _ => True) (n+3) 674 m (work t state i phase r) tail := by
  have txt := H.ofText t
  obtain ⟨_,h⟩ := H.call t.1
  have hl := h.span_bounds (Nat.mod_lt t.2.1.val (by decide : 0 < 3))
  have hu := H.tid t
  let L := span S.launches[t.1].ℓ (t.2.1.val % 3)
  refine Go.alu (pc := 674) (ns := [phase,5]) (w := phase+5) txt
    rfl rfl rfl rfl rfl (by rw [a_add,Nat.mod_eq_of_lt (by omega)]) ?_
  refine Go.alu (pc := 675) (ns := [L+t.2.2.val,L]) (w := 1) txt
    rfl rfl rfl rfl rfl (by rw [a_geu]; exact ind_one (by omega)) ?_
  refine Go.taken (pc := 676) (w := 1) txt rfl rfl rfl (by decide) ?_
  exact Go.sel (by repeat' first | exact trivial | refine ⟨rfl,?_⟩) cont

theorem mask_go (H : History S) (t : S.Thread) (tail : Route)
    (hr : r < rows S.launches[t.1].ℓ) (hp : phase ≤ 100)
    (cont : Go (S.prog.env t) (fun _ _ => True) (Script.plan (S.prog.env t) bad)
        (fun _ => True) n 752 (m+7) (rowRegs t state i (phase+5)) tail) :
    Go (S.prog.env t) (fun _ _ => True) (Script.plan (S.prog.env t) bad)
        (fun _ => True) (n+816) 584 m (work t state i phase r) (maskPass t r tail) := by
  refine pivot_go (n := n+239) (tail := fun v => masked t r (Radix.unkey (v%2^32)) tail 0) H ?_
  intro v
  exact Output.first H hr (Output.toPairs H (Output.allPairs H hr (finish H hp cont)))

end Lachesis.TopkMask.Lane
#print axioms Lachesis.TopkMask.Lane.mask_go
