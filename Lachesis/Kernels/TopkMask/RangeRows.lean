import Kernels.TopkMask.RangeEntry
import Kernels.TopkMask.RangeLimit
import Kernels.TopkMask.RangeSteps

/-! # The boundary of one row iteration

Register 68 counts rows assigned to the block group. Register 70
counts phases, one on a copy and five on a full radix pass. They are
the only live registers changed from one row test to the next. -/

namespace Lachesis.TopkMask
open Front Flow

variable {S : Launches} {Q T : Type}

def rowRegs (t : S.Thread) (state i phase : Nat) : Regs :=
  let l := S.launches[t.1].ℓ
  let a := t.2.1.val / 3
  let c := t.2.1.val % 3
  let u := t.2.2.val
  let L := span l c
  let base := state + 3104 * a
  [(70, phase), (69, if c = 0 ∧ u < 256 then 0 else 1), (68, i), (67, rounds l),
   (66, 3120 + 4 * (L + u)), (64, L + u + c * chunk l), (63, 3120 + 16 * u),
   (60, 4 * u + c * chunk l), (58, L + u + 3072), (57, L + u + 2048), (56, 0), (55, 1023),
   (51, 4 * u + 4096), (50, (L - 1 - 4 * u) &&& 4096), (49, L - 1 - u),
   (46, L + u + 1024), (45, L - 1 - 4 * u), (43, 1040 + 4 * u), (41, c ||| u),
   (40, base + u * 4), (35, base + 3080), (34, L + u), (33, c * chunk l), (32, 4 * u),
   (31, L), (30, L), (21, groups l), (19, base), (18, base), (16, u), (15, a),
   (12, l.arg 0), (11, l.arg 1), (10, 3), (7, rows l), (6, vocab l), (5, l.arg 2)]

def resetRegs (t : S.Thread) (state phase : Nat) : Regs :=
  let base := state + 3104 * (t.2.1.val / 3)
  [(25, phase + 1), (19, base), (18, base), (16, t.2.2.val), (10, 3)]

namespace History
variable (H : History S) {P : Plan (Option Nat × Loc) Q T} {t : S.Thread}
  {n m i state phase : Nat} {q : Q}
include H

/-- K115–116. The loaded value can be arbitrary at this point in
the simulation. Only its low 32 bits enter the comparison. -/
theorem choose {b : Regs} {x : Nat} (hx : b.lookup 73 = some x)
    (hv : b.lookup 6 = some (vocab S.launches[t.1].ℓ))
    (radix : x % 2 ^ 32 < vocab S.launches[t.1].ℓ →
      Go (S.prog.env t) (fun _ _ => True) P (fun _ => True) n 196 m ((78, 1) :: b) q)
    (copy : vocab S.launches[t.1].ℓ ≤ x % 2 ^ 32 →
      Go (S.prog.env t) (fun _ _ => True) P (fun _ => True) n 81 m ((78, 0) :: b) q) :
    Go (S.prog.env t) (fun _ _ => True) P (fun _ => True) (n + 2) 79 m b q := by
  obtain ⟨_, hc⟩ := H.call t.1
  have hl := hc.width.2.2.trans_lt (by decide : 3 * 57588 < 2 ^ 32)
  let v := vocab S.launches[t.1].ℓ
  have cmp : AluOp.apply (.setp .lt 32 false) [x, v] = ind (x % 2 ^ 32 < v) := by
    rw [a_ltu, Nat.mod_eq_of_lt hl]
  have src : vals 0 b [.reg 73, .reg 6] = some [x, v] := by simp only [vals, opd, hx, hv, v]
  have h := H.ofText t
  by_cases ht : x % 2 ^ 32 < v
  · refine Go.alu (pc := 79) h rfl rfl src rfl rfl (cmp.trans (ind_one ht)) ?_
    exact Go.taken (pc := 80) (w := 1) h rfl rfl rfl (by decide) (radix ht)
  · refine Go.alu (pc := 79) h rfl rfl src rfl rfl (cmp.trans (ind_zero ht)) ?_
    exact Go.past (pc := 80) (w := 0) h rfl rfl rfl rfl (copy (Nat.le_of_not_lt ht))

/-- PC69–71. The final group may run out of rows before the last round. -/
theorem row_test (hc : Call state t.1.val S.launches[t.1]) (hi : i < rounds S.launches[t.1].ℓ) :
    let l := S.launches[t.1].ℓ
    let r := row l (t.2.1.val / 3) i
    (r < rows l → Go (S.prog.env t) (fun _ _ => True) P (fun _ => True)
      n 72 m ((71, r) :: rowRegs t state i phase) q) →
    (rows l ≤ r → Go (S.prog.env t) (fun _ _ => True) P (fun _ => True)
      n 755 m (rowRegs t state i phase) q) →
    Go (S.prog.env t) (fun _ _ => True) P (fun _ => True) (n + 3) 69 m (rowRegs t state i phase) q := by
  intro l r body done
  have h := H.ofText t
  have ht := H.cta t
  have hr : r < 2 ^ 32 := (hc.row_bound (by omega) hi).trans_lt (by decide)
  have hn : rows l < 2 ^ 32 := hc.batch.2.trans_lt (by decide)
  have cmp : AluOp.apply (.setp .ge 32 false) [r, rows l] = ind (rows l ≤ r) := by
    rw [a_geu, Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hn]
  refine Go.alu (pc := 69) (ns := [i, groups l, t.2.1.val / 3]) (w := r) h rfl rfl
    rfl rfl rfl ((a_mad ..).trans (Nat.mod_eq_of_lt hr)) ?_
  by_cases he : rows l ≤ r
  · refine Go.alu (pc := 70) (ns := [r, rows l]) h rfl rfl rfl rfl rfl (cmp.trans (ind_one he)) ?_
    refine Go.taken (pc := 71) (w := 1) h rfl rfl rfl (by decide) ?_
    exact Go.sel (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩) (done he)
  · refine Go.alu (pc := 70) (ns := [r, rows l]) h rfl rfl rfl rfl rfl (cmp.trans (ind_zero he)) ?_
    refine Go.past (pc := 71) (w := 0) h rfl rfl rfl rfl ?_
    exact Go.sel (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩) (body (Nat.lt_of_not_ge he))

/-- PC752–754. Increment the round once on both paths. -/
theorem row_next (hc : Call state t.1.val S.launches[t.1]) (hi : i < rounds S.launches[t.1].ℓ)
    (more : i + 1 < rounds S.launches[t.1].ℓ →
      Go (S.prog.env t) (fun _ _ => True) P (fun _ => True) n 69 m (rowRegs t state (i + 1) phase) q)
    (done : i + 1 = rounds S.launches[t.1].ℓ →
      Go (S.prog.env t) (fun _ _ => True) P (fun _ => True) n 755 m (rowRegs t state (i + 1) phase) q) :
    Go (S.prog.env t) (fun _ _ => True) P (fun _ => True) (n + 3) 752 m (rowRegs t state i phase) q := by
  have h := H.ofText t
  let z := rounds S.launches[t.1].ℓ
  have hz : z < 2 ^ 32 := by have := hc.rounds_bounds; unfold z; omega
  have hi' : i + 1 < 2 ^ 32 := lt_of_le_of_lt hi hz
  have cmp : AluOp.apply (.setp .lt 32 false) [i + 1, z] = ind (i + 1 < z) := by
    rw [a_ltu, Nat.mod_eq_of_lt hi', Nat.mod_eq_of_lt hz]
  refine Go.alu (pc := 752) (ns := [i, 1]) (w := i + 1) h rfl rfl rfl rfl rfl
    ((a_add ..).trans (Nat.mod_eq_of_lt hi')) ?_
  by_cases he : i + 1 < z
  · refine Go.alu (pc := 753) (ns := [i + 1, z]) h rfl rfl rfl rfl rfl (cmp.trans (ind_one he)) ?_
    refine Go.taken (pc := 754) (w := 1) h rfl rfl rfl (by decide) ?_
    exact Go.sel (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩) (more he)
  · refine Go.alu (pc := 753) (ns := [i + 1, z]) h rfl rfl rfl rfl rfl (cmp.trans (ind_zero he)) ?_
    refine Go.past (pc := 754) (w := 0) h rfl rfl rfl rfl ?_
    have eq : i + 1 = z := Nat.le_antisymm hi (Nat.le_of_not_lt he)
    exact Go.sel (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩) (done eq)

/-- PC755. Register 25 will be multiplied by three at PC759. -/
theorem to_reset (hp : phase ≤ 105)
    (cont : Go (S.prog.env t) (fun _ _ => True) P (fun _ => True) n Site.last m (resetRegs t state phase) q) :
    Go (S.prog.env t) (fun _ _ => True) P (fun _ => True) (n + 1) 755 m (rowRegs t state i phase) q := by
  refine Go.alu (pc := 755) (ns := [phase, 1]) (w := phase + 1) (H.ofText t) rfl rfl rfl rfl rfl
    ((a_add ..).trans (Nat.mod_eq_of_lt (by omega))) ?_
  exact Go.sel (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩) cont

end History
end Lachesis.TopkMask
#print axioms Lachesis.TopkMask.History.choose
#print axioms Lachesis.TopkMask.History.row_test
#print axioms Lachesis.TopkMask.History.row_next
#print axioms Lachesis.TopkMask.History.to_reset
