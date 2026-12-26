import Kernels.TopkMask.Code
import Kernels.TopkMask.RangeMemory
import Proofs.Kit.Flow.Arith

/-! # The k pointer at K108–113

The host always supplies the vector of k values. For store address
analysis the load need not yet be known to return the host's value. -/

namespace Lachesis.TopkMask
open Front Flow

variable {S : Launches} {Q T : Type}

def kRecord (t : S.Thread) (r : Nat) (v : Val) : StepOut (Option Nat × Loc) :=
  ⟨[[.acc ⟨(List.range 4).map (fun i => (some t.1.val, .heap 1 (4 * r + i))),
    .read .weak .ret v⟩]], []⟩

def kRegs (t : S.Thread) (r x : Nat) : Regs :=
  let p := S.launches[t.1].ℓ.arg 2
  [(73, x), (77, p + 4 * r), (76, 4 * r), (75, p), (74, 0)]

private theorem cmp_null {p : Nat} (hp : p ≠ 0) (hlt : p < 2 ^ 64) :
    AluOp.apply (.setp .eq 64 true) [p, 0] = 0 := by
  have ne : toInt 64 p ≠ toInt 64 0 := by
    change toInt 64 p ≠ 0
    unfold toInt
    split <;> omega
  simp [AluOp.apply, Cmp.on, Cmp.test, ne]

namespace History
variable (H : History S) {P : Plan (Option Nat × Loc) Q T} {t : S.Thread}
    {n m : Nat} {b : Regs} {q : Q}
include H

theorem limit {r : Nat} (hr : r < rows S.launches[t.1].ℓ)
    (hp : b.lookup 5 = some (S.launches[t.1].ℓ.arg 2)) (hrow : b.lookup 71 = some r)
    (edge : ∀ (v : Val) (pick : Nat), ∃ tg q', P.does m q (kRecord t r v) tg m q' ∧
      Go (S.prog.env t) (fun _ _ => True) P (fun _ => True) n 79 m
        (kRegs t r (v.loaded 4 pick) ++ b) q') :
    Go (S.prog.env t) (fun _ _ => True) P (fun _ => True) (n + 6) 73 m b q := by
  obtain ⟨_, hc⟩ := H.call t.1
  let p := S.launches[t.1].ℓ.arg 2
  obtain ⟨bound, hb⟩ := hc.limit_bytes H.accepts t.2 hr
  have hlt : p + 4 * r < 2 ^ 64 := by unfold p; omega
  have hr' : r < 2 ^ 32 := by have := hc.batch; omega
  have hw : AluOp.apply (.mulWide 32 false) [r, 4] = 4 * r :=
    (a_wide hr' (by decide)).trans (Nat.mul_comm ..)
  have ha := H.ofText t
  refine Go.alu (pc := 73) (ns := [p, 0]) (w := 0) ha rfl rfl
    (by simp [vals, opd, hp, p]) rfl rfl (cmp_null hc.aligned.2.1 (by omega)) ?_
  refine Go.past (pc := 74) (w := 0) ha rfl rfl rfl rfl ?_
  refine Go.alu (pc := 75) (ns := [p]) (w := p) ha rfl rfl
    (by simp [vals, opd, List.lookup_cons, hp, p]) rfl rfl rfl ?_
  refine Go.alu (pc := 76) (ns := [r, 4]) (w := 4 * r) ha rfl rfl
    (by simp [vals, opd, List.lookup_cons, hrow]) rfl rfl hw ?_
  refine Go.alu (pc := 77) (ns := [p, 4 * r]) (w := p + 4 * r) ha rfl rfl rfl rfl rfl
    ((a_add ..).trans (Nat.mod_eq_of_lt hlt)) ?_
  have hE : (S.prog.env t).elems (.sp .global) 4 1 (p + 4 * r) =
      some [(List.range 4).map fun i => (some t.1.val, .heap 1 (4 * r + i))] := by
    rw [Env.elems_one, hb]
    rfl
  let b' : Regs := (77, p + 4 * r) :: (76, 4 * r) :: (75, p) :: (74, 0) :: b
  have take (s : State) (hs : At (fun _ => True) s 78 m b') (told : Told) (pick : Pick) :
      Instr.step (S.prog.env t) s told pick (.ld .weak (.sp .global) 4 [73] (.disp 77 64 0)) =
        some (kRecord t r (told.own 0), (s.set 73 ((told.own 0).loaded 4 (pick.num 0))).adv) := by
    have v : s.val (S.prog.env t) (.disp 77 64 0) = some (p + 4 * r) :=
      hs.kn.opd ha (show some (ofInt 64 (((p + 4 * r : Nat) : Int) + 0)) = _ by
        rw [Int.add_zero, ofInt_nat hlt])
    simp only [Instr.step, loadStep, v, Option.bind_eq_bind, Option.bind_some,
      List.length_singleton, hE]
    rfl
  refine Go.step (pc := 78) ha rfl rfl (fun s hs => ⟨.all, .all, _, _, take s hs .all .all⟩) ?_
  rintro s record z hs ⟨told, pick, ht⟩ _
  rw [take s hs] at ht
  cases ht
  obtain ⟨tg, q', act, cont⟩ := edge (told.own 0) (pick.num 0)
  rw [show (s.set 73 ((told.own 0).loaded 4 (pick.num 0))).adv.meets = m from hs.mt]
  exact .inl ⟨tg, q', 79, _, _, act, (hs.set 73 _).next, cont⟩

end History
end Lachesis.TopkMask
#print axioms Lachesis.TopkMask.History.limit
