import Kernels.FA4SplitContext.MatrixAgree
import Kernels.FA4SplitContext.MatrixInputs

/-! # Allocation of all 512 columns at PC 1362

The leader's chosen base and the requirement to fit are retained. The
warp waits for that leader's extra arrival before proceeding. -/
namespace Lachesis.FA4SplitContext.Tile.Matrix
open Front Flow Prepare
open Dispatch (Location)

def grant (e : Env Reg Location) (x : Nat) : Stages := fun s u v => do
  let b := v.num 0
  let l := e.meet full s.meets
  let cs ← if e.leads then do
    guard ((Cond.room 16).eval (u.own 2) = some true → (u.own 2).fits b 16)
    e.span (32*b) 128 512
  else some []
  pure ((if e.leads then
    [[.acc ⟨[(some 1,.alloc x 1)], .rmw .weak (.alloc b 16) (some (.wait (.room 16))) (u.own 2)⟩],
     [.acc ⟨cs,.rmw .weak (.alloc b 16) none (u.own 4)⟩],
     [.acc ⟨shared x 312 4,.write .weak (32*b)⟩],
     [.acc ⟨[l],.rmw .weak .rendezvousArrive none (u.own 5)⟩]] else []) ++
     [[.acc ⟨[l],.read .weak (.wait (.reached (e.peers full + 1))) (u.own 6)⟩]])

variable {e : Env Reg Location} {n m x : Nat}
  {r : Regs} {tail : List (Entry Location)}
  (text : OfText e forward.line 5309 0) (d : Device e x)
  (alloc : e.alloc = some (some 1,.alloc x 1))
  (mem : e.bytes (.sp .shared) 4 4 1336 = some (shared x 312 4))

include d alloc mem in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1750000 in
theorem allocate_step {s : State} {u : Told} {v : Pick}
    (dst : s.val e (.disp 37 32 312) = some 1336)
    (cols : s.val e (.reg 1169) = some 512) :
    let i := Instr.alloc (.disp 37 32 312) (.reg 1169)
    Instr.step e s u v i = (grant e x s u v).bind fun rest =>
      meetStep e s i (Nat.pair 512 1336) false u v rest (some s) (ArgOk (Nat.pair 512 1336) u.ins) := by
  dsimp only
  have side : e.side = 0 := by unfold Env.side; rw [d.single]; rfl
  have sides : e.sides = some [.own] := by unfold Env.sides; rw [d.single]
  simp only [Instr.step,alloc,side,d.single,sides,tcStep,dst,cols,
    mem,show nUnits 512 = some 16 from rfl,show unitCols * 16 = 512 from rfl,
    show unitCols = 32 from rfl,show tmemLanes = 128 from rfl,Option.bind_eq_bind,Option.bind_some,
    show ((0 : Nat) == 1) = false from rfl,Bool.false_eq_true,↓reduceIte,Option.toList_none,
    List.map_nil,List.nil_append,List.append_nil,grant]
  cases e.leads
  · rfl
  simp only [↓reduceIte,List.mapM_cons,List.mapM_nil,Side.own,Option.bind_eq_bind,
    Option.bind_some,Option.pure_def]
  by_cases g : (Cond.room 16).eval (u.own 2) = some true → (u.own 2).fits (v.num 0) 16 = true
  swap
  · simp only [guard,ite_eq_right g,Option.failure_eq_none,Option.bind_none]
  simp only [guard,ite_eq_left g,Option.pure_def,Option.bind_some]
  cases e.span (32 * v.num 0) 128 512 with
  | none => rfl
  | some cs => simp [mapM_some_self]

include text d alloc mem in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1750000 in
theorem reserve
    (dst : opd 0 r (.disp 37 32 312) = some 1336)
    (cols : opd 0 r (.reg 1169) = some 512)
    (next : Walk e n 1363 (m+1) r tail) :
    Walk e (n+1) 1362 m r (collective e 1362 (Nat.pair 512 1336) (grant e x) :: tail) := by
  refine agree text rfl rfl rfl ?_ ?_ next
  · intro s
    unfold grant
    cases e.leads
    · exact ⟨_,rfl⟩
    · rw [if_pos rfl,show (guard _ : Option Unit) = some () from ite_eq_left (by decide),
        show 32 * Pick.all.num 0 = 0 from rfl,d.tile 0 512 (by decide)]
      exact ⟨_,rfl⟩
  intro s hs u v
  exact allocate_step d alloc mem (hs.kn.opd text dst) (hs.kn.opd text cols)

end Lachesis.FA4SplitContext.Tile.Matrix
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.reserve
