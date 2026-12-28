import Kernels.FA4SplitContext.CorrTensor
import Proofs.Kit.Kit

/-! # The unmodified 32x32b load and store, word for word -/
namespace Lachesis.FA4SplitContext.Prepare
open Front Flow
variable {L : Type} {env : Env Reg L} {line : Nat → Flow.Line} {N W : Nat}
  {pc m n : Nat} {b : Regs} {tail : List (Entry L)}
  {src : Src Reg} {addr : Nat} {ls : List L}

def tcRead (e : Env Reg L) (pc a : Nat) (ls : List L) (v : Nat → Nat) : Entry L :=
  tensor e pc a .tcLd
    (fun u => ls.zipIdx.map fun (l,j) => ⟨[l],.read .weak (.feed .tmem) (u.unit 0 j)⟩)
    (fun us => ∀ j < ls.length, (us[j]?).map Access.op = some (.read .weak (.feed .tmem) (.num (v j))))

def tcWrite (e : Env Reg L) (pc a : Nat) (ls : List L) (vs : List Nat) : Entry L :=
  tensor e pc a .tcSt
    (fun _ => (ls.zip (vs.map (· % 2^32))).map fun (l,x) => ⟨[l],.write .weak x⟩) (fun _ => True)

theorem addWords {s : State} (h : At (fun _ => True) s pc m b) (wx : Regs) :
    At (fun _ => True) (wx.foldl (fun t p => t.set p.1 p.2) s) pc m (wx.reverse ++ b) := by
  induction wx generalizing b s with
  | nil => exact h
  | cons p wx ih =>
    simpa using ih (h.set p.1 p.2)

def restore (ds : List Reg) (v : Nat → Nat) (b : Regs) : Regs :=
  (ds.zip ((List.range ds.length).map v)).reverse ++ b

theorem tcLd (text : OfText env line N W) {ds : List Reg} (v : Nat → Nat)
    (hp : Nat.blt pc N = true) (hc : line pc = (none,.tcLd .s32x32b false ds src 0 0))
    (operand : opd W b src = some addr) (bound : addr < 2^32)
    (cells : env.tcCells .s32x32b false ds.length addr 0 = some ls)
    (fit : ∀ j < ds.length, v j < 2^32)
    (next : Walk env n (pc+1) (m+1) (restore ds v b) tail) :
    Walk env (n+1) pc m b (tcRead env pc addr ls v :: tail) := by
  let after := fun (s : State) (u : Told) (d : Pick) =>
    (ds.zip ((List.range ls.length).map fun j => (u.unit 0 j).loaded 4 (d.num j))).foldl
      (fun t p => t.set p.1 p.2) s
  unfold tcRead
  refine tensorStep (result:=after) text hp hc rfl ?_ ?_ next
  · intro s hs u d
    simp only [Instr.step,hs.kn.opd text operand,Option.bind_eq_bind,Option.bind_some,tmemAt_zero_row,
      Nat.add_zero,Nat.mod_eq_of_lt bound,cells,tcPack]
    try rfl
  intro s hs u d yes
  have len : ls.length = ds.length := by simpa using Front.tcCells_length cells
  have same : ((List.range ls.length).map fun j => (u.unit 0 j).loaded 4 (d.num j)) =
      (List.range ds.length).map v := by
    rw [← len]
    apply List.map_congr_left
    intro j hj
    have hj := List.mem_range.mp hj
    have hv := yes j hj
    rw [List.getElem?_eq_getElem (by simpa using hj)] at hv
    have eq : u.unit 0 j = .num (v j) := by simpa using hv
    rw [eq,Val.loaded,Nat.mod_eq_of_lt (fit j (by omega))]
  unfold after
  rw [same]
  exact addWords hs _

theorem tcSt (text : OfText env line N W) {xs : List (Src Reg)} {vs : List Nat}
    (hp : Nat.blt pc N = true) (hc : line pc = (none,.tcSt .s32x32b false src 0 0 xs))
    (operand : opd W b src = some addr) (bound : addr < 2^32)
    (cells : env.tcCells .s32x32b false xs.length addr 0 = some ls)
    (values : vals W b xs = some vs)
    (next : Walk env n (pc+1) (m+1) b tail) :
    Walk env (n+1) pc m b (tcWrite env pc addr ls vs :: tail) := by
  unfold tcWrite
  refine tensorStep (result:=fun s _ _ => s) text hp hc rfl ?_ (fun _ h _ _ _ => h) next
  intro s hs u d
  simp only [Instr.step,hs.kn.opd text operand,Option.bind_eq_bind,Option.bind_some,tmemAt_zero_row,
    Nat.add_zero,Nat.mod_eq_of_lt bound,cells,hs.kn.opds text values,Front.flatMap_tcUnpack_false]
  try rfl

end Lachesis.FA4SplitContext.Prepare

#print axioms Lachesis.FA4SplitContext.Prepare.tcLd
#print axioms Lachesis.FA4SplitContext.Prepare.tcSt
