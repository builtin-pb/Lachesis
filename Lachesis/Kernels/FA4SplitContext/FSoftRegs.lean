import Kernels.FA4SplitContext.FSymbol
import Kernels.FA4SplitContext.FBarRegs

/-! # SoftRegs address registers, by defining instruction -/
namespace Lachesis.FA4SplitContext.Tile.SoftRegs
open Front Flow
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {s z : State}

private def r37 (x : Nat) := 1024
private def r39 (x : Nat) := x
private def r43 (x : Nat) := x/32
private def r1665 (x : Nat) := (AluOp.setp Cmp.gt 32 true).apply [r43 x,3]
private def r1666 (x : Nat) := (AluOp.selp).apply [1,0,r1665 x]
private def r1830 (x : Nat) := (AluOp.shl 32).apply [r1666 x,3]
private def r1831 (x : Nat) := (AluOp.add 32).apply [r37 x,r1830 x]
private def r1835 (x : Nat) := (AluOp.setp Cmp.gt 32 true).apply [r43 x,3]
private def r1836 (x : Nat) := (AluOp.add 32).apply [r1831 x,208]
private def r1837 (x : Nat) := (AluOp.add 32).apply [r1831 x,96]
private def r1847 (x : Nat) := (AluOp.add 32).apply [r1831 x,112]
private def r1849 (x : Nat) := (AluOp.add 32).apply [r1831 x,128]
private def r1850 (x : Nat) := (AluOp.selp).apply [128,0,r1835 x]
private def r1851 (x : Nat) := (AluOp.and 32).apply [r39 x,127]
private def r1852 (x : Nat) := (AluOp.or 32).apply [r1850 x,r1851 x]
private def r1853 (x : Nat) := (AluOp.shl 32).apply [r1852 x,2]
private def r1854 (x : Nat) := (AluOp.add 32).apply [r37 x,r1853 x]
private def r2979 (x : Nat) := (AluOp.add 32).apply [r1831 x,208]

def rows : List Live :=
  [⟨37,31,3317,r37⟩,⟨39,31,3317,r39⟩,⟨43,31,3317,r43⟩,
   ⟨1665,2169,2170,r1665⟩,⟨1666,2170,2348,r1666⟩,⟨1830,2348,2349,r1830⟩,
   ⟨1831,2349,3316,r1831⟩,⟨1835,2354,2369,r1835⟩,⟨1836,2355,3315,r1836⟩,
   ⟨1837,2356,3315,r1837⟩,⟨1847,2366,3315,r1847⟩,⟨1849,2368,3315,r1849⟩,
   ⟨1850,2369,2371,r1850⟩,⟨1851,2370,2371,r1851⟩,⟨1852,2371,2372,r1852⟩,
   ⟨1853,2372,2373,r1853⟩,⟨1854,2373,3315,r1854⟩,⟨2979,3316,3317,r2979⟩]

set_option maxRecDepth 65536
set_option maxHeartbeats 15000000

theorem closed : Live.Closed rows := by
  have ok : (List.range 5309).all (fun pc => Live.check rows pc (lineAt pc).2) = true := by
    decide +kernel
  exact fun pc hp => List.all_eq_true.mp ok pc (List.mem_range.mpr hp)

theorem births (x : Nat) : ∀ d ∈ rows, d.hi ≤ 5309 ∧ Live.birth rows x d := by
  have top : rows.all (fun d => Nat.ble d.hi 5309) = true := by decide +kernel
  suffices h : ∀ d ∈ rows, Live.birth rows x d from fun d hd =>
    ⟨Nat.ble_eq.mp (List.all_eq_true.mp top d hd),h d hd⟩
  unfold rows
  refine List.forall_mem_cons.mpr ⟨rfl,?_⟩
  refine List.forall_mem_cons.mpr ⟨rfl,?_⟩
  refine List.forall_mem_cons.mpr ⟨rfl,?_⟩
  repeat
    refine Live.extend ?_ ?_
    exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  simp

theorem seed {tid b : Nat} (pc : s.pc = 31) (h : Knows s (baseRegs c tid b (tid/32))) :
    Live.Known rows tid s := by
  intro d hd active
  rw [pc] at active
  rcases List.mem_cons.mp hd with rfl|hd
  · exact h (x:=37) (v:=r37 tid) rfl
  rcases List.mem_cons.mp hd with rfl|hd
  · exact h (x:=39) (v:=r39 tid) rfl
  rcases List.mem_cons.mp hd with rfl|hd
  · exact h (x:=43) (v:=r43 tid) rfl
  have no : (rows.tail.tail.tail).all (fun b => !b.on 31) = true := by decide +kernel
  have bad := List.all_eq_true.mp no d hd
  rw [active] at bad
  contradiction

theorem along {i n : Nat} (ht : t.1.val = 1) (init : Live.Known rows t.2.2.val s)
    (reg : body s.pc) (run : Corr.Route H t i s n z) : Live.Known rows t.2.2.val z := by
  induction run with
  | done => exact init
  | step h _ _ ih =>
    exact ih (Live.propagate H ht closed (births _) reg init h) (inside H ht h reg)

end Lachesis.FA4SplitContext.Tile.SoftRegs
