import Kernels.FA4SplitContext.MatrixAddressRegs

/-! # Register stability and the values at their defining instructions -/
namespace Lachesis.FA4SplitContext.Tile.Matrix.Tensor
open Front Flow
open Dispatch (Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {s z : State} {r : Record}

namespace Address
set_option maxRecDepth 65536

set_option maxHeartbeats 11000000 in
theorem closed : Live.Closed regs := by
  have ok : (List.range 5309).all (fun pc => Live.check regs pc (lineAt pc).2) = true := by
    decide +kernel
  exact fun pc hp => List.all_eq_true.mp ok pc (List.mem_range.mpr hp)

set_option maxHeartbeats 1900000 in
private theorem mask {tid : Nat} (ht : tid < 512) :
    (AluOp.and 32).apply [shifted tid,6291456] = high (tid/32) := by
  have all : (List.range 512).all (fun x =>
    Nat.beq ((AluOp.and 32).apply [shifted x,6291456]) (high (x/32))) = true := by decide +kernel
  exact Nat.beq_eq.mp (List.all_eq_true.mp all tid (List.mem_range.mpr ht))

set_option maxHeartbeats 4400000 in
theorem births {tid : Nat} (ht : tid < 512) : ∀ d ∈ regs, d.hi ≤ 5309 ∧ Live.birth regs tid d := by
  have top : regs.all (fun d => Nat.ble d.hi 5309) = true := by decide +kernel
  suffices h : ∀ d ∈ regs, Live.birth regs tid d from fun d hd =>
    ⟨Nat.ble_eq.mp (List.all_eq_true.mp top d hd),h d hd⟩
  unfold regs inputs outputs
  simp only [List.cons_append,List.nil_append,List.map_cons,List.map_nil]
  refine List.forall_mem_cons.mpr ⟨rfl,?_⟩
  refine List.forall_mem_cons.mpr ⟨rfl,?_⟩
  refine List.forall_mem_cons.mpr ⟨rfl,?_⟩
  repeat
    refine Live.extend ?_ ?_
    first | exact ⟨rfl,rfl,rfl,rfl,rfl⟩ | exact ⟨rfl,rfl,rfl,rfl,mask ht⟩
  simp

theorem step (k : Address t.2.2.val s) (H : History c S p f a) (ht : t.1.val = 1)
    (b : body s.pc) (h : Next (S.prog.env t) s r z) : Address t.2.2.val z :=
  Live.propagate H ht closed (births (limits H ht).2) b k h

end Address

theorem addressSeed {tid x : Nat} (pc : s.pc = 31) (h : Knows s (baseRegs c tid x (tid/32))) :
    Address tid s := by
  intro d hd active
  rw [pc] at active
  rcases List.mem_cons.mp hd with rfl|hd
  · exact h (x:=0) (v:=tid) rfl
  rcases List.mem_cons.mp hd with rfl|hd
  · exact h (x:=39) (v:=tid) rfl
  rcases List.mem_cons.mp hd with rfl|hd
  · exact h (x:=43) (v:=tid/32) rfl
  have no : Address.regs.tail.tail.tail.all (fun d => !d.on 31) = true := by decide +kernel
  have bad := List.all_eq_true.mp no d hd
  rw [active] at bad
  contradiction

end Lachesis.FA4SplitContext.Tile.Matrix.Tensor
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.Tensor.Address.step
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.Tensor.addressSeed
