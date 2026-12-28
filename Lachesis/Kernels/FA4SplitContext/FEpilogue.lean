import Kernels.FA4SplitContext.FSymbol
import Kernels.FA4SplitContext.FBarRegs

/-! # Epilogue address registers, by defining instruction -/
namespace Lachesis.FA4SplitContext.Tile.Epilogue
open Front Flow
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {s z : State}

private def r0 (x : Nat) := x
private def r37 (x : Nat) := 1024
private def r3191 (x : Nat) := (AluOp.mov).apply [r0 x]
private def r3192 (x : Nat) := (AluOp.shl 32).apply [r3191 x,2]
private def r3193 (x : Nat) := (AluOp.and 32).apply [r3192 x,508]
private def r3194 (x : Nat) := (AluOp.add 32).apply [r37 x,r3193 x]
private def r4038 (x : Nat) := (AluOp.shl 32).apply [r3191 x,7]
private def r4039 (x : Nat) := (AluOp.and 32).apply [r4038 x,16256]
private def r4040 (x : Nat) := (AluOp.add 32).apply [r37 x,r4039 x]
private def r4041 (x : Nat) := (AluOp.add 32).apply [r4040 x,3072]
private def r4042 (x : Nat) := (AluOp.shr 32 false).apply [r4041 x,3]
private def r4043 (x : Nat) := (AluOp.and 32).apply [r4042 x,112]
private def r4044 (x : Nat) := (AluOp.xor 32).apply [r4043 x,r4041 x]
private def r4049 (x : Nat) := (AluOp.and 32).apply [r3191 x,1]
private def r4050 (x : Nat) := (AluOp.setp Cmp.ne 32 false).apply [r4049 x,0]
private def r4051 (x : Nat) := (AluOp.selp).apply [4294967280,16,r4050 x]
private def r4052 (x : Nat) := (AluOp.add 32).apply [r4044 x,r4051 x]
private def r4076 (x : Nat) := (AluOp.and 32).apply [r3191 x,2]
private def r4077 (x : Nat) := (AluOp.setp Cmp.eq 32 false).apply [r4076 x,0]
private def r4078 (x : Nat) := (AluOp.selp).apply [32,4294967264,r4077 x]
private def r4079 (x : Nat) := (AluOp.add 32).apply [r4044 x,r4078 x]
private def r4084 (x : Nat) := (AluOp.add 32).apply [r4079 x,r4051 x]
private def r4108 (x : Nat) := (AluOp.and 32).apply [r3191 x,4]
private def r4109 (x : Nat) := (AluOp.setp Cmp.eq 32 false).apply [r4108 x,0]
private def r4110 (x : Nat) := (AluOp.selp).apply [64,4294967232,r4109 x]
private def r4111 (x : Nat) := (AluOp.add 32).apply [r4044 x,r4110 x]
private def r4116 (x : Nat) := (AluOp.add 32).apply [r4111 x,r4051 x]
private def r4140 (x : Nat) := (AluOp.add 32).apply [r4111 x,r4078 x]
private def r4145 (x : Nat) := (AluOp.add 32).apply [r4140 x,r4051 x]
private def r4475 (x : Nat) := (AluOp.and 32).apply [r3191 x,120]
private def r4476 (x : Nat) := (AluOp.shr 32 false).apply [r4475 x,3]
private def r4478 (x : Nat) := (AluOp.shl 32).apply [r3191 x,4]
private def r4479 (x : Nat) := (AluOp.and 32).apply [r4478 x,112]
private def r4480 (x : Nat) := (AluOp.shl 32).apply [r4476 x,7]
private def r4481 (x : Nat) := (AluOp.or 32).apply [r4480 x,r4479 x]
private def r4482 (x : Nat) := (AluOp.add 32).apply [r37 x,r4481 x]
private def r4483 (x : Nat) := (AluOp.add 32).apply [r4482 x,3072]
private def r4484 (x : Nat) := (AluOp.shr 32 false).apply [r4483 x,3]
private def r4485 (x : Nat) := (AluOp.and 32).apply [r4484 x,112]
private def r4486 (x : Nat) := (AluOp.xor 32).apply [r4485 x,r4483 x]
private def r4570 (x : Nat) := (AluOp.mov).apply [r0 x]
private def r4571 (x : Nat) := (AluOp.shl 32).apply [r4570 x,4]
private def r4572 (x : Nat) := (AluOp.and 32).apply [r4571 x,2032]
private def r4573 (x : Nat) := (AluOp.add 32).apply [r37 x,r4572 x]
private def r4574 (x : Nat) := (AluOp.add 32).apply [r4573 x,3072]
private def r4575 (x : Nat) := (AluOp.shr 32 false).apply [r4574 x,3]
private def r4576 (x : Nat) := (AluOp.and 32).apply [r4575 x,112]
private def r4577 (x : Nat) := (AluOp.xor 32).apply [r4576 x,r4574 x]
private def r4658 (x : Nat) := (AluOp.mov).apply [r0 x]
private def r4665 (x : Nat) := (AluOp.shl 32).apply [r4658 x,2]
private def r4666 (x : Nat) := (AluOp.and 32).apply [r4665 x,508]
private def r4667 (x : Nat) := (AluOp.add 32).apply [r37 x,r4666 x]
private def r4693 (x : Nat) := (AluOp.shl 32).apply [r4658 x,7]
private def r4694 (x : Nat) := (AluOp.and 32).apply [r4693 x,16256]
private def r4695 (x : Nat) := (AluOp.add 32).apply [r37 x,r4694 x]
private def r4696 (x : Nat) := (AluOp.add 32).apply [r4695 x,68608]
private def r4697 (x : Nat) := (AluOp.shr 32 false).apply [r4696 x,3]
private def r4698 (x : Nat) := (AluOp.and 32).apply [r4697 x,112]
private def r4699 (x : Nat) := (AluOp.xor 32).apply [r4698 x,r4696 x]
private def r4704 (x : Nat) := (AluOp.and 32).apply [r4658 x,1]
private def r4705 (x : Nat) := (AluOp.setp Cmp.ne 32 false).apply [r4704 x,0]
private def r4706 (x : Nat) := (AluOp.selp).apply [4294967280,16,r4705 x]
private def r4707 (x : Nat) := (AluOp.add 32).apply [r4699 x,r4706 x]
private def r4731 (x : Nat) := (AluOp.and 32).apply [r4658 x,2]
private def r4732 (x : Nat) := (AluOp.setp Cmp.eq 32 false).apply [r4731 x,0]
private def r4733 (x : Nat) := (AluOp.selp).apply [32,4294967264,r4732 x]
private def r4734 (x : Nat) := (AluOp.add 32).apply [r4699 x,r4733 x]
private def r4739 (x : Nat) := (AluOp.add 32).apply [r4734 x,r4706 x]
private def r4763 (x : Nat) := (AluOp.and 32).apply [r4658 x,4]
private def r4764 (x : Nat) := (AluOp.setp Cmp.eq 32 false).apply [r4763 x,0]
private def r4765 (x : Nat) := (AluOp.selp).apply [64,4294967232,r4764 x]
private def r4766 (x : Nat) := (AluOp.add 32).apply [r4699 x,r4765 x]
private def r4771 (x : Nat) := (AluOp.add 32).apply [r4766 x,r4706 x]
private def r4795 (x : Nat) := (AluOp.add 32).apply [r4766 x,r4733 x]
private def r4800 (x : Nat) := (AluOp.add 32).apply [r4795 x,r4706 x]
private def r5128 (x : Nat) := (AluOp.and 32).apply [r4658 x,120]
private def r5129 (x : Nat) := (AluOp.shr 32 false).apply [r5128 x,3]
private def r5130 (x : Nat) := (AluOp.shl 32).apply [r4658 x,4]
private def r5131 (x : Nat) := (AluOp.and 32).apply [r5130 x,112]
private def r5132 (x : Nat) := (AluOp.shl 32).apply [r5129 x,7]
private def r5133 (x : Nat) := (AluOp.or 32).apply [r5132 x,r5131 x]
private def r5134 (x : Nat) := (AluOp.add 32).apply [r37 x,r5133 x]
private def r5135 (x : Nat) := (AluOp.add 32).apply [r5134 x,68608]
private def r5136 (x : Nat) := (AluOp.shr 32 false).apply [r5135 x,3]
private def r5137 (x : Nat) := (AluOp.and 32).apply [r5136 x,112]
private def r5138 (x : Nat) := (AluOp.xor 32).apply [r5137 x,r5135 x]
private def r5207 (x : Nat) := (AluOp.mov).apply [r0 x]
private def r5208 (x : Nat) := (AluOp.shl 32).apply [r5207 x,4]
private def r5209 (x : Nat) := (AluOp.and 32).apply [r5208 x,2032]
private def r5210 (x : Nat) := (AluOp.add 32).apply [r37 x,r5209 x]
private def r5211 (x : Nat) := (AluOp.add 32).apply [r5210 x,68608]
private def r5212 (x : Nat) := (AluOp.shr 32 false).apply [r5211 x,3]
private def r5213 (x : Nat) := (AluOp.and 32).apply [r5212 x,112]
private def r5214 (x : Nat) := (AluOp.xor 32).apply [r5213 x,r5211 x]

def rows : List Live :=
  [⟨0,31,5309,r0⟩,⟨37,31,5309,r37⟩,⟨3191,3550,4448,r3191⟩,
   ⟨3192,3551,3552,r3192⟩,⟨3193,3552,3553,r3193⟩,⟨3194,3553,4039,r3194⟩,
   ⟨4038,4066,4067,r4038⟩,⟨4039,4067,4068,r4039⟩,⟨4040,4068,4069,r4040⟩,
   ⟨4041,4069,4072,r4041⟩,⟨4042,4070,4071,r4042⟩,⟨4043,4071,4072,r4043⟩,
   ⟨4044,4072,4367,r4044⟩,⟨4049,4076,4077,r4049⟩,⟨4050,4077,4078,r4050⟩,
   ⟨4051,4078,4160,r4051⟩,⟨4052,4079,4370,r4052⟩,⟨4076,4100,4101,r4076⟩,
   ⟨4077,4101,4102,r4077⟩,⟨4078,4102,4156,r4078⟩,⟨4079,4103,4390,r4079⟩,
   ⟨4084,4107,4393,r4084⟩,⟨4108,4128,4129,r4108⟩,⟨4109,4129,4130,r4109⟩,
   ⟨4110,4130,4131,r4110⟩,⟨4111,4131,4413,r4111⟩,⟨4116,4135,4416,r4116⟩,
   ⟨4140,4156,4437,r4140⟩,⟨4145,4160,4440,r4145⟩,⟨4475,4445,4446,r4475⟩,
   ⟨4476,4446,4450,r4476⟩,⟨4478,4448,4449,r4478⟩,⟨4479,4449,4451,r4479⟩,
   ⟨4480,4450,4451,r4480⟩,⟨4481,4451,4452,r4481⟩,⟨4482,4452,4453,r4482⟩,
   ⟨4483,4453,4456,r4483⟩,⟨4484,4454,4455,r4484⟩,⟨4485,4455,4456,r4485⟩,
   ⟨4486,4456,4484,r4486⟩,⟨4570,4513,4514,r4570⟩,⟨4571,4514,4515,r4571⟩,
   ⟨4572,4515,4516,r4572⟩,⟨4573,4516,4517,r4573⟩,⟨4574,4517,4520,r4574⟩,
   ⟨4575,4518,4519,r4575⟩,⟨4576,4519,4520,r4576⟩,⟨4577,4520,4524,r4577⟩,
   ⟨4658,4636,5054,r4658⟩,⟨4665,4644,4645,r4665⟩,⟨4666,4645,4646,r4666⟩,
   ⟨4667,4646,4648,r4667⟩,⟨4693,4675,4676,r4693⟩,⟨4694,4676,4677,r4694⟩,
   ⟨4695,4677,4678,r4695⟩,⟨4696,4678,4681,r4696⟩,⟨4697,4679,4680,r4697⟩,
   ⟨4698,4680,4681,r4698⟩,⟨4699,4681,4976,r4699⟩,⟨4704,4685,4686,r4704⟩,
   ⟨4705,4686,4687,r4705⟩,⟨4706,4687,4769,r4706⟩,⟨4707,4688,4979,r4707⟩,
   ⟨4731,4709,4710,r4731⟩,⟨4732,4710,4711,r4732⟩,⟨4733,4711,4765,r4733⟩,
   ⟨4734,4712,4999,r4734⟩,⟨4739,4716,5002,r4739⟩,⟨4763,4737,4738,r4763⟩,
   ⟨4764,4738,4739,r4764⟩,⟨4765,4739,4740,r4765⟩,⟨4766,4740,5022,r4766⟩,
   ⟨4771,4744,5025,r4771⟩,⟨4795,4765,5044,r4795⟩,⟨4800,4769,5047,r4800⟩,
   ⟨5128,5052,5053,r5128⟩,⟨5129,5053,5056,r5129⟩,⟨5130,5054,5055,r5130⟩,
   ⟨5131,5055,5057,r5131⟩,⟨5132,5056,5057,r5132⟩,⟨5133,5057,5058,r5133⟩,
   ⟨5134,5058,5059,r5134⟩,⟨5135,5059,5062,r5135⟩,⟨5136,5060,5061,r5136⟩,
   ⟨5137,5061,5062,r5137⟩,⟨5138,5062,5090,r5138⟩,⟨5207,5104,5105,r5207⟩,
   ⟨5208,5105,5106,r5208⟩,⟨5209,5106,5107,r5209⟩,⟨5210,5107,5108,r5210⟩,
   ⟨5211,5108,5111,r5211⟩,⟨5212,5109,5110,r5212⟩,⟨5213,5110,5111,r5213⟩,
   ⟨5214,5111,5115,r5214⟩]

set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

set_option maxHeartbeats 11000000 in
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
  repeat
    refine Live.extend ?_ ?_
    exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  simp

theorem seed {tid b : Nat} (pc : s.pc = 31) (h : Knows s (baseRegs c tid b (tid/32))) :
    Live.Known rows tid s := by
  intro d hd active
  rw [pc] at active
  rcases List.mem_cons.mp hd with rfl|hd
  · exact h (x:=0) (v:=r0 tid) rfl
  rcases List.mem_cons.mp hd with rfl|hd
  · exact h (x:=37) (v:=r37 tid) rfl
  have no : (rows.tail.tail).all (fun b => !b.on 31) = true := by decide +kernel
  have bad := List.all_eq_true.mp no d hd
  rw [active] at bad
  contradiction

theorem along {i n : Nat} (ht : t.1.val = 1) (init : Live.Known rows t.2.2.val s)
    (reg : body s.pc) (run : Corr.Route H t i s n z) : Live.Known rows t.2.2.val z := by
  induction run with
  | done => exact init
  | step h _ _ ih =>
    exact ih (Live.propagate H ht closed (births _) reg init h) (inside H ht h reg)

end Lachesis.FA4SplitContext.Tile.Epilogue
