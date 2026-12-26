import Kernels.MegaMoeEightGpus.DataRamp
import Kernels.MegaMoeEightGpus.NumJ

/-! # The first epilogue's lines: twelve pieces of eight rows, by one table -/

namespace Lachesis.MegaMoeEightGpus.Num
open Lachesis.MegaMoeEightGpus Front Flow Warp

set_option maxRecDepth 100000

/-- One half of a piece: 16 rows of Tensor Memory, eight gates and the eight values beside them. The lines: the load, and the first of its registers that the piece takes; the gates' and the values' rounding; the gates held at ten, the values' magnitudes, and those held; the two sign changes; the product with `log₂ e`; the two powers; the sum with 1; the two reciprocals; and the products with the gate, the value and the weight. -/
structure Half where
  (ld off gate val hold mag heldMag neg0 neg1 mul pow0 pow1 add rcp0 rcp1 byGate byVal byWeight : Nat)
/-- The search for the largest magnitude, for one of two rows: a magnitude and zero, the other half's magnitude, and three shuffles. -/
structure Peak where
  (abs0 top0 abs1 top1 sh4 top4 sh8 top8 sh16 top16 : Nat)
/-- **One piece of eight rows** in one round: the round's stretch; the halves; the weights' shuffles; the largest magnitudes, their store and the load of the neighbour's; with that, the largest; the products with the scale and their rounding, for each half; the transposed store; and the stores of the scales. -/
structure Piece where
  (lo hi : Nat) (h0 h1 : Half) (w0 w1 : Nat) (m0 m1 : Peak) (st ld p0 p1 mul0 cvt0 mul1 cvt1 stm s0 s1 : Nat)

/-- Found by `notes/h/numbers/pieces.py`. -/
def pieces : List Piece := [
  ⟨3505, 4024, ⟨3518, 0, 3526, 3527, 3528, 3529, 3531, 3537, 3538, 3541, 3543, 3544, 3547, 3549, 3550, 3553, 3557, 3558⟩, ⟨3520, 0, 3560, 3561, 3562, 3563, 3565, 3571, 3572, 3574, 3576, 3577, 3579, 3581, 3582, 3585, 3589, 3590⟩, 3513, 3514, ⟨3592, 3593, 3596, 3597, 3600, 3601, 3602, 3603, 3604, 3605⟩, ⟨3594, 3595, 3598, 3599, 3606, 3607, 3608, 3609, 3610, 3611⟩, 3613, 3904, 3905, 3906, 3922, 3926, 3924, 3927, 3929, 3932, 3933⟩,
  ⟨3505, 4024, ⟨3518, 4, 3619, 3620, 3621, 3622, 3624, 3630, 3631, 3634, 3636, 3637, 3640, 3642, 3643, 3646, 3650, 3651⟩, ⟨3520, 4, 3653, 3654, 3655, 3656, 3658, 3664, 3665, 3667, 3669, 3670, 3672, 3674, 3675, 3678, 3682, 3683⟩, 3616, 3617, ⟨3685, 3686, 3689, 3690, 3693, 3694, 3695, 3696, 3697, 3698⟩, ⟨3687, 3688, 3691, 3692, 3699, 3700, 3701, 3702, 3703, 3704⟩, 3706, 3935, 3936, 3937, 3953, 3957, 3955, 3958, 3960, 3962, 3963⟩,
  ⟨3505, 4024, ⟨3714, 0, 3719, 3720, 3721, 3722, 3724, 3730, 3731, 3734, 3736, 3737, 3740, 3742, 3743, 3746, 3750, 3751⟩, ⟨3716, 0, 3753, 3754, 3755, 3756, 3758, 3764, 3765, 3767, 3769, 3770, 3772, 3774, 3775, 3778, 3782, 3783⟩, 3709, 3710, ⟨3785, 3786, 3789, 3790, 3793, 3794, 3795, 3796, 3797, 3798⟩, ⟨3787, 3788, 3791, 3792, 3799, 3800, 3801, 3802, 3803, 3804⟩, 3806, 3965, 3966, 3967, 3983, 3987, 3985, 3988, 3990, 3992, 3993⟩,
  ⟨3505, 4024, ⟨3714, 4, 3812, 3813, 3814, 3815, 3817, 3823, 3824, 3827, 3829, 3830, 3833, 3835, 3836, 3839, 3843, 3844⟩, ⟨3716, 4, 3846, 3847, 3848, 3849, 3851, 3857, 3858, 3860, 3862, 3863, 3865, 3867, 3868, 3871, 3875, 3876⟩, 3809, 3810, ⟨3878, 3879, 3882, 3883, 3886, 3887, 3888, 3889, 3890, 3891⟩, ⟨3880, 3881, 3884, 3885, 3892, 3893, 3894, 3895, 3896, 3897⟩, 3899, 3995, 3996, 3997, 4013, 4017, 4015, 4018, 4020, 4022, 4023⟩,
  ⟨4058, 4572, ⟨4070, 0, 4075, 4076, 4077, 4078, 4080, 4086, 4087, 4090, 4092, 4093, 4096, 4098, 4099, 4102, 4106, 4107⟩, ⟨4072, 0, 4109, 4110, 4111, 4112, 4114, 4120, 4121, 4123, 4125, 4126, 4128, 4130, 4131, 4134, 4138, 4139⟩, 4065, 4066, ⟨4141, 4142, 4145, 4146, 4149, 4150, 4151, 4152, 4153, 4154⟩, ⟨4143, 4144, 4147, 4148, 4155, 4156, 4157, 4158, 4159, 4160⟩, 4162, 4453, 4454, 4455, 4471, 4475, 4473, 4476, 4478, 4480, 4481⟩,
  ⟨4058, 4572, ⟨4070, 4, 4168, 4169, 4170, 4171, 4173, 4179, 4180, 4183, 4185, 4186, 4189, 4191, 4192, 4195, 4199, 4200⟩, ⟨4072, 4, 4202, 4203, 4204, 4205, 4207, 4213, 4214, 4216, 4218, 4219, 4221, 4223, 4224, 4227, 4231, 4232⟩, 4165, 4166, ⟨4234, 4235, 4238, 4239, 4242, 4243, 4244, 4245, 4246, 4247⟩, ⟨4236, 4237, 4240, 4241, 4248, 4249, 4250, 4251, 4252, 4253⟩, 4255, 4483, 4484, 4485, 4501, 4505, 4503, 4506, 4508, 4510, 4511⟩,
  ⟨4058, 4572, ⟨4263, 0, 4268, 4269, 4270, 4271, 4273, 4279, 4280, 4283, 4285, 4286, 4289, 4291, 4292, 4295, 4299, 4300⟩, ⟨4265, 0, 4302, 4303, 4304, 4305, 4307, 4313, 4314, 4316, 4318, 4319, 4321, 4323, 4324, 4327, 4331, 4332⟩, 4258, 4259, ⟨4334, 4335, 4338, 4339, 4342, 4343, 4344, 4345, 4346, 4347⟩, ⟨4336, 4337, 4340, 4341, 4348, 4349, 4350, 4351, 4352, 4353⟩, 4355, 4513, 4514, 4515, 4531, 4535, 4533, 4536, 4538, 4540, 4541⟩,
  ⟨4058, 4572, ⟨4263, 4, 4361, 4362, 4363, 4364, 4366, 4372, 4373, 4376, 4378, 4379, 4382, 4384, 4385, 4388, 4392, 4393⟩, ⟨4265, 4, 4395, 4396, 4397, 4398, 4400, 4406, 4407, 4409, 4411, 4412, 4414, 4416, 4417, 4420, 4424, 4425⟩, 4358, 4359, ⟨4427, 4428, 4431, 4432, 4435, 4436, 4437, 4438, 4439, 4440⟩, ⟨4429, 4430, 4433, 4434, 4441, 4442, 4443, 4444, 4445, 4446⟩, 4448, 4543, 4544, 4545, 4561, 4565, 4563, 4566, 4568, 4570, 4571⟩,
  ⟨4606, 5124, ⟨4618, 0, 4623, 4624, 4625, 4626, 4628, 4634, 4635, 4638, 4640, 4641, 4644, 4646, 4647, 4650, 4654, 4655⟩, ⟨4620, 0, 4657, 4658, 4659, 4660, 4662, 4668, 4669, 4671, 4673, 4674, 4676, 4678, 4679, 4682, 4686, 4687⟩, 4613, 4614, ⟨4689, 4690, 4693, 4694, 4697, 4698, 4699, 4700, 4701, 4702⟩, ⟨4691, 4692, 4695, 4696, 4703, 4704, 4705, 4706, 4707, 4708⟩, 4710, 5005, 5006, 5007, 5023, 5027, 5025, 5028, 5030, 5032, 5033⟩,
  ⟨4606, 5124, ⟨4618, 4, 4716, 4717, 4718, 4719, 4721, 4727, 4728, 4731, 4733, 4734, 4737, 4739, 4740, 4743, 4747, 4748⟩, ⟨4620, 4, 4750, 4751, 4752, 4753, 4755, 4761, 4762, 4764, 4766, 4767, 4769, 4771, 4772, 4775, 4779, 4780⟩, 4713, 4714, ⟨4782, 4783, 4786, 4787, 4790, 4791, 4792, 4793, 4794, 4795⟩, ⟨4784, 4785, 4788, 4789, 4796, 4797, 4798, 4799, 4800, 4801⟩, 4803, 5035, 5036, 5037, 5053, 5057, 5055, 5058, 5060, 5062, 5063⟩,
  ⟨4606, 5124, ⟨4811, 0, 4816, 4817, 4818, 4819, 4821, 4827, 4828, 4831, 4833, 4834, 4837, 4839, 4840, 4843, 4847, 4848⟩, ⟨4813, 0, 4850, 4851, 4852, 4853, 4855, 4861, 4862, 4864, 4866, 4867, 4869, 4871, 4872, 4875, 4879, 4880⟩, 4806, 4807, ⟨4882, 4883, 4886, 4887, 4890, 4891, 4892, 4893, 4894, 4895⟩, ⟨4884, 4885, 4888, 4889, 4896, 4897, 4898, 4899, 4900, 4901⟩, 4903, 5065, 5066, 5067, 5083, 5087, 5085, 5088, 5090, 5092, 5093⟩,
  ⟨4606, 5124, ⟨4811, 4, 4913, 4914, 4915, 4916, 4918, 4924, 4925, 4928, 4930, 4931, 4934, 4936, 4937, 4940, 4944, 4945⟩, ⟨4813, 4, 4947, 4948, 4949, 4950, 4952, 4958, 4959, 4961, 4963, 4964, 4966, 4968, 4969, 4972, 4976, 4977⟩, 4906, 4907, ⟨4979, 4980, 4983, 4984, 4987, 4988, 4989, 4990, 4991, 4992⟩, ⟨4981, 4982, 4985, 4986, 4993, 4994, 4995, 4996, 4997, 4998⟩, 5000, 5095, 5096, 5097, 5113, 5117, 5115, 5118, 5120, 5122, 5123⟩]
/-- The rounds' stretches, and the lines that a branch leaves out in each. -/
def stretches : List (Nat × Nat) := [(3505, 4024), (4058, 4572), (4606, 5124)]
def skipL (lo : Nat) : List Nat := bif Nat.beq lo 3505 then [3508, 3509, 3510, 3511, 3613, 3706, 3806, 3899, 3932, 3933, 3962, 3963, 3992, 3993, 4022, 4023] else
  bif Nat.beq lo 4058 then [4060, 4061, 4062, 4063, 4162, 4255, 4355, 4448, 4480, 4481, 4510, 4511, 4540, 4541, 4570, 4571] else [4610, 4611, 4710, 4803, 4903, 5000, 5032, 5033, 5062, 5063, 5092, 5093, 5122, 5123]
theorem ramp_of {g : Piece} (hg : g ∈ pieces) : (g.lo, g.hi) ∈ stretches := by
  have h : (pieces.all fun g => stretches.any fun x => decide (x = (g.lo, g.hi))) = true := by decide +kernel
  obtain ⟨x, h2, h3⟩ := List.any_eq_true.1 (List.all_eq_true.1 h g hg)
  rwa [of_decide_eq_true h3] at h2
theorem ramps : ∀ g ∈ pieces, rampOk g.lo g.hi (skipL g.lo) = true := by
  have h : (stretches.all fun (a, b) => rampOk a b (skipL a)) = true := by decide +kernel
  exact fun g hg => List.all_eq_true.1 h _ (ramp_of hg)

/-! ## What the lines reckon -/

abbrev a0 (p : Nat) : Term := .var (ans p 0)
def lowT' (x : Term) : Term := .binary (.shl 32) x (.lit 16)
def highT' (x : Term) : Term := .binary (.and 32) x (.lit 4294901760)
def packT (x y : Term) : Term := .binary (.pack 32) x y
/-- The value with its magnitude held at ten. -/
def Half.held (h : Half) : Term := .binary (.xor 32) (a0 h.heldMag) (.binary (.and 32) (.binary (.xor 32) (a0 h.val) (.lit 0x41204120)) (.lit 2147516416))
/-- A half's lines, but for its approximate results. -/
def Half.alus (h : Half) (w0 w1 : Nat) : List (Nat × AluOp × List Term) := [(h.gate, toBf, [.var (ans h.ld (h.off + 1)), .var (ans h.ld h.off)]), (h.val, toBf, [.var (ans h.ld (h.off + 3)), .var (ans h.ld (h.off + 2))]),
  (h.hold, flb (.pick false false 2) 2, [a0 h.gate, .lit 0x41204120]), (h.mag, flb .abs 2, [a0 h.val]), (h.heldMag, flb (.pick false false 2) 2, [a0 h.mag, .lit 0x41204120]),
  (h.neg0, fl .neg 1, [lowT' (a0 h.hold)]), (h.neg1, fl .neg 1, [highT' (a0 h.hold)]),
  (h.mul, fl .mul 2, [packT (a0 h.neg0) (a0 h.neg1), .lit 4591606991553079867]), (h.add, fl .add 2, [.lit 4575657222473777152, packT (a0 h.pow0) (a0 h.pow1)]), (h.byGate, fl .mul 2, [packT (lowT' (a0 h.hold)) (highT' (a0 h.hold)), packT (a0 h.rcp0) (a0 h.rcp1)]),
  (h.byVal, fl .mul 2, [a0 h.byGate, packT (lowT' h.held) (highT' h.held)]), (h.byWeight, fl .mul 2, [a0 h.byVal, packT (a0 w0) (a0 w1)])]
def Half.apxs (h : Half) : List (Nat × Float.Fn × Term) := [(h.pow0, .ex2, .part (a0 h.mul) 0 32), (h.pow1, .ex2, .part (a0 h.mul) 32 32), (h.rcp0, .rcp, .part (a0 h.add) 0 32), (h.rcp1, .rcp, .part (a0 h.add) 32 32)]
def amid (L : List Nat) (p : Nat) : Bool := L.any (Nat.beq p)
theorem amid_iff {L : List Nat} {p : Nat} : amid L p = true ↔ p ∈ L := by
  unfold amid
  simp only [List.any_eq_true, Nat.beq_eq, exists_eq_right']
def inside (g : Piece) (p : Nat) : Bool := Nat.ble g.lo p && Nat.blt p g.hi && !amid (skipL g.lo) p
def Half.ok (g : Piece) (h : Half) (e : Nat) : Bool := ((h.alus g.w0 g.w1).all fun x => inside g x.1 && isAlu g.hi x.1 x.2.1 x.2.2 && Nat.ble x.1 e) && h.apxs.all fun x => inside g x.1 && isApx g.hi x.1 x.2.1 x.2.2 && Nat.ble x.1 e
theorem halves_ok : (pieces.all fun g => g.h0.ok g g.h0.byWeight && g.h1.ok g g.h1.byWeight) = true := by decide +kernel

/-- The search's lines but for the shuffles. -/
def Peak.alus (m : Peak) (g : Piece) (o : Nat) : List (Nat × AluOp × List Term) := [(m.abs0, fl .abs 1, [.part (a0 g.h0.byWeight) o 32]), (m.top0, fl (.pick true false 2) 1, [a0 m.abs0, .lit 0]), (m.abs1, fl .abs 1, [.part (a0 g.h1.byWeight) o 32]), (m.top1, fl (.pick true false 2) 1, [a0 m.top0, a0 m.abs1]),
  (m.top4, fl (.pick true false 2) 1, [a0 m.top1, a0 m.sh4]), (m.top8, fl (.pick true false 2) 1, [a0 m.top4, a0 m.sh8]), (m.top16, fl (.pick true false 2) 1, [a0 m.top8, a0 m.sh16])]
def flyOk (p d q : Nat) : Bool := match line p with | (none, .shfl .bfly x y a (.imm d') (.imm 31) _) => Nat.beq d' d && !Nat.beq x y && (match rd (bankAt p) a with | some u => sameT (strip u) (a0 q) | none => false) | _ => false
def Peak.ok (m : Peak) (g : Piece) (o : Nat) : Bool := ((m.alus g o).all fun x => inside g x.1 && isAlu g.hi x.1 x.2.1 x.2.2 && Nat.ble x.1 m.top16) && [(m.sh4, 4, m.top1), (m.sh8, 8, m.top4), (m.sh16, 16, m.top8)].all (fun x => inside g x.1 && flyOk x.1 x.2.1 x.2.2 && Nat.blt x.2.2 x.1 && together x.1) &&
  Nat.blt g.h0.byWeight m.sh4 && Nat.blt g.h1.byWeight m.sh4 && Nat.blt m.sh4 m.top4 && Nat.blt m.top4 m.sh8 && Nat.blt m.sh8 m.top8 && Nat.blt m.top8 m.sh16 && Nat.blt m.sh16 m.top16 && Nat.blt m.top16 g.st && Nat.blt m.top0 m.sh4 && Nat.blt m.top1 m.sh4
theorem peaks_ok : (pieces.all fun g => g.m0.ok g 0 && g.m1.ok g 32) = true := by decide +kernel

/-- The scale from the largest magnitude, and the factor. -/
def scalT (x : Term) : Term := .ternary .selp (.lit 105) (.binary (.add 32) (.binary (.shr 32 false) (.binary (.add 32) x (.lit 2097151)) (.lit 23)) (.lit 4294967288)) (.binary (.setp .lt 32 false) (.binary (.add 32) x (.lit 2097151)) (.lit 947912704))
def factT (x : Term) : Term := .binary (.sub 32) (.lit 2130706432) (.binary (.shl 32) (scalT x) (.lit 23))
def Piece.last (g : Piece) : List (Nat × AluOp × List Term) := [(g.p0, fl (.pick true false 2) 1, [a0 g.m0.top16, .var (ans g.ld 0)]), (g.p1, fl (.pick true false 2) 1, [a0 g.m1.top16, .var (ans g.ld 1)]), (g.mul0, fl .mul 2, [a0 g.h0.byWeight, packT (factT (a0 g.p0)) (factT (a0 g.p1))]), (g.mul1, fl .mul 2, [a0 g.h1.byWeight, packT (factT (a0 g.p0)) (factT (a0 g.p1))]),
  (g.cvt0, toFp8, [.part (a0 g.mul0) 32 32, .part (a0 g.mul0) 0 32]), (g.cvt1, toFp8, [.part (a0 g.mul1) 32 32, .part (a0 g.mul1) 0 32])]
def Piece.ok (g : Piece) : Bool := (g.last.all fun x => inside g x.1 && isAlu g.hi x.1 x.2.1 x.2.2 && Nat.blt x.1 g.stm) && Nat.blt g.st g.ld && Nat.blt g.ld g.stm && Nat.blt g.stm g.s0 && Nat.blt g.s0 g.s1 && Nat.blt g.s1 g.hi &&
  (match line g.stm with | (none, .stmatrix 1 true _ [x]) => (match rd (bankAt g.stm) x with | some u => sameT (strip u) (.binary (.pack 16) (a0 g.cvt0) (a0 g.cvt1)) | none => false) | _ => false) &&
  [(g.s0, g.p0), (g.s1, g.p1)].all fun x => match line x.1 with | (none, .st .weak (.sp .shared) 1 _ [y]) => (match rd (bankAt x.1) y with | some u => sameT (strip u) (scalT (a0 x.2)) | none => false) | _ => false
theorem lasts_ok : (pieces.all Piece.ok) = true := by decide +kernel
end Lachesis.MegaMoeEightGpus.Num
