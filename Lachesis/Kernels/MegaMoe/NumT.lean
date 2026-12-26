import Kernels.MegaMoe.NumR
import Kernels.MegaMoe.NumH

/-! # The first epilogue's lines: fifteen pieces of eight rows, by one table -/

namespace Lachesis.MegaMoe.Num
open Lachesis.MegaMoe Front Flow Warp Epi

set_option maxRecDepth 100000

/-- One half of a piece: 16 rows of Tensor Memory, eight gates and the eight values beside them. The lines: the load; the gates' and the values' rounding; the two sign changes; the product with `log₂ e`; the two powers; the sum with 1; the two reciprocals; and the products with the gate, the value and the weight. -/
structure Half where
  (ld gate val neg0 neg1 mul pow0 pow1 add rcp0 rcp1 byGate byVal byWeight : Nat)
/-- The search for the largest magnitude, for one of two rows: a magnitude and zero, the other half's magnitude, and three shuffles. -/
structure Peak where
  (abs0 top0 abs1 top1 sh4 top4 sh8 top8 sh16 top16 : Nat)
/-- **One piece of eight rows** in one round: the round's stretch; the halves; the weights' shuffles; the largest magnitudes, their store and the load of the neighbour's; with that, the largest; the products with the scale and their rounding, for each half; the transposed store; and the stores of the scales. -/
structure Piece where
  (lo hi : Nat) (h0 h1 : Half) (w0 w1 : Nat) (m0 m1 : Peak) (st ld p0 p1 mul0 cvt0 mul1 cvt1 stm s0 s1 : Nat)

def pieces : List Piece := [
  ⟨2985, 3578, ⟨3000, 3008, 3009, 3012, 3013, 3016, 3018, 3019, 3022, 3024, 3025, 3028, 3032, 3033⟩, ⟨3003, 3035, 3036, 3039, 3040, 3042, 3044, 3045, 3047, 3049, 3050, 3053, 3057, 3058⟩, 2992, 2993, ⟨3060, 3061, 3064, 3065, 3068, 3069, 3070, 3071, 3072, 3073⟩, ⟨3062, 3063, 3066, 3067, 3074, 3075, 3076, 3077, 3078, 3079⟩, 3081, 3428, 3429, 3430, 3446, 3450, 3448, 3451, 3453, 3456, 3457⟩,
  ⟨2985, 3578, ⟨3001, 3087, 3088, 3091, 3092, 3095, 3097, 3098, 3101, 3103, 3104, 3107, 3111, 3112⟩, ⟨3005, 3114, 3115, 3118, 3119, 3121, 3123, 3124, 3126, 3128, 3129, 3132, 3136, 3137⟩, 3084, 3085, ⟨3139, 3140, 3143, 3144, 3147, 3148, 3149, 3150, 3151, 3152⟩, ⟨3141, 3142, 3145, 3146, 3153, 3154, 3155, 3156, 3157, 3158⟩, 3160, 3459, 3460, 3461, 3477, 3481, 3479, 3482, 3484, 3486, 3487⟩,
  ⟨2985, 3578, ⟨3171, 3179, 3180, 3183, 3184, 3187, 3189, 3190, 3193, 3195, 3196, 3199, 3203, 3204⟩, ⟨3174, 3206, 3207, 3210, 3211, 3213, 3215, 3216, 3218, 3220, 3221, 3224, 3228, 3229⟩, 3163, 3164, ⟨3231, 3232, 3235, 3236, 3239, 3240, 3241, 3242, 3243, 3244⟩, ⟨3233, 3234, 3237, 3238, 3245, 3246, 3247, 3248, 3249, 3250⟩, 3252, 3489, 3490, 3491, 3507, 3511, 3509, 3512, 3514, 3516, 3517⟩,
  ⟨2985, 3578, ⟨3172, 3258, 3259, 3262, 3263, 3266, 3268, 3269, 3272, 3274, 3275, 3278, 3282, 3283⟩, ⟨3176, 3285, 3286, 3289, 3290, 3292, 3294, 3295, 3297, 3299, 3300, 3303, 3307, 3308⟩, 3255, 3256, ⟨3310, 3311, 3314, 3315, 3318, 3319, 3320, 3321, 3322, 3323⟩, ⟨3312, 3313, 3316, 3317, 3324, 3325, 3326, 3327, 3328, 3329⟩, 3331, 3519, 3520, 3521, 3537, 3541, 3539, 3542, 3544, 3546, 3547⟩,
  ⟨2985, 3578, ⟨3345, 3350, 3351, 3354, 3355, 3358, 3360, 3361, 3364, 3366, 3367, 3370, 3374, 3375⟩, ⟨3347, 3377, 3378, 3381, 3382, 3384, 3386, 3387, 3389, 3391, 3392, 3395, 3399, 3400⟩, 3340, 3341, ⟨3402, 3403, 3406, 3407, 3410, 3411, 3412, 3413, 3414, 3415⟩, ⟨3404, 3405, 3408, 3409, 3416, 3417, 3418, 3419, 3420, 3421⟩, 3423, 3549, 3550, 3551, 3567, 3571, 3569, 3572, 3574, 3576, 3577⟩,
  ⟨3627, 4213, ⟨3636, 3644, 3645, 3648, 3649, 3652, 3654, 3655, 3658, 3660, 3661, 3664, 3668, 3669⟩, ⟨3639, 3671, 3672, 3675, 3676, 3678, 3680, 3681, 3683, 3685, 3686, 3689, 3693, 3694⟩, 3628, 3629, ⟨3696, 3697, 3700, 3701, 3704, 3705, 3706, 3707, 3708, 3709⟩, ⟨3698, 3699, 3702, 3703, 3710, 3711, 3712, 3713, 3714, 3715⟩, 3717, 4064, 4065, 4066, 4082, 4086, 4084, 4087, 4089, 4091, 4092⟩,
  ⟨3627, 4213, ⟨3637, 3723, 3724, 3727, 3728, 3731, 3733, 3734, 3737, 3739, 3740, 3743, 3747, 3748⟩, ⟨3641, 3750, 3751, 3754, 3755, 3757, 3759, 3760, 3762, 3764, 3765, 3768, 3772, 3773⟩, 3720, 3721, ⟨3775, 3776, 3779, 3780, 3783, 3784, 3785, 3786, 3787, 3788⟩, ⟨3777, 3778, 3781, 3782, 3789, 3790, 3791, 3792, 3793, 3794⟩, 3796, 4094, 4095, 4096, 4112, 4116, 4114, 4117, 4119, 4121, 4122⟩,
  ⟨3627, 4213, ⟨3807, 3815, 3816, 3819, 3820, 3823, 3825, 3826, 3829, 3831, 3832, 3835, 3839, 3840⟩, ⟨3810, 3842, 3843, 3846, 3847, 3849, 3851, 3852, 3854, 3856, 3857, 3860, 3864, 3865⟩, 3799, 3800, ⟨3867, 3868, 3871, 3872, 3875, 3876, 3877, 3878, 3879, 3880⟩, ⟨3869, 3870, 3873, 3874, 3881, 3882, 3883, 3884, 3885, 3886⟩, 3888, 4124, 4125, 4126, 4142, 4146, 4144, 4147, 4149, 4151, 4152⟩,
  ⟨3627, 4213, ⟨3808, 3900, 3901, 3904, 3905, 3908, 3910, 3911, 3914, 3916, 3917, 3920, 3924, 3925⟩, ⟨3812, 3927, 3928, 3931, 3932, 3934, 3936, 3937, 3939, 3941, 3942, 3945, 3949, 3950⟩, 3897, 3898, ⟨3952, 3953, 3956, 3957, 3960, 3961, 3962, 3963, 3964, 3965⟩, ⟨3954, 3955, 3958, 3959, 3966, 3967, 3968, 3969, 3970, 3971⟩, 3973, 4154, 4155, 4156, 4172, 4176, 4174, 4177, 4179, 4181, 4182⟩,
  ⟨3627, 4213, ⟨3981, 3986, 3987, 3990, 3991, 3994, 3996, 3997, 4000, 4002, 4003, 4006, 4010, 4011⟩, ⟨3983, 4013, 4014, 4017, 4018, 4020, 4022, 4023, 4025, 4027, 4028, 4031, 4035, 4036⟩, 3976, 3977, ⟨4038, 4039, 4042, 4043, 4046, 4047, 4048, 4049, 4050, 4051⟩, ⟨4040, 4041, 4044, 4045, 4052, 4053, 4054, 4055, 4056, 4057⟩, 4059, 4184, 4185, 4186, 4202, 4206, 4204, 4207, 4209, 4211, 4212⟩,
  ⟨4262, 4852, ⟨4271, 4279, 4280, 4283, 4284, 4287, 4289, 4290, 4293, 4295, 4296, 4299, 4303, 4304⟩, ⟨4274, 4306, 4307, 4310, 4311, 4313, 4315, 4316, 4318, 4320, 4321, 4324, 4328, 4329⟩, 4263, 4264, ⟨4331, 4332, 4335, 4336, 4339, 4340, 4341, 4342, 4343, 4344⟩, ⟨4333, 4334, 4337, 4338, 4345, 4346, 4347, 4348, 4349, 4350⟩, 4352, 4703, 4704, 4705, 4721, 4725, 4723, 4726, 4728, 4730, 4731⟩,
  ⟨4262, 4852, ⟨4272, 4358, 4359, 4362, 4363, 4366, 4368, 4369, 4372, 4374, 4375, 4378, 4382, 4383⟩, ⟨4276, 4385, 4386, 4389, 4390, 4392, 4394, 4395, 4397, 4399, 4400, 4403, 4407, 4408⟩, 4355, 4356, ⟨4410, 4411, 4414, 4415, 4418, 4419, 4420, 4421, 4422, 4423⟩, ⟨4412, 4413, 4416, 4417, 4424, 4425, 4426, 4427, 4428, 4429⟩, 4431, 4733, 4734, 4735, 4751, 4755, 4753, 4756, 4758, 4760, 4761⟩,
  ⟨4262, 4852, ⟨4448, 4456, 4457, 4460, 4461, 4464, 4466, 4467, 4470, 4472, 4473, 4476, 4480, 4481⟩, ⟨4451, 4483, 4484, 4487, 4488, 4490, 4492, 4493, 4495, 4497, 4498, 4501, 4505, 4506⟩, 4440, 4441, ⟨4508, 4509, 4512, 4513, 4516, 4517, 4518, 4519, 4520, 4521⟩, ⟨4510, 4511, 4514, 4515, 4522, 4523, 4524, 4525, 4526, 4527⟩, 4529, 4763, 4764, 4765, 4781, 4785, 4783, 4786, 4788, 4790, 4791⟩,
  ⟨4262, 4852, ⟨4449, 4535, 4536, 4539, 4540, 4543, 4545, 4546, 4549, 4551, 4552, 4555, 4559, 4560⟩, ⟨4453, 4562, 4563, 4566, 4567, 4569, 4571, 4572, 4574, 4576, 4577, 4580, 4584, 4585⟩, 4532, 4533, ⟨4587, 4588, 4591, 4592, 4595, 4596, 4597, 4598, 4599, 4600⟩, ⟨4589, 4590, 4593, 4594, 4601, 4602, 4603, 4604, 4605, 4606⟩, 4608, 4793, 4794, 4795, 4811, 4815, 4813, 4816, 4818, 4820, 4821⟩,
  ⟨4262, 4852, ⟨4616, 4625, 4626, 4629, 4630, 4633, 4635, 4636, 4639, 4641, 4642, 4645, 4649, 4650⟩, ⟨4618, 4652, 4653, 4656, 4657, 4659, 4661, 4662, 4664, 4666, 4667, 4670, 4674, 4675⟩, 4611, 4612, ⟨4677, 4678, 4681, 4682, 4685, 4686, 4687, 4688, 4689, 4690⟩, ⟨4679, 4680, 4683, 4684, 4691, 4692, 4693, 4694, 4695, 4696⟩, 4698, 4823, 4824, 4825, 4841, 4845, 4843, 4846, 4848, 4850, 4851⟩]
/-- Lines that a branch leaves out in a round's stretch. -/
def skipL (lo : Nat) : List Nat := bif Nat.beq lo 2985 then [2988, 2989, 2990, 3081, 3160, 3252, 3331, 3335, 3336, 3337, 3338, 3423, 3456, 3457, 3486, 3487, 3516, 3517, 3546, 3547] else
  bif Nat.beq lo 3627 then [3717, 3796, 3888, 3892, 3893, 3894, 3895, 3973, 4059, 4091, 4092, 4121, 4122, 4151, 4152, 4181, 4182] else [4352, 4431, 4435, 4436, 4437, 4438, 4529, 4608, 4698, 4730, 4731, 4760, 4761, 4790, 4791, 4820, 4821]
theorem ramps : ∀ g ∈ pieces, rampOk g.lo g.hi (skipL g.lo) = true := by
  have h : ([(2985, 3578), (3627, 4213), (4262, 4852)].all fun (a, b) => rampOk a b (skipL a)) = true := by decide +kernel
  have h1 : (pieces.all fun g => [(2985, 3578), (3627, 4213), (4262, 4852)].any fun x => decide (x = (g.lo, g.hi))) = true := by decide +kernel
  intro g hg
  obtain ⟨x, h2, h3⟩ := List.any_eq_true.1 (List.all_eq_true.1 h1 g hg)
  have := List.all_eq_true.1 h x h2
  rw [of_decide_eq_true h3] at this; exact this

/-! ## What the lines reckon -/

abbrev a0 (p : Nat) : Term := .var (ans p 0)
def lowT' (x : Term) : Term := .binary (.shl 32) x (.lit 16)
def highT' (x : Term) : Term := .binary (.and 32) x (.lit 4294901760)
def packT (x y : Term) : Term := .binary (.pack 32) x y
def negO : AluOp := .flt .neg Float.f32 1 .rn false false
def mulO : AluOp := .flt .mul Float.f32 2 .rn false false
def addO : AluOp := .flt .add Float.f32 2 .rn false false
def absO : AluOp := .flt .abs Float.f32 1 .rn false false
def topO : AluOp := .flt (.pick true false 2) Float.f32 1 .rn false false
def bfO : AluOp := .fcvt (.flt Float.f32) Float.bf16 2 1 .rn false false false
def fpO : AluOp := .fcvt (.flt Float.f32) Float.e4m3 2 1 .rn false false true

/-- A half's lines between `lo` and `hi`, but for its approximate results. -/
def Half.alus (h : Half) (w0 w1 : Nat) : List (Nat × AluOp × List Term) := [(h.gate, bfO, [.var (ans h.ld 1), a0 h.ld]), (h.val, bfO, [.var (ans h.ld 3), .var (ans h.ld 2)]), (h.neg0, negO, [lowT' (a0 h.gate)]), (h.neg1, negO, [highT' (a0 h.gate)]),
  (h.mul, mulO, [packT (a0 h.neg0) (a0 h.neg1), .lit 4591606991553079867]), (h.add, addO, [.lit 4575657222473777152, packT (a0 h.pow0) (a0 h.pow1)]), (h.byGate, mulO, [packT (lowT' (a0 h.gate)) (highT' (a0 h.gate)), packT (a0 h.rcp0) (a0 h.rcp1)]),
  (h.byVal, mulO, [a0 h.byGate, packT (lowT' (a0 h.val)) (highT' (a0 h.val))]), (h.byWeight, mulO, [a0 h.byVal, packT (a0 w0) (a0 w1)])]
def Half.apxs (h : Half) : List (Nat × Float.Fn × Term) := [(h.pow0, .ex2, .part (a0 h.mul) 0 32), (h.pow1, .ex2, .part (a0 h.mul) 32 32), (h.rcp0, .rcp, .part (a0 h.add) 0 32), (h.rcp1, .rcp, .part (a0 h.add) 32 32)]
def inside (g : Piece) (p : Nat) : Bool := Nat.ble g.lo p && Nat.blt p g.hi && !inB (skipL g.lo) p
def Half.ok (g : Piece) (h : Half) (e : Nat) : Bool := ((h.alus g.w0 g.w1).all fun x => inside g x.1 && isAlu g.hi x.1 x.2.1 x.2.2 && Nat.ble x.1 e) && h.apxs.all fun x => inside g x.1 && isApx g.hi x.1 x.2.1 x.2.2 && Nat.ble x.1 e
theorem halves_ok : (pieces.all fun g => g.h0.ok g g.h0.byWeight && g.h1.ok g g.h1.byWeight) = true := by decide +kernel

/-- The search's lines but for the shuffles. -/
def Peak.alus (m : Peak) (g : Piece) (o : Nat) : List (Nat × AluOp × List Term) := [(m.abs0, absO, [.part (a0 g.h0.byWeight) o 32]), (m.top0, topO, [a0 m.abs0, .lit 0]), (m.abs1, absO, [.part (a0 g.h1.byWeight) o 32]), (m.top1, topO, [a0 m.top0, a0 m.abs1]),
  (m.top4, topO, [a0 m.top1, a0 m.sh4]), (m.top8, topO, [a0 m.top4, a0 m.sh8]), (m.top16, topO, [a0 m.top8, a0 m.sh16])]
def flyOk (p d q : Nat) : Bool := match line p with | (none, .shfl .bfly x y a (.imm d') (.imm 31) _) => Nat.beq d' d && !Nat.beq x y && (match rd (bankAt p) a with | some u => sameT (strip u) (a0 q) | none => false) | _ => false
def Peak.ok (m : Peak) (g : Piece) (o : Nat) : Bool := ((m.alus g o).all fun x => inside g x.1 && isAlu g.hi x.1 x.2.1 x.2.2 && Nat.ble x.1 m.top16) && [(m.sh4, 4, m.top1), (m.sh8, 8, m.top4), (m.sh16, 16, m.top8)].all (fun x => inside g x.1 && flyOk x.1 x.2.1 x.2.2 && Nat.blt x.2.2 x.1 && together x.1) &&
  Nat.blt g.h0.byWeight m.sh4 && Nat.blt g.h1.byWeight m.sh4 && Nat.blt m.sh4 m.top4 && Nat.blt m.top4 m.sh8 && Nat.blt m.sh8 m.top8 && Nat.blt m.top8 m.sh16 && Nat.blt m.sh16 m.top16 && Nat.blt m.top16 g.st && Nat.blt m.top0 m.sh4 && Nat.blt m.top1 m.sh4
theorem peaks_ok : (pieces.all fun g => g.m0.ok g 0 && g.m1.ok g 32) = true := by decide +kernel

/-- The scale from the largest magnitude, and the factor. -/
def scalT (x : Term) : Term := .ternary .selp (.lit 105) (.binary (.add 32) (.binary (.shr 32 false) (.binary (.add 32) x (.lit 2097151)) (.lit 23)) (.lit 4294967288)) (.binary (.setp .lt 32 false) (.binary (.add 32) x (.lit 2097151)) (.lit 947912704))
def factT (x : Term) : Term := .binary (.sub 32) (.lit 2130706432) (.binary (.shl 32) (scalT x) (.lit 23))
def Piece.last (g : Piece) : List (Nat × AluOp × List Term) := [(g.p0, topO, [a0 g.m0.top16, .var (ans g.ld 0)]), (g.p1, topO, [a0 g.m1.top16, .var (ans g.ld 1)]), (g.mul0, mulO, [a0 g.h0.byWeight, packT (factT (a0 g.p0)) (factT (a0 g.p1))]), (g.mul1, mulO, [a0 g.h1.byWeight, packT (factT (a0 g.p0)) (factT (a0 g.p1))]),
  (g.cvt0, fpO, [.part (a0 g.mul0) 32 32, .part (a0 g.mul0) 0 32]), (g.cvt1, fpO, [.part (a0 g.mul1) 32 32, .part (a0 g.mul1) 0 32])]
def Piece.ok (g : Piece) : Bool := (g.last.all fun x => inside g x.1 && isAlu g.hi x.1 x.2.1 x.2.2 && Nat.blt x.1 g.stm) && Nat.blt g.st g.ld && Nat.blt g.ld g.stm && Nat.blt g.stm g.s0 && Nat.blt g.s0 g.s1 && Nat.blt g.s1 g.hi &&
  (match line g.stm with | (none, .stmatrix 1 true _ [x]) => (match rd (bankAt g.stm) x with | some u => sameT (strip u) (.binary (.pack 16) (a0 g.cvt0) (a0 g.cvt1)) | none => false) | _ => false) &&
  [(g.s0, g.p0), (g.s1, g.p1)].all fun x => match line x.1 with | (none, .st .weak (.sp .shared) 1 _ [y]) => (match rd (bankAt x.1) y with | some u => sameT (strip u) (scalT (a0 x.2)) | none => false) | _ => false
theorem lasts_ok : (pieces.all Piece.ok) = true := by decide +kernel
/-- And the numbers among the uses of shared memory: the piece's place in its round, and in the two rounds that the rows' buffer holds. -/
theorem places_ok : ((pieces.zipIdx).all fun (g, i) => useL.any (fun x => decide (x = (g.st, 0, i % 5))) && useL.any (fun x => decide (x = (g.ld, 1, i % 5))) && useL.any (fun x => decide (x = (g.stm, 5, i % 10))) && useL.any (fun x => decide (x = (g.s0, 2, 2 * (i % 5)))) && useL.any (fun x => decide (x = (g.s1, 2, 2 * (i % 5) + 1)))) = true := by decide +kernel
end Lachesis.MegaMoe.Num
