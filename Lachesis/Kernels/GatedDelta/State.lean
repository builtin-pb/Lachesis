import Kernels.GatedDelta.BlockPart
import Kernels.GatedDelta.Inverse

/-! # Warps 4 to 7 keep the state: what they do for a chunk

Thread `p < 128` of the four warps, chunk `n`. A thread holds one value
coordinate: a row of the state, 128 columns of Tensor Memory, and the 64
tokens at that coordinate of a chunk's values and output. -/

namespace Lachesis.GatedDelta
open Front Flow
namespace State
open Inverse (hold tell cell gate)

/-- The first token and the coordinate in the matrices of values and outputs, whose 64 rows of 128 are two tiles of 64 columns. -/
def row (p : Nat) := 64*(p/64) + 8*(p/16%2) + p%8
def col (p : Nat) := 8*(p/8%2) + 32*(p/32%2)
/-- From one half of a tile to the other, as the text adds it. -/
def side (p : Nat) := if p/2%2 = 0 then 16 else 4294967280
def prod (n j : Nat) := 223488 + 256*(n%5) + 4*j
def value (n : Nat) := 99328 + 16384*(n%3)
def output (n : Nat) := 189440 + 16384*(n%2)

/-- The gate of the chunk, and the product of its 64 gates. -/
def enter (p i n : Nat) : List Code :=
  [.run (List.range' 2443 4) [],
   .op 2447 (hold .gate false i n 0 2640),
   .run (List.range' 2448 7) [2450, 2452],
   .op 2455 (.ld 4 (prod n 63) [2646])]
/-- The state read: the rounded state for the products and the decayed state for the update. -/
def rounded (p i n : Nat) : List Code :=
  [.op 2456 (hold .state false i n 0 2647),
   .run (List.range' 2457 1) [2457],
   .op 2458 (.fence .tcAfter),
   .op 2459 (.tcLd .s32x32b 0 0 0 [2648, 2649, 2650, 2651, 2652, 2653, 2654, 2655, 2656, 2657, 2658, 2659, 2660, 2661, 2662, 2663, 2664, 2665, 2666, 2667, 2668, 2669, 2670, 2671, 2672, 2673, 2674, 2675, 2676, 2677, 2678, 2679]),
   .run (List.range' 2460 16) [],
   .op 2476 (.tcLd .s32x32b 0 0 32 [2696, 2697, 2698, 2699, 2700, 2701, 2702, 2703, 2704, 2705, 2706, 2707, 2708, 2709, 2710, 2711, 2712, 2713, 2714, 2715, 2716, 2717, 2718, 2719, 2720, 2721, 2722, 2723, 2724, 2725, 2726, 2727]),
   .run (List.range' 2477 16) [],
   .op 2493 (.tcLd .s32x32b 0 0 64 [2744, 2745, 2746, 2747, 2748, 2749, 2750, 2751, 2752, 2753, 2754, 2755, 2756, 2757, 2758, 2759, 2760, 2761, 2762, 2763, 2764, 2765, 2766, 2767, 2768, 2769, 2770, 2771, 2772, 2773, 2774, 2775]),
   .run (List.range' 2494 16) [],
   .op 2510 (.tcLd .s32x32b 0 0 96 [2792, 2793, 2794, 2795, 2796, 2797, 2798, 2799, 2800, 2801, 2802, 2803, 2804, 2805, 2806, 2807, 2808, 2809, 2810, 2811, 2812, 2813, 2814, 2815, 2816, 2817, 2818, 2819, 2820, 2821, 2822, 2823]),
   .run (List.range' 2511 160) [],
   .op 2671 (.tcSt .s32x32b 0 0 192 [3054, 3055, 3052, 3053, 3050, 3051, 3048, 3049, 3046, 3047, 3044, 3045, 3042, 3043, 3040, 3041]),
   .run (List.range' 2672 16) [],
   .op 2688 (.tcSt .s32x32b 0 0 208 [3078, 3079, 3076, 3077, 3074, 3075, 3072, 3073, 3070, 3071, 3068, 3069, 3066, 3067, 3064, 3065]),
   .run (List.range' 2689 16) [],
   .op 2705 (.tcSt .s32x32b 0 0 224 [3102, 3103, 3100, 3101, 3098, 3099, 3096, 3097, 3094, 3095, 3092, 3093, 3090, 3091, 3088, 3089]),
   .run (List.range' 2706 16) [],
   .op 2722 (.tcSt .s32x32b 0 0 240 [3126, 3127, 3124, 3125, 3122, 3123, 3120, 3121, 3118, 3119, 3116, 3117, 3114, 3115, 3112, 3113]),
   .op 2723 (.tcWait false),
   .op 2724 (.tcWait true),
   .op 2725 (.fence .tcBefore),
   .run (List.range' 2726 1) [],
   .op 2727 (tell .rounded false i n 0 p 3129),
   .run (List.range' 2728 81) [],
   .op 2809 (.tcSt .s32x32b 0 0 0 [3225, 3226, 3223, 3224, 3221, 3222, 3219, 3220, 3217, 3218, 3215, 3216, 3213, 3214, 3211, 3212, 3209, 3210, 3207, 3208, 3205, 3206, 3203, 3204, 3201, 3202, 3199, 3200, 3197, 3198, 3195, 3196]),
   .run (List.range' 2810 16) [],
   .op 2826 (.tcSt .s32x32b 0 0 32 [3257, 3258, 3255, 3256, 3253, 3254, 3251, 3252, 3249, 3250, 3247, 3248, 3245, 3246, 3243, 3244, 3241, 3242, 3239, 3240, 3237, 3238, 3235, 3236, 3233, 3234, 3231, 3232, 3229, 3230, 3227, 3228]),
   .run (List.range' 2827 16) [],
   .op 2843 (.tcSt .s32x32b 0 0 64 [3289, 3290, 3287, 3288, 3285, 3286, 3283, 3284, 3281, 3282, 3279, 3280, 3277, 3278, 3275, 3276, 3273, 3274, 3271, 3272, 3269, 3270, 3267, 3268, 3265, 3266, 3263, 3264, 3261, 3262, 3259, 3260]),
   .run (List.range' 2844 16) [],
   .op 2860 (.tcSt .s32x32b 0 0 96 [3321, 3322, 3319, 3320, 3317, 3318, 3315, 3316, 3313, 3314, 3311, 3312, 3309, 3310, 3307, 3308, 3305, 3306, 3303, 3304, 3301, 3302, 3299, 3300, 3297, 3298, 3295, 3296, 3293, 3294, 3291, 3292]),
   .op 2861 (.tcWait true),
   .op 2862 (tell .state true i n 0 p 3323)]
/-- The decays and the weights of the 64 tokens, and the gates' return. -/
def decays (p i n : Nat) : List Code :=
  [.run (List.range' 2863 1) [],
   .op 2864 (.ld 8 (prod n (0 + 2*(p%4))) [3325]),
   .op 2865 (.ld 8 (prod n (8 + 2*(p%4))) [3326]),
   .op 2866 (.ld 8 (prod n (16 + 2*(p%4))) [3327]),
   .op 2867 (.ld 8 (prod n (24 + 2*(p%4))) [3328]),
   .op 2868 (.ld 8 (prod n (32 + 2*(p%4))) [3329]),
   .op 2869 (.ld 8 (prod n (40 + 2*(p%4))) [3330]),
   .op 2870 (.ld 8 (prod n (48 + 2*(p%4))) [3331]),
   .op 2871 (.ld 8 (prod n (56 + 2*(p%4))) [3332]),
   .op 2872 (.ld 4 (gate n 63) [3333]),
   .op 2873 (.ld 4 (gate n (0 + 2*(p%4))) [3334, 3335]),
   .run (List.range' 2874 8) [],
   .op 2882 (.ld 4 (gate n (8 + 2*(p%4))) [3345, 3346]),
   .run (List.range' 2883 7) [],
   .op 2890 (.ld 4 (gate n (16 + 2*(p%4))) [3355, 3356]),
   .run (List.range' 2891 7) [],
   .op 2898 (.ld 4 (gate n (24 + 2*(p%4))) [3365, 3366]),
   .run (List.range' 2899 7) [],
   .op 2906 (.ld 4 (gate n (32 + 2*(p%4))) [3375, 3376]),
   .run (List.range' 2907 7) [],
   .op 2914 (.ld 4 (gate n (40 + 2*(p%4))) [3385, 3386]),
   .run (List.range' 2915 7) [],
   .op 2922 (.ld 4 (gate n (48 + 2*(p%4))) [3395, 3396]),
   .run (List.range' 2923 7) [],
   .op 2930 (.ld 4 (gate n (56 + 2*(p%4))) [3405, 3406]),
   .run (List.range' 2931 5) [],
   .op 2936 (tell .gate true i n 0 (128+p) 3413)]
/-- The values at this coordinate. -/
def values (p i n : Nat) : List Code :=
  [.run (List.range' 2937 3) [],
   .op 2940 (hold .value false i n 0 3417),
   .run (List.range' 2941 7) [2943, 2945],
   .op 2948 (.ldm true (cell (value n) (row p) (col p)) [3423, 3424, 3425, 3426]),
   .op 2949 (.ldm true (cell (value n) (row p + 16) (col p)) [3427, 3428, 3429, 3430]),
   .op 2950 (.ldm true (cell (value n) (row p + 32) (col p)) [3431, 3432, 3433, 3434]),
   .op 2951 (.ldm true (cell (value n) (row p + 48) (col p)) [3435, 3436, 3437, 3438]),
   .run (List.range' 2952 2) [],
   .op 2954 (.ldm true (cell (value n) (row p) (col p + 16)) [3441, 3442, 3443, 3444]),
   .op 2955 (.ldm true (cell (value n) (row p + 16) (col p + 16)) [3445, 3446, 3447, 3448]),
   .op 2956 (.ldm true (cell (value n) (row p + 32) (col p + 16)) [3449, 3450, 3451, 3452]),
   .op 2957 (.ldm true (cell (value n) (row p + 48) (col p + 16)) [3453, 3454, 3455, 3456])]
/-- The first product of the keys taken from the values, and the products of the queries scaled. -/
def residual (p i n : Nat) : List Code :=
  [.run (List.range' 2958 1) [],
   .op 2959 (hold .ks false i n 0 3458),
   .op 2960 (.fence .tcAfter),
   .op 2961 (.tcLd .s16x256b 0 0 384 [3459, 3460, 3461, 3462, 3463, 3464, 3465, 3466, 3467, 3468, 3469, 3470, 3471, 3472, 3473, 3474, 3475, 3476, 3477, 3478, 3479, 3480, 3481, 3482, 3483, 3484, 3485, 3486, 3487, 3488, 3489, 3490]),
   .run (List.range' 2962 16) [],
   .op 2978 (.tcLd .s16x256b 0 16 384 [3507, 3508, 3509, 3510, 3511, 3512, 3513, 3514, 3515, 3516, 3517, 3518, 3519, 3520, 3521, 3522, 3523, 3524, 3525, 3526, 3527, 3528, 3529, 3530, 3531, 3532, 3533, 3534, 3535, 3536, 3537, 3538]),
   .run (List.range' 2979 48) [],
   .op 3027 (.tcWait false),
   .op 3028 (tell .ks true i n 0 p 3587),
   .run (List.range' 3029 120) [],
   .op 3149 (.tcSt .s16x128b 0 0 448 [3746, 3747, 3744, 3745, 3742, 3743, 3740, 3741, 3738, 3739, 3736, 3737, 3734, 3735, 3732, 3733]),
   .run (List.range' 3150 8) [],
   .op 3158 (.tcSt .s16x128b 0 16 448 [3762, 3763, 3760, 3761, 3758, 3759, 3756, 3757, 3754, 3755, 3752, 3753, 3750, 3751, 3748, 3749]),
   .op 3159 (.tcWait true),
   .op 3160 (.fence .tcBefore),
   .op 3161 (tell .residual false i n 0 p 3764),
   .op 3162 (hold .qs false i n 0 3765),
   .op 3163 (.fence .tcAfter),
   .op 3164 (.tcLd .s16x256b 0 0 128 [3766, 3767, 3768, 3769, 3770, 3771, 3772, 3773, 3774, 3775, 3776, 3777, 3778, 3779, 3780, 3781, 3782, 3783, 3784, 3785, 3786, 3787, 3788, 3789, 3790, 3791, 3792, 3793, 3794, 3795, 3796, 3797]),
   .run (List.range' 3165 16) [],
   .op 3181 (.tcLd .s16x256b 0 16 128 [3814, 3815, 3816, 3817, 3818, 3819, 3820, 3821, 3822, 3823, 3824, 3825, 3826, 3827, 3828, 3829, 3830, 3831, 3832, 3833, 3834, 3835, 3836, 3837, 3838, 3839, 3840, 3841, 3842, 3843, 3844, 3845]),
   .run (List.range' 3182 96) [],
   .op 3278 (.tcSt .s16x256b 0 0 128 [3956, 3957, 3954, 3955, 3952, 3953, 3950, 3951, 3948, 3949, 3946, 3947, 3944, 3945, 3942, 3943, 3940, 3941, 3938, 3939, 3936, 3937, 3934, 3935, 3932, 3933, 3930, 3931, 3928, 3929, 3926, 3927]),
   .run (List.range' 3279 16) [],
   .op 3295 (.tcSt .s16x256b 0 16 128 [3988, 3989, 3986, 3987, 3984, 3985, 3982, 3983, 3980, 3981, 3978, 3979, 3976, 3977, 3974, 3975, 3972, 3973, 3970, 3971, 3968, 3969, 3966, 3967, 3964, 3965, 3962, 3963, 3960, 3961, 3958, 3959]),
   .op 3296 (.tcWait true),
   .op 3297 (tell .qs true i n 0 p 3990),
   .op 3298 (hold .ks false i n 1 3991),
   .op 3299 (.barWarp)]
/-- Lane 0 of a warp returns the values. -/
def returned (p i n : Nat) : List Code :=
  .run [3300] [] :: if p%32 = 0 then [.op 3301 (.fence (.proxy (.sp .shared))), .run (List.range' 3302 1) [], .op 3303 (tell .value true i n 0 (p/32) 3993)] else []
/-- The correction, for the output and for the update. -/
def corrected (p i n : Nat) : List Code :=
  [.op 3304 (.fence .tcAfter),
   .op 3305 (.tcLd .s16x256b 0 0 384 [3994, 3995, 3996, 3997, 3998, 3999, 4000, 4001, 4002, 4003, 4004, 4005, 4006, 4007, 4008, 4009, 4010, 4011, 4012, 4013, 4014, 4015, 4016, 4017, 4018, 4019, 4020, 4021, 4022, 4023, 4024, 4025]),
   .run (List.range' 3306 56) [],
   .op 3362 (.tcLd .s16x256b 0 16 384 [4098, 4099, 4100, 4101, 4102, 4103, 4104, 4105, 4106, 4107, 4108, 4109, 4110, 4111, 4112, 4113, 4114, 4115, 4116, 4117, 4118, 4119, 4120, 4121, 4122, 4123, 4124, 4125, 4126, 4127, 4128, 4129]),
   .run (List.range' 3363 56) [],
   .op 3419 (.tcWait false),
   .run (List.range' 3420 1) [],
   .op 3421 (tell .ks true i n 1 p 4203),
   .run (List.range' 3422 50) [],
   .op 3472 (.tcSt .s16x128b 0 0 448 [4260, 4261, 4258, 4259, 4256, 4257, 4254, 4255, 4252, 4253, 4250, 4251, 4248, 4249, 4246, 4247]),
   .run (List.range' 3473 48) [],
   .op 3521 (.tcSt .s16x128b 0 0 480 [4332, 4333, 4330, 4331, 4328, 4329, 4326, 4327, 4324, 4325, 4322, 4323, 4320, 4321, 4318, 4319]),
   .run (List.range' 3522 8) [],
   .op 3530 (.tcSt .s16x128b 0 16 448 [4348, 4349, 4346, 4347, 4344, 4345, 4342, 4343, 4340, 4341, 4338, 4339, 4336, 4337, 4334, 4335]),
   .run (List.range' 3531 48) [],
   .op 3579 (.tcSt .s16x128b 0 16 480 [4420, 4421, 4418, 4419, 4416, 4417, 4414, 4415, 4412, 4413, 4410, 4411, 4408, 4409, 4406, 4407]),
   .op 3580 (.tcWait true),
   .op 3581 (.fence .tcBefore),
   .op 3582 (tell .correction false i n 0 p 4422),
   .op 3583 (tell .decayed false i n 0 p 4423)]
/-- Room for the output. -/
def room (p i n : Nat) : List Code :=
  [.run (List.range' 3584 3) [],
   .op 3587 (hold .output true i n 0 4427),
   .run (List.range' 3588 5) [3590, 3592]]
/-- The output's 64 rows at this coordinate. -/
def stored (p i n : Nat) : List Code :=
  [.op 3593 (hold .qs false i n 1 4431),
   .op 3594 (.fence .tcAfter),
   .op 3595 (.tcLd .s16x256b 0 0 128 [4432, 4433, 4434, 4435, 4436, 4437, 4438, 4439, 4440, 4441, 4442, 4443, 4444, 4445, 4446, 4447, 4448, 4449, 4450, 4451, 4452, 4453, 4454, 4455, 4456, 4457, 4458, 4459, 4460, 4461, 4462, 4463]),
   .run (List.range' 3596 16) [],
   .op 3612 (.tcLd .s16x256b 0 16 128 [4480, 4481, 4482, 4483, 4484, 4485, 4486, 4487, 4488, 4489, 4490, 4491, 4492, 4493, 4494, 4495, 4496, 4497, 4498, 4499, 4500, 4501, 4502, 4503, 4504, 4505, 4506, 4507, 4508, 4509, 4510, 4511]),
   .run (List.range' 3613 86) [],
   .op 3699 (.stm true (cell (output n) (row p) (col p)) [4628, 4629, 4630, 4631]),
   .run (List.range' 3700 4) [],
   .op 3704 (.stm true (cell (output n) (row p + 16) (col p)) [4634, 4635, 4636, 4637]),
   .run (List.range' 3705 4) [],
   .op 3709 (.stm true (cell (output n) (row p + 32) (col p)) [4640, 4641, 4642, 4643]),
   .run (List.range' 3710 4) [],
   .op 3714 (.stm true (cell (output n) (row p + 48) (col p)) [4646, 4647, 4648, 4649]),
   .run (List.range' 3715 5) [],
   .op 3720 (.stm true (cell (output n) (row p) (col p + 16)) [4653, 4654, 4655, 4656]),
   .run (List.range' 3721 4) [],
   .op 3725 (.stm true (cell (output n) (row p + 16) (col p + 16)) [4659, 4660, 4661, 4662]),
   .run (List.range' 3726 4) [],
   .op 3730 (.stm true (cell (output n) (row p + 32) (col p + 16)) [4665, 4666, 4667, 4668]),
   .run (List.range' 3731 4) [],
   .op 3735 (.stm true (cell (output n) (row p + 48) (col p + 16)) [4671, 4672, 4673, 4674]),
   .op 3736 (.fence (.proxy (.sp .shared))),
   .op 3737 (tell .qs true i n 1 p 4675),
   .op 3738 (tell .output false i n 0 p 4676)]
def chunk (p i n : Nat) : List Code := enter p i n ++ rounded p i n ++ decays p i n ++ values p i n ++ residual p i n ++ returned p i n ++ corrected p i n ++ room p i n ++ stored p i n

/-- The lane's fixed numbers. -/
def fixed (p : Nat) : Regs :=
  [(95, 1024), (155, p%32), (179, 1328), (181, 1352), (192, 1336), (213, 1400), (2348, side p), (2353, 1024 + cell 0 (row p) (col p)), (2379, 8*(p%4)), (2585, 1344),
   (2328, 2097152*(p/32) + 0), (2357, 2097152*(p/32) + 32), (2358, 2097152*(p/32) + 64), (2359, 2097152*(p/32) + 96), (2355, 2097152*(p/32) + 192), (2360, 2097152*(p/32) + 208), (2361, 2097152*(p/32) + 224), (2362, 2097152*(p/32) + 240), (2333, 2097152*(p/32) + 384), (2363, 2097152*(p/32) + 1048960), (2336, 2097152*(p/32) + 448), (2364, 2097152*(p/32) + 1049024), (2366, 2097152*(p/32) + 480), (2367, 2097152*(p/32) + 1049056), (2337, 2097152*(p/32) + 128), (2365, 2097152*(p/32) + 1048704)]

/-- The next stages of the ring buffers, and the turn of the state. -/
def gates (g : Nat) : Regs := [(293,g%5), (294,g/5%2)]
def turns (i s : Nat) : Regs := [(2380,(s+i)%2)]
def vals (v : Nat) : Regs := [(2382,v%3), (2381,v/3%2)]
def outs (w : Nat) : Regs := [(2317,w%2), (2316,1-w/2%2)]
/-- The stages of the chunk at hand. -/
def here (n : Nat) : Regs := [(2634,n%5), (2635,n%3), (2633,n%2)]
def ring (n : Nat) : Regs := [(2638,1024 + 8*(n%5)), (2645,1024 + 256*(n%5))]
def lead (p : Nat) : Regs := [(2636,if p%32 = 0 then 0 else 1)]

/-- The registers that a chunk leaves alone, whatever they hold. -/
def others : List Nat := [66, 67, 68, 69, 71, 72, 73, 74, 75, 77, 78, 79, 82, 83, 86, 87, 101, 103, 2309, 2310, 2311, 2312, 2313, 2314, 2325, 2332, 2354, 2356, 2373, 2375, 2378, 2383, 2407, 2408, 2631, 2632]
def base : List Nat := others ++ keys (fixed 0) ++ [2634, 293, 294, 2380, 2635, 2382, 2381, 2633, 2317, 2316]
/-- The data that cross the cuts. -/
def weights : List Nat := [3343, 3344, 3353, 3354, 3363, 3364, 3373, 3374, 3383, 3384, 3393, 3394, 3403, 3404, 3411, 3412]
def early : List Nat := [3325, 3326, 3327, 3328, 3329, 3330, 3331, 3332]
def column : List Nat := [3423, 3424, 3425, 3426, 3427, 3428, 3429, 3430, 3431, 3432, 3433, 3434, 3435, 3436, 3437, 3438, 3441, 3442, 3443, 3444, 3445, 3446, 3447, 3448, 3449, 3450, 3451, 3452, 3453, 3454, 3455, 3456]
def across : Nat → List Nat
  | 1 => [2636, 2638, 2645, 2646]
  | 2 => [2636, 2638, 2645, 3128]
  | 3 => [2636, 3128] ++ early ++ weights
  | 4 => [2636, 3128, 3415, 3439] ++ early ++ weights ++ column
  | 5 => [2636, 3415, 3439] ++ weights
  | 6 => [3439] ++ weights
  | 7 => [3439, 4202]
  | 8 => [3439, 4202, 4425]
  | _ => []
/-- What a piece leaves as it was. -/
def same (k : Nat) (moved : List Nat) : List Nat := (base ++ (across k).filter (across (k+1)).contains).filter (!moved.contains ·)
def mask (k : Nat) : Nat := bits1 (across k) (bits1 base 0)

noncomputable def check1 (p i n : Nat) := part (4+p/32) (p%32) 2443 2456 ((2634,n%5) :: gates n ++ fixed p) (gates (n+1) ++ lead p ++ ring n) (mask 0) (mask 1) (bits1 (same 0 [293, 294]) 0) (enter p i n)
noncomputable def check2 (p i n : Nat) := part (4+p/32) (p%32) 2456 2863 (turns i n ++ fixed p) (turns i (n+1) ++ [(3128,1)]) (mask 1) (mask 2) (bits1 (same 1 [2380]) 0) (rounded p i n)
noncomputable def check3 (p i n : Nat) := part (4+p/32) (p%32) 2863 2937 (ring n ++ [(3128,1)] ++ fixed p) ([]) (mask 2) (mask 3) (bits1 (same 2 []) 0) (decays p i n)
noncomputable def check4 (p i n : Nat) := part (4+p/32) (p%32) 2937 2958 ((2635,n%3) :: vals n ++ fixed p) (vals (n+1) ++ [(3415,1024 + 8*(n%3)), (3439,2*side p%4294967296)]) (mask 3) (mask 4) (bits1 (same 3 [2382, 2381]) 0) (values p i n)
noncomputable def check5 (p i n : Nat) := part (4+p/32) (p%32) 2958 3300 ([(3128,1)] ++ fixed p) ([]) (mask 4) (mask 5) (bits1 (same 4 []) 0) (residual p i n)
noncomputable def check6 (p i n : Nat) := part (4+p/32) (p%32) 3300 3304 (lead p ++ [(3415,1024 + 8*(n%3))] ++ fixed p) ([]) (mask 5) (mask 6) (bits1 (same 5 []) 0) (returned p i n)
noncomputable def check7 (p i n : Nat) := part (4+p/32) (p%32) 3304 3584 ([] ++ fixed p) ([(4202,1)]) (mask 6) (mask 7) (bits1 (same 6 []) 0) (corrected p i n)
noncomputable def check8 (p i n : Nat) := part (4+p/32) (p%32) 3584 3593 ((2633,n%2) :: outs n ++ fixed p) (outs (n+1) ++ [(4425,1024 + 8*(n%2))]) (mask 7) (mask 8) (bits1 (same 7 [2317, 2316]) 0) (room p i n)
noncomputable def check9 (p i n : Nat) := part (4+p/32) (p%32) 3593 3739 ([(2633,n%2), (3439,2*side p%4294967296), (4202,1), (4425,1024 + 8*(n%2))] ++ fixed p) ([]) (mask 8) (mask 9) (bits1 (same 8 []) 0) (stored p i n)
end State
end Lachesis.GatedDelta
