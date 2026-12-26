import Kernels.FA4Causal.Rules

/-! # What a thread's registers hold line by line, whatever it is told: the table

A script wrote it from an abstract run of the text. The kernel checks it (`Keep.lean`).
-/

namespace Lachesis.FA4Causal

/-- A register's number: one number; one that the thread's number `x` gives; one that goes with the stage `v`, which is below 3; the stage itself. -/
inductive Holds | con (n : Nat) | tid (f : Nat → Nat) | stg (f : Nat → Nat) | root
/-- Register `r` holds it before each line from `a` on, before `b`. -/
structure Row where
  r : Nat
  a : Nat
  b : Nat
  v : Holds

def tab : List Row := [
  ⟨0, 0, 4437, .tid fun x => x⟩, ⟨9, 6, 711, .con 1572864⟩, ⟨10, 7, 711, .con 1835008⟩, ⟨11, 8, 711, .con 2097152⟩,
  ⟨12, 9, 317, .con 2359296⟩, ⟨29, 22, 23, .con 1024⟩, ⟨30, 23, 4529, .con 1024⟩, ⟨32, 24, 173, .tid fun x => x⟩,
  ⟨33, 25, 26, .tid fun x => x / 32⟩, ⟨34, 26, 27, .tid fun x => x / 32⟩, ⟨36, 27, 4439, .tid fun x => x / 32⟩, ⟨59, 57, 1374, .con 1040⟩,
  ⟨68, 72, 1374, .con 1104⟩, ⟨77, 87, 1374, .con 1136⟩, ⟨78, 88, 5836, .con 1120⟩, ⟨87, 102, 5836, .con 1168⟩,
  ⟨104, 129, 5836, .con 1232⟩, ⟨105, 130, 5836, .con 1216⟩, ⟨114, 144, 5836, .con 1248⟩, ⟨119, 152, 5836, .con 3360⟩,
  ⟨127, 163, 164, .con 1⟩, ⟨129, 166, 1427, .con 3368⟩, ⟨133, 171, 172, .con 512⟩, ⟨134, 173, 711, .tid fun x => x % 32⟩,
  ⟨136, 179, 5836, .con 3376⟩, ⟨137, 180, 181, .tid fun x => if 13 < x / 32 then 1 else 0⟩, ⟨138, 182, 183, .tid fun x => if x / 32 = 12 then 1 else 0⟩, ⟨139, 184, 185, .tid fun x => if x / 32 = 13 then 1 else 0⟩,
  ⟨179, 226, 317, .con 1256⟩, ⟨180, 227, 317, .con 3368⟩, ⟨182, 229, 317, .con 1240⟩, ⟨186, 233, 234, .con 0⟩,
  ⟨192, 239, 241, .con 2359296⟩, ⟨193, 240, 242, .con 1⟩, ⟨194, 241, 242, .con 4398048870400⟩, ⟨195, 242, 256, .con 4398048870400⟩,
  ⟨201, 260, 315, .con 1⟩, ⟨248, 319, 320, .tid fun x => if x / 32 = 14 then 1 else 0⟩, ⟨249, 321, 322, .tid fun x => if x / 32 ≠ 15 then 1 else 0⟩, ⟨250, 323, 334, .con 3368⟩,
  ⟨258, 331, 332, .con 1⟩, ⟨309, 385, 711, .con 86016⟩, ⟨310, 386, 741, .con 1032⟩, ⟨311, 387, 736, .con 1048⟩,
  ⟨312, 388, 711, .con 102400⟩, ⟨313, 389, 711, .con 118784⟩, ⟨315, 391, 711, .con 3360⟩, ⟨316, 392, 711, .con 3368⟩,
  ⟨317, 393, 711, .con 69632⟩, ⟨318, 394, 398, .con 0⟩, ⟨319, 395, 398, .con 1⟩, ⟨321, 397, 555, .root⟩,
  ⟨341, 417, 418, .stg fun v => 0 + 8 * v⟩, ⟨342, 418, 421, .stg fun v => 1024 + 8 * v⟩, ⟨343, 419, 452, .stg fun v => 1056 + 8 * v⟩, ⟨345, 421, 422, .stg fun v => 1080 + 8 * v⟩,
  ⟨352, 428, 429, .stg fun v => 0 + 32768 * v⟩, ⟨353, 429, 452, .stg fun v => 1024 + 32768 * v⟩, ⟨358, 434, 436, .con 1835008⟩, ⟨359, 435, 437, .con 1⟩,
  ⟨360, 436, 437, .con 4398048346112⟩, ⟨361, 437, 441, .con 4398048346112⟩, ⟨367, 445, 447, .con 1835008⟩, ⟨368, 446, 448, .con 1⟩,
  ⟨369, 447, 448, .con 4398048346112⟩, ⟨370, 448, 452, .con 4398048346112⟩, ⟨383, 463, 465, .con 1572864⟩, ⟨384, 464, 466, .con 1⟩,
  ⟨385, 465, 466, .con 4398048083968⟩, ⟨386, 466, 470, .con 4398048083968⟩, ⟨392, 474, 476, .con 1572864⟩, ⟨393, 475, 477, .con 1⟩,
  ⟨394, 476, 477, .con 4398048083968⟩, ⟨395, 477, 481, .con 4398048083968⟩, ⟨398, 482, 484, .stg fun v => v + 1⟩, ⟨399, 483, 484, .stg fun v => v / 2⟩,
  ⟨400, 484, 553, .stg fun v => (v + 1) % 3⟩, ⟨414, 498, 500, .con 1572864⟩, ⟨415, 499, 501, .con 1⟩, ⟨416, 500, 501, .con 4398048083968⟩,
  ⟨417, 501, 505, .con 4398048083968⟩, ⟨423, 509, 511, .con 1572864⟩, ⟨424, 510, 512, .con 1⟩, ⟨425, 511, 512, .con 4398048083968⟩,
  ⟨426, 512, 516, .con 4398048083968⟩, ⟨429, 518, 519, .stg fun v => 0 + 8 * ((v + 1) % 3)⟩, ⟨430, 519, 522, .stg fun v => 1024 + 8 * ((v + 1) % 3)⟩, ⟨431, 520, 552, .stg fun v => 1056 + 8 * ((v + 1) % 3)⟩,
  ⟨433, 522, 523, .stg fun v => 1080 + 8 * ((v + 1) % 3)⟩, ⟨440, 529, 530, .stg fun v => 0 + 32768 * ((v + 1) % 3)⟩, ⟨441, 530, 552, .stg fun v => 1024 + 32768 * ((v + 1) % 3)⟩, ⟨445, 534, 536, .con 2097152⟩,
  ⟨446, 535, 537, .con 1⟩, ⟨447, 536, 537, .con 4398048608256⟩, ⟨448, 537, 541, .con 4398048608256⟩, ⟨454, 545, 547, .con 2097152⟩,
  ⟨455, 546, 548, .con 1⟩, ⟨456, 547, 548, .con 4398048608256⟩, ⟨457, 548, 552, .con 4398048608256⟩, ⟨460, 553, 555, .stg fun v => (v + 1) % 3 + 1⟩,
  ⟨461, 554, 555, .stg fun v => (v + 1) % 3 / 2⟩, ⟨321, 555, 641, .root⟩, ⟨466, 562, 563, .stg fun v => 0 + 8 * v⟩, ⟨467, 563, 566, .stg fun v => 1024 + 8 * v⟩,
  ⟨468, 564, 598, .stg fun v => 1056 + 8 * v⟩, ⟨470, 566, 567, .stg fun v => 1080 + 8 * v⟩, ⟨477, 573, 574, .stg fun v => 0 + 32768 * v⟩, ⟨478, 574, 598, .stg fun v => 1024 + 32768 * v⟩,
  ⟨484, 580, 582, .con 1835008⟩, ⟨485, 581, 583, .con 1⟩, ⟨486, 582, 583, .con 4398048346112⟩, ⟨487, 583, 587, .con 4398048346112⟩,
  ⟨493, 591, 593, .con 1835008⟩, ⟨494, 592, 594, .con 1⟩, ⟨495, 593, 594, .con 4398048346112⟩, ⟨496, 594, 598, .con 4398048346112⟩,
  ⟨499, 599, 601, .stg fun v => v + 1⟩, ⟨500, 600, 601, .stg fun v => v / 2⟩, ⟨501, 601, 639, .stg fun v => (v + 1) % 3⟩, ⟨504, 604, 605, .stg fun v => 0 + 8 * ((v + 1) % 3)⟩,
  ⟨505, 605, 608, .stg fun v => 1024 + 8 * ((v + 1) % 3)⟩, ⟨506, 606, 638, .stg fun v => 1056 + 8 * ((v + 1) % 3)⟩, ⟨508, 608, 609, .stg fun v => 1080 + 8 * ((v + 1) % 3)⟩, ⟨515, 615, 616, .stg fun v => 0 + 32768 * ((v + 1) % 3)⟩,
  ⟨516, 616, 638, .stg fun v => 1024 + 32768 * ((v + 1) % 3)⟩, ⟨520, 620, 622, .con 2097152⟩, ⟨521, 621, 623, .con 1⟩, ⟨522, 622, 623, .con 4398048608256⟩,
  ⟨523, 623, 627, .con 4398048608256⟩, ⟨529, 631, 633, .con 2097152⟩, ⟨530, 632, 634, .con 1⟩, ⟨531, 633, 634, .con 4398048608256⟩,
  ⟨532, 634, 638, .con 4398048608256⟩, ⟨535, 639, 641, .stg fun v => (v + 1) % 3 + 1⟩, ⟨536, 640, 641, .stg fun v => (v + 1) % 3 / 2⟩, ⟨321, 641, 734, .root⟩,
  ⟨539, 647, 649, .tid fun x => if ¬x % 32 = 0 then 1 else 0⟩, ⟨542, 651, 652, .con 16⟩, ⟨591, 708, 709, .con 1⟩, ⟨594, 713, 714, .stg fun v => 0 + 8 * v⟩,
  ⟨595, 714, 715, .stg fun v => 1024 + 8 * v⟩, ⟨596, 715, 716, .stg fun v => 1080 + 8 * v⟩, ⟨598, 717, 719, .stg fun v => v + 1⟩, ⟨599, 718, 719, .stg fun v => v / 2⟩,
  ⟨600, 719, 726, .stg fun v => (v + 1) % 3⟩, ⟨603, 722, 723, .stg fun v => 0 + 8 * ((v + 1) % 3)⟩, ⟨604, 723, 724, .stg fun v => 1024 + 8 * ((v + 1) % 3)⟩, ⟨605, 724, 725, .stg fun v => 1080 + 8 * ((v + 1) % 3)⟩,
  ⟨607, 726, 728, .stg fun v => (v + 1) % 3 + 1⟩, ⟨608, 727, 728, .stg fun v => (v + 1) % 3 / 2⟩, ⟨609, 728, 731, .stg fun v => (v + 2) % 3⟩, ⟨612, 731, 732, .stg fun v => 0 + 8 * ((v + 2) % 3)⟩,
  ⟨613, 732, 733, .stg fun v => 1024 + 8 * ((v + 2) % 3)⟩, ⟨614, 733, 734, .stg fun v => 1080 + 8 * ((v + 2) % 3)⟩, ⟨626, 746, 747, .con 512⟩, ⟨677, 804, 1374, .con 1032⟩,
  ⟨678, 805, 1374, .con 1128⟩, ⟨679, 806, 1374, .con 1144⟩, ⟨681, 808, 1374, .con 1112⟩, ⟨682, 809, 1374, .con 1176⟩,
  ⟨683, 810, 1374, .con 3368⟩, ⟨684, 811, 1374, .con 1048⟩, ⟨685, 812, 816, .con 0⟩, ⟨687, 814, 970, .root⟩,
  ⟨705, 833, 834, .stg fun v => 0 + 8 * v⟩, ⟨706, 834, 967, .stg fun v => 1024 + 8 * v⟩, ⟨707, 835, 836, .stg fun v => 1056 + 8 * v⟩, ⟨768, 968, 970, .stg fun v => v + 1⟩,
  ⟨769, 969, 970, .stg fun v => v / 2⟩, ⟨770, 970, 1208, .root⟩, ⟨777, 979, 980, .stg fun v => 0 + 8 * v⟩, ⟨778, 980, 1144, .stg fun v => 1024 + 8 * v⟩,
  ⟨779, 981, 982, .stg fun v => 1056 + 8 * v⟩, ⟨807, 1029, 1031, .stg fun v => v + 1⟩, ⟨808, 1030, 1031, .stg fun v => v / 2⟩, ⟨809, 1031, 1206, .stg fun v => (v + 1) % 3⟩,
  ⟨812, 1034, 1035, .stg fun v => 0 + 8 * ((v + 1) % 3)⟩, ⟨813, 1035, 1205, .stg fun v => 1024 + 8 * ((v + 1) % 3)⟩, ⟨814, 1036, 1037, .stg fun v => 1056 + 8 * ((v + 1) % 3)⟩, ⟨890, 1206, 1208, .stg fun v => (v + 1) % 3 + 1⟩,
  ⟨891, 1207, 1208, .stg fun v => (v + 1) % 3 / 2⟩, ⟨770, 1208, 1327, .root⟩, ⟨901, 1225, 1226, .stg fun v => 0 + 8 * v⟩, ⟨902, 1226, 1324, .stg fun v => 1024 + 8 * v⟩,
  ⟨903, 1227, 1228, .stg fun v => 1056 + 8 * v⟩, ⟨958, 1325, 1327, .stg fun v => v + 1⟩, ⟨959, 1326, 1327, .stg fun v => v / 2⟩, ⟨687, 1327, 1374, .root⟩,
  ⟨996, 1369, 1370, .con 1⟩, ⟨999, 1379, 1380, .tid fun x => if 7 < x / 32 then 1 else 0⟩, ⟨1003, 1386, 4420, .tid fun x => if 127 < x then 1 else 0⟩, ⟨1004, 1387, 1388, .tid fun _ => 0⟩,
  ⟨1005, 1388, 1389, .tid fun _ => 0⟩, ⟨1006, 1389, 1390, .tid fun x => x / 32⟩, ⟨1007, 1390, 1391, .tid fun x => x / 128 * 4⟩, ⟨1008, 1391, 1425, .tid fun x => x / 32 % 4⟩,
  ⟨1041, 1424, 1425, .tid fun x => if 127 < x then 4 else 0⟩, ⟨1042, 1425, 1426, .tid fun x => x / 32⟩, ⟨1043, 1426, 4420, .tid fun x => x / 32 + 3⟩, ⟨1044, 1427, 4420, .con 3368⟩,
  ⟨1046, 1429, 1432, .con 0⟩, ⟨1077, 1460, 1461, .tid fun x => if 127 < x then 1 else 0⟩, ⟨1078, 1461, 1462, .tid fun x => if 127 < x then 8 else 0⟩, ⟨1079, 1462, 2400, .tid fun x => if 127 < x then 1032 else 1024⟩,
  ⟨1080, 1463, 1464, .tid fun x => if 127 < x then 1224 else 1216⟩, ⟨1083, 1466, 1467, .tid fun x => if 127 < x then 1112 else 1104⟩, ⟨2242, 2418, 2419, .tid fun x => if 127 < x then 1 else 0⟩, ⟨2243, 2419, 2420, .tid fun x => if 127 < x then 1 else 0⟩,
  ⟨2244, 2420, 2421, .tid fun x => if 127 < x then 8 else 0⟩, ⟨2245, 2421, 2423, .tid fun x => if 127 < x then 1032 else 1024⟩, ⟨2249, 2425, 4369, .tid fun x => if 127 < x then 1 else 0⟩, ⟨2250, 2426, 2427, .tid fun x => if 127 < x then 1 else 0⟩,
  ⟨2251, 2427, 2428, .tid fun x => if 127 < x then 8 else 0⟩, ⟨2252, 2428, 2429, .tid fun x => if 127 < x then 1032 else 1024⟩, ⟨2253, 2429, 2430, .tid fun x => if 127 < x then 1224 else 1216⟩, ⟨2398, 2575, 3073, .tid fun x => if 127 < x then 128 else 0⟩,
  ⟨2399, 2576, 3072, .tid fun x => x⟩, ⟨2409, 2586, 2587, .tid fun x => if 127 < x then 1 else 0⟩, ⟨2410, 2587, 2588, .tid fun x => if 127 < x then 8 else 0⟩, ⟨2411, 2588, 3529, .tid fun x => if 127 < x then 1032 else 1024⟩,
  ⟨2412, 2589, 2590, .tid fun x => if 127 < x then 1112 else 1104⟩, ⟨3017, 3072, 3073, .tid fun x => x % 128⟩, ⟨3018, 3073, 3074, .tid fun x => x⟩, ⟨3019, 3074, 3075, .tid fun x => 4 * x⟩,
  ⟨3020, 3075, 3076, .tid fun x => 4 * x + 1024⟩, ⟨3575, 3547, 3548, .tid fun x => if 127 < x then 1 else 0⟩, ⟨3576, 3548, 3549, .tid fun x => if 127 < x then 1 else 0⟩, ⟨3577, 3549, 3550, .tid fun x => if 127 < x then 8 else 0⟩,
  ⟨3578, 3550, 3552, .tid fun x => if 127 < x then 1032 else 1024⟩, ⟨3581, 3553, 3554, .tid fun x => if 127 < x then 1 else 0⟩, ⟨3582, 3554, 3555, .tid fun x => if 127 < x then 1 else 0⟩, ⟨3583, 3555, 3556, .tid fun x => if 127 < x then 8 else 0⟩,
  ⟨3584, 3556, 3557, .tid fun x => if 127 < x then 1032 else 1024⟩, ⟨3585, 3557, 3558, .tid fun x => if 127 < x then 1224 else 1216⟩, ⟨3727, 3705, 3808, .tid fun x => if 127 < x then 128 else 0⟩, ⟨3728, 3706, 3807, .tid fun x => x⟩,
  ⟨3737, 3715, 3716, .tid fun x => if 127 < x then 1 else 0⟩, ⟨3738, 3716, 3717, .tid fun x => if 127 < x then 8 else 0⟩, ⟨3739, 3717, 4200, .tid fun x => if 127 < x then 1032 else 1024⟩, ⟨3740, 3718, 3719, .tid fun x => if 127 < x then 1112 else 1104⟩,
  ⟨3951, 3807, 3808, .tid fun x => x % 128⟩, ⟨3952, 3808, 3809, .tid fun x => x⟩, ⟨3953, 3809, 3810, .tid fun x => 4 * x⟩, ⟨3954, 3810, 3811, .tid fun x => 4 * x + 1024⟩,
  ⟨4445, 4218, 4219, .tid fun x => if 127 < x then 1 else 0⟩, ⟨4446, 4219, 4220, .tid fun x => if 127 < x then 1 else 0⟩, ⟨4447, 4220, 4221, .tid fun x => if 127 < x then 8 else 0⟩, ⟨4448, 4221, 4223, .tid fun x => if 127 < x then 1032 else 1024⟩,
  ⟨4451, 4224, 4225, .tid fun x => if 127 < x then 1 else 0⟩, ⟨4452, 4225, 4226, .tid fun x => if 127 < x then 1 else 0⟩, ⟨4453, 4226, 4227, .tid fun x => if 127 < x then 8 else 0⟩, ⟨4454, 4227, 4228, .tid fun x => if 127 < x then 1032 else 1024⟩,
  ⟨4455, 4228, 4229, .tid fun x => if 127 < x then 1224 else 1216⟩, ⟨4591, 4369, 4372, .tid fun x => if 127 < x then 128 else 0⟩, ⟨4592, 4370, 4371, .tid fun x => x⟩, ⟨4593, 4371, 4372, .tid fun x => x % 128⟩,
  ⟨4594, 4372, 4373, .tid fun x => x⟩, ⟨4595, 4373, 4374, .tid fun x => 4 * x⟩, ⟨4596, 4374, 4376, .tid fun x => 4 * x + 1024⟩, ⟨4632, 4417, 4418, .con 1⟩,
  ⟨4634, 4421, 4422, .tid fun x => if 127 < x then 1 else 0⟩, ⟨4635, 4422, 4423, .tid fun x => if 127 < x then 1 else 0⟩, ⟨4636, 4423, 4424, .tid fun x => if 127 < x then 8 else 0⟩, ⟨4637, 4424, 4425, .tid fun x => if 127 < x then 1032 else 1024⟩,
  ⟨4638, 4425, 4426, .tid fun x => if 127 < x then 1224 else 1216⟩, ⟨4640, 4428, 4429, .tid fun x => x / 128 * 4⟩, ⟨4641, 4429, 4430, .tid fun x => if ¬x / 128 = 2 then 1 else 0⟩, ⟨4646, 4437, 4518, .tid fun x => x⟩,
  ⟨4647, 4438, 4500, .tid fun x => x % 128⟩, ⟨4648, 4439, 4495, .tid fun x => x / 32 % 4⟩, ⟨4651, 4444, 5836, .con 1128⟩, ⟨4701, 4494, 5836, .tid fun x => x / 32 % 4 + 3⟩,
  ⟨4702, 4495, 5836, .tid fun x => x / 32 % 4 + 7⟩, ⟨4703, 4496, 5836, .con 1224⟩, ⟨4704, 4497, 4498, .tid fun x => 4 * x⟩, ⟨4705, 4498, 4499, .tid fun x => 4 * (x % 128)⟩,
  ⟨4706, 4499, 5836, .tid fun x => 4 * (x % 128) + 1024⟩, ⟨4707, 4500, 4505, .tid fun x => x / 32 % 4⟩, ⟨4710, 4503, 4504, .tid fun x => 128 * x⟩, ⟨4711, 4504, 4506, .tid fun x => 128 * (x % 32)⟩,
  ⟨4712, 4505, 4506, .tid fun x => x % 128 / 32 * 4096⟩, ⟨4713, 4506, 4507, .tid fun x => 128 * (x % 128) + 0⟩, ⟨4714, 4507, 4523, .tid fun x => 128 * (x % 128) + 1024⟩, ⟨4715, 4508, 4511, .tid fun x => 128 * (x % 128) + 4096⟩,
  ⟨4716, 4509, 4510, .tid fun x => 16 * (x % 128) + 512⟩, ⟨4717, 4510, 4511, .tid fun x => 16 * (x % 8)⟩, ⟨4718, 4511, 5836, .tid fun x => 128 * (x % 128) + 16 * (x % 8) + 4096⟩, ⟨4719, 4512, 4513, .tid fun x => x % 2⟩,
  ⟨4720, 4513, 4514, .tid fun x => x % 2⟩, ⟨4721, 4514, 4544, .tid fun x => if x % 2 = 0 then 16 else 4294967280⟩, ⟨4722, 4515, 4516, .tid fun x => x / 2 % 2 * 2⟩, ⟨4723, 4516, 4517, .tid fun x => 1 - x / 2 % 2⟩,
  ⟨4724, 4517, 4543, .tid fun x => if x / 2 % 2 = 0 then 32 else 4294967264⟩, ⟨4725, 4518, 4519, .tid fun x => x / 4 % 2 * 4⟩, ⟨4726, 4519, 4520, .tid fun x => 1 - x / 4 % 2⟩, ⟨4727, 4520, 4541, .tid fun x => if x / 4 % 2 = 0 then 64 else 4294967232⟩,
  ⟨4728, 4521, 5836, .con 1176⟩, ⟨4729, 4522, 5837, .con 1256⟩, ⟨4730, 4523, 4526, .tid fun x => 128 * (x % 128) + 36864⟩, ⟨4731, 4524, 4525, .tid fun x => 16 * (x % 128) + 4608⟩,
  ⟨4732, 4525, 4526, .tid fun x => 16 * (x % 8)⟩, ⟨4733, 4526, 5836, .tid fun x => 128 * (x % 128) + 16 * (x % 8) + 36864⟩, ⟨4734, 4527, 5836, .con 1240⟩, ⟨4736, 4529, 4530, .con 3368⟩,
  ⟨4737, 4530, 5836, .con 3368⟩, ⟨4738, 4531, 5836, .tid fun x => 128 * (x % 128) + 16 * (x % 8 ^^^ 1) + 4096⟩, ⟨4739, 4532, 5836, .tid fun x => 128 * (x % 128) + 16 * (x % 8 ^^^ 2) + 4096⟩, ⟨4740, 4533, 5836, .tid fun x => 128 * (x % 128) + 16 * (x % 8 ^^^ 3) + 4096⟩,
  ⟨4741, 4534, 5836, .tid fun x => 128 * (x % 128) + 16 * (x % 8 ^^^ 4) + 4096⟩, ⟨4742, 4535, 5836, .tid fun x => 128 * (x % 128) + 16 * (x % 8 ^^^ 5) + 4096⟩, ⟨4743, 4536, 5836, .tid fun x => 128 * (x % 128) + 16 * (x % 8 ^^^ 6) + 4096⟩, ⟨4744, 4537, 5836, .tid fun x => 128 * (x % 128) + 16 * (x % 8 ^^^ 7) + 4096⟩,
  ⟨4745, 4538, 5836, .tid fun x => 128 * (x % 128) + 16 * (x % 8 ^^^ 1) + 36864⟩, ⟨4746, 4539, 5836, .tid fun x => 128 * (x % 128) + 16 * (x % 8 ^^^ 2) + 36864⟩, ⟨4747, 4540, 5836, .tid fun x => 128 * (x % 128) + 16 * (x % 8 ^^^ 3) + 36864⟩, ⟨4748, 4541, 5836, .tid fun x => 128 * (x % 128) + 16 * (x % 8 ^^^ 4) + 36864⟩,
  ⟨4749, 4542, 5836, .tid fun x => 128 * (x % 128) + 16 * (x % 8 ^^^ 5) + 36864⟩, ⟨4750, 4543, 5836, .tid fun x => 128 * (x % 128) + 16 * (x % 8 ^^^ 6) + 36864⟩, ⟨4751, 4544, 5836, .tid fun x => 128 * (x % 128) + 16 * (x % 8 ^^^ 7) + 36864⟩, ⟨4752, 4545, 4547, .con 0⟩,
  ⟨6593, 5833, 5834, .con 1⟩]

/-- The lines that make a stage. -/
def restage : List Nat := [396, 554, 640, 813, 969, 1207, 1326]
/-- The lines that note an answer. -/
def noteLines : List Nat := [314, 331, 708, 1369, 4417, 5833]

/-- The warps that come to a line, `lo` to `hi - 1`; whether only lane 0 does; and whether no answer is noted yet: 0, answers may have been; 1, none is; 2 and 3, none is by warps below 12, by warps 8 to 11. -/
structure Zone where
  a : Nat
  lo : Nat
  hi : Nat
  lane : Bool
  none_ : Nat
def zone (p : Nat) : Zone := (bif Nat.blt p 652 then (bif Nat.blt p 322 then (bif Nat.blt p 234 then (bif Nat.blt p 186 then ⟨0, 0, 16, false, 1⟩ else ⟨186, 13, 14, false, 1⟩) else (bif Nat.blt p 318 then ⟨234, 13, 14, false, 0⟩ else ⟨318, 14, 16, false, 1⟩)) else (bif Nat.blt p 335 then (bif Nat.blt p 324 then ⟨322, 15, 16, false, 1⟩ else ⟨324, 15, 16, false, 0⟩) else (bif Nat.blt p 398 then ⟨335, 14, 15, false, 1⟩ else (bif Nat.blt p 649 then ⟨398, 14, 15, false, 0⟩ else ⟨649, 14, 15, true, 0⟩)))) else (bif Nat.blt p 1432 then (bif Nat.blt p 816 then (bif Nat.blt p 742 then ⟨652, 14, 15, false, 0⟩ else ⟨742, 12, 13, false, 1⟩) else (bif Nat.blt p 1378 then ⟨816, 12, 13, false, 0⟩ else (bif Nat.blt p 1380 then ⟨1378, 0, 16, false, 2⟩ else ⟨1380, 0, 8, false, 1⟩))) else (bif Nat.blt p 4430 then (bif Nat.blt p 4427 then ⟨1432, 0, 8, false, 0⟩ else ⟨4427, 0, 16, false, 3⟩) else (bif Nat.blt p 4547 then ⟨4430, 8, 12, false, 1⟩ else (bif Nat.blt p 5838 then ⟨4547, 8, 12, false, 0⟩ else ⟨5838, 0, 16, false, 0⟩)))))
/-- The part of the round at a line, between two bounds, after the line from which they hold. -/
def part_ (p : Nat) : Nat × Nat × Nat := (bif Nat.blt p 709 then (bif Nat.blt p 329 then (bif Nat.blt p 315 then (bif Nat.blt p 266 then (bif Nat.blt p 234 then (0, 0, 5) else (234, 0, 0)) else (bif Nat.blt p 283 then (266, 4, 4) else (283, 5, 5))) else (bif Nat.blt p 324 then (bif Nat.blt p 318 then (315, 0, 0) else (318, 0, 5)) else (bif Nat.blt p 325 then (324, 0, 0) else (325, 4, 4)))) else (bif Nat.blt p 648 then (bif Nat.blt p 335 then (bif Nat.blt p 332 then (329, 5, 5) else (332, 0, 0)) else (bif Nat.blt p 398 then (335, 0, 5) else (398, 0, 0))) else (bif Nat.blt p 656 then (bif Nat.blt p 652 then (648, 1, 1) else (652, 1, 2)) else (bif Nat.blt p 658 then (656, 1, 3) else (bif Nat.blt p 675 then (658, 4, 4) else (675, 5, 5)))))) else (bif Nat.blt p 4378 then (bif Nat.blt p 1347 then (bif Nat.blt p 816 then (bif Nat.blt p 712 then (709, 0, 0) else (712, 0, 5)) else (bif Nat.blt p 1330 then (816, 0, 0) else (1330, 4, 4))) else (bif Nat.blt p 1374 then (bif Nat.blt p 1370 then (1347, 5, 5) else (1370, 0, 0)) else (bif Nat.blt p 1432 then (1374, 0, 5) else (1432, 0, 0)))) else (bif Nat.blt p 4547 then (bif Nat.blt p 4418 then (bif Nat.blt p 4395 then (4378, 4, 4) else (4395, 5, 5)) else (bif Nat.blt p 4420 then (4418, 0, 0) else (4420, 0, 5))) else (bif Nat.blt p 5800 then (bif Nat.blt p 5783 then (4547, 0, 0) else (5783, 4, 4)) else (bif Nat.blt p 5834 then (5800, 5, 5) else (bif Nat.blt p 5836 then (5834, 0, 0) else (5836, 0, 5)))))))
/-- The registers that hold the parity of `n + j`, `n` answers being noted: `(r, j)`. -/
def parAt (p : Nat) : List (Nat × Nat) := (bif Nat.blt p 711 then (bif Nat.blt p 332 then (bif Nat.blt p 316 then (bif Nat.blt p 234 then [] else (bif Nat.blt p 315 then [(186, 0)] else [(186, 1)])) else (bif Nat.blt p 317 then [(186, 0)] else (bif Nat.blt p 324 then [] else [(251, 0)]))) else (bif Nat.blt p 398 then (bif Nat.blt p 333 then [(251, 1)] else (bif Nat.blt p 334 then [(251, 0)] else [])) else (bif Nat.blt p 709 then (bif Nat.blt p 657 then [(318, 0), (319, 1)] else [(318, 0), (319, 0)]) else (bif Nat.blt p 710 then [(319, 1), (318, 1)] else [(318, 0), (319, 1)])))) else (bif Nat.blt p 4418 then (bif Nat.blt p 1370 then (bif Nat.blt p 712 then [(319, 1)] else (bif Nat.blt p 816 then [] else [(685, 0)])) else (bif Nat.blt p 1374 then (bif Nat.blt p 1371 then [(685, 1)] else [(685, 0)]) else (bif Nat.blt p 1432 then [] else [(1046, 0)]))) else (bif Nat.blt p 4547 then (bif Nat.blt p 4419 then [(1046, 1)] else (bif Nat.blt p 4420 then [(1046, 0)] else [])) else (bif Nat.blt p 5835 then (bif Nat.blt p 5834 then [(4752, 0)] else [(4752, 1)]) else (bif Nat.blt p 5836 then [(4752, 0)] else [])))))
end Lachesis.FA4Causal
