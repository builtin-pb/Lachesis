import Kernels.MegaMoeEightGpus.GValid
import Kernels.MegaMoeEightGpus.GWho

/-! # Table: where the lines that load or wait read global memory

For each such line, whether in the rank's own buffer (1) or in some rank's (4), and between which offsets; 623 by hand; 5857's word is said closer in `UseR`. -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

/-- (line, whose buffer, from, to). -/
def useL : List (Nat × Nat × Nat × Nat) := [(306, 1, 293183232, 293281724), (453, 1, 293183232, 293281728), (491, 1, 33536, 33792), (512, 1, 33792, 33920), (588, 1, 17152, 20224), (658, 1, 4231936, 4234496), (687, 4, 294012672, 294061824), (705, 4, 289312512, 289771168), (716, 4, 289312640, 289771264), (981, 1, 17152, 20224), (1050, 1, 0, 4), (1056, 1, 16, 20), (1082, 1, 20, 28), (1342, 1, 37632, 39872), (1348, 1, 21009152, 21011392), (1387, 1, 8426240, 8430720), (2721, 1, 33536, 33792), (2743, 1, 33792, 33920), (3089, 1, 28, 32), (3092, 1, 32, 36), (3487, 1, 16814848, 16817088), (3511, 1, 1492753152, 1493182976), (4063, 1, 1492753280, 1493183104), (4611, 1, 1492753408, 1493183232), (5227, 1, 155357952, 156647128), (5228, 1, 155357956, 156647132), (5229, 1, 155357960, 156647136), (5241, 1, 155358048, 156647224), (5242, 1, 155358052, 156647228), (5243, 1, 155358056, 156647232), (5255, 1, 155358144, 156647320), (5256, 1, 155358148, 156647324), (5257, 1, 155358152, 156647328), (5269, 1, 155358240, 156647416), (5270, 1, 155358244, 156647420), (5271, 1, 155358248, 156647424), (5408, 1, 155358336, 156647512), (5409, 1, 155358340, 156647516), (5410, 1, 155358344, 156647520), (5422, 1, 155358432, 156647608), (5423, 1, 155358436, 156647612), (5424, 1, 155358440, 156647616), (5436, 1, 155358528, 156647704), (5437, 1, 155358532, 156647708), (5438, 1, 155358536, 156647712), (5450, 1, 155358624, 156647800), (5451, 1, 155358628, 156647804), (5452, 1, 155358632, 156647808), (5590, 1, 155358720, 156647896), (5591, 1, 155358724, 156647900), (5592, 1, 155358728, 156647904), (5604, 1, 155358816, 156647992), (5605, 1, 155358820, 156647996), (5606, 1, 155358824, 156648000), (5618, 1, 155358912, 156648088), (5619, 1, 155358916, 156648092), (5620, 1, 155358920, 156648096), (5632, 1, 155359008, 156648184), (5633, 1, 155359012, 156648188), (5634, 1, 155359016, 156648192), (5784, 1, 4, 8), (5842, 1, 293183232, 293281532), (5857, 1, 128, 715828016)]
/-- Every load and every poll of global memory is there, or line 623's. -/
def reader : Instr Nat → Bool | .ld _ sp .. | .spin _ sp .. => glob sp | _ => false
theorem use_all : ((List.range len).all fun p => !reader (line p).2 || Nat.beq p 623 || useL.any fun x => Nat.beq x.1 p) = true := by decide +kernel
def useOk (x : Nat × Nat × Nat × Nat) : Bool := Nat.ble 118 x.1 && Nat.blt x.1 6503 && (Nat.beq x.2.1 1 || Nat.beq x.2.1 4) && (gtaps (line x.1).2).all fun y => Nat.ble y.2 x.2.2.2 && (rd (bankAt x.1) y.1).any fun t => (rngAt (knownAt facts (ranges ++ owed) x.1) x.1 [] t).any fun r => r.le ⟨x.2.1, x.2.2.1, x.2.2.2 - y.2, 1, 0⟩
theorem use_ok1 : (useL.take 30).all useOk = true := by decide +kernel
theorem use_ok2 : (useL.drop 30).all useOk = true := by decide +kernel
theorem use_ok : useL.all useOk = true := by
  rw [← List.take_append_drop 30 useL, List.all_append, use_ok1, use_ok2]; rfl
/-- **Which offsets those are**: words, tokens, experts, weights and scales, as `Rooms` lists them. -/
def okAt (b lo hi : Nat) : Bool :=
  let sh := Nat.ble 20 lo && Nat.ble hi 28 || Nat.ble 128 lo && Nat.ble hi 192 || Nat.ble 17152 lo && Nat.ble hi 20224 || Nat.ble 33536 lo && Nat.ble hi 33920 || Nat.ble 21140224 lo && Nat.ble hi 47682304 || Nat.ble At.token lo && Nat.ble hi At.sharedInner || Nat.ble 1965103872 lo && Nat.ble hi At.size
  sh || Nat.beq b 1 && (Nat.ble hi 20 || Nat.ble 28 lo && Nat.ble hi 60 || Nat.ble 768 lo && Nat.ble hi 3840 || Nat.ble 37632 lo && Nat.ble hi 40192 || Nat.ble 4231936 lo && Nat.ble hi 4234496 || Nat.ble 8426240 lo && Nat.ble hi 8431360 || Nat.ble 16814848 lo && Nat.ble hi 16817408 || Nat.ble 21009152 lo && Nat.ble hi 21013472 || Nat.ble 155357952 lo && Nat.ble hi 165449472 || Nat.ble 325393152 lo && Nat.ble hi At.size)
end Lachesis.MegaMoeEightGpus
