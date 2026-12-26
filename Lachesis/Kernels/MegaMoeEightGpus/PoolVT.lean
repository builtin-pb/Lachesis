import Kernels.MegaMoeEightGpus.Loops

/-! # Which lines touch the tiles' words, the ring and the table of origins, and where: the tables -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec Iv

set_option maxRecDepth 100000

/-- Where the lines that touch them do so, by their numbers' ranges: from where to where. -/
def askT : List (Nat × Nat × Nat) := [(658, 4231936, 4234496), (709, 1272552192, 1492753152), (721, 1272552192, 1492753152 + 31457280 * 4), (743, 1492753152, 1493244672), (746, 155357952, 165449472), (747, 155357952, 165449472), (748, 155357952, 165449472), (776, 37632, 40192),
  (1342, 37632, 40192), (1348, 21009152, 21013472), (1387, 8426240, 8431360), (3487, 16814848, 16817408), (3511, 1492753152, 1493244672), (4063, 1492753152, 1493244672), (4611, 1492753152, 1493244672), (5176, 21009152, 21013472), (5183, 8426240, 8431360), (5186, 4231936, 4234496), (5205, 16814848, 16817408),
  (5227, 155357952, 165449472), (5228, 155357952, 165449472), (5229, 155357952, 165449472), (5241, 155357952, 165449472), (5242, 155357952, 165449472), (5243, 155357952, 165449472), (5255, 155357952, 165449472), (5256, 155357952, 165449472), (5257, 155357952, 165449472), (5269, 155357952, 165449472), (5270, 155357952, 165449472), (5271, 155357952, 165449472),
  (5408, 155357952, 165449472), (5409, 155357952, 165449472), (5410, 155357952, 165449472), (5422, 155357952, 165449472), (5423, 155357952, 165449472), (5424, 155357952, 165449472), (5436, 155357952, 165449472), (5437, 155357952, 165449472), (5438, 155357952, 165449472), (5450, 155357952, 165449472), (5451, 155357952, 165449472), (5452, 155357952, 165449472),
  (5590, 155357952, 165449472), (5591, 155357952, 165449472), (5592, 155357952, 165449472), (5604, 155357952, 165449472), (5605, 155357952, 165449472), (5606, 155357952, 165449472), (5618, 155357952, 165449472), (5619, 155357952, 165449472), (5620, 155357952, 165449472), (5632, 155357952, 165449472), (5633, 155357952, 165449472), (5634, 155357952, 165449472)]
/-- And the clearings. -/
def wipeT : List (Nat × Nat × Nat) := (821, 21009152, 21013472) :: clears.map fun (p, _, _, o, two) => (p, o, o + 640 * (bif two then 8 else 4))
/-- Lines shown otherwise to touch none of them. -/
def elsewhere : List Nat := [623, 1005, 1019, 1023, 1027, 1031, 4055, 4589, 5141, 5857, 6376, 6383, 6390, 6398, 6406, 6414, 6422, 6430, 6438, 6446, 6454, 6462, 6470, 6478]

/-- The range of an operand of the line. -/
def goes (p : Nat) (a : Src Nat) (P : Iv → Bool) : Bool := (rd (bankAt p) a).any fun t => (rngAt (knownAt facts (ranges ++ owed) p) p [] t).any P
/-- The operand of the line at none of the bytes in question. -/
def offOk (p : Nat) : Bool := (gtaps (line p).2).isEmpty || Nat.ble 118 p && (dead p || (gtaps (line p).2).all fun x => Nat.ble x.2 16 && goes p x.1 fun r => (Nat.beq r.b 1 || Nat.beq r.b 4) &&
  (r.le ⟨r.b, 0, 37632 - x.2, 1, 0⟩ || r.le ⟨r.b, 21140224, 155357952 - x.2, 1, 0⟩ || r.le ⟨r.b, 165449472, 391748352 - x.2, 1, 0⟩ || r.le ⟨r.b, 1493244672, At.size - x.2, 1, 0⟩))
theorem ask_ok : (askT.all fun (p, lo, hi) => Nat.ble 118 p && Nat.blt p 6503 && (gtaps (line p).2).all fun x => Nat.ble x.2 8 && Nat.blt 0 x.2 && Nat.beq (128 % x.2) 0 && goes p x.1 fun r => r.le ⟨1, lo, hi - x.2, x.2, 0⟩) = true := by decide +kernel
def offAll (a n : Nat) : Bool := (List.range' a n).all fun p => offOk p || (askT ++ wipeT).any (fun x => Nat.beq x.1 p) || elsewhere.any (Nat.beq p)
theorem offs1 : offAll 0 1500 = true := by decide +kernel
theorem offs2 : offAll 1500 2500 = true := by decide +kernel
theorem offs3 : offAll 4000 1300 = true := by decide +kernel
theorem offs4 : offAll 5300 1203 = true := by decide +kernel
theorem offs_ok {p : Nat} (hp : p < 6503) : offOk p = true ∨ (∃ x ∈ askT ++ wipeT, x.1 = p) ∨ p ∈ elsewhere := by
  have key : ∀ {a n : Nat}, offAll a n = true → a ≤ p → p < a + n → offOk p = true ∨ (∃ x ∈ askT ++ wipeT, x.1 = p) ∨ p ∈ elsewhere := fun h h1 h2 => by
    have := List.all_eq_true.1 h p (List.mem_range'_1.2 ⟨h1, h2⟩)
    simp only [Bool.or_eq_true, List.any_eq_true, Nat.beq_eq] at this
    rcases this with (h | h) | ⟨x, h, rfl⟩
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr h)
  rcases Nat.lt_or_ge p 1500 with h | h
  · exact key offs1 (Nat.zero_le _) (by omega)
  rcases Nat.lt_or_ge p 4000 with h' | h'
  · exact key offs2 h (by omega)
  rcases Nat.lt_or_ge p 5300 with h'' | h''
  · exact key offs3 h' (by omega)
  · exact key offs4 h'' (by omega)
end Lachesis.MegaMoeEightGpus
