import Kernels.GatedDelta.ScriptInverse

/-! # Where a line reaches within its stage

Every line of a thread's own that reaches a matrix names an entry by its
row and column. Its offset in the stage does not depend on the chunk. -/

namespace Lachesis.GatedDelta
open Front Flow

namespace Inverse

theorem swizzle {a : Nat} : a ^^^ ((a/8) &&& 112) = a/1024*1024 + ((a%1024) ^^^ ((a%1024/8) &&& 112)) := by
  have low {x : Nat} : ((x/8) &&& 112) < 128 := Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  have e : (a/8) &&& 112 = (a%1024/8) &&& 112 := by
    have : ∀ x : Nat, x &&& 112 = (x%128) &&& 112 := fun x => by
      apply Nat.eq_of_testBit_eq; intro j
      rw [Nat.testBit_and,Nat.testBit_and,show 128 = 2^7 from rfl,Nat.testBit_mod_two_pow]
      by_cases h : j < 7
      · simp [h]
      · rw [show Nat.testBit 112 j = false from Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 112 < 2^7) (Nat.pow_le_pow_right (by decide) (by omega)))]; simp
    rw [this (a/8),this (a%1024/8)]; congr 1; omega
  rw [e]
  have l := @low (a%1024)
  generalize (a%1024/8) &&& 112 = y at *
  have hd : (a ^^^ y)/1024 = a/1024 := by
    rw [show 1024 = 2^10 from rfl,Nat.xor_div_two_pow,Nat.div_eq_of_lt (show y < 2^10 by omega),Nat.xor_zero]
  have hm : (a ^^^ y)%1024 = (a%1024) ^^^ y := by
    rw [show 1024 = 2^10 from rfl,Nat.xor_mod_two_pow,Nat.mod_eq_of_lt (show y < 2^10 by omega)]
  rw [← hd,← hm]; omega

theorem cell_add {m i j : Nat} (h : m % 1024 = 0) : cell m i j = m + cell 0 i j := by
  have e : ∀ m, cell m i j = (m + 2*(64*i+j)) ^^^ (((m + 2*(64*i+j))/8) &&& 112) := fun _ => rfl
  rw [e m,e 0,swizzle,swizzle (a := 0 + _),show (m + 2*(64*i+j)) % 1024 = (0 + 2*(64*i+j)) % 1024 by omega]
  omega

/-- The row and the first column that thread `p` names at a line, `h` its half of the warps. -/
def spot (p pc : Nat) : Nat × Nat :=
  let w := p/32
  let q := p/16%2
  match pc with
  | 1095 | 1231 | 1624 | 1744 | 1766 | 1886 | 1941 | 2037 => (row p, col p)
  | 1100 | 1236 | 1626 | 1746 | 1768 | 1888 | 1942 | 2038 => (row p, col p + 8)
  | 1145 | 1281 | 1628 | 1748 | 1770 | 1890 | 1984 | 2080 => (row p, col p + 32)
  | 1150 | 1286 | 1630 | 1750 | 1772 | 1892 | 1985 | 2081 => (row p, col p + 40)
  | 1291 | 1413 => (p%64, 8*(p%64/8))
  | 1423 | 1454 => (16*w + 8 + p%8, 16*w + 8)
  | 1427 | 1446 | 1458 | 1475 => (16*w + 8 + p%8, 16*w)
  | 1441 | 1470 => (16*w + p%8, 16*w)
  | 1485 => (32*(w%2) + 16 + p%16, 32*(w%2) + 16 + 8*q)
  | 1489 | 1517 => (32*(w%2) + 16 + p%16, 32*(w%2) + 8*q)
  | 1493 => (32*(w%2) + p%16, 32*(w%2) + 8*q)
  | 1526 => (32 + 16*(w%2) + p%16, 32 + 8*q)
  | 1532 => (32 + 16*(w%2) + p%16, 48 + 8*q)
  | 1536 => (32 + p%16, 8*q)
  | 1541 => (32 + p%16, 16 + 8*q)
  | 1542 => (48 + p%16, 8*q)
  | 1543 => (48 + p%16, 16 + 8*q)
  | 1569 => (p%16, 8*q)
  | 1571 => (p%16, 16 + 8*q)
  | 1572 => (16 + p%16, 8*q)
  | 1573 => (16 + p%16, 16 + 8*q)
  | 1604 => (32 + 16*(w%2) + p%16, 8*q)
  | 1610 => (32 + 16*(w%2) + p%16, 16 + 8*q)
  | _ => (0,0)

/-- The offset within the stage. -/
def off (p pc : Nat) : Nat := let s := spot p pc; cell 0 s.1 s.2

end Inverse

/-- Where the stage of a use starts. -/
def Use.start (u : Use) (n : Nat) : Nat := u.zone.base + u.zone.size * ((n+u.j) % u.zone.depth)

/-! ## Layouts -/

/-- What a line moves: words one behind another, or a matrix's piece in the lane's order. -/
inductive Move
  | words (w z : Nat)
  | matrix (tr : Bool) (z : Nat)
  deriving DecidableEq

def Move.real : Move → Bool
  | .words w _ => w != 0
  | .matrix _ z => Nat.ble z 4

def Op.shape : Op → Move
  | .ld w _ rs | .st w _ rs => .words w rs.length
  | .ldm tr _ rs | .stm tr _ rs => .matrix tr rs.length
  | _ => .words 0 0

/-- A role's own lines: the offset that a thread names there, and what it moves. -/
structure Layout where
  off : Nat → Nat → Nat
  shape : Nat → Move

namespace Layout
variable (L : Layout) (p pc : Nat)

/-- The runs of bytes within the stage. -/
def spans : List (Nat × Nat) := match L.shape pc with
  | .words w z => (List.range z).map fun i => (L.off p pc + i*w, w)
  | .matrix tr z => (Own.rows (Fin.ofNat 32 p) tr z).map fun r => (L.off (32*(p/32) + r.1) pc + r.2, 2)

/-- The line reaches there: also what the warp's other lanes name is as the layout says. -/
structure At (p n pc : Nat) (u : Use) : Prop where
  addr : ∀ q < 32, Own.addr (32*(p/32) + q) n pc = u.start n + L.off (32*(p/32) + q) pc
  spans : Own.spans p n pc = (L.spans p pc).map fun s => (u.start n + s.1, s.2)

theorem at_ {u : Use} {n : Nat} {ok : Nat → Prop} (hp : ok p) (hw : ∀ q < 32, ok (32*(p/32) + q)) (h : ∀ p, ok p → Own.addr p n pc = u.start n + L.off p pc)
    (hs : ∃ o, Own.op p n pc = some o ∧ o.shape = L.shape pc ∧ o.shape.real = true) : L.At p n pc u where
  addr q hq := h _ (hw q hq)
  spans := by
    obtain ⟨o,ho,hs,no⟩ := hs
    have row {l : Fin 32} {tr : Bool} {z : Nat} {r : Nat × Nat} (hr : r ∈ Own.rows l tr z) (hz : z ≤ 4) : r.1 < 32 := by
      obtain ⟨m,hm,hr⟩ := List.mem_flatMap.mp hr
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hr
      rw [List.mem_range] at hm hj
      have := l.isLt
      cases tr <;> simp only [matrixCoord,Bool.false_eq_true,ite_true,ite_false] <;> omega
    unfold Own.spans Layout.spans
    rw [ho,← hs]
    have run {w o z : Nat} (ho : Own.addr p n pc = o) : (List.range z).map (fun i => (Own.addr p n pc + i*w,w)) = ((List.range z).map fun i => (L.off p pc + i*w,w)).map fun s => (u.start n + s.1,s.2) := by
      rw [List.map_map]; exact List.map_congr_left fun i _ => by simp only [Function.comp,h p hp,Nat.add_assoc]
    have mat {tr : Bool} {z : Nat} (hz : z ≤ 4) : (Own.rows (Fin.ofNat 32 p) tr z).map (fun r => (Own.addr (32*(p/32) + r.1) n pc + r.2,2)) =
        ((Own.rows (Fin.ofNat 32 p) tr z).map fun r => (L.off (32*(p/32) + r.1) pc + r.2,2)).map fun s => (u.start n + s.1,s.2) := by
      rw [List.map_map]; exact List.map_congr_left fun r hr => by simp only [Function.comp,h _ (hw _ (row hr hz)),Nat.add_assoc]
    cases o <;> first | exact (Bool.false_ne_true no).elim | exact run rfl | exact mat (Nat.le_of_ble_eq_true no)

end Layout

namespace Layout
variable {L : Layout} {p n pc : Nat} {u : Use}

/-- The whole of a stage lies in shared memory. -/
theorem _root_.Lachesis.GatedDelta.Use.start_fit {u : Use} (h : u.zone.tensor = false) : u.start n % 16 = 0 ∧ u.start n + u.zone.size ≤ smBytes := by
  have m := Nat.mod_lt (n+u.j) (show 0 < u.zone.depth by cases u.zone <;> decide)
  have : 226048 ≤ smBytes := by decide
  unfold Use.start
  revert m h
  generalize (n+u.j) % u.zone.depth = z
  cases u.zone <;> simp only [Zone.tensor,Zone.base,Zone.size,Zone.depth,Zone.place] <;> intro h m <;> first | exact absurd h (by decide) | omega

theorem At.clear (h : L.At p n pc u) (c : ((L.spans p pc).tails.all fun | [] => true | a :: l => l.all fun b => Nat.ble (a.1+a.2) b.1 || Nat.ble (b.1+b.2) a.1) = true) : Own.Clear p n pc := by
  unfold Own.Clear
  rw [h.spans,List.pairwise_map]
  revert c
  generalize L.spans p pc = l
  induction l with
  | nil => intro _; exact .nil
  | cons a l ih =>
    intro c
    rw [List.tails,List.all_cons,Bool.and_eq_true] at c
    refine .cons (fun b hb => ?_) (ih c.2)
    have := List.all_eq_true.mp c.1 b hb
    simp only [Bool.or_eq_true,Nat.ble_eq] at this
    omega
end Layout

end Lachesis.GatedDelta
