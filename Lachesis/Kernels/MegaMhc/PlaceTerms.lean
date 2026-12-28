import Kernels.MegaMhc.Hits
import Kernels.MegaMhc.ActsCopy
import Kernels.MegaMhc.ActsMma

/-! # What the lines of the legs touch, as their terms say it

`Item.place` reads off an item, that is its line and the terms of its operands, which places the step touches: bytes of the shared array (`Place.sm`), a buffer (`gl`), a box copied to or from shared memory (`fill`, `save`), the cells of a product, a store or a load of Tensor Memory, or none of them (`quiet`). All items of all legs have a place (`placed`), and `Place.Hits` says what it is in numbers. -/

namespace Lachesis.MegaMhc
open Front Flow

/-! ## Offsets by lane and warp -/

/-- How an offset in the shared array goes with the lane and the warp. A warp of Post, and one that drains, has the sixteen rows from `16 * (warp % 4)` of its tile, a lane of Post the row `lane / 4` of them. -/
inductive Rel
  | none
  /-- Four bytes of the lane's row of a box of 64 positions: turn `a` of eight. -/
  | row (a : Nat)
  /-- The row's four coefficients. -/
  | coef
  /-- The row's four coefficients of the combination for one of the four inputs, that goes with `j`. -/
  | comb (j : Nat)
  /-- The row's sum. -/
  | sum
  /-- The sum of the row that is the lane of the warp's sixteen. -/
  | drain
  /-- The sum of the row that is the lane. -/
  | lane

abbrev t32 (o : Nat → AluOp) (x y : Term) : Term := .binary (o 32) x y
/-- The lane's row in its tile. -/
def rankT : Term := t32 .add (t32 .and (t32 .shl (.var 3) (.lit 4)) (.lit 48)) (t32 (.shr · false) (.var 1) (.lit 2))
def Rel.term (c : Nat) : Rel → Term
  | .none => .lit c
  | .row a => t32 .add (.lit c) (t32 .shl (t32 .or (t32 .or (t32 .shl rankT (.lit 5)) (t32 .and (.var 1) (.lit 3))) (let x := t32 .and (.var 1) (.lit 28); if a = 0 then x else t32 .xor x (.lit (4 * a)))) (.lit 2))
  | .coef => t32 .add (.lit c) (t32 .shl rankT (.lit 4))
  | .comb j => t32 .add (t32 .add (.lit c) (t32 .shl rankT (.lit 6))) (let x := t32 .and (t32 .shl rankT (.lit 3)) (.lit 48); if j = 0 then x else t32 .xor x (.lit (16 * j)))
  | .sum => t32 .add (.lit c) (t32 .shl rankT (.lit 2))
  | .drain => t32 .add (.lit c) (t32 .shl (t32 .add (t32 .shl (t32 .and (.var 3) (.lit 3)) (.lit 4)) (.var 1)) (.lit 2))
  | .lane => t32 .add (.lit c) (t32 .shl (.var 1) (.lit 2))
/-- The lane's row in its tile. -/
abbrev laneRow (w l : Nat) : Nat := 16 * (w % 4) + l / 4
def Rel.at (w l : Nat) : Rel → Nat
  | .none => 0
  | .row a => 128 * laneRow w l + 16 * (l / 4 ^^^ a) + 4 * (l % 4)
  | .coef => 16 * laneRow w l
  | .comb j => 64 * laneRow w l + 16 * (l / 8 ^^^ j)
  | .sum => 4 * laneRow w l
  | .drain => 4 * (16 * (w % 4) + l)
  | .lane => 4 * l
def rels : List Rel := [.row 0, .row 1, .row 2, .row 3, .row 4, .row 5, .row 6, .row 7, .comb 0, .comb 1, .comb 2, .comb 3, .coef, .sum, .drain, .lane]

/-- How far these offsets go, and how many bytes from one are the thread's. -/
def Rel.size : Rel → Nat × Nat
  | .none => (8, 8)
  | .row _ => (8192, 4)
  | .coef => (1024, 16)
  | .comb _ => (4096, 16)
  | .sum => (256, 4)
  | .drain => (320, 4)
  | .lane => (128, 4)

/-- The first number of a sum. -/
def lead : Term → Nat
  | .lit c => c
  | .binary _ x _ => lead x
  | _ => 0
/-- A term is the address of byte `o` of the shared array and what goes with the thread. -/
def shAt : Term → Option (Nat × Rel)
  | .lit c => if 1024 ≤ c then some (c - 1024, .none) else none
  | .disp x 32 (.ofNat k) => let c := lead x
    if 1024 ≤ c then (rels.find? fun r => decide (r.term c = x)).map fun r => (c + k - 1024, r) else none
  | _ => none

/-! ## Boxes -/

/-- Where a copy's box is: at hidden block `k` of a split and its tile's rows; among the weights, a half block; the coefficients of the first tile of a block, or of the split's after this. -/
inductive Box
  | big (k : Nat) (three : Bool)
  | wt (k half : Nat)
  | first
  | next
def hidT (c : Nat) : Term := t32 .add (.lit c) (t32 .shl (.var 14) (.lit 8))
def tileT (x : Term) (m s : Nat) : Term := t32 .and (t32 .shl (.binary (.mulHi 32 false) x (.lit m)) (.lit s)) (.lit 4294967232)
def Box.terms : Box → List Term
  | .big k three => hidT (64 * k) :: t32 .shl (.var 13) (.lit 6) :: if three then [.lit 0] else []
  | .wt k half => [if half = 0 then hidT (64 * k) else t32 .add (hidT (64 * k)) (.lit 32), .lit 0, .lit 0]
  | .first => [.lit 0, tileT (.var 2) 1717986919 3]
  | .next => [.lit 0, tileT (t32 .add (.var 9) (.lit 148)) 3435973837 2]
/-- Its coordinates in the block `c` at split `d`. -/
def Box.coords (c d : Nat) : Box → List Nat
  | .big k three => (64 * k + 256 * (d % 20)) :: 64 * (d / 20) :: if three then [0] else []
  | .wt k half => [64 * k + 32 * half + 256 * (d % 20), 0, 0]
  | .first => [0, 64 * (c / 20)]
  | .next => [0, 64 * ((d + 148) / 20)]
def boxes (b : Buf) : List Box := match b with
  | .residual | .newResidual => (List.range 4).map (.big · true)
  | .x | .y => (List.range 4).map (.big · false)
  | .fn => (List.range 4).flatMap fun k => [.wt k 0, .wt k 1]
  | _ => [.first, .next]

/-! ## Places -/

inductive Place
  /-- No byte that is not a parameter's, and no cell. -/
  | quiet
  | sm (wr : Bool) (n o : Nat) (r : Rel)
  | gl (wr : Bool) (n : Nat) (a : Term)
  /-- The load of the lane's scale. -/
  | scale
  | fill (b : Buf) (o q : Nat) (x : Box)
  | save (b : Buf) (o : Nat) (x : Box)
  /-- The product of the eight columns `r` of A by the weights from byte `x` of the box of Fn at `o`, to the slot `q` of D, that it adds to or not. -/
  | mma (q r o x : Nat) (acc : Bool)
  /-- A store of sixteen words, that is 32 columns of sixteen rows from four lanes each, at the `m`-th 32 columns. -/
  | tcSt (m : Nat)
  /-- A load of the slot `q` of D: its first sixteen columns or its last eight. -/
  | tcLd (q : Nat) (more : Bool)
  | alloc
  | dealloc

/-- The columns of A and of D, and the rows of a warp. -/
def colA (r : Nat) : Term := if r = 0 then .var 4 else t32 .add (.var 4) (.lit (8 * r))
def slotT (x : Term) (q : Nat) : Term := .ternary (.madLo 32) (.lit q) (.lit 24) x
def colD (q : Nat) : Term := slotT (t32 .add (.var 4) (.lit 128)) q
def colS (m : Nat) : Term := let x := t32 .add (.var 4) (t32 .and (t32 .shl (.var 3) (.lit 21)) (.lit 6291456)); if m = 0 then x else t32 .add x (.lit (32 * m))
def colL (q : Nat) (more : Bool) : Term := t32 .add (slotT (t32 .add (t32 .shl (t32 .and (.var 3) (.lit 3)) (.lit 21)) (.var 4)) q) (.lit (if more then 144 else 128))

def scaleT : Term := .disp (.binary (.add 64) (.var 200) (.binary (.shl 64) (.ternary .selp (.lit 0) (.ternary .selp (.lit 2) (.lit 1) (.binary (.setp .gt 32 false) (.var 1) (.lit 7))) (.binary (.setp .lt 32 false) (.var 1) (.lit 4))) (.lit 2))) 64 0
noncomputable def tileOf (a : Nat) : Option (Nat × Buf) := let i := (a - paramGeneric) / slotSize - 1
  if a = paramGeneric + (i + 1) * slotSize then (tiled[i]?).map (i, ·) else none
noncomputable def place (i : Instr Nat) (as : List Term) : Option Place :=
  if still i then some .quiet else
  match simple i with
  | some (.sp .param, _) => some .quiet
  | some (.sp .shared, n) | some (.cluster, n) => (shAt (as.headD (.lit 0))).bind fun (o, r) => if n ≤ r.size.2 ∧ o + r.size.1 ≤ smBytes then some (.sm (stores i) n o r) else none
  | some (.generic, 4) => if as = [scaleT] ∧ stores i = false then some .scale else none
  | some (.sp .global, n) => some (.gl (stores i) n (as.headD (.lit 0)))
  | some _ => none
  | none => match i, as with
    | .cpBulk .cluster (.sp .global) _ _ (.tile [_]) (some _) none false, .lit d :: .lit a :: cs =>
      (tileOf a).bind fun (_, b) => let q := lead (cs.getLastD (.lit 0))
        if 1024 ≤ d ∧ 1024 ≤ q ∧ d - 1024 + b.box ≤ smBytes ∧ (d - 1024) % 128 = 0 ∧ q - 1024 + 8 ≤ smBytes ∧ (q - 1024) % 8 = 0 then
          ((boxes b).find? fun x => decide (x.terms ++ [.lit q] = cs)).map (.fill b (d - 1024) (q - 1024)) else none
    | .cpBulk (.sp .global) (.sp .shared) _ _ (.tile [_]) none none false, .lit a :: .lit d :: cs =>
      (tileOf a).bind fun (_, b) => if 1024 ≤ d ∧ d - 1024 + b.box ≤ smBytes ∧ (d - 1024) % 128 = 0 then ((boxes b).find? fun x => decide (x.terms = cs)).map (.save b (d - 1024)) else none
    | .mma .tf32 _ 0 _ (some 0) _ _ _ none _, [d, a, .lit y, .lit 67504400, .lit en, .lit 0, .lit 0, .lit 0, .lit 0] =>
      let y := 16 * (y - 4611756662049472512) - 1024 - 163840
      let o := 163840 + y / 12288 * 12288
      let x := y % 12288
      if decide (as[2]? = some (.lit (4611756662049472512 + (1024 + o + x) / 16))) && decide (x % 32 = 0 ∧ x / 32 % 4 * 32 + x / 3072 * 3072 = x ∧ o ≤ 200704) then
        ((List.range 2).find? fun q => decide (colD q = d)).bind fun q => ((List.range 16).find? fun r => decide (colA r = a)).map fun r => .mma q r o x (en != 0) else none
    | .tcSt .s16x256b false _ 0 0 xs, a :: _ => if xs.length = 16 then ((List.range 4).find? fun m => decide (colS m = a)).map .tcSt else none
    | .tcLd .s16x256b false ds _ 0 0, [a] => if (ds.length = 8 ∨ ds.length = 4) ∧ ds.Nodup then ((List.range 2).find? fun q => decide (colL q (ds.length == 4) = a)).map (.tcLd · (ds.length == 4)) else none
    | .alloc _ _, [.lit 227608, .lit 256] => some .alloc
    | .dealloc _ _, [.var 4, .lit 256] => some .dealloc
    | _, _ => none
noncomputable def Item.place (it : Item) : Option Place := if it.on.isSome then none else MegaMhc.place (lines it.pc).2 it.args

set_option maxRecDepth 100000 in
theorem item_place : (Tag.all.all fun t => t.log.items.all fun it => it.place.isSome) = true := by decide +kernel

/-! ## The numbers of the terms -/

section
variable {ρ : Valuation} {w l : Nat}

theorem add_eval (x y : Term) : (t32 .add x y).eval ρ = (x.eval ρ + y.eval ρ) % 2 ^ 32 := rfl
private abbrev two' (w l : Nat) : Valuation := fun | 1 => l | 3 => w | _ => 0
set_option maxRecDepth 100000 in
private theorem rel_zero_all : ((List.range 24).all fun w => (List.range 32).all fun l => (Rel.none :: rels).all fun r => Nat.beq ((r.term 0).eval (two' w l)) (r.at w l) && Nat.ble (r.at w l + r.size.2) r.size.1) = true := by decide +kernel
private theorem rel_zero {w l : Nat} (hw : w < 24) (hl : l < 32) {r : Rel} (hr : r ∈ Rel.none :: rels) : (r.term 0).eval (two' w l) = r.at w l ∧ r.at w l + r.size.2 ≤ r.size.1 := by
  have h := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 rel_zero_all w (List.mem_range.2 hw)) l (List.mem_range.2 hl)) r hr
  rw [Bool.and_eq_true] at h
  exact ⟨Nat.eq_of_beq_eq_true h.1, Nat.le_of_ble_eq_true h.2⟩
private theorem rel_local {r : Rel} (hr : r ∈ Rel.none :: rels) : (r.term 0).eval ρ = (r.term 0).eval (two' (ρ 3) (ρ 1)) := by
  simp only [rels, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
theorem Rel.size_le (r : Rel) : 8 ≤ r.size.1 ∧ r.size.1 ≤ 8192 := by cases r <;> simp [Rel.size]
theorem Rel.eval {r : Rel} (hr : r ∈ Rel.none :: rels) (h1 : ρ 1 = l) (h3 : ρ 3 = w) (hl : l < 32) (hw : w < 24) {c : Nat} (hc : c < 2 ^ 20) : (r.term c).eval ρ = c + r.at w l ∧ r.at w l + r.size.2 ≤ r.size.1 := by
  subst h1 h3
  obtain ⟨h, h'⟩ := rel_zero hw hl hr
  rw [← rel_local hr] at h
  refine ⟨?_, h'⟩
  have hs := r.size_le.2
  have : (r.term 0).eval ρ < 2 ^ 20 := by omega
  cases r <;> simp only [Rel.term, add_eval, show ∀ n, (Term.lit n).eval ρ = n from fun _ => rfl] at h this ⊢ <;> omega

theorem shAt_eval {a : Term} {o : Nat} {r : Rel} (h : shAt a = some (o, r)) (h1 : ρ 1 = l) (h3 : ρ 3 = w) (hl : l < 32) (hw : w < 24) (hs : o + r.size.1 ≤ smBytes) : a.eval ρ = 1024 + (o + r.at w l) ∧ r.at w l + r.size.2 ≤ r.size.1 := by
  simp only [smBytes] at hs
  unfold shAt at h
  split at h
  · next c =>
    split at h
    · next hc =>
      obtain ⟨rfl, rfl⟩ : c - 1024 = o ∧ Rel.none = r := by simpa only [Option.some.injEq, Prod.mk.injEq] using h
      rw [show (Term.lit c).eval ρ = c from rfl]
      exact ⟨by simp only [Rel.at]; omega, Nat.le_refl _⟩
    · cases h
  · next x k =>
    dsimp only at h
    split at h
    · next hc =>
      obtain ⟨r', hr, h'⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨rfl, rfl⟩ : lead x + k - 1024 = o ∧ r' = r := by simpa only [Prod.mk.injEq] using h'
      have hm := List.mem_of_find?_eq_some hr
      have hx := of_decide_eq_true (by simpa using List.find?_some hr : decide (r'.term (lead x) = x) = true)
      obtain ⟨e, e'⟩ := Rel.eval (List.mem_cons_of_mem _ hm) h1 h3 hl hw (c := lead x) (by omega)
      refine ⟨?_, e'⟩
      rw [hx] at e
      change ofInt 32 ((x.eval ρ : Int) + (k : Int)) = _
      rw [e, ← Nat.cast_add, ofInt_natCast]
      clear hx
      omega
    · cases h
  · cases h

theorem and_high {u : Nat} (h : u < 2 ^ 32) : u &&& 4294967232 = 64 * (u / 64) := by
  have h1 : (u &&& 4294967232) / 2 ^ 6 = u / 2 ^ 6 &&& 4294967232 / 2 ^ 6 := Nat.and_div_two_pow
  have h2 : (u &&& 4294967232) % 2 ^ 6 = u % 2 ^ 6 &&& 4294967232 % 2 ^ 6 := Nat.and_mod_two_pow
  rw [show 4294967232 / 2 ^ 6 = 2 ^ 26 - 1 from by norm_num, Nat.and_two_pow_sub_one_eq_mod] at h1
  rw [show 4294967232 % 2 ^ 6 = 0 from by norm_num, Nat.and_zero] at h2
  omega
theorem tileT_eval {x : Term} {m s P : Nat} (hP : 2 ^ Nat.min (s % 2 ^ 32) 32 = P) (hx : x.eval ρ < 2 ^ 32) (hm : m < 2 ^ 32) : (tileT x m s).eval ρ = 64 * (x.eval ρ * m / 2 ^ 32 * P % 2 ^ 32 / 64) := by
  change AluOp.apply (.and 32) [AluOp.apply (.shl 32) [AluOp.apply (.mulHi 32 false) [x.eval ρ, m], s], 4294967232] = _
  have h1 : AluOp.apply (.mulHi 32 false) [x.eval ρ, m] = x.eval ρ * m / 2 ^ 32 := by
    change ofInt 32 (((x.eval ρ % 2 ^ 32 : Nat) : Int) * ((m % 2 ^ 32 : Nat) : Int) / 2 ^ 32) = _
    rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hm]
    have : x.eval ρ * m < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul_of_lt_of_lt hx hm
    rw [← Nat.cast_mul, show ((x.eval ρ * m : Nat) : Int) / 2 ^ 32 = ((x.eval ρ * m / 2 ^ 32 : Nat) : Int) by push_cast; rfl]
    exact ofInt_nat (Nat.div_lt_of_lt_mul this)
  rw [h1, a_shl hP]
  have h2 := Nat.mod_lt (x.eval ρ * m / 2 ^ 32 * P) (show 2 ^ 32 > 0 by norm_num)
  rw [a_and (by rw [and_high h2]; omega), and_high h2]
/-- The coordinates' numbers. -/
theorem Box.eval {x : Box} {c d : Nat} (h2 : ρ 2 = c) (h9 : ρ 9 = d) (h13 : ρ 13 = d / 20) (h14 : ρ 14 = d % 20) (hc : c < 148) (hd : d < 2 ^ 20) {b : Buf} (hx : x ∈ boxes b) : x.terms.map (Term.eval ρ) = x.coords c d := by
  have hhid : ∀ n < 2 ^ 20, (hidT n).eval ρ = n + 256 * (d % 20) := fun n hn => by
    change (n + AluOp.apply (.shl 32) [ρ 14, 8]) % 2 ^ 32 = _
    rw [a_shl (P := 256) (by decide), h14]; omega
  have hk : ∀ {k r}, x = .big k r ∨ x = .wt k r.toNat → k < 4 := by
    intro k r h
    cases b <;> simp [boxes] at hx <;> rcases h with rfl | rfl <;> simp at hx <;> omega
  cases x with
  | big k three =>
    have hk := hk (.inl rfl)
    have : (t32 .shl (.var 13) (.lit 6)).eval ρ = 64 * (d / 20) := by
      change AluOp.apply (.shl 32) [ρ 13, 6] = _
      rw [a_shl (P := 64) (by decide), h13]; omega
    have h0 : (Term.lit 0).eval ρ = 0 := rfl
    cases three <;> simp only [Box.terms, Box.coords, List.map_cons, List.map_nil, hhid _ (show 64 * k < 2 ^ 20 by omega), this, h0, ite_true, ite_false, Bool.false_eq_true]
  | wt k half =>
    obtain ⟨hk, hh⟩ : k < 4 ∧ half < 2 := by cases b <;> simp [boxes] at hx <;> omega
    have h3 := hhid (64 * k) (by omega)
    simp only [Box.terms, Box.coords, List.map_cons, List.map_nil]
    split
    · next h => subst h; rw [h3]; rfl
    · rw [add_eval, h3]
      have : half = 1 := by omega
      subst this
      simp only [show ∀ n, (Term.lit n).eval ρ = n from fun _ => rfl]
      congr 1; omega
  | first =>
    simp only [Box.terms, Box.coords, List.map_cons, List.map_nil]
    rw [tileT_eval (P := 8) (by decide) (show (Term.var 2).eval ρ < 2 ^ 32 by change ρ 2 < _; omega) (by norm_num), show (Term.var 2).eval ρ = c from h2]
    simp only [show ∀ n, (Term.lit n).eval ρ = n from fun _ => rfl]
    congr 3; exact (by decide +kernel : ∀ c < 148, c * 1717986919 / 2 ^ 32 * 8 % 2 ^ 32 / 64 = c / 20) c hc
  | next =>
    have e : (t32 .add (.var 9) (.lit 148)).eval ρ = d + 148 := by change (ρ 9 + 148) % 2 ^ 32 = _; omega
    simp only [Box.terms, Box.coords, List.map_cons, List.map_nil]
    rw [tileT_eval (P := 4) (by decide) (by rw [e]; omega) (by norm_num), e]
    simp only [show ∀ n, (Term.lit n).eval ρ = n from fun _ => rfl]
    have e2 : (d + 148) * 3435973837 / 2 ^ 32 = 4 * (d + 148) / 5 := by omega
    rw [e2]
    congr 3; rw [Nat.mod_eq_of_lt (by omega)]; omega
end

end Lachesis.MegaMhc
