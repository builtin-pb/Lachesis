import Kernels.MegaMhc.ActsCopy
import Kernels.MegaMhc.Walks

/-! # What each leg does at its block's mbarriers

`Tag.marks` lists it, a mark for each item that arrives at an mbarrier word, lets a commit or a copy arrive, or waits; `marks_all` has it from the recorded logs. A mark's word is its address in the shared window, 1024 past its place in the block's bytes. -/

namespace Lachesis.MegaMhc
open Front Flow

/-- What is done at a word: its start with a count, an arrival that announces bytes, a commit's arrival, a copy of so many bytes, a wait for a phase of a parity (`true` for the even numbers of phases). -/
inductive Mk
  | init (n : Nat)
  | arr (n tx : Nat)
  | com
  | cp (bytes : Nat)
  | hop (even : Bool)
  deriving DecidableEq, Repr

structure Mark where
  o : Nat
  a : Nat
  k : Mk
  deriving DecidableEq, Repr

/-- The mark of an item; one of place 0 where its numbers are not plain. -/
noncomputable def Item.mark (it : Item) : Option Mark :=
  let odd : Option Mark := some ⟨0, 0, .com⟩
  match (lines it.pc).2 with
  | .mbInit .. => match it.on, it.args with | none, [.lit a, .lit n] => some ⟨it.o, a, .init n⟩ | _, _ => odd
  | .arrive (.strong (.relaxed, .release) .cta) (.sp .shared) _ _ _ _ => match it.on, it.args with | none, [.lit a, .lit n, .lit x] => some ⟨it.o, a, .arr n x⟩ | _, _ => odd
  | .arrive .. => odd
  | .commit _ none => match it.on, it.args with | none, [.lit a] => some ⟨it.o, a, .com⟩ | _, _ => odd
  | .commit .. => odd
  | .waitLoop .acquire .cta _ _ .parity _ [] _ false (some _) => match it.on, it.args with | none, [.lit a, .lit q, .lit _] => some ⟨it.o, a, .hop (q % 2 == 1)⟩ | _, _ => odd
  | .waitLoop .. => odd
  | .cpBulk .cluster (.sp .global) _ _ (.tile [_]) (some _) none false => match it.on, it.args, it.args.getLast? with
    | none, _ :: .lit s :: _, some (.lit a) => some ⟨it.o, a, .cp ((tiled[(s - paramGeneric) / slotSize - 1]?).elim 0 Buf.box)⟩
    | _, _, _ => odd
  | .cpBulk _ _ _ _ _ (some _) _ _ => odd
  | _ => none

namespace Tag
/-- **What a leg does at the block's mbarriers**, in its order. -/
def marks : Tag → List Mark
  | first 0 true => [(74, 227328, 1), (76, 227336, 1), (78, 227344, 1), (80, 227352, 1), (82, 227360, 1), (84, 227368, 1), (86, 227376, 1), (88, 227384, 1), (91, 227392, 8), (93, 227400, 8), (95, 227408, 8), (97, 227416, 8), (99, 227552, 1), (101, 227560, 1), (103, 227568, 8), (105, 227576, 8)].map fun (o, a, n) => ⟨o, a, .init n⟩
  | first 1 true => [(35, 227424, 1), (37, 227432, 1), (39, 227440, 1), (41, 227448, 1)].map fun (o, a, n) => ⟨o, a, .init n⟩
  | first 2 true => [(33, 227456, 128), (35, 227464, 128), (37, 227472, 128), (39, 227480, 128), (42, 227488, 1), (44, 227496, 1), (46, 227504, 1), (48, 227512, 1), (50, 227520, 1), (52, 227528, 1), (55, 227536, 4), (57, 227544, 4), (60, 227584, 8), (63, 227592, 5), (65, 227600, 4)].map fun (o, a, n) => ⟨o, a, .init n⟩
  | go 3 0 => [⟨21, 227568, .hop true⟩, ⟨43, 227552, .cp 1024⟩, ⟨50, 227552, .cp 4096⟩, ⟨57, 227552, .cp 1024⟩, ⟨59, 227552, .arr 1 6144⟩]
  | go 3 1 => [⟨21, 227568, .hop true⟩]
  | res q _ => (List.range 4).flatMap fun k => [⟨17 + 30 * k, 227360 + 8 * k, .hop (q == 0)⟩, ⟨25 + 30 * k, 227328 + 8 * k, .cp 32768⟩, ⟨29 + 30 * k, 227328 + 8 * k, .cp 8192⟩, ⟨31 + 30 * k, 227328 + 8 * k, .arr 1 40960⟩]
  | fn _ => (List.range 4).flatMap fun k => let s := 8 * (k % 2)
    [⟨13 + 29 * k, 227440 + s, .hop (Nat.blt k 2)⟩, ⟨17 + 29 * k, 227424 + s, .hop (Nat.blt k 2)⟩, ⟨24 + 29 * k, 227424 + s, .cp 12288⟩, ⟨28 + 29 * k, 227424 + s, .cp 12288⟩, ⟨30 + 29 * k, 227424 + s, .arr 1 24576⟩]
  | mulP q => [⟨6, 227536 + 8 * (q % 2), .hop (Nat.blt q 2)⟩]
  | mulK el _ k => ⟨7, 227424 + 8 * (k % 2), .hop (Nat.ble 2 k)⟩ ::
      ((List.range 8).flatMap fun r => let s := 8 * (r % 4)
        ⟨pick 0 r (two el [12, 104, 196, 288, 380, 472, 565, 658] [12, 57, 102, 147, 192, 238, 284, 330]), 227456 + s, .hop (Nat.ble 4 r)⟩ ::
          two el [⟨pick 0 r [99, 191, 283, 375, 467, 560, 653, 746], 227488 + s, .com⟩] []) ++ two el [⟨756, 227440 + 8 * (k % 2), .com⟩] []
  | mulE el q _ => two el [⟨9, 227520 + 8 * (q % 2), .com⟩] []
  | coef true last q =>
      ((List.range 3).flatMap fun k => [⟨29 + 60 * k, 227392 + 8 * k, .hop (q % 2 == 1)⟩, ⟨68 + 60 * k, 227360 + 8 * k, .arr 1 0⟩]) ++ ⟨209, 227416, .hop (q % 2 == 1)⟩ ::
        two last [⟨248, 227384, .arr 1 0⟩, ⟨259, 227584, .hop (q % 2 == 1)⟩, ⟨298, 227592, .arr 1 0⟩]
          (let s := 8 * ((q + 1) % 2)
           [⟨224, 227568 + s, .hop (q % 3 == 0)⟩, ⟨262, 227552 + s, .cp 1024⟩, ⟨266, 227552 + s, .cp 4096⟩, ⟨269, 227552 + s, .cp 1024⟩, ⟨271, 227552 + s, .arr 1 6144⟩, ⟨280, 227384, .arr 1 0⟩, ⟨291, 227584, .hop (q % 2 == 1)⟩, ⟨330, 227592, .arr 1 0⟩])
  | coef false last q => ((List.range 4).map fun k => ⟨29 + 33 * k, 227392 + 8 * k, .hop (q % 2 == 1)⟩) ++
      two last [⟨151, 227584, .hop (q % 2 == 1)⟩] [⟨143, 227568 + 8 * ((q + 1) % 2), .hop (q % 3 == 0)⟩, ⟨164, 227584, .hop (q % 2 == 1)⟩]
  | drain w12 el q h _ => let d := two h 0 15
      ⟨20, 227520 + 8 * (q % 2), .hop (Nat.ble 2 q)⟩ ::
        two el (⟨65, 227536 + 8 * (q % 2), .arr 1 0⟩ :: ⟨70, 227584, .hop (q % 2 == 1)⟩ :: ⟨83 + d, 227600, .arr 1 0⟩ ::
            two w12 [⟨89 + d, 227600, .hop (q % 2 == 1)⟩, ⟨95 + d, 227592, .arr 1 0⟩] [⟨91 + d, 227592, .arr 1 0⟩])
          (⟨68, 227584, .hop (q % 2 == 1)⟩ :: two w12 [⟨84 + d, 227600, .hop (q % 2 == 1)⟩] [])
  | postP _ el q => ⟨5, 227552 + 8 * (q % 2), .hop (Nat.ble 2 q)⟩ :: two el [⟨43, 227568 + 8 * (q % 2), .arr 1 0⟩] []
  | postK g el q k => ⟨9, 227328 + 8 * k, .hop (q == 1)⟩ ::
      ((List.range 4).flatMap fun r => let s := 8 * g + 16 * (r % 2)
        [⟨pick 0 r (pick [] g [[56, 239, 417, 592], [57, 241, 419, 594]]), 227488 + s, .hop (Nat.blt r 2)⟩, ⟨pick 0 r (pick [] g [[202, 380, 556, 733], [204, 382, 558, 735]]), 227456 + s, .arr 1 0⟩]) ++
      two el [⟨749 + 2 * g, 227392 + 8 * k, .arr 1 0⟩] []
  | postE _ el q h _ => ⟨6, 227592, .hop (q % 2 == 0)⟩ :: two el [⟨two h 39 50, 227584, .arr 1 0⟩] []
  | _ => []

set_option maxRecDepth 100000 in
private theorem marks_all : (all.all fun t => decide (t.log.items.filterMap Item.mark = t.marks)) = true := by decide +kernel

/-- **The marks of a leg are those of its log's items.** -/
theorem marks_eq {t : Tag} (h : t.ok = true) : t.log.items.filterMap Item.mark = t.marks := of_decide_eq_true (List.all_eq_true.1 marks_all t (mem_all t h))
theorem mark_mem {t : Tag} (h : t.ok = true) {m : Mark} : m ∈ t.marks ↔ ∃ it ∈ t.log.items, it.mark = some m := by rw [← marks_eq h, List.mem_filterMap]
end Tag
end Lachesis.MegaMhc
