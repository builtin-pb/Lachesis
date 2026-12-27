import Kernels.GatedDelta.TruthTask

/-! # Which prompt a task is of

Every warp divides its counter by 32. The remainder by the number of prompts changes nothing. -/

namespace Lachesis.GatedDelta
open Front Flow Warp

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded}

/-- The two divisions of the text. -/
theorem seq_id (s : Setup k d) {v m u x w q m' u' x' w' q' p r : Nat} (hv : v < B k * 32)
    (h1 : m = AluOp.apply (.mulHi 32 false) [v, (k.arg 25).field 4 4] ∨ m = AluOp.apply (.mulHi 32 false) [(k.arg 25).field 4 4, v])
    (h2 : u = AluOp.apply (.sub 32) [v, m]) (h3 : x = AluOp.apply (.shr 32 false) [u, (k.arg 25).field 8 1]) (h4 : w = AluOp.apply (.add 32) [x, m]) (h5 : q = AluOp.apply (.shr 32 false) [w, (k.arg 25).field 9 1])
    (g1 : m' = AluOp.apply (.mulHi 32 false) [q, (k.arg 24).field 4 4])
    (g2 : u' = AluOp.apply (.sub 32) [q, m']) (g3 : x' = AluOp.apply (.shr 32 false) [u', (k.arg 24).field 8 1]) (g4 : w' = AluOp.apply (.add 32) [x', m']) (g5 : q' = AluOp.apply (.shr 32 false) [w', (k.arg 24).field 9 1])
    (e1 : p = AluOp.apply (.mulLo 32) [q', (k.arg 24).field 0 4]) (e2 : r = AluOp.apply (.sub 32) [q, p]) : r = v / 32 := by
  have big := (History.tasks_total s).2
  have hq := History.turn_div s hv h1 h2 h3 h4 h5
  have hb : q < B k := by omega
  have hq' := s.host.dividers.1.quot hb (by omega) rfl rfl (.inl g1) g2 g3 g4 g5
  rw [s.host.dividers.1.remainder (by omega) hq' e1 e2, Nat.mod_eq_of_lt hb, hq]

/-- The parameters of the two divisions, wherever they were loaded. -/
def ratios (k : KLaunch) : Regs := [(86, (k.arg 25).field 4 4), (82, (k.arg 24).field 4 4), (83, (k.arg 24).field 0 4), (299, (k.arg 25).field 8 1), (300, (k.arg 25).field 9 1), (306, (k.arg 24).field 8 1), (307, (k.arg 24).field 9 1), (2311, (k.arg 25).field 8 1), (2312, (k.arg 25).field 9 1), (2313, (k.arg 24).field 8 1), (2314, (k.arg 24).field 9 1), (4923, (k.arg 25).field 8 1), (4926, (k.arg 25).field 9 1), (4930, (k.arg 24).field 8 1), (4933, (k.arg 24).field 9 1), (6467, (k.arg 25).field 8 1), (6399, (k.arg 25).field 9 1), (6473, (k.arg 24).field 8 1), (6476, (k.arg 24).field 9 1), (5686, (k.arg 25).field 8 1), (5689, (k.arg 25).field 9 1), (5693, (k.arg 24).field 8 1), (5696, (k.arg 24).field 9 1), (7310, (k.arg 25).field 8 1), (7311, (k.arg 25).field 9 1), (7312, (k.arg 24).field 8 1), (7313, (k.arg 24).field 9 1)]

namespace History
variable {H : History k d} {t : Thread k} {n : Nat}

theorem known_ratios (hn : n ≤ (H.runs t).length) (past : H.Past t n) : H.Known t n (ratios k) := by
  have h := ((((((Known.nil (H := H) (t := t) (n := n)).par hn past 59 0 rfl (by decide +kernel) rfl (by decide +kernel)).par hn past 59 1 rfl (by decide +kernel) rfl (by decide +kernel)).par hn past 56 0 rfl (by decide +kernel) rfl (by decide +kernel)).par hn past 56 1 rfl (by decide +kernel) rfl (by decide +kernel)).par hn past 60 0 rfl (by decide +kernel) rfl (by decide +kernel)).par hn past 57 0 rfl (by decide +kernel) rfl (by decide +kernel) |>.par hn past 58 0 rfl (by decide +kernel) rfl (by decide +kernel)
  have c : ∀ {p x y a o} {K : Regs}, H.Known t n K → line p = (none, .alu (.cvt 32 16 false) x [.reg y]) → defsOf x = [p] → ([(83, _), (82, _), (86, _), (81, (k.arg 24).field 9 1), (80, (k.arg 24).field 8 1), (85, (k.arg 25).field 9 1), (84, (k.arg 25).field 8 1)] : Regs).lookup y = some ((k.arg a).field o 1) →
      (Nat.blt x regs && !inS (spanOf x) 0 && detOp (.cvt 32 16 false) && Nat.beq [Src.reg y].length (AluOp.cvt 32 16 false).arity && Nat.blt p Site.length && (regsOf [.reg y]).all fun x => inS (spanOf x) p) = true → H.Known t n ((x, (k.arg a).field o 1) :: K) := fun {p x y a o K} hK h1 h2 h3 h4 =>
    (h.alu hn p h1 h2 (ns := [(k.arg a).field o 1]) (by simp only [vals, opd]; rw [h3]) h4).pick x (by simp) (cvt_field rfl) hK
  exact h.pick 86 rfl rfl (h.pick 82 rfl rfl (h.pick 83 rfl rfl (c (p := 370) (c (p := 371) (c (p := 377) (c (p := 378) (c (p := 2149) (c (p := 2150) (c (p := 2151) (c (p := 2152) (c (p := 3903) (c (p := 3906) (c (p := 3910) (c (p := 3913) (c (p := 5370) (c (p := 5308) (c (p := 5376) (c (p := 5379) (c (p := 4614) (c (p := 4617) (c (p := 4621) (c (p := 4624) (c (p := 6429) (c (p := 6430) (c (p := 6431) (c (p := 6432) .nil rfl (by decide +kernel) rfl (by decide +kernel)) rfl (by decide +kernel) rfl (by decide +kernel)) rfl (by decide +kernel) rfl (by decide +kernel)) rfl (by decide +kernel) rfl (by decide +kernel)) rfl (by decide +kernel) rfl (by decide +kernel)) rfl (by decide +kernel) rfl (by decide +kernel)) rfl (by decide +kernel) rfl (by decide +kernel)) rfl (by decide +kernel) rfl (by decide +kernel)) rfl (by decide +kernel) rfl (by decide +kernel)) rfl (by decide +kernel) rfl (by decide +kernel)) rfl (by decide +kernel) rfl (by decide +kernel)) rfl (by decide +kernel) rfl (by decide +kernel)) rfl (by decide +kernel) rfl (by decide +kernel)) rfl (by decide +kernel) rfl (by decide +kernel)) rfl (by decide +kernel) rfl (by decide +kernel)) rfl (by decide +kernel) rfl (by decide +kernel)) rfl (by decide +kernel) rfl (by decide +kernel)) rfl (by decide +kernel) rfl (by decide +kernel)) rfl (by decide +kernel) rfl (by decide +kernel)) rfl (by decide +kernel) rfl (by decide +kernel)) rfl (by decide +kernel) rfl (by decide +kernel)) rfl (by decide +kernel) rfl (by decide +kernel)) rfl (by decide +kernel) rfl (by decide +kernel)) rfl (by decide +kernel) rfl (by decide +kernel))))

theorem seq_inputE (hn : n ≤ (H.runs t).length) (past : H.Past t n) : H.Local t n [(372, 538)] (fun v => v 103 < B k * 32) fun v => [(314, v 103 / 32)] := by
  have G := known_ratios hn past
  have cl : closed [(372, 538)] [(371, 372)] = true := by decide +kernel
  have st : ([103].all fun y => Nat.blt y regs && (defsOf y).all fun q => !inS [(372, 538)] q) = true := by decide +kernel
  have dep : ∀ v v' : Nat → Nat, (∀ y ∈ [103], v y = v' y) → v 103 = v' 103 := fun v v' h => h _ (by simp)
  have L := (Local.nil (H := H) (t := t) (n := n) (I := [(372, 538)]) (C := fun v => v 103 < B k * 32)).self hn 103 rfl
  have L := L.alu hn G cl _ st 372 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by have := dep v v' h; exact ⟨fun a => this ▸ a, by simp only [this]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn G cl _ st 373 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by have := dep v v' h; exact ⟨fun a => this ▸ a, by simp only [this]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn G cl _ st 374 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by have := dep v v' h; exact ⟨fun a => this ▸ a, by simp only [this]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn G cl _ st 375 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by have := dep v v' h; exact ⟨fun a => this ▸ a, by simp only [this]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn G cl _ st 376 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by have := dep v v' h; exact ⟨fun a => this ▸ a, by simp only [this]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn G cl _ st 379 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by have := dep v v' h; exact ⟨fun a => this ▸ a, by simp only [this]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn G cl _ st 380 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by have := dep v v' h; exact ⟨fun a => this ▸ a, by simp only [this]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn G cl _ st 381 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by have := dep v v' h; exact ⟨fun a => this ▸ a, by simp only [this]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn G cl _ st 382 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by have := dep v v' h; exact ⟨fun a => this ▸ a, by simp only [this]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn G cl _ st 383 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by have := dep v v' h; exact ⟨fun a => this ▸ a, by simp only [this]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn G cl _ st 384 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by have := dep v v' h; exact ⟨fun a => this ▸ a, by simp only [this]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn G cl _ st 385 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by have := dep v v' h; exact ⟨fun a => this ▸ a, by simp only [this]⟩) (by decide +kernel) (by decide +kernel)
  exact L.pick 314 (fun _ => rfl) (fun v hv => seq_id H.setup hv (.inr rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) .nil

theorem seq_inputR (hn : n ≤ (H.runs t).length) (past : H.Past t n) : H.Local t n [(2092, 2105)] (fun v => v 458 < B k * 32) fun v => [(314, v 458 / 32)] := by
  have G := known_ratios hn past
  have cl : closed [(2092, 2105)] [(2091, 2092)] = true := by decide +kernel
  have st : ([458].all fun y => Nat.blt y regs && (defsOf y).all fun q => !inS [(2092, 2105)] q) = true := by decide +kernel
  have dep : ∀ v v' : Nat → Nat, (∀ y ∈ [458], v y = v' y) → v 458 = v' 458 := fun v v' h => h _ (by simp)
  have L := (Local.nil (H := H) (t := t) (n := n) (I := [(2092, 2105)]) (C := fun v => v 458 < B k * 32)).self hn 458 rfl
  have L := L.alu hn G cl _ st 2092 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by have := dep v v' h; exact ⟨fun a => this ▸ a, by simp only [this]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn G cl _ st 2093 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by have := dep v v' h; exact ⟨fun a => this ▸ a, by simp only [this]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn G cl _ st 2094 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by have := dep v v' h; exact ⟨fun a => this ▸ a, by simp only [this]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn G cl _ st 2095 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by have := dep v v' h; exact ⟨fun a => this ▸ a, by simp only [this]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn G cl _ st 2096 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by have := dep v v' h; exact ⟨fun a => this ▸ a, by simp only [this]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn G cl _ st 2097 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by have := dep v v' h; exact ⟨fun a => this ▸ a, by simp only [this]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn G cl _ st 2098 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by have := dep v v' h; exact ⟨fun a => this ▸ a, by simp only [this]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn G cl _ st 2099 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by have := dep v v' h; exact ⟨fun a => this ▸ a, by simp only [this]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn G cl _ st 2100 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by have := dep v v' h; exact ⟨fun a => this ▸ a, by simp only [this]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn G cl _ st 2101 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by have := dep v v' h; exact ⟨fun a => this ▸ a, by simp only [this]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn G cl _ st 2102 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by have := dep v v' h; exact ⟨fun a => this ▸ a, by simp only [this]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn G cl _ st 2103 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by have := dep v v' h; exact ⟨fun a => this ▸ a, by simp only [this]⟩) (by decide +kernel) (by decide +kernel)
  exact L.pick 314 (fun _ => rfl) (fun v hv => seq_id H.setup hv (.inl rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) .nil

theorem seq_stateE (hn : n ≤ (H.runs t).length) (past : H.Past t n) : H.Local t n [(2157, 2224)] (fun v => v 103 < B k * 32) fun v => [(2373, v 103 / 32)] := by
  have G := known_ratios hn past
  have cl : closed [(2157, 2224)] [(2156, 2157)] = true := by decide +kernel
  have st : ([103].all fun y => Nat.blt y regs && (defsOf y).all fun q => !inS [(2157, 2224)] q) = true := by decide +kernel
  have dep : ∀ v v' : Nat → Nat, (∀ y ∈ [103], v y = v' y) → v 103 = v' 103 := fun v v' h => h _ (by simp)
  have L := (Local.nil (H := H) (t := t) (n := n) (I := [(2157, 2224)]) (C := fun v => v 103 < B k * 32)).self hn 103 rfl
  have L := L.alu hn G cl _ st 2158 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by have := dep v v' h; exact ⟨fun a => this ▸ a, by simp only [this]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn G cl _ st 2159 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by have := dep v v' h; exact ⟨fun a => this ▸ a, by simp only [this]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn G cl _ st 2160 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by have := dep v v' h; exact ⟨fun a => this ▸ a, by simp only [this]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn G cl _ st 2161 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by have := dep v v' h; exact ⟨fun a => this ▸ a, by simp only [this]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn G cl _ st 2162 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by have := dep v v' h; exact ⟨fun a => this ▸ a, by simp only [this]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn G cl _ st 2163 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by have := dep v v' h; exact ⟨fun a => this ▸ a, by simp only [this]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn G cl _ st 2207 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by have := dep v v' h; exact ⟨fun a => this ▸ a, by simp only [this]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn G cl _ st 2208 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by have := dep v v' h; exact ⟨fun a => this ▸ a, by simp only [this]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn G cl _ st 2209 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by have := dep v v' h; exact ⟨fun a => this ▸ a, by simp only [this]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn G cl _ st 2210 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by have := dep v v' h; exact ⟨fun a => this ▸ a, by simp only [this]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn G cl _ st 2211 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by have := dep v v' h; exact ⟨fun a => this ▸ a, by simp only [this]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn G cl _ st 2212 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by have := dep v v' h; exact ⟨fun a => this ▸ a, by simp only [this]⟩) (by decide +kernel) (by decide +kernel)
  exact L.pick 2373 (fun _ => rfl) (fun v hv => seq_id H.setup hv (.inr rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) .nil

theorem seq_stateR (hn : n ≤ (H.runs t).length) (past : H.Past t n) : H.Local t n [(3856, 3871)] (fun v => v 103 < B k * 32) fun v => [(2373, v 103 / 32)] := by
  have G := known_ratios hn past
  have cl : closed [(3856, 3871)] [(3855, 3856)] = true := by decide +kernel
  have st : ([103].all fun y => Nat.blt y regs && (defsOf y).all fun q => !inS [(3856, 3871)] q) = true := by decide +kernel
  have dep : ∀ v v' : Nat → Nat, (∀ y ∈ [103], v y = v' y) → v 103 = v' 103 := fun v v' h => h _ (by simp)
  have L := (Local.nil (H := H) (t := t) (n := n) (I := [(3856, 3871)]) (C := fun v => v 103 < B k * 32)).self hn 103 rfl
  have L := L.alu hn G cl _ st 3856 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by have := dep v v' h; exact ⟨fun a => this ▸ a, by simp only [this]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn G cl _ st 3857 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by have := dep v v' h; exact ⟨fun a => this ▸ a, by simp only [this]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn G cl _ st 3858 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by have := dep v v' h; exact ⟨fun a => this ▸ a, by simp only [this]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn G cl _ st 3859 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by have := dep v v' h; exact ⟨fun a => this ▸ a, by simp only [this]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn G cl _ st 3860 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by have := dep v v' h; exact ⟨fun a => this ▸ a, by simp only [this]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn G cl _ st 3863 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by have := dep v v' h; exact ⟨fun a => this ▸ a, by simp only [this]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn G cl _ st 3864 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by have := dep v v' h; exact ⟨fun a => this ▸ a, by simp only [this]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn G cl _ st 3865 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by have := dep v v' h; exact ⟨fun a => this ▸ a, by simp only [this]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn G cl _ st 3866 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by have := dep v v' h; exact ⟨fun a => this ▸ a, by simp only [this]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn G cl _ st 3867 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by have := dep v v' h; exact ⟨fun a => this ▸ a, by simp only [this]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn G cl _ st 3868 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by have := dep v v' h; exact ⟨fun a => this ▸ a, by simp only [this]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn G cl _ st 3869 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by have := dep v v' h; exact ⟨fun a => this ▸ a, by simp only [this]⟩) (by decide +kernel) (by decide +kernel)
  exact L.pick 2373 (fun _ => rfl) (fun v hv => seq_id H.setup hv (.inl rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) .nil

theorem seq_gateE (hn : n ≤ (H.runs t).length) (past : H.Past t n) : H.Local t n [(3901, 3920)] (fun v => v 103 < B k * 32) fun v => [(4936, v 103 / 32)] := by
  have G := known_ratios hn past
  have cl : closed [(3901, 3920)] [(3900, 3901)] = true := by decide +kernel
  have st : ([103].all fun y => Nat.blt y regs && (defsOf y).all fun q => !inS [(3901, 3920)] q) = true := by decide +kernel
  have dep : ∀ v v' : Nat → Nat, (∀ y ∈ [103], v y = v' y) → v 103 = v' 103 := fun v v' h => h _ (by simp)
  have L := (Local.nil (H := H) (t := t) (n := n) (I := [(3901, 3920)]) (C := fun v => v 103 < B k * 32)).self hn 103 rfl
  have L := L.alu hn G cl _ st 3901 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by have := dep v v' h; exact ⟨fun a => this ▸ a, by simp only [this]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn G cl _ st 3902 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by have := dep v v' h; exact ⟨fun a => this ▸ a, by simp only [this]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn G cl _ st 3904 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by have := dep v v' h; exact ⟨fun a => this ▸ a, by simp only [this]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn G cl _ st 3905 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by have := dep v v' h; exact ⟨fun a => this ▸ a, by simp only [this]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn G cl _ st 3907 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by have := dep v v' h; exact ⟨fun a => this ▸ a, by simp only [this]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn G cl _ st 3908 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by have := dep v v' h; exact ⟨fun a => this ▸ a, by simp only [this]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn G cl _ st 3909 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by have := dep v v' h; exact ⟨fun a => this ▸ a, by simp only [this]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn G cl _ st 3911 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by have := dep v v' h; exact ⟨fun a => this ▸ a, by simp only [this]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn G cl _ st 3912 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by have := dep v v' h; exact ⟨fun a => this ▸ a, by simp only [this]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn G cl _ st 3914 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by have := dep v v' h; exact ⟨fun a => this ▸ a, by simp only [this]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn G cl _ st 3915 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by have := dep v v' h; exact ⟨fun a => this ▸ a, by simp only [this]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn G cl _ st 3916 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by have := dep v v' h; exact ⟨fun a => this ▸ a, by simp only [this]⟩) (by decide +kernel) (by decide +kernel)
  exact L.pick 4936 (fun _ => rfl) (fun v hv => seq_id H.setup hv (.inr rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) .nil

theorem seq_gateR (hn : n ≤ (H.runs t).length) (past : H.Past t n) : H.Local t n [(4578, 4591)] (fun v => v 103 < B k * 32) fun v => [(4936, v 103 / 32)] := by
  have G := known_ratios hn past
  have cl : closed [(4578, 4591)] [(4577, 4578)] = true := by decide +kernel
  have st : ([103].all fun y => Nat.blt y regs && (defsOf y).all fun q => !inS [(4578, 4591)] q) = true := by decide +kernel
  have dep : ∀ v v' : Nat → Nat, (∀ y ∈ [103], v y = v' y) → v 103 = v' 103 := fun v v' h => h _ (by simp)
  have L := (Local.nil (H := H) (t := t) (n := n) (I := [(4578, 4591)]) (C := fun v => v 103 < B k * 32)).self hn 103 rfl
  have L := L.alu hn G cl _ st 4578 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by have := dep v v' h; exact ⟨fun a => this ▸ a, by simp only [this]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn G cl _ st 4579 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by have := dep v v' h; exact ⟨fun a => this ▸ a, by simp only [this]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn G cl _ st 4580 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by have := dep v v' h; exact ⟨fun a => this ▸ a, by simp only [this]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn G cl _ st 4581 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by have := dep v v' h; exact ⟨fun a => this ▸ a, by simp only [this]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn G cl _ st 4582 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by have := dep v v' h; exact ⟨fun a => this ▸ a, by simp only [this]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn G cl _ st 4583 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by have := dep v v' h; exact ⟨fun a => this ▸ a, by simp only [this]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn G cl _ st 4584 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by have := dep v v' h; exact ⟨fun a => this ▸ a, by simp only [this]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn G cl _ st 4585 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by have := dep v v' h; exact ⟨fun a => this ▸ a, by simp only [this]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn G cl _ st 4586 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by have := dep v v' h; exact ⟨fun a => this ▸ a, by simp only [this]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn G cl _ st 4587 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by have := dep v v' h; exact ⟨fun a => this ▸ a, by simp only [this]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn G cl _ st 4588 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by have := dep v v' h; exact ⟨fun a => this ▸ a, by simp only [this]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn G cl _ st 4589 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by have := dep v v' h; exact ⟨fun a => this ▸ a, by simp only [this]⟩) (by decide +kernel) (by decide +kernel)
  exact L.pick 4936 (fun _ => rfl) (fun v hv => seq_id H.setup hv (.inl rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) .nil

theorem seq_loadE (hn : n ≤ (H.runs t).length) (past : H.Past t n) : H.Local t n [(5368, 5392)] (fun v => v 103 < B k * 32) fun v => [(6479, v 103 / 32)] := by
  have G := known_ratios hn past
  have cl : closed [(5368, 5392)] [(5367, 5368)] = true := by decide +kernel
  have st : ([103].all fun y => Nat.blt y regs && (defsOf y).all fun q => !inS [(5368, 5392)] q) = true := by decide +kernel
  have dep : ∀ v v' : Nat → Nat, (∀ y ∈ [103], v y = v' y) → v 103 = v' 103 := fun v v' h => h _ (by simp)
  have L := (Local.nil (H := H) (t := t) (n := n) (I := [(5368, 5392)]) (C := fun v => v 103 < B k * 32)).self hn 103 rfl
  have L := L.alu hn G cl _ st 5368 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by have := dep v v' h; exact ⟨fun a => this ▸ a, by simp only [this]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn G cl _ st 5369 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by have := dep v v' h; exact ⟨fun a => this ▸ a, by simp only [this]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn G cl _ st 5371 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by have := dep v v' h; exact ⟨fun a => this ▸ a, by simp only [this]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn G cl _ st 5372 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by have := dep v v' h; exact ⟨fun a => this ▸ a, by simp only [this]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn G cl _ st 5373 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by have := dep v v' h; exact ⟨fun a => this ▸ a, by simp only [this]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn G cl _ st 5374 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by have := dep v v' h; exact ⟨fun a => this ▸ a, by simp only [this]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn G cl _ st 5375 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by have := dep v v' h; exact ⟨fun a => this ▸ a, by simp only [this]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn G cl _ st 5377 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by have := dep v v' h; exact ⟨fun a => this ▸ a, by simp only [this]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn G cl _ st 5378 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by have := dep v v' h; exact ⟨fun a => this ▸ a, by simp only [this]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn G cl _ st 5380 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by have := dep v v' h; exact ⟨fun a => this ▸ a, by simp only [this]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn G cl _ st 5381 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by have := dep v v' h; exact ⟨fun a => this ▸ a, by simp only [this]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn G cl _ st 5382 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by have := dep v v' h; exact ⟨fun a => this ▸ a, by simp only [this]⟩) (by decide +kernel) (by decide +kernel)
  exact L.pick 6479 (fun _ => rfl) (fun v hv => seq_id H.setup hv (.inr rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) .nil

theorem seq_loadR (hn : n ≤ (H.runs t).length) (past : H.Past t n) : H.Local t n [(6342, 6357)] (fun v => v 103 < B k * 32) fun v => [(6479, v 103 / 32)] := by
  have G := known_ratios hn past
  have cl : closed [(6342, 6357)] [(6341, 6342)] = true := by decide +kernel
  have st : ([103].all fun y => Nat.blt y regs && (defsOf y).all fun q => !inS [(6342, 6357)] q) = true := by decide +kernel
  have dep : ∀ v v' : Nat → Nat, (∀ y ∈ [103], v y = v' y) → v 103 = v' 103 := fun v v' h => h _ (by simp)
  have L := (Local.nil (H := H) (t := t) (n := n) (I := [(6342, 6357)]) (C := fun v => v 103 < B k * 32)).self hn 103 rfl
  have L := L.alu hn G cl _ st 6343 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by have := dep v v' h; exact ⟨fun a => this ▸ a, by simp only [this]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn G cl _ st 6344 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by have := dep v v' h; exact ⟨fun a => this ▸ a, by simp only [this]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn G cl _ st 6345 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by have := dep v v' h; exact ⟨fun a => this ▸ a, by simp only [this]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn G cl _ st 6346 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by have := dep v v' h; exact ⟨fun a => this ▸ a, by simp only [this]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn G cl _ st 6347 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by have := dep v v' h; exact ⟨fun a => this ▸ a, by simp only [this]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn G cl _ st 6350 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by have := dep v v' h; exact ⟨fun a => this ▸ a, by simp only [this]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn G cl _ st 6351 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by have := dep v v' h; exact ⟨fun a => this ▸ a, by simp only [this]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn G cl _ st 6352 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by have := dep v v' h; exact ⟨fun a => this ▸ a, by simp only [this]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn G cl _ st 6353 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by have := dep v v' h; exact ⟨fun a => this ▸ a, by simp only [this]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn G cl _ st 6354 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by have := dep v v' h; exact ⟨fun a => this ▸ a, by simp only [this]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn G cl _ st 6355 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by have := dep v v' h; exact ⟨fun a => this ▸ a, by simp only [this]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn G cl _ st 6356 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by have := dep v v' h; exact ⟨fun a => this ▸ a, by simp only [this]⟩) (by decide +kernel) (by decide +kernel)
  exact L.pick 6479 (fun _ => rfl) (fun v hv => seq_id H.setup hv (.inl rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) .nil

theorem seq_betaE (hn : n ≤ (H.runs t).length) (past : H.Past t n) : H.Local t n [(4612, 4641)] (fun v => v 103 < B k * 32) fun v => [(5699, v 103 / 32)] := by
  have G := known_ratios hn past
  have cl : closed [(4612, 4641)] [(4611, 4612)] = true := by decide +kernel
  have st : ([103].all fun y => Nat.blt y regs && (defsOf y).all fun q => !inS [(4612, 4641)] q) = true := by decide +kernel
  have dep : ∀ v v' : Nat → Nat, (∀ y ∈ [103], v y = v' y) → v 103 = v' 103 := fun v v' h => h _ (by simp)
  have L := (Local.nil (H := H) (t := t) (n := n) (I := [(4612, 4641)]) (C := fun v => v 103 < B k * 32)).self hn 103 rfl
  have L := L.alu hn G cl _ st 4612 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by have := dep v v' h; exact ⟨fun a => this ▸ a, by simp only [this]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn G cl _ st 4613 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by have := dep v v' h; exact ⟨fun a => this ▸ a, by simp only [this]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn G cl _ st 4615 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by have := dep v v' h; exact ⟨fun a => this ▸ a, by simp only [this]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn G cl _ st 4616 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by have := dep v v' h; exact ⟨fun a => this ▸ a, by simp only [this]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn G cl _ st 4618 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by have := dep v v' h; exact ⟨fun a => this ▸ a, by simp only [this]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn G cl _ st 4619 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by have := dep v v' h; exact ⟨fun a => this ▸ a, by simp only [this]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn G cl _ st 4620 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by have := dep v v' h; exact ⟨fun a => this ▸ a, by simp only [this]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn G cl _ st 4622 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by have := dep v v' h; exact ⟨fun a => this ▸ a, by simp only [this]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn G cl _ st 4623 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by have := dep v v' h; exact ⟨fun a => this ▸ a, by simp only [this]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn G cl _ st 4625 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by have := dep v v' h; exact ⟨fun a => this ▸ a, by simp only [this]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn G cl _ st 4626 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by have := dep v v' h; exact ⟨fun a => this ▸ a, by simp only [this]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn G cl _ st 4627 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by have := dep v v' h; exact ⟨fun a => this ▸ a, by simp only [this]⟩) (by decide +kernel) (by decide +kernel)
  exact L.pick 5699 (fun _ => rfl) (fun v hv => seq_id H.setup hv (.inr rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) .nil

theorem seq_betaR (hn : n ≤ (H.runs t).length) (past : H.Past t n) : H.Local t n [(5280, 5293)] (fun v => v 103 < B k * 32) fun v => [(5699, v 103 / 32)] := by
  have G := known_ratios hn past
  have cl : closed [(5280, 5293)] [(5279, 5280)] = true := by decide +kernel
  have st : ([103].all fun y => Nat.blt y regs && (defsOf y).all fun q => !inS [(5280, 5293)] q) = true := by decide +kernel
  have dep : ∀ v v' : Nat → Nat, (∀ y ∈ [103], v y = v' y) → v 103 = v' 103 := fun v v' h => h _ (by simp)
  have L := (Local.nil (H := H) (t := t) (n := n) (I := [(5280, 5293)]) (C := fun v => v 103 < B k * 32)).self hn 103 rfl
  have L := L.alu hn G cl _ st 5280 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by have := dep v v' h; exact ⟨fun a => this ▸ a, by simp only [this]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn G cl _ st 5281 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by have := dep v v' h; exact ⟨fun a => this ▸ a, by simp only [this]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn G cl _ st 5282 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by have := dep v v' h; exact ⟨fun a => this ▸ a, by simp only [this]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn G cl _ st 5283 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by have := dep v v' h; exact ⟨fun a => this ▸ a, by simp only [this]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn G cl _ st 5284 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by have := dep v v' h; exact ⟨fun a => this ▸ a, by simp only [this]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn G cl _ st 5285 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by have := dep v v' h; exact ⟨fun a => this ▸ a, by simp only [this]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn G cl _ st 5286 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by have := dep v v' h; exact ⟨fun a => this ▸ a, by simp only [this]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn G cl _ st 5287 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by have := dep v v' h; exact ⟨fun a => this ▸ a, by simp only [this]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn G cl _ st 5288 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by have := dep v v' h; exact ⟨fun a => this ▸ a, by simp only [this]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn G cl _ st 5289 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by have := dep v v' h; exact ⟨fun a => this ▸ a, by simp only [this]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn G cl _ st 5290 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by have := dep v v' h; exact ⟨fun a => this ▸ a, by simp only [this]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn G cl _ st 5291 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by have := dep v v' h; exact ⟨fun a => this ▸ a, by simp only [this]⟩) (by decide +kernel) (by decide +kernel)
  exact L.pick 5699 (fun _ => rfl) (fun v hv => seq_id H.setup hv (.inl rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) .nil

theorem seq_outE (hn : n ≤ (H.runs t).length) (past : H.Past t n) : H.Local t n [(6458, 6479)] (fun v => v 7308 < B k * 32) fun v => [(7351, v 7308 / 32)] := by
  have G := known_ratios hn past
  have cl : closed [(6458, 6479)] [(6457, 6458)] = true := by decide +kernel
  have st : ([7308].all fun y => Nat.blt y regs && (defsOf y).all fun q => !inS [(6458, 6479)] q) = true := by decide +kernel
  have dep : ∀ v v' : Nat → Nat, (∀ y ∈ [7308], v y = v' y) → v 7308 = v' 7308 := fun v v' h => h _ (by simp)
  have L := (Local.nil (H := H) (t := t) (n := n) (I := [(6458, 6479)]) (C := fun v => v 7308 < B k * 32)).self hn 7308 rfl
  have L := L.alu hn G cl _ st 6458 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by have := dep v v' h; exact ⟨fun a => this ▸ a, by simp only [this]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn G cl _ st 6459 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by have := dep v v' h; exact ⟨fun a => this ▸ a, by simp only [this]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn G cl _ st 6460 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by have := dep v v' h; exact ⟨fun a => this ▸ a, by simp only [this]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn G cl _ st 6461 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by have := dep v v' h; exact ⟨fun a => this ▸ a, by simp only [this]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn G cl _ st 6462 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by have := dep v v' h; exact ⟨fun a => this ▸ a, by simp only [this]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn G cl _ st 6463 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by have := dep v v' h; exact ⟨fun a => this ▸ a, by simp only [this]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn G cl _ st 6465 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by have := dep v v' h; exact ⟨fun a => this ▸ a, by simp only [this]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn G cl _ st 6466 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by have := dep v v' h; exact ⟨fun a => this ▸ a, by simp only [this]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn G cl _ st 6467 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by have := dep v v' h; exact ⟨fun a => this ▸ a, by simp only [this]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn G cl _ st 6468 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by have := dep v v' h; exact ⟨fun a => this ▸ a, by simp only [this]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn G cl _ st 6469 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by have := dep v v' h; exact ⟨fun a => this ▸ a, by simp only [this]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn G cl _ st 6470 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by have := dep v v' h; exact ⟨fun a => this ▸ a, by simp only [this]⟩) (by decide +kernel) (by decide +kernel)
  exact L.pick 7351 (fun _ => rfl) (fun v hv => seq_id H.setup hv (.inr rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) .nil

theorem seq_outR (hn : n ≤ (H.runs t).length) (past : H.Past t n) : H.Local t n [(7500, 7515)] (fun v => v 7308 < B k * 32) fun v => [(7351, v 7308 / 32)] := by
  have G := known_ratios hn past
  have cl : closed [(7500, 7515)] [(7499, 7500)] = true := by decide +kernel
  have st : ([7308].all fun y => Nat.blt y regs && (defsOf y).all fun q => !inS [(7500, 7515)] q) = true := by decide +kernel
  have dep : ∀ v v' : Nat → Nat, (∀ y ∈ [7308], v y = v' y) → v 7308 = v' 7308 := fun v v' h => h _ (by simp)
  have L := (Local.nil (H := H) (t := t) (n := n) (I := [(7500, 7515)]) (C := fun v => v 7308 < B k * 32)).self hn 7308 rfl
  have L := L.alu hn G cl _ st 7501 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by have := dep v v' h; exact ⟨fun a => this ▸ a, by simp only [this]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn G cl _ st 7502 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by have := dep v v' h; exact ⟨fun a => this ▸ a, by simp only [this]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn G cl _ st 7503 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by have := dep v v' h; exact ⟨fun a => this ▸ a, by simp only [this]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn G cl _ st 7504 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by have := dep v v' h; exact ⟨fun a => this ▸ a, by simp only [this]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn G cl _ st 7505 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by have := dep v v' h; exact ⟨fun a => this ▸ a, by simp only [this]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn G cl _ st 7508 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by have := dep v v' h; exact ⟨fun a => this ▸ a, by simp only [this]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn G cl _ st 7509 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by have := dep v v' h; exact ⟨fun a => this ▸ a, by simp only [this]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn G cl _ st 7510 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by have := dep v v' h; exact ⟨fun a => this ▸ a, by simp only [this]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn G cl _ st 7511 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by have := dep v v' h; exact ⟨fun a => this ▸ a, by simp only [this]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn G cl _ st 7512 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by have := dep v v' h; exact ⟨fun a => this ▸ a, by simp only [this]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn G cl _ st 7513 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by have := dep v v' h; exact ⟨fun a => this ▸ a, by simp only [this]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn G cl _ st 7514 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by have := dep v v' h; exact ⟨fun a => this ▸ a, by simp only [this]⟩) (by decide +kernel) (by decide +kernel)
  exact L.pick 7351 (fun _ => rfl) (fun v hv => seq_id H.setup hv (.inl rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) .nil

end History
end Lachesis.GatedDelta
