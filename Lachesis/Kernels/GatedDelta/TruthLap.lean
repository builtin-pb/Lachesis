import Kernels.GatedDelta.TruthReads

/-! # The laps of the warps that edit maps

Every task has rows, so no lap is cut short, and a map is published once in it. -/

namespace Lachesis.GatedDelta
open Front Flow Warp

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded}

/-- A prompt has a pair of chunks. -/
theorem some_rows (h : Setup k d) {b n a u s r l t e c i o z : Nat} (hb : b < B k) (e0 : n = AluOp.apply (.sub 32) [start k (b + 1), start k b])
    (e1 : a = AluOp.apply (.shr 32 true) [n, 31]) (e2 : u = AluOp.apply (.shr 32 false) [a, 25]) (e3 : s = AluOp.apply (.add 32) [n, u]) (e4 : r = AluOp.apply (.shr 32 true) [s, 7])
    (e5 : l = AluOp.apply (.and 32) [s, 4294967168]) (e6 : t = AluOp.apply (.setp .ne 32 false) [n, l]) (e7 : e = AluOp.apply (.setp .gt 32 true) [n, 4294967295]) (e8 : c = AluOp.apply (.and 1) [e, t])
    (e9 : i = AluOp.apply .selp [1, 0, c]) (e10 : o = AluOp.apply (.add 32) [r, i]) (e11 : z = AluOp.apply (.setp .lt 32 true) [o, 1]) : z = 0 := by
  have h1 := h.rows_pos hb
  have h2 := h.rows_le hb
  have h3 := h.total_le
  rw [h.rowCount hb] at e0
  obtain ⟨-, -, -, ho⟩ := ceil_count (p := 7) (n := n) (by omega) (.inr rfl) e1 e2 e3 e4 e5 e6 e7 e8 e9 e10
  have hn : n = rows k b := e0
  have ho' : o = (n + 127) / 128 := ho
  rw [e11, a_lts, signed_nat (by omega), signed_nat (by decide), ind_zero (by omega)]

namespace History
variable {H : History k d} {t : Thread k} {n : Nat}

theorem load_goes (hn : n ≤ (H.runs t).length) : H.Local t n [(5397, 5410)] (fun v => ∃ s < B k, v 6486 = start k s ∧ v 6487 = start k (s + 1)) fun v => [(6500, 0)] := by
  have cl : closed [(5397, 5410)] [(5396, 5397)] = true := by decide +kernel
  have st : ([6486, 6487].all fun y => Nat.blt y regs && (defsOf y).all fun q => !inS [(5397, 5410)] q) = true := by decide +kernel
  have dep : ∀ v v' : Nat → Nat, (∀ y ∈ [6486, 6487], v y = v' y) → v 6486 = v' 6486 ∧ v 6487 = v' 6487 := fun v v' h => ⟨h _ (by simp), h _ (by simp)⟩
  have L := ((Local.nil (H := H) (t := t) (n := n) (I := [(5397, 5410)]) (C := fun v => ∃ s < B k, v 6486 = start k s ∧ v 6487 = start k (s + 1))).self hn 6486 rfl).self hn 6487 rfl
  have L := L.alu hn (K0 := []) Known.nil cl _ st 5397 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by obtain ⟨h1, h2⟩ := dep v v' h; exact ⟨fun a => h1 ▸ h2 ▸ a, by simp only [h1, h2]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn (K0 := []) Known.nil cl _ st 5398 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by obtain ⟨h1, h2⟩ := dep v v' h; exact ⟨fun a => h1 ▸ h2 ▸ a, by simp only [h1, h2]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn (K0 := []) Known.nil cl _ st 5399 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by obtain ⟨h1, h2⟩ := dep v v' h; exact ⟨fun a => h1 ▸ h2 ▸ a, by simp only [h1, h2]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn (K0 := []) Known.nil cl _ st 5400 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by obtain ⟨h1, h2⟩ := dep v v' h; exact ⟨fun a => h1 ▸ h2 ▸ a, by simp only [h1, h2]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn (K0 := []) Known.nil cl _ st 5401 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by obtain ⟨h1, h2⟩ := dep v v' h; exact ⟨fun a => h1 ▸ h2 ▸ a, by simp only [h1, h2]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn (K0 := []) Known.nil cl _ st 5402 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by obtain ⟨h1, h2⟩ := dep v v' h; exact ⟨fun a => h1 ▸ h2 ▸ a, by simp only [h1, h2]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn (K0 := []) Known.nil cl _ st 5403 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by obtain ⟨h1, h2⟩ := dep v v' h; exact ⟨fun a => h1 ▸ h2 ▸ a, by simp only [h1, h2]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn (K0 := []) Known.nil cl _ st 5404 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by obtain ⟨h1, h2⟩ := dep v v' h; exact ⟨fun a => h1 ▸ h2 ▸ a, by simp only [h1, h2]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn (K0 := []) Known.nil cl _ st 5405 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by obtain ⟨h1, h2⟩ := dep v v' h; exact ⟨fun a => h1 ▸ h2 ▸ a, by simp only [h1, h2]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn (K0 := []) Known.nil cl _ st 5406 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by obtain ⟨h1, h2⟩ := dep v v' h; exact ⟨fun a => h1 ▸ h2 ▸ a, by simp only [h1, h2]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn (K0 := []) Known.nil cl _ st 5407 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by obtain ⟨h1, h2⟩ := dep v v' h; exact ⟨fun a => h1 ▸ h2 ▸ a, by simp only [h1, h2]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn (K0 := []) Known.nil cl _ st 5409 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by obtain ⟨h1, h2⟩ := dep v v' h; exact ⟨fun a => h1 ▸ h2 ▸ a, by simp only [h1, h2]⟩) (by decide +kernel) (by decide +kernel)
  exact L.pick 6500 (fun _ => rfl) (fun v hv => by
    obtain ⟨s, h1, h2, h3⟩ := hv
    simp only [h2, h3]
    exact some_rows H.setup h1 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) .nil

theorem out_goes (hn : n ≤ (H.runs t).length) : H.Local t n [(6486, 6498)] (fun v => ∃ s < B k, v 7361 = start k s ∧ v 7363 = start k (s + 1)) fun v => [(7376, 0)] := by
  have cl : closed [(6486, 6498)] [(6485, 6486)] = true := by decide +kernel
  have st : ([7361, 7363].all fun y => Nat.blt y regs && (defsOf y).all fun q => !inS [(6486, 6498)] q) = true := by decide +kernel
  have dep : ∀ v v' : Nat → Nat, (∀ y ∈ [7361, 7363], v y = v' y) → v 7361 = v' 7361 ∧ v 7363 = v' 7363 := fun v v' h => ⟨h _ (by simp), h _ (by simp)⟩
  have L := ((Local.nil (H := H) (t := t) (n := n) (I := [(6486, 6498)]) (C := fun v => ∃ s < B k, v 7361 = start k s ∧ v 7363 = start k (s + 1))).self hn 7361 rfl).self hn 7363 rfl
  have L := L.alu hn (K0 := []) Known.nil cl _ st 6486 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by obtain ⟨h1, h2⟩ := dep v v' h; exact ⟨fun a => h1 ▸ h2 ▸ a, by simp only [h1, h2]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn (K0 := []) Known.nil cl _ st 6487 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by obtain ⟨h1, h2⟩ := dep v v' h; exact ⟨fun a => h1 ▸ h2 ▸ a, by simp only [h1, h2]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn (K0 := []) Known.nil cl _ st 6488 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by obtain ⟨h1, h2⟩ := dep v v' h; exact ⟨fun a => h1 ▸ h2 ▸ a, by simp only [h1, h2]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn (K0 := []) Known.nil cl _ st 6489 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by obtain ⟨h1, h2⟩ := dep v v' h; exact ⟨fun a => h1 ▸ h2 ▸ a, by simp only [h1, h2]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn (K0 := []) Known.nil cl _ st 6490 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by obtain ⟨h1, h2⟩ := dep v v' h; exact ⟨fun a => h1 ▸ h2 ▸ a, by simp only [h1, h2]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn (K0 := []) Known.nil cl _ st 6491 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by obtain ⟨h1, h2⟩ := dep v v' h; exact ⟨fun a => h1 ▸ h2 ▸ a, by simp only [h1, h2]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn (K0 := []) Known.nil cl _ st 6492 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by obtain ⟨h1, h2⟩ := dep v v' h; exact ⟨fun a => h1 ▸ h2 ▸ a, by simp only [h1, h2]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn (K0 := []) Known.nil cl _ st 6493 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by obtain ⟨h1, h2⟩ := dep v v' h; exact ⟨fun a => h1 ▸ h2 ▸ a, by simp only [h1, h2]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn (K0 := []) Known.nil cl _ st 6494 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by obtain ⟨h1, h2⟩ := dep v v' h; exact ⟨fun a => h1 ▸ h2 ▸ a, by simp only [h1, h2]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn (K0 := []) Known.nil cl _ st 6495 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by obtain ⟨h1, h2⟩ := dep v v' h; exact ⟨fun a => h1 ▸ h2 ▸ a, by simp only [h1, h2]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn (K0 := []) Known.nil cl _ st 6496 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by obtain ⟨h1, h2⟩ := dep v v' h; exact ⟨fun a => h1 ▸ h2 ▸ a, by simp only [h1, h2]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn (K0 := []) Known.nil cl _ st 6497 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by obtain ⟨h1, h2⟩ := dep v v' h; exact ⟨fun a => h1 ▸ h2 ▸ a, by simp only [h1, h2]⟩) (by decide +kernel) (by decide +kernel)
  exact L.pick 7376 (fun _ => rfl) (fun v hv => by
    obtain ⟨s, h1, h2, h3⟩ := hv
    simp only [h2, h3]
    exact some_rows H.setup h1 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) .nil

/-- The rows of the task at hand, in the loader's registers. -/
theorem load_rows (hn : n ≤ (H.runs t).length) (past : H.Past t n) {i : Nat} (hi : i ≤ n) (hp : (H.st t i).pc < Site.length) (hI : inS [(5397, 6340)] (H.st t i).pc = true) :
    ∃ v, (H.st t i).regs 103 = some v ∧ v < B k * 32 ∧ (H.st t i).regs 6486 = some (start k (v / 32)) ∧ (H.st t i).regs 6487 = some (start k (v / 32 + 1)) := by
  have T := H.st_tape t
  have A : ∀ {i}, i ≤ n → (H.st t i).pc < Site.length → inS [(5396, 5396)] (H.st t i).pc = true → ∃ v, (H.st t i).regs 103 = some v ∧ (H.st t i).regs 6486 = some (start k (v / 32)) :=
    T.hold H.setup (I := [(5396, 5396)]) (X := [(5395, 5396)]) (by decide +kernel) [103, 6486] [] (by decide +kernel) hn (fun f => ∃ v, f 103 = some v ∧ f 6486 = some (start k (v / 32)))
    (fun h ⟨v, a, b⟩ => ⟨v, (h 103 (by simp)).trans a, (h 6486 (by simp)).trans b⟩) (fun h => by simp [inS] at h)
    (fun {i r} hi hr hx => by
      simp only [List.mem_singleton, Prod.mk.injEq] at hx
      obtain ⟨v, h1, h2, h3⟩ := lists_right hn past (pl := 5395) (x := 6486) (tk := 103) (y := .cu) (o := 0) (by simp [lists]) hi hr hx.1
      exact ⟨v, by rw [(T.went H.setup hr).keep 103 (by rw [hx.1]; decide +kernel)]; exact h1, h3⟩) (by simp)
  exact T.hold H.setup (I := [(5397, 6340)]) (X := [(5396, 5397)]) (by decide +kernel) [103, 6486, 6487] [] (by decide +kernel) hn
    (fun f => ∃ v, f 103 = some v ∧ v < B k * 32 ∧ f 6486 = some (start k (v / 32)) ∧ f 6487 = some (start k (v / 32 + 1)))
    (fun h ⟨v, a, b, c, e⟩ => ⟨v, (h 103 (by simp)).trans a, b, (h 6486 (by simp)).trans c, (h 6487 (by simp)).trans e⟩) (fun h => by simp [inS] at h)
    (fun {i r} hi hr hx => by
      simp only [List.mem_singleton, Prod.mk.injEq] at hx
      obtain ⟨v, h1, h2, h3⟩ := lists_right hn past (pl := 5396) (x := 6487) (tk := 103) (y := .cu) (o := 1) (by simp [lists]) hi hr hx.1
      obtain ⟨v', a, b⟩ := A hi.le (T.lt H.setup hr) (by rw [hx.1]; rfl)
      rw [h1, Option.some.injEq] at a; subst a
      have k1 := (T.went H.setup hr).keep 103 (by rw [hx.1]; decide +kernel)
      have k2 := (T.went H.setup hr).keep 6486 (by rw [hx.1]; decide +kernel)
      exact ⟨v, k1.trans h1, h2, k2.trans b, h3⟩) (by simp) hi hp hI

/-- What the shuffles of the counts give. -/
theorem out_shfl (hw : wp t = 11) (hn : n ≤ (H.runs t).length) (past : H.Past t n) {i : Nat} (hi : i < n) {p x q a : Nat} (hp : (H.st t i).pc = p) (h2 : p = 6484 ∨ p = 6485) (hl : line p = (none, .shfl .idx x q (.reg a) (.imm 0) (.imm 31) (.imm full))) (ne : x ≠ q) :
    ∃ v, (H.st t i).regs 7308 = some v ∧ v < B k * 32 ∧ (p = 6484 → (H.st t (i + 1)).regs x = some (start k (v / 32) % 2 ^ 32)) ∧ (p = 6485 → (H.st t (i + 1)).regs x = some (start k (v / 32 + 1) % 2 ^ 32)) := by
  subst hp
  have hr := List.getElem?_eq_getElem (l := H.runs t) (i := i) (by omega)
  have T := H.st_tape t
  have he : easy (line (H.st t i).pc).2 = true := by rcases h2 with h | h <;> rw [h] <;> rfl
  have hmt : (line (H.st t i).pc).2.mask.isSome := by rcases h2 with h | h <;> rw [h] <;> rfl
  have hf := H.out_well hw past i hi _ hr hmt
  obtain ⟨u, j, v, s, u1, u2, u3, u4, u5, u6, u7, u8, u9⟩ := H.shfl hr hf hl ne
  have hj := (List.getElem?_eq_some_iff.1 u4).1
  have pu := H.shfl_past hr (past i hi) he hf u1 u2 u4 u5 u6
  have hmu : (line (H.st u j).pc).2.mask.isSome := by rw [u7]; exact hmt
  have g := (H.out_agree hw u1 u2 (I := i) (I' := j) (by omega) hj (past.mono hi.le) pu hmt hmu u6.symm).1
  have hI : inS [(6484, 6485)] (H.st t i).pc = true := by rcases h2 with h | h <;> rw [h] <;> rfl
  have hlt := T.lt H.setup hr
  obtain ⟨w, a1, a2, -⟩ := H.count_at hn past hi.le hlt hI
  obtain ⟨w', b1, -, b2, b3⟩ := H.count_at hj.le pu le_rfl (u7 ▸ hlt) (u7 ▸ hI)
  have := g.1.same 7308 (by decide +kernel)
  rw [a1, b1, Option.some.injEq] at this; subst this
  refine ⟨w, a1, a2, fun h => ?_, fun h => ?_⟩
  · have e : a = 7359 := by have h' : line 6484 = (none, .shfl .idx 7361 7362 (.reg 7359) (.imm 0) (.imm 31) (.imm full)) := rfl; rw [h, h'] at hl; cases hl; rfl
    subst e
    have := (b2 (by rw [u7, h]; decide +kernel)).symm.trans u8
    rw [u9, ← Option.some.inj this]
  · have e : a = 7360 := by have h' : line 6485 = (none, .shfl .idx 7363 7364 (.reg 7360) (.imm 0) (.imm 31) (.imm full)) := rfl; rw [h, h'] at hl; cases hl; rfl
    subst e
    rw [u9, ← Option.some.inj (b3.symm.trans u8)]

theorem start_mod (h : Setup k d) {b : Nat} (hb : b ≤ B k) : start k b % 2 ^ 32 = start k b := Nat.mod_eq_of_lt (by have := h.start_le hb; have := h.total_le; omega)

theorem out_rows (hn : n ≤ (H.runs t).length) (past : H.Past t n) {i : Nat} (hi : i ≤ n) (hp : (H.st t i).pc < Site.length) (hI : inS [(6486, 7498)] (H.st t i).pc = true) :
    ∃ v, (H.st t i).regs 7308 = some v ∧ v < B k * 32 ∧ (H.st t i).regs 7361 = some (start k (v / 32)) ∧ (H.st t i).regs 7363 = some (start k (v / 32 + 1)) := by
  have hw := at_out hn past hi (by rw [inS_iff] at hI ⊢; simp at hI ⊢; omega)
  have T := H.st_tape t
  have A : ∀ {i}, i ≤ n → (H.st t i).pc < Site.length → inS [(6485, 6485)] (H.st t i).pc = true → ∃ v, (H.st t i).regs 7308 = some v ∧ (H.st t i).regs 7361 = some (start k (v / 32)) :=
    T.hold H.setup (I := [(6485, 6485)]) (X := [(6484, 6485)]) (by decide +kernel) [7308, 7361] [] (by decide +kernel) hn (fun f => ∃ v, f 7308 = some v ∧ f 7361 = some (start k (v / 32)))
    (fun h ⟨v, a, b⟩ => ⟨v, (h 7308 (by simp)).trans a, (h 7361 (by simp)).trans b⟩) (fun h => by simp [inS] at h)
    (fun {i r} hi hr hx => by
      simp only [List.mem_singleton, Prod.mk.injEq] at hx
      obtain ⟨v, h1, h2, h3, -⟩ := out_shfl hw hn past hi hx.1 (.inl rfl) (x := 7361) (q := 7362) (a := 7359) rfl (by decide)
      exact ⟨v, by rw [(T.went H.setup hr).keep 7308 (by rw [hx.1]; decide +kernel)]; exact h1, by rw [h3 rfl, start_mod H.setup (by omega)]⟩) (by simp)
  exact T.hold H.setup (I := [(6486, 7498)]) (X := [(6485, 6486)]) (by decide +kernel) [7308, 7361, 7363] [] (by decide +kernel) hn
    (fun f => ∃ v, f 7308 = some v ∧ v < B k * 32 ∧ f 7361 = some (start k (v / 32)) ∧ f 7363 = some (start k (v / 32 + 1)))
    (fun h ⟨v, a, b, c, e⟩ => ⟨v, (h 7308 (by simp)).trans a, b, (h 7361 (by simp)).trans c, (h 7363 (by simp)).trans e⟩) (fun h => by simp [inS] at h)
    (fun {i r} hi hr hx => by
      simp only [List.mem_singleton, Prod.mk.injEq] at hx
      obtain ⟨v, h1, h2, -, h3⟩ := out_shfl hw hn past hi hx.1 (.inr rfl) (x := 7363) (q := 7364) (a := 7360) rfl (by decide)
      obtain ⟨v', a, b⟩ := A hi.le (T.lt H.setup hr) (by rw [hx.1]; rfl)
      rw [h1, Option.some.injEq] at a; subst a
      have k1 := (T.went H.setup hr).keep 7308 (by rw [hx.1]; decide +kernel)
      have k2 := (T.went H.setup hr).keep 7361 (by rw [hx.1]; decide +kernel)
      exact ⟨v, k1.trans h1, h2, k2.trans b, by rw [h3 rfl, start_mod H.setup (by omega)]⟩) (by simp) hi hp hI

end History
end Lachesis.GatedDelta
