import Kernels.GatedDelta.TruthTurn

/-! # A page is copied under a map that was acquired in its lap

The loader acquires each map with the first page of a task and skips that at the later ones. -/

namespace Lachesis.GatedDelta
open Front Flow Warp

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded}

/-- A prompt has a chunk. -/
theorem one_chunk (h : Setup k d) {b n a u s r l t e c i o z : Nat} (hb : b < B k) (e0 : n = AluOp.apply (.sub 32) [start k (b + 1), start k b])
    (e1 : a = AluOp.apply (.shr 32 true) [n, 31]) (e2 : u = AluOp.apply (.shr 32 false) [a, 26]) (e3 : s = AluOp.apply (.add 32) [n, u]) (e4 : r = AluOp.apply (.shr 32 true) [s, 6])
    (e5 : l = AluOp.apply (.and 32) [s, 4294967232]) (e6 : t = AluOp.apply (.setp .ne 32 false) [n, l]) (e7 : e = AluOp.apply (.setp .gt 32 true) [n, 4294967295]) (e8 : c = AluOp.apply (.and 1) [e, t])
    (e9 : i = AluOp.apply .selp [1, 0, c]) (e10 : o = AluOp.apply (.add 32) [r, i]) (e11 : z = AluOp.apply (.setp .lt 32 true) [o, 2]) (hz : z ≠ 0) : o = 1 := by
  have h1 := h.rows_pos hb
  have h2 := h.rows_le hb
  have h3 := h.total_le
  rw [h.rowCount hb] at e0
  obtain ⟨-, -, -, ho⟩ := ceil_count (p := 6) (n := n) (by omega) (.inl rfl) e1 e2 e3 e4 e5 e6 e7 e8 e9 e10
  have hn : n = rows k b := e0
  have ho' : o = (n + 63) / 64 := ho
  by_contra hc
  rw [e11, a_lts, signed_nat (by omega), signed_nat (by decide), ind_zero (by omega)] at hz
  exact hz rfl

namespace History
variable {H : History k d} {t : Thread k} {n : Nat}

/-- The way past the pages, where the prompt has one chunk only. -/
theorem one_goes (hn : n ≤ (H.runs t).length) (past : H.Past t n) {i : Nat} {r : Rec} (hi : i < n) (hr : (H.runs t)[i]? = some r) (hp : (H.st t i).pc = 5493) (hq : (H.st t (i + 1)).pc = 5858) : (H.st t (i + 1)).regs 6541 = some 1 := by
  have cl : closed [(5397, 5493)] [(5396, 5397)] = true := by decide +kernel
  have st : ([6486, 6487].all fun y => Nat.blt y regs && (defsOf y).all fun q => !inS [(5397, 5493)] q) = true := by decide +kernel
  have dep : ∀ v v' : Nat → Nat, (∀ y ∈ [6486, 6487], v y = v' y) → v 6486 = v' 6486 ∧ v 6487 = v' 6487 := fun v v' h => ⟨h _ (by simp), h _ (by simp)⟩
  have L := ((Local.nil (H := H) (t := t) (n := n) (I := [(5397, 5493)]) (C := fun _ => True)).self hn 6486 rfl).self hn 6487 rfl
  have L := L.alu hn (K0 := []) Known.nil cl _ st 5397 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by obtain ⟨h1, h2⟩ := dep v v' h; exact ⟨id, by simp only [h1, h2]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn (K0 := []) Known.nil cl _ st 5404 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by obtain ⟨h1, h2⟩ := dep v v' h; exact ⟨id, by simp only [h1, h2]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn (K0 := []) Known.nil cl _ st 5478 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by obtain ⟨h1, h2⟩ := dep v v' h; exact ⟨id, by simp only [h1, h2]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn (K0 := []) Known.nil cl _ st 5479 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by obtain ⟨h1, h2⟩ := dep v v' h; exact ⟨id, by simp only [h1, h2]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn (K0 := []) Known.nil cl _ st 5480 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by obtain ⟨h1, h2⟩ := dep v v' h; exact ⟨id, by simp only [h1, h2]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn (K0 := []) Known.nil cl _ st 5481 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by obtain ⟨h1, h2⟩ := dep v v' h; exact ⟨id, by simp only [h1, h2]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn (K0 := []) Known.nil cl _ st 5482 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by obtain ⟨h1, h2⟩ := dep v v' h; exact ⟨id, by simp only [h1, h2]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn (K0 := []) Known.nil cl _ st 5483 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by obtain ⟨h1, h2⟩ := dep v v' h; exact ⟨id, by simp only [h1, h2]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn (K0 := []) Known.nil cl _ st 5484 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by obtain ⟨h1, h2⟩ := dep v v' h; exact ⟨id, by simp only [h1, h2]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn (K0 := []) Known.nil cl _ st 5485 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by obtain ⟨h1, h2⟩ := dep v v' h; exact ⟨id, by simp only [h1, h2]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn (K0 := []) Known.nil cl _ st 5486 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by obtain ⟨h1, h2⟩ := dep v v' h; exact ⟨id, by simp only [h1, h2]⟩) (by decide +kernel) (by decide +kernel)
  have L := L.alu hn (K0 := []) Known.nil cl _ st 5492 rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => by obtain ⟨h1, h2⟩ := dep v v' h; exact ⟨id, by simp only [h1, h2]⟩) (by decide +kernel) (by decide +kernel)
  have T := H.st_tape t
  have hlt := T.lt H.setup hr
  obtain ⟨v, -, a, b, c⟩ := load_rows hn past hi.le hlt (by rw [hp]; rfl)
  have h1 := L i hi.le hlt (by rw [hp]; rfl) trivial _ (List.mem_cons_self ..) (by rw [hp]; show inS (spanOf 6547) 5493 = true; decide +kernel)
  have h2 := L i hi.le hlt (by rw [hp]; rfl) trivial _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (by rw [hp]; show inS (spanOf 6541) 5493 = true; decide +kernel)
  have b1 := branch hr hp rfl h1
  rw [b1.2, h2]
  congr 1
  have hz := b1.1
  rw [hq] at hz
  have e1 : H.num t i 6486 = start k (v / 32) := by simp only [num, b, Option.getD_some]
  have e2 : H.num t i 6487 = start k (v / 32 + 1) := by simp only [num, c, Option.getD_some]
  refine one_chunk H.setup (b := v / 32) (by omega) (by simp only [e1, e2]) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl fun h0 => ?_
  simp only at hz
  rw [h0] at hz; simp at hz

/-- The lines at which the loader acquires map `j`. -/
def acquires (j : Nat) : List Nat := match j with
  | 0 => [5556, 5789, 5915] | 1 => [5518, 5756, 5875] | 2 => [5594, 5823, 5955] | _ => []

/-- Since a line that acquires map `j` the lane has not left the lap. -/
def Acquired (H : History k d) (t : Thread k) (j i : Nat) : Prop := ∃ a < i, (H.st t a).pc ∈ acquires j ∧ ∀ m, a ≤ m → m ≤ i → inS [(5477, 6341)] (H.st t m).pc = true

theorem Acquired.next {j i : Nat} (h : H.Acquired t j i) (hq : inS [(5477, 6341)] (H.st t (i + 1)).pc = true) : H.Acquired t j (i + 1) := by
  obtain ⟨a, h1, h2, h3⟩ := h
  refine ⟨a, by omega, h2, fun m h4 h5 => ?_⟩
  rcases h5.lt_or_eq with h | rfl
  · exact h3 m h4 (by omega)
  · exact hq

theorem guard_zero {p q c x : Nat} {i : Nat} {r : Rec} (hr : (H.runs t)[i]? = some r) (hp : (H.st t i).pc = p) (hl : line p = (some (c, true), .bra q)) (hv : (H.st t i).regs c = some (AluOp.apply (.setp .ne 32 false) [x, x])) :
    (H.st t (i + 1)).pc = p + 1 := by
  have := falls hr hp hl (by rw [hv, a_ne, ind_zero (by simp)])
  rw [this, hp]

/-- **What is acquired**: behind the acquire with a task's first page, all along. -/
theorem acquired (hn : n ≤ (H.runs t).length) (past : H.Past t n) {j g1 a1 g2 a2 g3 a3 : Nat}
    (cw : closed [(5498, a1), (5741, a2)] [(5497, 5498), (5737, 5501), (5740, 5741)] = true) (cv : closed [(5858, a3)] [(5493, 5858), (5740, 5858), (5857, 5858), (5852, 5858)] = true)
    (cs : closed [(a1 + 1, 5740), (a2 + 1, 5857), (a3 + 1, 6336)] [(a1, a1 + 1), (g1, a1 + 1), (a2, a2 + 1), (g2, a2 + 1), (a3, a3 + 1), (g3, a3 + 1)] = true)
    (l1 : line g1 = (some (6567, true), .bra (a1 + 1))) (l2 : line g2 = (some (6766, true), .bra (a2 + 1))) (l3 : line g3 = (some (6859, true), .bra (a3 + 1)))
    (hj : acquires j = [a2, a1, a3] ∨ acquires j = [a1, a2, a3])
    (side : (Nat.ble 5515 g1 && Nat.blt g1 a1 && Nat.ble a1 5594 && Nat.ble 5755 g2 && Nat.blt g2 a2 && Nat.ble a2 5823 && Nat.ble 5873 g3 && Nat.blt g3 a3 && Nat.ble a3 5955 && inS (spanOf 6567) g1 && inS (spanOf 6766) g2 && inS (spanOf 6859) g3) = true) :
    ∀ i ≤ n, (H.st t i).pc < Site.length →
      (inS [(5498, a1), (5741, a2)] (H.st t i).pc = true → (H.st t i).regs 6551 = some 0 ∨ H.Acquired t j i) ∧
      (inS [(5858, a3)] (H.st t i).pc = true → (H.st t i).regs 6541 = some 1 ∨ H.Acquired t j i) ∧
      (inS [(a1 + 1, 5740), (a2 + 1, 5857), (a3 + 1, 6336)] (H.st t i).pc = true → H.Acquired t j i) := by
  have T := H.st_tape t
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at side
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨z1, z2⟩, z3⟩, z4⟩, z5⟩, z6⟩, z7⟩, z8⟩, z9⟩, y1⟩, y2⟩, y3⟩ := side
  have zero : ∀ {i r x}, i < n → (H.runs t)[i]? = some r → (H.st t i).pc = x → (x = 5497 ∨ x = 5499) → (H.st t (i + 1)).regs 6551 = some 0 := fun {i r x} _ hr hp hx => by
    subst hp
    have hc := T.fetch H.setup hr
    have hl : line (H.st t i).pc = (none, .alu .mov 6551 [.imm 0]) := by rcases hx with h | h <;> rw [h] <;> rfl
    rw [hl] at hc
    exact alu_step (o := .mov) (xs := [.imm 0]) (ns := [0]) hc rfl rfl rfl (T.next hr)
  have L1 := ((Local.nil (H := H) (t := t) (n := n) (I := [(5515, 5594)]) (C := fun _ => True)).self hn 6551 rfl).alu hn (K0 := []) Known.nil (X := [(5514, 5515)]) (by decide +kernel) [6551] (by decide +kernel) 5515
    (ns := fun v => [v 6551, 0]) rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => ⟨id, by rw [h 6551 (by simp)]⟩) (by decide +kernel) (by decide +kernel)
  have L2 := ((Local.nil (H := H) (t := t) (n := n) (I := [(5754, 5823)]) (C := fun _ => True)).self hn 6551 rfl).alu hn (K0 := []) Known.nil (X := [(5753, 5754), (5749, 5754)]) (by decide +kernel) [6551] (by decide +kernel) 5754
    (ns := fun v => [v 6551, 0]) rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => ⟨id, by rw [h 6551 (by simp)]⟩) (by decide +kernel) (by decide +kernel)
  have L3 := ((Local.nil (H := H) (t := t) (n := n) (I := [(5872, 5955)]) (C := fun _ => True)).self hn 6541 rfl).alu hn (K0 := []) Known.nil (X := [(5871, 5872)]) (by decide +kernel) [6541] (by decide +kernel) 5872
    (ns := fun v => [v 6541, 1]) rfl (by decide +kernel) (fun _ => rfl) (fun v v' h => ⟨id, by rw [h 6541 (by simp)]⟩) (by decide +kernel) (by decide +kernel)
  have ia : ∀ {p}, p = a1 ∨ p = a2 ∨ p = a3 → p ∈ acquires j := fun h => by rcases hj with e | e <;> rw [e] <;> simp <;> tauto
  intro i
  induction i with
  | zero => intro _ _; rw [T.zero, show (env k d t).start.pc = 0 from rfl]; refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> · simp only [inS_iff, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left] at h; omega
  | succ i ih =>
    intro hi hlt'
    have hr := List.getElem?_eq_getElem (l := H.runs t) (i := i) (by omega)
    have hlt := T.lt H.setup hr
    obtain ⟨iw, iv, is⟩ := ih (by omega) hlt
    have w := T.went H.setup hr
    have hg := w.goes.resolve_right fun h => by rw [h, H.setup.length t] at hlt'; omega
    have lap : ∀ {p}, inS [(5498, a1), (5741, a2)] p = true ∨ inS [(5858, a3)] p = true ∨ inS [(a1 + 1, 5740), (a2 + 1, 5857), (a3 + 1, 6336)] p = true → inS [(5477, 6341)] p = true := fun h => by
      simp only [inS_iff, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left] at h ⊢; omega
    refine ⟨fun hI => ?_, fun hI => ?_, fun hI => ?_⟩
    · have next : H.Acquired t j i → H.Acquired t j (i + 1) := fun h => h.next (lap (.inl hI))
      rcases closed_in cw hlt hg hI with h | h
      · by_cases h9 : (H.st t i).pc = 5499
        · exact .inl (zero (by omega) hr h9 (.inr rfl))
        · refine (iw h).imp (fun h' => ?_) next
          rw [w.keep 6551 fun hm => ?_]; · exact h'
          have := (defs_iff hlt (r := 6551) (by decide)).2 hm
          rw [show defsOf 6551 = [5497, 5499, 5732] by decide +kernel] at this
          simp only [List.mem_cons, List.not_mem_nil, or_false] at this
          simp only [inS_iff, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left] at h; omega
      · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
        rcases h with h | h | h
        · exact .inl (zero (by omega) hr h.1 (.inl rfl))
        · exact .inr (next (is (by rw [h.1]; simp [inS]; omega)))
        · exact .inr (next (is (by rw [h.1]; simp [inS]; omega)))
    · have next : H.Acquired t j i → H.Acquired t j (i + 1) := fun h => h.next (lap (.inr (.inl hI)))
      rcases closed_in cv hlt hg hI with h | h
      · refine (iv h).imp (fun h' => ?_) next
        rw [w.keep 6541 fun hm => ?_]; · exact h'
        have := (defs_iff hlt (r := 6541) (by decide)).2 hm
        rw [show defsOf 6541 = [5486, 6111, 6334] by decide +kernel] at this
        simp only [List.mem_cons, List.not_mem_nil, or_false] at this
        simp only [inS_iff, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left] at h; omega
      · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
        rcases h with h | h | h | h
        · exact .inl (one_goes hn past (by omega) hr h.1 h.2)
        · exact .inr (next (is (by rw [h.1]; simp [inS]; omega)))
        · exact .inr (next (is (by rw [h.1]; simp [inS]; omega)))
        · exact .inr (next (is (by rw [h.1]; simp [inS]; omega)))
    · have next : H.Acquired t j i → H.Acquired t j (i + 1) := fun h => h.next (lap (.inr (.inr hI)))
      have got : ∀ {p}, (H.st t i).pc = p → p = a1 ∨ p = a2 ∨ p = a3 → H.Acquired t j (i + 1) := fun {p} hp h => by
        refine ⟨i, by omega, by rw [hp]; exact ia h, fun m h1 h2 => ?_⟩
        rcases (show m = i ∨ m = i + 1 by omega) with rfl | rfl
        · rw [hp]; simp [inS]; omega
        · exact lap (.inr (.inr hI))
      rcases closed_in cs hlt hg hI with h | h
      · exact next (is h)
      · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
        rcases h with h | h | h | h | h | h
        · exact got h.1 (.inl rfl)
        · refine next ((iw (by rw [h.1]; simp [inS]; omega)).resolve_left fun h' => ?_)
          have h1 := L1 i (by omega) hlt (by rw [h.1]; simp [inS]; omega) trivial _ (List.mem_cons_self ..) (by rw [h.1]; exact y1)
          simp only [num, h', Option.getD_some] at h1
          have := guard_zero hr h.1 l1 h1
          omega
        · exact got h.1 (.inr (.inl rfl))
        · refine next ((iw (by rw [h.1]; simp [inS]; omega)).resolve_left fun h' => ?_)
          have h1 := L2 i (by omega) hlt (by rw [h.1]; simp [inS]; omega) trivial _ (List.mem_cons_self ..) (by rw [h.1]; exact y2)
          simp only [num, h', Option.getD_some] at h1
          have := guard_zero hr h.1 l2 h1
          omega
        · exact got h.1 (.inr (.inr rfl))
        · refine next ((iv (by rw [h.1]; simp [inS]; omega)).resolve_left fun h' => ?_)
          have h1 := L3 i (by omega) hlt (by rw [h.1]; simp [inS]; omega) trivial _ (List.mem_cons_self ..) (by rw [h.1]; exact y3)
          simp only [num, h', Option.getD_some] at h1
          have := guard_zero hr h.1 l3 h1
          omega

theorem acquired_all (hn : n ≤ (H.runs t).length) (past : H.Past t n) {i : Nat} (hi : i ≤ n) (hp : (H.st t i).pc < Site.length) :
    (inS [(5557, 5740), (5790, 5857), (5916, 6336)] (H.st t i).pc = true → H.Acquired t 0 i) ∧ (inS [(5519, 5740), (5757, 5857), (5876, 6336)] (H.st t i).pc = true → H.Acquired t 1 i) ∧
      (inS [(5595, 5740), (5824, 5857), (5956, 6336)] (H.st t i).pc = true → H.Acquired t 2 i) :=
  ⟨(acquired hn past (j := 0) (g1 := 5555) (a1 := 5556) (g2 := 5788) (a2 := 5789) (g3 := 5914) (a3 := 5915) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl rfl rfl (.inr rfl) (by decide +kernel) i hi hp).2.2,
    (acquired hn past (j := 1) (g1 := 5516) (a1 := 5518) (g2 := 5755) (a2 := 5756) (g3 := 5873) (a3 := 5875) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl rfl rfl (.inr rfl) (by decide +kernel) i hi hp).2.2,
    (acquired hn past (j := 2) (g1 := 5592) (a1 := 5594) (g2 := 5821) (a2 := 5823) (g3 := 5953) (a3 := 5955) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl rfl rfl (.inr rfl) (by decide +kernel) i hi hp).2.2⟩

end History
end Lachesis.GatedDelta
