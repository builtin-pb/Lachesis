import Kernels.GatedDelta.TruthWord

/-! # The task counters

In the body of its loop the counter of every warp stays below the number of tasks. -/

namespace Lachesis.GatedDelta
open Front Flow Warp

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded}

/-- The number of tasks, wherever it was loaded; the grid; the block. -/
def tiles (t : Thread k) : Regs := [(1, t.1.val), (298, k.nctas), (2378, k.nctas), (5656, k.nctas), (5657, 1), (6372, k.nctas), (6373, 1), (7225, k.nctas), (7226, 1), (8375, k.nctas), (8376, 1),
      (295, B k * 32), (457, B k * 32), (2309, B k * 32), (4916, B k * 32), (4938, B k * 32), (5680, B k * 32), (5701, B k * 32), (6397, B k * 32), (6457, B k * 32), (6483, B k * 32), (7307, B k * 32), (7333, B k * 32), (7355, B k * 32)]

namespace History
variable {H : History k d} {t : Thread k} {n : Nat}

theorem known_tiles (hn : n ≤ (H.runs t).length) (past : H.Past t n) :
    H.Known t n (tiles t) := by
  have h := ((((Known.nil (H := H) (t := t) (n := n)).own hn 1 t.1.val rfl rfl (by decide +kernel)).own hn 2 k.nctas rfl rfl (by decide +kernel)).own hn 3 1 rfl rfl (by decide +kernel)).own hn 4 1 rfl rfl (by decide +kernel)
  have e : AluOp.apply (.mulLo 32) [k.nctas, 1] = k.nctas := by have := H.setup.nctas; rw [a_mul]; omega
  have e' : AluOp.apply (.mulLo 32) [1, k.nctas] = k.nctas := by have := H.setup.nctas; rw [a_mul]; omega
  have f := (tasks_total H.setup).1
  have a1 := ((h.alu hn 75 rfl (by decide +kernel) rfl (by decide +kernel)).alu hn 76 rfl (by decide +kernel) rfl (by decide +kernel)).alu hn 77 rfl (by decide +kernel) rfl (by decide +kernel)
  have b1 := (a1.alu hn 368 rfl (by decide +kernel) rfl (by decide +kernel)).alu hn 369 rfl (by decide +kernel) rfl (by decide +kernel)
  have b2 := ((a1.alu hn 2215 rfl (by decide +kernel) rfl (by decide +kernel)).alu hn 2216 rfl (by decide +kernel) rfl (by decide +kernel)).alu hn 2217 rfl (by decide +kernel) rfl (by decide +kernel)
  have b3 := (((h.alu hn 4573 rfl (by decide +kernel) rfl (by decide +kernel)).alu hn 4574 rfl (by decide +kernel) rfl (by decide +kernel)).alu hn 4575 rfl (by decide +kernel) rfl (by decide +kernel)).alu hn 4576 rfl (by decide +kernel) rfl (by decide +kernel)
  have b4 := (((h.alu hn 5275 rfl (by decide +kernel) rfl (by decide +kernel)).alu hn 5276 rfl (by decide +kernel) rfl (by decide +kernel)).alu hn 5277 rfl (by decide +kernel) rfl (by decide +kernel)).alu hn 5278 rfl (by decide +kernel) rfl (by decide +kernel)
  have b5 := (((h.alu hn 6337 rfl (by decide +kernel) rfl (by decide +kernel)).alu hn 6338 rfl (by decide +kernel) rfl (by decide +kernel)).alu hn 6339 rfl (by decide +kernel) rfl (by decide +kernel)).alu hn 6340 rfl (by decide +kernel) rfl (by decide +kernel)
  have b6 := (((h.alu hn 7495 rfl (by decide +kernel) rfl (by decide +kernel)).alu hn 7496 rfl (by decide +kernel) rfl (by decide +kernel)).alu hn 7497 rfl (by decide +kernel) rfl (by decide +kernel)).alu hn 7498 rfl (by decide +kernel) rfl (by decide +kernel)
  have p : ∀ q x, line q = (none, .ld .weak (.sp .param) 4 [x] (.imm 6291456)) → defsOf x = [q] → (Nat.blt x regs && !inS (spanOf x) 0) = true → H.Known t n [(x, B k * 32)] := fun q x h1 h2 h3 =>
    ((Known.nil (H := H) (t := t) (n := n)).par hn past q 0 h1 h2 rfl (by rw [h3, List.length_singleton, show parFits 6291456 4 1 = true by decide +kernel]; simp)).pick x (by simp) f .nil
  have two : AluOp.apply (.mulLo 32) [AluOp.apply (.mulLo 32) [k.nctas, 1], 1] = k.nctas := by rw [e, e]
  refine h.pick 1 rfl rfl (b1.pick 298 rfl two (b2.pick 2378 rfl two (b3.pick 5656 rfl e (b3.pick 5657 rfl rfl (b4.pick 6372 rfl e (b4.pick 6373 rfl rfl (b5.pick 7225 rfl e (b5.pick 7226 rfl rfl (b6.pick 8375 rfl e (b6.pick 8376 rfl rfl ?_))))))))))
  have cons : ∀ {x c} {K : Regs}, H.Known t n [(x, c)] → H.Known t n K → H.Known t n ((x, c) :: K) := fun {x c K} a b => a.pick x (by simp) rfl b
  exact cons (p 364 _ rfl (by decide +kernel) (by decide +kernel)) (cons (p 532 _ rfl (by decide +kernel) (by decide +kernel)) (cons (p 2146 _ rfl (by decide +kernel) (by decide +kernel)) (cons (p 3894 _ rfl (by decide +kernel) (by decide +kernel))
    (cons (p 3918 _ rfl (by decide +kernel) (by decide +kernel)) (cons (p 4606 _ rfl (by decide +kernel) (by decide +kernel)) (cons (p 4630 _ rfl (by decide +kernel) (by decide +kernel)) (cons (p 5306 _ rfl (by decide +kernel) (by decide +kernel))
    (cons (p 5359 _ rfl (by decide +kernel) (by decide +kernel)) (cons (p 5388 _ rfl (by decide +kernel) (by decide +kernel)) (cons (p 6426 _ rfl (by decide +kernel) (by decide +kernel)) (cons (p 6451 _ rfl (by decide +kernel) (by decide +kernel)) (p 6475 _ rfl (by decide +kernel) (by decide +kernel))))))))))))) 

/-- The guard at `br` is a comparison of the counter that `p` makes. -/
def guards (p br g tk : Nat) : Bool :=
  closed [(p, br)] [(p - 1, p)] && (Nat.blt tk regs && (defsOf tk).all fun q => !inS [(p, br)] q) && (match (defsOf g).filter (inS [(p, br)]) with | [q] => Nat.beq q p | _ => false) &&
    (Nat.blt g regs && !inS [(p, br)] 0 && !inS (spanOf g) p) && inS (spanOf g) br && inS (spanOf tk) p && Nat.ble p br && Nat.blt br Site.length

theorem guard_val (hn : n ≤ (H.runs t).length) {K : Regs} (G : H.Known t n K) {p br g tk L : Nat} {c : Cmp} (hl : line p = (none, .alu (.setp c 32 true) g [.reg L, .reg tk]))
    (hs : guards p br g tk = true) (hL : ∀ x, ((tk, x) :: K).lookup L = some (B k * 32)) (hL' : inS (spanOf L) p = true) {i : Nat} (hi : i ≤ n) (hp : (H.st t i).pc = br) {v : Nat} (hv : (H.st t i).regs tk = some v) :
    (H.st t i).regs g = some (AluOp.apply (.setp c 32 true) [B k * 32, v]) := by
  simp only [guards, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hs
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2, h2'⟩, h3⟩, ⟨h4, h4'⟩, h4''⟩, h5⟩, h6⟩, h7⟩, h8⟩ := hs
  have hd : (defsOf g).filter (inS [(p, br)]) = [p] := by
    split at h3
    · rename_i e; rw [e, Nat.eq_of_beq_eq_true h3]
    · cases h3
  have L1 := ((Local.nil (H := H) (t := t) (n := n) (I := [(p, br)]) (C := fun _ => True)).self hn tk (Nat.blt_eq.mpr h2)).alu hn G h1 [tk]
    (by simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, Nat.blt_eq]; exact ⟨h2, h2'⟩) p (ns := fun v => [B k * 32, v tk]) hl hd
    (fun v => by simp only [vals, opd, List.cons_append, List.nil_append]; rw [hL]; simp) (fun v v' h => ⟨id, by rw [h tk (by simp)]⟩)
    (by simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, Nat.blt_eq]; exact ⟨⟨h4, h4'⟩, h4''⟩)
    (by simp only [detOp, regsOf, List.all_cons, List.all_nil, h6, hL', Bool.and_true, Bool.true_and]; rfl)
  have h := L1 i hi (by rw [hp]; exact h8) (by rw [hp]; simp [inS, h7]) trivial _ (List.mem_cons_self ..) (by rw [hp]; exact h5)
  rw [h]
  simp only [num, hv, Option.getD_some]

/-- Behind the guard of a loop, before it or at its end. -/
theorem behind (hn : n ≤ (H.runs t).length) (past : H.Past t n) {p br g tk L q : Nat} {c : Cmp} {b : Bool} (hl : line p = (none, .alu (.setp c 32 true) g [.reg L, .reg tk])) (hb : line br = (some (g, b), .bra q))
    (hs : guards p br g tk = true) (hL : ∀ x, ((tk, x) :: (tiles t)).lookup L = some (B k * 32)) (hL' : inS (spanOf L) p = true)
    {i : Nat} {r : Rec} (hi : i < n) (hr : (H.runs t)[i]? = some r) (hp : (H.st t i).pc = br) {v : Nat} (hv : (H.st t i).regs tk = some v) (small : v < B k * 32 + 148) :
    (H.st t (i + 1)).regs tk = some v ∧ (c = .le ∧ b = true ∧ q ≠ br + 1 ∧ (H.st t (i + 1)).pc = br + 1 ∨ c = .gt ∧ b = true ∧ q ≠ br + 1 ∧ (H.st t (i + 1)).pc = q → v < B k * 32) := by
  have big := (tasks_total H.setup).2
  obtain ⟨h1, h2⟩ := branch hr hp hb (guard_val hn (known_tiles hn past) hl hs hL hL' hi.le hp hv)
  refine ⟨by rw [h2, hv], fun h => ?_⟩
  rw [h1] at h
  by_contra hc
  rcases h with ⟨rfl, rfl, hq, h⟩ | ⟨rfl, rfl, hq, h⟩
  · rw [a_les, signed_nat (by omega), signed_nat (by omega), ind_one (by omega)] at h
    exact hq h
  · rw [a_gts, signed_nat (by omega), signed_nat (by omega), ind_zero (by omega)] at h
    exact hq h.symm

/-- **A loop over tasks**: the counter grows by the number of blocks, from a number below it, and the body is behind the guards. -/
theorem loop_task (hn : n ≤ (H.runs t).length) {tk : Nat} {A B' XA XB : List (Nat × Nat)} {steps : List Nat} (ca : closed A XA = true) (cb : closed B' XB = true)
    (side : ((Nat.blt tk regs && (defsOf tk).all fun q => (!inS A q || steps.contains q) && (!inS B' q || steps.contains q)) && steps.all (fun q => inS B' q && !inS B' (q + 1) && plain (line q).2 && !(line q).2.holds) && !inS A 0 && !inS B' 0) = true)
    (enter : ∀ {i r}, i < n → (H.runs t)[i]? = some r → ((H.st t i).pc, (H.st t (i + 1)).pc) ∈ XA → ∃ v, (H.st t (i + 1)).regs tk = some v ∧ v < B k * 32 + 148)
    (step : ∀ {i r v}, i < n → (H.runs t)[i]? = some r → (H.st t i).pc ∈ steps → (H.st t i).regs tk = some v → v < B k * 32 → (H.st t (i + 1)).regs tk = some (v + k.nctas))
    (guard : ∀ {i r}, i < n → (H.runs t)[i]? = some r → ((H.st t i).pc, (H.st t (i + 1)).pc) ∈ XB → (inS A (H.st t i).pc = true → ∃ v, (H.st t i).regs tk = some v ∧ v < B k * 32 + 148) → ∃ v, (H.st t (i + 1)).regs tk = some v ∧ v < B k * 32) :
    ∀ m ≤ n, ((H.st t m).pc < Site.length → inS A (H.st t m).pc = true → ∃ v, (H.st t m).regs tk = some v ∧ v < B k * 32 + 148) ∧
      ((H.st t m).pc < Site.length → inS B' (H.st t m).pc = true → ∃ v, (H.st t m).regs tk = some v ∧ v < B k * 32) := by
  have T := H.st_tape t
  have nc := H.setup.nctas
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at side
  obtain ⟨⟨⟨⟨s1, s2⟩, s3⟩, s5⟩, s6⟩ := side
  rw [List.all_eq_true] at s2 s3
  have rA : ([tk].all fun r => Nat.blt r regs && (defsOf r).all fun q => !inS A q || steps.contains q) = true := by
    simp only [List.all_cons, List.all_nil, Bool.and_true, s1, Bool.true_and, List.all_eq_true]
    exact fun q hq => (Bool.and_eq_true _ _ |>.mp (s2 q hq)).1
  have rB : ([tk].all fun r => Nat.blt r regs && (defsOf r).all fun q => !inS B' q || steps.contains q) = true := by
    simp only [List.all_cons, List.all_nil, Bool.and_true, s1, Bool.true_and, List.all_eq_true]
    exact fun q hq => (Bool.and_eq_true _ _ |>.mp (s2 q hq)).2
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    have one : ∀ {i}, i ≤ m → (H.st t i).pc < Site.length → inS A (H.st t i).pc = true → ∃ v, (H.st t i).regs tk = some v ∧ v < B k * 32 + 148 :=
      T.hold H.setup ca [tk] steps rA (hm.trans hn) (fun f => ∃ v, f tk = some v ∧ v < B k * 32 + 148)
        (fun h ⟨v, h1, h2⟩ => ⟨v, (h tk (by simp)).trans h1, h2⟩) (fun h => by rw [s5] at h; cases h)
        (fun {i r} hi hr hx => enter (by omega) hr hx)
        (fun {i r} hi hr hx _ _ _ => by
          have hb := s3 _ hx
          simp only [Bool.and_eq_true] at hb
          obtain ⟨v, h1, h2⟩ := (ih i hi (by omega)).2 (T.lt H.setup hr) hb.1.1.1
          exact ⟨_, step (by omega) hr hx h1 h2, by omega⟩)
    refine ⟨one le_rfl, ?_⟩
    refine T.hold H.setup cb [tk] steps rB (hm.trans hn) (fun f => ∃ v, f tk = some v ∧ v < B k * 32)
        (fun h ⟨v, h1, h2⟩ => ⟨v, (h tk (by simp)).trans h1, h2⟩) (fun h => by rw [s6] at h; cases h)
        (fun {i r} hi hr hx => ?_) (fun {i r} hi hr hx _ _ hq => by
          have hb := s3 _ hx
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hb
          rw [T.on H.setup hr hb.1.2 (.inl hb.2), hb.1.1.2] at hq; cases hq) le_rfl
    exact guard (by omega) hr hx (one hi.le (T.lt H.setup hr))

theorem step_add (hn : n ≤ (H.runs t).length) (past : H.Past t n) {p s : Nat} {tk : Nat} (hl : line p = (none, .alu (.add 32) tk [.reg tk, .reg s])) (hs : (tiles t).lookup s = some k.nctas) (hs' : inS (spanOf s) p = true)
    {i : Nat} {r : Rec} {v : Nat} (hi : i < n) (hr : (H.runs t)[i]? = some r) (hp : (H.st t i).pc = p) (hv : (H.st t i).regs tk = some v) (hv' : v < B k * 32) : (H.st t (i + 1)).regs tk = some (v + k.nctas) := by
  have T := H.st_tape t
  have hc := T.fetch H.setup hr
  have := H.setup.nctas
  have := (tasks_total H.setup).2
  rw [hp, hl] at hc
  have h1 := known_tiles hn past i hi.le (T.lt H.setup hr) _ (mem_lookup hs) (by rw [hp]; exact hs')
  rw [alu_step (o := .add 32) (xs := [.reg tk, .reg s]) (ns := [v, k.nctas]) (by rw [hp]; exact hc) rfl rfl (by simp [TState.val, h1, hv]) (T.next hr), a_add, Nat.mod_eq_of_lt (by omega)]

theorem step_mad (hn : n ≤ (H.runs t).length) (past : H.Past t n) {p a b : Nat} {tk : Nat} (hl : line p = (none, .alu (.madLo 32) tk [.reg a, .reg b, .reg tk])) (ha : (tiles t).lookup a = some k.nctas) (hb : (tiles t).lookup b = some 1)
    (hs' : (inS (spanOf a) p && inS (spanOf b) p) = true)
    {i : Nat} {r : Rec} {v : Nat} (hi : i < n) (hr : (H.runs t)[i]? = some r) (hp : (H.st t i).pc = p) (hv : (H.st t i).regs tk = some v) (hv' : v < B k * 32) : (H.st t (i + 1)).regs tk = some (v + k.nctas) := by
  have T := H.st_tape t
  have hc := T.fetch H.setup hr
  have := H.setup.nctas
  have := (tasks_total H.setup).2
  rw [hp, hl] at hc
  rw [Bool.and_eq_true] at hs'
  have h1 := known_tiles hn past i hi.le (T.lt H.setup hr) _ (mem_lookup ha) (by rw [hp]; exact hs'.1)
  have h2 := known_tiles hn past i hi.le (T.lt H.setup hr) _ (mem_lookup hb) (by rw [hp]; exact hs'.2)
  rw [alu_step (o := .madLo 32) (xs := [.reg a, .reg b, .reg tk]) (ns := [k.nctas, 1, v]) (by rw [hp]; exact hc) rfl rfl (by simp [TState.val, h1, h2, hv]) (T.next hr), a_mad, Nat.mod_eq_of_lt (by omega)]
  congr 1; omega

theorem step_mov {p a : Nat} {x : Nat} (hl : line p = (none, .alu .mov x [.reg a])) {i : Nat} {r : Rec} {v : Nat} (hr : (H.runs t)[i]? = some r) (hp : (H.st t i).pc = p) (hv : (H.st t i).regs a = some v) :
    (H.st t (i + 1)).regs x = some v := by
  have T := H.st_tape t
  have hc := T.fetch H.setup hr
  rw [hp, hl] at hc
  exact alu_step (o := .mov) (xs := [.reg a]) (ns := [v]) (by rw [hp]; exact hc) rfl rfl (by simp [TState.val, hv]) (T.next hr)

/-- The lines at which register 103 counts a task. -/
def bodies : List (Nat × Nat) := [(462, 2105), (2157, 3855), (3901, 4577), (4612, 5279), (5368, 6341)]

theorem task_all (hn : n ≤ (H.runs t).length) (past : H.Past t n) : ∀ m ≤ n, ((H.st t m).pc < Site.length → inS [(75, 6423)] (H.st t m).pc = true → ∃ v, (H.st t m).regs 103 = some v ∧ v < B k * 32 + 148) ∧
      ((H.st t m).pc < Site.length → inS bodies (H.st t m).pc = true → ∃ v, (H.st t m).regs 103 = some v ∧ v < B k * 32) := by
  have G := known_tiles hn past
  refine loop_task hn (XA := [(74, 75)]) (XB := [(461, 462), (2156, 2157), (3871, 2225), (3900, 3901), (4591, 3921), (4611, 4612), (5293, 4642), (5367, 5368), (6357, 5393)]) (steps := [3855, 4577, 5279, 6341])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (fun {i r} hi hr hx => ?_) (fun {i r v} hi hr hx hv hv' => ?_) (fun {i r} hi hr hx hA => ?_)
  · simp only [List.mem_singleton, Prod.mk.injEq] at hx
    refine ⟨_, step_mov (H := H) (p := 74) (a := 1) rfl hr hx.1 (G.get hi.le hx.1 1 rfl (by decide +kernel)), ?_⟩
    have := t.1.isLt; have := H.setup.nctas; omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with hp | hp | hp | hp
    · exact step_add hn past (p := 3855) (s := 2378) rfl rfl (by decide +kernel) hi hr hp hv hv'
    · exact step_mad hn past (p := 4577) (a := 5656) (b := 5657) rfl rfl rfl (by decide +kernel) hi hr hp hv hv'
    · exact step_mad hn past (p := 5279) (a := 6372) (b := 6373) rfl rfl rfl (by decide +kernel) hi hr hp hv hv'
    · exact step_mad hn past (p := 6341) (a := 7225) (b := 7226) rfl rfl rfl (by decide +kernel) hi hr hp hv hv'
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hx
    obtain ⟨v, hv, hv'⟩ := hA (by rcases hx with X | X | X | X | X | X | X | X | X <;> rw [X.1] <;> rfl)
    refine ⟨v, ?_⟩
    rcases hx with ⟨hp, hq⟩ | ⟨hp, hq⟩ | ⟨hp, hq⟩ | ⟨hp, hq⟩ | ⟨hp, hq⟩ | ⟨hp, hq⟩ | ⟨hp, hq⟩ | ⟨hp, hq⟩ | ⟨hp, hq⟩
    · exact (behind hn past (p := 456) (br := 461) (g := 385) (L := 295) rfl rfl (by decide +kernel) (fun _ => rfl) (by decide +kernel) hi hr hp hv hv').imp_right fun h => h (.inl ⟨rfl, rfl, by decide, hq⟩)
    · exact (behind hn past (p := 2153) (br := 2156) (g := 2315) (L := 2309) rfl rfl (by decide +kernel) (fun _ => rfl) (by decide +kernel) hi hr hp hv hv').imp_right fun h => h (.inl ⟨rfl, rfl, by decide, hq⟩)
    · exact (behind hn past (p := 3870) (br := 3871) (g := 4899) (L := 2309) rfl rfl (by decide +kernel) (fun _ => rfl) (by decide +kernel) hi hr hp hv hv').imp_right fun h => h (.inr ⟨rfl, rfl, by decide, hq⟩)
    · exact (behind hn past (p := 3899) (br := 3900) (g := 4920) (L := 4916) rfl rfl (by decide +kernel) (fun _ => rfl) (by decide +kernel) hi hr hp hv hv').imp_right fun h => h (.inl ⟨rfl, rfl, by decide, hq⟩)
    · exact (behind hn past (p := 4590) (br := 4591) (g := 5669) (L := 4938) rfl rfl (by decide +kernel) (fun _ => rfl) (by decide +kernel) hi hr hp hv hv').imp_right fun h => h (.inr ⟨rfl, rfl, by decide, hq⟩)
    · exact (behind hn past (p := 4609) (br := 4611) (g := 5682) (L := 5680) rfl rfl (by decide +kernel) (fun _ => rfl) (by decide +kernel) hi hr hp hv hv').imp_right fun h => h (.inl ⟨rfl, rfl, by decide, hq⟩)
    · exact (behind hn past (p := 5292) (br := 5293) (g := 6385) (L := 5701) rfl rfl (by decide +kernel) (fun _ => rfl) (by decide +kernel) hi hr hp hv hv').imp_right fun h => h (.inr ⟨rfl, rfl, by decide, hq⟩)
    · exact (behind hn past (p := 5360) (br := 5367) (g := 6458) (L := 6457) rfl rfl (by decide +kernel) (fun _ => rfl) (by decide +kernel) hi hr hp hv hv').imp_right fun h => h (.inl ⟨rfl, rfl, by decide, hq⟩)
    · exact (behind hn past (p := 6342) (br := 6357) (g := 7227) (L := 6483) rfl rfl (by decide +kernel) (fun _ => rfl) (by decide +kernel) hi hr hp hv hv').imp_right fun h => h (.inr ⟨rfl, rfl, by decide, hq⟩)

theorem task_input (hn : n ≤ (H.runs t).length) (past : H.Past t n) : ∀ m ≤ n, ((H.st t m).pc < Site.length → inS [(534, 2105)] (H.st t m).pc = true → ∃ v, (H.st t m).regs 458 = some v ∧ v < B k * 32 + 148) ∧
      ((H.st t m).pc < Site.length → inS [(534, 2091)] (H.st t m).pc = true → ∃ v, (H.st t m).regs 458 = some v ∧ v < B k * 32) := by
  have enter : ∀ {i r}, i < n → (H.runs t)[i]? = some r → (H.st t i).pc = 533 → ∃ v, (H.st t (i + 1)).regs 458 = some v ∧ v < B k * 32 := fun {i r} hi hr hp => by
    obtain ⟨v, h1, h2⟩ := (task_all hn past i hi.le).2 ((H.st_tape t).lt H.setup hr) (by rw [hp]; rfl)
    exact ⟨v, step_mov (H := H) (p := 533) (a := 103) rfl hr hp h1, h2⟩
  have G := known_tiles hn past
  refine loop_task hn (XA := [(533, 534)]) (XB := [(533, 534), (2105, 539)]) (steps := [2091])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (fun {i r} hi hr hx => ?_) (fun {i r v} hi hr hx hv hv' => ?_) (fun {i r} hi hr hx hA => ?_)
  · simp only [List.mem_singleton, Prod.mk.injEq] at hx
    obtain ⟨v, h1, h2⟩ := enter hi hr hx.1
    exact ⟨v, h1, by omega⟩
  · simp only [List.mem_singleton] at hx
    exact step_add hn past (p := 2091) (s := 298) rfl rfl (by decide +kernel) hi hr hx hv hv'
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hx
    rcases hx with ⟨hp, hq⟩ | ⟨hp, hq⟩
    · exact enter hi hr hp
    · obtain ⟨v, hv, hv'⟩ := hA (by rw [hp]; rfl)
      exact ⟨v, (behind hn past (p := 2104) (br := 2105) (g := 2273) (L := 457) rfl rfl (by decide +kernel) (fun _ => rfl) (by decide +kernel) hi hr hp hv hv').imp_right fun h => h (.inr ⟨rfl, rfl, by decide, hq⟩)⟩

theorem task_output (hn : n ≤ (H.runs t).length) (past : H.Past t n) : ∀ m ≤ n, ((H.st t m).pc < Site.length → inS [(6428, 7515)] (H.st t m).pc = true → ∃ v, (H.st t m).regs 7308 = some v ∧ v < B k * 32 + 148) ∧
      ((H.st t m).pc < Site.length → inS [(6458, 7499)] (H.st t m).pc = true → ∃ v, (H.st t m).regs 7308 = some v ∧ v < B k * 32) := by
  have G := known_tiles hn past
  refine loop_task hn (XA := [(6427, 6428)]) (XB := [(6457, 6458), (7515, 6480)]) (steps := [7499])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (fun {i r} hi hr hx => ?_) (fun {i r v} hi hr hx hv hv' => ?_) (fun {i r} hi hr hx hA => ?_)
  · simp only [List.mem_singleton, Prod.mk.injEq] at hx
    refine ⟨_, step_mov (H := H) (p := 6427) (a := 1) rfl hr hx.1 (G.get hi.le hx.1 1 rfl (by decide +kernel)), ?_⟩
    have := t.1.isLt; have := H.setup.nctas; omega
  · simp only [List.mem_singleton] at hx
    exact step_mad hn past (p := 7499) (a := 8375) (b := 8376) rfl rfl rfl (by decide +kernel) hi hr hx hv hv'
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hx
    obtain ⟨v, hv, hv'⟩ := hA (by rcases hx with X | X <;> rw [X.1] <;> rfl)
    refine ⟨v, ?_⟩
    rcases hx with ⟨hp, hq⟩ | ⟨hp, hq⟩
    · exact (behind hn past (p := 6452) (br := 6457) (g := 7334) (L := 7333) rfl rfl (by decide +kernel) (fun _ => rfl) (by decide +kernel) hi hr hp hv hv').imp_right fun h => h (.inl ⟨rfl, rfl, by decide, hq⟩)
    · exact (behind hn past (p := 7500) (br := 7515) (g := 8377) (L := 7355) rfl rfl (by decide +kernel) (fun _ => rfl) (by decide +kernel) hi hr hp hv hv').imp_right fun h => h (.inr ⟨rfl, rfl, by decide, hq⟩)

end History
end Lachesis.GatedDelta
