import Kernels.MegaMoe.Clu

/-! # Tensor Memory: its cells, and that the allocation and its end have a step -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call}

namespace Setup
variable (h : Setup k d C) (t : Thread k)
include h

theorem pair_eq : (env k d t).pair = some (pairOf k.clusters t.1) := by
  change (if d.paired then some (pairOf k.clusters t.1.val) else none) = _
  rw [h.dec.paired]; rfl

/-- The pair's other block. -/
abbrev _root_.Lachesis.MegaMoe.pr (c : Nat) : Nat := ld c + (1 - c % 2)

theorem peer_cell (x y : Nat) : (pairOf k.clusters t.1).peer (.cell t.1 x y) = some (.cell (pr t.1) x y) := by simp only [pairOf, h.peer (h.cta t), Option.map_some]

theorem rankWin : (env k d t).rank (env k d t).window = some (t.1.val % 2) := by
  have e (r) (hr : r < 2) : (env k d t).mapa (t.1.val % 2 * 2 ^ 24) r = some (r * 2 ^ 24) := by
    have := h.mapa t (c := t.1) (r := r) (x := 0) (by decide) hr
    simpa using this
  unfold Env.rank
  rw [h.window t, List.find?_range_eq_some]
  refine ⟨?_, List.mem_range.2 (by omega), fun j hj => ?_⟩
  · rw [e _ (Nat.mod_lt _ Nat.two_pos)]; exact beq_self_eq_true _
  · rw [e j (by omega), beq_eq_false_iff_ne.2 (by rw [Ne, Option.some.injEq]; omega)]; rfl

/-- Which of the two a block is. -/
theorem side : (env k d t).side = t.1.val % 2 := by
  unfold Env.side; rw [h.pair_eq t, h.rankWin t]; exact Nat.mod_mod _ _

/-- The two blocks that a line with both spans, first the leader. -/
theorem sides_eq : (env k d t).sides = some ([0, 1].map fun i => ⟨fun a => ((env k d t).mapa a (Lachesis.route true (t.1.val % 2) i)).map (.cluster, ·), if i == t.1.val % 2 then some else (pairOf k.clusters t.1).peer⟩) := by
  unfold Env.sides
  rw [h.pair_eq t]
  simp only [h.rankWin t, h.side t, Option.bind_eq_bind, Option.bind_some, Option.pure_def]

/-- Cells of the thread's block, and of the other. -/
theorem side_cells {ss : List (Lachesis.Side Loc)} (hs : (env k d t).sides = some ss) : ∀ c ∈ ss, ∃ b : Nat, (b = t.1 ∨ b = pr t.1) ∧ ∀ x y, c.tm (.cell t.1 x y) = some (.cell b x y) := by
  rw [h.sides_eq t] at hs
  cases hs
  intro c hc
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl <;> simp only <;> split
  · exact ⟨_, .inl rfl, fun _ _ => rfl⟩
  · exact ⟨_, .inr rfl, fun x y => h.peer_cell t x y⟩
  · exact ⟨_, .inl rfl, fun _ _ => rfl⟩
  · exact ⟨_, .inr rfl, fun x y => h.peer_cell t x y⟩

theorem cellAt {al v : Nat} (h1 : v / 2 ^ 16 < 128) (h2 : v % 2 ^ 16 < 512) : (env k d t).locate (.sp .tmem) al v = some (.cell t.1 (v / 2 ^ 16) (v % 2 ^ 16)) := by
  change (d.vars k.dyn).locateIn (k.clusters) t.1 t.2 (.sp .tmem) al v = _
  simp only [Vars.locateIn]
  exact ite_eq_left ⟨h1, h2⟩

theorem spanAll {m n : Nat} (hm : m ≤ 128) (hn : n ≤ 512) : ∃ cs, (env k d t).span 0 m n = some cs ∧ ∀ l ∈ cs, ∃ x y, l = .cell t.1 x y := by
  unfold Env.span
  generalize hL : ((List.range m).flatMap fun r => (List.range n).map (tmemAt 0 r)) = L
  have this : ∀ a ∈ L, ∃ x y, (env k d t).locate (.sp .tmem) 1 a = some (.cell t.1 x y) := fun a ha => by
    rw [← hL] at ha
    obtain ⟨r, hr, h1⟩ := List.mem_flatMap.1 ha
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 h1
    rw [List.mem_range] at hr hc
    have e : tmemAt 0 r c = 2 ^ 16 * r + c := by unfold tmemAt; rw [Nat.mod_eq_of_lt] <;> omega
    exact ⟨_, _, h.cellAt t (by rw [e]; omega) (by rw [e]; omega)⟩
  clear hL
  have hs : (L.mapM ((env k d t).locate (.sp .tmem) 1)).isSome := Front.mapM_isSome fun a ha => by obtain ⟨x, y, h⟩ := this a ha; rw [h]; rfl
  obtain ⟨cs, hcs⟩ := Option.isSome_iff_exists.1 hs
  refine ⟨cs, hcs, fun l hl => ?_⟩
  obtain ⟨a, ha, h1⟩ := mapM_mem hcs l hl
  obtain ⟨x, y, h2⟩ := this a ha
  rw [h2] at h1; exact ⟨x, y, (Option.some.inj h1).symm⟩
end Setup

theorem bind_ex {α β : Type} {x : Option α} {f : α → Option β} {a : α} (h : x = some a) (h2 : ∃ q, f a = some q) : ∃ q, (x >>= f) = some q := by subst h; exact h2
theorem bind_eq {α β : Type} {x : Option α} {f : α → Option β} {a : α} {b : β} (h : x = some a) (h2 : f a = some b) : (x >>= f) = some b := by subst h; exact h2
theorem bind_eq' {α β : Type} {x : Option α} {f : α → Option β} {a : α} (h : x = some a) : (x >>= f) = f a := by subst h; rfl
theorem mapM_congr' {α β : Type} {f g : α → Option β} : ∀ {l : List α}, (∀ a ∈ l, f a = g a) → l.mapM f = l.mapM g
  | [], _ => rfl
  | a :: l, h => by simp only [List.mapM_cons, h a (.head _), mapM_congr' fun b hb => h b (.tail _ hb)]

variable {ρ : Valuation} {s s' : State} {r : Rec} {t : Thread k}

/-- The allocation of all of Tensor Memory has a step. -/
theorem alloc_valid (h : Setup k d C) (N : Nx (env k d t) ρ s r s') {a n : Src Nat} (hl : line s.pc = (none, .alloc a n)) {o : Nat} (ho : o + 4 ≤ smBytes) (ho4 : o % 4 = 0) (ha : s.val (env k d t) a = some (adr t.1 o)) (hn : s.val (env k d t) n = some 512) : Valid (env k d t) s r s' := by
  obtain ⟨ss, hss⟩ : ∃ ss, (env k d t).sides = some ss := ⟨_, h.sides_eq t⟩
  have hsc := h.side_cells t hss
  obtain ⟨cs, hcs, hcell⟩ := h.spanAll t (m := tmemLanes) (n := unitCols * 16) (by decide) (by decide)
  have hb := h.bytesOwn t (al := 4) (n := 4) ho (by decide) ho4 (by decide)
  obtain ⟨told0, ht0, hroom⟩ : ∃ told0 : Told, (told0.own 7).loaded 1 0 - 1 = 0 ∧ (Cond.room 16).eval (told0.own 2) = none := ⟨⟨fun _ => .num 0, fun _ _ => .num 0, fun _ => none⟩, rfl, rfl⟩
  obtain ⟨pick0, hp0⟩ : ∃ pick0 : Pick, pick0.num 0 = 0 := ⟨.all, rfl⟩
  obtain ⟨m, v, hm1, hv, hf⟩ := N.mask_full hl rfl
  obtain ⟨cc, hcc⟩ : ∃ cc, (ss.mapM fun c => cs.mapM c.tm) = some cc := Option.isSome_iff_exists.1 (Front.mapM_isSome fun c hc => Front.mapM_isSome fun l hl => by
    obtain ⟨b, -, h2⟩ := hsc c hc
    obtain ⟨x, y, rfl⟩ := hcell l hl
    rw [h2]; rfl)
  have hb0 : ∀ odd : Bool, (if odd = true then (told0.own 7).loaded 1 0 - 1 else pick0.num 0) = 0 := fun odd => by cases odd <;> simp [ht0, hp0]
  obtain ⟨q, hq⟩ : ∃ q, (Instr.alloc a n).step (env k d t) s told0 pick0 = some q := by
    simp only [Instr.step]
    refine bind_ex hn ?_
    refine bind_ex (show nUnits 512 = some 16 from rfl) ?_
    refine bind_ex (h.alloc t) ?_
    refine bind_ex ha ?_
    refine bind_ex hb ?_
    refine bind_ex hss ?_
    unfold tcStep
    generalize ((env k d t).side == 1) = odd
    have hb0 := hb0 odd
    generalize (if odd = true then (told0.own 7).loaded 1 0 - 1 else pick0.num 0) = bb at hb0
    subst hb0
    by_cases hld : (env k d t).leads = true
    · rw [ite_eq_left hld]
      cases odd with
      | true => refine bind_ex rfl ?_; exact meetStep_some hm1 hv hf
      | false =>
        have hc2 : (ss.mapM fun c => (env k d t).span (unitCols * 0) tmemLanes (unitCols * 16) >>= fun x => x.mapM c.tm) = some cc := (mapM_congr' fun c _ => bind_eq' (by rw [Nat.mul_zero]; exact hcs)).trans hcc
        refine bind_ex (bind_eq (show guard _ = some () by rw [hroom]; simp [guard]) (bind_eq hc2 rfl)) ?_
        exact meetStep_some hm1 hv hf
    · rw [ite_eq_right hld]; refine bind_ex rfl ?_; exact meetStep_some hm1 hv hf
  exact N.takes (N.valid_of hl hq)
end Lachesis.MegaMoe
