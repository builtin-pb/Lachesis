import Kernels.MegaMoeEightGpus.BarFoot
import Kernels.MegaMoeEightGpus.Meet

/-! # Tensor Memory: its cells, and that the allocation has a step

A pair's blocks are `ld t.1` and `ld t.1 + 1`; they have one allocator's word, and one byte by which the first hands the second its columns. -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls}

namespace Setup
variable (h : Setup k C) (t : Thread k)
include h

theorem even : evenCta k.ℓ.clusters t.1 = ld t.1 := by
  have h1 := h.rank (h.cta t)
  have h2 := h.ctaOf (h.cta t) (r := 0) (by decide)
  unfold evenCta; rw [h1, show t.1.val % 2 - t.1.val % 2 % 2 = 0 by omega, h2]; rfl

/-- The pair's allocator. -/
theorem alloc_eq : (env k t).alloc = some (k.own (.alloc (ld t.1) 2)) := by
  rw [env_alloc]
  change (some (if k.g.d.paired then Front.Loc.alloc (evenCta k.ℓ.clusters t.1) 2 else .alloc t.1 1)).map k.own = _
  rw [h.dec.paired, h.even t]; rfl

/-- The pair: the other block's cells, and the byte of the hand-over. -/
theorem pair_eq : ∃ p, (env k t).pair = some p ∧ p.hand = k.own (.hand (ld t.1)) ∧ ∀ x y, p.peer (k.own (.cell t.1 x y)) = some (k.own (.cell (ld t.1 + (1 - t.1.val % 2)) x y)) := by
  have : (small k t).pair = some (pairOf k.ℓ.clusters t.1) := by
    change (if k.g.d.paired then some (pairOf k.ℓ.clusters t.1.val) else none) = _
    rw [h.dec.paired]; rfl
  refine ⟨_, by rw [env_pair, this]; rfl, by dsimp only [pairOf]; rw [h.even t], fun x y => ?_⟩
  simp only [ite_true, pairOf, h.peer (h.cta t), Option.map_some]

theorem rankWin : (env k t).rank (env k t).window = some (t.1.val % 2) := by
  have e (r) (hr : r < 2) : (env k t).mapa (t.1.val % 2 * 2 ^ 24) r = some (r * 2 ^ 24) := by
    have := h.mapa t (c := t.1) (r := r) (x := 0) (by decide) hr
    simpa using this
  unfold Env.rank
  rw [h.window t, List.find?_range_eq_some]
  refine ⟨?_, List.mem_range.2 (by omega), fun j hj => ?_⟩
  · rw [e _ (Nat.mod_lt _ Nat.two_pos)]; exact beq_self_eq_true _
  · rw [e j (by omega), beq_eq_false_iff_ne.2 (by rw [Ne, Option.some.injEq]; omega)]; rfl
/-- A block's place in its pair. -/
theorem side_eq : (env k t).side = t.1.val % 2 := by
  obtain ⟨p, hp, -⟩ := h.pair_eq t
  unfold Env.side; rw [hp, h.rankWin t]; simp

/-- **The two blocks that a line with both spans**, first the leader. -/
theorem sides_eq : ∃ c0 c1 : Lachesis.Side Loc, (env k t).sides = some [c0, c1] ∧ (∀ a, c0.sh a = ((env k t).mapa a (Lachesis.route true (t.1.val % 2) 0)).map (.cluster, ·)) ∧ (∀ a, c1.sh a = ((env k t).mapa a (Lachesis.route true (t.1.val % 2) 1)).map (.cluster, ·)) ∧
    (∀ x y, c0.tm (k.own (.cell t.1 x y)) = some (k.own (.cell (ld t.1) x y))) ∧ ∀ x y, c1.tm (k.own (.cell t.1 x y)) = some (k.own (.cell (ld t.1 + 1) x y)) := by
  obtain ⟨p, hp, -, hc⟩ := h.pair_eq t
  refine ⟨_, _, by unfold Env.sides; rw [hp]; simp only [h.rankWin t, h.side_eq t, Option.bind_eq_bind, Option.bind_some, Option.pure_def, List.map_cons, List.map_nil]; rfl, fun _ => rfl, fun _ => rfl, fun x y => ?_, fun x y => ?_⟩ <;>
    rcases Nat.mod_two_eq_zero_or_one t.1.val with e | e <;> simp only [e, hc]
  · have : ld t.1 = t.1 := by unfold ld; omega
    rw [this]; rfl
  · exact (hc x y).trans (by rw [e]; rfl)
  · exact (hc x y).trans (by rw [e])
  · have : ld t.1 + 1 = t.1 := by unfold ld; omega
    rw [this]; rfl

/-- Each side's cells are a block's of the pair. -/
theorem side_cells {ss : List (Lachesis.Side Loc)} (hs : (env k t).sides = some ss) : ∀ c ∈ ss, ∃ i < 2, ∀ x y, c.tm (k.own (.cell t.1 x y)) = some (k.own (.cell (ld t.1 + i) x y)) := by
  obtain ⟨c0, c1, h0, -, -, h1, h2⟩ := h.sides_eq t
  rw [h0] at hs; cases hs
  intro c hc
  rcases List.mem_cons.1 hc with rfl | hc
  · exact ⟨0, by decide, h1⟩
  · rw [List.mem_singleton] at hc; subst hc; exact ⟨1, by decide, h2⟩

omit h in
theorem cellAt {al v : Nat} (h1 : v / 2 ^ 16 < 128) (h2 : v % 2 ^ 16 < 512) : (env k t).locate (.sp .tmem) al v = some (k.own (.cell t.1 (v / 2 ^ 16) (v % 2 ^ 16))) := by
  rw [env_at]
  have : (small k t).locate (.sp .tmem) al v = some (.cell t.1 (v / 2 ^ 16) (v % 2 ^ 16)) := by
    change (k.g.d.vars k.ℓ.dyn).locateIn (k.ℓ.clusters) t.1 t.2 (.sp .tmem) al v = _
    simp only [Vars.locateIn]
    exact ite_eq_left ⟨h1, h2⟩
  rw [this]; rfl

omit h in
theorem spanAll {m n : Nat} (hm : m ≤ 128) (hn : n ≤ 512) : ∃ cs, (env k t).span 0 m n = some cs ∧ ∀ l ∈ cs, ∃ x y, l = k.own (.cell t.1 x y) := by
  unfold Env.span
  generalize hL : ((List.range m).flatMap fun r => (List.range n).map (tmemAt 0 r)) = L
  have this : ∀ a ∈ L, ∃ x y, (env k t).locate (.sp .tmem) 1 a = some (k.own (.cell t.1 x y)) := fun a ha => by
    rw [← hL] at ha
    obtain ⟨r, hr, h1⟩ := List.mem_flatMap.1 ha
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 h1
    rw [List.mem_range] at hr hc
    have e : tmemAt 0 r c = 2 ^ 16 * r + c := by unfold tmemAt; rw [Nat.mod_eq_of_lt] <;> omega
    exact ⟨_, _, cellAt t (by rw [e]; omega) (by rw [e]; omega)⟩
  clear hL
  have hs : (L.mapM ((env k t).locate (.sp .tmem) 1)).isSome := Front.mapM_isSome fun a ha => by obtain ⟨x, y, h⟩ := this a ha; rw [h]; rfl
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

/-- **The allocation of all of Tensor Memory has a step.** -/
theorem alloc_valid (h : Setup k C) (N : Nx (env k t) ρ s r s') {a n : Src Nat} (hl : line s.pc = (none, .alloc a n)) {o : Nat} (ho : o + 4 ≤ smBytes) (ho4 : o % 4 = 0) (ha : s.val (env k t) a = some (adr t.1 o)) (hn : s.val (env k t) n = some 512) : Valid (env k t) s r s' := by
  obtain ⟨_, _, hss, -⟩ := h.sides_eq t
  have hsc := h.side_cells t hss
  generalize [_, _] = ss at hss hsc
  obtain ⟨cs, hcs, hcell⟩ := Setup.spanAll t (m := tmemLanes) (n := unitCols * 16) (by decide) (by decide)
  have hb := h.bytesOwn t (al := 4) (n := 4) ho (by decide) ho4 (by decide)
  obtain ⟨told0, ht0, ht2⟩ : ∃ told0 : Told, (told0.own 7).loaded 1 0 - 1 = 0 ∧ (Cond.room 16).eval (told0.own 2) = none := ⟨⟨fun _ => .num 0, fun _ _ => .num 0, fun _ => none⟩, rfl, rfl⟩
  obtain ⟨pick0, hp0⟩ : ∃ pick0 : Pick, pick0.num 0 = 0 := ⟨.all, rfl⟩
  obtain ⟨m, v, hm1, hv, hf⟩ := N.mask_full hl rfl
  obtain ⟨cc, hcc⟩ : ∃ cc, (ss.mapM fun c => cs.mapM c.tm) = some cc := Option.isSome_iff_exists.1 (Front.mapM_isSome fun c hc => Front.mapM_isSome fun l hl => by
    obtain ⟨b, -, h2⟩ := hsc c hc
    obtain ⟨x, y, rfl⟩ := hcell l hl
    rw [h2]; rfl)
  have hb0 : ∀ odd : Bool, (if odd = true then (told0.own 7).loaded 1 0 - 1 else pick0.num 0) = 0 := fun odd => by cases odd <;> simp [ht0, hp0]
  obtain ⟨q, hq⟩ : ∃ q, (Instr.alloc a n).step (env k t) s told0 pick0 = some q := by
    simp only [Instr.step]
    refine bind_ex hn ?_
    refine bind_ex (show nUnits 512 = some 16 from rfl) ?_
    refine bind_ex (h.alloc_eq t) ?_
    refine bind_ex ha ?_
    refine bind_ex hb ?_
    refine bind_ex hss ?_
    unfold tcStep
    generalize ((env k t).side == 1) = odd
    have hb0 := hb0 odd
    generalize (if odd = true then (told0.own 7).loaded 1 0 - 1 else pick0.num 0) = bb at hb0
    subst hb0
    by_cases hld : (env k t).leads = true
    · rw [ite_eq_left hld]
      cases odd with
      | true => refine bind_ex rfl ?_; exact meetStep_some hm1 hv hf
      | false =>
        have hc2 : (ss.mapM fun c => (env k t).span (unitCols * 0) tmemLanes (unitCols * 16) >>= fun x => x.mapM c.tm) = some cc := (mapM_congr' fun c _ => bind_eq' (by rw [Nat.mul_zero]; exact hcs)).trans hcc
        refine bind_ex (bind_eq (by rw [ht2]; rfl) (bind_eq hc2 rfl)) ?_
        exact meetStep_some hm1 hv hf
    · rw [ite_eq_right hld]; refine bind_ex rfl ?_; exact meetStep_some hm1 hv hf
  exact N.takes (N.valid_of hl hq)
end Lachesis.MegaMoeEightGpus
