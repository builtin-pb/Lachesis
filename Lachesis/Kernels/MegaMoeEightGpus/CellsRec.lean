import Kernels.MegaMoeEightGpus.Rounds
import Kernels.MegaMoeEightGpus.Tm
import Kernels.MegaMoeEightGpus.Keep
import Kernels.MegaMoeEightGpus.Spec
import Kernels.MegaMoeEightGpus.Hits
import Kernels.MegaMoeEightGpus.Once
import Kernels.MegaMoeEightGpus.Ops

/-! # What the allocation and the free of all columns record

A pair has one allocator's word, for both blocks: the first block's lane 0 of warp 3 takes all 512 columns of both, tells the second by the hand-over byte, and the first lane of each block's warp 8 frees its own block's. -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C} {ρ : Valuation} {s s' : State} {r : Rec} {t u : Thread k} {i j c : Nat}

/-- The cells of a block. -/
def CellOf (k : Job) (c : Nat) (l : Loc) : Prop := ∃ x < 128, ∃ y < 512, l = k.own (.cell c x y)

/-- The accesses of the two lines: the grant; a wait at the hand-over byte; a store to it; the warp's further arrival, and the wait for all 33; a free; and the wait for the other block's. -/
abbrev grantA (k : Job) (c b : Nat) (v : Val) : Access Loc Empty .thread := ⟨[k.own (.alloc c 2)], .rmw .weak (.alloc b 16) (some (.wait (.room 16))) v⟩
abbrev handA (k : Job) (c : Nat) (o : Cmp) (v : Val) : Access Loc Empty .thread := ⟨[k.own (.hand c)], .read (.strong .relaxed .cluster) (.wait (.cmp o 8 false 0 false)) v⟩
abbrev giveA (k : Job) (c x : Nat) : Access Loc Empty .thread := ⟨[k.own (.hand c)], .write (.strong .relaxed .cluster) x⟩
/-- The store that tells a block where its columns are. -/
abbrev colA (k : Job) (c b : Nat) : Access Loc Empty .thread := ⟨(List.range 4).map fun i => sm k c (229760 + i), .write .weak (unitCols * b)⟩
abbrev lastA (l : Loc) (v : Val) : Access Loc Empty .thread := ⟨[l], .rmw .weak .rendezvousArrive none v⟩
abbrev allA (l : Loc) (v : Val) : Access Loc Empty .thread := ⟨[l], .read .weak (.wait (.reached 33)) v⟩
abbrev freeA (k : Job) (c i : Nat) (v : Val) : Access Loc Empty .thread := ⟨[k.own (.alloc c 2)], .rmw .weak (.dealloc i 0 16) none v⟩
abbrev waitA (k : Job) (c i : Nat) (v : Val) : Access Loc Empty .thread := ⟨[k.own (.alloc c 2)], .read .weak (.wait (.freed i 0 16)) v⟩

/-- **The stages of the allocation's line behind the warp's meeting**: a lane's, the second block's first lane's and the first one's. -/
inductive AllocRest (t : Thread k) (l : Loc) : List (List (Ev Loc)) → Prop
  | lane (v : Val) : ln t ≠ 0 → AllocRest t l [[.acc (allA l v)]]
  | odd (v0 v1 v2 : Val) : ln t = 0 → rk t = 1 → AllocRest t l [[.acc (handA k (ld t.1) .ne v0)], [.acc (colA k t.1 (v0.loaded 1 0 - 1))], [.acc (giveA k (ld t.1) 0)], [.acc (lastA l v1)], [.acc (allA l v2)]]
  | even (b : Nat) (v0 v2 v3 v4 v5 : Val) (cs : List Loc) (m : List (List (Ev Loc))) : ln t = 0 → rk t = 0 → ((Cond.room 16).eval v0 = some true → v0.fits b 16) → (∀ l ∈ cs, ∃ c x y, l = k.own (.cell c x y)) → (b = 0 → ∀ l, l ∈ cs ↔ CellOf k (ld t.1) l ∨ CellOf k (ld t.1 + 1) l) →
      (m = [] ∨ ∃ v, m = [[.acc (handA k (ld t.1) .eq v)]]) →
    AllocRest t l ([[.acc (grantA k (ld t.1) b v0)], [.acc ⟨cs, .rmw .weak (.alloc b 16) none v2⟩], [.acc (handA k (ld t.1) .eq v3)], [.acc (giveA k (ld t.1) (b + 1))], [.acc (colA k t.1 b)]] ++ m ++ [[.acc (lastA l v4)], [.acc (allA l v5)]])

/-- The stages of the free's: the first lane frees; then a lane may wait for the other block. -/
inductive FreeRest (t : Thread k) : List (List (Ev Loc)) → Prop
  | lane (m : List (List (Ev Loc))) : ln t ≠ 0 → (m = [] ∨ ∃ v, m = [[.acc (waitA k (ld t.1) (1 - rk t) v)]]) → FreeRest t m
  | lead (v0 v1 : Val) (cs : List Loc) (m : List (List (Ev Loc))) : ln t = 0 → (∀ l, l ∈ cs ↔ CellOf k t.1 l) → (m = [] ∨ ∃ v, m = [[.acc (waitA k (ld t.1) (1 - rk t) v)]]) →
    FreeRest t ([.acc (freeA k (ld t.1) (rk t) v0), .acc ⟨cs, .rmw .weak (.dealloc (rk t) 0 16) none v1⟩] :: m)

theorem leads_iff (h : Setup k C) (t : Thread k) : (env k t).leads = true ↔ ln t = 0 := by
  have hv : (env k t).lane.val = ln t := Setup.lane t
  unfold Env.leads
  rw [h.lanes t, decide_eq_true_eq]
  constructor
  · intro h1
    have h2 : (List.finRange 32).find? (fun k => full.testBit k.val) = some 0 := by decide +kernel
    rw [← hv]; exact (congrArg Fin.val (Option.some.inj (h2.symm.trans h1))).symm
  · intro h0
    have : (env k t).lane = 0 := Fin.ext (hv.trans h0)
    rw [this]; decide +kernel

/-- All of a block's cells, from address 0. -/
theorem span_cells (t : Thread k) : ∃ cs, (env k t).span 0 tmemLanes (unitCols * 16) = some cs ∧ ∀ l, l ∈ cs ↔ CellOf k t.1 l := by
  obtain ⟨cs, hcs, -⟩ := Setup.spanAll t (m := tmemLanes) (n := unitCols * 16) (by decide) (by decide)
  have key : ∀ x < 128, ∀ y < 512, (env k t).locate (.sp .tmem) 1 (tmemAt 0 x y) = some (k.own (.cell t.1 x y)) := fun x hx y hy => by
    have e : tmemAt 0 x y = 2 ^ 16 * x + y := by unfold tmemAt; omega
    have e1 : (2 ^ 16 * x + y) / 2 ^ 16 = x := by omega
    have e2 : (2 ^ 16 * x + y) % 2 ^ 16 = y := by omega
    rw [e, Setup.cellAt t (by rw [e1]; exact hx) (by rw [e2]; exact hy), e1, e2]
  refine ⟨cs, hcs, fun l => ⟨fun hl => ?_, fun ⟨x, hx, y, hy, e⟩ => ?_⟩⟩
  · obtain ⟨a, ha, h1⟩ := mapM_mem hcs l hl
    obtain ⟨x, hx, h2⟩ := List.mem_flatMap.1 ha
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 h2
    have hx : x < 128 := List.mem_range.1 hx
    have hy : y < 512 := List.mem_range.1 hy
    rw [key x hx y hy] at h1
    exact ⟨x, hx, y, hy, (Option.some.inj h1).symm⟩
  · have hm : tmemAt 0 x y ∈ (List.range tmemLanes).flatMap fun r => (List.range (unitCols * 16)).map (tmemAt 0 r) := List.mem_flatMap.2 ⟨x, List.mem_range.2 hx, List.mem_map.2 ⟨y, List.mem_range.2 hy, rfl⟩⟩
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hm
    have h3 := (Front.mapM_getElem? hcs).2 i
    rw [hi, Option.bind_some, key x hx y hy] at h3
    rw [e]; exact List.mem_of_getElem? h3.symm

theorem tm_cells {f : Loc → Option Loc} {c b : Nat} (hf : ∀ x y, f (k.own (.cell c x y)) = some (k.own (.cell b x y))) {ls ls' : List Loc} (h : ls.mapM f = some ls') (hl : ∀ l, l ∈ ls ↔ CellOf k c l) : ∀ l, l ∈ ls' ↔ CellOf k b l := by
  intro l
  constructor
  · intro h1
    obtain ⟨l0, h2, h3⟩ := mapM_mem h l h1
    obtain ⟨x, hx, y, hy, rfl⟩ := (hl _).1 h2
    rw [hf] at h3; exact ⟨x, hx, y, hy, (Option.some.inj h3).symm⟩
  · rintro ⟨x, hx, y, hy, rfl⟩
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 ((hl _).2 ⟨x, hx, y, hy, rfl⟩)
    have h3 := (Front.mapM_getElem? h).2 i
    rw [hi, Option.bind_some, hf] at h3
    exact List.mem_of_getElem? h3.symm

/-- A span of the thread's cells is of cells. -/
theorem span_some {a m n : Nat} {cs : List Loc} (h : (env k t).span a m n = some cs) : ∀ l ∈ cs, ∃ x y, l = k.own (.cell t.1 x y) := fun l hl => by
  unfold Env.span at h
  obtain ⟨b, -, h1⟩ := mapM_mem h l hl
  rw [env_at] at h1
  obtain ⟨p, h2, rfl⟩ := Option.map_eq_some_iff.1 h1
  change (k.g.d.vars k.ℓ.dyn).locateIn (k.ℓ.clusters) t.1 t.2 (.sp .tmem) 1 b = _ at h2
  simp only [Vars.locateIn] at h2
  split at h2
  · cases h2; exact ⟨_, _, rfl⟩
  · cases h2

theorem alloc_rest (h : Setup k C) (N : Nx (env k t) ρ s r s') (hv : Valid (env k t) s r s') {a n : Src Nat} (hl : line s.pc = (none, .alloc a n)) (ha : s.val (env k t) a = some (adr t.1 229760)) (hn : s.val (env k t) n = some 512) :
    ∃ x told pick rest ok, meetStep (env k t) s (.alloc a n) x false told pick rest (some s) ok = some (r, s') ∧ AllocRest t ((env k t).meet full s.meets) rest := by
  obtain ⟨told, pick, h1⟩ := N.step_of hl hv
  simp only [Instr.step] at h1
  replace h1 := bind_iff.1 h1; obtain ⟨n0, h2, h1⟩ := h1
  rw [hn] at h2; cases h2
  replace h1 := bind_iff.1 h1; obtain ⟨kk, h2, h1⟩ := h1
  obtain rfl : 16 = kk := Option.some.inj ((show nUnits 512 = some 16 from rfl).symm.trans h2)
  replace h1 := bind_iff.1 h1; obtain ⟨la, hla, h1⟩ := h1
  obtain rfl := Option.some.inj ((h.alloc_eq t).symm.trans hla)
  replace h1 := bind_iff.1 h1; obtain ⟨x, hx, h1⟩ := h1
  replace h1 := bind_iff.1 h1; obtain ⟨ld0, hld, h1⟩ := h1
  replace h1 := bind_iff.1 h1; obtain ⟨ss, hss, h1⟩ := h1
  obtain ⟨rs, h2, h1⟩ := tcStep_iff h1
  refine ⟨_, told, pick, _, _, h1, ?_⟩
  obtain ⟨p, hpr, hhand, -⟩ := h.pair_eq t
  have hpe : (env k t).peers full + 1 = 33 := by rw [h.peers t]
  obtain rfl := Option.some.inj (ha.symm.trans hx)
  obtain rfl := Option.some.inj ((h.bytesOwn t (al := 4) (n := 4) (o := 229760) (by decide) (by decide) (by decide) (by decide)).symm.trans hld)
  have hodd : ((env k t).side == 1) = decide (rk t = 1) := by rw [h.side_eq t]; rfl
  by_cases hln : ln t = 0
  swap
  · have : (env k t).leads = false := by rw [Bool.eq_false_iff]; exact fun h3 => hln ((leads_iff h t).1 h3)
    rw [this] at h2
    obtain rfl := (Option.some.inj h2).symm
    rw [hpe]
    exact .lane _ hln
  rw [ite_eq_left ((leads_iff h t).2 hln), hodd] at h2
  simp only [hpr, Option.toList_some, List.map_cons, List.map_nil, hhand] at h2
  rw [hpe]
  by_cases hrk : rk t = 1
  · simp only [hrk, decide_true, ite_true] at h2
    obtain rfl := (Option.some.inj h2).symm
    exact .odd _ _ _ hln hrk
  · have hrk0 : rk t = 0 := by have : rk t < 2 := Nat.mod_lt _ (by decide); omega
    simp only [hrk0, show ¬(0 : Nat) = 1 by decide, decide_false, Bool.false_eq_true, ite_false] at h2
    replace h2 := bind_iff.1 h2; obtain ⟨_, hg, h2⟩ := h2
    replace h2 := bind_iff.1 h2; obtain ⟨cs, h4, h2⟩ := h2
    obtain rfl := (Option.some.inj h2).symm
    have hcs : ∀ l ∈ cs.flatten, ∃ c x y, l = k.own (.cell c x y) := fun l hl => by
      obtain ⟨row, hrow, hlr⟩ := List.mem_flatten.1 hl
      obtain ⟨c', hc, hrw⟩ := mapM_mem h4 row hrow
      obtain ⟨sp, hsp, hrw⟩ := Option.bind_eq_some_iff.1 hrw
      obtain ⟨l0, hl0, h5⟩ := mapM_mem hrw l hlr
      obtain ⟨x, y, rfl⟩ := span_some hsp l0 hl0
      obtain ⟨i, -, h6⟩ := h.side_cells t hss c' hc
      rw [h6] at h5; exact ⟨_, _, _, (Option.some.inj h5).symm⟩
    have hall : pick.num 0 = 0 → ∀ l, l ∈ cs.flatten ↔ CellOf k (ld t.1) l ∨ CellOf k (ld t.1 + 1) l := fun hb l => by
      obtain ⟨c0, c1, hs2, -, -, hc0, hc1⟩ := h.sides_eq t
      obtain rfl := Option.some.inj (hs2.symm.trans hss)
      obtain ⟨sp, hsp, hsp2⟩ := span_cells t
      rw [hb] at h4
      simp only [Nat.mul_zero, hsp, List.mapM_cons, List.mapM_nil, Option.bind_eq_bind, Option.bind_some, Option.pure_def] at h4
      replace h4 := bind_iff.1 h4; obtain ⟨x0, k0, h4⟩ := h4
      replace h4 := bind_iff.1 h4; obtain ⟨x2, h4, k2⟩ := h4
      replace h4 := bind_iff.1 h4; obtain ⟨x1, k1, h4⟩ := h4
      cases h4; cases k2
      simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.mem_append]
      rw [tm_cells hc0 k0 hsp2, tm_cells hc1 k1 hsp2]
    have := AllocRest.even (t := t) (l := (env k t).meet full s.meets) (pick.num 0) (told.own 2) (told.own 4) (told.own 7) (told.own 5) (told.own 6) cs.flatten (if pick.num 1 = 0 then [] else [[.acc (handA k (ld t.1) .eq (told.own 8))]]) hln hrk0 (guard_iff.1 hg) hcs hall (by split <;> [exact .inl rfl; exact .inr ⟨_, rfl⟩])
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using this

theorem dealloc_rest (h : Setup k C) (N : Nx (env k t) ρ s r s') (hv : Valid (env k t) s r s') {a n : Src Nat} (hl : line s.pc = (none, .dealloc a n)) (ha : s.val (env k t) a = some 0) (hn : s.val (env k t) n = some 512) :
    ∃ x told pick rest ok, meetStep (env k t) s (.dealloc a n) x false told pick rest (some s) ok = some (r, s') ∧ FreeRest t rest := by
  obtain ⟨told, pick, h1⟩ := N.step_of hl hv
  simp only [Instr.step] at h1
  replace h1 := bind_iff.1 h1; obtain ⟨t0, h2, h1⟩ := h1
  rw [ha] at h2; cases h2
  replace h1 := bind_iff.1 h1; obtain ⟨n0, h2, h1⟩ := h1
  rw [hn] at h2; cases h2
  replace h1 := bind_iff.1 h1; obtain ⟨kk, h2, h1⟩ := h1
  obtain rfl : 16 = kk := Option.some.inj ((show nUnits 512 = some 16 from rfl).symm.trans h2)
  replace h1 := bind_iff.1 h1; obtain ⟨la, hla, h1⟩ := h1
  obtain rfl := Option.some.inj ((h.alloc_eq t).symm.trans hla)
  rw [h.side_eq t] at h1
  obtain ⟨rs, h2, h1⟩ := tcStep_iff h1
  refine ⟨_, told, pick, _, _, h1, ?_⟩
  have hm : (env k t).peerWait (k.own (.alloc (ld t.1) 2)) (pick.num 0 != 0) (.freed (1 - rk t) 0 16) (told.own 4) = [] ∨ ∃ v, (env k t).peerWait (k.own (.alloc (ld t.1) 2)) (pick.num 0 != 0) (.freed (1 - rk t) 0 16) (told.own 4) = [[.acc (waitA k (ld t.1) (1 - rk t) v)]] := by
    unfold Env.peerWait
    split
    · exact .inr ⟨_, rfl⟩
    · exact .inl rfl
  by_cases hln : ln t = 0
  · rw [ite_eq_left ((leads_iff h t).2 hln)] at h2
    replace h2 := bind_iff.1 h2; obtain ⟨cs, h3, h2⟩ := h2
    obtain rfl := (Option.some.inj h2).symm
    obtain ⟨sp, hsp, hsp2⟩ := span_cells t
    obtain rfl := Option.some.inj (h3.symm.trans hsp)
    exact .lead _ _ _ _ hln hsp2 hm
  · rw [ite_eq_right fun h3 => hln ((leads_iff h t).1 h3)] at h2
    obtain rfl := (Option.some.inj h2).symm
    exact .lane _ hln hm

theorem alloc_lines : ((List.range len).all fun p => match (line p).2 with | .alloc .. => Nat.beq p 146 | .dealloc .. => Nat.beq p 5771 | .relinquish => false | _ => true) = true ∧ line 146 = (none, .alloc (.disp 116 32 0) (.reg 117)) ∧ rd (bankAt 146) (.reg 117) = some (.lit 512) ∧
    rd (bankAt 146) (.disp 116 32 0) = some (.disp (.binary (.add 32) (.unary .mov (.disp (.var 4) 64 1024)) (.lit 229760)) 32 0) ∧ line 5771 = (none, .dealloc (.reg 5130) (.reg 5131)) ∧ rd (bankAt 5771) (.reg 5130) = some (.lit 0) ∧ rd (bankAt 5771) (.reg 5131) = some (.lit 512) := by decide +kernel

namespace World
/-- The allocation's operands: where the word lies that tells a block its column, and all 512 columns. -/
theorem at146 {rc : Rec} (hr : (W.runs t)[i]? = some rc) (hpc : W.pc t i = 146) : line (W.st t i).pc = (none, .alloc (.disp 116 32 0) (.reg 117)) ∧ (W.st t i).val (env k t) (.disp 116 32 0) = some (adr t.1 229760) ∧ (W.st t i).val (env k t) (.reg 117) = some 512 := by
  have N := W.nx hr
  obtain ⟨-, h1, h2, h3, -⟩ := alloc_lines
  have hp : (W.st t i).pc = 146 := hpc
  refine ⟨(congrArg line hpc).trans h1, (rd_ok N.win N.lt32 N.on.2 (by rw [hp]; exact h3)).trans ?_, rd_ok N.win N.lt32 N.on.2 (by rw [hp]; exact h2)⟩
  have h4 : W.ρ t i 4 = rk t * 2 ^ 24 := N.win.trans (W.set.window t)
  have h5 : rk t < 2 := Nat.mod_lt _ (by decide)
  rw [show (1024 : Int) = ((1024 : Nat) : Int) from rfl, show (0 : Int) = ((0 : Nat) : Int) from rfl, disp_eval, adr_def, show ∀ x : Term, (Term.binary (.add 32) (.unary .mov x) (.lit 229760)).eval (W.ρ t i) = AluOp.apply (.add 32) [x.eval (W.ρ t i), 229760] from fun _ => rfl, op_add, disp_eval, show (Term.var 4).eval (W.ρ t i) = W.ρ t i 4 from rfl, h4]
  refine congrArg some ?_
  change (((rk t * 2 ^ 24 + 1024) % 2 ^ 64 + 229760) % 2 ^ 32 + 0) % 2 ^ 32 = rk t * 2 ^ 24 + 1024 + 229760
  generalize rk t = r at h5
  omega
theorem at5771 {rc : Rec} (hr : (W.runs t)[i]? = some rc) (hpc : W.pc t i = 5771) : line (W.st t i).pc = (none, .dealloc (.reg 5130) (.reg 5131)) ∧ (W.st t i).val (env k t) (.reg 5130) = some 0 ∧ (W.st t i).val (env k t) (.reg 5131) = some 512 := by
  have N := W.nx hr
  obtain ⟨-, -, -, -, h1, h2, h3⟩ := alloc_lines
  have hp : (W.st t i).pc = 5771 := hpc
  exact ⟨(congrArg line hpc).trans h1, rd_ok N.win N.lt32 N.on.2 (by rw [hp]; exact h2), rd_ok N.win N.lt32 N.on.2 (by rw [hp]; exact h3)⟩
end World
end Lachesis.MegaMoeEightGpus
