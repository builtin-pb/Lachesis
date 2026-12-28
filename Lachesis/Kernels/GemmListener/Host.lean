import Kernels.GemmListener.Code
import Proofs.Kit.Input
import Proofs.Kit.Field
import Proofs.Kit.Phased

/-! # What a thread of an admitted launch finds: its lines, its registers, its place, its bytes -/

namespace Lachesis.GemmListener
open Front

structure Setup (k : KLaunch) (d : KDecoded) : Prop where
  host : Contract k
  admits : k.Admits d
  dec : Decoded d

abbrev Thread (k : KLaunch) := Fin k.nctas × Fin k.nthreads
abbrev env (k : KLaunch) (d : KDecoded) (t : Thread k) := (k.prog d).env t

/-- The lane that warp `w` of block `c` elects, the same every time. -/
def chosen (k : KLaunch) (c w : Nat) : Nat := k.leader c w full % 32
theorem chosen_lt {k : KLaunch} (c w : Nat) : chosen k c w < 32 := Nat.mod_lt _ (by decide)

/-! ## Blocks by cluster and rank -/

/-- A block's rank in its cluster, 0 to 3, and the block of rank `r` in `c`'s cluster. -/
def rk (k : KLaunch) (c : Nat) : Nat := k.clusters.rank c
def bl (k : KLaunch) (c r : Nat) : Nat := k.clusters.cta c r

/-- Byte `o` of block `c`'s shared array; and its address, for all of the cluster, by the block's rank. -/
def sm (c o : Nat) : Loc := .byte smem (some (c, none)) o
def adr (r o : Nat) : Nat := r * 2 ^ 24 + 1024 + o
def smBytes : Nat := 230400
theorem sm_eq (c o : Nat) : sm c o = .byte smem (some (c, none)) o := rfl
theorem adr_eq (r o : Nat) : adr r o = r * 2 ^ 24 + 1024 + o := rfl
theorem adr_add (r o j : Nat) : adr r o + j = adr r (o + j) := by unfold adr; omega

theorem mapM_all {α β : Type} {f : α → Option β} {g : α → β} : ∀ {l : List α}, (∀ a ∈ l, f a = some (g a)) → l.mapM f = some (l.map g)
  | [], _ => rfl
  | a :: l, h => by simp [List.mapM_cons, h a (.head _), mapM_all fun b hb => h b (.tail _ hb)]

variable {k : KLaunch} {d : KDecoded}

namespace Setup
variable (h : Setup k d) (t : Thread k)
include h

theorem code {i : Nat} (hi : Nat.blt i 1958 = true) : (env k d t).code[i]? = some (text.line i) := by
  change d.body[i]? = _
  have hi : i < 1958 := Nat.le_of_ble_eq_true hi
  rw [h.dec.body, List.getElem?_map, List.getElem?_range hi]; rfl

theorem length : (env k d t).code.length = 1958 := by
  change d.body.length = _
  rw [h.dec.body, List.length_map, List.length_range]

theorem nthreads : k.nthreads = 256 := by simp [KLaunch.nthreads, h.host.block]
theorem tid : t.2.val < 256 := by have := t.2.isLt; have := h.nthreads; omega

/-- The grid: an even number of blocks each way, less than 2 ^ 31 and at most 65,535. -/
theorem grid : ∃ gx gy, k.grid = (gx, gy, 1) ∧ 0 < gx ∧ 0 < gy ∧ gx % 2 = 0 ∧ gy % 2 = 0 ∧ gx < 2 ^ 31 ∧ gy ≤ 65535 := by
  have hg := h.host.grid
  have h1 := h.host.rows.1; have h2 := h.host.columns.1
  have hd : 0 < down k := by unfold down; omega
  have ha : 0 < across k := by unfold across; omega
  obtain ⟨b1, b2, -⟩ := h.admits.grid
  split at hg <;> exact ⟨_, _, hg, by omega, by omega, by omega, by omega, by rw [hg] at b1; exact b1, by rw [hg] at b2; exact b2⟩

theorem tiles : k.clusters.Tiles := h.admits.tiles
theorem vol : PTX.vol k.cluster = 4 := by rw [h.host.cluster]; rfl
theorem cta : t.1.val < PTX.vol k.clusters.grid := t.1.isLt

theorem rk_lt (c : Nat) : rk k c < 4 := h.vol ▸ k.clusters.rank_lt h.tiles c
theorem bl_lt {c r : Nat} (hc : c < k.nctas) (hr : r < 4) : bl k c r < k.nctas := (k.clusters.cta_spec h.tiles hc (h.vol ▸ hr)).1
theorem rk_bl {c r : Nat} (hc : c < k.nctas) (hr : r < 4) : rk k (bl k c r) = r := (k.clusters.cta_spec h.tiles hc (h.vol ▸ hr)).2.1
theorem clu_bl {c r : Nat} (hc : c < k.nctas) (hr : r < 4) : k.clusters.clu (bl k c r) = k.clusters.clu c := (k.clusters.cta_spec h.tiles hc (h.vol ▸ hr)).2.2
theorem bl_rk {c : Nat} (hc : c < k.nctas) : bl k c (rk k c) = c := k.clusters.cta_rank h.tiles hc hc rfl
/-- Blocks of one cluster name it alike. -/
theorem bl_of_clu {c c' r : Nat} (hc : c < k.nctas) (hc' : c' < k.nctas) (hr : r < 4) (e : k.clusters.clu c' = k.clusters.clu c) : bl k c' r = bl k c r := by
  have := k.clusters.cta_rank h.tiles hc' (h.bl_lt hc hr) ((h.clu_bl hc hr).trans e.symm)
  rw [show k.clusters.rank (bl k c r) = r from h.rk_bl hc hr] at this
  exact this
theorem bl_bl {c r r' : Nat} (hc : c < k.nctas) (hr : r < 4) (hr' : r' < 4) : bl k (bl k c r) r' = bl k c r' := h.bl_of_clu hc (h.bl_lt hc hr) hr' (h.clu_bl hc hr)
theorem clu_eq (c : Nat) : k.clusters.clu c = bl k c 0 := rfl

theorem peer (c : Nat) : peerCta k.clusters c = some (bl k c (rk k c ^^^ 1)) := by
  have hr := h.rk_lt c
  have : k.clusters.rank c ^^^ 1 < 4 := by
    change rk k c ^^^ 1 < 4
    obtain e | e | e | e : rk k c = 0 ∨ rk k c = 1 ∨ rk k c = 2 ∨ rk k c = 3 := by omega
    all_goals rw [e]; decide
  unfold peerCta
  rw [show PTX.vol k.clusters.shape = 4 from h.vol, ite_eq_left this]; rfl

theorem window : (env k d t).window = rk k t.1 * 2 ^ 24 := rfl
theorem lane : (env k d t).lane.val = t.2.val % 32 := rfl
theorem word (n : Nat) : (env k d t).meet full n = .meet t.1 (t.2 / 32) full n := rfl

theorem lanes : (env k d t).lanes = full := by
  change (k.env d t.1 t.2).lanes = full
  rw [KLaunch.env_lanes, List.filter_eq_self.mpr]
  · decide +kernel
  · intro a ha
    have := h.tid t; have := h.nthreads
    rw [List.mem_range] at ha
    rw [decide_eq_true_eq]; omega

theorem mates : (env k d t).mates full = List.finRange 32 := by
  unfold Env.mates
  rw [h.lanes t]; decide +kernel
theorem peers : (env k d t).peers full = 32 := by unfold Env.peers; rw [h.mates t]; rfl

/-- The lane that a warp elects is the launch's. -/
theorem elected : (env k d t).elected full = some ⟨chosen k t.1 (t.2 / 32), Nat.mod_lt _ (by decide)⟩ :=
  k.env_elected d t.1 (by have := h.tid t; have := h.nthreads; omega)

theorem cluSize : (env k d t).cluSize = 1024 := by
  change PTX.vol k.cluster * k.nthreads = _
  rw [h.vol, h.nthreads]

/-- A block's column and row in the grid. -/
def _root_.Lachesis.GemmListener.cx (k : KLaunch) (c : Nat) : Nat := c % k.grid.1
def _root_.Lachesis.GemmListener.cy (k : KLaunch) (c : Nat) : Nat := c / k.grid.1

omit t in
theorem place {c : Nat} (hc : c < k.nctas) : pos k.grid c = (cx k c, cy k c, 0) ∧ cx k c < k.grid.1 ∧ cy k c < k.grid.2.1 ∧ rk k c = cx k c % 2 + 2 * (cy k c % 2) := by
  obtain ⟨gx, gy, hg, h1, h2, -⟩ := h.grid
  have hc : c < gx * gy := by simpa [KLaunch.nctas, hg, PTX.vol] using hc
  have hy : c / gx < gy := (Nat.div_lt_iff_lt_mul h1).2 (by rwa [Nat.mul_comm])
  have hz : c / (gx * gy) = 0 := Nat.div_eq_of_lt hc
  have hp : pos k.grid c = (cx k c, cy k c, 0) := by
    simp only [pos, cx, cy, hg, hz, Nat.mod_eq_of_lt hy]
  refine ⟨hp, by rw [cx, hg]; exact Nat.mod_lt _ h1, by rw [cy, hg]; exact hy, ?_⟩
  simp only [rk, Clusters.rank, Clusters.place, show k.clusters.grid = k.grid from rfl, hp, show k.clusters.shape = (2, 2, 1) from h.host.cluster]
  simp [h.host.cluster]

theorem initial : (env k d t).start.regs = fun r => [t.2.val, rk k t.1, cx k t.1, cx k t.1 % 2, cy k t.1 % 2, 0, cy k t.1, 0, k.grid.1, k.grid.2.1][r]? := by
  funext r
  have regs := (k.kenv d t.1 t.2).initial r
  rw [h.dec.sregs] at regs
  change (k.env d t.1 t.2).initial r = _
  rw [regs]
  have hp := (h.place t.1.isLt).1
  have ht := h.tid t
  have p1 : t.1.val % k.grid.1 = cx k t.1 := rfl
  have p2 : t.1.val / k.grid.1 % k.grid.2.1 = cy k t.1 := congrArg (·.2.1) hp
  have p3 : t.1.val / (k.grid.1 * k.grid.2.1) = 0 := congrArg (·.2.2) hp
  have hs := h.host.cluster
  have hb := h.host.block
  rcases r with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | r
  · change some (t.2.val % k.block.1) = some t.2.val
    rw [hb]; exact congrArg some (Nat.mod_eq_of_lt ht)
  · rfl
  · rfl
  · change some (t.1.val % k.grid.1 % k.cluster.1) = _; rw [hs]; rfl
  · change some (t.1.val / k.grid.1 % k.grid.2.1 % k.cluster.2.1) = _; rw [hs, p2]; rfl
  · change some (t.1.val / (k.grid.1 * k.grid.2.1) % k.cluster.2.2) = _; rw [p3]; simp
  · change some (t.1.val / k.grid.1 % k.grid.2.1) = _; rw [p2]; rfl
  · change some (t.1.val / (k.grid.1 * k.grid.2.1)) = _; rw [p3]; rfl
  · rfl
  · rfl
  · simp [specials]

/-! ## Shared bytes -/

theorem locSm {c u al o : Nat} (ho : o < smBytes) (ha : o % al = 0) (hal : 1024 % al = 0) :
    (d.vars k.dyn).locate c u .shared al (1024 + o) = some (sm c o) := by
  rw [Vars.locate, h.host.dyn, h.dec.shared]
  have ho : o < 230400 := ho
  have : 1024 + o < 231424 := by omega
  simp [smemVar, par, ha, hal, this, sm]

/-- A block's own window. -/
theorem own {al o : Nat} (ho : o < smBytes) (ha : o % al = 0) (hal : 1024 % al = 0) :
    (env k d t).locate (.sp .shared) al (adr (rk k t.1) o) = some (sm t.1 o) := by
  have hs : smBytes = 230400 := rfl
  change (d.vars k.dyn).locateIn (k.clusters) t.1 t.2 (.sp .shared) al (adr (rk k t.1) o) = _
  have e : (rk k t.1 * 2 ^ 24 + 1024 + o) / PTX.ctaSharedWindow = rk k t.1 := by change _ / 2 ^ 24 = _; omega
  have e' : (rk k t.1 * 2 ^ 24 + 1024 + o) % PTX.ctaSharedWindow = 1024 + o := by change _ % 2 ^ 24 = _; omega
  simp only [Vars.locateIn, show k.clusters.rank t.1 = rk k t.1 from rfl, adr, e, e', ↓reduceIte]
  exact h.locSm ho ha hal

/-- The cluster's window. -/
theorem all {r al o : Nat} (hr : r < 4) (ho : o < smBytes) (ha : o % al = 0) (hal : 1024 % al = 0) :
    (env k d t).locate .cluster al (adr r o) = some (sm (bl k t.1 r) o) := by
  have hs : smBytes = 230400 := rfl
  change (d.vars k.dyn).locateIn (k.clusters) t.1 t.2 .cluster al (adr r o) = _
  have e : (r * 2 ^ 24 + 1024 + o) / PTX.ctaSharedWindow = r := by change _ / 2 ^ 24 = _; omega
  have e' : (r * 2 ^ 24 + 1024 + o) % PTX.ctaSharedWindow = 1024 + o := by change _ % 2 ^ 24 = _; omega
  simp only [Vars.locateIn, adr, show PTX.vol k.clusters.shape = 4 from h.vol, e, e', hr, ↓reduceIte]
  exact h.locSm ho ha hal

theorem mapa {r x r' : Nat} (hr : r < 4) (hx : x < 2 ^ 24) (hr' : r' < 4) : (env k d t).mapa (r * 2 ^ 24 + x) r' = some (r' * 2 ^ 24 + x) := by
  change mapaOf (PTX.vol k.cluster) _ _ = _
  have e : (r * 2 ^ 24 + x) / PTX.ctaSharedWindow = r := by change _ / 2 ^ 24 = _; omega
  have e' : (r * 2 ^ 24 + x) % PTX.ctaSharedWindow = x := by change _ % 2 ^ 24 = _; omega
  rw [h.vol, mapaOf, e, e', ite_eq_left ⟨hr, hr'⟩]; rfl

theorem mapaAdr {r o r' : Nat} (hr : r < 4) (ho : o < smBytes) (hr' : r' < 4) : (env k d t).mapa (adr r o) r' = some (adr r' o) := by
  have hs : smBytes = 230400 := rfl
  rw [adr, adr, Nat.add_assoc, h.mapa t hr (by omega) hr', ← Nat.add_assoc]

theorem mapa_none {a r : Nat} (hr : 4 ≤ r) : (env k d t).mapa a r = none := by
  change mapaOf (PTX.vol k.cluster) _ _ = _
  rw [h.vol, mapaOf, ite_eq_right (by omega)]

/-- The rank in an address. -/
theorem rankOf {r o : Nat} (hr : r < 4) (ho : o < smBytes) : (env k d t).rank (adr r o) = some r := by
  have hs : smBytes = 230400 := rfl
  unfold Env.rank
  rw [List.find?_range_eq_some]
  refine ⟨?_, List.mem_range.2 (by omega), fun j hj => ?_⟩
  · rw [h.mapaAdr t hr ho hr]; exact beq_self_eq_true _
  · rw [h.mapaAdr t hr ho (by omega), beq_eq_false_iff_ne.2 (by rw [Ne, Option.some.injEq, adr, adr]; omega)]; rfl

theorem everyCta : (env k d t).everyCta = 15 := by
  have e (r : Nat) : ((env k d t).mapa (env k d t).window r).isSome = decide (r < 4) := by
    by_cases hr : r < 4
    · have := h.mapa t (h.rk_lt t.1) (x := 0) (by decide) hr
      rw [Nat.add_zero] at this
      rw [h.window, this]; simp [hr]
    · rw [h.mapa_none t (by omega)]; simp [hr]
  unfold Env.everyCta
  simp only [e]; decide +kernel

theorem bytesOwn {al n o : Nat} (hn : o + n ≤ smBytes) (h0 : 0 < n) (ha : o % al = 0) (hal : 1024 % al = 0) :
    (env k d t).bytes (.sp .shared) al n (adr (rk k t.1) o) = some ((List.range n).map fun j => sm t.1 (o + j)) := by
  simp only [Env.bytes, h.own t (show o < smBytes by omega) ha hal, Option.isSome_some, guard, ↓reduceIte, Option.bind_eq_bind, Option.pure_def, Option.bind_some]
  refine mapM_all fun j hj => ?_
  rw [List.mem_range] at hj
  rw [adr_add]; exact h.own t (by omega) (Nat.mod_one _) (Nat.mod_one _)

theorem bytesAll {r al n o : Nat} (hr : r < 4) (hn : o + n ≤ smBytes) (h0 : 0 < n) (ha : o % al = 0) (hal : 1024 % al = 0) :
    (env k d t).bytes .cluster al n (adr r o) = some ((List.range n).map fun j => sm (bl k t.1 r) (o + j)) := by
  simp only [Env.bytes, h.all t hr (show o < smBytes by omega) ha hal, Option.isSome_some, guard, ↓reduceIte, Option.bind_eq_bind, Option.pure_def, Option.bind_some]
  refine mapM_all fun j hj => ?_
  rw [List.mem_range] at hj
  rw [adr_add]; exact h.all t hr (by omega) (Nat.mod_one _) (Nat.mod_one _)

/-! ## The parameter -/

omit t in
theorem params : d.params = [par] := by
  unfold KDecoded.params; rw [h.dec.vars]; rfl
omit t in
theorem nonshared : d.V.vars.filter (·.space != .shared) = [par] := by rw [h.dec.vars]; rfl

/-- The bytes of a field at an offset that its size divides. -/
theorem parBytes {o w : Nat} (hw : 0 < w) (hal : 128 % w = 0) (ho : o % w = 0) (he : o + w ≤ 2048) :
    (env k d t).bytes (.sp .param) w w (262144 + o) = some ((List.range w).map fun j => .byte par.name none (o + j)) := by
  have loc {al x : Nat} (hx : x < 2048) (ha : 128 % al = 0) (hx' : x % al = 0) : (env k d t).locate (.sp .param) al (262144 + x) = some (.byte par.name none x) := by
    change (d.vars k.dyn).locateIn (k.clusters) t.1 t.2 (.sp .param) al _ = _
    simp only [Vars.locateIn]
    rw [d.vars_locate _ (by decide), Vars.locate, show d.V.vars.filter (·.space == .param) = _ from h.params]
    have : 262144 + x < 264192 := by omega
    simp [par, this, ha, hx']
  simp only [Env.bytes, loc (show o < 2048 by omega) hal ho, Option.isSome_some, guard, ↓reduceIte, Option.bind_eq_bind, Option.pure_def, Option.bind_some]
  refine mapM_all fun j hj => ?_
  rw [List.mem_range] at hj
  rw [Nat.add_assoc]
  exact loc (by omega) (Nat.mod_one _) (Nat.mod_one _)

omit t in
theorem parInit (b : Nat) : k.init d (.byte par.name none b) = .num (k.arg 0 / 256 ^ b % 256) :=
  KLaunch.init_arg h.admits (by rw [h.params]; simp) (i := 0) (by rw [h.params]; rfl) b

/-! ## Global bytes -/

theorem noGlobal (c u al m : Nat) : (d.vars k.dyn).locateIn (k.clusters) c u (.sp .global) al m = none := by
  simp only [Vars.locateIn, d.vars_locate _ (sp := .global) (by decide)]
  exact d.locate_none h.nonshared (by simp [par]) (by decide) (by decide) _ _ _ _

theorem global (al m : Nat) : (env k d t).locate (.sp .global) al m = k.allocLoc al m := by
  change k.locate d t.1 t.2 (.sp .global) al m = _
  simp only [KLaunch.locate, h.noGlobal]

omit t in
theorem allocAt {q n a al : Nat} (hb : k.Buffer q n) (hq : q ≤ a) (hn : a + al ≤ q + n) (h0 : 0 < al) (ha : a % al = 0) :
    ∃ l, k.allocLoc al a = some l ∧ k.allocLoc 1 a = some l ∧ ∃ i o, l = .heap i o := by
  obtain ⟨A, hA, hlo, hhi⟩ := hb
  obtain ⟨i, hidx⟩ := List.mem_iff_getElem?.1 hA
  have dis (b : Nat) (B : Alloc) (hB : k.allocs[b]? = some B) (hne : b ≠ i) := h.admits.apart b i B A hB hidx hne
  exact ⟨_, allocLoc_eq k hidx (by omega) (by omega) ha h0 dis, allocLoc_eq k hidx (by omega) (by omega) (Nat.mod_one _) Nat.one_pos dis, _, _, rfl⟩

end Setup

/-- The `n` global bytes from address `a`. -/
def gl (k : KLaunch) (a n : Nat) : List Loc := ((List.range n).mapM fun j => k.allocLoc 1 (a + j)).getD []

theorem mem_gl {a n : Nat} {l : Loc} (hl : l ∈ gl k a n) : ∃ j < n, k.allocLoc 1 (a + j) = some l := by
  unfold gl at hl
  cases hm : (List.range n).mapM fun j => k.allocLoc 1 (a + j) with
  | none => simp [hm] at hl
  | some ls =>
    rw [hm, Option.getD_some] at hl
    obtain ⟨j, hj, hl⟩ := mapM_mem hm _ hl
    exact ⟨j, List.mem_range.1 hj, hl⟩

namespace Setup
variable (h : Setup k d) (t : Thread k)
include h

omit t in
theorem gl_get {q n a w : Nat} (hb : k.Buffer q n) (hq : q ≤ a) (hn : a + w ≤ q + n) :
    (List.range w).mapM (fun j => k.allocLoc 1 (a + j)) = some (gl k a w) ∧ (gl k a w).length = w ∧ ∀ (j : Nat) l, (gl k a w)[j]? = some l ↔ j < w ∧ k.allocLoc 1 (a + j) = some l := by
  have : (List.range w).mapM (fun j => k.allocLoc 1 (a + j)) = some (gl k a w) := by
    have := mapM_isSome (l := List.range w) (f := fun j => k.allocLoc 1 (a + j)) fun j hj => by
      rw [List.mem_range] at hj
      obtain ⟨l, h1, -⟩ := h.allocAt hb (a := a + j) (al := 1) (by omega) (by omega) Nat.one_pos (Nat.mod_one _)
      rw [h1]; rfl
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 this
    rw [gl, hx, Option.getD_some]
  obtain ⟨h1, h2⟩ := Front.mapM_getElem? this
  rw [List.length_range] at h1
  refine ⟨this, h1, fun j l => ?_⟩
  rw [← h2 j]
  by_cases hj : j < w
  · simp [hj]
  · simp [List.getElem?_eq_none (show (List.range w).length ≤ j by simpa using hj), hj]

theorem glBytes {q n a w : Nat} (hb : k.Buffer q n) (hq : q ≤ a) (hn : a + w ≤ q + n) (hw : 0 < w) (ha : a % w = 0) :
    (env k d t).bytes (.sp .global) w w a = some (gl k a w) := by
  obtain ⟨l, h1, -⟩ := h.allocAt hb hq hn hw ha
  simp only [Env.bytes, h.global, h1, Option.isSome_some, guard, ↓reduceIte, Option.bind_eq_bind, Option.pure_def, Option.bind_some, (h.gl_get hb hq hn).1]

end Setup
attribute [irreducible] adr sm rk bl

theorem pair_eq {t : Thread k} (h : Setup k d) : (env k d t).pair = some (pairOf k.clusters t.1) := by
  change (if d.paired then _ else _) = _
  rw [h.dec.paired]; rfl
theorem rank_window {t : Thread k} (h : Setup k d) : (env k d t).rank (env k d t).window = some (rk k t.1) := by
  have hr := h.rk_lt t.1
  have e (r) (hr' : r < 4) : (env k d t).mapa (env k d t).window r = some (r * 2 ^ 24) := by
    have := h.mapa t hr (x := 0) (by decide) hr'
    rw [Nat.add_zero, Nat.add_zero] at this
    rw [h.window t]; exact this
  unfold Env.rank
  rw [List.find?_range_eq_some]
  refine ⟨?_, List.mem_range.2 (by omega), fun j hj => ?_⟩
  · rw [e _ hr, h.window t]; exact beq_self_eq_true _
  · rw [e j (by omega), h.window t, beq_eq_false_iff_ne.2 (by rw [Ne, Option.some.injEq]; omega)]; rfl
theorem side_eq {t : Thread k} (h : Setup k d) : (env k d t).side = rk k t.1 % 2 := by unfold Env.side; rw [pair_eq h, rank_window h]; rfl
/-- An address of Tensor Memory names a cell of the block or nothing. -/
theorem tmem_cell {t : Thread k} {al A : Nat} {l : Loc} (h : (env k d t).locate (.sp .tmem) al A = some l) : ∃ r q, l = .cell t.1 r q := by
  change (d.vars k.dyn).locateIn (k.clusters) t.1 t.2 (.sp .tmem) al _ = _ at h
  simp only [Vars.locateIn] at h
  split at h <;> cases h
  exact ⟨_, _, rfl⟩

/-- A block is known by its cluster and its rank. -/
theorem block_ext (S : Setup k d) {c c' : Nat} (hc : c < k.nctas) (hc' : c' < k.nctas) (h : bl k c 0 = bl k c' 0) (hr : rk k c = rk k c') : c = c' := by
  rw [← S.bl_rk hc, ← S.bl_rk hc', ← S.bl_bl hc (show 0 < 4 by decide) (S.rk_lt c), h, S.bl_bl hc' (show 0 < 4 by decide) (S.rk_lt c), hr]

end Lachesis.GemmListener
