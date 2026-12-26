import Kernels.FA4Causal.Code
import Proofs.Kit.Input
import Proofs.Kit.Field
import Proofs.Kit.Phased
import Proofs.Kit.Warp.Count
import Proofs.Kit.Launch

/-! # What a thread of an admitted launch finds: its lines, its registers, its bytes -/

namespace Lachesis.FA4Causal
open Front

structure Setup (k : KLaunch) (d : KDecoded) (q : Call) : Prop where
  host : Contract k q
  admits : k.Admits d
  dec : Decoded d

abbrev Thread (k : KLaunch) := Fin k.nctas × Fin k.nthreads
abbrev env (k : KLaunch) (d : KDecoded) (t : Thread k) := (k.prog d).env t
/-- A thread's warp and lane. -/
abbrev wp {k : KLaunch} (t : Thread k) : Nat := t.2.val / 32
abbrev ln {k : KLaunch} (t : Thread k) : Nat := t.2.val % 32

/-- Byte `o` of block `c`'s shared array. -/
def sm (c o : Nat) : Loc := .byte smem (some (c, none)) o
/-- Its address. -/
def adr (o : Nat) : Nat := 1024 + o
def smBytes : Nat := 232448
theorem adr_eq (o : Nat) : adr o = 1024 + o := rfl
theorem adr_add (o j : Nat) : adr o + j = adr (o + j) := by unfold adr; omega
theorem sm_eq (c o : Nat) : sm c o = .byte smem (some (c, none)) o := rfl

/-- The blocks of the grid, one for each tile. -/
def Call.nblocks (q : Call) : Nat := q.blocks * q.heads * q.batches

variable {k : KLaunch} {d : KDecoded} {q : Call}

theorem mapM_all {α β : Type} {f : α → Option β} {g : α → β} : ∀ {l : List α}, (∀ a ∈ l, f a = some (g a)) → l.mapM f = some (l.map g)
  | [], _ => rfl
  | a :: l, h => by simp [List.mapM_cons, h a (.head _), mapM_all fun b hb => h b (.tail _ hb)]

namespace Setup
variable (h : Setup k d q) (t : Thread k)
include h

theorem code {i : Nat} (hi : Nat.blt i 5840 = true) : (env k d t).code[i]? = some (line i) := by
  change d.body[i]? = _
  have hi : i < 5840 := Nat.le_of_ble_eq_true hi
  rw [h.dec.body, List.getElem?_map, List.getElem?_range hi]; rfl

theorem length : (env k d t).code.length = 5840 := by
  change d.body.length = _
  rw [h.dec.body, List.length_map, List.length_range]

theorem nthreads : k.nthreads = 512 := by simp [KLaunch.nthreads, h.host.block]
theorem tid : t.2.val < 512 := by have := t.2.isLt; have := h.nthreads; omega
theorem wp_lt : wp t < 16 := Nat.div_lt_of_lt_mul (h.tid t)
theorem nctas : k.nctas = q.nblocks := by simp [KLaunch.nctas, h.host.grid, Call.nblocks]
theorem cta : t.1.val < q.nblocks := by have := t.1.isLt; have := h.nctas; omega

theorem blocks_pos : 0 < q.blocks := by have := h.host.sizes; unfold Call.blocks; omega

/-! ## Clusters of one block -/

theorem vol : PTX.vol k.cluster = 1 := by rw [h.host.cluster]; rfl
theorem rank (c : Nat) : (k.clusters).rank c = 0 := by
  simp [KLaunch.clusters, h.host.cluster, Clusters.rank, Clusters.place, pos, Nat.mod_one]
theorem ctaOf (c : Nat) : (k.clusters).cta c 0 = c := by
  have : k.clusters = ⟨k.grid, (1, 1, 1)⟩ := by rw [KLaunch.clusters, h.host.cluster]
  rw [this, Clusters.cta_one]
theorem clu (c : Nat) : (k.clusters).clu c = c :=
  h.ctaOf c

theorem window : (env k d t).window = 0 := by
  change (k.clusters).rank t.1.val * PTX.ctaSharedWindow = _
  rw [h.rank, Nat.zero_mul]


theorem lanes : (env k d t).lanes = full := by
  change (k.env d t.1 t.2).lanes = full
  rw [KLaunch.env_lanes, List.filter_eq_self.mpr]
  · decide +kernel
  · intro a ha
    have := h.tid t; have := h.nthreads
    rw [List.mem_range] at ha
    rw [decide_eq_true_eq]; omega

theorem peers : (env k d t).peers full = 32 := Warp.peers (d := d) (by rw [h.nthreads]) t

/-- The registers at the start: the thread's number, and the block's place in the grid. -/
theorem initial : (env k d t).start.regs = fun r => [t.2.val, t.1.val % q.blocks, t.1.val / q.blocks % q.heads, t.1.val / (q.blocks * q.heads)][r]? := by
  funext r
  have regs := (k.kenv d t.1 t.2).initial r
  rw [h.dec.sregs] at regs
  change (k.env d t.1 t.2).initial r = _
  rw [regs]
  rcases r with _ | _ | _ | _ | r
  · change some (t.2.val % k.block.1) = some t.2.val
    rw [h.host.block]; exact congrArg some (Nat.mod_eq_of_lt (h.tid t))
  · change some (t.1.val % k.grid.1) = _
    rw [h.host.grid]; rfl
  · change some (t.1.val / k.grid.1 % k.grid.2.1) = _
    rw [h.host.grid]; rfl
  · change some (t.1.val / (k.grid.1 * k.grid.2.1)) = _
    rw [h.host.grid]; rfl
  · simp

/-! ## Shared bytes -/

theorem sharedVars : ((d.vars k.dyn).vars.filter (·.space == .shared)) = [{ smemVar with size := smBytes }] := h.dec.shared _ h.host.dyn

theorem locSm {c u al o : Nat} (ho : o < smBytes) (ha : o % al = 0) (hal : 1024 % al = 0) :
    (d.vars k.dyn).locate c u .shared al (1024 + o) = some (sm c o) := by
  rw [Vars.locate, h.sharedVars]
  simp [smemVar, ha, hal, ho, sm]

/-- A block's own window, by either name. -/
theorem own {w : Win} (hw : w = .sp .shared ∨ w = .cluster) {al o : Nat} (ho : o < smBytes) (ha : o % al = 0) (hal : 1024 % al = 0) :
    (env k d t).locate w al (adr o) = some (sm t.1 o) := by
  have hs : smBytes = 232448 := rfl
  have e : (1024 + o) / PTX.ctaSharedWindow = 0 := by change _ / 2 ^ 24 = _; omega
  have e' : (1024 + o) % PTX.ctaSharedWindow = 1024 + o := by change _ % 2 ^ 24 = _; omega
  rcases hw with rfl | rfl
  · change (d.vars k.dyn).locateIn (k.clusters) t.1 t.2 (.sp .shared) al (adr o) = _
    simp only [Vars.locateIn, h.rank, adr, e, e', ↓reduceIte]
    exact h.locSm ho ha hal
  · change (d.vars k.dyn).locateIn (k.clusters) t.1 t.2 .cluster al (adr o) = _
    simp only [Vars.locateIn, adr, show PTX.vol k.clusters.shape = 1 from h.vol, e, e', Nat.one_pos, ↓reduceIte]
    rw [h.ctaOf]
    exact h.locSm ho ha hal

theorem mapa {x : Nat} (hx : x < 2 ^ 24) : (env k d t).mapa x 0 = some x := by
  change mapaOf (PTX.vol k.cluster) _ _ = _
  have e : x / PTX.ctaSharedWindow = 0 := by change _ / 2 ^ 24 = _; omega
  have e' : x % PTX.ctaSharedWindow = x := by change _ % 2 ^ 24 = _; omega
  rw [h.vol, mapaOf, e, e', ite_eq_left (by omega)]; simp

theorem bytesOwn {w : Win} (hw : w = .sp .shared ∨ w = .cluster) {al n o : Nat} (hn : o + n ≤ smBytes) (h0 : 0 < n) (ha : o % al = 0) (hal : 1024 % al = 0) :
    (env k d t).bytes w al n (adr o) = some ((List.range n).map fun j => sm t.1 (o + j)) := by
  simp only [Env.bytes, h.own t hw (show o < smBytes by omega) ha hal, Option.isSome_some, guard, ↓reduceIte, Option.bind_eq_bind, Option.pure_def, Option.bind_some]
  refine mapM_all fun j hj => ?_
  rw [List.mem_range] at hj
  rw [adr_add]; exact h.own t hw (by omega) (Nat.mod_one _) (Nat.mod_one _)

/-! ## The parameters -/

theorem params : d.params = pars := h.dec.params

end Setup

theorem par_shape : ∀ j < 30, ∀ w ∈ pars[j]?, w.base = 2 ^ 18 * (j + 1) ∧ w.name = parName j ∧ w.space = .param ∧ w.size ≤ 2 ^ 18 := by
  intro j hj w hw
  have : pars[j]? = (parSizes[j]?).map fun p => (⟨parName j, .param, 2 ^ 18 * (j + 1), p.1, p.2, []⟩ : Var) := by
    unfold pars; rw [List.getElem?_map, List.getElem?_zipIdx]; cases parSizes[j]? <;> simp
  rw [this] at hw
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 hw
  have key : ∀ p ∈ parSizes, p.1 ≤ 2 ^ 18 := by decide
  exact ⟨rfl, rfl, rfl, key p (List.mem_of_getElem? hp)⟩

namespace Setup
variable (h : Setup k d q) (t : Thread k)
include h

theorem par {i : Nat} (v : Var) (hv : pars[i]? = some v) {o al : Nat} (ho : o < v.size) (ha : o % al = 0) (hal : v.align % al = 0) (hb : 2 ^ 18 * (i + 1) % al = 0) :
    (env k d t).locate (.sp .param) al (2 ^ 18 * (i + 1) + o) = some (.byte (parName i) none o) := by
  change (d.vars k.dyn).locateIn (k.clusters) t.1 t.2 (.sp .param) al _ = _
  simp only [Vars.locateIn]
  rw [d.vars_locate _ (by decide), Vars.locate, show d.V.vars.filter (·.space == .param) = _ from h.params]
  have hi : i < 30 := (List.getElem?_eq_some_iff.1 hv).1
  obtain ⟨b, n, s, z⟩ := par_shape i hi v hv
  refine Front.findSome?_unique (a := v) ?_ (List.mem_of_getElem? hv) ?_
  · simp [b, n, s, ho, ha, hal]
  · intro w hw hne
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hw
    have hj' : j < 30 := (List.getElem?_eq_some_iff.1 hj).1
    obtain ⟨b', -, -, z'⟩ := par_shape j hj' w hj
    have : i ≠ j := by rintro rfl; exact hne (Option.some.inj (hj.symm.trans hv))
    rw [ite_eq_right]
    simp only [Bool.and_eq_true, decide_eq_true_eq, b']
    omega

/-- `n` bytes of a parameter from `o` on. -/
theorem parBytes {i al n o : Nat} (v : Var) (hv : pars[i]? = some v) (ho : o + n ≤ v.size) (h0 : 0 < n) (ha : o % al = 0) (hal : v.align % al = 0) (hb : 2 ^ 18 * (i + 1) % al = 0) :
    (env k d t).bytes (.sp .param) al n (2 ^ 18 * (i + 1) + o) = some ((List.range n).map fun j => .byte (parName i) none (o + j)) := by
  simp only [Env.bytes, h.par t v hv (show o < v.size by omega) ha hal hb, Option.isSome_some, guard, ↓reduceIte, Option.bind_eq_bind, Option.pure_def, Option.bind_some]
  refine mapM_all fun j hj => ?_
  rw [List.mem_range] at hj
  rw [Nat.add_assoc]
  exact h.par t v hv (by omega) (Nat.mod_one _) (Nat.mod_one _) (Nat.mod_one _)

theorem noGlobal (c u al m : Nat) : (d.vars k.dyn).locateIn (k.clusters) c u (.sp .global) al m = none := by
  simp only [Vars.locateIn]
  rw [d.vars_locate _ (by decide), Vars.locate]
  refine List.findSome?_eq_none_iff.2 fun v hv => ?_
  obtain ⟨hv, hs⟩ := List.mem_filter.1 hv
  rw [h.dec.vars] at hv
  exfalso
  rcases List.mem_append.1 hv with hv | hv
  · have : v ∈ d.V.vars.filter (·.space == .param) := by rw [show d.V.vars.filter (·.space == .param) = pars from h.dec.params]; exact hv
    have := (List.mem_filter.1 this).2
    cases e : v.space <;> simp_all
  · obtain rfl := List.mem_singleton.1 hv; simp [smemVar] at hs

theorem global (al m : Nat) : (env k d t).locate (.sp .global) al m = k.allocLoc al m := by
  change (match (d.vars k.dyn).locateIn (k.clusters) t.1 t.2 (.sp .global) al m with | some l => some l | none => k.allocLoc al m) = _
  rw [h.noGlobal]

/-- A map, at its generic address. -/
theorem tmap {n : Nat} {m : Tmap} (hm : q.placed.lookup n = some m) : (env k d t).tmap n = some m := by
  change k.maps.lookup n = _
  rw [h.host.maps]; exact hm
end Setup

attribute [irreducible] adr sm

end Lachesis.FA4Causal
