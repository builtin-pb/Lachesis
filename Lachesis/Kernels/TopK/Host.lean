import Kernels.TopK.Code
import Proofs.Kit.Warp.Slots
import Proofs.Kit.Warp.Count
import Proofs.Kit.Input
import Proofs.Kit.Field
import Proofs.Kit.Memory

/-! # What a thread of an admitted launch finds: its lines, its registers, its bytes

A thread is one of 1,024 of a block; the block has the rank `rk` in the cluster of its row `rw`. A shared address is `rk * 2 ^ 24 + a`; `sl c a` is byte `a` of block `c`'s shared memory.
-/

namespace Lachesis.TopK
open Front

structure Setup (k : KLaunch) (d : KDecoded) : Prop where
  host : Contract k
  admits : k.Admits d
  dec : Decoded d

abbrev Thread (k : KLaunch) := Fin k.nctas × Fin k.nthreads
abbrev env (k : KLaunch) (d : KDecoded) (t : Thread k) := (k.prog d).env t

/-- The size of a block's part of the shared window. -/
abbrev W24 : Nat := 2 ^ 24

section
variable (k : KLaunch)
/-- The row of block `c`, its rank in the row's cluster, and the block of rank `r` in row `i`. -/
def rw_ (c : Nat) : Nat := c % rows k
def rk (c : Nat) : Nat := c / rows k
def ctaOf (i r : Nat) : Nat := i + rows k * r
end

/-- The shared variables as the launch lays them out. -/
def shVarsD : List Var := shVars.map fun v => if v.space = .shared ∧ some srVar.name = some v.name then { v with size := 156416 } else v

theorem findSome_congr {α β : Type} {f g : α → Option β} : ∀ {l : List α}, (∀ x ∈ l, f x = g x) → l.findSome? f = l.findSome? g
  | [], _ => rfl
  | a :: l, h => by rw [List.findSome?_cons, List.findSome?_cons, h a (.head _), findSome_congr fun x hx => h x (.tail _ hx)]

/-- The byte at address `a` of block `c`'s shared memory, for an access aligned to `al`. -/
def shLoc (al c a : Nat) : Option Loc := shVarsD.findSome? fun v => if v.base ≤ a && a < v.base + v.size && v.align % al == 0 && (a - v.base) % al == 0 then some (.byte v.name (some (c, none)) (a - v.base)) else none

variable {k : KLaunch} {d : KDecoded}

theorem pick {v : Var} {al c o : Nat} (ho : o < v.size) (hal : v.align % al = 0) (ha : o % al = 0) :
    (if v.base ≤ v.base + o && v.base + o < v.base + v.size && v.align % al == 0 && (v.base + o - v.base) % al == 0 then some (Loc.byte v.name (some (c, none)) (v.base + o - v.base)) else none) = some (.byte v.name (some (c, none)) o) := by
  simp [hal, ha, ho]

theorem one {f : Var → Option Loc} {v : Var} {l : Loc} (h : f v = some l) : [v].findSome? f = some l := by simp [h]

theorem shLoc_sr {al c o : Nat} (ho : o < 156416) (hal : 128 % al = 0) (ha : o % al = 0) : shLoc al c (1280 + o) = some (.byte srVar.name (some (c, none)) o) := by
  have hd : shVarsD = shVarsD.dropLast ++ [{ srVar with size := 156416 }] := by decide +kernel
  have hs : shVarsD.dropLast.all (fun v => v.base + v.size ≤ 1280) = true := by decide +kernel
  rw [shLoc, hd, List.findSome?_append, List.findSome?_eq_none_iff.2, Option.none_or]
  · exact one (pick (v := { srVar with size := 156416 }) (c := c) (o := o) ho hal ha)
  · intro v hv
    have := List.all_eq_true.1 hs v hv
    simp only [decide_eq_true_eq] at this
    simp; omega

namespace Setup
variable (h : Setup k d) (t : Thread k)
include h

theorem code {i : Nat} (hi : used i = true) : (env k d t).code[i]? = some (line i) := h.dec.body i hi
theorem nthreads : k.nthreads = 1024 := by simp [KLaunch.nthreads, PTX.vol, h.host.block]
theorem tid : t.2.val < 1024 := by have := t.2.isLt; have := h.nthreads; omega
theorem nctas : k.nctas = rows k * 8 := by simp [KLaunch.nctas, PTX.vol, h.host.grid]
theorem cta : t.1.val < rows k * 8 := by have := t.1.isLt; have := h.nctas; omega
theorem rows_pos : 0 < rows k := by have := h.host.rows_; omega
theorem rk_lt : rk k t.1 < 8 := Nat.div_lt_of_lt_mul (h.cta t)
theorem rw_lt (c : Nat) : rw_ k c < rows k := Nat.mod_lt _ h.rows_pos
omit h in
theorem _root_.Lachesis.TopK.ctaOf_self (c : Nat) : ctaOf k (rw_ k c) (rk k c) = c := Nat.mod_add_div _ _
theorem rw_ctaOf {i r : Nat} (hi : i < rows k) : rw_ k (ctaOf k i r) = i := by unfold rw_ ctaOf; rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]
theorem rk_ctaOf {i r : Nat} (hi : i < rows k) : rk k (ctaOf k i r) = r := by unfold rk ctaOf; rw [Nat.add_mul_div_left _ _ h.rows_pos, Nat.div_eq_of_lt hi, Nat.zero_add]

theorem pos_cta {c : Nat} (hc : c < rows k * 8) : pos k.grid c = (rw_ k c, rk k c, 0) := by
  have : c / rows k < 8 := Nat.div_lt_of_lt_mul hc
  simp only [pos, h.host.grid, rw_, rk, Nat.mod_eq_of_lt this, Nat.div_eq_of_lt hc]

theorem rank {c : Nat} (hc : c < rows k * 8) : (k.clusters).rank c = rk k c := by
  have : rk k c < 8 := Nat.div_lt_of_lt_mul hc
  simp only [Clusters.rank, Clusters.place, h.pos_cta hc, h.host.cluster, linearIndex, Nat.mod_one, Nat.mod_eq_of_lt this]; omega

theorem clusCta {c r : Nat} (hc : c < rows k * 8) (hr : r < 8) : (k.clusters).cta c r = ctaOf k (rw_ k c) r := by
  have : rk k c < 8 := Nat.div_lt_of_lt_mul hc
  simp only [Clusters.cta, Clusters.id, h.pos_cta hc, pos, h.host.cluster, h.host.grid, linearIndex, Nat.div_one, Nat.mod_one, Nat.div_eq_of_lt this, Nat.mod_eq_of_lt hr, ctaOf]
  have e : rk k c = c / rows k := rfl
  rw [e] at this
  have h0 : c / (rows k * 8) = 0 := Nat.div_eq_of_lt hc
  simp only [Nat.zero_mul, Nat.zero_add, Nat.add_zero, Nat.mul_zero, Nat.mul_one, Nat.div_eq_of_lt hr, rw_, rk, Nat.mod_eq_of_lt this, Nat.div_eq_of_lt this, h0]

theorem clu {c : Nat} (hc : c < rows k * 8) : (k.clusters).clu c = rw_ k c := by
  simp only [Clusters.clu]; rw [h.clusCta hc (by decide)]; simp [ctaOf]

theorem vol : PTX.vol k.cluster = 8 := by simp [PTX.vol, h.host.cluster]

theorem window : (env k d t).window = rk k t.1 * W24 := by
  change (k.clusters).rank t.1.val * PTX.ctaSharedWindow = _
  rw [h.rank (h.cta t)]; rfl

theorem mapa {a b : Nat} : (env k d t).mapa a b = if a / W24 < 8 ∧ b < 8 then some (b * W24 + a % W24) else none := by
  change mapaOf (PTX.vol k.cluster) a b = _
  rw [h.vol]; rfl

theorem lane : (env k d t).lane.val = t.2.val % 32 := rfl
theorem peers : (env k d t).peers full = 32 := Warp.peers (d := d) (by rw [h.nthreads]) t
theorem cluSize : (env k d t).cluSize = 8192 := by change PTX.vol k.cluster * k.nthreads = _; rw [h.vol, h.nthreads]
theorem ctaSize : (env k d t).ctaSize = 1024 := by change 32 * ((k.nthreads + 31) / 32) = _; rw [h.nthreads]
theorem round (n : Nat) : (env k d t).round n = .cround (rw_ k t.1) n := by
  change Loc.cround ((k.clusters).clu t.1) n = _; rw [h.clu (h.cta t)]

theorem lanes : (env k d t).lanes = full := by
  change (k.env d t.1 t.2).lanes = full
  rw [KLaunch.env_lanes, List.filter_eq_self.mpr]
  · decide +kernel
  · intro a ha
    have := h.tid t; have := h.nthreads
    rw [List.mem_range] at ha
    rw [decide_eq_true_eq]; omega

theorem initial : (env k d t).start.regs = fun r => [rk k t.1, rw_ k t.1, t.2.val, 8][r]? := by
  funext r
  have regs := (k.kenv d t.1 t.2).initial r
  rw [h.dec.sregs] at regs
  change (k.env d t.1 t.2).initial r = _
  rw [regs]
  rcases r with _ | _ | _ | _ | r
  · change some ((pos k.grid t.1).2.1) = _; rw [h.pos_cta (h.cta t)]; rfl
  · change some ((pos k.grid t.1).1) = _; rw [h.pos_cta (h.cta t)]; rfl
  · change some (t.2.val % k.block.1) = some t.2.val
    rw [h.host.block]; exact congrArg some (Nat.mod_eq_of_lt (h.tid t))
  · change some (PTX.vol k.cluster) = _; rw [h.vol]; rfl
  · simp

/-! ## The parameter -/

theorem params : d.params = [parameter] := by
  unfold KDecoded.params; rw [h.dec.vars]; decide +kernel

theorem names : (d.V.vars.map (·.name)).Nodup := by rw [h.dec.vars]; decide +kernel

theorem noParam : (d.body.all fun p => !Warp.writesParam p.2) = true := by
  rw [List.all_eq_true]; intro p hp
  have := List.all_eq_true.1 h.dec.kinds p hp
  unfold kind at this
  split at this <;> first | (cases this; done) | rfl

private theorem field_value (o w : Nat) :
    bytesNum (((List.range w).map fun b => Loc.byte parameter.name none (o+b)).map (k.init d)) = par k o w := by
  have ha := KLaunch.init_arg h.admits (by simp [h.params]) (show d.params[0]? = some parameter by rw [h.params]; rfl)
  let xs := ((List.range w).map fun b => Loc.byte parameter.name none (o+b)).map (k.init d)
  have len : xs.length = w := by simp [xs]
  have low : ∀ v ∈ xs, ∃ x < 256, v = .num x := by
    intro v hv
    obtain ⟨_, hl, rfl⟩ := List.mem_map.1 hv
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 hl
    exact ⟨_, Nat.mod_lt _ (by decide), ha _⟩
  change bytesNum xs = k.arg 0 / 256^o % 256^w
  rw [← Nat.mod_eq_of_lt (len ▸ bytesNum_lt low : bytesNum xs < 256^w)]
  apply mod_of_bytes
  intro i hi
  have he := bytesNum_byte low i _ (List.getElem?_eq_getElem (show i < xs.length by omega))
  simp only [xs, List.getElem_map, List.getElem_range, ha] at he
  rw [Nat.div_div_eq_div_mul, ← pow_add]
  exact (Val.num.inj he).symm

theorem varsD : (d.vars k.dyn).vars = parameter :: depot :: shVarsD := by
  unfold KDecoded.vars
  rw [h.dec.vars, h.dec.ext, h.host.dyn]
  simp only [List.map_cons, shVarsD]
  congr 1

theorem field_elems {off w m : Nat} (hw : 0 < w) (hm : 0 < m) (ha : 8 % (w*m) = 0) (ho : off % (w*m) = 0) (hb : off + w*m ≤ 40) :
    ∃ fps, (env k d t).elems (.sp .param) w m (262144+off) = some fps ∧
      fps.length = m ∧ (∀ fp ∈ fps, fp ≠ [] ∧ ∀ l ∈ fp, ∃ b, l = .byte parameter.name none b) ∧
      (∀ j < m, Warp.paramVal d k w (262144+off) j = par k (off+j*w) w) := by
  have here {o a : Nat} (h1 : o < 40) (h2 : 8 % a = 0) (h3 : o % a = 0) :
      (d.vars k.dyn).locate 0 0 .param a (262144+o) = some (.byte parameter.name none o) := by
    have hf : (d.vars k.dyn).vars.filter (·.space == .param) = [parameter] := by rw [h.varsD]; decide +kernel
    rw [Vars.locate, hf]
    simp [parameter, var, show 262144+o < 262184 by omega, h2, h3]
  have bound {j b : Nat} (hj : j < m) (hb' : b < w) : off+j*w+b < 40 := by
    have := Nat.mul_le_mul_right w hj
    rw [Nat.succ_mul, Nat.mul_comm m] at this
    omega
  let word (j : Nat) := (List.range w).map fun b => Loc.byte parameter.name none (off+j*w+b)
  have seq (j : Nat) (hj : j < m) :
      ((List.range w).mapM fun b => Warp.paramLoc d k (262144+off+j*w+b)) = some (word j) := by
    apply mapM_some
    intro b hb'
    rw [Nat.add_assoc 262144, Nat.add_assoc 262144]
    exact here (bound hj (List.mem_range.1 hb')) (Nat.mod_one _) (Nat.mod_one _)
  refine ⟨(List.range m).map word, ?_, by simp, ?_, ?_⟩
  · have hsize := Nat.mul_pos hw hm
    simp only [Env.elems, Warp.env_locate_param, here (show off < 40 by omega) ha ho,
      Option.isSome_some, guard, ↓reduceIte, Option.bind_eq_bind]
    exact mapM_some fun j hj => seq j (List.mem_range.1 hj)
  · intro fp hf
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hf
    refine ⟨fun e => by have := congrArg List.length e; simp [word] at this; omega, ?_⟩
    intro l hl
    obtain ⟨b, hb', rfl⟩ := List.mem_map.1 hl
    exact ⟨_, rfl⟩
  · intro j hj
    rw [Warp.paramVal, seq j hj]
    exact h.field_value _ _

/-! ## Shared addresses -/

theorem vars_sh (al c u a : Nat) : (d.vars k.dyn).locate c u .shared al a = shLoc al c a := by
  have hf : (d.vars k.dyn).vars.filter (·.space == .shared) = shVarsD := by rw [h.varsD]; decide +kernel
  rw [Vars.locate, hf, shLoc]
  refine findSome_congr fun v hv => ?_
  have : v.space = .shared := by have := List.all_eq_true.1 (show shVarsD.all (fun v => v.space = .shared) = true by decide +kernel) v hv; simpa using this
  rw [this]

theorem locate_sh (al n : Nat) : (env k d t).locate (.sp .shared) al n = if n / W24 = rk k t.1 then shLoc al t.1 (n % W24) else none := by
  change (d.vars k.dyn).locateIn (k.clusters) t.1 t.2 (.sp .shared) al n = _
  simp only [Vars.locateIn, h.rank (h.cta t), h.vars_sh]; rfl

theorem locate_clu (al n : Nat) : (env k d t).locate .cluster al n = if n / W24 < 8 then shLoc al (ctaOf k (rw_ k t.1) (n / W24)) (n % W24) else none := by
  change (d.vars k.dyn).locateIn (k.clusters) t.1 t.2 .cluster al n = _
  simp only [Vars.locateIn, show PTX.vol k.clusters.shape = 8 from h.vol, h.vars_sh]
  by_cases hn : n / W24 < 8
  · rw [ite_eq_left hn, ← h.clusCta (h.cta t) hn]; exact ite_eq_left hn
  · rw [ite_eq_right hn]; exact ite_eq_right hn

theorem locate_gl (al n : Nat) : (env k d t).locate (.sp .global) al n = k.allocLoc al n := by
  change k.locate d t.1 t.2 (.sp .global) al n = _
  have : (d.vars k.dyn).locateIn k.clusters t.1 t.2 (.sp .global) al n = none := by
    simp only [Vars.locateIn]
    unfold Vars.locate
    rw [h.varsD, List.filter_eq_nil_iff.2]
    · rfl
    · intro v hv
      have := List.all_eq_true.1 (show (parameter :: depot :: shVarsD).all (fun v => !(v.space == .global)) = true by decide +kernel) v hv
      simpa using this
  simp only [KLaunch.locate, this]
end Setup
#print axioms Setup.locate_clu
end Lachesis.TopK
