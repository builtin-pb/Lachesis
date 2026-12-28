import Kernels.Llama4RoutingNext.Code
import Proofs.Kit.Warp.Slots
import Proofs.Kit.Warp.Count
import Proofs.Kit.Input
import Proofs.Kit.Field

/-! # What a thread of an admitted launch finds: its lines, its registers, its bytes -/

namespace Lachesis.Llama4RoutingNext
open Front

structure Setup (k : KLaunch) (d : KDecoded) : Prop where
  host : Contract k
  admits : k.Admits d
  dec : Decoded d

abbrev Thread (k : KLaunch) := Fin k.nctas × Fin k.nthreads
abbrev env (k : KLaunch) (d : KDecoded) (t : Thread k) := (k.prog d).env t

variable {k : KLaunch} {d : KDecoded}

namespace Setup
variable (h : Setup k d) (t : Thread k)
include h

theorem code {i : Nat} (hi : Nat.blt i 2919 = true) : (env k d t).code[i]? = some (line i) := by
  change d.body[i]? = _
  have hi : i < 2919 := Nat.le_of_ble_eq_true hi
  rw [h.dec.body, List.getElem?_map, List.getElem?_range hi]; rfl

theorem length : (env k d t).code.length = 2919 := by
  change d.body.length = _
  rw [h.dec.body, List.length_map, List.length_range]

theorem nthreads : k.nthreads = 128 := by simp [KLaunch.nthreads, h.host.block]
theorem tid : t.2.val < 128 := by have := t.2.isLt; have := h.nthreads; omega
theorem nctas : k.nctas = k.grid.1 := by simp [KLaunch.nctas, h.host.grid]
theorem cta : t.1.val < k.grid.1 := by have := t.1.isLt; have := h.nctas; omega

theorem window : (env k d t).window = 0 := by
  change (k.clusters).rank t.1.val * PTX.ctaSharedWindow = 0
  rw [KLaunch.clusters, h.host.cluster, Clusters.rank_one, Nat.zero_mul]

theorem lane : (env k d t).lane.val = t.2.val % 32 := rfl

theorem peers : (env k d t).peers full = 32 := Warp.peers (d := d) (by rw [h.nthreads]) t

theorem lanes : (env k d t).lanes = full := by
  change (k.env d t.1 t.2).lanes = full
  rw [KLaunch.env_lanes, List.filter_eq_self.mpr]
  · decide +kernel
  · intro a ha
    have := h.tid t; have := h.nthreads
    rw [List.mem_range] at ha
    rw [decide_eq_true_eq]; omega

theorem initial : (env k d t).start.regs = fun r => [t.2.val, t.2.val % 32, t.1.val, k.grid.1][r]? := by
  funext r
  have regs := (k.kenv d t.1 t.2).initial r
  rw [h.dec.sregs] at regs
  change (k.env d t.1 t.2).initial r = _
  rw [regs]
  rcases r with _ | _ | _ | _ | r
  · change some (t.2.val % k.block.1) = some t.2.val
    rw [h.host.block]; exact congrArg some (Nat.mod_eq_of_lt (h.tid t))
  · rfl
  · exact congrArg some (Nat.mod_eq_of_lt (h.cta t))
  · rfl
  · simp

/-! ## The parameter -/

theorem params : d.params = [parameter] := by
  unfold KDecoded.params; rw [h.dec.vars]; decide +kernel

theorem names : (d.V.vars.map (·.name)).Nodup := by rw [h.dec.vars]; decide +kernel

theorem noParam : (d.body.all fun p => !Warp.writesParam p.2) = true := by rw [h.dec.body]; decide +kernel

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

theorem field_elems {off w m : Nat} (hw : 0 < w) (hm : 0 < m) (ha : 8 % (w*m) = 0) (ho : off % (w*m) = 0) (hb : off + w*m ≤ 200) :
    ∃ fps, (env k d t).elems (.sp .param) w m (262144+off) = some fps ∧
      fps.length = m ∧ (∀ fp ∈ fps, fp ≠ [] ∧ ∀ l ∈ fp, ∃ b, l = .byte parameter.name none b) ∧
      (∀ j < m, Warp.paramVal d k w (262144+off) j = par k (off+j*w) w) := by
  have here {o a : Nat} (h1 : o < 200) (h2 : 8 % a = 0) (h3 : o % a = 0) :
      (d.vars k.dyn).locate 0 0 .param a (262144+o) = some (.byte parameter.name none o) := by
    rw [KDecoded.vars_none h.dec.ext, Vars.locate, show d.V.vars.filter (·.space == .param) = _ from h.params]
    simp [parameter, show 262144+o < 262344 by omega, h2, h3]
  have bound {j b : Nat} (hj : j < m) (hb' : b < w) : off+j*w+b < 200 := by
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
    simp only [Env.elems, Warp.env_locate_param, here (show off < 200 by omega) ha ho,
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

end Setup

/-! ## The bytes of shared and global words -/

/-- Word `i` of CTA `c`'s shared variable `v`. -/
def sh (v : Var) (c i : Nat) : List Loc := (List.range 4).map fun b => .byte v.name (some (c, none)) (4 * i + b)

/-- The `n` global bytes from address `a`. -/
def gl (k : KLaunch) (a n : Nat) : List Loc := ((List.range n).mapM fun j => k.allocLoc 1 (a + j)).getD []

/-- Word `i` of array `x`. -/
def word (k : KLaunch) (x : Arr) (i : Nat) : List Loc := gl k (x.addr k + 4 * i) 4

theorem four_bytes {env : Env Reg Loc} {w : Win} {n : Nat} {f : Nat → Loc}
    (h : ∀ b < 4, ∀ al, al = 1 ∨ (al = 4 ∧ b = 0) → env.locate w al (n+b) = some (f b)) :
    env.bytes w 4 4 n = some ((List.range 4).map f) := by
  have h0 := h 0 (by decide) 4 (.inr ⟨rfl, rfl⟩)
  have hb : ∀ b ∈ List.range 4, env.locate w 1 (n+b) = some (f b) := fun b hb => h b (List.mem_range.1 hb) _ (.inl rfl)
  rw [Nat.add_zero] at h0
  simp [Env.bytes, h0, mapM_some hb]

/-- The one of several variables, laid out one after another, that holds an address. -/
theorem locate_var {V : Vars} {c u al n : Nat} {v : Var} {pre post : List Var} (hV : V.vars.filter (·.space == .shared) = pre ++ v :: post)
    (hpre : ∀ w ∈ pre, w.base + w.size ≤ v.base) (hs : v.space = .shared) (hn : n < v.size) (ha : n % al = 0) (hal : v.align % al = 0) :
    V.locate c u .shared al (v.base + n) = some (.byte v.name (some (c, none)) n) := by
  have key : v.base ≤ v.base + n ∧ v.base + n < v.base + v.size := by omega
  rw [Vars.locate, hV, List.findSome?_append, List.findSome?_eq_none_iff.2, Option.none_or, List.findSome?_cons]
  · simp [key, hs, ha, hal, hn]
  · intro w hw
    have := hpre w hw
    simp; omega

namespace Setup
variable (h : Setup k d) (t : Thread k)
include h

theorem sharedByte {v : Var} (hv : v ∈ [offsetVar, countVar, tileVar, tempVar]) {n al : Nat} (hn : n < v.size) (ha : n % al = 0) (hal : v.align % al = 0) :
    (env k d t).locate (.sp .shared) al (v.base + n) = some (.byte v.name (some (t.1.val, none)) n) := by
  have small : v.base + v.size ≤ 4096 := by simp at hv; rcases hv with rfl | rfl | rfl | rfl <;> decide
  have hw : v.base + n < PTX.ctaSharedWindow := by unfold PTX.ctaSharedWindow; omega
  have rank : (k.clusters).rank t.1 = 0 := by rw [KLaunch.clusters, h.host.cluster, Clusters.rank_one]
  change (d.vars k.dyn).locateIn (k.clusters) t.1 t.2 (.sp .shared) al (v.base + n) = _
  simp only [Vars.locateIn, rank, Nat.div_eq_of_lt hw, Nat.mod_eq_of_lt hw, ↓reduceIte, KDecoded.vars_none h.dec.ext]
  have hf : d.V.vars.filter (·.space == .shared) = [offsetVar, countVar, tileVar, tempVar] := by rw [h.dec.vars]; decide +kernel
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl
  · exact locate_var (pre := []) hf (by simp) rfl hn ha hal
  · exact locate_var (pre := [offsetVar]) hf (by decide +kernel) rfl hn ha hal
  · exact locate_var (pre := [offsetVar, countVar]) hf (by decide +kernel) rfl hn ha hal
  · exact locate_var (pre := [offsetVar, countVar, tileVar]) hf (by decide +kernel) rfl hn ha hal

theorem shared {v : Var} (hv : v ∈ [offsetVar, countVar, tileVar, tempVar]) {i : Nat} (hi : 4 * i < v.size) :
    (env k d t).bytes (.sp .shared) 4 4 (v.base + 4 * i) = some (sh v t.1 i) := by
  have hs : v.size % 4 = 0 ∧ v.align % 4 = 0 := by simp at hv; rcases hv with rfl | rfl | rfl | rfl <;> decide
  apply four_bytes
  intro b hb al ha
  rw [Nat.add_assoc]
  exact h.sharedByte t hv (by omega) (by rcases ha with rfl | ⟨rfl, rfl⟩ <;> omega) (by rcases ha with rfl | ⟨rfl, rfl⟩ <;> omega)

theorem temps : (env k d t).elems (.sp .shared) 4 4 2560 = some [sh tempVar t.1 0, sh tempVar t.1 1, sh tempVar t.1 2, sh tempVar t.1 3] := by
  have hb {n al : Nat} := h.sharedByte t (v := tempVar) (by simp) (n := n) (al := al)
  have h0 := hb (n := 0) (al := 16) (by decide) rfl rfl
  simp only [Env.elems, show 4 * 4 = 16 by rfl, show (env k d t).locate (.sp .shared) 16 2560 = _ from h0, Option.isSome_some, guard, ↓reduceIte, Option.bind_eq_bind, Option.pure_def, Option.bind_some]
  refine (mapM_some (g := fun i => sh tempVar t.1 i) fun i hi => mapM_some fun j hj => ?_)
  rw [List.mem_range] at hi hj
  have := hb (n := 4 * i + j) (al := 1) (by change _ < 32; omega) (Nat.mod_one _) (Nat.mod_one _)
  rwa [show 2560 + i * 4 + j = tempVar.base + (4 * i + j) by change _ = 2560 + _; omega]

theorem noGlobal {q n : Nat} (hb : k.Buffer q n) (c u al : Nat) {j : Nat} (hj : j < n) : (d.vars k.dyn).locateIn (k.clusters) c u (.sp .global) al (q + j) = none := by
  have hf : d.V.vars.filter (·.space != .shared) = [parameter] := by rw [h.dec.vars]; decide +kernel
  rw [KDecoded.vars_none h.dec.ext]
  exact d.locate_none hf (by simp [parameter]) (by decide) (by decide) _ _ _ _

/-- A generic address in an allocation is its global address. -/
theorem generic {q n : Nat} (hb : k.Buffer q n) (al : Nat) {a : Nat} (hq : q ≤ a) (hn : a < q + n) : (env k d t).locate .generic al a = (env k d t).locate (.sp .global) al a := by
  obtain ⟨A, hA, hlo, hhi⟩ := id hb
  have ws := h.admits.windows A hA
  have h1 := ws .shared _ _ rfl
  have h2 := ws .local _ _ rfl
  have e : (d.vars k.dyn).locateIn (k.clusters) t.1 t.2 .generic al a = (d.vars k.dyn).locateIn (k.clusters) t.1 t.2 (.sp .global) al a := by
    rw [Vars.locateIn_generic, ite_eq_right (by change ¬(_ ∧ _ < PTX.vol k.cluster * _); omega), ite_eq_right (by omega)]; rfl
  change k.locate d t.1 t.2 .generic al a = k.locate d t.1 t.2 (.sp .global) al a
  simp only [KLaunch.locate, e]

/-- A naturally aligned access within one allocation. -/
theorem global {q n a w : Nat} (hb : k.Buffer q n) (hq : q ≤ a) (hn : a + w ≤ q + n) (hw : 0 < w) (ha : a % w = 0) :
    (env k d t).bytes (.sp .global) w w a = some (gl k a w) := by
  obtain ⟨A, hA, hlo, hhi⟩ := hb
  obtain ⟨i, hidx⟩ := List.mem_iff_getElem?.1 hA
  have hdis := h.admits.apart
  have dis (b : Nat) (B : Alloc) (hB : k.allocs[b]? = some B) (hne : b ≠ i) := hdis b i B A hB hidx hne
  change (k.env d t.1 t.2).bytes _ _ _ _ = _
  rw [bytes_alloc k d t.1 t.2 hidx (by omega) (by omega) ha hw dis
    (fun al j hj => h.noGlobal (q := a) (n := w) ⟨A, hA, by omega, by omega⟩ _ _ _ hj), gl]
  rw [mapM_some (g := fun j => .heap i (a - A.base + j)), Option.getD_some]
  intro j hj
  rw [List.mem_range] at hj
  rw [allocLoc_eq k hidx (by omega) (by omega) (Nat.mod_one _) Nat.one_pos dis]
  congr 2; omega

omit h in
theorem _root_.Lachesis.Llama4RoutingNext.mem_gl {a n : Nat} {l : Loc} (hl : l ∈ gl k a n) : ∃ j < n, k.allocLoc 1 (a + j) = some l := by
  unfold gl at hl
  cases hm : (List.range n).mapM fun j => k.allocLoc 1 (a + j) with
  | none => simp [hm] at hl
  | some ls =>
    rw [hm, Option.getD_some] at hl
    obtain ⟨j, hj, hl⟩ := mapM_mem hm _ hl
    exact ⟨j, List.mem_range.1 hj, hl⟩

end Setup
end Lachesis.Llama4RoutingNext
