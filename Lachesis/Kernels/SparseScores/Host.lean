import Kernels.SparseScores.Code
import Proofs.Kit.Input
import Proofs.Kit.Field
import Proofs.Kit.Phased
import Proofs.Kit.Warp.Count
import Proofs.Kit.Launch

/-! # What a thread of an admitted launch finds: its lines, its registers, its bytes -/

namespace Lachesis.SparseScores.Pf
open Front

structure Setup (k : KLaunch) (d : KDecoded) : Prop where
  host : Contract k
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
def smBytes : Nat := 203776
theorem adr_eq (o : Nat) : adr o = 1024 + o := rfl
theorem adr_add (o j : Nat) : adr o + j = adr (o + j) := by unfold adr; omega
theorem sm_eq (c o : Nat) : sm c o = .byte smem (some (c, none)) o := rfl


variable {k : KLaunch} {d : KDecoded} 

theorem mapM_all {α β : Type} {f : α → Option β} {g : α → β} : ∀ {l : List α}, (∀ a ∈ l, f a = some (g a)) → l.mapM f = some (l.map g)
  | [], _ => rfl
  | a :: l, h => by simp [List.mapM_cons, h a (.head _), mapM_all fun b hb => h b (.tail _ hb)]

namespace Setup
variable (h : Setup k d) (t : Thread k)
include h

theorem code {i : Nat} (hi : Nat.blt i 1848 = true) : (env k d t).code[i]? = some (line i) := by
  change d.body[i]? = _
  have hi : i < 1848 := Nat.le_of_ble_eq_true hi
  rw [h.dec.body, List.getElem?_map, List.getElem?_range hi]; rfl

theorem length : (env k d t).code.length = 1848 := by
  change d.body.length = _
  rw [h.dec.body, List.length_map, List.length_range]

theorem nthreads : k.nthreads = 512 := by simp [KLaunch.nthreads, h.host.block]
theorem tid : t.2.val < 512 := by have := t.2.isLt; have := h.nthreads; omega
theorem wp_lt : wp t < 16 := Nat.div_lt_of_lt_mul (h.tid t)
theorem nctas : k.nctas = 148 := by simp [KLaunch.nctas, h.host.grid]
theorem cta : t.1.val < 148 := by have := t.1.isLt; have := h.nctas; omega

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

/-- The registers at the start: the block's number, the thread's, and its lane. -/
theorem initial : (env k d t).start.regs = fun r => [t.1.val, t.2.val, t.2.val % 32][r]? := by
  funext r
  have regs := (k.kenv d t.1 t.2).initial r
  rw [h.dec.sregs] at regs
  change (k.env d t.1 t.2).initial r = _
  rw [regs]
  rcases r with _ | _ | _ | r
  · change some (t.1.val % k.grid.1) = some t.1.val
    rw [h.host.grid]; exact congrArg some (Nat.mod_eq_of_lt (h.cta t))
  · change some (t.2.val % k.block.1) = some t.2.val
    rw [h.host.block]; exact congrArg some (Nat.mod_eq_of_lt (h.tid t))
  · rfl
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
  have hs : smBytes = 203776 := rfl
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

namespace Setup
variable (h : Setup k d) (t : Thread k)
include h

theorem par {i : Nat} (v : Var) (hv : pars[i]? = some v) {o al : Nat} (ho : o < v.size) (ha : o % al = 0) (hal : v.align % al = 0) (hb : 2 ^ 18 * (i + 1) % al = 0) :
    (env k d t).locate (.sp .param) al (2 ^ 18 * (i + 1) + o) = some (.byte (parName i) none o) := by
  change (d.vars k.dyn).locateIn (k.clusters) t.1 t.2 (.sp .param) al _ = _
  simp only [Vars.locateIn]
  rw [d.vars_locate _ (by decide), Vars.locate, show d.V.vars.filter (·.space == .param) = _ from h.params]
  have hi : i < 12 := (List.getElem?_eq_some_iff.1 hv).1
  obtain ⟨b, n, s, z⟩ := h.dec.shape i hi v hv
  refine Front.findSome?_unique (a := v) ?_ (List.mem_of_getElem? hv) ?_
  · simp [b, n, s, ho, ha, hal]
  · intro w hw hne
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hw
    have hj' : j < 12 := (List.getElem?_eq_some_iff.1 hj).1
    obtain ⟨b', -, -, z'⟩ := h.dec.shape j hj' w hj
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
theorem tmap {n : Nat} {m : Tmap} (hm : (five k (Arr.query.addr k) (Arr.queryScale.addr k) (Arr.key.addr k) (Arr.keyScale.addr k) (Arr.weight.addr k)).lookup n = some m) : (env k d t).tmap n = some m := by
  change k.maps.lookup n = _
  rw [h.host.maps]; exact hm

theorem allocAt {q n a al : Nat} (hb : k.Buffer q n) (hq : q ≤ a) (hn : a + al ≤ q + n) (h0 : 0 < al) (ha : a % al = 0) :
    ∃ l, k.allocLoc al a = some l ∧ k.allocLoc 1 a = some l ∧ ∃ i o, l = .heap i o := by
  obtain ⟨A, hA, hlo, hhi⟩ := hb
  obtain ⟨i, hidx⟩ := List.mem_iff_getElem?.1 hA
  have hdis := h.admits.apart
  have dis (b : Nat) (B : Alloc) (hB : k.allocs[b]? = some B) (hne : b ≠ i) := hdis b i B A hB hidx hne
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

omit h in
theorem _root_.Lachesis.SparseScores.Pf.digits4 {B : Nat} {f : Nat → Nat} (hf : ∀ j < 4, f j < B) : ∀ j < 4, ((List.range 4).map fun j => f j * B ^ j).sum / B ^ j % B = f j := by
  have h0 := hf 0 (by omega); have h1 := hf 1 (by omega); have h2 := hf 2 (by omega); have h3 := hf 3 (by omega)
  have hB : 0 < B := by omega
  have e : ((List.range 4).map fun j => f j * B ^ j).sum = f 0 + B * (f 1 + B * (f 2 + B * f 3)) := by simp [List.range_succ]; ring
  have d (x y : Nat) (hx : x < B) : (x + B * y) / B = y := by rw [Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt hx, Nat.zero_add]
  have m (x y : Nat) (hx : x < B) : (x + B * y) % B = x := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
  intro j hj
  rw [e]
  obtain rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  · rw [pow_zero, Nat.div_one, m _ _ h0]
  · rw [pow_one, d _ _ h0, m _ _ h1]
  · rw [pow_succ, pow_one, ← Nat.div_div_eq_div_mul, d _ _ h0, d _ _ h1, m _ _ h2]
  · rw [pow_succ, pow_succ, pow_one, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, d _ _ h0, d _ _ h1, d _ _ h2, Nat.mod_eq_of_lt h3]

/-- The number that the host wrote in four bytes is the word that the contract reads there. -/
theorem wordHolds {q n p : Nat} (hw : k.Written q n) (hq : q ≤ p) (hn : p + 4 ≤ q + n) : k.Holds p 4 (k.word p) := by
  obtain ⟨A, hA, h1, h2, hi⟩ := hw
  obtain ⟨i, hi'⟩ := List.mem_iff_getElem?.1 hA
  obtain ⟨B, hB⟩ : ∃ B, k.allocs.find? (fun A => decide (A.base ≤ p ∧ p + 4 ≤ A.base + A.size)) = some B :=
    Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨A, hA, by simp; omega⟩)
  have hBp := List.find?_some hB
  simp only [decide_eq_true_eq] at hBp
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 (List.mem_of_find?_eq_some hB)
  obtain rfl : A = B := by
    by_cases e : i = j
    · subst e; exact Option.some.inj (hi'.symm.trans hj)
    · rcases h.admits.apart i j A B hi' hj e with g | g <;> omega
  refine ⟨A, hA, hBp.1, hBp.2, fun j hj => ?_⟩
  have dig (j : Nat) (hj : j < 4) : ∃ x : Fin 256, A.init (p - A.base + j) = some x := by
    have := hi (p - q + j) (by omega)
    rw [show q - A.base + (p - q + j) = p - A.base + j by omega] at this
    exact Option.isSome_iff_exists.1 this
  obtain ⟨x, hx⟩ := dig j hj
  have hw : k.word p = ((List.range 4).map fun j => ((A.init (p - A.base + j)).map Fin.val).getD 0 * 256 ^ j).sum := by
    rw [KLaunch.word, hB, Option.map_some, Option.getD_some]
  rw [hw, digits4 (f := fun j => ((A.init (p - A.base + j)).map Fin.val).getD 0) (fun j hj => ?_) j hj, hx]
  · rfl
  · obtain ⟨y, hy⟩ := dig j hj; simp only [hy, Option.map_some, Option.getD_some]; exact y.isLt

end Setup
attribute [irreducible] adr sm
end Lachesis.SparseScores.Pf
