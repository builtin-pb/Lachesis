import Kernels.GatedDelta.Setup
import Proofs.Kit.Flow.Rules
import Proofs.Kit.Launch
import Proofs.Kit.Input

/-! # The decoded body and the addresses supplied by the front end -/

namespace Lachesis.GatedDelta
open Front

noncomputable abbrev line := text.line

namespace Site
abbrev length : Nat := 7598
end Site

def smem : String := "__dynamic_shmem__0"
def parName (i : Nat) : String := "kernel_cutlass_kernel_flashinfergdn_kernelsblackwellgated_delta_net_chunkedGatedDeltaNetChunkedKernel_object_at__TiledMMA_ThrLayoutVMNK11110000_PermutationMNK____MMAAtom_ThrID10_ShapeMNK6_0_param_" ++ toString i
def parSizes : List (Nat × Nat) := [(32, 16), (32, 16), (32, 16), (32, 16), (32, 16), (128, 64), (4, 4), (128, 64), (4, 4), (128, 64), (4, 4), (16, 8), (16, 8), (128, 64), (4, 4), (16, 8), (56, 8), (56, 8), (16, 8), (16, 8), (4, 4), (4, 4), (4, 4), (4, 4), (12, 4), (12, 4), (16, 8), (16, 8), (16, 8), (16, 8), (8, 8)]
def pars : List Var := parSizes.zipIdx.map fun ((n, al), i) => ⟨parName i, .param, 2 ^ 18 * (i + 1), n, al, []⟩
def smemVar : Var := ⟨smem, .shared, 1024, 0, 1024, []⟩
def smBytes : Nat := 226304

def sm (c o : Nat) : Loc := .byte smem (some (c, none)) o
def adr (o : Nat) : Nat := 1024 + o
theorem adr_add (o j : Nat) : adr o + j = adr (o + j) := by unfold adr; omega

variable {k : KLaunch} {d : KDecoded}

theorem mapM_all {α β : Type} {f : α → Option β} {g : α → β} : ∀ {l : List α}, (∀ a ∈ l, f a = some (g a)) → l.mapM f = some (l.map g)
  | [], _ => rfl
  | a :: l, h => by simp [List.mapM_cons, h a (.head _), mapM_all fun b hb => h b (.tail _ hb)]

namespace Setup
variable (h : Setup k d) (t : Thread k)
include h


theorem program : d = text.program := Except.ok.inj (h.dec.symm.trans text.decoded)
theorem body : d.body = (List.range Site.length).map line := h.program.symm ▸ text.body
theorem sregs : d.sregs = [.tid .x, .ctaid .x, .nctaid .x, .nctaid .y, .nctaid .z, .ctaid .z, .ctaid .y, .clusterCtarank] := by
  rw [h.program]; rfl
theorem vars : d.V.vars = pars ++ [smemVar] := by rw [h.program]; decide +kernel
theorem params : d.params = pars := by rw [h.program]; decide +kernel
theorem sharedVars : ((d.vars k.dyn).vars.filter (·.space == .shared)) = [{ smemVar with size := smBytes }] := by
  rw [h.host.dyn, h.program]; decide +kernel

theorem code {i : Nat} (hi : Nat.blt i Site.length = true) : (env k d t).code[i]? = some (line i) := by
  change d.body[i]? = _
  have hi : i < Site.length := Nat.le_of_ble_eq_true hi
  rw [h.body, List.getElem?_map, List.getElem?_range hi]; rfl

theorem length : (env k d t).code.length = Site.length := by
  change d.body.length = _
  rw [h.body, List.length_map, List.length_range]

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


theorem ofText : Flow.OfText (env k d t) line Site.length 0 := ⟨h.code t, h.window t⟩

theorem locSm {c u al o : Nat} (ho : o < smBytes) (ha : o % al = 0) (hal : 1024 % al = 0) :
    (d.vars k.dyn).locate c u .shared al (1024 + o) = some (sm c o) := by
  rw [Vars.locate, h.sharedVars]
  simp [smemVar, ha, hal, ho, sm]

/-- A block's own window, by either name. -/
theorem own {w : Win} (hw : w = .sp .shared ∨ w = .cluster) {al o : Nat} (ho : o < smBytes) (ha : o % al = 0) (hal : 1024 % al = 0) :
    (env k d t).locate w al (adr o) = some (sm t.1 o) := by
  unfold smBytes at ho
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

end Setup

theorem par_shape : ∀ j < 31, ∀ w ∈ pars[j]?, w.base = 2 ^ 18 * (j + 1) ∧ w.name = parName j ∧ w.space = .param ∧ w.size ≤ 2 ^ 18 := by
  intro j hj w hw
  have : pars[j]? = (parSizes[j]?).map fun p => (⟨parName j, .param, 2 ^ 18 * (j + 1), p.1, p.2, []⟩ : Var) := by
    unfold pars; rw [List.getElem?_map, List.getElem?_zipIdx]; cases parSizes[j]? <;> simp
  rw [this] at hw
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 hw
  have key : ∀ p ∈ parSizes, p.1 ≤ 2 ^ 18 := by decide
  exact ⟨rfl, rfl, rfl, key p (List.mem_of_getElem? hp)⟩

namespace Setup
variable (h : Setup k d) (t : Thread k)
include h

theorem par {i : Nat} (v : Var) (hv : pars[i]? = some v) {o al : Nat} (ho : o < v.size) (ha : o % al = 0) (hal : v.align % al = 0) (hb : 2 ^ 18 * (i + 1) % al = 0) :
    (env k d t).locate (.sp .param) al (2 ^ 18 * (i + 1) + o) = some (.byte (parName i) none o) := by
  change (d.vars k.dyn).locateIn (k.clusters) t.1 t.2 (.sp .param) al _ = _
  simp only [Vars.locateIn]
  rw [d.vars_locate _ (by decide), Vars.locate, show d.V.vars.filter (·.space == .param) = _ from h.params]
  have hi : i < 31 := (List.getElem?_eq_some_iff.1 hv).1
  obtain ⟨b, n, s, z⟩ := par_shape i hi v hv
  refine Front.findSome?_unique (a := v) ?_ (List.mem_of_getElem? hv) ?_
  · simp [b, n, s, ho, ha, hal]
  · intro w hw hne
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hw
    have hj' : j < 31 := (List.getElem?_eq_some_iff.1 hj).1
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
  rw [h.vars] at hv
  exfalso
  rcases List.mem_append.1 hv with hv | hv
  · have : v ∈ d.V.vars.filter (·.space == .param) := by rw [show d.V.vars.filter (·.space == .param) = pars from h.params]; exact hv
    have := (List.mem_filter.1 this).2
    cases e : v.space <;> simp_all
  · obtain rfl := List.mem_singleton.1 hv; simp [smemVar] at hs

theorem global (al m : Nat) : (env k d t).locate (.sp .global) al m = k.allocLoc al m := by
  change (match (d.vars k.dyn).locateIn (k.clusters) t.1 t.2 (.sp .global) al m with | some l => some l | none => k.allocLoc al m) = _
  rw [h.noGlobal]

end Setup
end Lachesis.GatedDelta
#print axioms Lachesis.GatedDelta.Setup.ofText
#print axioms Lachesis.GatedDelta.Setup.parBytes
