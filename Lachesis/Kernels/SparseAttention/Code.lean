import Kernels.SparseAttention.Setup
import Proofs.Kit.Flow.Rules
import Proofs.Kit.Launch
import Proofs.Kit.Input

/-! # The decoded body and the addresses supplied by the front end -/

namespace Lachesis.SparseAttention
open Front

noncomputable abbrev line := text.line

namespace Site
abbrev length : Nat := 3212
end Site

def smem : String := "_ZN6legacy5sm1007prefill10sparse_fwd6head648wksp_bufE"
def parName (i : Nat) : String := "_ZN6legacy5sm1007prefill10sparse_fwd6head6422sparse_attn_fwd_kernelINS3_14KernelTemplateIL17SparseAttnFwdMode0ELi576EEENS7_9TmaParamsIN4cute5tupleIJiiiEEENS9_9TiledCopyINS9_9Copy_AtomIJNS9_11Copy_TraitsINS9_13SM90_TMA_LOADEJNS9_1CILi65536EEENS9_12AuxTmaParamsINSA_IJNS9_11ScaledBasisINSG_ILi1EEEJLi1EEEENSJ_ISK_JLi0EEEENSJ_ISK_JLi2EEEEEEERKNS9_6LayoutINSA_IJNSG_ILi64EEESQ_SK_EEESO_EERKNS9_7SwizzleILi3ELi4ELi3EEEEEEEEN7cutlass10bfloat16_tEEEENSP_INSA_IJSK_NSA_IJNSA_IJNSA_IJSQ_SQ_EEENSG_ILi8EEEEEEEEEEEENSA_IJNSG_ILi0EEENSA_IJNSA_IJNSA_IJSQ_SK_EEENSG_ILi4096EEEEEEEEEEEEEENSA_IJSQ_NSG_ILi512EEEEEEEESB_NSC_INSD_IJNSE_ISF_JNSG_ILi32768EEENSI_ISO_RKNSP_INSA_IJNSG_ILi32EEESQ_SK_EEESO_EERKNSV_ILi2ELi4ELi3EEEEEEEES12_EEENSP_INSA_IJSK_NSA_IJNSA_IJNSA_IJS1K_SQ_EEENSG_ILi2EEEEEEEEEEEENSA_IJS19_NSA_IJNSA_IJS1A_NSG_ILi2048EEEEEEEEEEEEEES14_EESB_NSC_INSD_IJNSE_INS9_14SM90_TMA_STOREEJSH_SZ_EEES12_EEENSP_INSA_IJSK_NSA_IJNSA_IJS14_SK_EEEEEEEEENSA_IJS19_NSA_IJNSA_IJS1A_S19_EEEEEEEEEEES14_EEEEEEv19SparseAttnFwdParamsT0__param_" ++ toString i
def parSizes : List (Nat × Nat) := [(152, 8), (1280, 128)]
def pars : List Var := parSizes.zipIdx.map fun ((n, al), i) => ⟨parName i, .param, 2 ^ 18 * (i + 1), n, al, []⟩
def smemVar : Var := ⟨smem, .shared, 1024, 0, 1024, []⟩
def smBytes : Nat := 230704

def sm (c o : Nat) : Loc := .byte smem (some (c, none)) o
def smBytesAt (c o n : Nat) := (List.range n).map fun j => sm c (o+j)
def mb (c o : Nat) := smBytesAt c o 8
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
theorem sregs : d.sregs = [.tid .x, .ctaid .x, .clusterCtarank] := by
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
  simp [h.host.cluster, Clusters.rank, Clusters.place, pos, Nat.mod_one]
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

theorem par_shape : ∀ j < 2, ∀ w ∈ pars[j]?, w.base = 2 ^ 18 * (j + 1) ∧ w.name = parName j ∧ w.space = .param ∧ w.size ≤ 2 ^ 18 := by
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

theorem par {i : Nat} (v : Var) (hv : pars[i]? = some v) {o al : Nat} (ho : o < v.size) (ha : o % al = 0) (hal : v.align % al = 0) :
    (env k d t).locate (.sp .param) al (2 ^ 18 * (i + 1) + o) = some (.byte (parName i) none o) := by
  change (d.vars k.dyn).locateIn (k.clusters) t.1 t.2 (.sp .param) al _ = _
  simp only [Vars.locateIn]
  rw [d.vars_locate _ (by decide), Vars.locate, show d.V.vars.filter (·.space == .param) = _ from h.params]
  have hi : i < 2 := (List.getElem?_eq_some_iff.1 hv).1
  obtain ⟨b, n, s, z⟩ := par_shape i hi v hv
  refine Front.findSome?_unique (a := v) ?_ (List.mem_of_getElem? hv) ?_
  · simp [b, n, s, ho, ha, hal]
  · intro w hw hne
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hw
    have hj' : j < 2 := (List.getElem?_eq_some_iff.1 hj).1
    obtain ⟨b', -, -, z'⟩ := par_shape j hj' w hj
    have : i ≠ j := by rintro rfl; exact hne (Option.some.inj (hj.symm.trans hv))
    rw [ite_eq_right]
    simp only [Bool.and_eq_true, decide_eq_true_eq, b']
    omega

/-- `n` bytes of a parameter from `o` on. -/
theorem parBytes {i al n o : Nat} (v : Var) (hv : pars[i]? = some v) (ho : o + n ≤ v.size) (h0 : 0 < n) (ha : o % al = 0) (hal : v.align % al = 0) :
    (env k d t).bytes (.sp .param) al n (2 ^ 18 * (i + 1) + o) = some ((List.range n).map fun j => .byte (parName i) none (o + j)) := by
  simp only [Env.bytes, h.par t v hv (show o < v.size by omega) ha hal, Option.isSome_some, guard, ↓reduceIte, Option.bind_eq_bind, Option.pure_def, Option.bind_some]
  refine mapM_all fun j hj => ?_
  rw [List.mem_range] at hj
  rw [Nat.add_assoc]
  exact h.par t v hv (by omega) (Nat.mod_one _) (Nat.mod_one _)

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
end Lachesis.SparseAttention
#print axioms Lachesis.SparseAttention.Setup.ofText
#print axioms Lachesis.SparseAttention.Setup.parBytes
