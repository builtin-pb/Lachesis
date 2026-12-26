import Kernels.MegaMoe.Code
import Proofs.Kit.Input
import Proofs.Kit.Field
import Proofs.Kit.Phased

/-! # What a thread of an admitted launch finds: its lines, its registers, its bytes -/

namespace Lachesis.MegaMoe
open Front

/-- Every launch that the contract admits. -/
structure Setup (k : KLaunch) (d : KDecoded) (C : Call) : Prop where
  host : Contract k C
  admits : k.Admits d
  dec : Decoded d

abbrev Thread (k : KLaunch) := Fin k.nctas × Fin k.nthreads
abbrev env (k : KLaunch) (d : KDecoded) (t : Thread k) := (k.prog d).env t

/-- The first block of a pair, of rank 0. -/
def ld (c : Nat) : Nat := c - c % 2

/-- Byte `o` of block `c`'s shared array. -/
def sm (c o : Nat) : Loc := .byte smem (some (c, none)) o
/-- Its address, as the block's own threads name it and as its pair does. -/
def adr (c o : Nat) : Nat := c % 2 * 2 ^ 24 + 1024 + o
def smBytes : Nat := 205940
theorem adr_add (c o j : Nat) : adr c o + j = adr c (o + j) := by unfold adr; omega

variable {k : KLaunch} {d : KDecoded} {C : Call}

theorem mapM_all {α β : Type} {f : α → Option β} {g : α → β} : ∀ {l : List α}, (∀ a ∈ l, f a = some (g a)) → l.mapM f = some (l.map g)
  | [], _ => rfl
  | a :: l, h => by simp [List.mapM_cons, h a (.head _), mapM_all fun b hb => h b (.tail _ hb)]

namespace Setup
variable (h : Setup k d C) (t : Thread k)
include h

theorem codeEq : (env k d t).code = (List.range len).map line := h.dec.body
theorem code {i : Nat} (hi : i < len) : (env k d t).code[i]? = some (line i) := by
  rw [h.codeEq, List.getElem?_map, List.getElem?_range hi]; rfl

theorem length : (env k d t).code.length = len := by
  change d.body.length = _
  rw [h.dec.body, List.length_map, List.length_range]

theorem nthreads : k.nthreads = 512 := by simp [KLaunch.nthreads, h.host.block]
theorem tid : t.2.val < 512 := by have := t.2.isLt; have := h.nthreads; omega
theorem nctas : k.nctas = 148 := by simp [KLaunch.nctas, h.host.grid]
theorem cta : t.1.val < 148 := by have := t.1.isLt; have := h.nctas; omega

/-! ## The pairs -/

theorem rank {c : Nat} (hc : c < 148) : (k.clusters).rank c = c % 2 := by
  simp [KLaunch.clusters, h.host.grid, h.host.cluster, Clusters.rank, Clusters.place, pos]; omega
theorem ctaOf {c r : Nat} (hc : c < 148) (hr : r < 2) : (k.clusters).cta c r = ld c + r := by
  simp [KLaunch.clusters, h.host.grid, h.host.cluster, Clusters.cta, Clusters.id, pos, ld]; omega
theorem clu {c : Nat} (hc : c < 148) : (k.clusters).clu c = ld c := h.ctaOf hc Nat.two_pos
theorem vol : PTX.vol k.cluster = 2 := by rw [h.host.cluster]; rfl

theorem peer {c : Nat} (hc : c < 148) : peerCta k.clusters c = some (ld c + (1 - c % 2)) := by
  have hr := h.rank hc
  unfold peerCta
  rw [hr, show PTX.vol k.clusters.shape = 2 from h.vol, show c % 2 ^^^ 1 = 1 - c % 2 by rcases Nat.mod_two_eq_zero_or_one c with e | e <;> rw [e] <;> rfl, ite_eq_left (by omega), h.ctaOf hc (by omega)]

theorem window : (env k d t).window = t.1.val % 2 * 2 ^ 24 := by
  change (k.clusters).rank t.1.val * PTX.ctaSharedWindow = _
  rw [h.rank (h.cta t)]; rfl

theorem lane : (env k d t).lane.val = t.2.val % 32 := rfl

theorem lanes : (env k d t).lanes = full := by
  change (k.env d t.1 t.2).lanes = full
  rw [KLaunch.env_lanes, List.filter_eq_self.mpr]
  · decide +kernel
  · intro a ha
    have := h.tid t; have := h.nthreads
    rw [List.mem_range] at ha
    rw [decide_eq_true_eq]; omega

/-- The first block of a pair; its word stands for both blocks' Tensor Memory allocators. -/
theorem even {c : Nat} (hc : c < 148) : evenCta k.clusters c = ld c := by
  unfold evenCta; rw [h.rank hc, Nat.mod_mod, Nat.sub_self, h.ctaOf hc Nat.two_pos]; rfl
theorem alloc : (env k d t).alloc = some (.alloc (ld t.1) 2) := by
  change some (if d.paired then _ else _) = _
  rw [h.dec.paired, h.even (h.cta t)]; rfl

theorem alloc_word {la : Loc} (hla : (env k d t).alloc = some la) : la = .alloc (ld t.1) 2 := Option.some.inj (hla.symm.trans (h.alloc t))

theorem peers : (env k d t).peers full = 32 := by
  unfold Env.peers Env.mates
  rw [h.lanes t]; decide +kernel

theorem cluSize : (env k d t).cluSize = 1024 := by
  change PTX.vol k.cluster * k.nthreads = _
  rw [h.vol, h.nthreads]

theorem initial : (env k d t).start.regs = fun r => [t.1.val % 2, t.2.val, t.2.val % 32, t.1.val][r]? := by
  funext r
  have regs := (k.kenv d t.1 t.2).initial r
  rw [h.dec.sregs] at regs
  change (k.env d t.1 t.2).initial r = _
  rw [regs]
  rcases r with _ | _ | _ | _ | r
  · exact congrArg some (h.rank (h.cta t))
  · change some (t.2.val % k.block.1) = some t.2.val
    rw [h.host.block]; exact congrArg some (Nat.mod_eq_of_lt (h.tid t))
  · rfl
  · change some (t.1.val % k.grid.1) = some t.1.val
    rw [h.host.grid]; exact congrArg some (Nat.mod_eq_of_lt (h.cta t))
  · simp

/-! ## Shared bytes -/

theorem sharedVars : ((d.vars k.dyn).vars.filter (·.space == .shared)) = [{ smemVar with size := smBytes }] := h.dec.shared _ h.host.dyn

theorem locSm {c u al o : Nat} (ho : o < smBytes) (ha : o % al = 0) (hal : 1024 % al = 0) :
    (d.vars k.dyn).locate c u .shared al (1024 + o) = some (sm c o) := by
  rw [Vars.locate, h.sharedVars]
  simp [smemVar, ha, hal, ho, sm]

/-- A block's own window. -/
theorem own {al o : Nat} (ho : o < smBytes) (ha : o % al = 0) (hal : 1024 % al = 0) :
    (env k d t).locate (.sp .shared) al (adr t.1 o) = some (sm t.1 o) := by
  have hs : smBytes = 205940 := rfl
  change (d.vars k.dyn).locateIn (k.clusters) t.1 t.2 (.sp .shared) al (adr t.1 o) = _
  have e : (t.1.val % 2 * 2 ^ 24 + 1024 + o) / PTX.ctaSharedWindow = t.1.val % 2 := by change _ / 2 ^ 24 = _; omega
  have e' : (t.1.val % 2 * 2 ^ 24 + 1024 + o) % PTX.ctaSharedWindow = 1024 + o := by change _ % 2 ^ 24 = _; omega
  simp only [Vars.locateIn, h.rank (h.cta t), adr, e, e', ↓reduceIte]
  exact h.locSm ho ha hal

/-- The pair's window. -/
theorem both {c al o : Nat} (hc : ld c = ld t.1) (ho : o < smBytes) (ha : o % al = 0) (hal : 1024 % al = 0) :
    (env k d t).locate .cluster al (adr c o) = some (sm c o) := by
  have hs : smBytes = 205940 := rfl
  change (d.vars k.dyn).locateIn (k.clusters) t.1 t.2 .cluster al (adr c o) = _
  have e : (c % 2 * 2 ^ 24 + 1024 + o) / PTX.ctaSharedWindow = c % 2 := by change _ / 2 ^ 24 = _; omega
  have e' : (c % 2 * 2 ^ 24 + 1024 + o) % PTX.ctaSharedWindow = 1024 + o := by change _ % 2 ^ 24 = _; omega
  simp only [Vars.locateIn, adr, show PTX.vol k.clusters.shape = 2 from h.vol, e, e', Nat.mod_lt c Nat.two_pos, ↓reduceIte]
  rw [
    h.ctaOf (h.cta t) (Nat.mod_lt _ Nat.two_pos), show ld t.1 + c % 2 = c by unfold ld at *; omega]
  exact h.locSm ho ha hal

theorem mapa {c r x : Nat} (hx : x < 2 ^ 24) (hr : r < 2) : (env k d t).mapa (c % 2 * 2 ^ 24 + x) r = some (r * 2 ^ 24 + x) := by
  change mapaOf (PTX.vol k.cluster) _ _ = _
  have e : (c % 2 * 2 ^ 24 + x) / PTX.ctaSharedWindow = c % 2 := by change _ / 2 ^ 24 = _; omega
  have e' : (c % 2 * 2 ^ 24 + x) % PTX.ctaSharedWindow = x := by change _ % 2 ^ 24 = _; omega
  rw [h.vol, mapaOf, e, e', ite_eq_left (by omega)]; rfl

theorem mapa_none {a r : Nat} (hr : 2 ≤ r) : (env k d t).mapa a r = none := by
  change mapaOf (PTX.vol k.cluster) _ _ = _
  rw [h.vol, mapaOf, ite_eq_right (by omega)]

/-- The rank in an address. -/
theorem rankOf {c o : Nat} (ho : o < smBytes) : (env k d t).rank (adr c o) = some (c % 2) := by
  have hs : smBytes = 205940 := rfl
  have e (r) (hr : r < 2) : (env k d t).mapa (adr c o) r = some (r * 2 ^ 24 + (1024 + o)) := by
    rw [adr, Nat.add_assoc]; exact h.mapa t (by omega) hr
  have ne (r) (hr : r < 2) (hn : r ≠ c % 2) : some (r * 2 ^ 24 + (1024 + o)) ≠ some (adr c o) := by
    rw [Ne, Option.some.injEq, adr]; omega
  have eq : some (c % 2 * 2 ^ 24 + (1024 + o)) = some (adr c o) := by rw [adr, Nat.add_assoc]
  unfold Env.rank
  rw [List.find?_range_eq_some]
  refine ⟨?_, List.mem_range.2 (by omega), fun j hj => ?_⟩
  · rw [e _ (Nat.mod_lt _ Nat.two_pos), eq]; exact beq_self_eq_true _
  · rw [e j (by omega), beq_eq_false_iff_ne.2 (ne j (by omega) (by omega))]; rfl

theorem bytesOwn {al n o : Nat} (hn : o + n ≤ smBytes) (h0 : 0 < n) (ha : o % al = 0) (hal : 1024 % al = 0) :
    (env k d t).bytes (.sp .shared) al n (adr t.1 o) = some ((List.range n).map fun j => sm t.1 (o + j)) := by
  simp only [Env.bytes, h.own t (show o < smBytes by omega) ha hal, Option.isSome_some, guard, ↓reduceIte, Option.bind_eq_bind, Option.pure_def, Option.bind_some]
  refine mapM_all fun j hj => ?_
  rw [List.mem_range] at hj
  rw [adr_add]; exact h.own t (by omega) (Nat.mod_one _) (Nat.mod_one _)

theorem bytesBoth {c al n o : Nat} (hc : ld c = ld t.1) (hn : o + n ≤ smBytes) (h0 : 0 < n) (ha : o % al = 0) (hal : 1024 % al = 0) :
    (env k d t).bytes .cluster al n (adr c o) = some ((List.range n).map fun j => sm c (o + j)) := by
  simp only [Env.bytes, h.both t hc (show o < smBytes by omega) ha hal, Option.isSome_some, guard, ↓reduceIte, Option.bind_eq_bind, Option.pure_def, Option.bind_some]
  refine mapM_all fun j hj => ?_
  rw [List.mem_range] at hj
  rw [adr_add]; exact h.both t hc (by omega) (Nat.mod_one _) (Nat.mod_one _)

/-! ## The parameters -/

theorem params : d.params = pars := h.dec.params
omit h in
theorem _root_.Lachesis.MegaMoe.par_get {i : Nat} {v : Var} (hv : pars[i]? = some v) : i < 26 ∧ v = ⟨parName i, .param, 2 ^ 18 * (i + 1), (parSize.getD i (0, 0)).1, (parSize.getD i (0, 0)).2, []⟩ ∧ v.size ≤ 2 ^ 18 := by
  have hi : i < 26 := (List.getElem?_eq_some_iff.1 hv).1
  have sz : ∀ i < 26, (parSize.getD i (0, 0)).1 ≤ 2 ^ 18 := by decide
  obtain rfl : v = ⟨parName i, .param, 2 ^ 18 * (i + 1), (parSize.getD i (0, 0)).1, (parSize.getD i (0, 0)).2, []⟩ := by
    interval_cases i <;> exact (Option.some.inj hv).symm
  exact ⟨hi, rfl, sz i hi⟩
omit h in
theorem _root_.Lachesis.MegaMoe.par_space : ∀ q ∈ pars, q.space = .param := fun q hq => by
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hq
  rw [(par_get hj).2.1]
theorem par_names : (pars.map (·.name)).Nodup := by
  rw [← h.dec.nonshared]; exact h.dec.names.sublist (List.filter_sublist.map _)

theorem par {i : Nat} (v : Var) (hv : pars[i]? = some v) {o al : Nat} (ho : o < v.size) (ha : o % al = 0) (hal : v.align % al = 0) :
    (env k d t).locate (.sp .param) al (2 ^ 18 * (i + 1) + o) = some (.byte (parName i) none o) := by
  change (d.vars k.dyn).locateIn (k.clusters) t.1 t.2 (.sp .param) al _ = _
  simp only [Vars.locateIn]
  rw [d.vars_locate _ (by decide), Vars.locate, show d.V.vars.filter (·.space == .param) = _ from h.params]
  obtain ⟨hi, e, hz⟩ := par_get hv
  refine Front.findSome?_unique (a := v) ?_ (List.mem_of_getElem? hv) ?_
  · rw [e] at ho hal ⊢
    simp at ho hal ⊢
    simp [ho, ha, hal]
  · intro w hw hne
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hw
    obtain ⟨hj', e', hz'⟩ := par_get hj
    have : i ≠ j := by rintro rfl; exact hne (Option.some.inj (hj.symm.trans hv))
    have hb : w.base = 2 ^ 18 * (j + 1) := by rw [e']
    rw [ite_eq_right]
    simp only [Bool.and_eq_true, decide_eq_true_eq, hb]
    omega

omit h in
set_option maxRecDepth 100000 in
theorem _root_.Lachesis.MegaMoe.placed_keys (H : Bool) (a : Arr → Nat) : (placed H a).map (·.1) = (placed true spots).map (·.1) := by
  simp only [placed, List.map_append, List.map_map, nine, low, List.zipIdx, List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, Function.comp_def]

/-- **The maps**, each at its place. -/
theorem tmap {n : Nat} {m : Tmap} (hm : (n, m) ∈ placed C.halves (Arr.addr k)) : (env k d t).tmap n = some m := by
  change k.maps.lookup n = some m
  have nd : (k.maps.map (·.1)).Nodup := by
    rw [(h.host.maps.map _).nodup_iff, placed_keys]; decide +kernel
  have hm' : (n, m) ∈ k.maps := h.host.maps.mem_iff.2 hm
  generalize k.maps = l at nd hm'
  induction l with
  | nil => cases hm'
  | cons a l ih =>
    rw [List.map_cons, List.nodup_cons] at nd
    rcases List.mem_cons.1 hm' with rfl | hm'
    · simp
    · have hne : n ≠ a.1 := fun e => nd.1 (e ▸ List.mem_map_of_mem (f := (·.1)) hm')
      rw [show List.lookup n (a :: l) = List.lookup n l from by obtain ⟨x, y⟩ := a; simp only [List.lookup_cons]; rw [beq_eq_false_iff_ne.2 hne]]
      exact ih nd.2 hm'

/-! ## Global bytes -/

theorem noGlobal (c u al m : Nat) : (d.vars k.dyn).locateIn (k.clusters) c u (.sp .global) al m = none := by
  simp only [Vars.locateIn, d.vars_locate _ (sp := .global) (by decide)]
  exact d.locate_none h.dec.nonshared par_space (by decide) (by decide) _ _ _ _

theorem global (al m : Nat) : (env k d t).locate (.sp .global) al m = k.allocLoc al m := by
  change k.locate d t.1 t.2 (.sp .global) al m = _
  simp only [KLaunch.locate, h.noGlobal]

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
variable (h : Setup k d C) (t : Thread k)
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

end Setup
attribute [irreducible] adr sm
end Lachesis.MegaMoe
