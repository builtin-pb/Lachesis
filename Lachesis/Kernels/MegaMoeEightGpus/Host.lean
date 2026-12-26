import Kernels.MegaMoeEightGpus.Alone

/-! # What a thread of an admitted launch finds: its lines, its registers, its bytes

A program has sixteen launches a call; a proof speaks of one kernel among them (`Job`) and its threads. A thread names the places of its own launch: `sm k c o` is byte `o` of block `c`'s shared array in launch `k`. Of the bytes of global memory an execution knows the memory (`mem`), not the launch. -/

namespace Lachesis.MegaMoeEightGpus
open Front

/-- A launch of a program. -/
structure Job where
  S : Launches
  κ : Fin S.launches.length

namespace Job
variable (k : Job)

abbrev g : Launched := k.S.launches[k.κ]
abbrev ℓ : KLaunch := k.g.ℓ
abbrev prog := k.S.prog
/-- The call and the rank of a kernel. -/
def j : Nat := k.κ.val / 16
def r : Nat := k.κ.val % 16 - 8
/-- The program's threads, and one launch's among them. -/
abbrev Th := (κ : Fin k.S.launches.length) × (Fin k.S.launches[κ].ℓ.nctas × Fin k.S.launches[κ].ℓ.nthreads)
/-- A place that the launch names. -/
abbrev own (l : Front.Loc) : Loc := (some k.κ.val, l)
/-- How many rows it has, by its third argument. -/
def rows : Nat := k.ℓ.arg 2
end Job

abbrev Thread (k : Job) := Fin k.ℓ.nctas × Fin k.ℓ.nthreads
abbrev Job.th (k : Job) (t : Thread k) : k.Th := ⟨k.κ, t⟩
instance {k : Job} : CoeOut (Thread k) k.Th := ⟨fun t => ⟨k.κ, t⟩⟩
/-- The thread's surroundings in the program, and as its launch gives them. -/
abbrev env (k : Job) (t : Thread k) : Env Nat Loc := k.prog.env ⟨k.κ, t⟩
abbrev small (k : Job) (t : Thread k) : Env Nat Front.Loc := k.ℓ.env k.g.d t.1 t.2

/-- A kernel of a call that the contract admits, on `n` rows. -/
structure Setup (k : Job) (C : Calls) : Prop where
  number : k.κ.val = MegaMoeEightGpus.kernel k.j k.r
  gpu : k.r < 8
  rows : C.rows[k.j]? = some k.rows
  host : Runs C k.j k.r k.g k.rows
  admits : k.ℓ.Admits k.g.d
  dec : DecodedK k.g.d
  all : ∃ ds, Contract C k.S ds ∧ k.S.Admits ds ∧ texts.mapM (decodeKernelText · (dependent := true)) = .ok ds

/-- Byte `o` of block `c`'s shared array. -/
def sm (k : Job) (c o : Nat) : Loc := k.own (.byte smem (some (c, none)) o)
variable {k : Job} {C : Calls}

/-! ## The surroundings in the program are the launch's own, each place marked with its launch -/
section
variable (t : Thread k)
theorem env_eq : env k t = let e := (small k t).map k.own ((small k t).pair.map fun p => ⟨fun (o, l) => if o = some k.κ.val then (p.peer l).map k.own else none, k.own p.hand⟩)
    let e := { e with multi := (env k t).multi }
    if k.g.prereqs.isEmpty && k.g.inFlight.isEmpty then e else startAfter e := by
  simp only [env, Launches.prog]; split <;> rfl
/-- Its multimem addresses name allocations' bytes, and there are none where the host gives none. -/
theorem env_multi : (∀ f ∈ (env k t).multi, ∀ {al n l}, f al n = some l → ∃ j b, l = k.own (.heap j b)) ∧ (k.g.multi = [] → (env k t).multi = []) := by
  have e : (env k t).multi = k.g.multi.zipIdx.map fun ((b, n), j) al a =>
      if a % al = 0 ∧ b ≤ a ∧ a < b + n then some (k.own (.heap (k.ℓ.allocs.length + j) (a - b))) else none := by
    simp only [env, Launches.prog]; split <;> rfl
  rw [e]
  refine ⟨fun f hf al n l h => ?_, fun h => by rw [h]; rfl⟩
  obtain ⟨_, -, rfl⟩ := List.mem_map.1 hf
  dsimp only at h
  split at h <;> cases h
  exact ⟨_, _, rfl⟩
local macro "env_field" : tactic => `(tactic| (rw [env_eq]; dsimp only; split <;> rfl))
theorem env_locate : (env k t).locate = fun w al n => ((small k t).locate w al n).map k.own := by env_field
theorem env_at (w : Win) (al n : Nat) : (env k t).locate w al n = ((small k t).locate w al n).map k.own := by rw [env_locate]
theorem env_tid : (env k t).tid = t.2.val := by env_field
theorem env_window : (env k t).window = (small k t).window := by env_field
theorem env_mapa : (env k t).mapa = (small k t).mapa := by env_field
theorem env_cluSize : (env k t).cluSize = (small k t).cluSize := by env_field
theorem env_wgLanes : (env k t).wgLanes = (small k t).wgLanes := by env_field
theorem env_initial : (env k t).initial = (small k t).initial := by env_field
theorem env_arch : (env k t).arch = (small k t).arch := by env_field
theorem env_tmap : (env k t).tmap = (small k t).tmap := by env_field
theorem env_leader : (env k t).leader = (small k t).leader := by env_field
theorem env_policy : (env k t).policy = (small k t).policy := by env_field
theorem env_bar (b : BarId) : (env k t).bar b = k.own (.bar t.1.val b) := by env_field
theorem env_round (m : Nat) : (env k t).round m = k.own (.cround (k.ℓ.clusters.clu t.1.val) m) := by env_field
theorem env_meet (m n : Nat) : (env k t).meet m n = k.own (.meet t.1.val (t.2.val / 32) m n) := by env_field
theorem env_wg : (env k t).wg = some (k.own (.wg t.1.val (t.2.val / wgThreads))) := by env_field
theorem env_alloc : (env k t).alloc = (small k t).alloc.map k.own := by env_field
theorem env_pair : (env k t).pair = (small k t).pair.map fun p => ⟨fun (o, l) => if o = some k.κ.val then (p.peer l).map k.own else none, k.own p.hand⟩ := by env_field
theorem env_code : (env k t).code = if k.g.prereqs.isEmpty && k.g.inFlight.isEmpty then k.g.d.body else k.g.d.body ++ [(none, .asyncWait .start), (none, .bra 0)] := by
  rw [env_eq]; by_cases h : (k.g.prereqs.isEmpty && k.g.inFlight.isEmpty) = true <;> simp only [h, ite_true, ite_false, Bool.false_eq_true] <;> rfl
theorem env_entry : (env k t).entry = if k.g.prereqs.isEmpty && k.g.inFlight.isEmpty then 0 else k.g.d.body.length := by
  rw [env_eq]; by_cases h : (k.g.prereqs.isEmpty && k.g.inFlight.isEmpty) = true <;> simp only [h, ite_true, ite_false, Bool.false_eq_true] <;> rfl
end

theorem sm_eq (c o : Nat) : sm k c o = k.own (sm₀ c o) := by unfold sm sm₀; rfl

/-- Places of its own that a window names, from the launch's by itself. -/
theorem env_bytes (t : Thread k) (w : Win) (al n a : Nat) : (env k t).bytes w al n a = ((small k t).bytes w al n a).map (List.map k.own) := by
  simp only [Env.bytes, env_locate]
  cases h : (small k t).locate w al a with
  | none => rfl
  | some l =>
    simp only [Option.map_some, Option.isSome_some, guard, ↓reduceIte, Option.bind_eq_bind, Option.pure_def, Option.bind_some]
    generalize List.range n = ls
    induction ls with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def, ih]
      cases (small k t).locate w 1 (a + x) with
      | none => rfl
      | some y => cases (List.mapM (fun x => (small k t).locate w 1 (a + x)) xs) <;> rfl

namespace Setup
variable (h : Setup k C) (t : Thread k)
include h

theorem alone : Alone k.ℓ k.g.d := ⟨h.host.arch, h.host.grid, h.host.block, h.host.cluster, h.host.dyn, ⟨_, _, h.host.maps⟩, h.admits, h.dec⟩

set_option maxRecDepth 100000 in
/-- The text that its thread runs. -/
theorem text : Text (env k t) := by
  have hb : k.g.d.body = (List.range 6503).map line := h.dec.body
  by_cases e : (k.g.prereqs.isEmpty && k.g.inFlight.isEmpty) = true
  · refine .inl ⟨?_, ?_⟩
    · rw [env_code, ite_eq_left e, hb]
    · rw [env_entry, ite_eq_left e]
  · refine .inr ⟨?_, ?_⟩
    · rw [env_code, ite_eq_right e, hb]; rfl
    · rw [env_entry, ite_eq_right e, hb, List.length_map, List.length_range]

theorem nthreads : k.ℓ.nthreads = 512 := h.alone.nthreads
theorem tid : t.2.val < 512 := h.alone.tid t
theorem nctas : k.ℓ.nctas = 148 := h.alone.nctas
theorem cta : t.1.val < 148 := h.alone.cta t

/-! ## The pairs -/

theorem rank {c : Nat} (hc : c < 148) : (k.ℓ.clusters).rank c = c % 2 := h.alone.rank hc
theorem ctaOf {c r : Nat} (hc : c < 148) (hr : r < 2) : (k.ℓ.clusters).cta c r = ld c + r := h.alone.ctaOf hc hr
theorem clu {c : Nat} (hc : c < 148) : (k.ℓ.clusters).clu c = ld c := h.alone.clu hc
theorem vol : PTX.vol k.ℓ.cluster = 2 := h.alone.vol
theorem peer {c : Nat} (hc : c < 148) : peerCta k.ℓ.clusters c = some (ld c + (1 - c % 2)) := h.alone.peer hc
theorem window : (env k t).window = t.1.val % 2 * 2 ^ 24 := (env_window t).trans (h.alone.window t)
omit h in
theorem lane : (env k t).lane.val = t.2.val % 32 := by show (env k t).tid % 32 = _; rw [env_tid]
theorem lanes : (env k t).lanes = full := by
  unfold Env.lanes; rw [env_wgLanes, env_tid]; exact h.alone.lanes t
theorem mates : (env k t).mates full = List.finRange 32 := by
  unfold Env.mates; rw [h.lanes t]; decide +kernel
theorem peers : (env k t).peers full = 32 := by
  unfold Env.peers; rw [h.mates t]; rfl
theorem cluSize : (env k t).cluSize = 1024 := (env_cluSize t).trans (h.alone.cluSize t)
theorem initial : (env k t).start.regs = fun r => [t.1.val % 2, t.2.val, t.2.val % 32, t.1.val][r]? := (env_initial t).trans (h.alone.initial t)

/-! ## Shared bytes -/

/-- A block's own window. -/
theorem own {al o : Nat} (ho : o < smBytes) (ha : o % al = 0) (hal : 1024 % al = 0) :
    (env k t).locate (.sp .shared) al (adr t.1 o) = some (sm k t.1 o) := by
  rw [env_at, h.alone.own t ho ha hal, sm_eq]; rfl
/-- The pair's window. -/
theorem both {c al o : Nat} (hc : ld c = ld t.1) (ho : o < smBytes) (ha : o % al = 0) (hal : 1024 % al = 0) :
    (env k t).locate .cluster al (adr c o) = some (sm k c o) := by
  rw [env_at, h.alone.both t hc ho ha hal, sm_eq]; rfl
theorem mapa {c r x : Nat} (hx : x < 2 ^ 24) (hr : r < 2) : (env k t).mapa (c % 2 * 2 ^ 24 + x) r = some (r * 2 ^ 24 + x) := by
  rw [env_mapa]; exact h.alone.mapa t hx hr
theorem mapa_none {a r : Nat} (hr : 2 ≤ r) : (env k t).mapa a r = none := by
  rw [env_mapa]; exact h.alone.mapa_none t hr
/-- The rank in an address. -/
theorem rankOf {c o : Nat} (ho : o < smBytes) : (env k t).rank (adr c o) = some (c % 2) := by
  have : (env k t).rank (adr c o) = (small k t).rank (adr c o) := by unfold Env.rank; rw [env_mapa]
  rw [this]; exact h.alone.rankOf t ho
theorem bytesOwn {al n o : Nat} (hn : o + n ≤ smBytes) (h0 : 0 < n) (ha : o % al = 0) (hal : 1024 % al = 0) :
    (env k t).bytes (.sp .shared) al n (adr t.1 o) = some ((List.range n).map fun j => sm k t.1 (o + j)) := by
  rw [env_bytes, h.alone.bytesOwn t hn h0 ha hal, Option.map_some, List.map_map]; simp only [sm_eq]; rfl
theorem bytesBoth {c al n o : Nat} (hc : ld c = ld t.1) (hn : o + n ≤ smBytes) (h0 : 0 < n) (ha : o % al = 0) (hal : 1024 % al = 0) :
    (env k t).bytes .cluster al n (adr c o) = some ((List.range n).map fun j => sm k c (o + j)) := by
  rw [env_bytes, h.alone.bytesBoth t hc hn h0 ha hal, Option.map_some, List.map_map]; simp only [sm_eq]; rfl

/-! ## The parameters -/

theorem par {i : Nat} (v : Var) (hv : pars[i]? = some v) {o al : Nat} (ho : o < v.size) (ha : o % al = 0) (hal : v.align % al = 0) :
    (env k t).locate (.sp .param) al (2 ^ 18 * (i + 1) + o) = some (k.own (.byte (parName i) none o)) := by
  rw [env_at, h.alone.par t v hv ho ha hal]; rfl
/-- **The maps**, each at its place. -/
theorem tmap {n : Nat} {m : Tmap} (hm : (n, m) ∈ placed (C.buffer k.r k.r) (Arr.addr k.g)) : (env k t).tmap n = some m := by
  rw [env_tmap]; exact h.alone.tmap t (h.host.maps.mem_iff.2 hm)

/-! ## Global bytes -/

theorem global (al m : Nat) : (env k t).locate (.sp .global) al m = (k.ℓ.allocLoc al m).map k.own := by
  rw [env_at]; exact congrArg _ (h.alone.global t al m)
theorem allocAt {q n a al : Nat} (hb : k.ℓ.Buffer q n) (hq : q ≤ a) (hn : a + al ≤ q + n) (h0 : 0 < al) (ha : a % al = 0) :
    ∃ l, k.ℓ.allocLoc al a = some l ∧ k.ℓ.allocLoc 1 a = some l ∧ ∃ i o, l = .heap i o := h.alone.allocAt hb hq hn h0 ha
end Setup

/-- The `n` global bytes from address `a`. -/
def gl (k : Job) (a n : Nat) : List Loc := (gl₀ k.ℓ a n).map k.own

namespace Setup
variable (h : Setup k C) (t : Thread k)
include h
theorem gl_get {q n a w : Nat} (hb : k.ℓ.Buffer q n) (hq : q ≤ a) (hn : a + w ≤ q + n) :
    (gl k a w).length = w ∧ ∀ (j : Nat) l, (gl k a w)[j]? = some l ↔ j < w ∧ (k.ℓ.allocLoc 1 (a + j)).map k.own = some l := by
  obtain ⟨-, h1, h2⟩ := h.alone.gl_get hb hq hn
  refine ⟨by rw [gl, List.length_map, h1], fun j l => ?_⟩
  simp only [gl, List.getElem?_map, Option.map_eq_some_iff, h2 j]
  exact ⟨fun ⟨m, ⟨a, b⟩, e⟩ => ⟨a, m, b, e⟩, fun ⟨a, m, b, e⟩ => ⟨m, ⟨a, b⟩, e⟩⟩
theorem glBytes {q n a w : Nat} (hb : k.ℓ.Buffer q n) (hq : q ≤ a) (hn : a + w ≤ q + n) (hw : 0 < w) (ha : a % w = 0) :
    (env k t).bytes (.sp .global) w w a = some (gl k a w) := by
  rw [env_bytes, h.alone.glBytes t hb hq hn hw ha]; rfl
end Setup
attribute [irreducible] sm
end Lachesis.MegaMoeEightGpus
