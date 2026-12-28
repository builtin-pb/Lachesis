import Kernels.MegaMhc.Results
import Kernels.MegaMhc.Follow
import Kernels.MegaMhc.Text
import Proofs.Kit.Launches
import Proofs.Kit.Warp.Footprint
import Proofs.Kit.TensorSeparation

/-! # What a thread of a stream finds: its lines, its registers, its bytes

A proof speaks of one launch of the stream (`Job`) and of its threads. A thread names the places of its own launch: `sm k c o` is byte `o` of block `c`'s shared array, `pl k a` the parameter byte at address `a`, `gl k b o` byte `o` of buffer `b`. An execution knows the last by its memory, `hp k b o`, which of all buffers only the counters share between launches. -/

namespace Lachesis.MegaMhc
open Front

/-- A place as a thread of the stream names it: its launch's own. -/
abbrev Loc := Option Nat × Front.Loc
/-- The threads of a stream. -/
abbrev Threads (S : Launches) := (κ : Fin S.launches.length) × (Fin S.launches[κ].ℓ.nctas × Fin S.launches[κ].ℓ.nthreads)

/-- A launch of a stream. -/
structure Job where
  S : Launches
  κ : Fin S.launches.length

namespace Job
variable (k : Job)
abbrev g : Launched := k.S.launches[k.κ]
abbrev ℓ : KLaunch := k.g.ℓ
abbrev prog := k.S.prog
/-- Its number in the stream. -/
abbrev j : Nat := k.κ.val
/-- How many tokens it has. -/
abbrev rows : Nat := MegaMhc.rows k.ℓ
/-- A place that the launch names. -/
abbrev own (l : Front.Loc) : Loc := (some k.κ.val, l)
end Job

abbrev Thread (k : Job) := Fin k.ℓ.nctas × Fin k.ℓ.nthreads
instance {k : Job} : CoeOut (Thread k) (Threads k.S) := ⟨fun t => ⟨k.κ, t⟩⟩
/-- The thread's surroundings in the stream, and as its launch gives them. -/
abbrev env (k : Job) (t : Thread k) : Env Nat Loc := k.prog.env ⟨k.κ, t⟩
abbrev small (k : Job) (t : Thread k) : Env Nat Front.Loc := k.ℓ.env k.g.d t.1 t.2

/-- What the host establishes of a stream. -/
def Hosted (S : Launches) : Prop := ∃ ds, [text].mapM (decodeKernelText · (dependent := true)) = .ok ds ∧ Contract S ds ∧ S.Admits ds

/-- What it establishes of one launch. -/
structure Setup (k : Job) : Prop where
  all : Hosted k.S
  call : ∃ state, Call state k.j k.g
  admits : k.ℓ.Admits k.g.d
  dec : k.g.d = text.program

theorem Hosted.texts {ds : List KDecoded} (h : [text].mapM (decodeKernelText · (dependent := true)) = .ok ds) : ds = [text.program] := by
  simp only [List.mapM_cons, List.mapM_nil, text.decoded] at h
  exact (Except.ok.inj h).symm

theorem Hosted.setup {S : Launches} (h : Hosted S) (κ : Fin S.launches.length) : Setup ⟨S, κ⟩ := by
  obtain ⟨ds, h1, h2, h3⟩ := id h
  obtain ⟨state, hc⟩ := h2.2
  obtain ⟨a, b, -⟩ := h3.2.1 _ (List.getElem_mem κ.isLt)
  exact ⟨h, ⟨state, hc _ _ (List.getElem?_eq_getElem κ.isLt)⟩, b, by rw [Hosted.texts h1] at a; exact List.mem_singleton.1 a⟩

/-! ## The text -/

/-- How many lines the text has. -/
abbrev tlen : Nat := 4186
/-- Line `p`; behind the text the two of a launch that comes after others: the wait for them, and the way to the first line. -/
noncomputable def line (p : Nat) : Line := bif Nat.blt p tlen then text.line p else bif Nat.beq p tlen then (none, .asyncWait .start) else (none, .bra 0)

theorem line_text {p : Nat} (h : p < tlen) : line p = text.line p := by simp [line, h]

theorem line_wait : line tlen = (none, .asyncWait .start) := by simp [line]
theorem line_jump : line (tlen + 1) = (none, .bra 0) := by simp [line]

set_option maxRecDepth 100000 in
theorem lines_ok : ((List.range (tlen + 2)).all fun p => lineOk (line p)) = true := by decide +kernel

private theorem range_two (n : Nat) : List.range (n + 2) = List.range n ++ [n, n + 1] := by rw [List.range_succ, List.range_succ, List.append_assoc]; rfl
theorem body_length : text.program.body.length = tlen := by rw [text.body, List.length_map, List.length_range]

/-! ## The shared array and the parameters, as the text declares them -/

/-- The shared array, and its bytes, which the launch gives. -/
noncomputable def smem : String := text.program.ext.getD ""
abbrev smBytes : Nat := 227328
/-- Parameter `i`'s name and its size. -/
noncomputable def pname (i : Nat) : String := (text.program.params[i]?).elim "" (·.name)
def psize (i : Nat) : Nat := if i < 8 then 128 else if i = 8 then 64 else if i = 9 then 88 else if i < 12 then 8 else 0
/-- The `n` bytes from address `a` lie in one parameter. -/
def Inside (a n : Nat) : Prop := 2 ^ 18 ≤ a ∧ a % 2 ^ 18 + n ≤ psize (a / 2 ^ 18 - 1) ∧ 0 < n
instance (a n : Nat) : Decidable (Inside a n) := by unfold Inside; infer_instance

set_option maxRecDepth 100000 in
theorem shared_is : (text.program.vars smBytes).vars.filter (·.space == .shared) = [⟨smem, .shared, 1024, smBytes, 1024, []⟩] := by decide +kernel
set_option maxRecDepth 100000 in
theorem params_are : text.program.params = (List.range 12).map fun i => ⟨pname i, .param, 2 ^ 18 * (i + 1), psize i, if i < 8 then 128 else 8, []⟩ := by decide +kernel
set_option maxRecDepth 100000 in
theorem nonshared : text.program.V.vars.filter (·.space != .shared) = text.program.params := by decide +kernel
set_option maxRecDepth 100000 in
theorem names : (text.program.params.map (·.name)).Nodup := by decide +kernel

theorem param_get {i : Nat} (hi : i < 12) : text.program.params[i]? = some ⟨pname i, .param, 2 ^ 18 * (i + 1), psize i, if i < 8 then 128 else 8, []⟩ := by
  rw [params_are, List.getElem?_map, List.getElem?_range hi]; rfl
theorem param_space : ∀ q ∈ text.program.params, q.space = .param := by
  rw [params_are]; intro q hq; obtain ⟨_, -, rfl⟩ := List.mem_map.1 hq; rfl
theorem psize_le (i : Nat) : psize i ≤ 128 := by unfold psize; split_ifs <;> omega
theorem Inside.lt {a n : Nat} (h : Inside a n) : a / 2 ^ 18 - 1 < 12 := by
  obtain ⟨-, h1, h2⟩ := h
  by_contra h3
  rw [psize, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)] at h1; omega
theorem Inside.at {a n q : Nat} (h : Inside a n) (hq : q < n) : (a + q) / 2 ^ 18 = a / 2 ^ 18 ∧ (a + q) % 2 ^ 18 = a % 2 ^ 18 + q := by
  have := h.2.1; have := psize_le (a / 2 ^ 18 - 1); omega
theorem Inside.one {a n q : Nat} (h : Inside a n) (hq : q < n) : Inside (a + q) 1 := by
  obtain ⟨h1, h2⟩ := h.at hq
  refine ⟨by have := h.1; omega, ?_, Nat.one_pos⟩
  rw [h1, h2]; have := h.2.1; omega

/-! ## Places -/

/-- Byte `o` of block `c`'s shared array. -/
noncomputable def sm (k : Job) (c o : Nat) : Loc := k.own (.byte smem (some (c, none)) o)
/-- The parameter byte at address `a`. -/
noncomputable def pl (k : Job) (a : Nat) : Loc := k.own (.byte (pname (a / 2 ^ 18 - 1)) none (a % 2 ^ 18))
/-- Byte `o` of buffer `b`, as the launch names it. -/
def gl (k : Job) (b : Buf) (o : Nat) : Loc := k.own (.heap (buffers.idxOf b) o)
/-- The same byte, by its memory. -/
def hp (k : Job) (b : Buf) (o : Nat) : Loc := (none, .heap (memory k.j (buffers.idxOf b)) o)
/-- What the host passes in the `w` bytes at parameter address `a`. -/
def given (k : Job) (a w : Nat) : Nat := (k.ℓ.arg (a / 2 ^ 18 - 1)).field (a % 2 ^ 18) w

variable {k : Job}

theorem sm_inj {c c' o o' : Nat} {k' : Job} : sm k c o = sm k' c' o' ↔ k.j = k'.j ∧ c = c' ∧ o = o' := by simp [sm]
theorem idx_lt (b : Buf) : buffers.idxOf b < 16 := by cases b <;> decide
theorem idx_get (b : Buf) : buffers[buffers.idxOf b]? = some b := by cases b <;> decide
theorem idx_inj {b b' : Buf} (h : buffers.idxOf b = buffers.idxOf b') : b = b' := Option.some.inj ((idx_get b).symm.trans ((congrArg (buffers[·]?) h).trans (idx_get b')))
theorem idx_zero {b : Buf} : buffers.idxOf b = 0 ↔ b = .counters := by cases b <;> decide
theorem gl_inj {b b' : Buf} {o o' : Nat} {k' : Job} : gl k b o = gl k' b' o' ↔ k.j = k'.j ∧ b = b' ∧ o = o' := by
  simp only [gl, Prod.mk.injEq, Option.some.injEq, Front.Loc.heap.injEq]
  exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, idx_inj h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, h2 ▸ rfl, h3⟩⟩
/-- **Launches share the counters alone.** -/
theorem hp_inj {b b' : Buf} {o o' : Nat} {k' : Job} : hp k b o = hp k' b' o' ↔ b = b' ∧ o = o' ∧ (b = .counters ∨ k.j = k'.j) := by
  have h1 := idx_lt b; have h2 := idx_lt b'
  simp only [hp, Prod.mk.injEq, true_and, Front.Loc.heap.injEq, memory]
  constructor
  · rintro ⟨h, rfl⟩
    split_ifs at h with h3 h4 h4
    · exact ⟨idx_inj (h3.trans h4.symm), rfl, .inl (idx_zero.1 h3)⟩
    · omega
    · omega
    · exact ⟨idx_inj (by omega), rfl, .inr (by omega)⟩
  · rintro ⟨rfl, rfl, rfl | h⟩
    · exact ⟨rfl, rfl⟩
    · rw [h]; exact ⟨rfl, rfl⟩
theorem hp_ne_sm {b : Buf} {o c o' : Nat} {k' : Job} : hp k b o ≠ sm k' c o' := by simp [hp, sm]
theorem sm_ne_pl {c o a : Nat} {k' : Job} : sm k c o ≠ pl k' a := by simp [sm, pl]

section
variable {Th Cta : Type} [Inhabited Cta]
local notation "I" => ids Th Cta (Nat × Nat) Loc k.S.host
/-- **A buffer's byte is its memory's.** -/
theorem byte_gl (b : Buf) (o : Nat) (hm : k.g.memory = memory k.j) : (I).byte (gl k b o) = hp k b o := by
  rw [gl, Launches.byte_heap (List.getElem?_eq_getElem k.κ.isLt), show (k.S.launches[k.κ.val]).memory = _ from hm]; rfl
theorem byte_sm (c o : Nat) : (I).byte (sm k c o) = sm k c o := Launches.byte_own nofun
instance {c o : Nat} : (I).Lone (sm k c o) := Launches.lone nofun
instance {a : Nat} : (I).Lone (pl k a) := Launches.lone nofun
end

/-! ## The surroundings in the stream are the launch's own, each place marked with its launch -/
section
variable (t : Thread k)
theorem env_eq : env k t = let e := (small k t).map k.own ((small k t).pair.map fun p => ⟨fun (o, l) => if o = some k.κ.val then (p.peer l).map k.own else none, k.own p.hand⟩)
    let e := { e with multi := (env k t).multi }
    if k.g.prereqs.isEmpty && k.g.inFlight.isEmpty then e else startAfter e := by
  simp only [env, Launches.prog]; split <;> rfl
local macro "env_field" : tactic => `(tactic| (rw [env_eq]; dsimp only; split <;> rfl))
theorem env_locate (w : Win) (al n : Nat) : (env k t).locate w al n = ((small k t).locate w al n).map k.own := by env_field
theorem env_tid : (env k t).tid = t.2.val := by env_field
theorem env_mapa : (env k t).mapa = mapaOf (PTX.vol k.ℓ.cluster) := by env_field
theorem env_tmap (n : Nat) : (env k t).tmap n = k.ℓ.maps.lookup n := by env_field
theorem env_leader (m : Nat) : (env k t).leader m = k.ℓ.leader t.1 (t.2.val / 32) m := by env_field
theorem env_policy (n : Nat) : (env k t).policy n = (cachePolicies.contains n || k.ℓ.policy n) := by env_field
theorem env_bar (b : BarId) : (env k t).bar b = k.own (.bar t.1.val b) := by env_field
theorem env_round (m : Nat) : (env k t).round m = k.own (.cround (k.ℓ.clusters.clu t.1.val) m) := by env_field
theorem env_meet (m n : Nat) : (env k t).meet m n = k.own (.meet t.1.val (t.2.val / 32) m n) := by env_field
theorem env_wg : (env k t).wg = some (k.own (.wg t.1.val (t.2.val / wgThreads))) := by env_field
theorem env_lane : (env k t).lane.val = t.2.val % 32 := by show (env k t).tid % 32 = _; rw [env_tid]
private theorem env_window : (env k t).window = (small k t).window := by env_field
private theorem env_ctaSize : (env k t).ctaSize = (small k t).ctaSize := by env_field
private theorem env_cluSize : (env k t).cluSize = (small k t).cluSize := by env_field
private theorem env_wgLanes : (env k t).wgLanes = (small k t).wgLanes := by env_field
private theorem env_initial : (env k t).initial = (small k t).initial := by env_field
private theorem env_arch : (env k t).arch = k.ℓ.arch := by env_field
private theorem env_alloc : (env k t).alloc = (small k t).alloc.map k.own := by env_field
private theorem env_pair : (env k t).pair = (small k t).pair.map fun p => ⟨fun (o, l) => if o = some k.κ.val then (p.peer l).map k.own else none, k.own p.hand⟩ := by env_field
private theorem env_code : (env k t).code = if k.g.prereqs.isEmpty && k.g.inFlight.isEmpty then k.g.d.body else k.g.d.body ++ [(none, .asyncWait .start), (none, .bra 0)] := by
  rw [env_eq]; by_cases h : (k.g.prereqs.isEmpty && k.g.inFlight.isEmpty) = true <;> simp only [h, ite_true, ite_false, Bool.false_eq_true] <;> rfl
private theorem env_entry : (env k t).entry = if k.g.prereqs.isEmpty && k.g.inFlight.isEmpty then 0 else k.g.d.body.length := by
  rw [env_eq]; by_cases h : (k.g.prereqs.isEmpty && k.g.inFlight.isEmpty) = true <;> simp only [h, ite_true, ite_false, Bool.false_eq_true] <;> rfl
end

/-! ## Boxes of the tensors -/

/-- A byte that a box of a tensor of two axes takes is one of an element of the tensor and of the box. -/
theorem byte2 {m : Tmap} {a0 a1 : Axis} (ha : m.axes = [a0, a1]) (hp : m.pack = 1) {x0 x1 : Int} {sh g u : Nat} {ps : List (Option Nat × Nat)} (hb : m.bytes [x0, x1] sh = some ps) (hg : (some g, u) ∈ ps) :
    ∃ d0 d1 b, b < a0.stride ∧ d0 < a0.size ∧ d1 < a1.size ∧ (x0 ≤ d0 ∧ (d0 : Int) < x0 + a0.box) ∧ (x1 ≤ d1 ∧ (d1 : Int) < x1 + a1.box) ∧ g = m.base + (d0 * a0.stride + d1 * a1.stride + b) := by
  obtain ⟨-, d, b, h1, h2, h3, h4⟩ := Tmap.byte_digits (a0 := a0) (by rw [ha]; rfl) hb hg
  obtain ⟨base, axes, span, atom, im, pack, pad⟩ := m
  obtain rfl := ha; obtain rfl := hp
  exact ⟨d 0, d 1, b, h1, h2 0, h2 1, h3 0 (by simp), h3 1 (by simp), by rw [h4]; simp [List.finRange_succ]; omega⟩
/-- So of three axes. -/
theorem byte3 {m : Tmap} {a0 a1 a2 : Axis} (ha : m.axes = [a0, a1, a2]) (hp : m.pack = 1) {x0 x1 x2 : Int} {sh g u : Nat} {ps : List (Option Nat × Nat)} (hb : m.bytes [x0, x1, x2] sh = some ps) (hg : (some g, u) ∈ ps) :
    ∃ d0 d1 d2 b, b < a0.stride ∧ d0 < a0.size ∧ d1 < a1.size ∧ d2 < a2.size ∧ (x0 ≤ d0 ∧ (d0 : Int) < x0 + a0.box) ∧ (x1 ≤ d1 ∧ (d1 : Int) < x1 + a1.box) ∧ (x2 ≤ d2 ∧ (d2 : Int) < x2 + a2.box) ∧
      g = m.base + (d0 * a0.stride + d1 * a1.stride + d2 * a2.stride + b) := by
  obtain ⟨-, d, b, h1, h2, h3, h4⟩ := Tmap.byte_digits (a0 := a0) (by rw [ha]; rfl) hb hg
  obtain ⟨base, axes, span, atom, im, pack, pad⟩ := m
  obtain rfl := ha; obtain rfl := hp
  exact ⟨d 0, d 1, d 2, b, h1, h2 0, h2 1, h2 2, h3 0 (by simp), h3 1 (by simp), h3 2 (by simp), by rw [h4]; simp [List.finRange_succ]; omega⟩

/-- The buffers that tensors are of, in the order of their parameters. -/
def tiled : List Buf := [.residual, .x, .fn, .post, .comb, .pre, .newResidual, .y]
/-- The axes of a tensor of `t` tokens: elements, then tokens or layers, then streams. -/
def axesOf (t : Nat) : Buf → List Axis
  | .residual | .newResidual => [⟨5120, 2, 64, 1⟩, ⟨t, 40960, 64, 1⟩, ⟨4, 10240, 4, 1⟩]
  | .x | .y => [⟨5120, 2, 64, 1⟩, ⟨t, 10240, 64, 1⟩]
  | .fn => [⟨5120, 4, 32, 1⟩, ⟨24, 81920, 24, 1⟩, ⟨4, 20480, 4, 1⟩]
  | .comb => [⟨16, 4, 16, 1⟩, ⟨t, 64, 64, 1⟩]
  | _ => [⟨4, 4, 4, 1⟩, ⟨t, 16, 64, 1⟩]
/-- The tensor of a buffer at address `a`. -/
def tensor (t a : Nat) (b : Buf) : Tmap :=
  { base := a, axes := axesOf t b, span := match b with | .comb => 64 | .post | .pre => 16 | _ => 128, atom := 16 }

theorem maps_eq (t : Nat) (a : Buf → Nat) : maps t a = tiled.zipIdx.map fun (b, i) => (paramGeneric + (i + 1) * slotSize, tensor t (a b) b) := rfl

theorem tensor_ok (t a : Nat) {b : Buf} (hb : b ∈ tiled) : (tensor t a b).Ok := by
  by_cases ht : 1 < t <;> simp only [tiled, List.mem_cons, List.not_mem_nil, or_false] at hb <;> rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Tmap.Ok, tensor, axesOf, Tmap.align, ht]

/-- **A byte that a box takes of a tensor is one of its buffer's.** -/
theorem tensor_in {t a : Nat} {b : Buf} (hb : b ∈ tiled) {cs : List Int} {sh g u : Nat} {ps : List (Option Nat × Nat)} (h : (tensor t a b).bytes cs sh = some ps) (hg : (some g, u) ∈ ps) : ∃ o, o < b.bytes t ∧ g = a + o := by
  have hl := (Tmap.bytes_ok h).2
  simp only [tiled, List.mem_cons, List.not_mem_nil, or_false] at hb
  have two {a0 a1 : Axis} (ha : (tensor t a b).axes = [a0, a1]) (hs : ∀ d0 d1 q, q < a0.stride → d0 < a0.size → d1 < a1.size → d0 * a0.stride + d1 * a1.stride + q < b.bytes t) : ∃ o, o < b.bytes t ∧ g = a + o := by
    rw [ha] at hl
    obtain ⟨x0, x1, rfl⟩ := List.length_eq_two.1 hl
    obtain ⟨d0, d1, q, h1, h2, h3, -, -, h4⟩ := byte2 ha rfl h hg
    exact ⟨_, hs d0 d1 q h1 h2 h3, h4⟩
  have three {a0 a1 a2 : Axis} (ha : (tensor t a b).axes = [a0, a1, a2]) (hs : ∀ d0 d1 d2 q, q < a0.stride → d0 < a0.size → d1 < a1.size → d2 < a2.size → d0 * a0.stride + d1 * a1.stride + d2 * a2.stride + q < b.bytes t) : ∃ o, o < b.bytes t ∧ g = a + o := by
    rw [ha] at hl
    obtain ⟨x0, x1, x2, rfl⟩ := List.length_eq_three.1 hl
    obtain ⟨d0, d1, d2, q, h1, h2, h3, h3', -, -, -, h4⟩ := byte3 ha rfl h hg
    exact ⟨_, hs d0 d1 d2 q h1 h2 h3 h3', h4⟩
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
    | exact two rfl fun d0 d1 q h1 h2 h3 => by simp only [Buf.bytes] at *; omega
    | exact three rfl fun d0 d1 d2 q h1 h2 h3 h4 => by simp only [Buf.bytes] at *; omega

/-- The words of a thread's own: its block's barriers, allocator and cells, and its warp's meetings. -/
def Word (t : Thread k) : Front.Loc → Prop
  | .bar c _ | .cround c _ | .alloc c _ | .wg c _ | .cell c _ _ => c = t.1.val
  | .meet c w _ _ => c = t.1.val ∧ w = t.2.val / 32
  | _ => False
/-- **The places that a thread touches**; of these it only reads the parameters. -/
inductive Touch (t : Thread k) (reads : Bool) : Loc → Prop
  | shared {o : Nat} (h : o < smBytes) : Touch t reads (sm k t.1 o)
  | buffer {b : Buf} {o : Nat} (h : o < b.bytes k.rows) : Touch t reads (gl k b o)
  | param {n : String} {q : Nat} (h : reads = true) : Touch t reads (k.own (.byte n none q))
  | word {l : Front.Loc} (h : Word t l) : Touch t reads (k.own l)
/-- So do all accesses of a record, its units' too. -/
def Touches (t : Thread k) (r : StepOut Loc) : Prop :=
  (∀ us ∈ r.unit, ∀ b ∈ us, ∀ l ∈ b.fp, Touch t (!b.op.writes) l) ∧ ∀ st ∈ r.own, ∀ b, Ev.acc b ∈ st → ∀ l ∈ b.fp, Touch t (!b.op.writes) l

namespace Setup
variable (h : Setup k) (t : Thread k)
include h

theorem grid : k.ℓ.grid = (148, 1, 1) := h.call.choose_spec.grid.1
theorem cluster : k.ℓ.cluster = (1, 1, 1) := h.call.choose_spec.grid.2
theorem block : k.ℓ.block = (768, 1, 1) := h.call.choose_spec.block.1
theorem dyn : k.ℓ.dyn = smBytes := h.call.choose_spec.block.2
theorem mem : k.g.memory = memory k.j := h.call.choose_spec.ordinary.2
theorem multi : k.g.multi = [] := h.call.choose_spec.ordinary.1
theorem tokens : 1 ≤ k.rows ∧ k.rows ≤ 2 ^ 20 := h.call.choose_spec.tokens
theorem nctas : k.ℓ.nctas = 148 := by simp [KLaunch.nctas, h.grid]
theorem nthreads : k.ℓ.nthreads = 768 := by simp [KLaunch.nthreads, h.block]
theorem cta : t.1.val < 148 := by have := t.1.isLt; have := h.nctas; omega
theorem tid : t.2.val < 768 := by have := t.2.isLt; have := h.nthreads; omega
theorem warp : t.2.val / 32 < 24 := by have := h.tid t; omega

/-! ## The lines -/

/-- Only the first launch has none before it. -/
theorem first : (k.g.prereqs.isEmpty && k.g.inFlight.isEmpty) = decide (k.j = 0) := by
  obtain ⟨ds, -, -, h3⟩ := h.all
  have hb := h3.2.2 _ _ (List.getElem?_eq_getElem k.κ.isLt)
  by_cases e : k.j = 0
  · have h1 : k.g.prereqs = [] := List.eq_nil_iff_forall_not_mem.2 fun p hp => by exact Nat.not_lt_zero p (e ▸ (hb.1 p hp).1)
    have h2 : k.g.inFlight = [] := List.eq_nil_iff_forall_not_mem.2 fun p hp => by exact Nat.not_lt_zero p (e ▸ (hb.2 p hp).1)
    rw [h1, h2, decide_eq_true e]; rfl
  · rw [decide_eq_false e]
    rcases h.call.choose_spec.stream 0 (Nat.pos_of_ne_zero e) with h1 | h1
    · cases hp : k.g.prereqs with
      | nil => rw [hp] at h1; cases h1
      | cons => rfl
    · cases hp : k.g.inFlight with
      | nil => rw [hp] at h1; cases h1
      | cons => simp
theorem code : (env k t).code = (List.range (if k.j = 0 then tlen else tlen + 2)).map line := by
  have e : text.program.body = (List.range tlen).map line := by
    rw [text.body]; exact List.map_congr_left fun p hp => (line_text (List.mem_range.1 hp)).symm
  rw [env_code, h.first, h.dec, e]
  by_cases h0 : k.j = 0
  · simp [h0]
  · rw [decide_eq_false h0, ite_eq_right Bool.false_ne_true, ite_eq_right h0, range_two tlen, List.map_append, List.map_cons, List.map_cons, List.map_nil, line_wait, line_jump]
theorem length : (env k t).code.length = if k.j = 0 then tlen else tlen + 2 := by rw [h.code, List.length_map, List.length_range]
theorem get {p : Nat} (hp : p < tlen) : (env k t).code[p]? = some (line p) := by
  rw [h.code, List.getElem?_map, List.getElem?_range (by split <;> omega)]; rfl
/-- **The thread's code is the text's**, and `lineOk` holds of each line. -/
theorem coded : Coded (env k t) line := fun p l hl => by
  rw [h.code, List.getElem?_map, Option.map_eq_some_iff] at hl
  obtain ⟨q, hq, rfl⟩ := hl
  obtain ⟨h1, rfl⟩ := List.getElem?_eq_some_iff.1 hq
  rw [List.length_range] at h1
  rw [List.getElem_range]
  exact ⟨rfl, List.all_eq_true.1 lines_ok _ (List.mem_range.2 (by split at h1 <;> omega))⟩
/-- Where it begins: at the first line, or in a later launch at the wait for those before it. -/
theorem entry : (env k t).start.pc = if k.j = 0 then 0 else tlen := by
  change (env k t).entry = _
  rw [env_entry, h.first, h.dec, body_length]; simp

/-! ## Who it is -/

/-- The first registers: the thread in its block, its lane, its block. -/
theorem initial : (env k t).start.regs = fun r => [t.2.val, t.2.val % 32, t.1.val][r]? := by
  funext r
  have regs := (k.ℓ.kenv k.g.d t.1 t.2).initial r
  rw [show k.g.d.sregs = [.tid .x, .laneid, .ctaid .x] by rw [h.dec]; rfl] at regs
  change (env k t).initial r = _
  rw [env_initial, show (small k t).initial r = _ from regs]
  rcases r with _ | _ | _ | r
  · change some (t.2.val % k.ℓ.block.1) = some t.2.val
    rw [h.block]; exact congrArg some (Nat.mod_eq_of_lt (h.tid t))
  · rfl
  · change some (t.1.val % k.ℓ.grid.1) = some t.1.val
    rw [h.grid]; exact congrArg some (Nat.mod_eq_of_lt (h.cta t))
  · simp

private theorem rank (c : Nat) : (k.ℓ.clusters).rank c = 0 := by
  change Clusters.rank ⟨_, k.ℓ.cluster⟩ c = 0
  rw [h.cluster]; exact Clusters.rank_one _ _
private theorem vol : PTX.vol k.ℓ.cluster = 1 := by rw [h.cluster]; rfl
theorem ctaOf {c : Nat} (hc : c < 148) : (k.ℓ.clusters).cta c 0 = c := by
  simp [KLaunch.clusters, h.grid, h.cluster, Clusters.cta, Clusters.id, pos]; omega
theorem clu {c : Nat} (hc : c < 148) : (k.ℓ.clusters).clu c = c := h.ctaOf hc
theorem window : (env k t).window = 0 := by
  rw [env_window]
  change (k.ℓ.clusters).rank t.1.val * PTX.ctaSharedWindow = _
  rw [h.rank, Nat.zero_mul]
theorem lanes : (env k t).lanes = full := by
  unfold Env.lanes; rw [env_wgLanes, env_tid]
  change (k.ℓ.env k.g.d t.1 t.2).lanes = full
  rw [KLaunch.env_lanes, List.filter_eq_self.mpr]
  · decide +kernel
  · intro a ha
    have := h.tid t; have := h.nthreads
    rw [List.mem_range] at ha
    rw [decide_eq_true_eq]; omega
theorem wgLanes : (env k t).wgLanes = 2 ^ 128 - 1 := by
  rw [env_wgLanes]
  change (((List.range wgThreads).filter fun q => t.2.val / wgThreads * wgThreads + q < k.ℓ.nthreads).map (2 ^ ·)).sum = _
  rw [List.filter_eq_self.mpr]
  · decide +kernel
  · intro a ha
    have := h.tid t; have := h.nthreads
    have e : wgThreads = 128 := rfl
    rw [List.mem_range, e] at ha
    rw [decide_eq_true_eq, e]; omega
theorem mates : (env k t).mates full = List.finRange 32 := by
  unfold Env.mates; rw [h.lanes t]; decide +kernel
theorem peers : (env k t).peers full = 32 := by
  unfold Env.peers; rw [h.mates t]; rfl
theorem leads : (env k t).leads = decide (t.2.val % 32 = 0) := by
  have e : ∀ x : Fin 32, (((List.finRange 32).find? fun k => full.testBit k.val) = some x) ↔ x.val = 0 := by decide +kernel
  unfold Env.leads; rw [h.lanes t, ← env_lane t]; exact decide_eq_decide.2 (e _)
theorem ctaSize : (env k t).ctaSize = 768 := by
  rw [env_ctaSize]; change 32 * ((k.ℓ.nthreads + 31) / 32) = _; rw [h.nthreads]
theorem cluSize : (env k t).cluSize = 768 := by
  rw [env_cluSize]; change PTX.vol k.ℓ.cluster * k.ℓ.nthreads = _; rw [h.vol, h.nthreads]
theorem arch : (env k t).arch = Env.b300 := (env_arch t).trans h.call.choose_spec.device.2
theorem alloc : (env k t).alloc = some (k.own (.alloc t.1.val 1)) := by
  rw [env_alloc]; change (some (if k.g.d.paired then _ else _)).map _ = _; rw [h.dec]; rfl
theorem pair : (env k t).pair = none := by
  rw [env_pair]; change (if k.g.d.paired then _ else _ : Option _).map _ = _; rw [h.dec]; rfl
theorem mapa {a : Nat} (ha : a < 2 ^ 24) : (env k t).mapa a 0 = some a := by
  rw [env_mapa, h.vol, mapaOf]
  have : PTX.ctaSharedWindow = 2 ^ 24 := rfl
  rw [this, ite_eq_left (by omega), Nat.zero_mul, Nat.zero_add, Nat.mod_eq_of_lt ha]

/-! ## Shared bytes -/

private theorem locSm {c u al v : Nat} : (k.g.d.vars k.ℓ.dyn).locate c u .shared al v = if 1024 ≤ v ∧ v < 1024 + smBytes ∧ 1024 % al = 0 ∧ (v - 1024) % al = 0 then some (.byte smem (some (c, none)) (v - 1024)) else none := by
  rw [Vars.locate, h.dyn, h.dec, shared_is]
  simp [and_assoc]
private theorem locShared (al v : Nat) : (small k t).locate (.sp .shared) al v = if 1024 ≤ v ∧ v < 1024 + smBytes ∧ 1024 % al = 0 ∧ (v - 1024) % al = 0 then some (.byte smem (some (t.1.val, none)) (v - 1024)) else none := by
  change (k.g.d.vars k.ℓ.dyn).locateIn (k.ℓ.clusters) t.1 t.2 (.sp .shared) al v = _
  have w : PTX.ctaSharedWindow = 2 ^ 24 := rfl
  simp only [Vars.locateIn, h.rank, w]
  split
  · rw [h.locSm, show v % 2 ^ 24 = v by omega]
  · rw [ite_eq_right (by unfold smBytes; omega)]
/-- Alone in its cluster, a block names the same bytes through the cluster's window. -/
private theorem locCluster (al v : Nat) : (small k t).locate .cluster al v = (small k t).locate (.sp .shared) al v := by
  change (k.g.d.vars k.ℓ.dyn).locateIn (k.ℓ.clusters) t.1 t.2 .cluster al v = (k.g.d.vars k.ℓ.dyn).locateIn (k.ℓ.clusters) t.1 t.2 (.sp .shared) al v
  have w : PTX.ctaSharedWindow = 2 ^ 24 := rfl
  have e : PTX.vol (k.ℓ.clusters).shape = 1 := h.vol
  simp only [Vars.locateIn, h.rank, w, e, Nat.lt_one_iff]
  split
  · rename_i h0; rw [h0, h.ctaOf (h.cta t)]
  · rfl

/-- The windows of the shared array: the block's and the cluster's, which is the block's alone. -/
def Near (w : Win) : Prop := w = .sp .shared ∨ w = .cluster

/-- **Shared byte `o` stands at address `1024 + o`.** -/
theorem shared {w : Win} (hw : Near w := by first | exact .inl rfl | exact .inr rfl) {al o : Nat} (ho : o < smBytes) (ha : o % al = 0) (hal : 1024 % al = 0) :
    (env k t).locate w al (1024 + o) = some (sm k t.1 o) := by
  rw [env_locate]
  have : (small k t).locate (.sp .shared) al (1024 + o) = some (.byte smem (some (t.1.val, none)) o) := by
    rw [h.locShared, Nat.add_sub_cancel_left, ite_eq_left ⟨by omega, by omega, hal, ha⟩]
  rcases hw with rfl | rfl
  · rw [this]; rfl
  · rw [h.locCluster, this]; rfl
/-- An address there names nothing else. -/
theorem shared_inv {w : Win} (hw : Near w) {al v : Nat} {l : Loc} (hl : (env k t).locate w al v = some l) : ∃ o < smBytes, v = 1024 + o ∧ o % al = 0 ∧ l = sm k t.1 o := by
  rw [env_locate, Option.map_eq_some_iff] at hl
  obtain ⟨l0, hl, rfl⟩ := hl
  have hl : (small k t).locate (.sp .shared) al v = some l0 := by
    rcases hw with rfl | rfl
    · exact hl
    · rwa [h.locCluster] at hl
  rw [h.locShared] at hl
  split at hl
  · cases hl; exact ⟨v - 1024, by omega, by omega, by omega, rfl⟩
  · cases hl
theorem shared_bytes {w : Win} (hw : Near w := by first | exact .inl rfl | exact .inr rfl) {al n o : Nat} (hn : o + n ≤ smBytes) (h0 : 0 < n) (ha : o % al = 0) (hal : 1024 % al = 0) :
    (env k t).bytes w al n (1024 + o) = some ((List.range n).map fun q => sm k t.1 (o + q)) := by
  simp only [Env.bytes, h.shared t hw (show o < smBytes by omega) ha hal, Option.isSome_some, guard, ↓reduceIte, Option.bind_eq_bind, Option.pure_def, Option.bind_some]
  refine Front.mapM_some fun q hq => ?_
  rw [List.mem_range] at hq
  rw [Nat.add_assoc]; exact h.shared t hw (by omega) (Nat.mod_one _) (Nat.mod_one _)
omit h in
private theorem inner {n m i q : Nat} (hi : i < m) (hq : q < n) : i * n + q < n * m := by
  have := Nat.mul_le_mul_right n (show i + 1 ≤ m from hi); rw [Nat.add_mul, Nat.one_mul] at this; rw [Nat.mul_comm n m]; omega
/-- The bytes of a load or store of `m` elements of `n`. -/
theorem shared_elems {w : Win} (hw : Near w := by first | exact .inl rfl | exact .inr rfl) {n m o : Nat} (hn : o + n * m ≤ smBytes) (h0 : 0 < n * m) (ha : o % (n * m) = 0) (hal : 1024 % (n * m) = 0) :
    (env k t).elems w n m (1024 + o) = some ((List.range m).map fun i => (List.range n).map fun q => sm k t.1 (o + i * n + q)) := by
  simp only [Env.elems, h.shared t hw (show o < smBytes by omega) ha hal, Option.isSome_some, guard, ↓reduceIte, Option.bind_eq_bind, Option.pure_def, Option.bind_some]
  refine Front.mapM_some fun i hi => Front.mapM_some fun q hq => ?_
  rw [List.mem_range] at hi hq
  have := inner hi hq
  rw [show 1024 + o + i * n + q = 1024 + (o + i * n + q) by omega]; exact h.shared t hw (by omega) (Nat.mod_one _) (Nat.mod_one _)

/-! ## Tensor Memory -/

theorem cell {al v : Nat} (h1 : tmemLane v < tmemLanes) (h2 : tmemCol v < tmemCols) : (env k t).locate (.sp .tmem) al v = some (k.own (.cell t.1 (tmemLane v) (tmemCol v))) := by
  rw [env_locate]
  change ((k.g.d.vars k.ℓ.dyn).locateIn (k.ℓ.clusters) t.1 t.2 (.sp .tmem) al v).map _ = _
  simp only [Vars.locateIn]
  rw [ite_eq_left ⟨h1, h2⟩]; rfl

/-! ## Parameters -/

theorem param {al a : Nat} (hi : Inside a 1) (ha : a % al = 0) (hal : 8 % al = 0) : (env k t).locate (.sp .param) al a = some (pl k a) := by
  rw [env_locate]
  change ((k.g.d.vars k.ℓ.dyn).locateIn (k.ℓ.clusters) t.1 t.2 (.sp .param) al a).map _ = _
  simp only [Vars.locateIn]
  rw [k.g.d.vars_locate _ (by decide), Vars.locate, h.dec, show text.program.V.vars.filter (·.space == .param) = _ from params_are]
  have h12 := hi.lt
  obtain ⟨h1, h2, -⟩ := hi
  have hs := psize_le (a / 2 ^ 18 - 1)
  rw [Front.findSome?_unique (a := ⟨pname (a / 2 ^ 18 - 1), .param, 2 ^ 18 * (a / 2 ^ 18 - 1 + 1), psize (a / 2 ^ 18 - 1), if a / 2 ^ 18 - 1 < 8 then 128 else 8, []⟩) (x := .byte (pname (a / 2 ^ 18 - 1)) none (a % 2 ^ 18)) ?_ (List.mem_map.2 ⟨_, List.mem_range.2 h12, rfl⟩) ?_]
  · rfl
  · have e : a - 2 ^ 18 * (a / 2 ^ 18 - 1 + 1) = a % 2 ^ 18 := by omega
    have hd : al ∣ 8 := Nat.dvd_of_mod_eq_zero hal
    have e1 : (if a / 2 ^ 18 - 1 < 8 then 128 else 8) % al = 0 := by
      split
      · exact Nat.mod_eq_zero_of_dvd (hd.trans (by decide))
      · exact hal
    have e2 : a % 2 ^ 18 % al = 0 := by rw [Nat.mod_mod_of_dvd _ (hd.trans (by decide))]; exact ha
    simp only [e, e1, e2]
    rw [ite_eq_left (by simp only [Bool.and_eq_true, decide_eq_true_eq, beq_self_eq_true, and_true]; omega)]
  · intro v hv hne
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hv
    have : j ≠ a / 2 ^ 18 - 1 := by rintro rfl; exact hne rfl
    have := psize_le j
    rw [ite_eq_right]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    omega
/-- **The bytes of a load of the host's parameters**, `m` numbers of `n` bytes. -/
theorem param_elems {n m a : Nat} (hi : Inside a (n * m)) (ha : a % (n * m) = 0) (hal : 8 % (n * m) = 0) :
    (env k t).elems (.sp .param) n m a = some ((List.range m).map fun i => (List.range n).map fun q => pl k (a + i * n + q)) := by
  have h0 := h.param t (al := n * m) (hi.one (q := 0) hi.2.2) ha hal
  rw [Nat.add_zero] at h0
  simp only [Env.elems, h0, Option.isSome_some, guard, ↓reduceIte, Option.bind_eq_bind, Option.pure_def, Option.bind_some]
  refine Front.mapM_some fun i hi' => Front.mapM_some fun q hq => ?_
  rw [List.mem_range] at hi' hq
  rw [Nat.add_assoc]; exact h.param t (hi.one (inner hi' hq)) (Nat.mod_one _) (Nat.mod_one _)
/-- An address in this window names a parameter's byte, or none. -/
theorem param_inv {al v : Nat} {l : Loc} (hl : (env k t).locate (.sp .param) al v = some l) : ∃ q ∈ text.program.params, ∃ b, l = k.own (.byte q.name none b) := by
  rw [env_locate, Option.map_eq_some_iff] at hl
  obtain ⟨l0, hl, rfl⟩ := hl
  change (k.g.d.vars k.ℓ.dyn).locate t.1 t.2 .param al v = _ at hl
  rw [k.g.d.vars_locate _ (by decide), Vars.locate, h.dec, show text.program.V.vars.filter (·.space == .param) = _ from params_are, ← params_are] at hl
  obtain ⟨x, hx, hl⟩ := List.exists_of_findSome?_eq_some hl
  have hs := param_space x hx
  split at hl
  · cases hl; rw [hs]; exact ⟨_, hx, _, rfl⟩
  · cases hl

/-! ## Buffers -/

/-- A buffer is its allocation. -/
theorem buffer (b : Buf) : ∃ A, k.ℓ.allocs[buffers.idxOf b]? = some A ∧ A.base = b.addr k.ℓ ∧ A.size = b.bytes k.rows := by
  have e := congrArg (·[buffers.idxOf b]?) h.call.choose_spec.layout
  simp only [List.getElem?_map, idx_get, Option.map_some] at e
  obtain ⟨A, h1, h2⟩ := Option.map_eq_some_iff.1 e
  exact ⟨A, h1, congrArg Prod.fst h2, congrArg Prod.snd h2⟩
theorem below (b : Buf) : b.addr k.ℓ + b.bytes k.rows < 2 ^ 64 := by
  obtain ⟨A, h1, h2, h3⟩ := h.buffer b
  rw [← h2, ← h3]; exact h.admits.below A (List.mem_of_getElem? h1)
theorem aligned (b : Buf) : b.align ∣ b.addr k.ℓ := h.call.choose_spec.aligned b
/-- Buffers share no address. -/
theorem apart {b b' : Buf} (hne : b ≠ b') : b.addr k.ℓ + b.bytes k.rows ≤ b'.addr k.ℓ ∨ b'.addr k.ℓ + b'.bytes k.rows ≤ b.addr k.ℓ := by
  obtain ⟨A, h1, h2, h3⟩ := h.buffer b
  obtain ⟨A', h1', h2', h3'⟩ := h.buffer b'
  rw [← h2, ← h3, ← h2', ← h3']; exact h.admits.apart _ _ A A' h1 h1' fun e => hne (idx_inj e)

private theorem glob (al v : Nat) : (env k t).locate (.sp .global) al v = (k.ℓ.allocLoc al v).map k.own := by
  rw [env_locate]
  congr 1
  change k.ℓ.locate k.g.d t.1 t.2 (.sp .global) al v = _
  have : (k.g.d.vars k.ℓ.dyn).locateIn (k.ℓ.clusters) t.1 t.2 (.sp .global) al v = none := by
    simp only [Vars.locateIn, k.g.d.vars_locate _ (sp := .global) (by decide)]
    rw [h.dec]; exact text.program.locate_none nonshared param_space (by decide) (by decide) _ _ _ _
  simp only [KLaunch.locate, this]
/-- **Byte `o` of a buffer stands `o` behind its address.** -/
theorem global {b : Buf} {al o : Nat} (ho : o + al ≤ b.bytes k.rows) (h0 : 0 < al) (ha : (b.addr k.ℓ + o) % al = 0) :
    (env k t).locate (.sp .global) al (b.addr k.ℓ + o) = some (gl k b o) := by
  obtain ⟨A, h1, h2, h3⟩ := h.buffer b
  rw [h.glob, allocLoc_eq k.ℓ h1 (by omega) (by omega) ha h0 fun q B hB hne => h.admits.apart q _ B A hB h1 hne, h2, Nat.add_sub_cancel_left]; rfl
theorem global_inv {al v : Nat} {l : Loc} (hl : (env k t).locate (.sp .global) al v = some l) : ∃ b : Buf, ∃ o < b.bytes k.rows, v = b.addr k.ℓ + o ∧ l = gl k b o := by
  rw [h.glob, Option.map_eq_some_iff] at hl
  obtain ⟨l0, hl, rfl⟩ := hl
  obtain ⟨i, A, hA, h1, h2, rfl⟩ := allocLoc_byte hl
  have hi : i < 16 := by
    have := congrArg List.length h.call.choose_spec.layout
    rw [List.length_map, List.length_map] at this
    exact lt_of_lt_of_eq (List.getElem?_eq_some_iff.1 hA).1 this
  obtain ⟨b, rfl⟩ : ∃ b : Buf, buffers.idxOf b = i := by
    have : ∀ i < 16, ∃ b ∈ buffers, buffers.idxOf b = i := by decide
    obtain ⟨b, -, hb⟩ := this i hi; exact ⟨b, hb⟩
  obtain ⟨A', h1', h2', h3'⟩ := h.buffer b
  cases hA.symm.trans h1'
  exact ⟨b, v - A.base, by omega, by omega, rfl⟩
theorem global_bytes {b : Buf} {al n o : Nat} (hn : o + n ≤ b.bytes k.rows) (hal : 0 < al ∧ al ≤ n) (ha : (b.addr k.ℓ + o) % al = 0) :
    (env k t).bytes (.sp .global) al n (b.addr k.ℓ + o) = some ((List.range n).map fun q => gl k b (o + q)) := by
  simp only [Env.bytes, h.global t (show o + al ≤ b.bytes k.rows by omega) hal.1 ha, Option.isSome_some, guard, ↓reduceIte, Option.bind_eq_bind, Option.pure_def, Option.bind_some]
  refine Front.mapM_some fun q hq => ?_
  rw [List.mem_range] at hq
  rw [Nat.add_assoc]; exact h.global t (by omega) Nat.one_pos (Nat.mod_one _)
theorem global_elems {b : Buf} {n m o : Nat} (hn : o + n * m ≤ b.bytes k.rows) (h0 : 0 < n * m) (ha : (b.addr k.ℓ + o) % (n * m) = 0) :
    (env k t).elems (.sp .global) n m (b.addr k.ℓ + o) = some ((List.range m).map fun i => (List.range n).map fun q => gl k b (o + i * n + q)) := by
  simp only [Env.elems, h.global t hn h0 ha, Option.isSome_some, guard, ↓reduceIte, Option.bind_eq_bind, Option.pure_def, Option.bind_some]
  refine Front.mapM_some fun i hi => Front.mapM_some fun q hq => ?_
  rw [List.mem_range] at hi hq
  have := inner hi hq
  rw [show b.addr k.ℓ + o + i * n + q = b.addr k.ℓ + (o + i * n + q) by omega]; exact h.global t (by omega) Nat.one_pos (Nat.mod_one _)
/-- A buffer is named by its generic addresses too. -/
theorem generic {b : Buf} {al o : Nat} (ho : o + al ≤ b.bytes k.rows) (h0 : 0 < al) (ha : (b.addr k.ℓ + o) % al = 0) :
    (env k t).locate .generic al (b.addr k.ℓ + o) = some (gl k b o) := by
  obtain ⟨A, h1, h2, h3⟩ := h.buffer b
  have hA := List.mem_of_getElem? h1
  have w1 := h.admits.windows A hA .shared _ _ rfl
  have w2 := h.admits.windows A hA .local _ _ rfl
  have n1 : (k.g.d.vars k.ℓ.dyn).locateIn (k.ℓ.clusters) t.1 t.2 .generic al (b.addr k.ℓ + o) = none := by
    rw [Vars.locateIn_generic, ite_eq_right, ite_eq_right, k.g.d.vars_locate _ (by decide), h.dec]
    · exact text.program.locate_none nonshared param_space (by decide) (by decide) _ _ _ _
    · omega
    · intro hh; rw [show PTX.vol (k.ℓ.clusters).shape = PTX.vol k.ℓ.cluster from rfl] at hh; omega
  have e := h.global t ho h0 ha
  rw [h.glob] at e
  rw [env_locate, ← e]
  congr 1
  change (match (k.g.d.vars k.ℓ.dyn).locateIn (k.ℓ.clusters) t.1 t.2 .generic al (b.addr k.ℓ + o) with | some l => some l | none => k.ℓ.allocLoc al (b.addr k.ℓ + o)) = _
  rw [n1]
theorem generic_elems {b : Buf} {n m o : Nat} (hn : o + n * m ≤ b.bytes k.rows) (h0 : 0 < n * m) (ha : (b.addr k.ℓ + o) % (n * m) = 0) :
    (env k t).elems .generic n m (b.addr k.ℓ + o) = some ((List.range m).map fun i => (List.range n).map fun q => gl k b (o + i * n + q)) := by
  rw [← h.global_elems t hn h0 ha]
  have h1 : ∀ i < m, ∀ q < n, i * n + q < n * m := fun i hi q hq => by
    calc i * n + q < i * n + n := by omega
      _ = (i + 1) * n := by ring
      _ ≤ m * n := Nat.mul_le_mul_right n hi
      _ = n * m := Nat.mul_comm ..
  simp only [Env.elems, h.global t hn h0 ha, h.generic t hn h0 ha, Option.isSome_some, guard, ↓reduceIte, Option.bind_eq_bind, Option.pure_def, Option.bind_some]
  refine (Front.mapM_some (g := fun i => (List.range n).map fun q => gl k b (o + i * n + q)) fun i hi => Front.mapM_some fun q hq => ?_).trans (Front.mapM_some fun i hi => Front.mapM_some fun q hq => ?_).symm
  all_goals
    have := h1 i (List.mem_range.1 hi) q (List.mem_range.1 hq)
    have e1 := h.generic t (b := b) (al := 1) (o := o + i * n + q) (by omega) Nat.one_pos (Nat.mod_one _)
    have e2 := h.global t (b := b) (al := 1) (o := o + i * n + q) (by omega) Nat.one_pos (Nat.mod_one _)
    rw [show b.addr k.ℓ + o + i * n + q = b.addr k.ℓ + (o + i * n + q) by omega]
    first | exact e1 | exact e2
/-- Its alignment, from the buffer's and the offset's. -/
theorem multiple {b : Buf} {al o : Nat} (hb : b.align % al = 0) (ho : o % al = 0) : (b.addr k.ℓ + o) % al = 0 :=
  Nat.mod_eq_zero_of_dvd (Nat.dvd_add ((Nat.dvd_of_mod_eq_zero hb).trans (h.aligned b)) (Nat.dvd_of_mod_eq_zero ho))

/-! ## What the host passes -/

private theorem whole {i : Nat} (hi : i < 12) (hs : psize i = 8) : (k.ℓ.arg i).field 0 8 = k.ℓ.arg i := by
  have := KLaunch.field_arg h.admits (i := i) (by rw [h.dec]; exact param_get hi)
  rwa [hs] at this
omit h in
theorem given_rows : given k 2621440 4 = k.rows := rfl
theorem given_scales : given k 2359296 8 = Buf.scales.addr k.ℓ := h.call.choose_spec.mix.1
theorem given_bases : given k 2359304 8 = Buf.bases.addr k.ℓ := h.call.choose_spec.mix.2.1
theorem given_newPre : given k 2359312 8 = Buf.newPre.addr k.ℓ := h.call.choose_spec.mix.2.2.1
theorem given_newPost : given k 2359320 8 = Buf.newPost.addr k.ℓ := h.call.choose_spec.mix.2.2.2.1
theorem given_newComb : given k 2359328 8 = Buf.newComb.addr k.ℓ := h.call.choose_spec.mix.2.2.2.2.1
theorem given_iters : 1 ≤ given k 2359352 4 ∧ given k 2359352 4 < 2 ^ 31 := h.call.choose_spec.mix.2.2.2.2.2
theorem given_weight : given k 2621448 8 = Buf.weight.addr k.ℓ := h.call.choose_spec.norm.1
theorem given_first : given k 2621464 8 = Buf.y.addr k.ℓ := h.call.choose_spec.norm.2.1
theorem given_y : given k 2621472 8 = Buf.y.addr k.ℓ := h.call.choose_spec.norm.2.2.1
theorem given_scratch : given k 2883584 8 = Buf.scratch.addr k.ℓ := (h.whole (i := 10) (by decide) rfl).trans h.call.choose_spec.work.1
theorem given_counters : given k 3145728 8 = Buf.counters.addr k.ℓ := (h.whole (i := 11) (by decide) rfl).trans (h.call.choose_spec.work.2.1.trans h.call.choose_spec.work.2.2.symm)
omit h in
/-- The numbers that the arithmetic takes are `input`'s. -/
theorem given_input (r : Nat) : let a := input k.ℓ r
    given k 2359336 4 = a.hcNormEps ∧ given k 2359340 4 = a.preEps ∧ given k 2359344 4 = a.postScale ∧ given k 2359348 4 = a.sinkhornEps ∧ given k 2359352 4 = a.iters ∧ given k 2621456 4 = a.normEps ∧ given k 2621460 4 = a.normScale :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **A map**, at its parameter's generic address. -/
theorem tmap {n : Nat} {m : Tmap} (hm : (n, m) ∈ maps k.rows (Buf.addr k.ℓ)) : (env k t).tmap n = some m := by
  rw [env_tmap]
  have nd : (k.ℓ.maps.map (·.1)).Nodup := by
    rw [(h.call.choose_spec.tensors.map _).nodup_iff]
    exact (show (maps 0 fun _ => 0).map (·.1) = _ from rfl) ▸ (by decide : ((maps 0 fun _ => 0).map (·.1)).Nodup)
  have hm := h.call.choose_spec.tensors.mem_iff.2 hm
  change (n, m) ∈ k.ℓ.maps at hm
  generalize k.ℓ.maps = l at nd hm
  induction l with
  | nil => cases hm
  | cons a l ih =>
    rw [List.map_cons, List.nodup_cons] at nd
    rcases List.mem_cons.1 hm with rfl | hm
    · simp
    · have hne : n ≠ a.1 := fun e => nd.1 (e ▸ List.mem_map_of_mem (f := (·.1)) hm)
      rw [show List.lookup n (a :: l) = List.lookup n l from by obtain ⟨x, y⟩ := a; simp only [List.lookup_cons]; rw [beq_eq_false_iff_ne.2 hne]]
      exact ih nd.2 hm

/-! ## Initial values -/

omit h in
private theorem init_own (l : Front.Loc) : k.prog.init (k.own l) = k.ℓ.init k.g.d l := by
  change ((some k.κ.val).bind (k.S.launches[·]?)).elim .leftover (fun g => g.ℓ.init g.d l) = _
  rw [show (some k.κ.val).bind (k.S.launches[·]?) = some k.g from List.getElem?_eq_getElem k.κ.isLt]; rfl
omit h in
private theorem space_own (l : Front.Loc) : k.prog.space (k.own l) = k.g.d.V.spaceOf l := by
  change ((some k.κ.val).bind (k.S.launches[·]?)).elim .global (fun g => g.d.V.spaceOf l) = _
  rw [show (some k.κ.val).bind (k.S.launches[·]?) = some k.g from List.getElem?_eq_getElem k.κ.isLt]; rfl

/-- **A parameter's byte is its argument's.** -/
theorem init_pl {a : Nat} (hi : a / 2 ^ 18 - 1 < 12) : k.prog.init (pl k a) = .num (given k a 1) := by
  rw [pl, init_own]
  have := KLaunch.init_arg h.admits (by rw [h.dec]; exact names) (i := a / 2 ^ 18 - 1) (by rw [h.dec]; exact param_get hi) (a % 2 ^ 18)
  exact this.trans (by rw [given, Nat.field, pow_one])
omit h in
theorem init_sm (c o : Nat) : k.prog.init (sm k c o) = .leftover := by rw [sm, init_own]; rfl
theorem alloc_init (b : Buf) (o : Nat) : k.prog.init (hp k b o) = (((k.ℓ.allocs[buffers.idxOf b]?).bind (·.init o)).elim .leftover fun x => .num x.val) := by
  obtain ⟨ds, -, -, h3⟩ := h.all
  obtain ⟨A, h1, -⟩ := h.buffer b
  have := (h3.2.1 _ (List.getElem_mem k.κ.isLt)).2.2.2.1 _ A h1
  rw [show (k.S.launches[k.κ.val]).memory = _ from h.mem] at this
  rw [h1, Option.bind_some, this]
  change (match k.S.init (memory k.j (buffers.idxOf b)) o with | some n => Val.num n.val | none => .leftover) = _
  cases k.S.init (memory k.j (buffers.idxOf b)) o <;> rfl
/-- The counters are zero before the first call. -/
theorem init_counters {o : Nat} (ho : o < 4194304) : k.prog.init (hp k .counters o) = .num 0 := by
  obtain ⟨ds, -, h2, -⟩ := h.all
  change (match k.S.init 0 o with | some n => Val.num n.val | none => .leftover) = _
  rw [h2.1 o ho]; rfl

omit h in
private theorem digits {B : Nat} {f : Nat → Nat} (hf : ∀ j < 4, f j < B) : ∀ j < 4, ((List.range 4).map fun j => f j * B ^ j).sum / B ^ j % B = f j := by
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
omit h in
theorem input_bytes {b : Buf} (hb : b ∈ inputs) (n : Nat) : b.bytes n % 4 = 0 := by
  simp only [inputs, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Buf.bytes] <;> omega
/-- **An input's bytes are the host's words**, as `input` reads them. -/
theorem init_input {b : Buf} (hb : b ∈ inputs) {o : Nat} (ho : o < b.bytes k.rows) : k.prog.init (hp k b o) = .num (k.ℓ.word (b.addr k.ℓ + 4 * (o / 4)) / 256 ^ (o % 4) % 256) := by
  have h4 := input_bytes hb k.rows
  obtain ⟨A, hA, h1, h2⟩ := h.buffer b
  have hw : ∀ q < b.bytes k.rows, ∃ x : Fin 256, A.init q = some x := by
    obtain ⟨B, hB, h3, h5, h6⟩ := h.call.choose_spec.written b hb
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hB
    obtain rfl : A = B := by
      by_cases e : i = buffers.idxOf b
      · subst e; exact Option.some.inj (hA.symm.trans hi)
      · have h7 : B.base ≤ A.base := by rw [h1]; exact h3
        have h8 : A.base + A.size ≤ B.base + B.size := by rw [h1, h2]; exact h5
        rcases h.admits.apart i _ B A hi hA e with g | g <;> omega
    intro q hq
    have := h6 q hq
    rw [show b.addr k.ℓ - A.base + q = q by omega] at this
    exact Option.isSome_iff_exists.1 this
  have hf : k.ℓ.allocs.find? (fun A' => decide (A'.base ≤ b.addr k.ℓ + 4 * (o / 4) ∧ b.addr k.ℓ + 4 * (o / 4) + 4 ≤ A'.base + A'.size)) = some A := by
    obtain ⟨B, hB⟩ : ∃ B, k.ℓ.allocs.find? (fun A' => decide (A'.base ≤ b.addr k.ℓ + 4 * (o / 4) ∧ b.addr k.ℓ + 4 * (o / 4) + 4 ≤ A'.base + A'.size)) = some B :=
      Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨A, List.mem_of_getElem? hA, decide_eq_true ⟨by omega, by omega⟩⟩)
    have h3 := List.find?_some hB
    have h3 := of_decide_eq_true h3
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 (List.mem_of_find?_eq_some hB)
    rw [hB]
    by_cases e : i = buffers.idxOf b
    · subst e; exact hi.symm.trans hA
    · rcases h.admits.apart i _ B A hi hA e with g | g <;> omega
  rw [h.alloc_init, hA, Option.bind_some, KLaunch.word, hf, Option.map_some, Option.getD_some]
  rw [digits (f := fun q => ((A.init (b.addr k.ℓ + 4 * (o / 4) - A.base + q)).map Fin.val).getD 0) (fun q hq => ?_) _ (Nat.mod_lt _ (by decide))]
  · rw [show b.addr k.ℓ + 4 * (o / 4) - A.base + o % 4 = o by omega]
    obtain ⟨x, hx⟩ := hw o ho; rw [hx]; rfl
  · obtain ⟨x, hx⟩ := hw (b.addr k.ℓ + 4 * (o / 4) - A.base + q) (by omega); simp only [hx, Option.map_some, Option.getD_some]; exact x.isLt

/-! ## Spaces -/

omit h in
theorem space_hp (b : Buf) (o : Nat) : k.prog.space (hp k b o) = .global := rfl
omit h in
theorem space_sm (c o : Nat) : k.prog.space (sm k c o) = .shared := by rw [sm, space_own]; rfl
omit h in
theorem space_pl (a : Nat) : (k.prog.space (pl k a)).bits = 8 := by rw [pl, space_own]; exact spaceOf_byte_bits ..

/-! ## What a step touches -/

omit h in
private theorem env_multi : (env k t).multi = k.g.multi.zipIdx.map fun ((b, n), j) al a =>
    if a % al = 0 ∧ b ≤ a ∧ a < b + n then some (k.own (.heap (k.ℓ.allocs.length + j) (a - b))) else none := by
  simp only [env, Launches.prog]; split <;> rfl
/-- **Every place that a window names**: the block's shared bytes and cells, the launch's buffers, and its parameters through `.param` alone. -/
theorem named {w : Win} {al v : Nat} {l : Loc} (hl : (env k t).locate w al v = some l) : Touch t (decide (w = .sp .param)) l := by
  have near {al v : Nat} {l0 : Front.Loc} (h1 : (k.g.d.vars k.ℓ.dyn).locate t.1 t.2 .shared al v = some l0) : Touch t (decide (w = .sp .param)) (k.own l0) := by
    rw [h.locSm] at h1
    split at h1
    · cases h1; exact .shared (by omega)
    · cases h1
  have none_ {sp : Space} (h1 : sp ≠ .param) (h2 : sp ≠ .shared) (c u al v : Nat) : (k.g.d.vars k.ℓ.dyn).locate c u sp al v = none := by
    rw [k.g.d.vars_locate _ h2, h.dec]; exact text.program.locate_none nonshared param_space h1 h2 _ _ _ _
  have far {v al : Nat} {l0 : Front.Loc} (h1 : k.ℓ.allocLoc al v = some l0) : Touch t (decide (w = .sp .param)) (k.own l0) := by
    obtain ⟨b, o, ho, -, e⟩ := h.global_inv t (al := al) (v := v) (l := k.own l0) (by rw [h.glob, h1]; rfl)
    rw [e]; exact .buffer ho
  rcases w with _ | sp | _
  · rw [env_locate, Option.map_eq_some_iff] at hl
    obtain ⟨l0, hl, rfl⟩ := hl
    change (match (k.g.d.vars k.ℓ.dyn).locateIn (k.ℓ.clusters) t.1 t.2 .generic al v with | some l => some l | none => k.ℓ.allocLoc al v) = _ at hl
    split at hl
    · rename_i l1 h1
      cases hl
      rw [Vars.locateIn_generic] at h1
      split at h1
      · rename_i h2
        have e : PTX.vol (k.ℓ.clusters).shape = 1 := h.vol
        have w : PTX.ctaSharedWindow = 2 ^ 24 := rfl
        rw [e, w] at h2
        rw [w, show (v - sharedGeneric) / 2 ^ 24 = 0 by omega, h.ctaOf (h.cta t)] at h1
        exact near h1
      · split at h1
        · rw [none_ (by decide) (by decide)] at h1; cases h1
        · rw [none_ (by decide) (by decide)] at h1; cases h1
    · exact far hl
  · by_cases h1 : sp = .shared
    · subst h1; obtain ⟨o, ho, -, -, rfl⟩ := h.shared_inv t (.inl rfl) hl; exact .shared ho
    by_cases h2 : sp = .global
    · subst h2; obtain ⟨b, o, ho, -, rfl⟩ := h.global_inv t hl; exact .buffer ho
    by_cases h3 : sp = .param
    · subst h3; obtain ⟨q, -, b, rfl⟩ := h.param_inv t hl; exact .param rfl
    rw [env_locate, Option.map_eq_some_iff] at hl
    obtain ⟨l0, hl, rfl⟩ := hl
    by_cases h4 : sp = .tmem
    · subst h4
      change (k.g.d.vars k.ℓ.dyn).locateIn (k.ℓ.clusters) t.1 t.2 (.sp .tmem) al v = _ at hl
      simp only [Vars.locateIn] at hl
      split at hl
      · cases hl; exact .word rfl
      · cases hl
    · have : (k.g.d.vars k.ℓ.dyn).locate t.1 t.2 sp al v = some l0 := by cases sp <;> first | contradiction | exact hl
      rw [none_ h3 h1] at this; cases this
  · obtain ⟨o, ho, -, -, rfl⟩ := h.shared_inv t (.inr rfl) hl; exact .shared ho

private theorem placed {i : Instr Nat} (hi : Warp.writesParam i = false) {wr : Bool} {l : Loc} (hp : Warp.Placed (env k t) i wr l) : Touch t (!wr) l := by
  rcases hp with ⟨w, al, v, h1, h2⟩ | ⟨b, rfl⟩ | ⟨m, rfl⟩ | h1 | h1
  · cases h.named t h1 with
    | shared h => exact .shared h
    | buffer h => exact .buffer h
    | word h => exact .word h
    | param h3 =>
      refine .param ?_
      cases wr with
      | false => rfl
      | true => rw [h2 rfl (of_decide_eq_true h3)] at hi; cases hi
  · rw [env_bar]; exact .word rfl
  · rw [env_round, h.clu (h.cta t)]; exact .word rfl
  · rw [h.alloc] at h1; cases h1; exact .word rfl
  · rw [env_wg] at h1; cases h1; exact .word rfl

set_option maxRecDepth 100000 in
omit h in
private theorem no_param : ((List.range (tlen + 2)).all fun p => !Warp.writesParam (line p).2) = true := by decide +kernel

private theorem valid_touches {s z : TState Nat} {r : StepOut Loc} (hv : Valid (env k t) s r z) : Touches t r := by
  have hi : ∀ g i, (env k t).code[s.pc]? = some (g, i) → Warp.writesParam i = false := fun g i hl => by
    have hl' := hl
    rw [h.code, List.getElem?_map, Option.map_eq_some_iff] at hl'
    obtain ⟨q, hq, e⟩ := hl'
    obtain ⟨h1, rfl⟩ := List.getElem?_eq_some_iff.1 hq
    rw [List.length_range] at h1
    rw [List.getElem_range] at e
    have := List.all_eq_true.1 no_param s.pc (List.mem_range.2 (by split at h1 <;> omega))
    rw [e] at this; simpa using this
  obtain ⟨g, i, hl, hu, pre, sync, post, e, hs, h1, h2⟩ := Warp.step_fp (h.pair t) hv (by rw [env_multi, h.multi]; rfl)
  have hi := hi g i hl
  have meet (m n : Nat) (w : Bool) : Touch t w ((env k t).meet m n) := by rw [env_meet]; exact .word ⟨rfl, rfl⟩
  have key : ∀ {sy la b}, Warp.Beside (Warp.Placed (env k t) i) (env k t) s (i.maskAt (env k t) s) sy la (.acc b) → ∀ l ∈ b.fp, Touch t (!b.op.writes) l := by
    intro sy la b hb l hl
    rcases hb with hb | ⟨-, -, hb, -⟩
    · exact h.placed t hi (hb l hl)
    · rw [hb, List.mem_singleton] at hl; subst hl; exact meet _ _ _
  refine ⟨fun us hus b hb l hl => h.placed t hi (hu us hus b hb l hl), fun st hst b hb => ?_⟩
  rw [e] at hst
  rcases List.mem_append.1 hst with hst | hst
  · rcases List.mem_append.1 hst with hst | hst
    · exact key (h1 st hst _ hb)
    · rcases hs with rfl | ⟨x, ord, told, rfl⟩
      · cases hst
      · intro l hl
        cases ord <;> simp [syncEvs, meetEv] at hst <;> rcases hst with rfl | rfl <;> simp at hb <;> subst hb <;> simp at hl <;> subst hl <;> exact meet _ _ _
  · exact key (h2 st hst _ hb)

/-- **What a thread's step touches**, whatever its line and also where it fails: its block's shared bytes, the launch's buffers, its parameters, which it only reads, and its own words. -/
theorem touches {s z : TState Nat} {r : StepOut Loc} (hn : Next (env k t) s r z) : Touches t r := by
  rcases hn with hv | hf
  · exact h.valid_touches t hv
  · cases hf with
    | error => exact ⟨by simp [StepOut.fail], by simp [StepOut.fail]⟩
    | unset _ _ _ does =>
      obtain ⟨h1, h2⟩ := h.valid_touches t does
      refine ⟨h1, fun st hst b hb => ?_⟩
      rcases List.mem_append.1 hst with hst | hst
      · exact h2 st hst b hb
      · rw [List.mem_singleton] at hst; subst hst; simp at hb

/-- **The tensor of parameter `i`**: a well-formed map of its buffer, whose base is named. -/
theorem tensor {i : Nat} {b : Buf} (hb : tiled[i]? = some b) : (env k t).tmap (paramGeneric + (i + 1) * slotSize) = some (tensor k.rows (b.addr k.ℓ) b) ∧ (MegaMhc.tensor k.rows (b.addr k.ℓ) b).Ok ∧
    ((env k t).locate (.sp .global) (MegaMhc.tensor k.rows (b.addr k.ℓ) b).align (b.addr k.ℓ)).isSome := by
  have hm := List.mem_of_getElem? hb
  have hr := h.tokens
  refine ⟨h.tmap t (by rw [maps_eq]; exact List.mem_map.2 ⟨(b, i), List.mem_zipIdx_iff_getElem?.2 hb, rfl⟩), tensor_ok _ _ hm, ?_⟩
  have h16 : (b.addr k.ℓ + 0) % 16 = 0 := by
    have := h.aligned b
    simp only [tiled, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Buf.align] at this <;> omega
  have hs : 0 + 16 ≤ b.bytes k.rows := by
    simp only [tiled, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Buf.bytes] <;> omega
  have := h.global t (b := b) (o := 0) (al := 16) hs (by omega) h16
  rw [show (MegaMhc.tensor k.rows (b.addr k.ℓ) b).align = 16 from rfl, ← Nat.add_zero (b.addr k.ℓ), this]; rfl
/-- **A byte that a box takes of it** is named as its buffer's. -/
theorem box {b : Buf} (hb : b ∈ tiled) {cs : List Int} {sh g u : Nat} {ps : List (Option Nat × Nat)} (hp : (MegaMhc.tensor k.rows (b.addr k.ℓ) b).bytes cs sh = some ps) (hg : (some g, u) ∈ ps) :
    ∃ o, o < b.bytes k.rows ∧ g = b.addr k.ℓ + o ∧ (env k t).locate (.sp .global) 1 g = some (gl k b o) := by
  obtain ⟨o, h1, rfl⟩ := tensor_in hb hp hg
  exact ⟨o, h1, rfl, h.global t (by omega) (by omega) (Nat.mod_one _)⟩
end Setup
end Lachesis.MegaMhc
