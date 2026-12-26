import Kernels.TopkMask.RangeSteps
import Kernels.TopkMask.RangeInit
import Kernels.TopkMask.RangeLimit
import Kernels.TopkMask.RangeParam
import Kernels.TopkMask.RangeStore
import Kernels.TopkMask.NoNaN
import Proofs.Kit.Param

/-! # What the read-only loads return

Before any reasoning about data or control, parameter loads have the
host's argument values. Once store addresses have been established
independently of loaded data, the k and logit loads likewise return
the host's numbers. These arguments work on any executed prefix. -/

namespace Lachesis.TopkMask.History
open Front Exec
variable {S : Launches} (H : History S)

private theorem load_initial {e : H.E} {m v : Nat} {f : Nat → Option Nat × Loc}
    (hr : H.X.Reads e)
    (hf : H.X.fp e = (List.range m).map f)
    (only : ∀ i < m, ∀ w, H.X.Writes w → H.X.In w (f i) → H.X.IsInit w)
    (bytes : ∀ i < m, S.prog.init (f i) = .num (v / 256 ^ i % 256))
    (width : ∀ i < m, (H.X.space (f i)).bits = 8)
    (lim : v < 256 ^ m) : H.X.rv e = .num v := by
  have sp : ∀ l ∈ (List.range m).map f, (H.X.space l).bits = 8 := by
    intro l hl
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hl
    exact width i (List.mem_range.mp hi)
  obtain ⟨x, hx, eq⟩ := rv_of_inits H.ok hr hf v (fun w l hrf => by
    obtain ⟨hw, _, hin, hl⟩ := H.ok.wf.rf_wf _ _ _ hrf
    rw [In, hf] at hl
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hl
    exact only i (List.mem_range.mp hi) w hw hin) (fun i l u w hi hw => by
      obtain ⟨hm, rfl⟩ := List.getElem?_eq_some_iff.mp hi
      have hm' : i < m := by simpa using hm
      rw [H.graph.initial_value hw, List.getElem_map, List.getElem_range, bytes i hm']) sp
  have lt := H.ok.rv_num_lt hr hx
  rw [hf, width_sum sp, pow_mul, show (2:Nat)^8 = 256 by decide, List.length_map,
    List.length_range] at lt
  rw [List.length_map, List.length_range, Nat.mod_eq_of_lt lt, Nat.mod_eq_of_lt lim] at eq
  rwa [eq] at hx

variable {t : S.Thread} {e : H.E} {q : S.Thread × Nat} {k' : Nat} {s : Strength Rd} {v : Val}

theorem param_space {j : Nat} {p : Var} (hp : text.program.params[j]? = some p)
    (κ : Fin S.launches.length) (i : Nat) :
    H.X.space (some κ.val, .byte p.name none i) = .param := by
  have h := Launches.space_byte κ (.byte p.name none i)
  rw [Launches.byte_word κ (l := .byte p.name none i) (by intro _ _; simp)] at h
  rw [H.graph.space]
  change S.prog.flat.space (some κ.val, .byte p.name none i) = .param
  rw [h]
  change S.launches[κ].d.V.spaceOf (.byte p.name none i) = .param
  rw [H.program]
  exact Warp.param_space (List.mem_of_getElem? hp) i

theorem param_load {j : Nat} {p : Var} (hp : text.program.params[j]? = some p)
    (he : H.X.ev e = .own t q k' (.acc ⟨(List.range p.size).map fun i =>
      (some t.1.val, .byte p.name none i), .read s .ret v⟩)) :
    v = .num (S.launches[t.1].ℓ.arg j) := by
  have sp := H.param_space hp t.1
  have ha := (H.accepts.2.1 _ (List.getElem_mem t.1.isLt)).2.1
  have hd : S.launches[t.1.val].d = text.program := H.program t.1
  rw [hd] at ha
  have hv := KLaunch.field_arg ha hp
  simp only [Nat.field, pow_zero, Nat.div_one] at hv
  have lim : S.launches[t.1].ℓ.arg j < 256 ^ p.size :=
    lt_of_eq_of_lt hv.symm (Nat.mod_lt _ (by positivity))
  have hf : H.X.fp e = (List.range p.size).map fun i =>
      (some t.1.val, .byte p.name none i) := by
    rw [fp_own he]
    simp only [Ev.fp, List.map_map]
    exact List.map_congr_left fun _ _ => rfl
  have read : H.X.Reads e := by simp [Reads, acc?, he, Op.reads]
  have hx := H.load_initial read hf (fun i _ _ => H.param_only (sp i))
    (fun i _ => param_init H.accepts hp i) (fun i _ => by rw [sp]; rfl) lim
  simpa [rv, acc?, he, Op.rv?] using hx

private theorem param_position {p : Var} {i : Nat}
    (hr : (H.runs t)[i]? = some (paramRecord t p v)) :
    ownAt H.runs t i 0 0 = some (.acc ⟨(List.range p.size).map (fun b =>
      (some t.1.val, .byte p.name none b)), .read .weak .ret v⟩) := by
  unfold ownAt
  rw [hr]
  rfl

/-- Even in the completed part of a stall, an earlier parameter
instruction cannot have stopped the plan on a wrong value. -/
theorem earlier_param {j i n k : Nat} {p : Var} {x}
    (hp : text.program.params[j]? = some p)
    (hr : (H.runs t)[i]? = some (paramRecord t p v))
    (he : H.X.ev e = .own t (t, n) k x) (lt : i < n) :
    v = .num (S.launches[t.1].ℓ.arg j) := by
  obtain ⟨_, hw⟩ := H.earlier he (.inl lt) (H.param_position hr)
  exact H.param_load hp hw

/-- In a graph containing all issued events no later event is needed. -/
theorem executed_param (he : S.prog.Executes H.runs H.X) {j i : Nat} {p : Var}
    (hp : text.program.params[j]? = some p)
    (hr : (H.runs t)[i]? = some (paramRecord t p v)) :
    v = .num (S.launches[t.1].ℓ.arg j) := by
  obtain ⟨_, hw⟩ := he.own_event (H.param_position hr)
  exact H.param_load hp hw

variable {H}

/-- Private allocation identifiers in this call cannot occur as the
result or state identifiers in any call of the stream. -/
theorem Layout.input_init (h : H.Layout) {j a b : Nat} (ha : a = 1 ∨ a = 2)
    (hw : H.X.Writes e) (hl : H.X.In e (none, .heap (memory j a) b)) : H.X.IsInit e := by
  by_contra hi
  obtain ⟨_, _, _, _, ⟨_, _, he⟩ | ⟨_, _, he⟩⟩ := h.confined e _ hw hi hl (H.heap_global _ _)
  · have m := (Loc.heap.inj (Prod.mk.inj he).2).1
    have := ((memory_eq (by omega) (by decide)).mp m).1
    omega
  · have m := (Loc.heap.inj (Prod.mk.inj he).2).1
    unfold memory at m
    split at m <;> omega

private theorem Layout.input_load (h : H.Layout) {a o x : Nat} (ha : a = 1 ∨ a = 2)
    (he : H.X.ev e = .own t q k' (.acc ⟨(List.range 4).map fun i =>
      (some t.1.val, .heap a (o + i)), .read s .ret v⟩))
    (init : ∀ i < 4, S.prog.init (none, .heap (memory t.1.val a) (o + i)) =
      .num (bits x (8 * i) 8))
    (lim : x < 2 ^ 32) : v = .num x := by
  obtain ⟨_, hc⟩ := H.call t.1
  have hf : H.X.fp e = (List.range 4).map fun i =>
      (none, .heap (memory t.1.val a) (o + i)) := by
    rw [fp_own he]
    simp only [Ev.fp, List.map_map]
    exact List.map_congr_left fun i _ => hc.byte a (o + i)
  have read : H.X.Reads e := by simp [Reads, acc?, he, Op.reads]
  have hx := H.load_initial (v := x) read hf (fun _ _ _ => h.input_init ha)
    (fun i hi => by rw [init i hi, bits, pow_mul]; rfl)
    (fun _ _ => by rw [H.heap_global]; rfl) lim
  simpa [rv, acc?, he, Op.rv?] using hx

theorem Layout.k_load (h : H.Layout) {r : Nat} (hr : r < rows S.launches[t.1].ℓ)
    (he : H.X.ev e = .own t q k' (.acc ⟨(List.range 4).map fun i =>
      (some t.1.val, .heap 1 (4 * r + i)), .read s .ret v⟩)) :
    v = .num (k S.launches[t.1].ℓ r) := by
  obtain ⟨_, hc⟩ := H.call t.1
  exact h.input_load (.inl rfl) he (fun _ hi => hc.init_k H.accepts hr hi)
    (((hc.limits r hr).2.trans hc.width.2.2).trans_lt (by decide))

private theorem k_position {r i : Nat} (hr : (H.runs t)[i]? = some (kRecord t r v)) :
    ownAt H.runs t i 0 0 = some (.acc ⟨(List.range 4).map (fun j =>
      (some t.1.val, .heap 1 (4 * r + j))), .read .weak .ret v⟩) := by
  unfold ownAt
  rw [hr]
  rfl

theorem Layout.earlier_k (h : H.Layout) {r i n : Nat} {x}
    (hr : r < rows S.launches[t.1].ℓ)
    (hi : (H.runs t)[i]? = some (kRecord t r v))
    (he : H.X.ev e = .own t (t, n) k' x) (lt : i < n) :
    v = .num (k S.launches[t.1].ℓ r) := by
  obtain ⟨_, hw⟩ := H.earlier he (.inl lt) (k_position hi)
  exact h.k_load hr hw

theorem Layout.executed_k (h : H.Layout) (he : S.prog.Executes H.runs H.X) {r i : Nat}
    (hr : r < rows S.launches[t.1].ℓ)
    (hi : (H.runs t)[i]? = some (kRecord t r v)) :
    v = .num (k S.launches[t.1].ℓ r) := by
  obtain ⟨_, hw⟩ := he.own_event (k_position hi)
  exact h.k_load hr hw

theorem Layout.logit_load (h : H.Layout) {r x : Nat} (hr : r < rows S.launches[t.1].ℓ)
    (hx : x < vocab S.launches[t.1].ℓ)
    (he : H.X.ev e = .own t q k' (.acc ⟨(List.range 4).map fun i =>
      (some t.1.val, .heap 2 (offset S.launches[t.1].ℓ r x + i)), .read s .ret v⟩)) :
    v = .num (logit S.launches[t.1].ℓ r x) := by
  obtain ⟨_, hc⟩ := H.call t.1
  exact h.input_load (.inr rfl) he (fun _ hi => hc.init_logit H.accepts hr hx hi) (logit_lt _ r x)

end Lachesis.TopkMask.History
#print axioms Lachesis.TopkMask.History.param_load
#print axioms Lachesis.TopkMask.History.Layout.k_load
#print axioms Lachesis.TopkMask.History.Layout.logit_load
