import Kernels.MoeDispatch.Param
import Proofs.Kit.Field

/-! # Parameters and fields of the pointer structures

An offset is checked against the declared byte count. The field may be
selected dynamically, as it is by rank in both pointer tables. -/

namespace Lachesis.Dispatch
open Front Exec

variable {S : Launches} {C : Calls}

def paramBytes (κ : Fin S.launches.length) (p : Var) (o n : Nat) : List (Option Nat × Loc) :=
  (List.range n).map fun i => (some κ.val, .byte p.name none (o + i))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2400000 in
private theorem layout : ∀ d ∈ programs, (d.params.map (·.name)).Nodup ∧
    ∀ p ∈ d.params, ∀ v ∈ d.params, v.name = p.name ∨
      v.base + v.size ≤ p.base ∨ p.base + p.size ≤ v.base := by
  decide +kernel

namespace History
variable (H : History S C)
include H

theorem param_names (κ : Fin S.launches.length) :
    (S.launches[κ].d.params.map (·.name)).Nodup :=
  (layout _ (H.accepts.2.1 _ (List.getElem_mem κ.isLt)).1).1

theorem param_bytes (t : S.Thread) {p : Var} {o n : Nat}
    (hp : p ∈ S.launches[t.1].d.params) (hn : 0 < n)
    (hal : p.align % n = 0) (ho : o % n = 0) (he : o + n ≤ p.size) :
    (S.prog.env t).bytes (.sp .param) n n (p.base + o) =
      some (paramBytes (S := S) t.1 p o n) := by
  obtain ⟨κ, c, u⟩ := t
  obtain ⟨hnames,hd⟩ := layout _ (H.accepts.2.1 _ (List.getElem_mem κ.isLt)).1
  have sep : ∀ v ∈ S.launches[κ].d.params, v ≠ p → Apart v.base v.size p.base p.size := by
    intro v hv ne
    exact (hd p hp v hv).resolve_left (fun eq => ne (List.inj_on_of_nodup_map hnames hv hp eq))
  have h := KDecoded.field_bytes hp sep hn hal ho he
  have b := (S.launches[κ].ℓ.kenv S.launches[κ].d c u).bytes _ _ _ _ h
  have eq : (S.prog.env ⟨κ,c,u⟩).bytes =
      ((S.launches[κ].ℓ.env S.launches[κ].d c u).map (fun l => (some κ.val, l)) none).bytes := by
    simp only [Launches.prog]
    split <;> rfl
  rw [eq, Rename.bytes, b, Option.map_some, List.map_map]
  rfl

theorem param_space (κ : Fin S.launches.length) {p : Var}
    (hp : p ∈ S.launches[κ].d.params) (i : Nat) :
    H.X.space (some κ.val, .byte p.name none i) = .param := by
  have h := Launches.space_byte κ (.byte p.name none i)
  rw [Launches.byte_word κ (l := .byte _ none i) (by intro _ _; simp)] at h
  rw [H.graph.space]
  change S.prog.flat.space (some κ.val, .byte p.name none i) = .param
  rw [h]
  exact Warp.param_space hp i

theorem param_init (κ : Fin S.launches.length) {p : Var} {j : Nat}
    (hp : S.launches[κ].d.params[j]? = some p) (i : Nat) :
    S.prog.init (some κ.val, .byte p.name none i) =
      .num (S.launches[κ].ℓ.arg j / 256 ^ i % 256) := by
  have h := KLaunch.init_arg (H.admits κ) (H.param_names κ) hp i
  simp only [Launches.prog, Option.bind_some, List.getElem?_eq_getElem κ.isLt, Option.elim_some]
  exact h

theorem param_load {e : H.E} {t : S.Thread} {q k o n v s} {j : Nat} {p : Var}
    (hp : S.launches[t.1].d.params[j]? = some p)
    (he : H.X.ev e = .own t q k (.acc ⟨paramBytes (S := S) t.1 p o n, .read s .ret v⟩)) :
    v = .num ((S.launches[t.1].ℓ.arg j).field o n) := by
  have hf : H.X.fp e = paramBytes (S := S) t.1 p o n := by
    rw [fp_own he]
    simp only [Ev.fp, paramBytes, List.map_map]
    exact List.map_congr_left fun _ _ => rfl
  have hr : H.X.Reads e := by simp [Reads, acc?, he, Op.reads]
  have param : ∀ l ∈ paramBytes (S := S) t.1 p o n, H.X.space l = .param := by
    intro l hl
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hl
    exact H.param_space _ (List.mem_of_getElem? hp) _
  have sp : ∀ l ∈ paramBytes (S := S) t.1 p o n, (H.X.space l).bits = 8 := by
    intro l hl
    rw [param l hl]
    rfl
  obtain ⟨x, hx, eq⟩ := rv_of_inits H.ok hr hf (S.launches[t.1].ℓ.arg j / 256^o)
    (fun w l hrf => by
      obtain ⟨hw, _, hin, hl⟩ := H.ok.wf.rf_wf _ _ _ hrf
      rw [In, hf] at hl
      exact H.param_only (param l hl) hw hin)
    (fun i l u w hi hw => by
      unfold paramBytes at hi
      obtain ⟨hm, rfl⟩ := List.getElem?_eq_some_iff.mp hi
      rw [H.graph.initial_value hw, List.getElem_map, List.getElem_range, H.param_init _ hp,
        pow_add, Nat.div_div_eq_div_mul]) sp
  have lt := H.ok.rv_num_lt hr hx
  rw [hf, width_sum sp, pow_mul, show (2:Nat)^8 = 256 by decide, paramBytes,
    List.length_map, List.length_range] at lt
  rw [paramBytes, List.length_map, List.length_range, Nat.mod_eq_of_lt lt] at eq
  rw [eq] at hx
  simpa [rv, acc?, he, Op.rv?, Nat.field] using hx

end History
end Lachesis.Dispatch
#print axioms Lachesis.Dispatch.History.param_load
