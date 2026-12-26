import Kernels.TopkMask.Spec
import Kernels.TopkMask.RangeBase

namespace Lachesis.TopkMask
open Front

variable {S : Launches} {κ : Fin S.launches.length}

/-! # The parameter addresses and nine launch arguments -/

/-- The four arguments not already named by `vocab`, `rows` and
the k, input and output pointers. -/
theorem Call.param_values {state j : Nat} {g : Launched} (h : Call state j g) :
    g.ℓ.arg 3 = 0 ∧ g.ℓ.arg 6 = state ∧ g.ℓ.arg 7 = chunk g.ℓ ∧ g.ℓ.arg 8 = 3 := by
  unfold KLaunch.arg
  rw [h.params]
  exact ⟨rfl, rfl, rfl, rfl⟩

private theorem param_names : (text.program.params.map (·.name)).Nodup := by decide +kernel

private theorem param_places {v : Var} (hv : v ∈ text.program.params) :
    text.program.bytes v.size v.size v.base =
      some ((List.range v.size).map fun b => .byte v.name none b) := by
  have hp : text.program.params.all (fun q => decide
      (text.program.bytes q.size q.size q.base =
        some ((List.range q.size).map fun b => .byte q.name none b))) := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp hp _ hv)

theorem param_bytes (hd : S.launches[κ].d = text.program) (t : Fin S.launches[κ].ℓ.nctas × Fin S.launches[κ].ℓ.nthreads) {i : Nat} {v : Var}
    (hv : text.program.params[i]? = some v) :
    (S.prog.env ⟨κ, t⟩).bytes (.sp .param) v.size v.size v.base =
      some ((List.range v.size).map fun b => (some κ.val, .byte v.name none b)) := by
  have loc : (S.prog.env ⟨κ, t⟩).locate =
      ((S.launches[κ].ℓ.env S.launches[κ].d t.1 t.2).map (fun l => (some κ.val, l)) none).locate :=
    funext fun w => funext fun al => funext fun n => launch_locate t w al n
  have eq : (S.prog.env ⟨κ, t⟩).bytes =
      ((S.launches[κ].ℓ.env S.launches[κ].d t.1 t.2).map (fun l => (some κ.val, l)) none).bytes := by
    unfold Env.bytes; rw [loc]
  have p := (S.launches[κ].ℓ.kenv text.program t.1 t.2).bytes _ _ _ _ (param_places (List.mem_of_getElem? hv))
  rw [eq, Rename.bytes, hd, p, Option.map_some, List.map_map]
  rfl

theorem param_init (ha : S.Admits [text.program]) {i : Nat} {v : Var}
    (hv : text.program.params[i]? = some v) (b : Nat) :
    S.prog.init (some κ.val, .byte v.name none b) = .num (S.launches[κ].ℓ.arg i / 256 ^ b % 256) := by
  obtain ⟨he, hl, _⟩ := ha.2.1 _ (List.getElem_mem κ.isLt)
  have hd := List.mem_singleton.mp he
  rw [hd] at hl
  simp only [Launches.prog, Option.bind_some, List.getElem?_eq_getElem κ.isLt,
    Option.elim_some, hd, KLaunch.init_arg hl param_names hv]
  rfl

end Lachesis.TopkMask
#print axioms Lachesis.TopkMask.param_bytes
