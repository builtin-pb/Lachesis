import Kernels.AllReduce.Param
import Kernels.AllReduce.Host
import Proofs.Kit.Field

/-! # The fields of the by-value parameter

A read of a field sees the host's number for it. In particular the row-dependent offset into the array of pointers is handled by the same argument as a literal offset. -/

namespace Lachesis.AllReduce
open Front Exec

variable {S : Launches} {C : Calls}

def argument (g : Launched) : Var := g.d.params.getD 0 default

def paramBytes (κ : Fin S.launches.length) (o n : Nat) : List (Option Nat × Loc) :=
  (List.range n).map fun i => (some κ.val, .byte (argument S.launches[κ]).name none (o + i))

namespace History
variable (H : History S C)
include H

theorem param (κ : Fin S.launches.length) : let g := S.launches[κ]
    g.d.params = [argument g] ∧ (argument g).size = 648 ∧ (argument g).align = 8 ∧
      (argument g).base = 262144 := by
  dsimp only [argument]
  have hd : S.launches[κ].d ∈ [text.program, normText.program] := (H.accepts.2.1 _ (List.getElem_mem κ.isLt)).1
  rcases List.mem_cons.mp hd with h|h
  · rw [h]; exact ⟨rfl,rfl,rfl,rfl⟩
  · rw [List.mem_singleton.mp h]; exact ⟨rfl,rfl,rfl,rfl⟩

theorem param_bytes (t : S.Thread) {o n : Nat} (hn : n = 4 ∨ n = 8)
    (ho : o % n = 0) (he : o + n ≤ 648) :
    (S.prog.env t).bytes (.sp .param) n n (262144 + o) = some (paramBytes (S := S) t.1 o n) := by
  obtain ⟨κ, c, u⟩ := t
  obtain ⟨h,sz,al,base⟩ := H.param κ
  have hp := KDecoded.field_bytes (d := S.launches[κ].d) (q := argument S.launches[κ])
    (by rw [h]; simp) (by rw [h]; simp)
    (by omega : 0 < n) (by rw [al]; rcases hn with rfl|rfl <;> rfl) ho (by rw [sz]; exact he)
  rw [base] at hp
  have p := (S.launches[κ].ℓ.kenv S.launches[κ].d c u).bytes _ _ _ _ hp
  have eq : (S.prog.env ⟨κ,c,u⟩).bytes =
      ((S.launches[κ].ℓ.env S.launches[κ].d c u).map (fun l => (some κ.val, l)) none).bytes := by
    simp only [Launches.prog]
    split <;> rfl
  rw [eq, Rename.bytes, p, Option.map_some, List.map_map]
  rfl

theorem param_space (κ : Fin S.launches.length) (i : Nat) :
    H.X.space (some κ.val, .byte (argument S.launches[κ]).name none i) = .param := by
  have h := Launches.space_byte κ (.byte (argument S.launches[κ]).name none i)
  rw [Launches.byte_word κ (l := .byte _ none i) (by intro _ _; simp)] at h
  rw [H.graph.space]
  change S.prog.flat.space (some κ.val, .byte (argument S.launches[κ]).name none i) = .param
  rw [h]
  exact Warp.param_space (by rw [(H.param κ).1]; simp) i

theorem param_init (κ : Fin S.launches.length) (i : Nat) :
    S.prog.init (some κ.val, .byte (argument S.launches[κ]).name none i) =
      .num (S.launches[κ].ℓ.arg 0 / 256 ^ i % 256) := by
  have h := KLaunch.init_arg (H.admits κ) (by rw [(H.param κ).1]; simp)
    (q := argument S.launches[κ]) (i := 0) (by rw [(H.param κ).1]; rfl) i
  simp only [Launches.prog, Option.bind_some, List.getElem?_eq_getElem κ.isLt, Option.elim_some]
  exact h

theorem param_load {e : H.E} {t : S.Thread} {q k o n v s}
    (he : H.X.ev e = .own t q k (.acc ⟨paramBytes (S := S) t.1 o n, .read s .ret v⟩)) :
    v = .num ((S.launches[t.1].ℓ.arg 0).field o n) := by
  have hf : H.X.fp e = paramBytes (S := S) t.1 o n := by
    rw [fp_own he]
    simp only [Ev.fp, paramBytes, List.map_map]
    exact List.map_congr_left fun _ _ => rfl
  have hr : H.X.Reads e := by simp [Reads, acc?, he, Op.reads]
  have param : ∀ l ∈ paramBytes (S := S) t.1 o n, H.X.space l = .param := by
    intro l hl
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hl
    exact H.param_space _ _
  have sp : ∀ l ∈ paramBytes (S := S) t.1 o n, (H.X.space l).bits = 8 := by
    intro l hl
    rw [param l hl]
    rfl
  obtain ⟨x, hx, eq⟩ := rv_of_inits H.ok hr hf (S.launches[t.1].ℓ.arg 0 / 256^o)
    (fun w l hrf => by
      obtain ⟨hw, _, hin, hl⟩ := H.ok.wf.rf_wf _ _ _ hrf
      rw [In, hf] at hl
      exact H.param_only (param l hl) hw hin)
    (fun i l u w hi hw => by
      unfold paramBytes at hi
      obtain ⟨hm, rfl⟩ := List.getElem?_eq_some_iff.mp hi
      rw [H.graph.initial_value hw, List.getElem_map, List.getElem_range, H.param_init,
        pow_add, Nat.div_div_eq_div_mul]) sp
  have lt := H.ok.rv_num_lt hr hx
  rw [hf, width_sum sp, pow_mul, show (2:Nat)^8 = 256 by decide, paramBytes,
    List.length_map, List.length_range] at lt
  rw [paramBytes, List.length_map, List.length_range, Nat.mod_eq_of_lt lt] at eq
  rw [eq] at hx
  simpa [rv, acc?, he, Op.rv?, Nat.field] using hx

end History
end Lachesis.AllReduce
#print axioms Lachesis.AllReduce.History.param_load
