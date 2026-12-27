import Kernels.DeepSeekRouter.Entrance
import Kernels.DeepSeekRouter.Watch

/-! # Actual storage of the cluster head -/

namespace Lachesis.Router.Cluster
open Front Exec

variable {g : Gate} {S : Launches} {A B : Launched} {H : History g S A B}
    {t : S.Thread} {i stage j : Nat} {a : Access Location Empty .thread}
    {e : H.E} {l : Location} {d : Contribution} {s : Sheet}

theorem Initial.memory (h : Initial t A.ℓ d i a) (ht : t.1.val = 1)
    (ev : H.X.ev e = .own t (t,i) 0 (.acc a)) (hit : H.X.In e l) :
    Memory t A.ℓ d s j i a (H.X.space l) := by
  cases h with
  | field =>
    rw [In,fp_own ev,Ev.fp] at hit
    obtain ⟨_,hm,rfl⟩ := List.mem_map.mp hit
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hm
    rw [Launches.byte_own (by intros; simp),H.param_space t.1 (List.mem_of_getElem? (argument H ht))]
    exact .param _ _ _
  | packed _ o _ active late half early =>
    have bound : 4*slot t + o + 2 ≤ Arr.packed.bytes g A.ℓ := by
      simp only [Arr.bytes,Arr.width,Arr.length]; omega
    rw [In,H.array_fp bound ev] at hit
    obtain ⟨_,_,rfl⟩ := mem_span.mp hit
    rw [H.global_space]
    exact .packed _ _ _ active late half early
  | zero =>
    rw [In,Region.fp ev] at hit
    rw [Region.space H hit]
    exact .zero
  | inc active valid =>
    rw [In,Region.fp ev] at hit
    rw [Region.space H hit]
    exact .inc active valid
  | weight active =>
    have bound : 2*slot t + 2 ≤ Arr.weight.bytes g A.ℓ := by
      simp only [Arr.bytes,Arr.width,Arr.length]; omega
    rw [In,H.array_fp bound ev] at hit
    obtain ⟨_,_,rfl⟩ := mem_span.mp hit
    rw [H.global_space]
    exact .store _ _ _ _ (by unfold Contribution.afterAtom; split <;> decide)

namespace Watch
variable (D : Watch H)
include D

theorem before (ht : t.1.val = 1)
    (ev : H.X.ev e = .own t (t,i) stage (.acc a)) (no : a.op.obj = false) :
    i < (D.path t).cut :=
  (D.path t).before (D.clear t ht) D.frame ev (by intros; simp) (by
    intro l sem v eq
    cases Ev.acc.inj eq
    cases no)

theorem leading (ht : t.1.val = 1)
    (ev : H.X.ev e = .own t (t,i) stage (.acc a)) (no : a.op.obj = false)
    (lo : i < (D.view t ht).d.arrived t A.ℓ) :
    stage = 0 ∧ Initial t A.ℓ (D.view t ht).d i a := by
  have le := D.before ht ev no
  obtain ⟨p,hp⟩ := H.own_at ev
  rw [ownAt,(D.path t).agree _ le] at hp
  have hit : AllReduce.Record.Has ((D.path t).recd i) stage (.acc a) := ⟨p,hp⟩
  exact initial_access (((D.view t ht).path.path.at_step (Nat.zero_le _) lo).2.resolve_left hit.ne) hit no

theorem heap_past (ht : t.1.val = 1)
    (ev : H.X.ev e = .own t (t,i) stage (.acc a)) (no : a.op.obj = false)
    (hit : H.X.In e l) (space : H.X.space l = .global) : H.PastGrid t e := by
  refine D.past ht ev ?_
  by_contra! le
  obtain ⟨rfl,head⟩ := D.leading ht ev no (le.trans_lt (D.view t ht).after10)
  have mem := head.memory (j:=0) (s:=(D.view t ht).s) ht ev hit
  rw [space] at mem
  cases mem <;> omega

end Watch
end Lachesis.Router.Cluster
