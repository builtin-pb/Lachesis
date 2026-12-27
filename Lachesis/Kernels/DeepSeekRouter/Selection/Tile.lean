import Kernels.DeepSeekRouter.Accesses
import Kernels.DeepSeekRouter.Global
import Kernels.AllReduce.Observed

/-! # Only global data stores in the tile loop

A failed store may leave its first stage in the prefix. Even when its
address came from an arbitrary reply, every byte in that stage came
from a heap allocation. -/

namespace Lachesis.Router.Cluster
open Front Exec

variable {g : Gate} {S : Launches} {A B : Launched} {t : S.Thread}
    {s : Sheet} {d : Contribution} {j i stage : Nat} {r : Record}
    {a : Access Location Empty .thread} {l : Location}

private theorem global_location (H : History g S A B) {m n p : Nat} {xs : List (List Location)}
    (loc : (S.prog.env t).elems (.sp .global) m n p = some xs)
    {ls : List Location} (hs : ls ∈ xs) {e : H.E} {op}
    (ev : H.X.ev e = .own t (t,i) stage (.acc ⟨ls,op⟩))
    (hit : H.X.In e l) : H.X.space l = .global := by
  rw [In,fp_own ev,Ev.fp] at hit
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hit
  simp only [Env.elems,Option.bind_eq_bind,Option.bind_eq_some_iff] at loc
  obtain ⟨_,_,loc⟩ := loc
  obtain ⟨u,_,hu⟩ := mapM_mem loc _ hs
  obtain ⟨b,_,hb⟩ := mapM_mem hu _ hv
  rw [History.locate] at hb
  simp only [KLaunch.locate,Vars.locateIn,H.global_none] at hb
  obtain ⟨w,hw,rfl⟩ := Option.map_eq_some_iff.mp hb
  obtain ⟨_,_,_,_,_,rfl⟩ := allocLoc_byte hw
  rw [Launches.byte_heap (List.getElem?_eq_getElem t.1.isLt)]
  exact H.global_space _

theorem access_one {xs : List (Ev Location)}
    (occ : AllReduce.Record.Has ⟨[xs],[]⟩ stage (.acc a)) :
    stage = 0 ∧ .acc a ∈ xs := by
  obtain ⟨u,h⟩ := occ
  cases stage with
  | zero => exact ⟨rfl,List.mem_of_getElem? (i:=u) h⟩
  | succ => simp at h

private theorem not_failed {xs : List (Ev Location)}
    (occ : AllReduce.Record.Has (StepOut.fail ⟨[xs],[]⟩) stage (.acc a)) :
    AllReduce.Record.Has ⟨[xs],[]⟩ stage (.acc a) := by
  obtain ⟨u,h⟩ := occ
  cases stage with
  | zero => exact ⟨u,h⟩
  | succ n =>
    obtain ⟨row,hrow,mem⟩ := Option.bind_eq_some_iff.mp h
    have := List.mem_of_getElem? mem
    cases n <;> simp [StepOut.fail] at hrow
    subst row
    simp at this

theorem tile_memory (H : History g S A B) {e : H.E} (_ht : t.1.val = 1)
    (ev : H.X.ev e = .own t (t,i) stage (.acc a)) (_no : a.op.obj = false)
    (hit : H.X.In e l) (occ : AllReduce.Record.Has r stage (.acc a))
    (h : GlobalOrFail (S.prog.env t) r) (late : 10 < i) :
    stage = 0 ∧ Memory t A.ℓ d s j i a (H.X.space l) := by
  rcases h with empty|rfl|⟨p,m,n,xs,sem,vals,loc,h⟩
  · exact (occ.ne empty).elim
  · have eq := occ.singleton.2;cases eq
  have present : AllReduce.Record.Has (writeVec xs sem m vals) stage (.acc a) := by
    rcases h with rfl|rfl
    · exact occ
    exact not_failed occ
  obtain ⟨zero,hm⟩ := access_one present
  obtain ⟨⟨ls,w⟩,hs,eq⟩ := List.mem_map.mp hm
  cases eq
  rw [global_location H loc (List.of_mem_zip hs).1 ev hit]
  exact ⟨zero,.store _ _ _ _ late⟩

end Lachesis.Router.Cluster
