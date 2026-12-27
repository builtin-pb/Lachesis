import Kernels.DeepSeekRouter.Opening
import Kernels.DeepSeekRouter.Selection.Suffix
import Kernels.DeepSeekRouter.Cluster.Positions

/-! # All performed accesses of the cluster

Choose the end of the tile segment once per thread. A prefix stopping
within that segment cannot contain a cursor access. -/

namespace Lachesis.Router.Cluster
open Front Lachesis.Flow Exec

variable {g : Gate} {S : Launches} {A B : Launched} {H : History g S A B}
    {t : S.Thread} {i stage : Nat} {a : Access Location Empty .thread}
    {e : H.E} {l : Location} {P : Start H t}

namespace Survey
variable (V : Survey P)

structure End (V : Survey P) where
  j : Nat
  ge : tileAt t A.ℓ V.d ≤ j
  writes : ∀ i, tileAt t A.ℓ V.d ≤ i → i < P.cut → i < j →
    GlobalOrFail (S.prog.env t) (P.recd i)
  late : j < P.cut → ∃ z : Suffix, z.Good t A.ℓ V.d (Intake (S:=S) t) ∧
    P.toTrack.Path j (endAt t A.ℓ V.d j) (z.events t A.ℓ V.d V.s j) ∧
    P.cut ≤ endAt t A.ℓ V.d j

theorem end_exists : Nonempty V.End := by
  rcases V.loop with early|⟨j,ys,z,ge,_,path,writes,good,w⟩
  · exact ⟨⟨max (tileAt t A.ℓ V.d) P.cut,le_max_left _ _,
      fun i lo hi _ => early i lo (by omega),fun lt => (lt.not_ge (le_max_right _ _)).elim⟩⟩
  refine ⟨⟨j,ge,?_,fun _ => ⟨z,good,w.path,?_⟩⟩⟩
  · intro i lo _ hi
    rcases (path.at_step lo hi).2 with h|h
    · exact .inl h
    exact writes _ h
  exact P.upper ⟨(V.early.append path).append w.path,w.here⟩

noncomputable def finish := V.end_exists.some

theorem still_head : V.d.arrived t A.ℓ+1 < tileAt t A.ℓ V.d := by
  obtain ⟨_,_,_,_,_,_,_⟩ := timeline t A.ℓ V.d
  omega

theorem nondata {i stage : Nat} {a : Access Location Empty .thread}
    (h : AllReduce.Record.Has (P.recd i) stage (.acc a)) (no : a.op.obj = false)
    (ge : V.d.arrived t A.ℓ ≤ i) (le : i ≤ V.d.arrived t A.ℓ + 1) : False := by
  obtain ⟨st,hs,hx⟩ := h.mem
  rcases (show i = V.d.arrived t A.ℓ ∨ i = V.d.arrived t A.ℓ+1 by omega) with rfl|rfl
  · rw [V.record_arrive] at hs
    simp [arrive,Dispatch.rendezvous] at hs
    rcases hs with rfl|rfl|rfl <;> simp at hx <;> subst a <;> cases no
  rw [V.record_wait] at hs
  simp [wait,Dispatch.rendezvous] at hs
  rcases hs with rfl|rfl|rfl <;> simp at hx <;> subst a <;> cases no

end Survey

namespace Watch
variable (D : Watch H)

theorem has (ht : t.1.val = 1)
    (ev : H.X.ev e = .own t (t,i) stage (.acc a)) (no : a.op.obj = false) :
    AllReduce.Record.Has ((D.path t).recd i) stage (.acc a) := by
  obtain ⟨p,hp⟩ := H.own_at ev
  rw [ownAt,(D.path t).agree _ (D.before ht ev no)] at hp
  exact ⟨p,hp⟩

theorem memory (ht : t.1.val = 1)
    (ev : H.X.ev e = .own t (t,i) stage (.acc a)) (no : a.op.obj = false)
    (hit : H.X.In e l) :
    stage = 0 ∧ Memory t A.ℓ (D.view t ht).d (D.view t ht).s
      (D.view t ht).finish.j i a (H.X.space l) := by
  let V := D.view t ht
  have lt := D.before ht ev no
  have occ := D.has ht ev no
  rcases lt_or_ge i (V.d.arrived t A.ℓ) with lo|lo
  · obtain ⟨rfl,used⟩ := D.leading ht ev no lo
    exact ⟨rfl,used.memory ht ev hit⟩
  rcases lt_or_ge i (tileAt t A.ℓ V.d) with hi|hi
  · exact sheet_memory H ht ev no hit occ ((V.front.path.at_step lo hi).2.resolve_left occ.ne)
  have late := V.after10.trans_le lo
  rcases lt_or_ge i V.finish.j with h|h
  · exact tile_memory H ht ev no hit occ (V.finish.writes i hi lt h) late
  obtain ⟨z,good,path,cap⟩ := V.finish.late (h.trans_lt lt)
  exact suffix_memory H ht ev no hit occ
    ((path.at_step h (lt.trans_le cap)).2.resolve_left occ.ne) good late

theorem early (ht : t.1.val = 1) (missing : ¬ D.Published)
    (ev : H.X.ev e = .own t (t,i) stage (.acc a)) (no : a.op.obj = false) :
    i < (D.view t ht).d.arrived t A.ℓ := by
  by_contra! ge
  exact (D.view t ht).nondata (D.has ht ev no) no ge
    (le_of_not_gt (fun later => missing (D.everyone ht ev later)))

end Watch
end Lachesis.Router.Cluster
#print axioms Lachesis.Router.Cluster.Watch.memory
