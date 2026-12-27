import Kernels.DeepSeekRouter.Selection.Tile
import Kernels.DeepSeekRouter.Cluster.Positions

/-! # Data accesses in the two scans -/

namespace Lachesis.Router.Cluster
open Front Exec

variable {g : Gate} {S : Launches} {A B : Launched} {t : S.Thread}
    {s : Sheet} {d : Contribution} {j i stage : Nat} {r : Record}
    {a : Access Location Empty .thread} {l : Location}

theorem barrier_only {m pc : Nat} {u : Told} (no : a.op.obj = false)
    (occ : AllReduce.Record.Has (Dispatch.barrier (S:=S) t m pc u) stage (.acc a)) : False := by
  obtain ⟨st,hs,hx⟩ := occ.mem
  simp [Dispatch.barrier,Dispatch.rendezvous,barEvs] at hs
  rcases hs with rfl|rfl|rfl|rfl <;> simp at hx <;> subst a <;> cases no

theorem wait_only {m pc n : Nat} {u : Told} (no : a.op.obj = false)
    (occ : AllReduce.Record.Has (wait (S:=S) t m pc n u) stage (.acc a)) : False := by
  obtain ⟨st,hs,hx⟩ := occ.mem
  simp [wait,Dispatch.rendezvous] at hs
  rcases hs with rfl|rfl|rfl <;> simp at hx <;> subst a <;> cases no

theorem arrive_only {m pc n : Nat} {u : Told} (no : a.op.obj = false)
    (occ : AllReduce.Record.Has (arrive (S:=S) t m pc n u) stage (.acc a)) : False := by
  obtain ⟨st,hs,hx⟩ := occ.mem
  simp [arrive,Dispatch.rendezvous] at hs
  rcases hs with rfl|rfl|rfl <;> simp at hx <;> subst a <;> cases no

theorem ballot_only {m pc x : Nat} {u : Told} (no : a.op.obj = false)
    (occ : AllReduce.Record.Has (Dispatch.ballot (S:=S) t m pc x u) stage (.acc a)) : False := by
  obtain ⟨st,hs,hx⟩ := occ.mem
  simp [Dispatch.ballot,Dispatch.rendezvous] at hs
  rcases hs with rfl|rfl <;> simp at hx <;> subst a <;> cases no

private theorem shot_only {n x : Nat} {w : Shot} (no : a.op.obj = false)
    (occ : AllReduce.Record.Has (w.record t n x) stage (.acc a)) : False := by
  unfold Shot.record exchange at occ
  split at occ
  · exact ballot_only no occ
  obtain ⟨st,hs,hx⟩ := occ.mem
  simp [StepOut.fail,Dispatch.ballot,Dispatch.rendezvous] at hs
  rcases hs with rfl|rfl|rfl <;> simp at hx <;> subst a <;> cases no

theorem in_shared (H : History g S A B) {e : H.E} {reg : Region} {o b : Nat} {op}
    (ev : H.X.ev e = .own t (t,i) stage (.acc ⟨reg.word b o,op⟩))
    (hit : H.X.In e l) : H.X.space l = .shared := by
  rw [In,Region.fp ev] at hit
  exact Region.space H hit

theorem one_access {b : Access Location Empty .thread}
    (occ : AllReduce.Record.Has ⟨[[.acc b]],[]⟩ stage (.acc a)) : stage = 0 ∧ a = b :=
  ⟨occ.singleton.1,Ev.acc.inj occ.singleton.2⟩

private theorem vector_memory (H : History g S A B) {e : H.E} {u : Told} {o : Nat}
    (ev : H.X.ev e = .own t (t,i) stage (.acc a)) (hit : H.X.In e l)
    (occ : AllReduce.Record.Has (readVec (scanVec t o) .weak u) stage (.acc a))
    (ho : o ≤ 4) (late : vectorAt t A.ℓ d < i) :
    stage = 0 ∧ Memory t A.ℓ d s j i a (H.X.space l) := by
  obtain ⟨zero,h⟩ := access_one occ
  obtain ⟨⟨ls,n⟩,hn,eq⟩ := List.mem_map.mp h
  cases eq
  have mem := List.mem_of_getElem? (List.mk_mem_zipIdx_iff_getElem?.mp hn)
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp mem
  have bound := List.mem_range.mp hk
  rw [in_shared H ev hit]
  exact ⟨zero,.vector _ _ _ (by omega) late⟩

theorem sheet_memory (H : History g S A B) {e : H.E} (_ht : t.1.val = 1)
    (ev : H.X.ev e = .own t (t,i) stage (.acc a)) (no : a.op.obj = false)
    (hit : H.X.In e l) (occ : AllReduce.Record.Has r stage (.acc a))
    (h : (i,r) ∈ s.events t A.ℓ d) :
    stage = 0 ∧ Memory t A.ℓ d s j i a (H.X.space l) := by
  simp only [Sheet.events,List.mem_append,published,vectorEvents,List.mem_cons,List.not_mem_nil,
    or_false,Prod.mk.injEq,mem_peers,mem_sweep] at h
  rcases h with ((((h|h)|h)|h)|h)|h
  · rcases h with ⟨_,rfl⟩|⟨_,rfl⟩
    · exact (arrive_only no occ).elim
    exact (wait_only no occ).elim
  · obtain ⟨m,hm,live,rfl,rfl⟩ := h
    obtain ⟨zero,rfl⟩ := one_access occ
    rw [in_shared H ev hit]
    exact ⟨zero,.peer m hm live⟩
  · obtain ⟨_,rfl⟩ := h
    exact (arrive_only no occ).elim
  · obtain ⟨n,_,_,rfl⟩ := h
    exact (shot_only no occ).elim
  · unfold publishedTotal at h
    split at h
    · rename_i last
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp h)
      obtain ⟨zero,rfl⟩ := one_access occ
      rw [in_shared H ev hit]
      exact ⟨zero,.total last⟩
    contradiction
  rcases h with ⟨_,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact (barrier_only no occ).elim
  · exact vector_memory H ev hit occ (by decide) (by omega)
  exact vector_memory H ev hit occ (by decide) (by omega)

end Lachesis.Router.Cluster
