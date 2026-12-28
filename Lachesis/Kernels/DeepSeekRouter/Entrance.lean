import Kernels.DeepSeekRouter.Accesses
import Kernels.DeepSeekRouter.Cluster.Head
import Kernels.DeepSeekRouter.Words
import Kernels.DeepSeekRouter.Global
import Kernels.AllReduce.Observed

/-! # Everything before the first cluster arrival

For a partial row the inactive threads go directly from clearing and
synchronizing to the cluster barrier. The head contains no shared
loads. In particular the old counter comes from an atomic update. -/

namespace Lachesis.Router.Cluster
open Front Exec

variable {S : Launches} {t : S.Thread} {k : KLaunch} {d : Contribution}
    {i stage j : Nat} {a : Access Location Empty .thread} {r : Record} {u v : Told}

inductive Initial (t : S.Thread) (k : KLaunch) (d : Contribution) :
    Nat → Access Location Empty .thread → Prop where
  | field (i o n v) : Initial t k d i ⟨paramBytes (S:=S) t.1 param o n,.read .weak .ret v⟩
  | zero : Initial t k d 42 ⟨Region.hist.word (rank t) (tid t),.write .weak 0⟩
  | packed (i o v) (active : slot t < 8*rows k) (late : 10 < i) (half : o = 0 ∨ o = 2) (early : i < d.arrived t k) :
      Initial t k d i ⟨arrayBytes (S:=S) k t .packed (4*slot t+o) 2,.read .weak .ret v⟩
  | inc (active : slot t < 8*rows k) (valid : d.high.bits < 256) :
      Initial t k d 78 ⟨Region.hist.word (rank t) d.high.bits,addOne d.prior⟩
  | weight (active : slot t < 8*rows k) :
      Initial t k d (d.afterAtom+2)
        ⟨arrayBytes (S:=S) k t .weight (2*slot t) 2,.write .weak d.low.bits⟩

private def Checked (t : S.Thread) (k : KLaunch) (d : Contribution) (i : Nat) (r : Record) :=
  r.fails = false ∧ ∀ {stage a}, AllReduce.Record.Has r stage (.acc a) → a.op.obj = false →
    stage = 0 ∧ Initial t k d i a

private theorem one {b : Access Location Empty .thread}
    (hit : AllReduce.Record.Has ⟨[[.acc b]],[]⟩ stage (.acc a)) : stage = 0 ∧ a = b := by
  obtain ⟨j,hj⟩ := hit
  cases stage <;> cases j <;> simp_all

private theorem scalar_checked (o n) : Checked t k d i (scalar (S:=S) t o n) := by
  refine ⟨rfl,?_⟩
  intro _ _ hit _
  obtain ⟨rfl,rfl⟩ := one hit
  exact ⟨rfl,.field _ _ _ _⟩

private theorem vector_checked (o n) : Checked t k d i (vector (S:=S) t o n) := by
  refine ⟨rfl,?_⟩
  rintro (_|stage) a ⟨j,hit⟩ _
  · obtain ⟨st,hs,hx⟩ := Option.bind_eq_some_iff.mp hit
    obtain rfl := Option.some.inj hs.symm
    have mem := List.mem_of_getElem? hx
    simp only [List.mem_cons,List.not_mem_nil,or_false,Ev.acc.injEq] at mem
    rcases mem with rfl|rfl <;> exact ⟨rfl,.field _ _ _ _⟩
  cases hit

private theorem args_checked (h : (i,r) ∈ args t) : Checked t k d i r := by
  simp only [args,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩
  all_goals first | exact scalar_checked _ _ | exact vector_checked _ _

private theorem actions_checked (h : (i,r) ∈ d.actions t k) : Checked t k d i r := by
  unfold Contribution.actions at h
  split at h
  case isFalse => cases h
  rename_i live
  rcases List.mem_append.mp h with adds|store
  · rcases List.mem_append.mp adds with h|h
    · simp only [reads,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
      rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      all_goals
        refine ⟨rfl,?_⟩
        intro _ _ hit _
        obtain ⟨rfl,rfl⟩ := one hit
      · exact ⟨rfl,.packed _ 0 _ live (by decide) (.inl rfl) (by rw [Contribution.arrived,ite_eq_left live]; unfold Contribution.afterAtom; split <;> decide)⟩
      · exact ⟨rfl,.packed _ 2 _ live (by decide) (.inr rfl) (by rw [Contribution.arrived,ite_eq_left live]; unfold Contribution.afterAtom; split <;> decide)⟩
    split at h
    · rename_i valid
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp h)
      refine ⟨rfl,?_⟩
      intro _ _ hit _
      obtain ⟨rfl,rfl⟩ := one hit
      exact ⟨rfl,.inc live valid⟩
    cases h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp store)
  refine ⟨rfl,?_⟩
  intro _ _ hit _
  obtain ⟨rfl,rfl⟩ := one hit
  exact ⟨rfl,.weight live⟩

private theorem checked_head (h : (i,r) ∈ headEvents t k u v d) : Checked t k d i r := by
  simp only [headEvents,List.mem_append] at h
  rcases h with ((early|params)|init)|actions
  · simp only [Cluster.early,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at early
    rcases early with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩
    · exact ⟨rfl,fun {_ _} h => by
        obtain ⟨_,hs,hx⟩ := h.mem
        obtain rfl := List.mem_singleton.mp hs; cases List.mem_singleton.mp hx⟩
    · refine ⟨rfl,?_⟩
      intro _ a h no
      obtain ⟨st,hs,hx⟩ := h.mem
      simp [Dispatch.ballot,Dispatch.rendezvous] at hs
      rcases hs with rfl|rfl <;> simp at hx <;> subst a <;> cases no
    · exact scalar_checked _ _
    · exact ⟨rfl,fun {_ _} h => by
        obtain ⟨_,hs,hx⟩ := h.mem
        obtain rfl := List.mem_singleton.mp hs; cases List.mem_singleton.mp hx⟩
  · exact args_checked params
  · simp only [cleared,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at init
    rcases init with ⟨rfl,rfl⟩|⟨_,rfl⟩
    · refine ⟨rfl,?_⟩
      intro _ _ hit _
      obtain ⟨rfl,rfl⟩ := one hit
      exact ⟨rfl,.zero⟩
    refine ⟨rfl,?_⟩
    intro _ a h no
    obtain ⟨st,hs,hx⟩ := h.mem
    simp [Dispatch.barrier,Dispatch.rendezvous,barEvs] at hs
    rcases hs with rfl|rfl|rfl|rfl <;> simp at hx <;> subst a <;> cases no
  exact actions_checked actions

theorem clean_head (h : (i,r) ∈ headEvents t k u v d) : r.fails = false := (checked_head h).1

theorem initial_access (h : (i,r) ∈ headEvents t k u v d) (hit : AllReduce.Record.Has r stage (.acc a))
    (no : a.op.obj = false) : stage = 0 ∧ Initial t k d i a := (checked_head h).2 hit no

end Lachesis.Router.Cluster
