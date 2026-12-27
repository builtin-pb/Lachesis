import Kernels.DeepSeekRouter.Cluster.Prelude
import Kernels.DeepSeekRouter.Cluster.Pair
import Kernels.DeepSeekRouter.Matching
import Kernels.DeepSeekRouter.Slots

/-! # Enter the cluster with the right warp number

Ahead of the first publication we need no assumptions on the packed
values or the tickets. The sole special warp instruction for addresses
is a broadcast by lane zero at PC 4. -/

namespace Lachesis.Router.Cluster
open Front Exec Warp

variable {g : Gate} {S : Launches} {A B : Launched} {H : History g S A B}
  {t : S.Thread} {r : Record}

/-- Conditions through the first cluster barrier. -/
structure Intake (t : S.Thread) (r : Record) : Prop where
  fields : PairSupplied (S := S) t.1 r
  broadcast : ∀ u, r = exchange (S := S) t 0 4 (warp t) 0 u → u.ins 0 = some ⟨4,warp t⟩

theorem entry_offer (t : S.Thread) (u : Told) :
    Meet.First (exchange (S := S) t 0 4 (warp t) 0 u)
      ((S.prog.env t).meet full 0) ⟨4,warp t⟩ u.ins := by
  unfold exchange; split <;> rfl

theorem Intake.later {m x u} (first : Meet.First r ((S.prog.env t).meet full m) x u)
    (other : m ≠ 0) : Intake (S := S) t r := by
  constructor
  · intro _ _ _ _ _ _ _ _ eq; rw [eq] at first; cases first
  intro v eq
  rw [eq] at first
  exact (other (Meet.same_place
    (Ev.meet.inj (Option.some.inj (first.symm.trans (entry_offer t v)))).1).2.2).elim

theorem Intake.gate {a} {x : Offer} {u : Offers} {l}
    (first : Meet.First r l x u) (tail : r.own[2]? = some [.acc a]) :
    Intake (S := S) t r := by
  constructor
  · intro _ _ _ _ _ _ _ _ eq; rw [eq] at first; cases first
  intro v eq
  rw [eq,exchange] at tail
  split at tail <;> cases tail

theorem Intake.prepare (H : History g S A B) (ht : t.1.val = 1) :
    Entry (S := S) t (Intake (S := S) t) := by
  refine ⟨⟨?_,?_,fun _ h => h.fields⟩,?_,fun u h => h.broadcast u rfl,?_⟩
  · intro o n
    refine ⟨?_,?_⟩
    · intro j p a b v w _ _ eq
      simp [argumentRead,pairRead,Dispatch.argumentRead] at eq
    · intro u eq
      unfold exchange at eq
      split at eq <;> cases eq
  · intro o n hn
    refine ⟨pairSupplied (argument H ht) (H.param_names _) (o := o) (n := n),?_⟩
    intro u eq
    unfold exchange at eq
    split at eq <;> cases eq
  · refine ⟨?_,?_⟩
    · intro j p a b v w _ _ eq
      cases eq
    · intro u eq
      have first : Meet.First (Dispatch.ballot (S := S) t 0 4 (warp t) (offers 4 (warp t)))
          ((S.prog.env t).meet full 0) ⟨4,warp t⟩ (offers 4 (warp t)).ins := rfl
      rw [eq] at first
      have same := (Ev.meet.inj (Option.some.inj (first.symm.trans (entry_offer t u)))).2.2
      rw [← same]; rfl
  · exact Intake.gate (l := (S.prog.env t).meet full 1) (x := ⟨40,0⟩)
      (u := (offers 40 0).ins) rfl rfl

/-- The constraints account for every possible reason to stop.
Non-meeting constraints are just the parameter reads. -/
theorem Intake.begins (P : H.Prefix t (Intake (S := S) t)) (m : Nat) : Meet.Begins P m := by
  intro _ r hr seen
  by_contra miss
  apply P.short _ hr
  refine ⟨P.supplied_at hr seen,?_,History.param_pair_load hr seen,?_⟩
  · rintro l o a rfl; exact miss ⟨l,o,a,rfl⟩
  rintro u rfl
  exfalso
  apply miss
  refine ⟨(S.prog.env t).meet full 0,⟨4,warp t⟩,u.ins,?_⟩
  unfold exchange
  split <;> rfl

theorem intake_of_sources {allow : S.Thread → Record → Prop} {P : ∀ t, H.Prefix t (allow t)}
    (found : ∀ u, Meet.Peers (S := S) t u → Meet.Found (P u) 0 4 (warp u))
    {m : Nat} {o : Offer} {ins : Offers} (first : Meet.First r ((S.prog.env t).meet full m) o ins)
    (src : Meet.Sources P t m ins) :
    Intake (S := S) t r := by
  constructor
  · rintro _ _ _ _ _ _ _ _ h
    rw [h] at first; cases first
  intro v eq
  have other : Meet.First r ((S.prog.env t).meet full 0) ⟨4,warp t⟩ v.ins := by
    rw [eq,exchange]
    split <;> rfl
  have e := Ev.meet.inj (Option.some.inj (first.symm.trans other))
  obtain rfl := (Meet.same_place e.1).2.2
  obtain ⟨u,i,x,hu,_,sent,hx⟩ := src 0
  rw [← e.2.2,hx,sent.matches (found u hu),show warp u = warp t from hu.2.2]

end Lachesis.Router.Cluster
