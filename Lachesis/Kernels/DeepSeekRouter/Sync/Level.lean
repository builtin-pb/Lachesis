import Kernels.DeepSeekRouter.Sync.Agenda

/-! # A common order of pending waits

Leave room for the elected-counter meeting even in warps skipping
that site. The last three meetings then agree in level across CTAs.
A slot's warp wait has even rank, its subsequent wait odd rank. -/

namespace Lachesis.Router.Meet
open Front Cluster

variable {S : Launches} {t u : S.Thread} {m n d : Nat}

def level (t : S.Thread) (m : Nat) : Nat :=
  if t.1.val = 0 ∨ m < counterMeet t then m else m - counterMeet t + 12

theorem level_strict (t : S.Thread) : StrictMono (level t) := by
  have le : counterMeet t ≤ 12 := by unfold counterMeet; split <;> decide
  intro i j lt
  unfold level
  split_ifs <;> omega

theorem level_peer (peer : Peers (S:=S) t u) :
    limit u = limit t ∧ level u m = level t m := by
  unfold limit level
  rw [peer.1,Producer.Election.width peer,same_counter peer]
  exact ⟨rfl,rfl⟩

theorem level_bar (grid : u.1.val = t.1.val) (gate : tailAt t m = .cta) :
    ∃ n < limit u, tailAt u n = .cta ∧ level u n = level t m ∧
      barriers (tailAt u) n = barriers (tailAt t) m := by
  by_cases prod : t.1.val = 0
  · rw [tailAt,ite_eq_left prod,Producer.action] at gate
    split at gate
    · subst m
      refine ⟨6,?_,?_,?_,?_⟩
      · rw [limit,ite_eq_left (grid.trans prod),Producer.rounds]; split <;> decide
      · rw [tailAt,ite_eq_left (grid.trans prod)]; rfl
      · simp [level,grid,prod]
      · simp [tailAt,grid,prod]
    contradiction
  have ne : u.1.val ≠ 0 := fun h => prod (grid.symm.trans h)
  rw [tailAt,ite_eq_right prod] at gate
  rw [limit,ite_eq_right ne,tailAt,ite_eq_right ne,tailAt,ite_eq_right prod]
  have ht := counter_ge t
  have hu := counter_ge u
  have choose (n : Nat) (h : n < counterMeet u + 3)
      (hn : action u n = .cta) (same : level u n = level t m)
      (index : (if n = 1 then 0 else if n = 10 then 1 else if n = counterMeet u then 2 else 3) =
        (if m = 1 then 0 else if m = 10 then 1 else if m = counterMeet t then 2 else 3)) :
      ∃ n < counterMeet u + 3, action u n = .cta ∧ level u n = level t m ∧
        barriers (action u) n = barriers (action t) m :=
    ⟨n,h,hn,same,(barrier_number u hn).trans (index.trans (barrier_number t gate).symm)⟩
  have choices := (action_cta t m).mp gate
  apply choose (if m < 11 then m else counterMeet u + (m - counterMeet t))
  · split <;> omega
  · rw [action_cta]; split <;> omega
  · unfold level; split_ifs <;> omega
  · split_ifs <;> omega

theorem level_arrive (grid : u.1.val = t.1.val) (gate : tailAt t m = .wait d) :
    t.1.val ≠ 0 ∧ ∃ n < limit u, tailAt u n = .arrive d ∧ level u n < level t m := by
  have ht := counter_ge t
  have hu := counter_ge u
  by_cases prod : t.1.val = 0
  · rw [tailAt,ite_eq_left prod,Producer.action] at gate
    split at gate <;> contradiction
  have ne : u.1.val ≠ 0 := fun h => prod (grid.symm.trans h)
  rw [tailAt,ite_eq_right prod,action] at gate
  rw [limit,ite_eq_right ne,tailAt,ite_eq_right ne]
  refine ⟨prod,?_⟩
  split_ifs at gate <;> cases gate
  · exact ⟨2,by omega,rfl,by unfold level; split_ifs <;> omega⟩
  · exact ⟨4,by omega,rfl,by unfold level; split_ifs <;> omega⟩

end Lachesis.Router.Meet
