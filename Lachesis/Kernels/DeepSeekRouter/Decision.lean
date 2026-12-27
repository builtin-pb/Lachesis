import Kernels.DeepSeekRouter.Gathered
import Kernels.DeepSeekRouter.LoadShape
import Kernels.DeepSeekRouter.Memo

/-! # Producer agreement

The only data reply that can end a prefix before the next meeting
is an impossible private index. Following the earlier store and its
reductions rules it out. -/

namespace Lachesis.Router.Producer.Election
open Front Lachesis.Flow Meet

variable {g : Gate} {S : Launches} {A B : Launched} {H : History g S A B}
    {P : Tracks H} {t : S.Thread} {m : Nat} (E : Election P) (F : Frame H)

include F E in
theorem start (ht : t.1.val = 0)
    (past : ∀ u, Peers (S := S) t u → Through (P u) m) : Begins (P t) m := by
  intro eq r hr seen
  by_contra miss
  apply (P t).short _ hr
  refine ⟨(P t).supplied_at hr seen,?_,History.param_pair_load hr seen,?_,?_,?_⟩
  · rintro l o a rfl; exact miss ⟨l,o,a,rfl⟩
  · intro x y more rest h
    exact (miss ⟨_,x,y,by rw [First,h]; rfl⟩).elim
  · rintro n hn v rfl
    obtain ⟨e,ev⟩ := seen (j:=0)
      (z := .acc ⟨localWord (S:=S) t n,.read .weak .ret v⟩) trivial (by rw [ownAt,hr]; rfl)
    have lt : (P t).cut < (E.laneTrace t ht).length := by
      apply ((P t).upper (E.path t ht)).lt_of_ne
      intro last
      apply (at_cut (P := P t) hr).1
      rw [last,Exited,(E.path t ht).here.pc,List.getElem?_eq_none (by omega)]
    obtain ⟨x,hx⟩ := (P t).read_at hr
    rcases ((E.path t ht).path.at_step (Nat.zero_le _) lt).2 with quiet|hit
    · rw [hx] at quiet; cases quiet
    obtain ⟨zero,_,pos,_⟩ :=
      ((E.laneTrace t ht).classified H ht hit).restore_only hx
    have earlier := ((E.laneTrace t ht).before_read zero hn).2.trans_eq pos.symm
    have bound := E.saved_lt F ht zero hn (by rw [eq]; exact past) ev earlier.le le_rfl
    exact ⟨_,bound,E.restore ht zero hn ev earlier le_rfl bound⟩
  · intro l x y more rest h
    exact (miss ⟨l,x,y,by rw [First,h]; rfl⟩).elim

include F E in
theorem clear (ht : t.1.val = 0) : (P t).Clear := by
  have all : ∀ u, Peers (S := S) t u → Through (P u) (rounds t) := by
    apply Meet.chain (site := site g) F
    · intro u hu m hm
      exact E.plan (hu.1.trans ht) (by rwa [width hu])
    · intro m _ old u hu
      exact E.start F (hu.1.trans ht) (fun _ v => old _ (hu.trans v))
    · intro m _ _ u hu
      exact E.sufficient (hu.1.trans ht) m
  refine Meet.clear (E.path t ht) (all _ (.refl _)) ?_
  intro a ha
  by_cases beyond : rounds t = a
  · subst a; exact E.start F ht all
  intro eq r hr seen
  have le := monotone (P := P t)
    (fun x _ h => ((E.path t ht).path.at_step (Nat.zero_le _) h).1)
    ((P t).upper (E.path t ht))
  rw [eq,(E.path t ht).here.mt] at le
  exact (beyond (ha.antisymm le)).elim

end Lachesis.Router.Producer.Election
#print axioms Lachesis.Router.Producer.Election.clear
