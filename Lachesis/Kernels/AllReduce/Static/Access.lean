import Kernels.AllReduce.Static.Record
import Kernels.AllReduce.Bar.Name

/-! # Every access to the warp array is one of those two records -/

namespace Lachesis.AllReduce.History
open Front Exec

variable {S : Launches} {C : Calls} {H : History S C} {t : S.Thread} {e : H.E}
    {i b c : Nat} {o : Option Nat}

private theorem global_not_shared {k n : Nat}
    (h : (S.prog.env t).locate (.sp .global) k n =
      some (o,.byte warpName (some (c,none)) b)) : False := by
  rw [locate] at h
  obtain ⟨l,hl,eq⟩ := Option.map_eq_some_iff.mp h
  obtain rfl := (Prod.mk.inj eq).2
  simp only [KLaunch.locate,Vars.locateIn] at hl
  split at hl
  · rename_i l hv
    cases hl
    obtain ⟨v,_,sp,_,_,_,_,z⟩ := Realizable.Layout.varInfo hv
    rw [sp] at z
    have : some (c,none) = (none : Option (Nat × Option Nat)) := (Loc.byte.inj z).2.1
    contradiction
  · unfold KLaunch.allocLoc at hl
    split at hl
    · obtain ⟨⟨_,_⟩,_,hit⟩ := List.exists_of_findSome?_eq_some hl
      dsimp only at hit
      split at hit <;> cases hit
    · contradiction

private theorem not_poll (Q : H.Prefix t) (hi : i < Q.cut)
    (hit : touches (Q.recd i) (o,.byte warpName (some (c,none)) b))
    (q : Poll.Quiet (Q.recd i)) : False := by
  rcases hit with ⟨st,hs,a,ha,hl⟩ | ⟨us,hs,_⟩
  · obtain ⟨_,_,h⟩ := Q.quiet_locate hi q hs ha hl
    exact global_not_shared h
  · rw [q.1] at hs
    contradiction

private theorem not_barrier {m v}
    (hit : touches (Norm.barrier (S:=S) t m v) (o,.byte warpName (some (c,none)) b)) : False := by
  unfold Norm.barrier barEvs at hit
  split at hit <;> simp [Norm.rendezvous,touches,meet,bar] at hit

variable (P : ∀ t, H.Prefix t) (aligned : ∀ t, (P t).Aligned) (K : PushPlans P) (N : NormPlans P)

include aligned K in
theorem static_at (hl : H.X.In e (o,.byte warpName (some (c,none)) b))
    (ni : ¬H.X.IsInit e) (mem : H.X.IsMemOp e) :
    ∃ (t : S.Thread) (ht : 8 ≤ t.1.val%16), WarpStore N t ht e ∨ WarpFetch N t ht e := by
  obtain ⟨t,i,hi,hit,src⟩ := access_at P aligned hl ni mem
  have off (h : Meet.other ((P t).recd i)) : False := Bool.false_ne_true (Meet.other_cell h hit)
  rcases lt_or_ge (t.1.val%16) 8 with ht|ht
  · exact (not_poll (P t) hi hit
      ((Meet.push (K t ht) (hi.trans_le ((P t).upper (K t ht).walk))).resolve_left off)).elim
  refine ⟨t,ht,?_⟩
  let A := N t ht
  cases Meet.classify A rfl (hi.trans_le ((P t).upper (A.front.join A.back))) with
  | plain h => exact (off h).elim
  | poll h => exact (not_poll (P t) hi hit (A.result.quiet _ _ h)).elim
  | count _ eq | sync _ eq =>
    rw [eq] at hit
    exact (not_barrier hit).elim
  | slide h =>
    obtain ⟨m,eq⟩ := h.cell hit
    simp [meet] at eq
  | store pos lane eq =>
    rcases src with ⟨k,x,he,_⟩|nonempty
    · have h : Record.Has ((P t).recd i) k x := (P t).own (aligned t) he
      rw [eq] at h
      obtain ⟨rfl,rfl⟩ := h.singleton
      rw [pos] at he
      exact .inl ⟨lane,he⟩
    · rw [eq] at nonempty
      exact (nonempty rfl).elim
  | fetch pos lane eq =>
    rcases src with ⟨k,x,he,_⟩|nonempty
    · have h : Record.Has ((P t).recd i) k x := (P t).own (aligned t) he
      rw [eq] at h
      obtain ⟨rfl,rfl⟩ := h.singleton
      rw [pos] at he
      exact .inr ⟨lane,he⟩
    · rw [eq] at nonempty
      exact (nonempty rfl).elim

end Lachesis.AllReduce.History
