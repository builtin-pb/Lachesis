import Kernels.FA4SplitContext.SoftLink

/-! # Acknowledgements prevent either barrier from advancing alone

A later softmax arrival requires the preceding mbarrier wait. One
return from the corresponding correction warp supplies the named
wait. Conversely, a later correction release requires that warp's
named wait, hence a softmax arrival in the new phase. That arrival
was already behind the preceding mbarrier wait.
-/

namespace Lachesis.FA4SplitContext.Soft.Link
open Front Exec Ring2

variable {c : Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {x u m d : Nat} {g : Fin 4} {e w : H.E}

theorem bell_slots (H : History c S p f a) (x u m : Nat) :
    ((plan H x u).mode none m).slots = 128 := by
  simp [plan,Mode.slots]

theorem Order.reuse (A : Order H x u) {key : Word}
    (arr : (plan H x u).arr key (m+1) d e) (past : (plan H x u).Earlier H.X e) :
    ∃ q, (plan H x u).wait key (m+1) q ∧ H.X.Before q e := by
  cases key with
  | some g =>
    rcases lt_or_ge d 32 with small|corr
    · obtain ⟨q,resume,before⟩ := A.soft arr small
      have seats : g.val*32 < ((plan H x u).mode none m).slots := by
        rw [bell_slots]
        omega
      obtain ⟨r,sent,prev,_⟩ := past none _ _ resume before m (Nat.lt_succ_self _) _ seats
      obtain ⟨g',same,b,wait,edge⟩ := A.sent sent
      obtain rfl : g' = g := Fin.ext (by omega)
      exact ⟨b,wait,edge.trans (prev.trans before)⟩
    exact A.corr arr corr
  | none =>
    obtain ⟨g,_,q,wait,before⟩ := A.sent arr
    obtain ⟨r,sent,prev,_⟩ := past (some g) (m+2) q wait before
      (m+1) (Nat.lt_succ_self _) 0 (by change 0 < 64; decide)
    obtain ⟨b,resume,edge⟩ := A.soft sent (by decide)
    exact ⟨b,resume,edge.trans (prev.trans before)⟩

theorem Order.unique (A : Order H x u) {key : Word}
    (a : (plan H x u).arr key m d e) (b : (plan H x u).arr key m d w) : e=w := by
  cases key with
  | some g =>
    obtain ⟨t,i,v,mem,subt,seatT,no,stage⟩ := a
    obtain ⟨s,j,z,mem',subs,seatS,no',stage'⟩ := b
    have same : t=s := by
      have h : t.2.2.val/32%4 = s.2.2.val/32%4 :=
        congrArg Fin.val (subt.trans subs.symm)
      unfold seat at seatT seatS
      have := A.half
      rcases mem with ⟨ht,hx,hg⟩ | ⟨ht,hx,hg⟩ <;>
        rcases mem' with ⟨hs,hy,hk⟩ | ⟨hs,hy,hk⟩ <;>
        exact Combine.same_thread (ht.trans hs.symm) (hx.trans hy.symm)
          (by split_ifs at seatT seatS <;> omega)
    subst s
    exact stage.unique stage' (indexed_bar _) (indexed_bar _) (no.trans no'.symm)
  | none =>
    obtain ⟨t,i,v,⟨ht,hx,hg⟩,seatT,no,stage⟩ := a
    obtain ⟨s,j,z,⟨hs,hy,hk⟩,seatS,no',stage'⟩ := b
    obtain rfl := Combine.same_thread (t:=t) (u:=s) (ht.trans hs.symm) (hx.trans hy.symm)
      (by omega)
    exact stage.unique stage' (indexed_update _) (indexed_update _) (no.trans no'.symm)

theorem same_number {key : Word} {n b : Nat}
    (a : (plan H x u).arr key m d e) (a' : (plan H x u).arr key n b e) :
    m=n ∧ d=b := by
  cases key with
  | some g =>
    obtain ⟨_,_,_,_,_,rfl,rfl,p⟩ := a
    obtain ⟨_,_,_,_,_,rfl,rfl,q⟩ := a'
    cases p.event.symm.trans q.event
    exact ⟨rfl,rfl⟩
  | none =>
    obtain ⟨_,_,_,_,rfl,rfl,p⟩ := a
    obtain ⟨_,_,_,_,rfl,rfl,q⟩ := a'
    cases p.event.symm.trans q.event
    exact ⟨rfl,rfl⟩

end Lachesis.FA4SplitContext.Soft.Link

#print axioms Lachesis.FA4SplitContext.Soft.Link.Order.reuse
