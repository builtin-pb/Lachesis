import Kernels.FA4SplitContext.SoftReturn
import Proofs.Kit.Cut

/-! # Interpretation of the coupled protocol as two kinds of PTX objects -/

namespace Lachesis.FA4SplitContext.Soft.Link
open Front Exec Ring2
variable {c : Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {x u m d : Nat} {g : Fin 4} {e : H.E}

theorem bounded {l} (h : (plan H x u).arr l m d e) :
    d < ((plan H x u).mode l m).slots := by
  cases l with
  | some g =>
    obtain ⟨t,_,_,_,_,rfl,_⟩ := h
    change seat t < 64
    unfold seat
    split <;> omega
  | none =>
    obtain ⟨t,_,_,_,rfl,_⟩ := h
    rw [bell_slots]
    exact Nat.mod_lt _ (by decide : 0 < 128)

theorem ring_update (h : d < 128) :
    (Mode.ring (List.replicate 128 0) []).upd d = .mb 1 0 := by
  simp only [Mode.upd,List.length_replicate,if_pos h,List.getD_eq_getElem?_getD,
    List.getElem?_replicate,Option.getD_some]
  rfl

theorem Order.rules (A : Order H x u)
    (words : ∀ l, (plan H x u).Active l → ∃ z, (plan H x u).Word H.X l z) :
    (plan H x u).Rules H.X where
  finite := H.graph.finite_noninitial
  valid l _ := by
    cases l
    · change (Mode.ring (List.replicate 128 0) []).Valid
      simp [Mode.Valid]
    change 0 < 64; decide
  next l _ := by cases l <;> rfl
  word := words
  bounds h := bounded h
  unique h b := A.unique h b
  seat h b := same_number h b
  update {l m d e} h := by
    cases l with
    | some g =>
      obtain ⟨_,_,v,_,_,_,_,s⟩ := h
      exact ⟨.thread,.release,.cta,none,v,by rw [acc?,s.event]; rfl,trivial⟩
    | none =>
      have lt := bounded (l:=none) (H:=H) (x:=x) (u:=u) h
      rw [bell_slots] at lt
      obtain ⟨_,_,v,_,_,_,s⟩ := h
      change Update _ _ ((Mode.ring (List.replicate 128 0) []).upd d)
      rw [ring_update lt]
      exact ⟨.thread,.release,.cta,some .ret,v,by rw [acc?,s.event]; rfl,trivial⟩
  test {l n e} h := by
    cases l with
    | none =>
      obtain ⟨t,i,v,_,_,s⟩ := h
      exact .inl ⟨rfl,t,(t,i),1,bell x u,.acquire,.cta,v,s.event⟩
    | some g =>
      obtain ⟨t,i,a,v,w,ht,subT,rfl,h,b⟩ := h
      refine .inr ⟨rfl,_,seat t,a,rfl,⟨t,i,v,.inr ht,subT,rfl,rfl,h⟩,?_,?_⟩
      · exact H.ok.base_cause (CausalPo.ordinary (H.po h.event b.event (.inr ⟨rfl,by decide⟩))
          (by rw [tcgen05,h.event]; rfl) (by rw [tcgen05,b.event]; rfl)).base
          (by rw [proxy,h.event]; rfl) (by rw [proxy,b.event]; rfl)
          (by rw [address,h.event,address,b.event]; rfl)
      exact ⟨t,(t,i),3,[row x u g],.acquire,.cta,w,by rw [b.event,rv,acc?,h.event]; rfl⟩
  reuse h p := A.reuse h p
  floor {l _ _} h b := by
    cases l
    · exact A.floor h
    contradiction

end Lachesis.FA4SplitContext.Soft.Link

#print axioms Lachesis.FA4SplitContext.Soft.Link.Order.rules
