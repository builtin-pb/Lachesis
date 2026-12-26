import Kernels.TopkMask.RangeAux

/-! # From words cleared by each group to the next launch

The counters and the three bins per lane are supplied by their
respective protocols. Every write to the auxiliary word is zero.
Untouched words are handled by Layout.ready. -/

namespace Lachesis.TopkMask.History
open Front Exec
set_option Elab.async false
variable {S : Launches} {H : History S} {κ : Fin S.launches.length}

private theorem aux_last {p : Nat}
    (lo : 3072 ≤ p%3104) (ne : p%3104 ≠ 3080)
    (touched : ∃ t : S.Thread, t.1 = κ ∧ ∃ e, H.Word e t 0 p) :
    ∃ t : S.Thread, t.1 = κ ∧ ∃ z, H.Word z t 0 p ∧ H.X.wv z = .num 0 ∧
      ∀ (u : S.Thread) w, u.1 = κ → H.Word w u 0 p → w = z ∨ H.X.co w z := by
  let A := {e : H.E | ∃ t : S.Thread, t.1 = κ ∧ H.Word e t 0 p}
  have fin : A.Finite := by
    apply H.graph.finite_own
    rintro e ⟨t,_,w⟩
    obtain ⟨_,_,n,k,op,ev⟩ := state_event (p := p) w.thread (.inr w.writes) w.footprint
    exact ⟨_,_,_,_,ev⟩
  let : Finite A := fin.to_subtype
  have first (a : A) : H.X.In a.val (none,.heap 0 p) := by
    obtain ⟨_,_,h⟩ := a.property
    exact (h.mem _).mpr ⟨0,by decide,rfl⟩
  let R := fun a b : A => H.X.co b.val a.val
  let : IsTrans A R := ⟨fun x y z a b => H.ok.wf.co_trans _ _ _ b a ⟨_,first z,first x⟩⟩
  let : Std.Irrefl R := ⟨fun _ => H.ok.wf.co_irrefl _⟩
  obtain ⟨u,hu,e,w⟩ := touched
  obtain ⟨z,_,last⟩ := (Finite.wellFounded_of_trans_of_irrefl R).has_min Set.univ
    ⟨⟨e,u,hu,w⟩,trivial⟩
  obtain ⟨t,ht,write⟩ := z.property
  refine ⟨t,ht,z.val,write,?_,?_⟩
  · obtain ⟨_,_,_,_,op,ev⟩ := state_event (p := p) write.thread (.inr write.writes) write.footprint
    obtain ⟨_,_,_,rfl⟩ := auxiliary ev lo ne
    rw [wv,acc?,ev]
    rfl
  · intro v b hv hb
    let a : A := ⟨b,v,hv,hb⟩
    apply or_iff_not_imp_left.mpr
    intro h
    exact (H.ok.wf.co_total b z.val hb.writes write.writes ⟨_,first a,first z⟩ h).resolve_right
      (last a trivial)

theorem ready_of_words (H : History S) (κ : Fin S.launches.length)
    (bins : ∀ g, g < groups S.launches[κ].ℓ → ∀ u < 256, ∀ s < 3,
      (∃ t : S.Thread, t.1 = κ ∧ ∃ e, H.Word e t 0 (3104*g+(4*u+1024*s))) →
      ∃ t : S.Thread, t.1 = κ ∧ ∃ z, H.Word z t 0 (3104*g+(4*u+1024*s)) ∧ H.X.wv z = .num 0 ∧
        ∀ (v : S.Thread) w, v.1 = κ → H.Word w v 0 (3104*g+(4*u+1024*s)) → w = z ∨ H.X.co w z)
    (counter : ∀ g, g < groups S.launches[κ].ℓ →
      ∃ t : S.Thread, t.1 = κ ∧ ∃ z, H.Word z t 0 (3104*g+3080) ∧ H.X.wv z = .num 0 ∧
        ∀ (v : S.Thread) w, v.1 = κ → H.Word w v 0 (3104*g+3080) → w = z ∨ H.X.co w z) :
    Ready H.X κ.val := by
  apply H.layout.ready
  intro p al _ touched
  have valid : p/3104 < groups S.launches[κ].ℓ := by
    obtain ⟨t,ht,_,w⟩ := touched
    subst κ
    rw [w.group]
    have := H.cta t
    omega
  by_cases lo : p%3104 < 3072
  · let u := (p%3104%1024)/4
    let s := (p%3104)/1024
    have eq : p = 3104*(p/3104)+(4*u+1024*s) := by unfold u s; omega
    rw [eq] at touched ⊢
    exact bins _ valid u (by unfold u; omega) s (by unfold s; omega) touched
  by_cases h : p%3104 = 3080
  · rw [show p = 3104*(p/3104)+3080 by omega]
    exact counter _ valid
  · exact aux_last (Nat.le_of_not_lt lo) h touched

end Lachesis.TopkMask.History
#print axioms Lachesis.TopkMask.History.ready_of_words
