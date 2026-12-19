import Proofs.FA4.Protocol.Reuse

/-!
# Ownership and final states of protocol words

A unit's origin belongs to its issuer, which the site label puts in the CTA
of the barrier. An arrival writes a barrier state even in a partial phase.
-/

namespace Lachesis.FA4.Protocol

open Lachesis.Front

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)} {E : Type}
  {f : Profile ℓ runs} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E} {a : E} {l : Loc}

theorem Context.local_word (h : Context d f G) (ha : G.In a l) (hl : ¬OffWord l) :
    ¬G.Remote a l := by
  intro remote
  have hi := remote.not_init
  obtain ⟨_,_,hsp,hn⟩ := remote
  obtain ⟨c,w,hm,ht⟩ := h.locate hi ha hl
  cases w with
  | bar id =>
    simp only [Word.fp] at hm
    split at hm <;> simp at hm
    subst l
    rw [h.cut.events.space] at hsp
    cases hsp <;> contradiction
  | mb b =>
    obtain ⟨j,_,rfl⟩ := Word.in_mb hm
    obtain ⟨_,_,_,_,_,_,_,_,home,_⟩ := h.cut.events
    apply hn
    rw [home]
    change G.originCta a = c.val
    rcases ht with ht | ⟨i,_,t,p,n,rfl,_,k,x,_,_,he⟩
    · obtain ⟨t,p,k,e,rfl,_,⟨_,_,_,_,he⟩,heq⟩ := ht.origin h
      have hc : G.ctaOf e = t.1.val := h.cut.events.own_cta he
      rcases heq with rfl | ⟨hi,-⟩
      · simpa only [Exec.originCta,he] using hc
      cases hy : G.ev a <;> simp [Exec.issueOf,hy] at hi
      subst e
      simpa only [Exec.originCta,hy] using hc
    simp only [Exec.originCta,he]
    exact h.cut.events.own_cta he

theorem Context.owed (h : Context d f G) (hm : Matrix.Trace d f)
    (hw : G.Writes a) (ha : G.In a l) (hl : ¬OffWord l) : (G.wv a).owed = false := by
  by_cases hi : G.IsInit a
  · obtain ⟨l',v,he⟩ := hi
    simp [Exec.In,Exec.fp,he] at ha
    subst l'
    rw [Exec.wv,he,h.cut.events.initial_value he]
    cases l with
    | byte _ c _ => rcases c with _ | ⟨_,_⟩ <;> first | rfl | exact (hl trivial).elim
    | _ => first | rfl | exact (hl trivial).elim
  obtain ⟨c,w,_,ht⟩ := h.locate hi ha hl
  rcases ht with ht | ⟨_,rfl,hz⟩
  · obtain ⟨m,j,hu⟩ := (ht.info (keep := fun _ => True) h).2.2.2 hw trivial
    obtain ⟨k,S,hist⟩ := (((h.checked hm).good h.admitted a).arr hu).history
    rw [hist.value]
    cases (All f G).mode (c,w) <;> rfl
  obtain ⟨_,_,_,_,he⟩ := hz.event h
  simp [Exec.wv,Exec.acc?,he,Val.owed]

end Lachesis.FA4.Protocol
