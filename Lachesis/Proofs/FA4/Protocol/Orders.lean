import Proofs.FA4.Protocol.Init

/-!
# Conflicts and writes to a protocol byte

A noninitial event on such a byte is either the fresh initialization or
an object step. All the steps are mutually strong. Their order with the
initialization follows from the entry barrier.
-/

namespace Lachesis.FA4.Protocol

open Lachesis.Front Lachesis.Exec.Protocol

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)} {E : Type}
  {f : Profile ℓ runs} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {a b z : E} {l : Loc} {i : Nat} {c : Fin ℓ.nctas}

theorem Fresh.first (hz : Fresh f G c i z) (h : Context d f G) (hm : Matrix.Trace d f)
    (ha : Touch f G c (.mb i) a) : G.Cause z a := by
  obtain ⟨z',hz',hc⟩ := h.initialize hm ha
  exact hz'.unique hz h ▸ hc

theorem Context.orders (h : Context d f G) (hm : Matrix.Trace d f)
    (hne : a ≠ b) (hia : ¬G.IsInit a) (hib : ¬G.IsInit b)
    (ha : G.In a l) (hb : G.In b l) (hl : ¬OffWord l) :
    G.AtomicWith a b ∨ G.Cause a b ∨ G.Cause b a := by
  obtain ⟨c,w,hw,ht⟩ := h.locate hia ha hl
  rcases ht with ht | ⟨_,rfl,hz⟩
  · rcases h.at_byte ht.valid hw hib hb with ht' | ⟨_,rfl,hz⟩
    · exact .inl (.inl ((ht.onWord h).moral (ht'.onWord h)))
    exact .inr (.inr (hz.first h hm ht))
  · rcases h.at_byte hz.valid hw hib hb with ht' | ⟨_,he,hz'⟩
    · exact .inr (.inl (hz.first h hm ht'))
    cases he
    exact (hne (hz.unique hz' h)).elim

theorem Context.data (h : Context d f G) (hr : G.Reads a) (hi : ¬G.IsInit a)
    (ho : G.obj a = false) (ha : G.In a l) : OffWord l := by
  by_contra hn
  obtain ⟨_,_,_,ht⟩ := h.locate hi ha hn
  rcases ht with ht | ⟨_,_,hz⟩
  · exact Bool.false_ne_true (ho.symm.trans (ht.info (keep := fun _ => True) h).2.1)
  exact hz.no_read h hr

theorem Context.no_overwrite (h : Context d f G) (hm : Matrix.Trace d f)
    (hco : G.co a b) (ho : (G.wv a).obj) (hw : G.WriteOnly b) (hb : G.In b l) : OffWord l := by
  by_contra hn
  have had := h.admitted
  obtain ⟨ha,_,l',ha',hb'⟩ := had.wf.co_wf _ _ hco
  have hne : a ≠ b := fun e => had.wf.co_irrefl _ (e ▸ hco)
  have hib : ¬G.IsInit b :=
    fun hi => had.co_cycle hco (had.wf.co_init _ _ hi ha ⟨l',hb',ha'⟩ hne.symm)
  obtain ⟨c,w,_,ht⟩ := h.locate hib hb hn
  rcases ht with ht | ⟨i,rfl,hz⟩
  · exact hw.2 (Exec.obj_reads (ht.info (keep := fun _ => True) h).2.1)
  rw [Exec.In,hz.fp h] at hb'
  by_cases hi : G.IsInit a
  · obtain ⟨l₀,v,he⟩ := hi
    simp [Exec.In,Exec.fp,he] at ha'
    subst l₀
    obtain ⟨_,_,rfl⟩ := Word.in_mb hb'
    have hv := h.cut.events.initial_value he
    rw [show G.wv a = .leftover by rw [Exec.wv,he,hv]; rfl] at ho
    cases ho
  rcases h.at_byte hz.valid hb' hi ha' with ht | ⟨_,he,hz'⟩
  · exact had.co_cycle hco (had.co_of_cause hw.1 ha ⟨l',by rw [Exec.In,hz.fp h]; exact hb',ha'⟩
      hne.symm (hz.first h hm ht))
  cases he
  exact hne (hz'.unique hz h)

theorem Context.nonlocal (h : Context d f G) (hl : ¬OffWord l) : G.space l ≠ .local := by
  rw [h.cut.events.space]
  change d.V.spaceOf l ≠ .local
  cases l with
  | byte _ c _ =>
    rcases c with _ | ⟨c,_|x⟩ <;> first | exact (hl trivial).elim | simp [Vars.spaceOf]
  | _ => first | exact (hl trivial).elim | simp [Vars.spaceOf]

end Lachesis.FA4.Protocol
