import Proofs.Kit.Phase

/-! # A transaction barrier's last update

For a pending parity wait it suffices that round u has all its credits
and that the next round, if started, has not finished. This includes the
extra expect on Q1. The update with highest coherence rank supplies every
byte, regardless of the order in which the tensor copies finished.
-/

namespace Lachesis.FA4SplitContext
open Exec

variable {I : Ids} {E : Type} {G : Exec I E} [DecidableEq E]
    {A : Finset E} {i : E} {c : MbCount} {da rd : E → Nat} {dt : E → Int}

theorem transfer_last (h : G.Admitted) (word : TxWord G A i c da dt rd)
    {u : Nat}
    (count : (A.filter (rd · = u)).sum da = c.1)
    (bytes : (A.filter (rd · = u)).sum dt = 0)
    (next : ∀ a ∈ A, rd a ≤ u + 1)
    (openNext : (A.filter (rd · = u+1)).sum da ≠ c.1 ∨ (A.filter (rd · = u+1)).sum dt ≠ 0) :
    ∃ w ∈ A, ∀ l, G.In i l →
      G.Writes w ∧ G.In w l ∧ (∀ x, G.Writes x → G.In x l → ¬G.co w x) ∧
      ∃ s, G.wv w = .mbar s ∧ s.phase = u+1 := by
  classical
  have used : (A.filter (rd · = u)).Nonempty := by
    by_contra hn
    rw [Finset.not_nonempty_iff_eq_empty.mp hn, Finset.sum_empty] at count
    exact (Nat.ne_of_lt c.2.1) count
  obtain ⟨x,hx⟩ := used
  obtain ⟨hxA,hxrd⟩ := Finset.mem_filter.mp hx
  obtain ⟨w,hw,high⟩ := A.exists_max_image (G.rank A) ⟨x,hxA⟩
  have member {l} (hl : G.In i l) (a) (ha : a ∈ A) : G.In a l :=
    ((word.arr a ha).2.2.2.1 l).2 hl
  have highCo (a) (ha : a ∈ A) : ¬G.co w a := by
    intro co
    obtain ⟨l,hl⟩ := word.byte
    apply Nat.not_lt_of_le (high a ha)
    unfold Exec.rank
    refine Finset.card_lt_card ⟨fun b hb => ?_, fun sub => ?_⟩
    · obtain ⟨m,e⟩ := Finset.mem_filter.mp hb
      exact Finset.mem_filter.mpr ⟨m,h.wf.co_trans _ _ _ e co ⟨l,member hl b m,member hl a ha⟩⟩
    · exact h.wf.co_irrefl w (Finset.mem_filter.mp (sub (Finset.mem_filter.mpr ⟨hw,co⟩))).2
  have lo : u ≤ rd w := Nat.le_of_not_lt fun lt =>
    highCo x hxA (word.order w hw x hxA (lt.trans_eq hxrd.symm))
  obtain ⟨read,write,init,fp,_⟩ := word.arr w hw
  refine ⟨w,hw,fun l hl => ⟨write,member hl w hw,?_,?_⟩⟩
  · intro x wx xl co
    rcases word.writes x wx ⟨l,xl,hl⟩ with ini|eq|mem
    · exact h.co_cycle co (h.wf.co_init _ _ ini write ⟨l,xl,member hl w hw⟩
        (fun e => init (e ▸ ini)))
    · subst x
      exact h.co_cycle co (h.co_of_cause wx write ⟨l,xl,member hl w hw⟩
        (fun e => h.wf.co_irrefl _ (e ▸ co)) (word.first w read fp init))
    · exact highCo x mem co
  · have full : insert w (G.earlier A rd w) = A.filter (rd · = rd w) := by
      ext a
      simp only [earlier, Finset.mem_insert, Finset.mem_filter]
      constructor
      · rintro (rfl|⟨ha,eq,_⟩)
        · exact ⟨hw,rfl⟩
        · exact ⟨ha,eq⟩
      rintro ⟨ha,e⟩
      by_cases eq : a = w
      · exact .inl eq
      exact .inr ⟨ha,e,(h.wf.co_total a w (word.arr a ha).2.1 write
        ⟨l,member hl a ha,member hl w hw⟩ eq).resolve_right (highCo a ha)⟩
    obtain ⟨_,_,v⟩ := word.wv_eq h hw (word.state h w hw).1
    rw [full] at v
    have hi := next w hw
    rcases (show rd w = u ∨ rd w = u + 1 by omega) with e|e
    · rw [e,if_pos ⟨count,bytes⟩] at v
      exact ⟨_,v,rfl⟩
    · rw [e,if_neg (fun h => openNext.elim (· h.1) (· h.2))] at v
      exact ⟨_,v,rfl⟩

#print axioms transfer_last
end Lachesis.FA4SplitContext
