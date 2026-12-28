import Kernels.FA4SplitContext.OverlayPhase

/-! # The trailing expect of Q1 at F1678

An elected thread re-arms the word, without any copy or wait for the
second phase. Its parity-zero wait F1668 precedes the re-arm on the same
word. Count only steps coherence-before the re-arm to justify that cut.
-/

namespace Lachesis.FA4SplitContext
open Exec

variable {I : Ids} {E : Type} {G : Exec I E} [DecidableEq E]
  {A : Finset E} {i q z : E} {t : I.Th} {r : I.Rec} {k : Nat}
  {fp : List I.Loc} {sq : Strength Rd} {v : Val} {da : E → Nat} {dt : E → Int}

theorem before_rearm (h : G.Admitted) {c : MbCount}
    (obj : MbObj G (insert z A) i c)
    (arr : ∀ a ∈ insert z A, G.Reads a ∧ G.Writes a ∧ ¬G.IsInit a ∧ G.SameFp a i ∧
      G.wv a = (Upd.mbStep (da a) (dt a) (G.rv a)).getD (G.rv a))
    (ok : ∀ S ⊆ A, S.sum da ≤ c.1 ∧ MbState.txOk (S.sum dt) = true ∧
      (0 ≤ S.sum dt ∨ ∀ x ∈ S, dt x ≤ 0))
    (last : ∀ S ⊆ A, S.sum da = c.1 → S.sum dt = 0 → S = A)
    (hq : G.ev q = .own t r k (.acc ⟨fp, .read sq (.wait (.parity false)) v⟩))
    (loc : G.SameFp q i) (po : G.po q z) :
    A.sum da = c.1 ∧ A.sum dt = 0 ∧ ∀ a ∈ A, G.co a z := by
  classical
  have rd : G.Reads q := by simp [Reads, acc?, hq, Op.reads]
  have qi := not_init_own hq
  have ans := h.blocks_answers hq (by simp [Op.blocks])
  have pos : 0 < (G.rv q).phase := by
    rw [show G.rv q = v by simp [Exec.rv, hq, Op.rv?, Exec.acc?]]
    cases v with
    | mbar s =>
      by_contra! hz
      simp [Val.phase] at hz
      simp [Op.answers, Cond.eval, hz] at ans
    | _ => simp [Op.answers, Cond.eval] at ans
  obtain ⟨t0, r0, k0, fp0, init⟩ := obj.init
  obtain ⟨l0, hl0⟩ := obj.byte
  have source {b : E} := LemSync.mb_src (b := b) h obj.writes init obj.first
    (fun a ha => (arr a ha).imp_right fun h => h.imp_right fun h => h.imp_right And.left)
    obj.strong
  have mem (a) (ha : a ∈ insert z A) : G.In a l0 := ((arr a ha).2.2.2.1 l0).2 hl0
  have sub {x} (hx : x ∈ insert z A) (hxz : G.co x z) : x ∈ A := by
    rcases Finset.mem_insert.mp hx with e|h
    · exact False.elim (h.wf.co_irrefl z (e ▸ hxz))
    · exact h
  have hz : z ∈ insert z A := Finset.mem_insert_self _ _
  have state (a : E) (ha : a ∈ insert z A) (haz : G.co a z) :
      ∃ S ⊆ A, a ∈ S ∧ (∀ b ∈ S, b = a ∨ G.co b a) ∧
        G.wv a = .mbar (if S.sum da = c.1 ∧ S.sum dt = 0 then ⟨c.1, 1, c.1, 0⟩
          else ⟨c.1, 0, c.1 - S.sum da, S.sum dt⟩) := by
    generalize eq : G.rank (insert z A) a = n
    induction n using Nat.strong_induction_on generalizing a with
    | ind n ih =>
      obtain ⟨ra,wa,na,la,val⟩ := arr a ha
      have pred : ∃ S ⊆ A, (∀ b ∈ S, G.co b a) ∧
          G.rv a = .mbar ⟨c.1, 0, c.1 - S.sum da, S.sum dt⟩ := by
        rcases source ra la na with hall|⟨w,hw,l,rf,hall⟩
        · rw [h.rv_src ra hall (mem a ha) (by rw [(LemSync.mb_init init).2.2]; rfl),
            (LemSync.mb_init init).2.2]
          exact ⟨∅, Finset.empty_subset _, by simp, by simp [MbState.fresh]⟩
        · have wa' := (h.rmw_source rf wa).1
          have wz := h.wf.co_trans _ _ _ wa' haz ⟨l0,mem w hw,mem z hz⟩
          have le : G.rank (insert z A) w < n := by
            rw [← eq]
            unfold Exec.rank
            refine Finset.card_lt_card ⟨fun x hx => ?_, fun hs => ?_⟩
            · obtain ⟨hm,hc⟩ := Finset.mem_filter.mp hx
              exact Finset.mem_filter.mpr ⟨hm,h.wf.co_trans _ _ _ hc wa' ⟨l0,mem x hm,mem a ha⟩⟩
            · exact h.wf.co_irrefl w (Finset.mem_filter.mp (hs (Finset.mem_filter.mpr ⟨hw,wa'⟩))).2
          obtain ⟨S,hS,_,co,wv⟩ := ih _ le w hw wz rfl
          have all (x) (hx : x ∈ S) : G.co x a := by
            rcases co x hx with rfl | hx'
            · exact wa'
            exact h.wf.co_trans _ _ _ hx' wa' ⟨l0,mem x (Finset.mem_insert_of_mem (hS hx)),mem a ha⟩
          have notFull : ¬ (S.sum da = c.1 ∧ S.sum dt = 0) := by
            intro e
            have ea := last S hS e.1 e.2
            exact h.wf.co_irrefl a (all a (ea.symm ▸ sub ha haz))
          rw [if_neg notFull] at wv
          exact ⟨S,hS,all,(h.rv_src ra hall (mem a ha) (by rw [wv]; rfl)).trans wv⟩
      obtain ⟨S,hS,lt,rv⟩ := pred
      have ne : a ∉ S := fun ha' => h.wf.co_irrefl a (lt a ha')
      have sub' := Finset.insert_subset (sub ha haz) hS
      obtain ⟨le,tx,cross⟩ := ok _ sub'
      have txa : MbState.txOk (dt a) = true := by
        simpa using (ok {a} (Finset.singleton_subset_iff.mpr (sub ha haz))).2.1
      refine ⟨insert a S,sub',Finset.mem_insert_self _ _,fun b hb =>
        (Finset.mem_insert.mp hb).imp_right (lt b),?_⟩
      rw [val, rv, MbState.step_round ne le txa tx cross]
      rfl
  rcases source rd loc qi with hall|⟨w,hw,l,rf,hall⟩
  · rw [h.rv_src rd hall ((loc l0).2 hl0) (by rw [(LemSync.mb_init init).2.2]; rfl),
      (LemSync.mb_init init).2.2] at pos
    simp [Val.phase, MbState.fresh] at pos
  have wz : G.co w z := by
    let P : Set E := {b | b = q ∨ b ∈ insert z A}
    have atomic (a b : P) : G.AtomicWith a b := by
      have st (x y : E) (hx : x ∈ insert z A) (hy : y ∈ P) : G.MorallyStrong x y := by
        rcases hy with eq|hy
        · rw [eq]; exact obj.strong x hx q rd loc qi
        obtain ⟨r',-,n',l',-⟩ := arr y hy
        exact obj.strong x hx y r' l' n'
      rcases a.2 with e | ha
      · rcases b.2 with f|hb
        · rw [e,f]
          exact .inr ⟨by simp [Exec.obj, acc?, hq, Op.obj, Cond.obj],
            by simp [Exec.obj, acc?, hq, Op.obj, Cond.obj],fun _ => Iff.rfl⟩
        exact (st b a hb a.2).symm.atomic
      exact (st a b ha b.2).atomic
    have cyc := h.scPerLoc P atomic ⟨q,.inl rfl⟩
    have path : Relation.TransGen (fun a b : P => G.po a b ∨ G.Com a b)
        ⟨q,.inl rfl⟩ ⟨z,.inr hz⟩ := .single (.inl po)
    have ne : w ≠ z := by rintro rfl; exact cyc (path.tail (.inr (.inl ⟨l,rf⟩)))
    exact (h.wf.co_total w z (arr w hw).2.1 (arr z hz).2.1 ⟨l0,mem w hw,mem z hz⟩ ne).resolve_right
      fun co => cyc ((path.tail (c := ⟨w,.inr hw⟩) (.inr (.inr (.inl co)))).tail (.inr (.inl ⟨l,rf⟩)))
  obtain ⟨S,hS,_,co,wv⟩ := state w hw wz
  rw [h.rv_src rd hall ((loc l0).2 hl0) (by rw [wv]; rfl), wv] at pos
  split_ifs at pos with e
  · specialize last S hS e.1 e.2
    subst S
    refine ⟨e.1,e.2,fun a ha => ?_⟩
    rcases co a ha with rfl|hw'
    · exact wz
    exact h.wf.co_trans _ _ _ hw' wz ⟨l0,mem a (Finset.mem_insert_of_mem ha),mem z hz⟩
  · simp [Val.phase] at pos

#print axioms before_rearm

end Lachesis.FA4SplitContext
