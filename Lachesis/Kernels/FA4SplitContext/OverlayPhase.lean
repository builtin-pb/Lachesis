import Kernels.FA4SplitContext.Overlay
import Proofs.Kit.Copy

/-! # One phase, even in an incomplete execution

Count a subset of the word's updates. Q has at most one expect and up to
three signals. A has just a commit. No count is a lower bound until a wait
answers. Derive presence as well as observation of the updates.
-/

namespace Lachesis.FA4SplitContext
open Exec

variable {I : Ids} {E : Type} {G : Exec I E} [DecidableEq E]
  {A : Finset E} {i q : E} {t : I.Th} {r : I.Rec} {k : Nat}
  {fp : List I.Loc} {sq : Strength Rd} {v : Val}

private theorem single_phase (h : G.Admitted) {c : MbCount} {da : E → Nat} {dt : E → Int}
    (hm : TxWord G A i c da dt (fun _ => 0))
    (hq : G.ev q = .own t r k (.acc ⟨fp, .read sq (.wait (.parity false)) v⟩))
    (loc : G.SameFp q i) :
    A.sum da = c.1 ∧ A.sum dt = 0 ∧ ∀ a ∈ A, G.Obs a q := by
  classical
  have rd : G.Reads q := by simp [Reads, acc?, hq, Op.reads]
  have ans := h.blocks_answers hq (by simp [Op.blocks])
  have pos : 0 < (G.rv q).phase := by
    rw [show G.rv q = v by simp [Exec.rv, hq, Op.rv?, Exec.acc?]]
    cases v with
    | mbar s =>
      by_contra! hz
      simp [Val.phase] at hz
      simp [Op.answers, Cond.eval, hz] at ans
    | _ => simp [Op.answers, Cond.eval] at ans
  have all := hm.obs h rd loc (not_init_own hq) pos
  suffices A.sum da = c.1 ∧ A.sum dt = 0 from ⟨this.1, this.2, fun a ha => all a ha rfl⟩
  obtain ⟨t0, r0, k0, fp0, init⟩ := hm.init
  obtain ⟨l0, hl0⟩ := hm.byte
  rcases LemSync.mb_src h hm.writes init hm.first
    (fun a ha => (hm.arr a ha).imp_right fun h => h.imp_right fun h => h.imp_right And.left)
    hm.strong rd loc (not_init_own hq) with hall | ⟨w, hw, l, rf, hall⟩
  · rw [h.rv_src rd hall ((loc l0).2 hl0) (by rw [(LemSync.mb_init init).2.2]; rfl),
      (LemSync.mb_init init).2.2] at pos
    simp [Val.phase, MbState.fresh] at pos
  · obtain ⟨-, sub, val⟩ := hm.wv_eq h hw (hm.state h w hw).1
    rw [h.rv_src rd hall (h.wf.rf_wf w l q rf).2.2.2 (by rw [val]; rfl), val] at pos
    split_ifs at pos with hz
    · have e := hm.last _ _ sub hz.1 hz.2
      simp at e
      rw [e] at hz
      exact hz
    · simp [Val.phase] at pos

private theorem first (h : G.Admitted) {c : MbCount} {da : E → Nat} {dt : E → Int}
    (obj : MbObj G A i c)
    (arr : ∀ a ∈ A, G.Reads a ∧ G.Writes a ∧ ¬G.IsInit a ∧ G.SameFp a i ∧
      G.wv a = (Upd.mbStep (da a) (dt a) (G.rv a)).getD (G.rv a))
    (ok : ∀ S ⊆ A, S.sum da ≤ c.1 ∧ MbState.txOk (S.sum dt) = true ∧
      (0 ≤ S.sum dt ∨ ∀ x ∈ S, dt x ≤ 0))
    (last : ∀ S ⊆ A, S.sum da = c.1 → S.sum dt = 0 → S = A)
    (hq : G.ev q = .own t r k (.acc ⟨fp, .read sq (.wait (.parity false)) v⟩))
    (loc : G.SameFp q i) :
    A.sum da = c.1 ∧ A.sum dt = 0 ∧ ∀ a ∈ A, G.Obs a q := by
  apply single_phase h _ hq loc
  refine ⟨obj, arr, fun u S sub => ok S (sub.trans (Finset.filter_subset _ _)),
    ?_, fun a ha u hu => (Nat.not_lt_zero u hu).elim, fun a _ b _ hlt => (Nat.lt_irrefl 0 hlt).elim⟩
  intro u S sub ha ht
  have eq := last S (sub.trans (Finset.filter_subset _ _)) ha ht
  exact Finset.eq_of_subset_of_card_le sub
    ((Finset.card_filter_le _ _).trans (le_of_eq (congrArg Finset.card eq.symm)))

theorem commit_phase (h : G.Admitted) {c : MbCount} (hm : MbWord G A i c)
    (bound : A.card ≤ c.1)
    (hq : G.ev q = .own t r k (.acc ⟨fp, .read sq (.wait (.parity false)) v⟩))
    (loc : G.SameFp q i) : A.card = c.1 ∧ ∀ a ∈ A, G.Obs a q := by
  obtain ⟨full, -, obs⟩ := first (da := fun _ => 1) (dt := fun _ => 0) h hm.toMbObj hm.arr
    (fun S sub => ⟨by simpa using (Finset.card_le_card sub).trans bound, by simp [MbState.txOk],
      .inl (by simp)⟩) (fun S sub e _ => Finset.eq_of_subset_of_card_le sub
        (by simp at e; omega)) hq loc
  exact ⟨by simpa using full, obs⟩

/-- F1281,1336 add one arrival and 49152 bytes. Each complete-tx
subtracts 16384. A wait cannot succeed on the expect alone, nor on a
strict subset of the copies. No ordering among these updates is needed. -/
theorem q_rules {da : E → Nat} {dt : E → Int}
    (bytes : ∀ a ∈ A, dt a = 65536 * (da a : Int) - 16384)
    (bound : A.card ≤ 4) (one : A.sum da ≤ 1) :
    (∀ S ⊆ A, S.sum da ≤ 1 ∧ MbState.txOk (S.sum dt) = true ∧
      (0 ≤ S.sum dt ∨ ∀ x ∈ S, dt x ≤ 0)) ∧
    (∀ S ⊆ A, S.sum da = 1 → S.sum dt = 0 → S = A) ∧
    (A.sum da = 1 → A.sum dt = 0 → A.card = 4) := by
  have sum (S : Finset E) (sub : S ⊆ A) :
      S.sum dt = 65536 * ((S.sum da : Nat) : Int) - 16384 * S.card := by
    rw [Finset.sum_congr rfl fun a ha => bytes a (sub ha), Finset.sum_sub_distrib,
      ← Finset.mul_sum]
    simp [mul_comm]
  have ok (S : Finset E) (sub : S ⊆ A) :
      S.sum da ≤ 1 ∧ MbState.txOk (S.sum dt) = true ∧
      (0 ≤ S.sum dt ∨ ∀ x ∈ S, dt x ≤ 0) := by
    have n := (Finset.card_le_card sub).trans bound
    have a : S.sum da ≤ 1 := (Finset.sum_le_sum_of_subset sub (f := da)).trans one
    have d := sum S sub
    refine ⟨a, ?_, ?_⟩
    · simp only [MbState.txOk, decide_eq_true_eq]
      omega
    · by_cases e : S.sum da = 0
      · right
        intro x hx
        have le : da x ≤ S.sum da := Finset.single_le_sum (f := da) (fun _ _ => Nat.zero_le _) hx
        rw [e] at le
        rw [bytes x (sub hx)]
        omega
      · left; omega
  have last (S : Finset E) (sub : S ⊆ A) (a : S.sum da = 1) (d : S.sum dt = 0) :
      S = A := by
    have := sum S sub
    exact Finset.eq_of_subset_of_card_le sub (by omega)
  refine ⟨ok, last, ?_⟩
  intro a d
  have := sum A (Finset.Subset.refl A)
  omega

theorem q_phase (h : G.Admitted) {da : E → Nat} {dt : E → Int}
    (obj : MbObj G A i ⟨1, by decide⟩)
    (arr : ∀ a ∈ A, G.Reads a ∧ G.Writes a ∧ ¬G.IsInit a ∧ G.SameFp a i ∧
      G.wv a = (Upd.mbStep (da a) (dt a) (G.rv a)).getD (G.rv a))
    (bytes : ∀ a ∈ A, dt a = 65536 * (da a : Int) - 16384)
    (bound : A.card ≤ 4) (one : A.sum da ≤ 1)
    (hq : G.ev q = .own t r k (.acc ⟨fp, .read sq (.wait (.parity false)) v⟩))
    (loc : G.SameFp q i) :
    A.sum da = 1 ∧ A.card = 4 ∧ ∀ a ∈ A, G.Obs a q := by
  obtain ⟨ok,last,size⟩ := q_rules bytes bound one
  obtain ⟨a,d,obs⟩ := first h obj arr ok last hq loc
  change A.sum da = 1 at a
  exact ⟨a, size a d, obs⟩

#print axioms q_phase
#print axioms commit_phase

end Lachesis.FA4SplitContext
