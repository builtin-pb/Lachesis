import Kernels.FA4Backward.Ring.Induction
import Proofs.Kit.Round

/-!
# Answering waits in a stalled restriction

Adapt Kernels.FA4Causal.Ring.Last to count the slots for each phase.
A stalled wait needs one phase present and the next missing for the
parity test. A named barrier needs only the phase containing its arrival.
-/

namespace Lachesis.Exec.Ring.Plan

variable {I : Ids} {E W : Type}

structure Final (P : Plan W E) (shape : W → Nat → Mode) (G : Exec I E)
    (w : W) (z s : E) (m : Nat) (S : Finset Nat) : Prop extends Prefix P shape G w s m S where
  writes : G.Writes s
  same : G.SameFp s z
  maximal : ∀ a, G.Writes a → G.Overlap a z → a = s ∨ G.co a s

def Full (P : Plan W E) (shape : W → Nat → Mode) (w : W) (j : Nat) : Prop :=
  ∀ p, p < (shape w j).slots → ∃ a, P.arr w j p a

namespace Protocol

variable {G : Exec I E} {P : Plan W E} {shape : W → Nat → Mode}
  {w : W} {s z : E} {m : Nat} {S : Finset Nat}

theorem last (hd : ∀ e, P.dom e) (hw : P.Word G w z) (H : P.Protocol shape G) (h : G.Admitted) :
    ∃ s m S, P.Final shape G w z s m S := by
  classical
  let A := insert z (H.finite.toFinset.filter (P.Arr w))
  have hz : z ∈ A := Finset.mem_insert_self ..
  have kind : ∀ a, a ∈ A ↔ a = z ∨ P.Arr w a := by
    intro a
    simp only [A, Finset.mem_insert, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    exact or_congr_right ⟨And.right,fun ha => ⟨(H.reading hw ha).ni,ha⟩⟩
  have spec : ∀ a ∈ A, G.Writes a ∧ G.SameFp a z := by
    intro a ha
    rcases (kind _).mp ha with rfl | ha
    · exact ⟨hw.writes,fun _ => Iff.rfl⟩
    · exact ⟨H.write ha,hw.arr _ ha⟩
  obtain ⟨s,hs,hmax⟩ := A.exists_max_image (fun x => (A.filter (G.co · x)).card) ⟨_,hz⟩
  obtain ⟨hsw,hsfp⟩ := spec _ hs
  obtain ⟨l,hl⟩ := hw.byte
  have hin : ∀ a ∈ A, G.In a l := fun a ha => ((spec _ ha).2 l).mpr hl
  have top : ∀ a ∈ A, a = s ∨ G.co a s := by
    intro a ha
    apply or_iff_not_imp_left.mpr
    intro hne
    apply (h.wf.co_total a s (spec _ ha).1 hsw ⟨l,hin a ha,hin s hs⟩ hne).resolve_right
    intro hsa
    have hsub : A.filter (G.co · s) ⊂ A.filter (G.co · a) := by
      refine ⟨fun b hb => ?_,fun hsub => ?_⟩
      · obtain ⟨hb,hbs⟩ := Finset.mem_filter.mp hb
        exact Finset.mem_filter.mpr ⟨hb,h.wf.co_trans b s a hbs hsa ⟨l,hin b hb,hin a ha⟩⟩
      · exact h.wf.co_irrefl s (Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr ⟨hs,hsa⟩))).2
    exact (Finset.card_lt_card hsub).not_ge (hmax _ ha)
  have hhist : ∃ m S, P.Prefix shape G w s m S := by
    rcases (kind _).mp hs with rfl | ⟨j,p,ha⟩
    · exact ⟨_,_,H.initial h hw⟩
    exact ((H.good h _).arr ha).history
  obtain ⟨m,S,hh⟩ := hhist
  refine ⟨s,m,S,hh,hsw,hsfp,fun a haw hov => ?_⟩
  rcases hw.cover a (hd a) haw hov with ⟨hi,_⟩ | ha
  · obtain ⟨l,hal,hzl⟩ := hov
    exact or_iff_not_imp_left.mpr fun hne => h.wf.co_init _ _ hi hsw
      ⟨l,hal,(hsfp l).mpr hzl⟩ hne
  exact top a ((kind _).mpr ha)

theorem complete_iff (hl : P.Final shape G w z s m S) (H : P.Protocol shape G) (hw : P.Word G w z)
    (j : Nat) : P.Full shape w j ↔ j < m := by
  constructor
  · intro hf
    apply H.full hl.seats
    intro p hp
    obtain ⟨a,ha⟩ := hf p hp
    have ha' : P.Arr w a := ⟨_,_,ha⟩
    obtain ⟨l,hz⟩ := hw.byte
    exact hl.members ha (hl.maximal a (H.write ha') ⟨l,(hw.arr a ha' l).mpr hz,hz⟩)
  · intro hj p hp
    obtain ⟨a,ha,_⟩ := hl.complete hp (j := j) (.inl hj)
    exact ⟨a,ha⟩

section Restricted

variable {X : Exec I E} {D : E → Prop} {Y : Exec I {e // D e}}
  {T : Plan W {e // D e}} {b : E} {x z s : {e // D e}}

theorem answer (hl : T.Final shape Y w z s m S) (hw : T.Word Y w z)
    (h : Y.Admitted) (hf : ∀ l, X.In b l ↔ Y.In z l)
    {c : Cond} (hb : Blocking X b c) (hc : c.eval ((shape w m).state m S) = some true) :
    X.AnswersLast Y b := by
  obtain ⟨l,hz⟩ := hw.byte
  refine ⟨_, Mode.state_obj (shape w m) m S, ⟨s,l,(hf l).mpr hz,hl.writes,(hl.same l).mpr hz,?_⟩,?_,?_⟩
  · intro a ha hal hco
    rcases hl.maximal a ha ⟨l,hal,hz⟩ with rfl | has
    · exact h.wf.co_irrefl _ hco
    exact h.co_cycle hco has
  · intro a k hk ha hak hmax
    have hzk := (hf k).mp hk
    rcases hl.maximal a ha ⟨k,hak,hzk⟩ with rfl | has
    · exact hl.value
    exact (hmax _ hl.writes ((hl.same k).mpr hzk) has).elim
  · obtain ⟨t,r,k,fp,rd,sc,v,hb⟩ := hb
    simp [acc?, hb, Op.withVal, Op.answers,hc]

theorem parity_answer (hd : ∀ e, T.dom e) (H : T.Protocol shape Y) (h : Y.Admitted) (hw : T.Word Y w z)
    (hn : (T.mode w).named = false) (hf : ∀ l, X.In b l ↔ Y.In z l)
    (hb : Blocking X b (.parity (m % 2 == 0)))
    (done : ∀ j, m = j+1 → T.Full shape w j) (missing : ¬T.Full shape w m) :
    X.AnswersLast Y b := by
  obtain ⟨s,n,S,hl⟩ := H.last hd hw h
  have hle := Nat.le_of_not_lt (mt (H.complete_iff hl hw m).mpr missing)
  have hge : m ≤ n := by
    cases m with
    | zero => exact Nat.zero_le _
    | succ j => exact Nat.succ_le_of_lt ((H.complete_iff hl hw j).mp (done j rfl))
  have he := Nat.le_antisymm hge hle
  subst n
  apply answer hl hw h hf hb
  rw [← H.named w m] at hn
  cases hm : shape w m <;> simp [hm,Mode.named,Mode.state,Cond.eval] at hn ⊢
  all_goals split <;> omega

theorem bar_answer (hd : ∀ e, T.dom e) (H : T.Protocol shape Y) (h : Y.Admitted) (hw : T.Word Y w z)
    (hn : (T.mode w).named = true) (hf : ∀ l, X.In b l ↔ Y.In z l)
    {p : Nat} (ha : T.arr w m p x) (hb : Acquire X b (.past (Y.rv x).phase))
    (done : T.Full shape w m) : X.AnswersLast Y b := by
  obtain ⟨s,n,S,hl⟩ := H.last hd hw h
  have hlt := (H.complete_iff hl hw m).mp done
  have hp := ((H.good h x).arr ha).phase
  apply answer hl hw h hf hb.blocking
  rw [← H.named w n] at hn
  cases hm : shape w n <;> simp [hm,Mode.named,Mode.state,Cond.eval,hp,hlt] at hn ⊢

end Restricted

end Protocol
end Lachesis.Exec.Ring.Plan
