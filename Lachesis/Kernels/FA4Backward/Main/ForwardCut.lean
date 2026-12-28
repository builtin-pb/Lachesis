import Kernels.FA4Backward.Main.ForwardExact
import Kernels.FA4Backward.Main.ForwardRange

/-! # A progress rule for the role programs

A cut need only contain the strict predecessors of the same slot in
every lane of a warp and, for a CTA visit, the predecessors of that
phase in each participating warp. Induct on the pair consisting of the
number of counted barriers and the number of warp slots through a
stopped action. Taking a predecessor across warps decreases the first
number. Within a warp it decreases the second, without increasing the
first. Thus only the parity waits in a cut need separate answers. -/

namespace Lachesis.Backward.Main.Forward
open Front Setup Exec Script Warp Named

set_option maxRecDepth 12288
set_option maxHeartbeats 1200000

variable {S : Launches} {D : Setup S} {σ : Stall S} {t u : S.Thread}
  {pos : S.Thread → Nat → Nat} {a : Act} {p : Point}
  {i j m : Nat} {b : BarId} {region : S.Thread → Nat → Prop}

structure Cut (D : Setup S) (region : S.Thread → Nat → Prop) : Prop where
  localize : ∀ ⦃t i⦄, Active D t → region t i → inside D t i
  same : ∀ ⦃t i a p⦄, Active D t → region t i → (actions D t)[i]? = some a → point a = some p →
    ∀ u, Active D u → SameWarp t u → ∀ j y x, (actions D u)[j]? = some y → point y = some x →
      slot D u j = slot D t i → ∀ k < j, region u k
  group : ∀ ⦃t i b⦄, Active D t → region t i → Seat t b → (1 ≤ b.val ∧ b.val ≤ 4) →
    Tag D t b i true → ∀ u, Active D u → block u = block t → Seat u b →
      ∀ j, Tag D u b j true → phase D u b j = phase D t b i → region u j

theorem inner (D : Setup S) : Cut D (inside D) where
  localize {_ _} _ h := h
  same {_ _ _ _} h mid ha hp _ hu sw _ _ _ _ _ eq _ lt := (mid.peer h hu sw ha hp eq).prior lt
  group {_ _ _} _ _ _ small _ _ hu _ st _ tag _ := before_close hu st small tag

def Polls (σ : Stall S) (D : Setup S) (pos : S.Thread → Nat → Nat)
    (region : S.Thread → Nat → Prop) :=
  ∀ ⦃t i⦄, Active D t → region t i → PollAt D t i → ¬Stopped σ D t (pos t) i

variable (before : σ.Earlier 1)
  (emb : ∀ t, Active D t →
    (schedule (actions D) (finish D) t).Embedding σ.H t (actions D t) (pos t))

include before emb in
theorem Cut.no_stop (cut : Cut D region) (poll : Polls σ D pos region) (h : Active D t)
    (ok : region t i) : ¬ Stopped σ D t (pos t) i := by
  intro st
  generalize eqM : (marks D t (i+1)).length = m
  induction m using Nat.strong_induction_on generalizing t i with
  | ind m prev =>
    generalize eqN : slot D t (i+1) = n
    induction n using Nat.strong_induction_on generalizing t i with
    | ind n lower =>
      rcases middle h before (cut.localize h ok) st.pending with
        asks | ⟨a,x,ha,hx,vote⟩ | ⟨b,seat,small,tag⟩
      · exact poll h ok asks st
      · refine vote_ready before emb h ha hx ?_ vote
        intro u hu sw j y hy hp slots k lt tail
        have localU := cut.same h ok ha hx u hu sw j y _ hy hp slots k lt
        have first : (marks D u (k+1)).length ≤ m := by
          have eq := marks_eq sw slots.symm
          exact le_trans (marks_mono (D:=D) (t:=u) lt)
            (by rw [← eq,← eqM]; exact marks_mono (Nat.le_succ _))
        have second : slot D u (k+1) < n := by
          rw [← eqN]
          exact lt_of_le_of_lt (slot_mono (D:=D) (t:=u) lt)
            (slots.trans_lt (slot_lt ha hx (Nat.lt_succ_self _)))
        rcases first.lt_or_eq with earlier | eq
        · exact prev _ earlier hu localU tail rfl
        exact lower _ second hu localU tail eq rfl
      refine sync_ready before emb h seat tag ?_ ?_ st.pending
      · intro u _ hc su
        obtain ⟨j,tg,eq,_⟩ := matching seat su hc small tag
        exact ⟨j,true,tg,eq⟩
      intro u hu hc su j w tg eq v hv sw d y x hy hp slots k lt tail
      obtain ⟨j',tg',eq',sync⟩ := matching seat su hc small tag
      obtain rfl := tg.unique tg' (eq.trans eq'.symm)
      have localU := cut.group h ok seat small tag u hu hc su _ tg' eq'
      obtain ⟨pc,ha⟩ := tg'.2
      have localV := cut.same hu localU ha rfl v hv sw d y x hy hp slots k lt
      have first : (marks D v (k+1)).length < m := by
        apply lt_of_le_of_lt (marks_mono (D:=D) (t:=v) lt)
        rw [← marks_eq sw slots.symm,sync,← eqM]
        exact Marks.lt tag small (Nat.lt_succ_self _)
      exact prev _ first hv localV tail rfl

include before emb in
theorem Cut.passed (cut : Cut D region) (poll : Polls σ D pos region)
    (h : Active D t) (all : ∀ j < i, region t j) : Passed σ D pos t i :=
  fun j lt => cut.no_stop before emb poll h (all j lt)

end Lachesis.Backward.Main.Forward
#print axioms Lachesis.Backward.Main.Forward.Cut.passed
