import Kernels.SparseAttention.BankRules

/-! # Reading the last phase of a pipeline barrier in a stalled launch

The analogue of FA4Causal's parity answer for a variable credit list. -/

namespace Lachesis.SparseAttention.Bank
open Front Exec Exec.Ring2

variable {k : KLaunch} {d : KDecoded} {E : Type}
  {X : Exec (ids (Thread k) Nat Nat Loc) E} {D : E → Prop}
  {H : History k d} {t : Thread k} {w : Address} {b : E} {m i : Nat}
  {Y : Exec (ids (Thread k) Nat Nat Loc) {e // D e}}
  {P : Ring2.Plan Address {e // D e}} {z : {e // D e}} {v : Val}

theorem answer (hr : P.Rules Y) (h : Y.Admitted) (hw : P.Word Y w z)
    (ring : ∀ n, (P.mode w n).named = false)
    (hf : ∀ l, X.In b l ↔ Y.In z l)
    (hb : X.ev b = .own t (t,i) 1 (CLC.waited t.1 w.val m v))
    (done : ∀ j, m = j+1 → P.Filled w j) (missing : ¬P.Filled w m) :
    X.AnswersLast Y b := by
  obtain ⟨s,n,S,hl⟩ := hw.last hr h
  have hle := Nat.le_of_not_lt (mt (hl.complete_iff hr hw m).mpr missing)
  have hge : m ≤ n := by
    cases m with
    | zero => exact Nat.zero_le _
    | succ j => exact Nat.succ_le_of_lt ((hl.complete_iff hr hw j).mp (done j rfl))
  have he := Nat.le_antisymm hge hle
  subst n
  obtain ⟨l,hz⟩ := hw.byte
  refine ⟨_, Mode.state_obj (P.mode w m) m S, ⟨s,l,(hf l).mpr hz,hl.writes,(hl.same l).mpr hz,?_⟩,?_,?_⟩
  · intro a ha hal hco
    rcases hl.maximal a ha ⟨l,hal,hz⟩ with rfl | has
    · exact h.wf.co_irrefl _ hco
    exact h.co_cycle hco has
  · intro a j hj ha haj hmax
    have hzj := (hf j).mp hj
    rcases hl.maximal a ha ⟨j,haj,hzj⟩ with rfl | has
    · exact hl.value
    exact (hmax _ hl.writes ((hl.same j).mpr hzj) has).elim
  · have hc := ring m
    cases hm : P.mode w m <;>
      simp [Exec.acc?,hb,CLC.waited,Op.withVal,Op.answers,hm,Mode.named,Mode.state,Cond.eval] at hc ⊢
    all_goals split <;> omega

end Lachesis.SparseAttention.Bank
