import Kernels.SparseAttention.BankRules
import Kernels.SparseAttention.CancelCounts

/-! # Counting the scheduler's reply waits in an instruction prefix -/

namespace Lachesis.SparseAttention.CLC
open Front Progress Shield

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t : Thread k}
    {i m n c : Nat} {r : Rec} {pt : Option Point} {a : Action} {op : MbOp}

def Heard (c : Nat) (r : Rec) := ∃ p x y, r = waitRec c 229624 p x y

noncomputable def heard (c : Nat) (r : Rec) := open Classical in decide (Heard c r)

def response : MbOp → Bool
  | .wait o _ => o == 229624
  | _ => false

theorem heard_wait {o p : Nat} {x y : Val} :
    heard c (waitRec c o p x y) = (o == 229624) := by
  classical
  apply Bool.eq_iff_iff.mpr
  rw [heard,decide_eq_true_eq,beq_iff_eq]
  constructor
  · rintro ⟨_,_,_,he⟩
    have eq : mb c o = mb c 229624 := by
      simp only [waitRec,StepOut.mk.injEq,List.cons.injEq,Ev.acc.injEq,Access.mk.injEq] at he
      exact he.1.1.1.1
    have near : sm c o ∈ mb c 229624 := by rw [← eq,mb,mem_word];omega
    have far : sm c 229624 ∈ mb c o := by rw [eq,mb,mem_word];omega
    exact le_antisymm (mem_word.mp far).2.1 (mem_word.mp near).2.1
  · rintro rfl
    exact ⟨p,x,y,rfl⟩

theorem not_heard (h : ¬Heard c r) : heard c r = false := by
  classical
  simp [heard,h]

private theorem dry (h : Dry r) : heard c r = false := by
  apply not_heard
  rintro ⟨p,x,y,rfl⟩
  exact h.off (p := 1) (j := 0)
    (y := ⟨mb c 229624,.read (.strong .acquire .cta) (.wait (.parity (p%2 == 0))) y⟩)
    ⟨rfl,rfl⟩

private theorem emit (h : Emission t m r (pt.map Point.kind)) :
    heard t.1 r = ((pt.map Point.kind).bind Kind.op).any response := by
  cases pt with
  | none => exact dry h
  | some z =>
    rcases z with ⟨_,knd⟩
    cases knd with
    | tick op =>
      cases op with
      | arrive => exact dry h
      | wait =>
        obtain ⟨_,_,rfl⟩ := h
        exact heard_wait
    | warp =>
      apply not_heard
      rintro ⟨p,x,y,rfl⟩
      obtain ⟨q,hq,_,_,e,_⟩ := Ordinary.arrives h
      interval_cases q <;> simp [waitRec] at e
    | named =>
      obtain ⟨_,_,rfl⟩ := h
      apply not_heard
      rintro ⟨_,_,_,e⟩
      simp [Named.record,Tree.met,waitRec] at e
    | reserve =>
      obtain ⟨_,_,rfl⟩ := h
      apply not_heard
      rintro ⟨_,_,_,e⟩
      simp [Tree.met,waitRec] at e

theorem past_count {tree last : Tree} {ps : List Point} {rs : List Rec} {ts : List (Option Tree.Item)}
    (course : Course H t m ps tree)
    (path : (Tree.plan (env k d t)).Path m tree rs ts n last)
    (hit : ∀ (j : Nat) r, rs[j]? = some r → (H.runs t)[i+j]? = some r) :
    rs.countP (heard t.1) = (ticks ts).countP response := by
  induction path generalizing ps i with
  | nil => rfl
  | skip h _ _ => cases h
  | @does m q r tg m' q' rs ts n last h _ ih =>
    have step := hit 0 r rfl
    have after : ∀ (j : Nat) r, rs[j]? = some r → (H.runs t)[i+1+j]? = some r := by
      intro j y hj
      rw [show i+1+j = i+(j+1) by omega]
      exact hit (j+1) _ hj
    cases tg with
    | none =>
      obtain ⟨rfl,rfl,rfl⟩ := h
      have z : heard t.1 ⟨[],[]⟩ = false := not_heard (by simp [Heard,waitRec])
      simpa [ticks,List.countP_cons,z] using ih course after
    | some x =>
      obtain ⟨a,child,rfl,node,good,rfl,rfl⟩ := h
      obtain rfl := node.2.2.1.symm
      cases course with
      | step pt rule more =>
        have eq := emit (rule.effect _ _ _ node.2.2.2 (.inl good.1))
        have tail := ih (more _ x step node good) after
        rw [List.countP_cons,tail,eq,← rule.tick]
        unfold ticks
        rw [List.filterMap_cons]
        simp only [Option.bind_some,node.2.1]
        cases a.tick <;> simp [List.countP_cons]

end Lachesis.SparseAttention.CLC
