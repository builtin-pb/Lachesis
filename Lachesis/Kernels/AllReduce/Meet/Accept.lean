import Kernels.AllReduce.Meet.Sites

/-! # When each offer comes from its prescribed site, a meeting cannot be refused

A shuffle may still lack an operand at an incomplete meeting. It then waits at the instance before the failure. This lemma rules out just the two-stage record with no wait. -/

namespace Lachesis.AllReduce.Meet
open Front Warp

variable {env : Env Reg Location} {s z : TState Reg} {l : Location} {o : Offer} {ins : Offers}

theorem all_offers {p : Offer → Bool} (h : ∀ i x, ins i = some x → p x = true) :
    ins.all p = true := by
  apply List.all_eq_true.mpr
  intro i _
  cases he : ins i with
  | none => rfl
  | some x => exact h i x he

private theorem accepted {op : Instr Reg} {x : Nat} {ord ok : Bool} {u : Told} {c : Pick}
    {rest : List (List (Ev Location))} {post : Option (TState Reg)}
    (hs : meetStep env s op x ord u c rest post ok = some (refused l o ins,z))
    (test : u.ins = ins → x = o.arg → (MeetOk s u.ins && ok) = true) : False := by
  obtain ⟨-,h,-⟩ := meetStep_read hs
  by_cases yes : (MeetOk s u.ins && ok) = true
  · simp only [yes,↓reduceIte] at h
    split at h <;> simp [refused,syncEvs,StepOut.fail] at h
  · simp only [ite_eq_right yes] at h
    change (⟨[[meetEv env s (op.maskAt env s) x u.ins],[.fail]],[]⟩ : Record) = _ at h
    simp only [refused,meetEv,StepOut.mk.injEq,List.cons.injEq,Ev.meet.injEq,and_true] at h
    obtain ⟨_,eq,hins⟩ := h
    exact yes (test hins (congrArg Offer.arg eq))

private theorem bar {a b : Src Reg} {f : BarForm Reg} {u : Told} {c : Pick}
    (hv : Instr.step env s u c (.bar a b f) = some (refused l o ins,z))
    (hm : MeetOk s ins = true) (ha : ArgOk o.arg ins = true) : False := by
  simp only [Instr.step, Option.bind_eq_bind,Option.bind_eq_some_iff] at hv
  obtain ⟨_,_,_,_,_,_,step⟩ := hv
  split at step <;> simp only [Option.bind_eq_some_iff] at step
  · obtain ⟨_,_,_,_,ok⟩ := step
    exact accepted ok (by intro eq arg; rw [eq,arg,hm,ha]; rfl)
  · obtain ⟨_,_,ok⟩ := step
    exact accepted ok (by intro eq arg; rw [eq,arg,hm,ha]; rfl)

private theorem shfl {md d b a k n mm} {u : Told} {c : Pick}
    (hv : Instr.step env s u c (.shfl md d b a k n mm) = some (refused l o ins,z))
    (hm : MeetOk s ins = true) : False := by
  simp only [Instr.step, Option.bind_eq_bind,Option.bind_eq_some_iff] at hv
  obtain ⟨_,_,_,_,_,_,step⟩ := hv
  exact accepted step (by intro eq _; rw [eq,hm]; rfl)

variable {S : Launches} {C : Calls} {t : S.Thread}

theorem no_refusal (H : History S C) (hn : 8 ≤ t.1.val%16) {m}
    (v : Valid (S.prog.env t) s (refused l o ins) z)
    (exp : Expected (t.2.2.val/32) m o)
    (agree : ∀ i x, ins i = some x → Expected (t.2.2.val/32) m x) : False := by
  obtain ⟨g,op,_,facts⟩ := stepFacts v
  have site0 := (facts.meet l o ins ⟨0,0,rfl⟩).2.2.2.1
  have h := H.norm_text t hn
  have pos := site0.symm.trans exp.2.1
  have ok : MeetOk s ins = true := by
    apply all_offers
    intro i x hx
    exact beq_iff_eq.mpr ((agree _ _ hx).2.1.trans pos.symm)
  have small : m < 12 := exp.1
  have le : Nat.blt (site (t.2.2.val/32) m) Site.normEnd = true := by
    apply Nat.blt_eq.mpr
    unfold site Site.countSync Site.countArrive Site.normEnd Site.warpSums
    split_ifs <;> omega
  rw [Valid,pos,h.code le] at v
  obtain ⟨u,c,step⟩ := v
  by_cases hb : m=0 ∨ m=6
  · have arg : ArgOk o.arg ins = true := by
      apply all_offers
      intro i x hx
      have z := agree _ _ hx
      apply beq_iff_eq.mpr
      rcases hb with a|b
      · exact (z.2.2.1 a).trans (exp.2.2.1 a).symm
      · exact (z.2.2.2 b).trans (exp.2.2.2 b).symm
    rcases hb with rfl|rfl
    · unfold site at step
      by_cases fst : t.2.2.val/32 = 0
      · rw [ite_eq_left rfl,ite_eq_left fst] at step
        exact bar (a := .imm 1) (b := .reg 53) (f := .sync) step ok arg
      · rw [ite_eq_left rfl,ite_eq_right fst] at step
        exact bar (a := .imm 1) (b := .reg 53) (f := .arrive) step ok arg
    · exact bar (a := .imm 0) (b := .imm 0) (f := .sync) step ok arg
  · have code : ∃ d b a k, normText.line (site (t.2.2.val/32) m) =
        (none,.shfl .bfly d b (.reg a) (.imm k) (.imm 31) (.imm full)) := by
      interval_cases m <;> first | exact ⟨_,_,_,_,rfl⟩ | exact (hb (by decide)).elim
    obtain ⟨d,b,a,k,eq⟩ := code
    change Lachesis.step _ s u c (normText.line (site (t.2.2.val/32) m)).1
      (normText.line (site (t.2.2.val/32) m)).2 = some (refused l o ins,z) at step
    rw [eq] at step
    exact shfl (md := .bfly) (d := d) (b := b) (a := .reg a) (k := .imm k) (n := .imm 31)
      (mm := .imm full) step ok

end Lachesis.AllReduce.Meet
