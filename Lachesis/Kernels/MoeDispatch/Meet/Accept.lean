import Kernels.MoeDispatch.Meeting
import Kernels.MoeDispatch.Bar.Shape
import Proofs.Kit.Warp.LaneStep

/-! # Meeting refusals require incompatible offers

Every CTA barrier in the six programs uses immediate barrier zero.
The votes, shuffle and warp barrier only test site agreement. -/

namespace Lachesis.Dispatch.Meet
open Front Warp

variable {env : Env Reg Location} {s z : TState Reg} {l : Location} {o : Offer} {ins : Offers}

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

variable {S : Launches} {C : Calls} {H : History S C} {t : S.Thread}

def IsBar (t : S.Thread) (pc : Nat) : Prop :=
  (S.prog.env t).code[pc]? = some (none,.bar (.imm 0) (.imm 0) .sync)

def Compatible (t : S.Thread) (pc : Nat) (o : Offer) : Prop :=
  o.site = pc ∧ (IsBar (S := S) t pc → o.arg = 0)

theorem no_refusal (H : History S C) {pc : Nat}
    (v : Valid (S.prog.env t) s (refused l o ins) z)
    (exp : Compatible (S := S) t pc o)
    (agree : ∀ i x, ins i = some x → Compatible (S := S) t pc x) : False := by
  obtain ⟨g,op,line,facts⟩ := stepFacts v
  obtain ⟨mask,on_,_,site,_,_⟩ := facts.meet l o ins ⟨0,0,rfl⟩
  have pos := site.symm.trans exp.1
  have ok : MeetOk s ins = true :=
    all_offers fun i x hx => beq_iff_eq.mpr ((agree _ _ hx).1.trans pos.symm)
  rw [Valid,line] at v
  obtain ⟨u,c,step⟩ := v
  simp only [Lachesis.step,on_,Option.bind_eq_bind,Option.bind_some,↓reduceIte] at step
  rcases Bar.line H line with same|ordinary
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
    have hb : IsBar (S := S) t pc := by rw [IsBar,← pos]; exact line
    exact bar step ok (all_offers fun i x hx =>
      beq_iff_eq.mpr (((agree _ _ hx).2 hb).trans (exp.2 hb).symm))
  cases op <;> try contradiction
  case shfl => exact shfl step ok
  case vote =>
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at step
    obtain ⟨_,_,step⟩ := step
    exact accepted step (by intro eq _; rw [eq,ok]; rfl)
  case barWarp =>
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at step
    obtain ⟨_,_,_,_,step⟩ := step
    exact accepted step (by intro eq _; rw [eq,ok]; rfl)

end Lachesis.Dispatch.Meet
#print axioms Lachesis.Dispatch.Meet.no_refusal
