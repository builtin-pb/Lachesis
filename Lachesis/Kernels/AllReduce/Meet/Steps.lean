import Kernels.AllReduce.Observed
import Proofs.Kit.Warp.LaneStep

/-! # Meeting numbers along issued paths

The count never decreases, even after failure. A meeting increments it. Thus a later record cannot explain an offer at or below the first refused meeting. -/

namespace Lachesis.AllReduce.Meet
open Front Warp

variable {env : Env Reg Location} {s z : TState Reg}
    {r : Record} {l : Location} {o : Offer} {ins : Offers}

private theorem before_valid (h : Valid env s r z) (hm : MeetR r l o ins) :
    ∃ m, l = env.meet m s.meets ∧ z.meets = s.meets+1 := by
  obtain ⟨g,i,_,step⟩ := stepFacts h
  obtain ⟨mask,on_,eq,_⟩ := step.meet _ _ _ hm
  exact ⟨_,eq,step.meets.trans (by rw [ite_eq_left ⟨on_,mask⟩])⟩

private theorem before_fail (hm : MeetR r.fail l o ins) : MeetR r l o ins := by
  obtain ⟨k,i,h⟩ := hm
  by_cases lt : k < r.own.length
  · exact ⟨k,i,by simpa only [StepOut.fail,List.getElem?_append_left lt] using h⟩
  · simp only [StepOut.fail,List.getElem?_append_right (Nat.le_of_not_lt lt)] at h
    cases e : k-r.own.length <;> cases i <;> simp [e] at h

theorem advance (h : Next env s r z) (hm : MeetR r l o ins) :
    ∃ m, l = env.meet m s.meets ∧ z.meets = s.meets+1 := by
  rcases h with h|h
  · exact before_valid h hm
  cases h with
  | error => obtain ⟨_,hs,he⟩ := hm.mem; simp [StepOut.fail] at hs; subst_vars; simp at he
  | unset _ _ _ v _ => have h := before_valid v (before_fail hm); exact h

theorem mono (h : Next env s r z) : s.meets ≤ z.meets := by
  have val {s z : TState Reg} {r} (v : Valid env s r z) : s.meets ≤ z.meets := by
    obtain ⟨g,i,_,step⟩ := stepFacts v
    rw [step.meets]; omega
  rcases h with h|h
  · exact val h
  cases h with
  | error => exact le_rfl
  | unset _ _ _ v _ => have h := val v; exact h

theorem through {rs : List Record} (h : Issues env s rs z) : s.meets ≤ z.meets := by
  induction rs generalizing s with
  | nil => obtain rfl := h; exact le_rfl
  | cons a rs ih =>
    obtain ⟨b,hb,hz⟩ := h
    exact (mono hb).trans (ih hz)

variable {S : Launches} {C : Calls} {H : History S C}
  {t : S.Thread} (P : H.Prefix t)

theorem past {x ins' i k j l'} (hr : (H.runs t)[P.cut]? = some (refused l' o ins))
    (later : P.cut < i) {m mask} (hl : l = (S.prog.env t).meet mask m)
    (hm : ownAt H.runs t i k j = some (.meet l x ins')) : (P.state P.cut).meets < m := by
  obtain ⟨z,post⟩ := P.suffix
  rw [List.drop_eq_getElem_cons (List.getElem?_eq_some_iff.mp hr).1,
    (List.getElem?_eq_some_iff.mp hr).2] at post
  obtain ⟨b,step,rest⟩ := post
  obtain ⟨m₁,eq₁,inc⟩ := advance step (l := l') (o := o) (ins := ins) ⟨0,0,rfl⟩
  obtain ⟨r,hi,hx⟩ := Option.bind_eq_some_iff.mp hm
  have at_ : ((H.runs t).drop (P.cut+1))[i-(P.cut+1)]? = some r := by
    rw [List.getElem?_drop,Nat.add_sub_of_le later]; exact hi
  obtain ⟨a,d,pre,step',-⟩ := issues_at rest at_
  obtain ⟨m₂,eq₂,-⟩ := advance step' (l := l) (o := x) (ins := ins') ⟨k,j,hx⟩
  have le := through pre
  have eq := hl.symm.trans eq₂
  simp only [History.meet,Prod.mk.injEq,Loc.meet.injEq] at eq
  omega

end Lachesis.AllReduce.Meet
