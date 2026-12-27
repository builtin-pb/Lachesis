import Kernels.SparseAttention.AnswerCount

namespace Lachesis.SparseAttention.CLC
open Front Shield

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t : Thread k}
    {i n p c : Nat} {r : Rec} {C : Clock H H.start}

private theorem quiet (h : ∀ st ∈ r.own, ∀ a, Ev.acc a ∈ st →
    ∀ l ∈ a.fp, ∀ c p, l = sm c p → ¬Protected p) : heard c r = false := by
  apply not_heard
  rintro ⟨n,x,y,rfl⟩
  have mem : sm c 229624 ∈ mb c 229624 := by rw [mb,mem_word]; omega
  exact h _ (.head _) _ (.head _) _ mem c _ rfl (.inl (by decide))

private theorem advance {n' p' : Nat} (hl : Letter t n p r n' p') :
    (7*n+p+2)/7 + (if heard t.1 r then 1 else 0) = (7*n'+p'+2)/7 := by
  cases hl with
  | other h _ =>
    rw [quiet (fun st hs a ha l hl c p he => ((h.own st hs a ha l hl).1 c p he).1)]
    rfl
  | wait _ hp =>
    rw [heard_wait,hp]
    simp only [beq_self_eq_true,↓reduceIte]
    split_ifs <;> omega
  | ready => rw [heard_wait];simp;omega
  | _ =>
    rw [not_heard (by simp [Heard,arriveRec,toldRec,askRec,fenceRec,waitRec])]
    simp only [Bool.false_eq_true,↓reduceIte]
    omega

theorem Clock.Site.heard (h : C.Site t i) :
    ((H.runs t).take i).countP (CLC.heard t.1) = (C.now t i + 2)/7 := by
  have hi := h.le
  induction i,hi using Nat.le_induction with
  | base =>
    rw [Clock.now,C.zero]
    apply List.countP_eq_zero.mpr
    intro r hr
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hr
    have lt := (List.getElem?_eq_some_iff.mp hj).1
    rw [List.length_take] at lt
    rw [List.getElem?_take_of_lt (by omega)] at hj
    obtain ⟨_,hp⟩ := C.pre (h.past.mono (by omega)) (by omega) hj
    suffices CLC.heard t.1 r = false by simp [this]
    rcases hp with hu|⟨_,rfl⟩
    · exact quiet (by rintro st hs a ha _ hl c p rfl; exact hu.1 st hs a ha c p hl)
    exact not_heard (by simp [Heard,initRec,waitRec])
  | succ i hi ih =>
    have h' := h.prev hi (Nat.le_succ i)
    have ht := advance (h'.step (List.getElem?_eq_getElem h'.lt))
    rw [List.take_succ_eq_append_getElem h'.lt,List.countP_append,ih h']
    simpa only [Clock.now,List.countP_cons,List.countP_nil,zero_add] using ht

end Lachesis.SparseAttention.CLC
