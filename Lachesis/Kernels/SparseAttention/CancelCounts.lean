import Kernels.SparseAttention.CancelMarks
import Kernels.SparseAttention.CancelTask

/-! # Matching the rounds of a reader and the scheduler

A reader has executed one load per acknowledged response, plus one
after a load and before the corresponding acknowledgment. Similarly
the scheduler has issued once per round, beginning at its third action. -/

namespace Lachesis.SparseAttention.CLC
open Front Shield

variable {k : KLaunch} {d : KDecoded} {t : Thread k} {H : History k d}
    {start : Thread k → Nat} {i j n p m c l : Nat} {r : Rec}

def receipt (c : Nat) (r : Rec) : Bool :=
  match r.own with
  | [[.acc ⟨fp,.read .weak .ret _⟩]] => fp == smBytesAt c 230688 16
  | _ => false

theorem receipt_load (v : Val) : receipt c (toldRec c v) = true := by
  simp [receipt,toldRec]

theorem no_receipt (h : ∀ st ∈ r.own, ∀ a, Ev.acc a ∈ st →
    ∀ l ∈ a.fp, ∀ c p, l = sm c p → ¬Protected p) : receipt c r = false := by
  unfold receipt
  split
  · rename_i fp v he
    by_contra hne
    have hfp : fp = smBytesAt c 230688 16 := beq_iff_eq.mp (by simpa using hne)
    subst fp
    have mem : sm c 230688 ∈ smBytesAt c 230688 16 :=
      List.mem_map.mpr ⟨0,List.mem_range.mpr (by decide),rfl⟩
    exact h _ (by rw [he]; exact .head _) _ (.head _) _ mem c 230688 rfl (.inr (by decide))
  · rfl

private theorem no_ask (h : r.NoCancel) : (askOf r).isSome = false := by
  cases hx : askOf r with
  | none => rfl
  | some raw => exact (h _ (by rw [SparseAttention.asked hx]; exact .head _) raw (.head _)).elim

private theorem tick {n' p' : Nat} (hl : Letter t n p r n' p') :
    (7*n+p+1)/7 + (if receipt t.1 r then 1 else 0) = (7*n'+p'+1)/7 ∧
    (t.2.val = 296 →
      (7*n+p+4)/7 + (if (askOf r).isSome then 1 else 0) = (7*n'+p'+4)/7) := by
  cases hl with
  | other h hc =>
    rw [no_receipt (fun st hs a ha l hl c p he => ((h.own st hs a ha l hl).1 c p he).1),no_ask hc]
    exact ⟨rfl,fun _ => rfl⟩
  | @told v _ =>
    rw [receipt_load, show (askOf (toldRec t.1 v)).isSome = false from rfl]
    simp only [↓reduceIte,Bool.false_eq_true]
    omega
  | wait _ hp =>
    rw [hp]
    simp only [receipt,waitRec,askOf,Option.isSome_none,Bool.false_eq_true,↓reduceIte]
    split_ifs <;> omega
  | ready | fence | ask | pledge | note =>
    simp only [receipt,askOf,waitRec,fenceRec,askRec,arriveRec,Option.isSome_some,Option.isSome_none,
      Bool.false_eq_true,↓reduceIte]
    omega

namespace Clock
variable {C : Clock H start}

theorem Site.counts (h : C.Site t i) :
    ((H.runs t).take i).countP (receipt t.1) = (C.now t i + 1)/7 ∧
    (t.2.val = 296 → ((H.runs t).take i).countP (fun r => (askOf r).isSome) =
      (C.now t i + 4)/7) := by
  have hi := h.le
  induction i,hi using Nat.le_induction with
  | base =>
    have pre {r : Rec} (hr : r ∈ (H.runs t).take (start t)) :
        receipt t.1 r = false ∧ (askOf r).isSome = false := by
      obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hr
      have lt := (List.getElem?_eq_some_iff.mp hj).1
      rw [List.length_take] at lt
      rw [List.getElem?_take_of_lt (by omega)] at hj
      obtain ⟨hc,hp⟩ := C.pre (h.past.mono (by omega)) (by omega) hj
      refine ⟨?_,no_ask hc⟩
      rcases hp with hu|⟨_,rfl⟩
      · exact no_receipt (by rintro st hs a ha _ hl c p rfl; exact hu.1 st hs a ha c p hl)
      rfl
    rw [now,C.zero]
    constructor
    · exact List.countP_eq_zero.mpr (fun r hr => by simp [(pre hr).1])
    · exact fun _ => List.countP_eq_zero.mpr (fun r hr => by simp [(pre hr).2])
  | succ i hi ih =>
    have h' := h.prev hi (Nat.le_succ i)
    obtain ⟨ha,hb⟩ := ih h'
    have ht := tick (h'.step (List.getElem?_eq_getElem h'.lt))
    rw [List.take_succ_eq_append_getElem h'.lt,List.countP_append,List.countP_append,ha]
    simp only [List.countP_cons,List.countP_nil,zero_add]
    exact ⟨ht.1,fun hw => by rw [hb hw]; exact ht.2 hw⟩

theorem Hit.receipts (h : C.Hit t i n 5) :
    ((H.runs t).take i).countP (receipt t.1) = n := by
  rw [h.toSite.counts.1,h.last (by decide)]; omega

theorem Hit.answer {raw : Nat} (h : C.Hit t i n 2) (hw : t.2.val = 296)
    (hr : (H.runs t)[i]? = some r) (ha : askOf r = some raw) :
    (answers k H.runs t.1)[n]? = some raw ∧ raw < 2^128 := by
  have hov := h.toSite.counts.2 hw
  rw [h.last (by decide)] at hov
  have ord : ((H.runs t).take i).countP (fun r => (askOf r).isSome) = n := by omega
  have han := request_at hr ha
  rw [ord] at han
  have hs : H.setup.scheduler t.1 = t :=
    Prod.ext rfl (Fin.ext (show 296 = t.2.val from hw.symm))
  rw [H.setup.answers_eq,hs]
  refine ⟨han,?_⟩
  have ok : (clcAnswer k.clusters raw).isSome :=
    H.issued.2.2.1 t i 0 raw (own_request hr ha)
  by_contra! hn
  simp only [clcAnswer,hn,↓reduceIte,Option.isSome_none] at ok
  cases ok

end Clock
end Lachesis.SparseAttention.CLC
