import Kernels.SparseAttention.BankUpper
import Kernels.SparseAttention.CancelRules
import Kernels.FA4Causal.Ring.Window
import Kernels.SparseAttention.Secure

/-! # Isolation of the response and its two barriers, including matrix reads -/

namespace Lachesis.SparseAttention.CLC.Clock
open Front Exec Shield

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t : Thread k} {C : Clock H H.start}
  {o c i p n : Nat} {a : MbOp} {tick : Option MbOp} {r : Rec} {e : H.E} {b : Bool}

private theorem writes {st} {z : Access Loc Nat .unit}
    (pkt : Bank.Packet True t tick r) (hs : st ∈ r.unit) (ha : z ∈ st)
    (hl : sm c o ∈ z.fp) (lo : 229376 ≤ o) : z.op.writes = true := by
  cases pkt with
  | idle h => exact (Nat.not_lt.mpr lo (Bank.Clean.low (h.unit _ hs _ ha) hl)).elim
  | tick tag =>
    cases tag with
    | wait | arrive | complete => cases hs
    | tile _ _ _ read _ _ =>
      unfold tileRec at hs
      split at hs <;> simp at hs <;> subst st <;> simp at ha
      · rcases ha with rfl|rfl|rfl
        · exact (Nat.not_lt.mpr lo (read.low hl)).elim
        all_goals rfl
      · rcases ha with rfl|rfl|rfl|rfl
        · exact (Nat.not_lt.mpr lo (read.low hl)).elim
        all_goals rfl
    | request =>
      simp [askRec] at hs
      subst st
      simp at ha
      rcases ha with rfl|rfl <;> rfl
    | _ => simp at hs;subst st;simp at ha;subst z;rfl
  | _ => cases hs


theorem touched (C : Clock H H.start) (ni : ¬H.X.IsInit e) (hm : H.X.IsMemOp e)
    (hp : Shield.Protected o) (hl : H.X.In e (sm c o)) : ∃ t i, C.Contact t i e := by
  obtain ⟨t,i,r,tick,_,pkt,occ,_⟩ := Bank.accessible ni hm hl
  cases occ with
  | own he _ =>
    exact ⟨_,_,C.own_contact he hp (by simpa [Exec.In,Exec.fp,he,Ev.fp] using hl)⟩
  | @unit s y a u j z he _ hz eq =>
    obtain ⟨st,hs,ha⟩ := Option.bind_eq_some_iff.mp hz
    have mem : sm c o ∈ a.fp := by simpa [Exec.In,Exec.fp,he] using hl
    apply C.unit_contact he _ hp mem
    rw [eq.fp.1] at mem
    rw [eq.fp.2.1]
    exact writes pkt (List.mem_of_getElem? hs) (List.mem_of_getElem? ha) mem
      (by unfold Shield.Protected at hp; omega)

theorem on_barrier (C : Clock H H.start) (ni : ¬H.X.IsInit e) (hm : H.X.IsMemOp e)
    (hp : offset b ≤ o ∧ o < offset b+8) (hl : H.X.In e (sm c o)) :
    ∃ t i, t.1.val = c ∧ C.OnWord b t i e := by
  have protected_ : Shield.Protected o := .inl (by cases b <;> simp only [offset] at hp <;> omega)
  obtain ⟨t,i,h⟩ := C.touched ni hm protected_ hl
  refine C.on_word ni ?_ hp hl
  cases h with
  | init h => exact .inl (by simp [Writes,Exec.acc?,h.ev,Op.writes])
  | seat h => exact .inr (.inl h.obj)

  | look _ he | wait _ he =>
    exact .inr (.inl (by simp [Exec.obj,Exec.acc?,he,tested,waited,Op.obj,Cond.obj]))
  | tell _ _ he =>
    simp [Exec.In,Exec.fp,he,loaded,Ev.fp,mem_word] at hl
    cases b <;> simp only [offset] at hp <;> omega
  | put _ _ _ he => exact .inl (by simp [Writes,Exec.acc?,he,asked,Op.writes])

end Lachesis.SparseAttention.CLC.Clock

