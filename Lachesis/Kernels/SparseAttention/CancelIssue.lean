import Kernels.SparseAttention.CancelRules
import Kernels.SparseAttention.CancelCounts
import Kernels.SparseAttention.CancelCause

/-! # Exactly one write and one completion per issued request -/

namespace Lachesis.SparseAttention.CLC.Clock
open Front Shield Exec

variable {k : KLaunch} {d : KDecoded} {t u : Thread k} {H : History k d}
  {start : Thread k → Nat} {C : Clock H start} {i j n p m c x x' : Nat} {a s s' e w w' q : H.E}
  {v : Val}

structure Request (C : Clock H start) (t : Thread k) (i n x : Nat) (s : H.E) : Prop where
  hit : C.Hit t i n 2
  hw : t.2.val = 296
  issue : H.X.ev s = .own t (t,i) 0 (.issue (.tryCancel x))

theorem Request.rec_ (h : C.Request t i n x s) :
    ∃ v, (H.runs t)[i]? = some (askRec t.1 x v) := by
  obtain ⟨_,hr,hm⟩ := h.hit.rec_
  cases hm
  obtain ⟨_,j,he,hj⟩ := H.own h.issue
  cases he
  rw [own_at hr] at hj
  rcases j with _ | j <;> simp [askRec] at hj
  subst x
  exact ⟨_,hr⟩

theorem Request.answer (h : C.Request t i n x s) :
    (answers k H.runs t.1)[n]? = some x ∧ x < 2^128 := by
  obtain ⟨_,hr⟩ := h.rec_
  exact h.hit.answer h.hw hr rfl

theorem Request.eq (h : C.Request t i n x s) (h' : C.Request u j n x' s')
    (hc : t.1.val = u.1.val) : s = s' ∧ x = x' := by
  obtain rfl : t = u := Prod.ext (Fin.ext hc) (Fin.ext (h.hw.trans h'.hw.symm))
  obtain rfl := h.hit.unique h'.hit
  obtain ⟨_,hr⟩ := h.rec_
  exact ⟨one_own h.issue h'.issue hr ⟨_,rfl⟩,
    Option.some.inj (h.answer.1.symm.trans h'.answer.1)⟩

theorem Request.written (h : C.Request t i n x s) :
    ∃ w, Written H.X t.1 x s w := by
  obtain ⟨v,hr⟩ := h.rec_
  obtain ⟨w,s',b,hw,hs,name,hm⟩ := H.units h.issue (u := 0) (i := 0)
    (b := ⟨smBytesAt t.1 230688 16,.write .weak x⟩)
    (x := .issue (.tryCancel x)) hr rfl (by rw [own_at hr]; rfl)
  obtain rfl := one_own h.issue hs hr ⟨_,rfl⟩
  have hb : renamed (H := H) b ⟨smBytesAt t.1 230688 16,.write .weak x⟩ :=
    ⟨name,t,i,0,hm⟩
  rw [hb.write] at hw
  exact ⟨w,⟨_,_,h.issue⟩,hw⟩

theorem Request.once (h : C.Request t i n x s)
    (hw : Written H.X t.1 x s w) (hw' : Written H.X t.1 x s w') : w = w' := by
  obtain ⟨_,hr⟩ := h.rec_
  exact one_unit hw.write hw'.write h.issue hr rfl

theorem writer (C : Clock H start) (hw : H.X.Writes w) (hn : ¬H.X.IsInit w)
    (hp : 230688 ≤ p ∧ p < 230704) (hl : H.X.In w (sm c p)) :
    ∃ (u : Thread k) (i n x : Nat) (s : H.E), u.1.val = c ∧ C.Request u i n x s ∧
      Written H.X c x s w := by
  obtain ⟨u,i,h⟩ := C.contact hn (.inl hw) (.inr hp) hl
  have bad {b} (he : H.X.fp w = mb u.1 (offset b)) : False := by
    rw [Exec.In,he,mb,mem_word] at hl
    cases b <;> simp only [offset] at hl <;> omega
  cases h with
  | init h => exact (bad h.fp).elim
  | seat h => exact (bad h.fp).elim
  | wait _ he => simp [Writes,Exec.acc?,he,waited,Op.writes] at hw
  | look _ he => simp [Writes,Exec.acc?,he,tested,Op.writes] at hw
  | tell _ _ he => simp [Writes,Exec.acc?,he,loaded,Op.writes] at hw
  | @put n x s h ht hs he =>
    have fp : H.X.fp w = smBytesAt u.1 230688 16 := by simp [Exec.fp,he,asked]
    rw [Exec.In,fp,mem_word] at hl
    obtain ⟨rfl,_⟩ := hl
    exact ⟨u,i,n,x,s,rfl,⟨h,ht,hs⟩,⟨_,_,hs⟩,he⟩

theorem read_hit (C : Clock H start) (he : H.X.ev e = .own t (t,i) 0 (loaded t.1 v)) :
    ∃ n, C.Hit t i n 5 ∧ Reader t := by
  have mem : sm t.1 230688 ∈ smBytesAt t.1 230688 16 := mem_word.mpr ⟨rfl,by decide⟩
  have hc := C.own_contact (z := ⟨_,.read .weak .ret v⟩) he (.inr (by decide)) mem
  cases hc with
  | @init b h => have hh := h.ev; rw [he] at hh; cases b <;> cases hh
  | seat h =>
    cases h with
    | pledge _ _ h | note _ _ h | signal _ _ _ h => rw [he] at h; cases h
  | @wait b _ _ _ h | @look b _ _ _ h => rw [he] at h; cases b <;> cases h
  | put _ _ _ h => rw [he] at h; cases h
  | tell hh ht _ => exact ⟨_,hh,ht⟩

end Lachesis.SparseAttention.CLC.Clock
