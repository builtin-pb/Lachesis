import Kernels.SparseAttention.BankBack
import Kernels.SparseAttention.GuideProgram

/-! # From an arbitrary performed record to the common tick list -/

namespace Lachesis.SparseAttention.Bank
open Front

variable {boot : Prop} {k : KLaunch} {d : KDecoded} {H : History k d} {t : Thread k}
    {i j m n : Nat} {a b : MbOp} {r : Rec} {o c : Nat}
    {rs : List Rec} {ts : List (Option Tree.Item)} {q last : Tree}

theorem Checks.suffix (check : Checks boot H.runs t q)
    (path : (Tree.plan (env k d t)).Path m q rs ts n last) : Checks boot H.runs t last := by
  induction path with
  | nil => exact check
  | skip h _ _ => cases h
  | @does _ _ _ tag _ _ _ _ _ _ h _ ih =>
    cases tag with
    | none => obtain ⟨_,rfl,rfl⟩ := h; exact ih check
    | some x =>
      obtain ⟨_,_,rfl,_,_,rfl,rfl⟩ := h
      cases check with | step _ tail => exact ih (tail _ _)

theorem Clock.tag (C : Clock H) (h : H.AtTick t i a) :
    ∃ r, (H.runs t)[i]? = some r ∧ Tag t.1 a r ∧ Origin H.runs t.1 (some a) r := by
  obtain ⟨ts,m,act,next,x,path,hr,node,tick⟩ := h
  cases (C.packets t).suffix path with
  | step site _ =>
    obtain ⟨packet,origin⟩ := site _ _ _ _ node.2.2.2
    rw [tick] at packet origin
    cases packet with
    | tick tag => exact ⟨_,hr,tag,origin⟩

theorem Clock.hit (C : Clock H) (past : H.Past t i) (hr : (H.runs t)[i]? = some r)
    (cell : Cell o) (ht : Touch r (sm c o)) :
    (∃ w, r = History.fresh t.1 w) ∨ ∃ a, H.AtTick t i a ∧ Tag t.1 a r := by
  obtain ⟨cs,script⟩ := H.scripts t
  obtain ⟨ts,m,act,next,x,path,node⟩ := script.locate past hr (by rintro rfl; simp [Touch] at ht)
  obtain rfl := node.2.2.1.symm
  cases (C.packets t).suffix path with
  | step site _ =>
    have pkt := (site _ _ _ _ node.2.2.2).1
    rcases pkt.touch cell ht with ⟨w,_,e⟩ | ⟨op,tick,tag⟩
    · exact .inl ⟨w,e⟩
    · exact .inr ⟨_,⟨_,_,_,_,_,path,hr,node,tick⟩,tag⟩

theorem Clock.same (C : Clock H) (h : H.AtTick t i a) (h' : H.AtTick t i b)
    (ca : Cell a.offset) (cb : Cell b.offset) : a = b :=
  Option.some.inj ((C.at_line h ca).symm.trans (C.at_line h' cb))

theorem Clock.before (C : Clock H) (h : H.AtTick t i a) (cell : Cell a.offset) (lt : i < j) :
    place H t i < place H t j := by
  classical
  obtain ⟨r,hr,tag,_⟩ := C.tag h
  have yes : keptRec t.1 r = true :=
    decide_eq_true (show Mark t.1 r from ⟨⟨_,cell,tag.visible⟩,tag.old⟩)
  have sub := List.take_prefix (i+1) ((H.runs t).take j)
  rw [List.take_take,min_eq_left lt] at sub
  obtain ⟨tail,eq⟩ := sub
  rw [place,place,← eq,List.countP_append,List.take_add_one,hr,List.countP_append]
  simp [yes]
  omega

theorem Clock.index (C : Clock H) (h : H.AtTick t i a) (h' : H.AtTick t j a)
    (ca : Cell a.offset) (eq : place H t i = place H t j) : i = j := by
  rcases lt_trichotomy i j with lt|e|lt
  · exact (eq.not_lt (C.before h ca lt)).elim
  · exact e
  · exact (eq.symm.not_lt (C.before h' ca lt)).elim

theorem Clock.prev (C : Clock H) (h : H.AtTick t i a) (ha : Cell a.offset)
    (ord : ∀ j : Nat, (line H t)[j]? = some a → ∃ l < j, (line H t)[l]? = some b) :
    ∃ l < i, H.AtTick t l b := by
  obtain ⟨j,lt,at_⟩ := ord _ (C.at_line h ha)
  obtain ⟨_,_,_,_,_,path,_⟩ := h
  exact C.earlier path lt at_

end Lachesis.SparseAttention.Bank
