import Kernels.SparseAttention.AnswerHit
import Kernels.SparseAttention.BankReady

namespace Lachesis.SparseAttention.CLC.Clock
open Front Progress Shield Exec

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t : Thread k}
  {i n p x : Nat} {C : Clock H H.start} {b : Bool} {v : Val}

theorem supplied_signal (hw : t.2.val = 296) (h : C.Hit t i n 2)
    (here : H.Here t i) (hr : (H.runs t)[i]? = some (askRec t.1 x v)) :
    ∃ e, C.Seat t i n e false 1 := by
  obtain ⟨s,hs⟩ := here i le_rfl (p := 0) (q := 0) (z := .issue (.tryCancel x))
    (by rw [own_at hr]; rfl)
  obtain ⟨e,s',a,he,hs',name,hm⟩ := H.units hs (u := 0) (i := 1)
    (b := .signal (mb t.1 229624) (.mb 0 (-16)) v)
    (x := .issue (.tryCancel x)) hr rfl (by rw [own_at hr]; rfl)
  have ha : renamed (H := H) a (.signal (mb t.1 229624) (.mb 0 (-16)) v) :=
    ⟨name,t,i,0,hm⟩
  rw [ha.signal] at he
  exact ⟨e,.signal hw h hs' he⟩


theorem supplied (C : Clock H H.start) (here : H.Here t i)
    (tick : H.AtTick t i (.arrive (offset b) n p)) :
    ∃ e, C.Seat t i n e b p := by
  obtain ⟨r,m,l,hr,tag,hit,hm,num⟩ := C.marked (here.past.mono (by omega)) tick
    (by cases b <;> simp [MbOp.offset,offset])
  cases b <;> simp only [offset] at tag num
  · cases tag with
    | @arrive _ _ _ v _ seat =>
      cases hm with
      | pledge hw =>
        have e : p = 0 := seat (by decide)
        subst p
        simp [Numbered] at num
        obtain rfl := num.1
        obtain ⟨a,ha⟩ := here i le_rfl (p := 0) (q := 0)
          (z := arrival t.1 229624 16 v) (by rw [own_at hr]; rfl)
        exact ⟨a,.pledge hw hit ha⟩
    | request =>
      cases hm with
      | ask hw =>
        simp [Numbered] at num
        obtain rfl := num.1
        exact supplied_signal hw hit here hr
    | _ => omega
  · cases tag with
    | @arrive _ _ _ v _ seat =>
      cases hm with
      | note ht =>
        simp [Numbered] at num
        obtain ⟨rfl,rfl⟩ := num
        obtain ⟨a,ha⟩ := here i le_rfl (p := 0) (q := 0)
          (z := arrival t.1 229632 0 v) (by rw [own_at hr]; rfl)
        exact ⟨a,.note ht hit ha⟩
    | _ => omega

