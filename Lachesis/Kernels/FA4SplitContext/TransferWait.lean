import Kernels.FA4SplitContext.TransferLast

/-! # What answers a transaction wait at a stall -/

namespace Lachesis.FA4SplitContext
open Exec

variable {I : Ids} {E : Type} {X : Exec I E} {D : E → Prop}
    {G : Exec I {e // D e}} [DecidableEq {e // D e}]
    {A : Finset {e // D e}} {i : {e // D e}} {c : MbCount}
    {da rd : {e // D e} → Nat} {dt : {e // D e} → Int}

theorem transfer_wait (h : G.Admitted) (word : TxWord G A i c da dt rd)
    {u : Nat}
    (count : (A.filter (rd · = u)).sum da = c.1)
    (bytes : (A.filter (rd · = u)).sum dt = 0)
    (next : ∀ a ∈ A, rd a ≤ u + 1)
    (openNext : (A.filter (rd · = u+1)).sum da ≠ c.1 ∨ (A.filter (rd · = u+1)).sum dt ≠ 0)
    {b : E} {t : I.Th} {r : I.Rec} {k : Nat} {fp : List I.Loc} {sq : Strength Rd}
    {v : Val} {odd : Bool}
    (ev : X.ev b = .own t r k (.acc ⟨fp, .read sq (.wait (.parity odd)) v⟩))
    (same : ∀ l, X.In b l ↔ G.In i l) (parity : odd = (u % 2 == 1)) :
    ¬X.Blocked D G b := by
  obtain ⟨w,_,last⟩ := transfer_last h word count bytes next openNext
  obtain ⟨l,hl⟩ := word.byte
  obtain ⟨hw,wl,top,s,sv,phase⟩ := last l hl
  rintro ⟨_,y,ret,no⟩
  have obj := ret.obj_of (w := w) (l := l) ⟨(same l).2 hl,hw,wl,top⟩ (by rw [sv]; rfl)
  obtain ⟨a,m,⟨bm,ha,am,endA⟩,eq⟩ := ret.object_source obj
  obtain ⟨_,wm,endW,_⟩ := last m ((same m).1 bm)
  have aw : a = w := by
    by_contra ne
    exact (h.wf.co_total _ _ ha hw ⟨m,am,wm⟩ ne).elim (endA w hw wm)
      (endW a ha am)
  subst a
  rw [← eq,sv] at no
  subst odd
  rcases Nat.mod_two_eq_zero_or_one u with hu|hu <;>
    simp [acc?, ev, Op.answers, Op.withVal, Cond.eval, phase, Nat.add_mod, hu] at no

#print axioms transfer_wait
end Lachesis.FA4SplitContext
