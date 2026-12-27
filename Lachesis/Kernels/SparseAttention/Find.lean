import Kernels.SparseAttention.Notices

/-! # Locating the specified prologue record -/

namespace Lachesis.SparseAttention.History
open Front Warp

variable {k : KLaunch} {d : KDecoded} {t : Thread k} {H : History k d}
    {i j n m pc arg : Nat} {r : Rec} {a : Action} {q : Tree}
    {next : Told → Pick → Tree} {xs : List Rec}

structure Target (H : History k d) (t : Thread k) (n : Nat) (r : Rec) : Prop where
  past : H.Past t n
  early : n < H.start t
  at_ : (H.runs t)[n]? = some r
  hit : ¬Quiet r

theorem Target.visible (h : H.Target t n r) : r ≠ ⟨[],[]⟩ :=
  fun he => h.hit (he.symm ▸ Quiet.empty)

structure Find (H : History k d) (t : Thread k) (n m : Nat) (xs : List Rec) (q : Tree) : Prop where
  fromCursor : ∃ i ≤ n, H.Cursor t i m q ∧ H.notices t i = xs

theorem find_initial (H : History k d) (t : Thread k) (n : Nat) :
    H.Find t n 0 [] (Tree.program t (tasks k H.runs t.1)) :=
  ⟨0,Nat.zero_le _,H.program t,H.notices_zero t⟩

theorem Find.action (h : H.Find t n m xs (.ask a next)) (goal : H.Target t n r) :
    ∃ j ≤ n, ∃ x : Tree.Item, H.notices t j = xs ∧ (H.runs t)[j]? = some x.recd ∧
      x.AtNode m a x.recd ∧
      (x.Good → H.Cursor t (j+1) (m+a.meets) (next x.told x.pick)) := by
  obtain ⟨i,le,hc,e⟩ := h.fromCursor
  obtain ⟨j,x,lt,hi,sil,_,hj,hx,after⟩ := hc.seek le goal.at_ goal.visible
  exact ⟨j,hi,x,(notices_skip lt sil).trans e,hj,hx,after⟩

theorem Find.through (h : H.Find t n m xs (.ask a next)) (goal : H.Target t n r)
    (off : ∀ {x : Tree.Item}, x.AtNode m a x.recd → Quiet x.recd)
    (safe : ∀ {j x}, (H.runs t)[j]? = some (Tree.Item.recd x) → x.AtNode m a x.recd →
      H.Here t j → x.Good ∧ next x.told x.pick = q) :
    H.Find t n (m+a.meets) xs q := by
  obtain ⟨j,le,x,e,hj,hx,after⟩ := h.action goal
  have mute := off hx
  have lt : j < n := by
    rcases le.lt_or_eq with lt|rfl
    · exact lt
    obtain rfl := Option.some.inj (goal.at_.symm.trans hj)
    exact (goal.hit mute).elim
  obtain ⟨hg,eq⟩ := safe hj hx (goal.past j lt)
  exact ⟨_,lt,eq ▸ after hg,(notices_same hj mute).trans e⟩

theorem Target.begin (goal : H.Target t n r) :
    H.Find t n 2 [] (Tree.prepare t (H.launch t)) := by
  have h := H.find_initial t n
  change H.Find t n 0 [] (Tree.prologue t (H.work t)) at h
  rw [Tree.prologue,Nat.mod_eq_of_lt ((H.setup.warp t).trans (by decide)),
    Nat.mod_eq_of_lt (show t.2.val/128 < 2^32 by have := H.setup.thread t; omega)] at h
  have one : H.Find t n 1 [] (Tree.shfl t 7 (t.2.val/128) (t.2.val/128)
      (Tree.prepare t (H.launch t))) := by
    refine h.through goal ?_ ?_
    · intro x hx
      rw [hx.2.2.2]
      exact Quiet.meeting Quiet.empty
    · intro i x hr hx here
      exact ⟨clean_shuffle (H.firstOffers t) hr hx here,rfl⟩
  refine one.through goal ?_ ?_
  · intro x hx
    rw [hx.2.2.2]
    exact Quiet.meeting Quiet.empty
  · intro i x hr hx here
    exact ⟨clean_shuffle (H.secondOffers t) hr hx here,rfl⟩

end Lachesis.SparseAttention.History
