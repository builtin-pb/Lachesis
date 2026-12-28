import Kernels.FA4SplitContext.CombineCta

/-! # The transpose has one writer and one overwriter for each word

The weight is written by the very lane that consumed the log, after
that read. It cannot be the read's source.
-/

namespace Lachesis.FA4SplitContext.Combine
open Front Flow Prepare Exec

variable {S : Launches} {c : Call} {p f a : Launched} {t u : S.Thread}
  {H : History c S p f a} {i j k n l m b : Nat} {z : State}
  {r : Dispatch.Record} {R : Replies} {e w : H.E} {v : Val}
  {P : Path H t (trace t c p a b R) z 790}

theorem log_lt (t : S.Thread) (c : Call) (p a : Launched) (b : Nat) :
    (CScan.front t c p a b).length < firstBar t c p a b := by
  simp only [firstBar,early,List.length_append,beginning,List.length_cons]
  omega

theorem before_round (pt : Point P i j) (le : j ≤ firstBar t c p a b) : H.barIndex t i = 0 := by
  by_contra! nz
  obtain ⟨k,lt,⟨pc,m,y,hk⟩,_⟩ := H.barIndex_before t (Nat.pos_of_ne_zero nz)
  obtain ⟨_,_,prior,_⟩ := at_point P (lt.le.trans pt.upper) hk (by simp [Dispatch.Bar.arrival,syncEvs])
  exact (by decide : ¬4 < 4) (before_small prior (((prior.order pt).mp lt).trans_le le) hk)

theorem after_first (ht : t.1.val = 2)
    (lt : firstBar t c p a b < P.done.length) (past : P.along.pos (firstBar t c p a b) < i) :
    0 < H.barIndex t i :=
  (Nat.zero_le _).trans_lt (H.barIndex_lt t (arrival_of ht lt first_index).1 past)

namespace Shared

theorem Writer.after_read (W : Writer H w m n t j r) (hr : (H.runs t)[j]? = some r)
    (pt : Point P i (firstBar t c p a b + 1))
    (lt : firstBar t c p a b < P.done.length) (past : P.along.pos (firstBar t c p a b) < j) :
    i < j := by
  by_contra! le
  obtain ⟨h,x,prior,_⟩ := at_point P (le.trans pt.upper) hr W.event
  have prev := ((Point.order (P:=P) (.inl ⟨lt,rfl⟩) prior).mp past)
  have bound := mt (pt.order prior).mpr le.not_gt
  obtain rfl : h = firstBar t c p a b + 1 := by omega
  obtain ⟨_,rfl⟩ := prior.shape read_index hr
  cases W with
  | own _ mem wr =>
    simp at mem
    subst_vars
    cases wr
  | unit _ _ mem => simp at mem

theorem producer_inj {x y : Nat} (hx : x < 256) (hy : y < 256)
    (eq : producer x = producer y) : x = y := by unfold producer at eq; omega

theorem Writer.read_past (W : Writer H w t.2.1.val n t j r) (hr : (H.runs t)[j]? = some r)
    (pt : Point P i (firstBar t c p a b + 1))
    (ev : H.X.ev e = .own t (t,i) 0 (.acc ⟨logBytes t,.read .weak .ret v⟩))
    (wr : H.X.Writes w) (no : ¬H.X.Cause e w) (lt : firstBar t c p a b < P.done.length)
    (past : P.along.pos (firstBar t c p a b) < j)
    {d : Access Dispatch.Location Empty .thread}
    (event : H.X.ev w = .own t (t,j) k (.acc d)) (dst : d.fp = logBytes t) : False := by
  exact no (H.ok.po_acc_cause (H.po ev event
    (.inl (W.after_read hr pt lt past))) ev event (proxy_own ev)
    (proxy_thread event (.inr (.inr wr))) (local_addr (m:=3) (n:=3) ev event dst))

end Shared
end Lachesis.FA4SplitContext.Combine
