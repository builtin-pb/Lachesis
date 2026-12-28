import Kernels.FA4SplitContext.CombineStart
import Kernels.FA4SplitContext.CombineCold

/-! # Reading off the prefix of a lane that has arrived

A record after the first barrier on one lane of this CTA suffices
to locate the log, commits and group wait on every lane.
-/

namespace Lachesis.FA4SplitContext.Combine
open Front Flow Prepare Exec
open Dispatch (Location Record)
variable {S : Launches} {c : Call} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {i j k n l m b pc : Nat} {z : State}
  {es : List (Entry Location)} {x : Entry Location}
  {r : Record} {R : Replies}

def Through (P : Path H t es z n) (i j : Nat) : Prop :=
  j ≤ P.done.length ∧ ∀ k < j, P.along.pos k < i

theorem Point.through {P : Path H t es z n} (pt : Point P i j) (h : l ≤ j) :
    Through P i l := by
  refine ⟨by unfold Point at pt; omega,?_⟩
  intro k hk
  exact ((Point.order (P:=P) (.inl ⟨by unfold Point at pt; omega,rfl⟩) pt).mpr (hk.trans_le h))

theorem Through.visit {P : Path H t es z n} (u : Through P i j) (lt : k < j)
    (hx : es[k]? = some x) :
    P.along.pos k < i ∧ ∃ q, (H.runs t)[P.along.pos k]? = some q ∧
      x.shape (meetings (es.take k)) q ∧ x.reply q := by
  obtain ⟨q,hq,_,shape,ok⟩ := ran P (lt.trans_le u.1) hx
  exact ⟨u.2 k lt,q,hq,shape,ok⟩

theorem arrival_of {P : Path H t es z n} (ht : t.1.val = 2) (lt : j < P.done.length)
    (hx : es[j]? = some (barrier (S.prog.env t) pc)) :
    H.barAt t (P.along.pos j) ∧ ∃ ins, ownAt H.runs t (P.along.pos j) 0 0 =
      some (.meet ((S.prog.env t).meet full (meetings (es.take j))) ⟨pc,0⟩ ins) := by
  obtain ⟨_,hr,_,shape,ok⟩ := ran P lt hx
  obtain ⟨s,u,hs,hm,rfl⟩ := barrier_done shape ok
  have wt : Lachesis.weight (S.prog.env t) = 1 := by
    unfold Lachesis.weight
    rw [(H.combine_peers ht).2]
    split <;> rfl
  simp only [syncEvs,meetEv,hs,hm] at hr
  constructor
  · refine ⟨pc,meetings (es.take j),u,?_⟩
    rw [Dispatch.Bar.arrival,wt]
    exact hr
  refine ⟨u.ins,?_⟩
  rw [ownAt,hr]
  rfl

def initialLog (c : Call) (p : Launched) (t : S.Thread) (b : Nat) :=
  logs (t.2.2.val/8) (c.count b) (log_source c p.ℓ b t.2.2.val (startRow c t b))
    (localBytes t (4*slot t.2.2.val) 4)

theorem log_index :
    (trace t c p a b R)[(CScan.front t c p a b).length]? = some (initialLog c p t b) := by
  rw [trace,List.getElem?_append_right le_rfl,Nat.sub_self]
  rfl

theorem pre_arrival {P : Path H t (trace t c p a b R) z 790} (pt : Point P i j)
    (lt : j < firstBar t c p a b) (hr : (H.runs t)[i]? = some r) :
    Shared.Cold t r ∨ (j = (CScan.front t c p a b).length ∧
      (initialLog c p t b).shape (meetings ((trace t c p a b R).take j)) r) := by
  rcases Nat.lt_trichotomy j (CScan.front t c p a b).length with front|rfl|tail
  · have hx := List.getElem?_eq_getElem front
    have h : (trace t c p a b R)[j]? = some (CScan.front t c p a b)[j] := by
      rw [trace,List.getElem?_append_left front,hx]
    exact .inl (Shared.front_quiet _ (List.mem_of_getElem? hx) (pt.shape h hr))
  · exact .inr ⟨rfl,pt.shape log_index hr⟩
  left
  rw [firstBar,early,beginning,List.length_append,List.length_cons] at lt
  rw [show j = (CScan.front t c p a b).length + 1 + (j - ((CScan.front t c p a b).length + 1))
        by omega] at pt
  let k := j - ((CScan.front t c p a b).length + 1)
  let xs := commit 185 :: first_groups (c.count b)
    (vector_source c p.ℓ (token c t b) (head c t b) t.2.2.val) (stage t)
  have small : k < xs.length := by
    unfold k xs token head flat
    omega
  have hit : (trace t c p a b R)[(CScan.front t c p a b).length + 1 + k]? = some xs[k] := by
    rw [unfolded,early,List.append_assoc,List.getElem?_append_right (by omega),
      Nat.add_assoc,Nat.add_sub_cancel_left,Nat.add_comm 1]
    change ((initialLog c p t b :: xs) ++ _)[k+1]? = _
    rw [List.cons_append,List.getElem?_cons_succ,List.getElem?_append_left small]
    exact List.getElem?_eq_getElem small
  exact Shared.prefetch_quiet _ _ _ (List.getElem_mem small) (pt.shape hit hr)
theorem before_small {P : Path H t (trace t c p a b R) z 790} (pt : Point P i j)
    (lt : j < firstBar t c p a b) (hr : (H.runs t)[i]? = some r) : r.own.length < 4 := by
  rcases pre_arrival pt lt hr with cold|⟨_,h⟩
  · exact cold.short
  unfold initialLog logs at h
  split at h
  · obtain ⟨_,rfl⟩ := h; exact Nat.lt_succ_of_le (by decide : 1 ≤ 3)
  · cases h; exact Nat.lt_succ_of_le (by decide : 1 ≤ 3)

theorem first_through {P : Path H t (trace t c p a b R) z 790}
    (checked : Checked P (firstBar t c p a b)) {e : H.E} {y}
    (ev : H.X.ev e = .own t (t,i) k y) (bar : H.barAt t i) :
    Through P i (firstBar t c p a b) := by
  rcases le_or_gt i P.pre.length with le|lt
  · obtain ⟨pc,m,v,hr⟩ := bar
    obtain ⟨j,x,pt,_⟩ := at_point P le hr (by simp [Dispatch.Bar.arrival,syncEvs])
    apply pt.through
    by_contra! small
    exact (by decide : ¬ 4 < 4) (before_small pt small hr)
  have len := checked.later ev lt
  refine ⟨len,?_⟩
  intro j hj
  obtain ⟨_,_,sm,_⟩ := action P (List.getElem?_eq_getElem (hj.trans_le len))
  exact sm.trans lt

end Lachesis.FA4SplitContext.Combine
