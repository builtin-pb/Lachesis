import Kernels.FA4SplitContext.CombinePrivate
import Kernels.FA4SplitContext.CombineEarlier

/-! # A ring load reads only its own vector fill -/

namespace Lachesis.FA4SplitContext.Combine.Shared
open Front Flow Prepare Exec
open Dispatch (Location Record)
variable {S : Launches} {c : Call} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {i j k s n b h off : Nat} {z : State}
  {R : Replies} {P : Path H t (Combine.trace t c p a b R) z 790}
  {v v' : Val} {d w e y read : H.E} {src : List Location}

set_option maxHeartbeats 1200000 in
theorem same_fill (F : Frame H) (G : Supply H) (U : H.Units) (A : Active c t b)
    (pt : Point P i (close R t c p a b (k+3)+2))
    (small : R.trips (c.count b) ≤ 9) (hk : k < R.trips (c.count b))
    (sent : close R t c p a b k-1 < P.done.length)
    (hr : (H.runs t)[P.along.pos (close R t c p a b k-1)]? =
      some (copiedBytes src (stage t k) v))
    (D : Filled H t (P.along.pos (close R t c p a b k-1)) src (stage t k) v e y d)
    (ev : H.X.ev read = .own t (t,i) 0 (.acc ⟨localBytes t off 8,.read .weak .ret v'⟩))
    (hit : addr t.2.1.val n ∈ stage t k) (wr : H.X.Writes w) (ni : ¬H.X.IsInit w)
    (ww : H.X.In w (addr t.2.1.val n)) (no : ¬H.X.Cause read w) :
    w = d ∨ H.X.Cause w d ∧ H.X.Cause w read := by
  obtain ⟨m,r,raw,W⟩ := resident F G A R wr ni ww hit
  rcases le_or_gt m i with le|later
  · obtain ⟨j,s,seen,lim,pos,atS,val,rfl⟩ := W.past_vector A.third raw
      (le.trans pt.upper) (ring_above hit) small
    by_cases same : s = k
    · subst s
      have eq : m = P.along.pos (close R t c p a b k-1) := by
        rcases seen with ⟨_,rfl⟩|⟨_,_⟩
        · rw [←pos,Nat.add_sub_cancel]
        omega
      subst m
      cases hr.symm.trans raw
      exact .inl (D.unique hr W wr)
    obtain ⟨_,hj,eq⟩ := stage_offset hit
    obtain ⟨_,hj',eq'⟩ := stage_offset atS
    have ht := (H.combine_thread A.third).1
    have gap := (ring_conflict ht ht hj hj' (eq.trans eq'.symm) same).2
    rcases gap with old|future
    · by_cases neq : w = d
      · exact .inl neq
      refine .inr ⟨D.ordered_before U small hk old sent raw W wr seen pos neq,?_⟩
      have gap := close_strict R t c p a b (show s+3 < k+3 by omega)
      have gap' := close_strict R t c p a b (show s < s+3 by omega)
      have earlier := (seen.order pt).mpr (by omega)
      obtain ⟨e',y',w',D'⟩ := filled U raw (H.visible_before ev earlier raw)
      obtain rfl := D'.unique raw W wr
      have place : m = P.along.pos (close R t c p a b s-1) := by
        rcases seen with ⟨_,rfl⟩|⟨_,_⟩
        · rw [←pos,Nat.add_sub_cancel]
        have := pt.upper; omega
      subst m
      obtain ⟨h,before,wait,atWait,commits⟩ := (pt.through (by omega :
          close R t c p a b (s+3)+2 ≤ close R t c p a b (k+3)+2)).four ev
          (scheduled small (show s < R.trips (c.count b) by omega)) D'.issue
      have po := CausalPo.ordinary (H.po atWait ev (.inl before))
        (by simp [tcgen05,atWait]) (by simp [tcgen05,ev])
      exact fill_before D'.write D'.async atWait commits po.base
        (by rintro rfl; cases D'.write.symm.trans ev) (proxy_own ev)
        (by rw [Exec.address,D'.write,Exec.address,ev]; rfl)
    have gt := close_gap (t:=t) (p:=p) (a:=a) (by omega : s < R.trips (c.count b)) future
    exact (le.not_gt ((pt.order seen).mpr (by omega))).elim
  have gt : secondBar t c p a b < close R t c p a b (k+3)+2 := by rw [close]; omega
  have done := pt.through le_rfl
  obtain ⟨a,g,v,issue,write⟩ := W.future A.third raw wr (gt.trans_le done.1)
    ((done.2 _ gt).trans later)
  have edge := before_fill write (by simp [asyncOp,issue]) (H.po ev issue (.inl later))
    (by simp [tcgen05,ev]) (proxy_own ev) H.ok
    (by rw [Exec.address,ev,Exec.address,write]; rfl)
  exact (no edge).elim

end Lachesis.FA4SplitContext.Combine.Shared
