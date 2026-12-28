import Kernels.FA4SplitContext.CombineResolve
import Kernels.FA4SplitContext.CombineCommits
import Kernels.FA4SplitContext.CombineLogRf
import Kernels.FA4SplitContext.CombineExpected
import Kernels.FA4SplitContext.CombineFilled

/-! # Discharging the transposed log read

One producer issues a four-byte copy or pads directly. Four commits
and its wait precede this producer's arrival. The CTA barrier extends
that path to the consumer. No choice of future replies affects it.
-/

namespace Lachesis.FA4SplitContext.Combine
open Front Flow Prepare Exec

variable {S : Launches} {c : Call} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {i b : Nat} {z : State}
  {P : Lane H t b z} {e : H.E} {v : Val}

set_option maxHeartbeats 1800000 in
theorem log_read (F : Frame H) (G : Supply H) (U : H.Units) (A : Active c t b)
    (pt : Point P i (firstBar t c p a b + 1))
    (ev : H.X.ev e = .own t (t,i) 0 (.acc ⟨logBytes t,.read .weak .ret v⟩)) :
    v = .num ((expected H t b).padded (c.count b) (S.prog.env t).lane) ∧ Shared.SafeRead H e := by
  have lane := (H.combine_thread A.third).1
  obtain ⟨u,same,ux,up⟩ := exists_tid H A.third
    (show producer t.2.2.val < 256 by unfold producer; omega)
  have B := A.peer (u:=u) (congrArg Fin.val same) ux
  have pos : firstBar t c p a b < P.done.length := (pt.through le_rfl).1
  have past := (pt.through le_rfl).2 _ (Nat.lt_succ_self _)
  obtain ⟨d,arr,_,reach⟩ := H.prior_arrival (barriers H) A.third ev same ux
    (after_first A.third pos past) (by simp [tcgen05,ev])
  obtain ⟨m,_,bar,_,_,atD⟩ := H.bar_arrival t (barriers H) A.third arr
  obtain ⟨_,⟨Q⟩⟩ := Combine.lane H B
  have done := first_through (first_checked B Q F G) atD bar
  have enough := (log_lt ..).trans_le done.1
  obtain ⟨lt,r,hr,shape,_⟩ := done.visit (log_lt ..) log_index
  have vis := H.visible_before atD lt hr
  have at_source (w n) (hit : Shared.addr t.2.1.val n ∈ logBytes t)
      (wr : H.X.Writes w) (ni : ¬H.X.IsInit w)
      (ww : H.X.In w (Shared.addr t.2.1.val n)) (no : ¬H.X.Cause e w) :
      Shared.Writer H w t.2.1.val n u (Q.along.pos (CScan.front u c p a b).length) r := by
    obtain ⟨_,hq,W⟩ := Shared.source_position F G A pt ev wr ni ww no hit B.third ux up Q enough
    cases hq.symm.trans hr
    exact W
  have bytes : localBytes u (4*slot u.2.2.val) 4 = logBytes t :=
    Shared.same_bytes (congrArg Fin.val same) ux (by rw [up])
  have index : u.2.2.val/8 = (S.prog.env t).lane.val := by
    rw [History.combine_lane,up,producer]; omega
  have fit := (expected H t b).fit (c.count b) _ (S.prog.env t).lane.isLt
  unfold initialLog logs at shape
  split at shape
  next ok =>
    obtain ⟨val,rfl⟩ := shape
    obtain ⟨x,y,w,D⟩ := filled U hr vis
    obtain ⟨j,lt',wait,atWait,commits⟩ := done.four atD log_commits D.issue
    have edge := CausalPo.ordinary (H.po atWait atD (.inl lt'))
      (by simp [tcgen05,atWait]) (by simp [tcgen05,atD])
    have ne : w ≠ e := by rintro rfl; cases D.write.symm.trans ev
    have cause := fill_before D.write D.async atWait commits (edge.base.trans reach) ne
      (proxy_own ev) (by rw [Exec.address,D.write,Exec.address,ev]; rfl)
    have src : startRow c u b + u.2.2.val%8 = flat c t b := by
      rw [startRow,flat,startRow,ux,up,producer]; omega
    have rd := D.read
    simp only [log_source,src] at rd
    obtain ⟨hh,hi,_⟩ := Combine.decode H.contract A.request A.lo A.hi
      (w:=t.2.2.val/32) (by omega)
    have load := G.log B.third A.request hi hh ok D.issue rd
    refine Shared.resolve A.third ev fit D.writes D.not_init
      ((D.footprint rfl).trans bytes) ?_ cause ?_
    · rw [D.value,load,Replies.padded,← index,if_pos ok]
      rfl
    intro q n hq wr ni ww no
    exact .inl (D.unique hr (at_source q n hq wr ni ww no) wr)
  next pad =>
    cases shape
    obtain ⟨w,atW⟩ := vis (k:=0) (j:=0) rfl
    have edge := CausalPo.ordinary (H.po atW atD (.inl lt))
      (by simp [tcgen05,atW]) (by simp [tcgen05,atD])
    have cause := H.ok.base_cause (edge.base.trans reach) (proxy_own atW)
      (proxy_own ev) (by rw [Exec.address,atW,Exec.address,ev]; rfl)
    refine Shared.resolve A.third ev fit (by rw [Writes,acc?,atW]; rfl) (not_init_own atW)
      ((Shared.fp atW).trans bytes) ?_ cause ?_
    · rw [Replies.padded,← index,if_neg pad,wv,acc?,atW]; rfl
    intro q n hq wr ni ww no
    obtain ⟨_,_,hq'⟩ := (at_source q n hq wr ni ww no).single rfl
    exact .inl (H.singleton hr hq' atW)

theorem reduction_checked (F : Frame H) (G : Supply H) (U : H.Units) (A : Active c t b)
    (P : Lane H t b z) : Checked P (firstBar t c p a b + 2) := by
  refine (log_checked A P F G).next read_index ?_
  rintro i _ pt hr ⟨v,rfl⟩ vis
  obtain ⟨e,ev⟩ := vis (k:=0) (j:=0) rfl
  rw [(log_read F G U A pt ev).1]
  rfl

#print axioms log_read
end Lachesis.FA4SplitContext.Combine
