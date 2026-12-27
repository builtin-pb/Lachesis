import Kernels.DeepSeekRouter.Decision
import Kernels.DeepSeekRouter.Destination
import Kernels.DeepSeekRouter.Producer.IsMeet
import Kernels.DeepSeekRouter.Sync.BarFirst

/-! # Publication of the three per-token tables

A performed read follows barrier zero. Its wait implies that even a
writer stopped at the barrier made the arrival of ordinal zero. -/

namespace Lachesis.Router.Producer.Election
open Front Exec Lachesis.Flow

variable {g : Gate} {S : Launches} {A B : Launched} {H : History g S A B}
    {P : Tracks H} {t u : S.Thread} {i j k n v : Nat} {w : Val}
    {a : Access Location Empty .thread} {e f : H.E} (E : Election P) (F : Frame H)

include E F in
theorem ordinary (ht : t.1.val = 0)
    (ev : H.X.ev e = .own t (t,i) k (.acc a)) (no : a.op.obj = false) :
    i < (P t).cut ∧ k = 0 ∧ ∃ sp, Use (E.laneTrace t ht) i a sp := by
  have hi := (P t).before (E.clear F ht) F ev (by intros; simp) (by
    intro l s v eq
    cases Ev.acc.inj eq
    cases no)
  obtain ⟨act,hit⟩ := E.earlier_record ht ev hi
  exact ⟨hi,act.use H ht hit no⟩

theorem barrier (ht : t.1.val = 0) (lt : (E.laneTrace t ht).meetAt 6 < (P t).cut) :
    H.barAt t ((E.laneTrace t ht).meetAt 6) := by
  let d := E.laneTrace t ht
  have step := ((E.path t ht).path.record
    (d.has_meet H ht 6 (by unfold rounds; split <;> decide))).2.2
  exact ⟨site g 6,6,d.told 6,((P t).agree _ lt).trans (congrArg some step)⟩

theorem only_bar (ht : t.1.val = 0) (lt : i < (P t).cut) (bar : H.barAt t i) :
    i = (E.laneTrace t ht).meetAt 6 := by
  obtain ⟨pc,m,v,h⟩ := bar
  have he := Option.some.inj (((P t).agree i lt).symm.trans h)
  rcases ((E.path t ht).path.at_step (Nat.zero_le _) (lt.trans_le ((P t).upper
    (E.path t ht)))).2 with silent|hit
  · rw [he] at silent; cases silent
  rw [he] at hit
  obtain ⟨b,_,eq,_,_,_,_,_,same⟩ := (E.laneTrace t ht).is_meet H ht hit
    (j:=0) (z:=0) (l:=(S.prog.env t).meet full m) (x:=⟨pc,0⟩) (ins:=v.ins) rfl
  unfold Trace.meetRecord at same
  split at same
  · subst b; exact eq
  have len := congrArg (fun r => r.own.length) same
  cases len

include F in
theorem order (ht : t.1.val = 0) (hu : u.1.val = 0) (cta : row t = row u)
    (pub : Publish (E.laneTrace t ht) i n v)
    (after : (E.laneTrace u hu).meetAt 6 < j)
    (hw : H.X.ev e = .own t (t,i) 0 (.acc ⟨sharedWord (S:=S) t n,.write .weak v⟩))
    (hr : H.X.ev f = .own u (u,j) 0 (.acc ⟨sharedWord (S:=S) u n,.read .weak .ret w⟩)) :
    H.X.Cause e f := by
  have launch : t.1 = u.1 := Fin.ext (ht.trans hu.symm)
  have lt := (E.ordinary F hu hr rfl).1
  have bar := E.barrier hu (after.trans lt)
  have idx := Nat.lt_of_le_of_lt (Nat.zero_le _) (H.barIndex_lt u bar after)
  obtain ⟨c,arr,_,path⟩ := H.prior_arrival hr launch cta idx (by rw [tcgen05,hr])
  obtain ⟨p,_,atP,_,_,hc⟩ := H.bar_arrival u arr
  have earlier : p < (P t).cut := by
    by_contra! le
    cases ((P t).behind (E.clear F ht) F hc le).2.1
  have pos := E.only_bar ht earlier atP
  have po := H.po hw hc (.inl (pub.before.trans_eq pos.symm))
  have before := CausalPo.ordinary po (by rw [tcgen05,hw]) (by rw [tcgen05,hc])
  refine H.ok.base_cause (before.base.trans path) (by rw [proxy,hw]) (by rw [proxy,hr]) ?_
  rw [Exec.address,Exec.address,hw,hr,same_word launch cta n]
  rfl

end Lachesis.Router.Producer.Election
