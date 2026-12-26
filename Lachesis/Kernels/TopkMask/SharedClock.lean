import Kernels.TopkMask.RangeTotal
import Kernels.TopkMask.TailWord
import Kernels.TopkMask.Participation
import Kernels.TopkMask.CommonWord

/-! # Shared storage through one turn

All users of a shared word after staging are in the open interval
between the first and last barriers. The two exceptions to the scan
schedule are the zero and warp increments in the masking tail. -/

namespace Lachesis.TopkMask.Radix
open Front Exec
set_option Elab.async false
variable {S : Launches} {H : History S} {t : S.Thread}
  {i j n o pc : Nat} {e : H.E} {op : Op Empty .thread}

namespace Row
variable {T : H.Trace t} {r : Row T i}

theorem MaskAt.clock (a : r.MaskAt pc e (.acc ⟨Lane.sharedWord t o,op⟩))
    (clean : ¬H.X.Failed) (hw : weight (r.last.take a.j) = n) (hn : n ≤ 6) :
    H.barIndex t (T.path.pos (r.maskIndex a.j)) =
      Sites.start S.launches[t.1].ℓ (t.2.1.val/3) i + (104 + min n 1) := by
  have len := (List.getElem?_eq_some_iff.mp a.hit).1
  have le : r.stage.length + r.first.length + blockStart r.passes 4 + a.j ≤
      (T.seq.atRow i).actions.length := by
    rw [r.eq,blockStart,List.length_append,List.length_append,List.length_append]
    omega
  obtain ⟨lim,ht⟩ := T.work_time r.live le a.seen a.event
  have bd : 104+n ≤ Sites.width S.launches[t.1].ℓ (t.2.1.val/3) i := by rw [r.width lim]; omega
  rw [T.clock clean a.seen a.event,maskIndex,ht,r.mask_weight,hw,Sites.sites,Sites.within bd]
  unfold Sites.elapsed
  omega

theorem MaskAt.pivot_word (a : r.MaskAt 585 e (.acc ⟨Lane.sharedWord t o,op⟩)) :
    o = 2048 := by
  have hit := a.hit
  obtain ⟨y,_,_,_,get,eq,_⟩ := r.mask.contents
  rw [a.pivot,eq,List.getElem?_append_left (List.getElem?_eq_some_iff.mp get).1,get] at hit
  have own := a.own
  rw [←(Prod.mk.inj (Option.some.inj hit)).2] at own
  have data : Ev.acc ⟨Lane.sharedWord t o,op⟩ =
      .acc ⟨Lane.sharedWord t 2048,.read .weak .ret (y.own 0)⟩ :=
    List.mem_singleton.mp (Lane.mem_flat own)
  exact Access.word_inj (Lachesis.Access.mk.inj (Ev.acc.inj data)).1

/-- The basic classifier is independent of the choice of decomposition
of a turn, so it applies in particular to a fixed crew's decomposition. -/
def Uses (r : Row T i) (o : Nat) (e : H.E) (op : Op Empty .thread) :=
  Nonempty (r.SetupAt 348 e (.acc ⟨Lane.sharedWord t o,op⟩)) ∨
    (∃ d b pc, Nonempty (r.At d b pc e (.acc ⟨Lane.sharedWord t o,op⟩))) ∨
    ∃ pc, Nonempty (r.MaskAt pc e (.acc ⟨Lane.sharedWord t o,op⟩))

theorem Uses.location (h : r.Uses o e op) (clean : ¬H.X.Failed) :
    ∃ a k, H.X.ev e = .own t (t,a) k (.acc ⟨Lane.sharedWord t o,op⟩) ∧
      ¬H.barAt t a ∧ Sites.start S.launches[t.1].ℓ (t.2.1.val/3) i < H.barIndex t a ∧
      H.barIndex t a < Sites.start S.launches[t.1].ℓ (t.2.1.val/3) (i+1) := by
  have final : Sites.start S.launches[t.1].ℓ (t.2.1.val/3) (i+1) =
      Sites.start S.launches[t.1].ℓ (t.2.1.val/3) i + 106 := by
    rw [Sites.start_next,r.width (by
      rcases h with h|⟨_,_,_,⟨h⟩⟩|⟨_,⟨h⟩⟩
      · obtain ⟨h⟩ := h; exact T.earlier_limit h.event h.seen r.live (by unfold setupIndex; omega)
      · exact h.time.1
      · exact T.earlier_limit h.event h.seen r.live (by unfold maskIndex; omega))]
    rfl
  rcases h with h|⟨_,_,_,⟨h⟩⟩|⟨pc,⟨h⟩⟩
  · obtain ⟨h⟩ := h
    obtain ⟨no,eq⟩ := h.location clean
    refine ⟨_,_,h.event,no,?_⟩
    rw [eq,final]; omega
  · refine ⟨_,_,h.event,h.nonbar,?_⟩
    rw [h.clock clean,final]
    have := h.hd
    have := h.hb
    omega
  · obtain ⟨bound,quiet⟩ := h.before_totals
    refine ⟨_,_,h.event,T.not_bar h.seen (r.mask_get h.hit) quiet,?_⟩
    rw [h.clock clean rfl bound,final]
    omega

end Row

namespace Crew
variable {T : ∀ t, H.Trace t} {κ : Fin S.launches.length} {c : Nat} {A : Crew T κ c i}

theorem Point.last (a : A.Point j n e (.acc ⟨Lane.sharedWord (A.thread j) o,op⟩)) :
    n < 104 ∨ (n = 104 ∧ o = 2048) := by
  cases a with
  | setup => exact .inl (by decide)
  | digit h => exact .inl (by have := h.hd; have := h.hb; omega)
  | pivot h => exact .inr ⟨rfl,h.pivot_word⟩

theorem point_or_tail (use : (A.body j).Uses o e op) (clean : ¬H.X.Failed)
    (ho : o < 2080) (hj : j < 1024) :
    (∃ m, A.Point j m e (.acc ⟨Lane.sharedWord (A.thread j) o,op⟩)) ∨
    (o = 1024 ∧ ∃ a k, H.X.ev e = .own (A.thread j) (A.thread j,a) k
      (.acc ⟨Lane.sharedWord (A.thread j) o,op⟩) ∧ ¬H.barAt (A.thread j) a ∧
      ((H.barIndex (A.thread j) a = Sites.start S.launches[κ].ℓ (c/3) i + 104 ∧
         j = 0 ∧ op = .write .weak 0 ∧
         a = (T (A.thread j)).path.pos ((A.body j).maskIndex 1)) ∨
       (H.barIndex (A.thread j) a = Sites.start S.launches[κ].ℓ (c/3) i + 105 ∧
         ∃ n v, op = Row.warpAdd n v))) := by
  rcases use with h|⟨_,_,_,⟨h⟩⟩|⟨pc,⟨h⟩⟩
  · obtain ⟨h⟩ := h; exact .inl ⟨_,.setup h⟩
  · exact .inl ⟨_,.digit h⟩
  by_cases hp : pc = 585
  · subst pc; exact .inl ⟨_,.pivot h⟩
  obtain ⟨eq,quiet,kind⟩ := h.scratch ho hp
  have st : Sites.start S.launches[(A.thread j).1].ℓ ((A.thread j).2.1.val/3) i =
      Sites.start S.launches[κ].ℓ (c/3) i := by
    rw [A.cta j hj]
    exact congrArg (fun a : Fin S.launches.length => Sites.start S.launches[a].ℓ (c/3) i) (A.launch j hj)
  refine .inr ⟨eq,_,_,h.event,(T _).not_bar h.seen ((A.body j).mask_get h.hit) quiet,?_⟩
  rw [←st]
  rcases kind with ⟨_,lead,hp,hj',hw⟩|⟨_,hp,hw⟩
  · exact .inl ⟨h.clock clean hw (by decide),(A.lane j hj).symm.trans lead,hp,by rw [hj']⟩
  · exact .inr ⟨h.clock clean hw (by decide),hp⟩

end Crew
end Lachesis.TopkMask.Radix
#print axioms Lachesis.TopkMask.Radix.Crew.point_or_tail
