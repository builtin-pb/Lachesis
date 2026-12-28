import Kernels.MoeDispatch.Send.Times
import Kernels.MoeDispatch.Send.Bar
import Kernels.MoeDispatch.Launch.Lanes

/-! # Publication precedes the first CTA arrival

In a prefix the publishing thread need not have completed the first
barrier. It suffices that the arrival of this thread is visible. -/

namespace Lachesis.Dispatch
open Front Exec

variable {S : Launches} {C : Calls} {H : History S C} {t : S.Thread}
    {P : H.Prefix t (Router.PairSupplied (S:=S) t.1)} {j r n z u d i : Nat}

namespace History
theorem Prefix.same_event {allow : Record → Prop} {Q : H.Prefix t allow}
    (h : Q.Aligned) {a b : H.E} {x y v : Ev Location}
    (ha : H.X.ev a = .own t (t,i) 0 x) (hb : H.X.ev b = .own t (t,i) 0 y)
    (rec : Q.recd i = ⟨[[v]],[]⟩) : a = b := by
  obtain ⟨name,inj,_,hn,_⟩ := H.graph
  have one {e z} (he : H.X.ev e = .own t (t,i) 0 z) : name e = .own t i 0 0 := by
    obtain ⟨m,k,eq,hname,ho⟩ := Prog.own_name hn he
    obtain rfl : i = m := (Prod.mk.inj eq).2
    rw [ownAt,Q.agree _ (h.seen he),rec] at ho
    cases k
    · exact hname
    · simp at ho
  exact inj ((one ha).trans (one hb).symm)

theorem send_lane (H : History S C) (hk : t.1.val/8%6 = 1) (hu : u < 256) :
    ∃ w : S.Thread, w.1=t.1 ∧ w.2.1.val=t.2.1.val ∧ w.2.2.val=u := by
  obtain ⟨w,idx,b,x⟩ := H.contract.lane (H.contract.bound t.1) (s:=1) (by decide)
    (r:=t.1.val%8) (by omega) (x:=t.2.1.val) (u:=u) (H.kernel_dims t hk).1 hu
  exact ⟨w,Fin.ext (by unfold Dispatch.launch at idx; omega),b,x⟩
end History

namespace Send.Plan
variable (p : Plan P j r n z u)

theorem cell_record (hn : n ≠ 0) (hu : u < 8) (hd : d < 4) :
    P.recd (p.cellStep d) = destWrite (S:=S) t u d (p.cellValue d) := by
  apply fun h => (p.walk.path.record (p.publish_mem hn hu h)).2.2
  apply List.mem_append_right
  by_cases h : p.a.lane.ticket u % 2^32 < C.slots j
  · rw [cells,ite_eq_left h]
    simp only [liveCells,List.mem_append,cellStep,cellValue,occupied,h,↓reduceIte]
    interval_cases d
    · exact Or.inl (.inl (.inl (.inl (.inl (.inl (.inr (.head _)))))))
    · exact Or.inl (.inl (.inl (.inl (.inr (.head _)))))
    · exact Or.inl (.inl (.inr (.head _)))
    · exact Or.inr (.head _)
  · rw [cells,ite_eq_right h]
    simp only [cellStep,cellValue,occupied,h,↓reduceIte]
    interval_cases d
    · exact .head _
    · exact .tail _ (.head _)
    · exact .tail _ (.tail _ (.head _))
    · exact .tail _ (.tail _ (.tail _ (.head _)))

theorem initial_phase (hn : n ≠ 0) (hi : i < p.gate) (seen : i < P.cut) :
    H.barIndex t i = 0 ∧ ¬H.barAt t i := by
  have no (x : Nat) (h : x ≤ i) (yes : H.barAt t x) :=
    (h.trans_lt hi).ne (p.only hn ((h.trans_lt hi).trans (p.gate_lt hn)) (h.trans_lt seen) yes)
  refine ⟨?_,no _ le_rfl⟩
  by_contra! ne
  obtain ⟨x,h,y,_⟩ := H.barIndex_before t (Nat.pos_of_ne_zero ne)
  exact no x h.le y

theorem past_gate (hn : n ≠ 0) (hi : p.gate < i) (seen : i < P.cut) : 0 < H.barIndex t i := by
  have atG : H.barAt t p.gate := ⟨_,_,_,by rw [P.agree _ (hi.trans seen),(p.gate_step hn).2]; rfl⟩
  exact Nat.zero_le _ |>.trans_lt (H.barIndex_lt t atG hi)

theorem past_cell {a : H.E} {k x} (ha : P.Aligned) (hn : n ≠ 0)
    (hu : u < 8) (hd : d < 4) (hb : H.barAt t i) (he : H.X.ev a = .own t (t,i) k x) :
    ∃ e, H.X.ev e = .own t (t,p.cellStep d) 0
      (.acc ⟨AllReduce.sharedBytes t.1.val t.2.1.val destName (8*u+64*d) 8,
        .write .weak (p.cellValue d%2^64)⟩) := by
  have lo : p.gate ≤ i := le_of_not_gt fun lt =>
    (p.initial_phase hn lt (ha.seen he)).2 hb
  exact P.earlier ha he (p.cell_record hn hu hd) ⟨0,rfl⟩ (.inl ((p.before_gate hu d hd).trans_le lo))

end Send.Plan
end Lachesis.Dispatch
#print axioms Lachesis.Dispatch.Send.Plan.past_cell
