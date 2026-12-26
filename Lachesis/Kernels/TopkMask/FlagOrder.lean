import Kernels.TopkMask.ResetClock
import Kernels.TopkMask.CommonWord

/-! # Single-writer flag

Every noninitial write of this flag is the same instruction of the
same leader. The second block barrier orders it before every read,
including when only the done part of a stall has been admitted. -/

namespace Lachesis.TopkMask.History
open Front Exec
set_option Elab.async false
variable {S : Launches} {H : History S} {t u : S.Thread} {e f : H.E}
    {i j k l : Nat} {op op' : Op Empty .thread} {v : Val}
    {T : H.Trace t} {U : H.Trace u}

theorem flag_eq (hk : t.1 = u.1) (hc : t.2.1.val = u.2.1.val) :
    Reset.flag t = Reset.flag u := by rw [Reset.flag,Reset.flag,hc,congrArg Fin.val hk]

namespace Trace.Finish
variable (F : T.Finish) (G : U.Finish)

theorem writer (he : H.X.ev e = .own t (t,i) k (.acc ⟨Reset.flag t,op⟩))
    (we : H.X.Writes e) :
    t.2.2.val = 0 ∧ T.seq.endPos+3 < T.path.count ∧
      H.X.ev e = .own t (t,T.path.pos (T.seq.endPos+3)) 0
        (.acc ⟨Reset.flag t,.write .weak F.value⟩) := by
  obtain ⟨rfl,⟨lead,rfl,seen,rfl⟩|⟨_,_,rfl⟩⟩ := F.flag_cases he
  · exact ⟨lead,seen,he⟩
  · simp [Writes,acc?,he] at we; cases we

theorem reader (he : H.X.ev e = .own t (t,i) k (.acc ⟨Reset.flag t,op⟩))
    (we : ¬H.X.Writes e) :
    T.seq.endPos+F.flagPos < T.path.count ∧
      H.X.ev e = .own t (t,T.path.pos (T.seq.endPos+F.flagPos)) 0
        (.acc ⟨Reset.flag t,.read .weak .ret (F.reply.1.own 0)⟩) := by
  obtain ⟨rfl,⟨_,_,_,rfl⟩|⟨rfl,seen,rfl⟩⟩ := F.flag_cases he
  · exact (we (by rw [Writes,acc?,he]; rfl)).elim
  · exact ⟨seen,he⟩

end Trace.Finish

theorem flag_unique (hk : t.1 = u.1) (hc : t.2.1.val = u.2.1.val)
    (he : H.X.ev e = .own t (t,i) k (.acc ⟨Reset.flag t,op⟩))
    (hf : H.X.ev f = .own u (u,j) l (.acc ⟨Reset.flag u,op'⟩))
    (we : H.X.Writes e) (wf : H.X.Writes f) : e = f := by
  obtain ⟨T⟩ := H.trace t
  obtain ⟨U⟩ := H.trace u
  obtain ⟨F⟩ := T.finish
  obtain ⟨G⟩ := U.finish
  obtain ⟨lead,seen,a⟩ := F.writer he we
  have lead' := (G.writer hf wf).1
  obtain rfl := thread_inj t hk hc (lead.trans lead'.symm)
  exact H.one_event (T.get seen (T.reset_get (F.store_get lead))) rfl a (F.writer hf wf).2.2

theorem flag_order (clean : ¬H.X.Failed) (hk : t.1 = u.1) (hc : t.2.1.val = u.2.1.val)
    (he : H.X.ev e = .own t (t,i) k (.acc ⟨Reset.flag t,op⟩))
    (hf : H.X.ev f = .own u (u,j) l (.acc ⟨Reset.flag u,op'⟩))
    (we : H.X.Writes e) (ne : e ≠ f) : H.X.Cause e f := by
  obtain ⟨T⟩ := H.trace t
  obtain ⟨U⟩ := H.trace u
  obtain ⟨F⟩ := T.finish
  obtain ⟨G⟩ := U.finish
  obtain ⟨lead,seen,a⟩ := F.writer he we
  obtain ⟨read,b⟩ := G.reader hf (fun w => ne (flag_unique hk hc he hf we w))
  have no := T.not_bar seen (T.reset_get (F.store_get lead)) Lane.Quiet.writes
  clear he hf
  refine H.bar_cause a b hk hc ?_ no (ad := ?_)
  · rw [T.reset_clock clean seen a (F.write_weight lead) (by decide),
      U.reset_clock clean read b G.read_weight (by decide),T.lastBar_eq U hk hc]
    omega
  · rw [address,address,a,b]
    simp only [Ev.fp,flag_eq hk hc]

theorem flag_competitor (hf : H.X.ev f = .own u (u,j) l (.acc ⟨Reset.flag u,op'⟩))
    (hi : ¬H.X.IsInit e) (we : H.X.Writes e) (over : H.X.Overlap e f) :
    ∃ (t : S.Thread) (i k : Nat) (op : Op Empty .thread), t.1 = u.1 ∧ t.2.1.val = u.2.1.val ∧
      H.X.ev e = .own t (t,i) k (.acc ⟨Reset.flag t,op⟩) := by
  obtain ⟨z,hl,hr⟩ := over
  rw [In,flag_fp hf] at hr
  have hs : H.X.space z = .shared := by
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hr
    exact H.shared_space ..
  obtain ⟨t,i,k,a,h|⟨_,h,_⟩⟩ := H.shared_access hi (.inr we) hl hs
  · rw [In,flag_fp h] at hl
    obtain ⟨hk,hc⟩ := Lane.flag_overlap hl hr
    exact ⟨t,i,k,a,hk,hc,h⟩
  rw [In,shared_fp h] at hl
  exact (Lane.flag_disjoint hr hl).elim

namespace Trace.Finish
variable (F : T.Finish) (G : U.Finish)
include G in
theorem transfer (lead : t.2.2.val = 0) (clean : ¬H.X.Failed)
    (hk : t.1 = u.1) (hc : t.2.1.val = u.2.1.val)
    (hf : H.X.ev f = .own u (u,j) 0 (.acc ⟨Reset.flag u,.read .weak .ret v⟩)) (p : Nat) :
    Radix.Transfer H.X F.value (v.loaded 4 p) := by
  have hr := (G.reader hf (by simp [Writes,acc?,hf]; rfl)).2
  obtain ⟨_,e,he⟩ := F.stored G lead clean hk hc hr
  have we : H.X.Writes e := by rw [Writes,acc?,he]; rfl
  have ne : e ≠ f := by rintro rfl; rw [hf] at he; cases he
  refine ⟨Nat.mod_lt _ (by decide),e,f,_,_,_,_,_,_,_,_,_,he,hf,Val.loads ..,?_,?_,?_,
    flag_order clean hk hc he hf we ne,?_⟩
  · rw [flag_fp he,flag_fp hf,flag_eq hk hc]
  · rw [flag_fp hf]; rfl
  · rw [flag_fp hf]
    intro z hz
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hz
    rw [H.shared_space]; rfl
  · intro w hw over hi nw _
    obtain ⟨_,_,_,_,hl,hu,h⟩ := flag_competitor hf hi hw over
    exact (nw (flag_unique (hl.trans hk.symm) (hu.trans hc.symm) h he hw we)).elim

end Trace.Finish

theorem uniform_flag (H : History S) (clean : ¬H.X.Failed) : H.UniformFlag := by
  intro t u i j a b x y hk hc ha hb _ _ clear
  obtain ⟨v,hv,hc',lead⟩ := H.leader_exists t
  obtain ⟨T⟩ := H.trace t
  obtain ⟨U⟩ := H.trace u
  obtain ⟨V⟩ := H.trace v
  obtain ⟨F⟩ := V.finish
  obtain ⟨G⟩ := T.finish
  obtain ⟨I⟩ := U.finish
  have va := (F.transfer G lead clean hv hc' ha (x.2.num 0)).eq H.ok
  have vb := (F.transfer I lead clean (hv.trans hk) (hc'.trans hc) hb (y.2.num 0)).eq H.ok
  unfold Reset.clears at *
  rwa [vb,←va]

end Lachesis.TopkMask.History
#print axioms Lachesis.TopkMask.History.uniform_flag
