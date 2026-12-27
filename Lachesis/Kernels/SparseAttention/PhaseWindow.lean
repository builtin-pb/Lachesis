import Kernels.SparseAttention.ReplySecure
import Kernels.SparseAttention.MemoryBank
import Kernels.SparseAttention.PhaseUpdate

/-! # A successful query of this phase precedes every use after phase zero -/

namespace Lachesis.SparseAttention
open Front Exec

variable {k : KLaunch} {d : KDecoded} {H : History k d} {e : H.E} {c p : Nat}

def History.Queried (H : History k d) (a : H.E) : Prop :=
  ∃ q, (∃ x ∈ H.X.acc? q, x.2.query ∧ x.2.answers) ∧ H.X.SameFp q a ∧
    (H.X.rv q).phase = (H.X.rv a).phase ∧ H.X.BaseOrBefore q a ∧
    ¬∃ s l f, H.X.rf s l q ∧ ¬H.X.Reads f ∧ H.X.co s f ∧ H.X.co f a

theorem Bank.Clock.queried (C : Bank.Clock H) (hp : Bank.Cell p)
    (hit : H.X.In e (sm c p)) (up : H.X.mbUpdate e) (pos : 1 ≤ (H.X.rv e).phase) :
    H.Queried e := by
  have rd := (H.updating up).1
  have hc := C.in_bounds hp rd.not_init (.inl rd) hit
  unfold Bank.Cell at hp

  let w : Bank.Address := ⟨8*(p/8),by unfold Bank.Cell;omega,by omega⟩
  let u : Fin k.nctas := ⟨c,hc⟩
  obtain ⟨t,i,ht,x⟩ := C.contact (c := u) (w := w) rd.not_init (by dsimp [w];omega) hit
  cases x with
  | init h => simp [Reads,Exec.acc?,h.ev,Op.reads] at rd
  | test _ he | wait _ he => simp [mbUpdate,Exec.upd?,Exec.acc?,he,CLC.tested,CLC.waited] at up
  | @seat m s j a =>
    exact (C.rules u).in_window H.ok (w := w) ⟨m,j,t,i,s,ht,a⟩ up pos

theorem CLC.Clock.queried (C : CLC.Clock H H.start) {b : Bool}
    (hp : CLC.offset b ≤ p ∧ p < CLC.offset b+8)
    (hit : H.X.In e (sm c p)) (up : H.X.mbUpdate e) (pos : 1 ≤ (H.X.rv e).phase) :
    H.Queried e := by
  have rd := (H.updating up).1
  obtain ⟨t,i,hc,h | ⟨m,s,h⟩ | ⟨_,_,_,he|he⟩⟩ := C.on_barrier rd.not_init (.inl rd) hp hit
  · simp [Reads,Exec.acc?,h.ev,Op.reads] at rd
  · have R := C.rules c
    have ha : (C.plan c).arr b m s e := ⟨t,i,hc,h⟩
    have phase := ((R.good H.ok e).arr ha).phase
    cases m with
    | zero => omega
    | succ m =>
      obtain ⟨q,hq,hbef,heq⟩ := R.return_path H.ok ha

      have ha' : (C.plan c).Arr b e := ⟨_,_,ha⟩
      obtain ⟨z,hw⟩ := R.word b ⟨e,.inl ha'⟩
      have hr := R.waiting H.ok hw ⟨_,hq⟩
      have hfp : H.X.SameFp q e := fun l => (hr.fp l).trans (hw.arr e ha' l).symm
      rcases R.test hq with ⟨_,acq⟩|⟨bar,_⟩
      · exact ⟨q,(acq.returns H.ok).query _ rfl,hfp,heq.trans phase.symm,.inr hbef,
          hw.no_reset (fun _ => trivial) R H.ok ha' hr⟩
      · cases b <;> cases bar
  all_goals simp [mbUpdate,Exec.upd?,Exec.acc?,he,CLC.tested,CLC.waited] at up

end Lachesis.SparseAttention
#print axioms Lachesis.SparseAttention.CLC.Clock.queried

