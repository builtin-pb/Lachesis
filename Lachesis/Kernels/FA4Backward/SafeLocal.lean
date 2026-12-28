import Kernels.FA4Backward.GlobalFeed
import Kernels.FA4Backward.Main.Words
import Kernels.FA4Backward.Ring.Window

/-! # The main launch's remaining safety checks

Separate the private locations from data in the stream. There is
no locality assumption on the writer of a global byte. The counter
argument follows FA4Causal.Right.no_window with variable phase sizes. -/

namespace Lachesis.Backward
open Front Setup Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 950000

variable {S : Launches} {H : History S} {l : Place} {e : H.E}

namespace Main

structure Guarded (H : History S) : Prop where
  places : ∀ {e l}, ¬H.X.IsInit e → H.X.IsMemOp e → H.X.In e l → l.1 = some 1 →
    H.X.Protected l (S.prog.Executes H.runs H.X ∧ S.prog.Complete H.runs)
  clipped : ∀ {e}, ¬H.X.IsInit e → H.X.IsMemOp e → (H.X.ctaOf e).1 = 1 → H.X.fp e = [] →
    H.X.Data e ∧ (H.X.Writes e → (H.X.wv e).owed = false)
  phases : ∃ (P : Ring.Plan Word H.E) (shape : Word → Nat → Ring.Mode),
    (∀ e, P.dom e) ∧ P.Protocol shape H.X ∧
    ∀ a, (H.X.ctaOf a).1 = 1 → H.X.mbUpdate a → ∃ w, P.Arr w a

theorem Guarded.no_window (core : Guarded H) (D : Setup S) (ok : H.Sound) :
    ¬H.X.UnwaitedPhase := by
  rintro ⟨a,mb,large,no⟩
  have ni : ¬H.X.IsInit a := by
    rintro ⟨_,_,ev⟩
    simp [mbUpdate,upd?,acc?,ev] at mb
  have main : (H.X.ctaOf a).1 = 1 := by
    by_contra other
    exact (History.simple D ok ni other).phase mb
  obtain ⟨P,shape,dom,R,updates⟩ := core.phases
  obtain ⟨w,m,p,ha⟩ := updates a main mb
  have hp := ((R.good H.ok a).arr ha).phase
  cases m with
  | zero => omega
  | succ m =>
    obtain ⟨q,hq,before,eq⟩ := R.return_path H.ok ha
    have arr : P.Arr w a := ⟨_,_,ha⟩
    obtain ⟨z,word⟩ := R.word w ⟨a,.inl arr⟩
    have hr := R.waiting H.ok word (show P.Wait w q from ⟨_,hq⟩)
    have fp : H.X.SameFp q a := fun l => (hr.fp l).trans (word.arr a arr l).symm
    rcases R.test hq with ⟨_,acq⟩|⟨named,_⟩
    · exact no ⟨q,(acq.facts H.ok).query _ rfl,fp,eq.trans hp.symm,.inr before,
        Ring.Plan.Protocol.no_reset dom word R H.ok arr hr⟩
    have hu := ((R.update ha).modifies (Ring.Mode.upd_obj ..)).update
    rw [← R.named w (m+1)] at named
    cases he : shape w (m+1) <;> simp [he,Ring.Mode.named] at named
    simp [mbUpdate,hu,he,Ring.Mode.upd] at mb

theorem Guarded.fed (core : Guarded H) (D : Setup S) (ok : H.Sound) : H.X.Fed := by
  intro l
  by_cases sp : H.X.space l = .global
  · exact History.heap_fed D ok sp
  by_cases k : l.1 = some 1
  · intro rd ni obj hit wr hw
    exact (core.places ni (.inl rd) hit k).feed rd ni obj hit wr hw
  exact History.other_fed D ok sp k

theorem Guarded.race (core : Guarded H) (D : Setup S) (ok : H.Sound) : ¬H.X.Race := by
  apply History.no_race D ok
  rintro z ⟨a,b,wr,mem,na,nb,ia,ib,u,at_,ab,ba,same⟩
  have p := core.places na (.inr wr) ia rfl
  rcases p.order (Exec.ne_of_conflict wr na u at_) wr mem na nb ia ib u with h|h|h|h
  exacts [at_ h,ab h,ba h,same h]

theorem Guarded.defined (core : Guarded H) (D : Setup S) (ok : H.Sound)
    (e : H.E) : ∀ op ∈ H.X.acc? e, op.2.defined := by
  intro op ha
  obtain ⟨ni,me⟩ := Exec.acc_mem ha
  by_cases k : (H.X.ctaOf e).1 = 1
  case neg => exact (History.simple D ok ni k).defined (History.global_plain D ok ni) op ha
  have fed := core.fed D ok
  by_cases empty : H.X.fp e = []
  · obtain ⟨⟨obj,_,data⟩,_⟩ := core.clipped ni me k empty
    exact data op ha (fun rd => fed.value H.ok rd obj)
  obtain ⟨l,hit⟩ := List.exists_mem_of_ne_nil _ empty
  by_cases sp : H.X.space l = .global
  · rcases global_event D ok k ni hit sp with feed|⟨b,wr⟩
    · obtain ⟨_,_,_,_,_,v,_,ev,_⟩ := feed
      obtain ⟨n,h⟩ := fed.value H.ok (r:=e) (by rw [Reads,acc?,ev]; rfl)
        (by rw [obj,acc?,ev]; rfl)
      simp [rv,acc?,ev,Op.rv?] at h
      change v = .num n at h
      simp [acc?,ev] at ha
      subst op
      simp [h,Op.defined,Val.obj]
    exact (b.numeric wr (History.global_plain D ok ni)).2 op ha
  have tag := History.private_tag ni hit sp
  rw [k] at tag
  exact (core.places ni me hit tag).defined fed ni me hit op ha

end Main
end Lachesis.Backward
#print axioms Lachesis.Backward.Main.Guarded.defined
#print axioms Lachesis.Backward.Main.Guarded.no_window
