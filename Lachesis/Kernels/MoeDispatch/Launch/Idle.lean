import Kernels.MoeDispatch.Pending
import Kernels.MoeDispatch.Launch.Local
import Kernels.MoeDispatch.Prepare.Trace
import Kernels.MoeDispatch.Sanitize.Trace
import Kernels.MoeDispatch.Expert.Trace
import Kernels.MoeDispatch.Stage.Trace

/-! # Local grids and the first unfinished round -/

namespace Lachesis.Dispatch.Stall
open Front Exec
variable {S : Launches} {C : Calls} (σ : Stall S C)
    {t : S.Thread} {b : σ.E} {n m : Nat} {rs : Actions}

private theorem pending_record (P : σ.H.Prefix t (fun _ => True))
    (walk : P.toTrack.Walk 0 n (S.prog.env t).code.length m [] rs)
    (hw : σ.Waiting t b) :
    ∃ i k x, σ.X.ev b = .own t (t,i) k x ∧ i < P.cut ∧
      (i,P.recd i) ∈ rs ∧ interrupts (P.recd i) = true := by
  have aligned := P.aligned checks_none.guard (σ.accepts P) P.agrees_none
  have block := hw.1.2.1
  obtain ⟨v,q,k,x,ev⟩ := blocks_thread block
  obtain rfl : v = t := by simpa [thOf,ev] using hw.2
  obtain ⟨_,_,_,hn,_⟩ := σ.hx.upTo
  obtain ⟨i,_,rfl,_⟩ := Prog.own_name hn ev
  have inside := σ.wait_seen P checks_none.guard aligned hw.1 ev
  obtain ⟨j,hj⟩ := σ.wait_own P checks_none.guard aligned hw.1 ev
  obtain ⟨s,hs,hx⟩ := Option.bind_eq_some_iff.mp hj
  have mem : x ∈ (P.recd i).own.flatten :=
    List.mem_flatten.mpr ⟨s,List.mem_of_getElem? hs,List.mem_of_getElem? hx⟩
  refine ⟨_,_,_,ev,inside,?_,?_⟩
  · apply (walk.path.at_step (Nat.zero_le _) (inside.trans_le (P.upper walk))).2.resolve_left
    intro eq
    rw [eq] at mem
    contradiction
  · rw [interrupts,Bool.or_eq_true]
    refine .inr (List.any_eq_true.mpr ⟨x,mem,?_⟩)
    cases x with
    | acc a =>
      simp only [blocks,acc?,ev,Option.any_some] at block
      change a.op.blocks = true
      cases h : a.op with
      | read s u v => rw [h] at block; cases u <;> exact block
      | rmw s u use v =>
        rw [h] at block
        cases use with
        | none => exact block
        | some a => cases a <;> exact block
      | _ => rw [h] at block; exact block
    | _ => simp [blocks,acc?,ev] at block

theorem prepare_pending (P : σ.H.Prefix t (fun _ => True))
    {r u : Nat} (p : Prepare.Plan P r u) (hw : σ.Waiting t b) :
    ∃ k x, σ.X.ev b = .own t (t,Prepare.joinAt (entry t.1.val) u) k x ∧
      Prepare.joinAt (entry t.1.val) u < P.cut := by
  obtain ⟨i,k,x,ev,inside,mem,bad⟩ := σ.pending_record P p.walk hw
  obtain ⟨rfl,_⟩ := p.only mem bad
  exact ⟨_,_,ev,inside⟩

theorem sanitize_pending (hk : t.1.val/8%6 = 2) (hw : σ.Waiting t b) : False := by
  obtain ⟨P⟩ := σ.H.of_issued t (fun _ => True)
  obtain ⟨p⟩ := Sanitize.trace P hk
  obtain ⟨_,_,_,_,_,mem,bad⟩ := σ.pending_record P p.walk hw
  exact Bool.false_ne_true ((p.quiet_at mem).symm.trans bad)

theorem expert_pending (hk : t.1.val/8%6 = 3) (hw : σ.Waiting t b) : False := by
  obtain ⟨P⟩ := σ.H.of_issued t (fun _ => True)
  obtain ⟨p⟩ := Expert.trace P hk
  obtain ⟨_,_,_,_,_,mem,bad⟩ := σ.pending_record P p.walk hw
  exact Bool.false_ne_true ((p.quiet_at mem).symm.trans bad)

theorem stage_pending (P : σ.H.Prefix t (fun _ => True))
    {r x u : Nat} {d : Bool} (p : Stage.Plan P r m x u d) (hw : σ.Waiting t b) :
    d = false ∧ ∃ k y, σ.X.ev b = .own t (t,Stage.joinAt (entry t.1.val) x u m p.count) k y ∧
      Stage.joinAt (entry t.1.val) x u m p.count < P.cut := by
  obtain ⟨i,k,y,ev,inside,mem,bad⟩ := σ.pending_record P p.walk hw
  obtain ⟨staged,rfl,_⟩ := p.only mem bad
  exact ⟨staged,_,_,ev,inside⟩

end Lachesis.Dispatch.Stall

namespace Lachesis.Dispatch.History
open Front
variable {S : Launches} {C : Calls} (H : History S C) {t : S.Thread}

theorem local_exit (hk : t.1.val/8%6 = 0 ∨ t.1.val/8%6 = 2 ∨ t.1.val/8%6 = 3 ∨ t.1.val/8%6 = 4)
    (aligned : ∀ P : H.Prefix t (fun _ => True), P.Aligned) : H.Exits t := by
  refine ⟨fun _ => True,fun P => ⟨aligned P,?_⟩⟩
  rcases hk with hk|hk|hk|hk
  · obtain ⟨p⟩ := Prepare.trace P hk
    exact p.finishes
  · obtain ⟨p⟩ := Sanitize.trace P hk
    exact p.finishes
  · obtain ⟨p⟩ := Expert.trace P hk
    exact p.finishes
  · obtain ⟨p⟩ := Stage.trace P hk
    exact p.finishes

end Lachesis.Dispatch.History
