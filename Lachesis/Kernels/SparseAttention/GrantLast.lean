import Kernels.SparseAttention.GrantFinished
import Kernels.SparseAttention.GrantBegin
import Proofs.Kit.Matrix.Handoff

/-! # The last barrier covers all lane transfers before return -/

namespace Lachesis.SparseAttention.Grant
open Front Exec History Named Progress

variable {k : KLaunch} {d : KDecoded} {H : History k d} {c i : Nat}
    {s : Thread k} {e x y : H.E} {b : Bool}

private theorem positive (H : History k d) (c : Fin k.nctas) :
    0 < rounds k (Progress.work k H.runs c) := by
  have aux {r : Nat} {xs : List Nat} (jobs : Jobs k r xs) :
      0 < rounds k (Progress.route k r 0 0 xs) := by
    cases jobs <;> rw [Progress.route,rounds,List.foldr_cons] <;> omega
  exact aux (H.setup.tasks_jobs H.issued.2.2 c)

theorem released (free : Edge H c y true) (block : s.1.val = c) (hs : wp s < 4)
    (head : H.X.ev e = .own s (s,i) 0 (.issue (if b then .tcSt else .tcLd)))
    (unit : H.X.issueOf x = some e) (plain : H.X.obj x = false) : H.X.BaseCause x y := by
  cases free with
  | @free t l m u _ r hc hw _ hr shape _ he =>
    have hf : Free r := by rcases shape with rfl|rfl <;> exact ⟨_,_,rfl⟩
    have count := returned (by omega) (H.past_of he) hr hf
    have pos := positive H t.1
    obtain ⟨j,lt,eq,_,v,w,hit,mark⟩ := Named.previous (n := rounds k (Progress.work k H.runs t.1)-1)
      (rs := H.runs t) (i := l) (c := t.1) (b := .all) (by omega)
    obtain ⟨q,hq⟩ := H.earlier he (.inl lt) (n := 3) (j := 0)
      (z := passage t.1 .all v w) (by rw [own_at hit,mark.2]; rfl)
    have same : s.1 = t.1 := Fin.ext (block.trans hc.symm)
    obtain ⟨a,p,z,turn,ha,_,sync⟩ := Named.prior hq same
      (by change s.2.val < 128; unfold wp at hs; omega)
    rw [← same] at ha
    obtain ⟨_,_,rec_,arr⟩ := found ha
    have last : Named.turn (H.runs s) s.1 .all p + 1 = rounds k (Progress.work k H.runs s.1) := by
      rw [same,turn]; omega
    obtain ⟨_,_,_,_,ab,bc,cd,hw,hf⟩ := closed hs (H.past_of ha) rec_ arr last head
    have issued : H.X.Issued x e (if b then .tcSt else .tcLd) := ⟨unit,by rw [asyncOp,head]⟩
    have done := issued.wait_before plain hw hf (H.po head hw (.inl ab)) (H.po hw hf (.inl bc))
    have close : H.X.CausalPo q y :=
      ⟨H.po hq he (.inl lt),by simp [Exec.allocator,tcgen05,hq,passage],
       .inr (.inr (.inr (by rw [allocator_acc he,tcgen05,he])))⟩
    exact (done.po_acc (H.po hf ha (.inl cd)) (.inr ⟨_,_,_,hf⟩) ha).path
      ((sync.base (not_restrictedFence_acc ha) (not_restrictedFence_acc hq)).trans close.base)

end Lachesis.SparseAttention.Grant
#print axioms Lachesis.SparseAttention.Grant.released
