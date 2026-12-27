import Kernels.AllReduce.TransferIssued
import Kernels.AllReduce.TransferNames
import Kernels.AllReduce.CountPosition

/-! # The two copy groups and their waits

The wait for at most one pending group reports the residual because both
commits precede it. The wait for zero also reports the weight. -/

namespace Lachesis.AllReduce.History.Transfers
open Front Exec Control.NormTransfers
variable {S : Launches} {C : Calls} {H : History S C} {A : H.Control} {B : Buffers A}
    {t : S.Thread} (T : Transfers B) {g d : ℕ} {a e i f : H.E}

theorem issued (hn : 8 ≤ t.1.val%16) (hg : g=1 ∨ g=2)
    (lt : issueAt t g < (A.path t).cut) :
    ∃ i f a, T.Copy t g i f a ∧ ∀ ⦃y z b⦄, H.X.ev y = .own t (t,issueAt t g) 0 (.issue .cpAsync) →
      H.X.ev z = .unit y b → z=f ∨ z=a := by
  obtain ⟨i,f,a,hi,hf,ha,only⟩ := copy_events T.full (((A.path t).agree _ lt).trans
    (congrArg some ((T.norm t hn).copy_record hg)))
  exact ⟨i,f,a,⟨hg,hn,hi,hf,ha⟩,only⟩

theorem copy_once {j k b} (ha : T.Copy t g i f a) (hb : T.Copy t g j k b) : a = b := by
  obtain ⟨hg,hn,hi,_,ea⟩ := ha
  obtain ⟨_,_,hj,_,eb⟩ := hb
  obtain ⟨_,_,_,⟨_,_,_,ef,_⟩,only⟩ := T.issued hn hg ((A.path t).seen (A.aligned t) hi)
  rcases only hi ea with bad|eq
  · subst a; rw [ef] at ea; cases ea
  rcases only hj eb with bad|eq'
  · subst b; rw [ef] at eb; cases eb
  exact eq.trans eq'.symm

theorem origin_read (s : T.Copy t g i f a) :
    H.TensorRead (t.1.val/16) (t.1.val%8) (if g=1 then .residual else .gamma)
      ((if g=1 then 14336*t.2.1.val else 0)+16*t.2.2.val) 16 f := by
  obtain ⟨hg,hn,hi,hf,_⟩ := s
  obtain ⟨hx,hu⟩ := H.norm_dims t hn
  refine .copy (by omega) (by unfold AllReduce.norm; omega) ?_ ?_ hi hf
  · split <;> simp
  · rcases hg with rfl|rfl <;> simp [Arr.size] at hx ⊢ <;> omega

private theorem last_commit (N : A.NormTransfers t) :
    (A.path t).recd (entry t.1.val+43) = ⟨[[.commitGroup false]],[]⟩ := by
  apply N.start
  simp [Norm.loadActs]

private theorem first_commit (N : A.NormTransfers t) :
    (A.path t).recd (entry t.1.val+35) = ⟨[[.commitGroup false]],[]⟩ := by
  apply N.start
  simp [Norm.loadActs]

theorem waited (h : T.Load t g d e) (ne : g ≠ 0) : ∃ i f a w q k,
    T.Copy t g i f a ∧ H.X.ev w = .own t q k (.asyncWait (.group false (if g=1 then 1 else 0))) ∧
    H.X.CommitsBetween false i w ((if g=1 then 1 else 0)+1) ∧ H.X.po w e := by
  obtain ⟨hg,_,hn,he⟩ := h
  let N := T.norm t hn
  have lo := N.lo
  have hi := N.hi
  have pair : g=1 ∨ g=2 := by omega
  have lt : entry t.1.val+43 < N.loadAt g := by
    unfold loadAt
    split_ifs <;> omega
  have cut := (A.path t).seen (A.aligned t) he
  obtain ⟨i,f,a,c,_⟩ := T.issued hn pair ((show issueAt t g < entry t.1.val+43 by
    unfold issueAt; split <;> omega).trans (lt.trans cut))
  have ei := c.2.choose_spec.1
  obtain ⟨y,ey⟩ := A.prior he lt (n:=0) (j:=0) (f:=.commitGroup false)
    (by rw [last_commit N]; rfl)
  rcases pair with rfl|rfl
  · obtain ⟨x,ex⟩ := A.prior ey (show entry t.1.val+35 < entry t.1.val+43 by omega)
      (n:=0) (j:=0) (f:=.commitGroup false) (by rw [first_commit N]; rfl)
    have wait : (A.path t).recd (N.saveAt+2) = ⟨[[.asyncWait (.group false 1)]],[]⟩ :=
      N.save (.tail _ (.head _))
    have before : N.saveAt+2 < N.loadAt 1 := by simp [loadAt]
    obtain ⟨w,ew⟩ := A.prior he before (n:=0) (j:=0) (f:=.asyncWait (.group false 1))
      (by rw [wait]; rfl)
    exact ⟨i,f,a,w,_,_,c,ew,
      ⟨x,H.po ei ex (.inl (by simp [issueAt])),⟨_,_,_,ex⟩,
       y,H.po ex ey (.inl (by omega)),⟨_,_,_,ey⟩,H.po ey ew (.inl (by omega))⟩,
      H.po ew he (.inl before)⟩
  · have before : N.saveAt+61 < N.loadAt 2 := by simp [loadAt]; omega
    obtain ⟨w,ew⟩ := A.prior he before (n:=0) (j:=0) (f:=.asyncWait (.group false 0))
      (by rw [N.wait]; rfl)
    exact ⟨i,f,a,w,_,_,c,ew,
      ⟨y,H.po ei ey (.inl (by simp [issueAt])),⟨_,_,_,ey⟩,H.po ey ew (.inl (by omega))⟩,
      H.po ew he (.inl before)⟩

end Lachesis.AllReduce.History.Transfers
