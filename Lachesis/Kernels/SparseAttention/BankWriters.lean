import Kernels.SparseAttention.BankProgram
import Kernels.SparseAttention.BankTouch
import Kernels.SparseAttention.GuideProgram
import Kernels.SparseAttention.HangPath

/-! # All writers of the scores, scalars and mask bytes -/

namespace Lachesis.SparseAttention.History
open Front Bank

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t : Thread k} {o i c p : Nat}
    {e w : H.E} {r : Rec}

private theorem shape (past : H.Past t i) (hr : (H.runs t)[i]? = some r)
    (slot : Slot o) (ht : Write r (sm c o)) :
    ∃ fp n, r = ⟨[[.acc ⟨fp,.write .weak n⟩]],[]⟩ ∧
      (Soft.PeerByte o ∧ wp t < 4 ∨ Mask o ∧ wp t = 9 ∧ ln t = o%8 ∧
        t.1.val = c ∧ fp = [sm c o]) := by
  obtain ⟨_,script⟩ := H.scripts t
  obtain ⟨_,_,_,_,x,path,node⟩ := script.locate past hr (by
    rintro rfl
    simp [Write] at ht)
  have pkt := (packet (H := H) H.setup (H.setup.tasks_jobs H.issued.2.2 t.1) path node).1
  rcases pkt.writer slot ht with ⟨ho,hw,fp,n,rfl⟩|⟨ho,hw,hl,s,_,n,rfl⟩
  · exact ⟨fp,n,rfl,.inl ⟨ho,hw⟩⟩
  · have h := ht.touch
    simp [Touch,sm] at h
    exact ⟨_,_,rfl,.inr ⟨ho,hw,by omega,by omega,by simp [sm]; omega⟩⟩

private theorem no_unit {a : Access Loc H.E .unit}
    (slot : Slot o) (he : H.X.ev w = .unit e a) (hw : a.op.writes = true)
    (hl : sm c o ∈ a.fp) : False := by
  obtain ⟨t,i,r,y,u,j,z,ha,hr,hm,hz⟩ := CLC.unit_at he
  rw [hz.fp.1] at hl
  rw [hz.fp.2.1] at hw
  obtain ⟨st,hs,hx⟩ := Option.bind_eq_some_iff.mp hm
  have write : Write r (sm c o) :=
    .inr ⟨st,List.mem_of_getElem? hs,z,List.mem_of_getElem? hx,hw,hl⟩
  obtain ⟨_,_,rfl,_⟩ := shape (H.past_of ha) hr slot write
  simp at hs

theorem writerOf (slot : Slot o) (hw : H.X.Writes w)
    (hl : H.X.In w (sm c o)) (hn : ¬H.X.IsInit w) :
    ∃ t i fp n, (H.runs t)[i]? = some ⟨[[.acc ⟨fp,.write .weak n⟩]],[]⟩ ∧
      H.X.ev w = .own t (t,i) 0 (.acc ⟨fp,.write .weak n⟩) ∧
      (Soft.PeerByte o ∧ wp t < 4 ∨ Mask o ∧ wp t = 9 ∧ ln t = o%8 ∧
        t.1.val = c ∧ fp = [sm c o]) := by
  cases he : H.X.ev w with
  | init => exact (hn ⟨_,_,he⟩).elim
  | unit e a =>
    simp [Exec.Writes,Exec.acc?,he] at hw
    exact (no_unit slot he hw (by simpa [Exec.In,Exec.fp,he] using hl)).elim
  | own t pair p y =>
    obtain ⟨i,j,rfl,ho⟩ := H.own he
    cases y <;> simp [Exec.Writes,Exec.acc?,he] at hw
    rename_i a
    obtain ⟨r,hr,hm⟩ := Option.bind_eq_some_iff.mp ho
    obtain ⟨st,hs,hx⟩ := Option.bind_eq_some_iff.mp hm
    have write : Write r (sm c o) :=
      .inl ⟨st,List.mem_of_getElem? hs,a,List.mem_of_getElem? hx,hw,
        by simpa [Exec.In,Exec.fp,he,Ev.fp] using hl⟩
    obtain ⟨fp,n,rfl,own⟩ := shape (H.past_of he) hr slot write
    have h : p = 0 ∧ a = ⟨fp,.write .weak n⟩ := by
      cases p <;> cases j <;> simp at hm
      exact ⟨rfl,hm.symm⟩
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨_,_,_,_,hr,rfl,own⟩

theorem peers (H : History k d) : Soft.PeerOnly H := by
  intro o ho c e hw hl hn
  obtain ⟨t,i,fp,n,_,he,own⟩ := writerOf (.inl ho) hw hl hn
  rcases own with ⟨_,h⟩|⟨h,_⟩
  · exact ⟨t,i,fp,n,h,he⟩
  · unfold Mask at h
    unfold Soft.PeerByte at ho
    omega

theorem maskWriter (ho : Mask o) (hw : H.X.Writes w)
    (hl : H.X.In w (sm c o)) (hn : ¬H.X.IsInit w) :
    ∃ t i n, (H.runs t)[i]? = some ⟨[[.acc ⟨[sm c o],.write .weak n⟩]],[]⟩ ∧
      H.X.ev w = .own t (t,i) 0 (.acc ⟨[sm c o],.write .weak n⟩) ∧
      wp t = 9 ∧ ln t = o%8 ∧ t.1.val = c := by
  obtain ⟨t,i,fp,n,hr,he,own⟩ := writerOf (.inr ho) hw hl hn
  rcases own with ⟨h,_⟩|⟨_,wh,ln,ct,rfl⟩
  · unfold Mask at ho
    unfold Soft.PeerByte at h
    omega
  · exact ⟨t,i,n,hr,he,wh,ln,ct⟩

end Lachesis.SparseAttention.History
#print axioms Lachesis.SparseAttention.History.peers
#print axioms Lachesis.SparseAttention.History.maskWriter
