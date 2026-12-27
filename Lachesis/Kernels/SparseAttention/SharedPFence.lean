import Kernels.SparseAttention.SharedPProgram
import Kernels.SparseAttention.MemoryReceipt

/-! # Extracting both probability-buffer fences from performed records -/

namespace Lachesis.SparseAttention.Memory.Publication
open Front

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t : Thread k} {x : H.E}
    {i j n p : Nat} {r : Rec} {v : Val} {y : Ev Loc}

theorem from_store (hw : wp t < 4) (hr : (H.runs t)[i]? = some r) (four : Four r)
    (tag : H.AtTick t j (.arrive 229552 n t.2))
    (issued : H.X.ev x = .own t (t,j) p y) (lt : i < j) :
    ∃ b f, i < b ∧ b < j ∧ H.X.ev f = .own t (t,b) 0 (.fence (.proxy (.sp .shared))) := by
  obtain ⟨_,_,_,_,_,path,step,node,tick⟩ := tag
  obtain ⟨s,z,seen,rule⟩ := through (Checks.program hw) path (List.getElem?_eq_some_iff.mp step).1.le
  obtain rfl := rule.release _ _ tick
  obtain ⟨b,bj,u,hb,proxy,span⟩ := seen nofun
  have ib : i < b := by
    by_contra! bi
    exact span i bi lt r hr four
  unfold Proxy at proxy
  obtain ⟨f,ef⟩ := H.earlier issued (.inl bj) (n := 0) (j := 0)
    (z := .fence (.proxy (.sp .shared))) (by rw [own_at hb,proxy]; rfl)
  exact ⟨b,f,ib,bj,ef⟩

theorem to_store (hw : wp t < 4) (hr : (H.runs t)[i]? = some r) (four : Four r)
    (issued : H.X.ev x = .own t (t,i) p y) {u : H.E} {o : Nat}
    (wait : H.X.ev u = .own t (t,j) 1 (CLC.waited t.1 o n v))
    (lt : j < i) :
    ∃ b f, j < b ∧ b < i ∧ H.X.ev f = .own t (t,b) 0 (.fence (.proxy (.sp .shared))) := by
  obtain ⟨_,script⟩ := H.scripts t
  obtain ⟨_,_,_,_,_,path,node⟩ := script.locate (H.past_of issued) hr
    (by rintro rfl; simp [Four] at four)
  obtain ⟨s,z,seen,rule⟩ := through (Checks.program hw) path (List.getElem?_eq_some_iff.mp hr).1.le
  obtain rfl := rule.vector _ _ _ _ node.2.2.2 four
  obtain ⟨b,bi,r',hb,proxy,span⟩ := seen nofun
  have jb : j < b := by
    by_contra! bj
    obtain ⟨_,_,eq,hit⟩ := H.own wait
    cases eq
    obtain ⟨w,hw,h⟩ := Option.bind_eq_some_iff.mp hit
    rw [show w.own[1]? = none from span j bj lt w hw] at h
    cases h
  unfold Proxy at proxy
  obtain ⟨f,ef⟩ := H.earlier issued (.inl bi) (n := 0) (j := 0)
    (z := .fence (.proxy (.sp .shared))) (by rw [own_at hb,proxy]; rfl)
  exact ⟨b,f,jb,bi,ef⟩

end Lachesis.SparseAttention.Memory.Publication
#print axioms Lachesis.SparseAttention.Memory.Publication.to_store
