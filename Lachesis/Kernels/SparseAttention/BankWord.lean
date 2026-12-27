import Kernels.SparseAttention.BankFirst

/-! # Isolation of each initialized mbarrier -/

namespace Lachesis.SparseAttention.Bank
open Front Exec

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t u : Thread k} {w : Address}
  {i j m n o p s : Nat} {e a q z : H.E} {v : Val} {b : MbCount} {c : Fin k.nctas}

theorem Contact.fp (h : Contact H t i o e) : H.X.fp e = mb t.1 o := by
  cases h with
  | init f => simp [Exec.fp,f.ev,Ev.fp]
  | seat h => exact h.pay.fp
  | test _ he | wait _ he => simp [Exec.fp,he,CLC.tested,CLC.waited,Ev.fp]

theorem Contact.obj (h : Contact H t i o e) (read : H.X.Reads e) : H.X.obj e := by
  cases h with
  | init f => simp [Reads,Exec.acc?,f.ev,Op.reads] at read
  | seat h => exact (h.pay.update.modifies (Ring2.Mode.upd_obj ..)).obj
  | test _ he | wait _ he => simp [Exec.obj,Exec.acc?,he,CLC.tested,CLC.waited,Op.obj,Cond.obj]

theorem Contact.begun (C : Clock H) (h : Contact H t i w.val e) (read : H.X.Reads e) :
    Begun H t w.val e := by
  cases h with
  | init f => simp [Reads,Exec.acc?,f.ev,Op.reads] at read
  | seat h => exact h.begun C
  | test site he | wait site he =>
    exact ready C site rfl he (by simp [tcgen05,he,CLC.tested,CLC.waited])
      (proxy_own he (by simp [CLC.tested,CLC.waited]))

theorem Fresh.word (C : Clock H) (f : Fresh H t i w.val z b) :
    (plan H t.1).Word H.X w z := by
  have fp : H.X.fp z = mb t.1 w.val := (Contact.init f).fp
  have mem : H.X.In z (sm t.1 w.val) := by
    rw [Exec.In,fp,mb,CLC.mem_word]
    exact ⟨rfl,le_rfl,by omega⟩
  have same {a : H.E} {u : Thread k} {j} (hc : u.1 = t.1) (hit : Contact H u j w.val a) : H.X.SameFp a z :=
    fun l => by rw [Exec.In,Exec.In,fp,hit.fp,hc]
  have reader {e} (hr : H.X.Reads e) (hf : H.X.SameFp e z) (hi : ¬H.X.IsInit e) :
      H.X.Cause z e ∧ H.X.obj e := by
    obtain ⟨u,j,hc,h⟩ := C.contact (w := w) hi ⟨le_rfl,by omega⟩ ((hf _).2 mem)
    obtain ⟨_,_,_,_,hu,g,path⟩ := h.begun (w := w) C hr
    rw [f.unique g (hu.trans hc).symm w.2.1]
    exact ⟨path,h.obj hr⟩
  refine ⟨⟨_,mem⟩,by simp [Writes,Exec.acc?,f.ev,Op.writes],
    by simp [Reads,Exec.acc?,f.ev,Op.reads],?_,?_,
    fun _ hr _ hf hi => .inr (reader hr hf hi).1,?_,?_,?_⟩
  · simp only [plan,empty]
    simp [wv,f.ev,Exec.acc?,MbState.fresh,f.count_eq w.2.1]
  · intro a hw ov _
    by_cases hi : H.X.IsInit a
    · exact .inl ⟨hi,by rintro ⟨_,_,h⟩; rw [f.ev] at h; cases h⟩
    right
    obtain ⟨l,ha,hz⟩ := ov
    rw [Exec.In,fp,mb,smBytesAt,List.mem_map] at hz
    obtain ⟨p,hp,rfl⟩ := hz
    rw [List.mem_range] at hp
    obtain ⟨u,j,hc,hit⟩ := C.contact (w := w) hi ⟨by omega,by omega⟩ ha
    cases hit with
    | init g => exact .inl (g.unique f hc w.2.1)
    | seat h => exact .inr ⟨_,_,_,_,_,hc,h⟩
    | test _ h | wait _ h => simp [Writes,Exec.acc?,h,CLC.tested,CLC.waited,Op.writes] at hw
  · rintro a ⟨_,_,u,j,_,hc,h⟩
    exact same hc (.seat h)
  · rintro q ⟨_,u,j,_,hc,h,he⟩
    exact same hc (.wait h he)
  · rintro a ⟨_,_,u,j,_,hc,h⟩ e hr _ hf hi
    exact .inr ⟨(Contact.seat h).obj (h.pay.update.modifies (Ring2.Mode.upd_obj ..)).reads,(reader hr hf hi).2,
      fun l => (same hc (.seat h) l).trans (hf l).symm⟩

end Lachesis.SparseAttention.Bank
