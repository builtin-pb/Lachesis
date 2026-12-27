import Kernels.SparseAttention.Cancel
import Proofs.Kit.LemLast
import Proofs.Kit.Events

/-! # The 16-byte scheduler reply

The completion surfaces the write for a reader. Two successive
writes use the same asynchronous proxy. In the reverse direction
the scheduler's shared proxy fence must separate the read from the
next issue. These facts suffice even for a read that is the last
event known so far. -/

namespace Lachesis.SparseAttention.CLC
open Front Exec
variable {k : KLaunch} {E : Type} {X : Exec (ids (Thread k) Nat Nat Loc) E}
    {c raw j : Nat} {i w s r f : E} {u v : Val} {t : Thread k}

structure Written (X : Exec (ids (Thread k) Nat Nat Loc) E) (c raw : Nat) (i w : E) : Prop where
  issue : ∃ t : Thread k, ∃ n, X.ev i = .own t (t,n) 0 (.issue (.tryCancel raw))
  write : X.ev w = .unit i ⟨smBytesAt c 230688 16, .write .weak raw⟩

def Local (X : Exec (ids (Thread k) Nat Nat Loc) E) (c : Nat) : Prop :=
  ∀ l ∈ smBytesAt c 230688 16, X.space l = .shared ∧ X.home l = c

theorem local_of_execution {d : KDecoded} {runs : Thread k → List Rec}
    (hx : (k.prog d).ExecutesUpTo runs X) (c : Nat) : Local X c := by
  obtain ⟨_,_,_,_,_,_,_,sp,home,_⟩ := hx
  intro l hl
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hl
  rw [sp,home]
  exact ⟨rfl,rfl⟩

namespace Written

private theorem footprint (h : Written X c raw i w) : X.fp w = smBytesAt c 230688 16 := by
  simp [Exec.fp,h.write]

private theorem to_write (h : Written X c raw i w) : X.BasePath i w :=
  IssueEdge.base ⟨by simp [Exec.obj,acc?,h.write,Op.obj],by simp [issueOf,h.write]⟩

private theorem async (h : Written X c raw i w) (loc : Local X c) :
    X.proxy w = .async ∧ X.ctaOf w = c := by
  obtain ⟨t,n,hi⟩ := h.issue
  have pr : X.proxy w = .async := by
    simp [Exec.proxy,h.write,Op.operand?,Exec.asyncOp,hi,AsyncOp.asyncProxy,AsyncOp.bulk,Op.obj]
    exact fun l hl => by rw [(loc l hl).1]; decide
  refine ⟨pr,ctaOf_shared pr (fun l hl => loc l ?_) ?_⟩
  · rwa [Exec.In,h.footprint] at hl
  · rw [h.footprint]
    have mem : sm c (230688 + 0) ∈ smBytesAt c 230688 16 :=
      List.mem_map.mpr ⟨0,List.mem_range.mpr (by decide),rfl⟩
    exact List.ne_nil_of_mem mem

private theorem completed (h : Written X c raw i w)
    (pay : X.ev s = .unit i (.signal (mb c 229624) (.mb 0 (-16)) u)) :
    X.CompletedBy w s :=
  ⟨by simp [Exec.obj,acc?,h.write,Op.obj],.inl
    ⟨⟨i,by simp [issueOf,h.write],by simp [issueOf,pay]⟩,
      by simp [Exec.obj,acc?,pay,Access.signal,Op.obj,Upd.obj]⟩⟩

theorem before_read (h : Written X c raw i w)
    (pay : X.ev s = .unit i (.signal (mb c 229624) (.mb 0 (-16)) u))
    (load : X.ev r = .own t (t,j) 0 (.acc ⟨smBytesAt c 230688 16, .read .weak .ret v⟩))
    (edge : X.BasePath s r) : X.Cause w r := by
  obtain ⟨t',n,hi⟩ := h.issue
  have hc := h.completed pay
  have bulk : X.IsBulk w := ⟨i,by simp [issueOf,h.write],by simp [Exec.asyncOp,hi,AsyncOp.bulk]⟩
  have surf : X.Surfaces w s :=
    .inr (.inr (.inr ⟨bulk,hc,.inr (by rintro _ _ _ _ he; rw [pay] at he; cases he)⟩))
  have ne : w ≠ r := by rintro rfl; rw [h.write] at load; cases load
  exact .inl (.cross ne hc.reach surf (.inl (proxy_own load)) edge)

theorem before_write (h : Written X c raw i w) (loc : Local X c)
    (pay : X.ev s = .unit i (.signal (mb c 229624) (.mb 0 (-16)) u))
    {i' w' : E} {raw' : Nat} (later : Written X c raw' i' w') (ne : w ≠ w')
    (edge : X.BasePath s i') : X.Cause w w' := by
  obtain ⟨ha,hc⟩ := h.async loc
  obtain ⟨ha',hc'⟩ := later.async loc
  exact .inl (((h.completed pay).reach.path (edge.trans later.to_write)).one_proxy ne
    (ha.trans ha'.symm) (.inr (hc.trans hc'.symm)))

theorem after_read (h : Written X c raw i w) (loc : Local X c)
    (load : X.ev r = .own t (t,j) 0 (.acc ⟨smBytesAt c 230688 16, .read .weak .ret v⟩))
    {t' : Thread k} {n : Nat}
    (fence : X.ev f = .own t' (t',n) 0 (.fence (.proxy (.sp .shared)))) (cta : X.ctaOf f = c)
    (incoming : X.BaseCause r f) (outgoing : X.BasePath f i) : X.Cause r w := by
  obtain ⟨ha,hc⟩ := h.async loc
  have hf : X.ProxyFence f f w := by
    refine .shared fence ha (hc.trans cta.symm) ?_
    intro l hl
    rw [Exec.In,h.footprint] at hl
    rw [cta]
    exact loc l hl
  have ne : r ≠ w := by rintro rfl; rw [h.write] at load; cases load
  exact .inl (.cross ne incoming (.inl (proxy_own load)) (.inr hf) (outgoing.trans h.to_write))

/-- Every other writer has either completed before this request, or
waited for the reader's acknowledgment before fencing and issuing. -/
theorem value (h : Written X c raw i w) (ok : X.Admitted) (loc : Local X c)
    (width : raw < 2^128)
    (pay : X.ev s = .unit i (.signal (mb c 229624) (.mb 0 (-16)) u))
    (load : X.ev r = .own t (t,j) 0 (.acc ⟨smBytesAt c 230688 16, .read .weak .ret v⟩))
    (edge : X.BasePath s r)
    (others : ∀ w', X.Writes w' → X.Overlap w' r → ¬X.IsInit w' → w' ≠ w →
      ∃ i' raw', Written X c raw' i' w' ∧
        ((∃ s' u', X.ev s' = .unit i' (.signal (mb c 229624) (.mb 0 (-16)) u') ∧
          X.BasePath s' i) ∨
        ∃ f t' n, X.ev f = .own t' (t',n) 0 (.fence (.proxy (.sp .shared))) ∧
          X.ctaOf f = c ∧ X.BaseCause r f ∧ X.BasePath f i')) :
    v = .num raw := by
  have fp : X.fp r = smBytesAt c 230688 16 := by simp [Exec.fp,load,Ev.fp]
  have ne : w ≠ r := by rintro rfl; rw [h.write] at load; cases load
  have read : X.Reads r := by rw [Reads,acc?,load]; rfl
  have write : X.Writes w := by simp [Writes,acc?,h.write,Op.writes]
  have last : X.rv r = X.wv w := by
    refine LemLast.rv_last ok read read.not_init write (h.footprint.trans fp.symm)
      (by rintro ⟨_,_,he⟩; rw [h.write] at he; cases he) ne (h.before_read pay load edge) ?_
      (.inr ⟨raw,8,by rw [wv,acc?,h.write],?_,by rw [fp]; exact width⟩)
    · intro w' hw' ov hi hn _
      obtain ⟨i',raw',other,⟨s',u',hs,earlier⟩|⟨f,t',n,hf,cta,incoming,outgoing⟩⟩ :=
        others w' hw' ov hi hn
      · exact .inl (other.before_write loc hs h hn earlier)
      · exact .inr (other.after_read loc load hf cta incoming outgoing)
    · rw [fp]
      intro l hl
      rw [(loc l hl).1]
      rfl
  simpa [rv,wv,acc?,load,h.write,Op.rv?] using last

end Written
end Lachesis.SparseAttention.CLC
