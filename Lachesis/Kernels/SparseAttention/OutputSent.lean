import Kernels.SparseAttention.OutputObserve
import Kernels.SparseAttention.OutputFootprint

/-! # From a reads-from proof and one writer per global byte to Final -/

namespace Lachesis.SparseAttention.Output
open Front Box

variable {k : KLaunch} {d : KDecoded} {E : Type}
  {X : Exec (ids (Thread k) Nat Nat Loc) E} {rd cp u : E} {val : Val}
  {r c s w j h e : Nat} {vs : Nat → Nat → Nat}

/-- Derived from the async-group read and copy of `Prog.Executes.store_events`.
No assumption on the number returned by the read. -/
theorem Observed.final (obs : Observed X rd c s w j vs)
    (H : Setup k d) (t : Thread k) (wf : X.WF) (space : X.space = d.V.spaceOf)
    (hr : r < rows k) (hw : w < 2) (hj : j < 4)
    (read : X.ev rd = .unit u ⟨Head.out.bank c s (strip w j),.read .weak (.feed .src) val⟩)
    (copy : X.ev cp = .unit u ⟨Head.out.host k r (strip w j),.copy rd⟩)
    (only : ∀ l ∈ Head.out.host k r (strip w j), ∀ x,
      X.Writes x → ¬X.IsInit x → X.In x l → x = cp)
    (hh : h < 64) (he : e < 512) (owns : strip w j = e/64) :
    Final k X (Arr.out.addr k + 2*(512*(64*r+h)+e)) 2
      (bits (vs h (e%64/8)) (16*(e%8)) 16) := by
  have rf : X.fp rd = Head.out.bank c s (strip w j) := by rw [Exec.fp,read]
  have cf : X.fp cp = Head.out.host k r (strip w j) := by rw [Exec.fp,copy]
  have hr' : X.Reads rd := by rw [Exec.Reads,Exec.acc?,read]; rfl
  have hw' : X.Writes cp := by rw [Exec.Writes,Exec.acc?,copy]; rfl
  have hn : ¬X.IsInit cp := by rintro ⟨_,_,hi⟩; rw [copy] at hi; cases hi
  obtain ⟨N,rv,sent⟩ := obs.sent wf space hw hj hr' rf
  have wv : X.wv cp = .num N := by rw [Exec.wv,Exec.acc?,copy]; exact rv
  refine final_of_unique wf space (fun _ hy => allocated H hr hh he hy)
    (Nat.mod_lt _ (by decide)) hw' hn wv ?_ ?_ ?_
  · rw [cf]
    exact Head.host_nodup (a := .out) H t hr (strip_lt hw hj)
  · intro y hy
    obtain ⟨i,hi,_⟩ := host_index k r hw hj hh he hy owns
    exact only _ (List.mem_of_getElem? hi)
  · intro y hy
    obtain ⟨i,hi,hp⟩ := host_index k r hw hj hh he hy owns
    refine ⟨i,by rwa [cf],?_⟩
    have result := sent i _ hp
    dsimp only at result
    rwa [show e%64%8 = e%8 by omega] at result

end Lachesis.SparseAttention.Output
