import Kernels.FA4Backward.Main.ComputeValueClassify
import Kernels.FA4Backward.Main.ComputeValueAlign
import Kernels.FA4Backward.Main.LoadReadEvidence

/-! # Recover the timeline position of a unit from any complete action trace -/

namespace Lachesis.Backward.Main.Tensor
open Front Setup Script Exec Issuer

set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

variable {S : Launches} {D : Setup S} {H : History S} {t u : S.Thread}
  {pos : S.Thread → Nat → Nat} {b : Nat → Nat} {log : List Record}
  {i j x d r c k n g z : Nat} {a e w f : H.E} {op : AsyncOp} {l : Place}
  {p : Product t} {slot : Option Nat}

theorem align_work (path : Load.Evidence D H pos) (hc : S.prog.Complete H.runs)
    (h : Active D t)
    (index : (schedule (actions D) (finish D) t).Positions t 0 (H.runs t) (actions D t) log b)
    (issued : Product.Work H t (b n) op e) :
    b n = pos t n := by
  obtain ⟨o,ev,_⟩ := issued
  obtain ⟨m,j,eq,hj⟩ := H.own ev
  obtain rfl : m = b n := (Prod.mk.inj eq).2.symm
  obtain ⟨q,hr,st,hs,he⟩ :
      ∃ q, (H.runs t)[b n]? = some q ∧ ∃ st, q.own[0]? = some st ∧
        st[j]? = some (.issue op) := by
    simpa only [ownAt,Option.bind_eq_some_iff] using hj
  have loud : ¬Hidden t q := by
    intro hide
    rcases hide.2 st (List.mem_of_getElem? hs) _ (List.mem_of_getElem? he) with
      ⟨_,_,_,_,bad⟩|⟨_,_,bad⟩ <;> cases bad
  rcases index.cover _ _ hr with silent|⟨y,hy,same⟩
  · exact (loud (.quiet silent.1)).elim
  obtain rfl := index.mono.injective same
  have atY := List.getElem?_eq_getElem hy
  obtain ⟨_,_,seen,form,_⟩ := index.seen _ _ atY
  rw [hr] at seen
  obtain rfl := Option.some.inj seen
  obtain ⟨_,_,left⟩ := (path.emb h).finish (Main.complete path.runs hc h)
  exact h.align index left atY fun _ _ sh hide => loud (Hidden.action h atY sh form.1 hide)

theorem from_work (path : Load.Evidence D H pos) (hc : S.prog.Complete H.runs)
    (h : Active D t)
    (index : (schedule (actions D) (finish D) t).Positions t 0 (H.runs t) (actions D t) log b)
    (issued : Product.Work H t (b n) op e) (mem : H.X.IsMemOp e)
    (hit : H.X.In e (some 1,.cell c r d)) :
    Data D H pos c r d e t n op := by
  rw [align_work path hc h index issued] at issued
  obtain ⟨o,ev,body⟩ := issued
  obtain ⟨_,unit⟩ := Exec.unitOf_some body
  have all := census (D:=D) (H:=H) (pos:=pos) (fun _ ht => path.emb ht)
  have visit : Visit H e (some 1,.cell c r d) := ⟨by simp [IsInit,unit],mem,hit⟩
  rcases all visit with g|⟨v,m,a,src⟩|q
  · obtain ⟨_,_,_,_,_,_,bad⟩ := g.1.opens
    rw [unit] at bad
    cases bad
  · obtain ⟨o',event,actual⟩ := src.work
    obtain rfl := Option.some.inj (actual.symm.trans body)
    rw [ev] at event
    simp only [Event.own.injEq,Prod.mk.injEq,Ev.issue.injEq] at event
    obtain ⟨rfl,⟨_,same⟩,_,rfl⟩ := event
    obtain rfl := (path.emb h).mono.injective same
    exact src
  obtain ⟨_,_,_,_,_,_,bad⟩ := q.1.closes
  rw [unit] at bad
  cases bad

end Lachesis.Backward.Main.Tensor
#print axioms Lachesis.Backward.Main.Tensor.from_work
