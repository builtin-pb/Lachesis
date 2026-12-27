import Kernels.SparseAttention.BankPending

/-! # No pending pipeline wait can be the first unresolved checkpoint -/

namespace Lachesis.SparseAttention.Bank
open Front Exec Progress

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t : Thread k}
  {i j o p n m : Nat} {w : Address}

private theorem activeTile {z : Job} (hz : z ∈ work k H.runs t.1)
    (wait : Pulse t z (Progress.wait n o p)) (hg : gather o) :
    ∃ r j, AtTile k H.runs t.1 (3*(p-1)+(o-229488)/16) r j := by
  unfold gather at hg
  cases wait with
  | @mainReady j _ _ hj hh => exact ⟨_,j,z.p,z.I,on_job hz,hj,by omega⟩
  | _ => omega

def Supplied (H : History k d) (t : Thread k) (o p : Nat) :=
  ∀ seat, Required k H.runs t.1 o (p-1) seat → p ≠ 0 →
    ∃ u j, u.1 = t.1 ∧ H.Here u j ∧ H.AtTick u j (.arrive o (p-1) seat)

theorem Clock.filled (C : Clock H) (wait : H.AtTick t i (.wait w.val (p+1)))
    (done : Supplied H t w.val (p+1)) : (plan H t.1).Filled w p := by
  obtain ⟨_,r⟩ := C.ranked wait w.2.1
  obtain ⟨_,hz,f⟩ := r.when_
  intro s hs
  obtain ⟨raw,owed,h⟩ := all_indices (runs := H.runs) (c := t.1) (o := w.val)
    (n := p) hs (activeTile hz f)
  obtain ⟨u,j,hc,here,site⟩ := done raw owed (by omega)
  rw [← hc] at h
  obtain ⟨a,ha⟩ := C.paid here site w.2.1 h
  exact ⟨a,_,_,_,hc,ha⟩

theorem pipeline {S : Stall k d} {t : Thread k} {x y : Val} {b : S.E}
    (pending : S.Pending t i o p x y b) (cell : Cell o)
    (done : Supplied S.H t o p) : False := by
  have C := clock S.H
  obtain ⟨_,_,tag,_⟩ := C.tag pending.site
  let w : Address := ⟨o,cell,tag.word.2.2⟩
  obtain ⟨e,he⟩ := pending.test
  obtain ⟨u,j,z,m,hc,hz,_⟩ := ready (w := w) C pending.site rfl he
    (by simp [tcgen05,he,CLC.tested]) (proxy_own he (by simp [CLC.tested]))
  have hw : (plan S.H t.1).Word S.H.X w z := hc ▸ hz.word (w := w) C
  refine AnswersLast.not_blocked ?_ (S.blocked _ pending.waits)
  refine answer (D := S.D) (C.rules t.1) S.ok hw (fun _ => rfl) (fun l => ?_)
    pending.ev ?_ (pending.missing rfl)
  · have fp := (Contact.init hz).fp
    rw [hc] at fp
    change l ∈ S.G.fp b ↔ l ∈ S.H.X.fp z
    rw [fp]
    simp [Exec.fp,pending.ev,CLC.waited,Ev.fp,w]
  · rintro j rfl
    exact C.filled pending.site done

end Lachesis.SparseAttention.Bank
