import Kernels.SparseAttention.MemoryBankValue

/-! # Initialization and atomic accesses on one pipeline word -/

namespace Lachesis.SparseAttention.Bank
open Front Exec

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t u : Thread k} {w : Address}
    {i j o p : Nat} {e f : H.E}

theorem Contact.first (C : Clock H) (x : Contact H t i w.val e) (y : Contact H u j w.val f)
    (same : t.1 = u.1) (only : ¬H.X.Reads e) (ne : e ≠ f) : H.X.Cause e f := by
  have fresh {e : H.E} {t : Thread k} {i : Nat} (g : Contact H t i w.val e)
      (no : ¬H.X.Reads e) : ∃ b, Fresh H t i w.val e b := by
    cases g with
    | init h => exact ⟨_,h⟩
    | seat h => exact (no (h.pay.update.modifies (Ring2.Mode.upd_obj ..)).reads).elim
    | test _ he | wait _ he => exact (no (by simp [Reads,Exec.acc?,he,CLC.tested,CLC.waited,Op.reads])).elim
  obtain ⟨_,seed⟩ := fresh x only
  by_cases rd : H.X.Reads f
  · obtain ⟨_,_,_,_,cta,other,edge⟩ := y.begun (w := w) C rd
    rwa [seed.unique other (same.trans cta.symm) w.2.1]
  obtain ⟨_,other⟩ := fresh y rd
  exact (ne (seed.unique other same w.2.1)).elim

theorem Contact.order (C : Clock H) (x : Contact H t i w.val e) (y : Contact H u j w.val f)
    (same : t.1 = u.1) (ne : e ≠ f) : H.X.AtomicWith e f ∨ H.X.Cause e f ∨ H.X.Cause f e := by
  by_cases a : H.X.Reads e
  · by_cases b : H.X.Reads f
    · exact .inl (.inr ⟨x.obj a,y.obj b,fun l => by rw [Exec.In,Exec.In,x.fp,y.fp,same]⟩)
    · exact .inr (.inr (y.first (w := w) C x same.symm b ne.symm))
  exact .inr (.inl (x.first (w := w) C y same a ne))

theorem Clock.no_overwrite (C : Clock H) {c : Fin k.nctas}
    (hp : w.val ≤ p ∧ p < w.val+8) (co : H.X.co e f)
    (ob : (H.X.wv e).obj) (wo : H.X.WriteOnly f) (ni : ¬H.X.IsInit f)
    (hit : H.X.In e (sm c p)) (hit' : H.X.In f (sm c p)) : False := by
  by_cases init : H.X.IsInit e
  · obtain ⟨l,v,he⟩ := init
    obtain rfl : sm c p = l := by simpa [Exec.In,Exec.fp,he] using hit
    obtain ⟨_,hx⟩ := H.initial (sm c p)
    rw [wv,H.graph.init_unique he hx,hx] at ob
    cases ob
  obtain ⟨_,_,hc,x⟩ := C.contact (w := w) init hp hit
  obtain ⟨_,_,hc',y⟩ := C.contact (w := w) ni hp hit'
  have ne : f ≠ e := by rintro rfl; exact H.ok.wf.co_irrefl _ co
  exact H.ok.co_cycle co (H.ok.co_of_cause wo.1 (H.ok.wf.co_wf _ _ co).1 ⟨_,hit',hit⟩ ne
    (y.first (w := w) C x (hc'.trans hc.symm) wo.2 ne))

end Lachesis.SparseAttention.Bank
#print axioms Lachesis.SparseAttention.Bank.Clock.no_overwrite
