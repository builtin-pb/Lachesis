import Kernels.FA4Causal.Tile

/-! # The first lines, which every thread goes through

A script wrote the three walks, a step to a line.
-/

namespace Lachesis.FA4Causal
open Front Flow

variable {k : KLaunch} {d : KDecoded} {q : Call} {t : Thread k} {W : World} {m : Nat}

theorem warp_of (h : Setup k d q) (t : Thread k) : AluOp.apply (.shr 32 false) [t.2.val, 5] = wp t := by
  have := h.tid t
  rw [a_shr_div (P := 32) (by decide), Nat.mod_eq_of_lt (by omega)]
theorem warp_ne (h : Setup k d q) (t : Thread k) (w0 : ¬wp t = 0) : AluOp.apply (.setp .ne 32 false) [wp t, 0] = 1 := by
  have := h.wp_lt t
  rw [a_ne]; exact ind_one (by omega)

/-- The registers of `base` at line 172. -/
def base0 (k : KLaunch) (q : Call) (t : Thread k) : Regs := (base k q t).filter fun p => p.1 != 134 && p.1 != 136

theorem list_lead (w0 : wp t = 0) (e : ln t = W.lead (wp t)) : start W (wp t) (ln t) =
    [⟨0, 0, 0, .shfl 22 (fun _ => adr 0) 0⟩, ⟨0, 0, 1, .shfl 25 (fun _ => wp t) 0⟩, ⟨0, 0, 2, .shfl 26 (fun _ => wp t) 0⟩, ⟨0, 1, 0, .elect 50⟩, ⟨0, 1, 1, .init 0 1⟩, ⟨0, 1, 2, .init 8 1⟩, ⟨0, 2, 0, .elect 58⟩, ⟨0, 2, 1, .init 16 1⟩, ⟨0, 2, 2, .init 24 1⟩, ⟨0, 3, 0, .elect 64⟩, ⟨0, 3, 1, .init 32 1⟩, ⟨0, 3, 2, .init 40 1⟩, ⟨0, 3, 3, .init 48 1⟩, ⟨0, 4, 0, .elect 73⟩, ⟨0, 4, 1, .init 56 1⟩, ⟨0, 4, 2, .init 64 1⟩, ⟨0, 4, 3, .init 72 1⟩, ⟨0, 5, 0, .elect 80⟩, ⟨0, 5, 1, .init 80 1⟩, ⟨0, 5, 2, .init 88 1⟩, ⟨0, 6, 0, .elect 89⟩, ⟨0, 6, 1, .init 96 256⟩, ⟨0, 6, 2, .init 104 256⟩, ⟨0, 7, 0, .elect 95⟩, ⟨0, 7, 1, .init 112 4⟩, ⟨0, 7, 2, .init 120 4⟩, ⟨0, 8, 0, .elect 103⟩, ⟨0, 8, 1, .init 128 1⟩, ⟨0, 8, 2, .init 136 1⟩, ⟨0, 9, 0, .elect 109⟩, ⟨0, 9, 1, .init 144 1⟩, ⟨0, 9, 2, .init 152 1⟩, ⟨0, 10, 0, .elect 116⟩, ⟨0, 10, 1, .init 160 128⟩, ⟨0, 10, 2, .init 168 128⟩, ⟨0, 11, 0, .elect 122⟩, ⟨0, 11, 1, .init 176 128⟩, ⟨0, 11, 2, .init 184 128⟩, ⟨0, 12, 0, .elect 131⟩, ⟨0, 12, 1, .init 192 128⟩, ⟨0, 12, 2, .init 200 128⟩, ⟨0, 13, 0, .elect 137⟩, ⟨0, 13, 1, .init 208 128⟩, ⟨0, 13, 2, .init 216 128⟩, ⟨0, 14, 0, .elect 145⟩, ⟨0, 14, 1, .init 224 32⟩, ⟨0, 14, 2, .init 232 32⟩, ⟨0, 20, 0, .fence (.restricted .mbarInit)⟩, ⟨0, 20, 1, .bar 154 0 0 true⟩, ⟨0, 21, 0, .elect 159⟩, ⟨0, 21, 1, .init answered 1⟩, ⟨0, 21, 2, .elect 167⟩, ⟨0, 21, 3, .init noted 512⟩] ++ (⟨0, 22, 0, .fence (.restricted .mbarInit)⟩ :: ⟨0, 22, 1, .bar 174 0 0 true⟩ :: (if 12 ≤ wp t then [⟨0, 23, 0, .regs 177⟩] else [])) := by
  unfold start only; rw [ite_eq_left w0, ite_eq_left w0]; simp only [ite_eq_left e]; rfl

set_option maxRecDepth 4000 in
theorem start_lead (h : Setup k d q) (hW : W.Lawful k q t.1) (w0 : wp t = 0) (e : ln t = W.lead (wp t)) {n : Nat} {F : List Entry} (cont : Go k d q t n 172 20 (base0 k q t) F) :
    Go k d q t (n + 172) 0 0 [(0, t.2.val), (1, t.1.val % q.blocks), (2, t.1.val / q.blocks % q.heads), (3, t.1.val / (q.blocks * q.heads))]
      (⟨0, 0, 0, .shfl 22 (fun _ => adr 0) 0⟩ :: ⟨0, 0, 1, .shfl 25 (fun _ => wp t) 0⟩ :: ⟨0, 0, 2, .shfl 26 (fun _ => wp t) 0⟩ :: ⟨0, 1, 0, .elect 50⟩ :: ⟨0, 1, 1, .init 0 1⟩ :: ⟨0, 1, 2, .init 8 1⟩ :: ⟨0, 2, 0, .elect 58⟩ :: ⟨0, 2, 1, .init 16 1⟩ :: ⟨0, 2, 2, .init 24 1⟩ :: ⟨0, 3, 0, .elect 64⟩ :: ⟨0, 3, 1, .init 32 1⟩ :: ⟨0, 3, 2, .init 40 1⟩ :: ⟨0, 3, 3, .init 48 1⟩ :: ⟨0, 4, 0, .elect 73⟩ :: ⟨0, 4, 1, .init 56 1⟩ :: ⟨0, 4, 2, .init 64 1⟩ :: ⟨0, 4, 3, .init 72 1⟩ :: ⟨0, 5, 0, .elect 80⟩ :: ⟨0, 5, 1, .init 80 1⟩ :: ⟨0, 5, 2, .init 88 1⟩ :: ⟨0, 6, 0, .elect 89⟩ :: ⟨0, 6, 1, .init 96 256⟩ :: ⟨0, 6, 2, .init 104 256⟩ :: ⟨0, 7, 0, .elect 95⟩ :: ⟨0, 7, 1, .init 112 4⟩ :: ⟨0, 7, 2, .init 120 4⟩ :: ⟨0, 8, 0, .elect 103⟩ :: ⟨0, 8, 1, .init 128 1⟩ :: ⟨0, 8, 2, .init 136 1⟩ :: ⟨0, 9, 0, .elect 109⟩ :: ⟨0, 9, 1, .init 144 1⟩ :: ⟨0, 9, 2, .init 152 1⟩ :: ⟨0, 10, 0, .elect 116⟩ :: ⟨0, 10, 1, .init 160 128⟩ :: ⟨0, 10, 2, .init 168 128⟩ :: ⟨0, 11, 0, .elect 122⟩ :: ⟨0, 11, 1, .init 176 128⟩ :: ⟨0, 11, 2, .init 184 128⟩ :: ⟨0, 12, 0, .elect 131⟩ :: ⟨0, 12, 1, .init 192 128⟩ :: ⟨0, 12, 2, .init 200 128⟩ :: ⟨0, 13, 0, .elect 137⟩ :: ⟨0, 13, 1, .init 208 128⟩ :: ⟨0, 13, 2, .init 216 128⟩ :: ⟨0, 14, 0, .elect 145⟩ :: ⟨0, 14, 1, .init 224 32⟩ :: ⟨0, 14, 2, .init 232 32⟩ :: ⟨0, 20, 0, .fence (.restricted .mbarInit)⟩ :: ⟨0, 20, 1, .bar 154 0 0 true⟩ :: ⟨0, 21, 0, .elect 159⟩ :: ⟨0, 21, 1, .init answered 1⟩ :: ⟨0, 21, 2, .elect 167⟩ :: ⟨0, 21, 3, .init noted 512⟩ :: F) := by
  refine Go.par h (i := 0) (o := 0) rfl rfl rfl rfl (by decide) (by decide) ?_
  rw [h.host.lengths.1]
  refine Go.par h (i := 1) (o := 0) rfl rfl rfl rfl (by decide) (by decide) ?_
  rw [h.host.lengths.2]
  refine Go.par h (i := 4) (o := 32) rfl rfl rfl rfl (by decide) (by decide) ?_
  rw [h.host.lse.2.2]
  refine Go.par h (i := 4) (o := 24) rfl rfl rfl rfl (by decide) (by decide) ?_
  rw [h.host.lse.2.1]
  refine Go.par h (i := 4) (o := 0) rfl rfl rfl rfl (by decide) (by decide) ?_
  rw [h.host.lse.1]
  refine Flow.Go.alu (h.text t) rfl rfl rfl rfl rfl (w := 1572864) rfl ?_
  refine Flow.Go.alu (h.text t) rfl rfl rfl rfl rfl (w := 1835008) rfl ?_
  refine Flow.Go.alu (h.text t) rfl rfl rfl rfl rfl (w := 2097152) rfl ?_
  refine Flow.Go.alu (h.text t) rfl rfl rfl rfl rfl (w := 2359296) rfl ?_
  refine Go.par2 h (i := 18) (o := 8) rfl rfl rfl rfl (by decide) (by decide) ?_
  refine Go.par h (i := 18) (o := 4) rfl rfl rfl rfl (by decide) (by decide) ?_
  refine Go.par h (i := 18) (o := 0) rfl rfl rfl rfl (by decide) (by decide) ?_
  rw [h.host.dividers.2.1.1]
  refine Go.par2 h (i := 20) (o := 8) rfl rfl rfl rfl (by decide) (by decide) ?_
  refine Go.par h (i := 20) (o := 4) rfl rfl rfl rfl (by decide) (by decide) ?_
  refine Go.par h (i := 20) (o := 0) rfl rfl rfl rfl (by decide) (by decide) ?_
  rw [h.host.dividers.2.2.1.1]
  refine Go.par2 h (i := 22) (o := 8) rfl rfl rfl rfl (by decide) (by decide) ?_
  refine Go.par h (i := 22) (o := 4) rfl rfl rfl rfl (by decide) (by decide) ?_
  refine Go.par h (i := 22) (o := 0) rfl rfl rfl rfl (by decide) (by decide) ?_
  rw [h.host.dividers.2.2.2.1.1]
  refine Go.par2 h (i := 24) (o := 8) rfl rfl rfl rfl (by decide) (by decide) ?_
  refine Go.par h (i := 24) (o := 4) rfl rfl rfl rfl (by decide) (by decide) ?_
  refine Go.par h (i := 24) (o := 0) rfl rfl rfl rfl (by decide) (by decide) ?_
  rw [h.host.dividers.2.2.2.2.1]
  refine Flow.Go.alu (h.text t) rfl rfl rfl rfl rfl (w := adr 0) (adr_eq 0).symm ?_
  refine Go.shfl h (f := fun _ => adr 0) rfl rfl (by decide) rfl (by rw [adr_eq]; rfl) ?_
  refine Flow.Go.alu (h.text t) rfl rfl rfl rfl rfl (w := t.2.val) rfl ?_
  refine Flow.Go.alu (h.text t) rfl rfl rfl rfl rfl (w := wp t) (warp_of h t) ?_
  refine Go.shfl h (f := fun _ => wp t) rfl rfl (by decide) rfl (by have := h.wp_lt t; omega) ?_
  refine Go.shfl h (f := fun _ => wp t) rfl rfl (by decide) rfl (by have := h.wp_lt t; omega) ?_
  refine Flow.Go.alu (h.text t) rfl rfl rfl rfl rfl (w := 0) (by rw [w0]; rfl) ?_
  refine Go.no h rfl rfl rfl ?_
  refine Flow.Go.alu (h.text t) rfl rfl rfl rfl rfl (w := 1572864) rfl ?_
  refine Flow.Go.alu (h.text t) rfl rfl rfl rfl rfl (w := 1) rfl ?_
  refine Flow.Go.alu (h.text t) rfl rfl rfl rfl rfl (w := 4398048083968) rfl ?_
  refine Flow.Go.alu (h.text t) rfl rfl rfl rfl rfl (w := 4398048083968) rfl ?_
  refine Go.prefetch h (i := 0) (by decide) rfl rfl rfl ?_
  refine Flow.Go.alu (h.text t) rfl rfl rfl rfl rfl (w := 1835008) rfl ?_
  refine Flow.Go.alu (h.text t) rfl rfl rfl rfl rfl (w := 1) rfl ?_
  refine Flow.Go.alu (h.text t) rfl rfl rfl rfl rfl (w := 4398048346112) rfl ?_
  refine Flow.Go.alu (h.text t) rfl rfl rfl rfl rfl (w := 4398048346112) rfl ?_
  refine Go.prefetch h (i := 1) (by decide) rfl rfl rfl ?_
  refine Flow.Go.alu (h.text t) rfl rfl rfl rfl rfl (w := 2097152) rfl ?_
  refine Flow.Go.alu (h.text t) rfl rfl rfl rfl rfl (w := 1) rfl ?_
  refine Flow.Go.alu (h.text t) rfl rfl rfl rfl rfl (w := 4398048608256) rfl ?_
  refine Flow.Go.alu (h.text t) rfl rfl rfl rfl rfl (w := 4398048608256) rfl ?_
  refine Go.prefetch h (i := 2) (by decide) rfl rfl rfl ?_
  refine Flow.Go.alu (h.text t) rfl rfl rfl rfl rfl (w := 2359296) rfl ?_
  refine Flow.Go.alu (h.text t) rfl rfl rfl rfl rfl (w := 1) rfl ?_
  refine Flow.Go.alu (h.text t) rfl rfl rfl rfl rfl (w := 4398048870400) rfl ?_
  refine Flow.Go.alu (h.text t) rfl rfl rfl rfl rfl (w := 4398048870400) rfl ?_
  refine Go.prefetch h (i := 3) (by decide) rfl rfl rfl ?_
  refine Go.no h rfl rfl rfl ?_
  refine Go.elect h rfl rfl (by decide) (hW.lead _) ?_
  rw [show ind (ln t = W.lead (wp t)) = 1 from ind_one e]
  refine Flow.Go.alu (h.text t) rfl rfl rfl rfl rfl (w := 0) rfl ?_
  refine Go.no h rfl rfl rfl ?_
  refine Flow.Go.alu (h.text t) rfl rfl rfl rfl rfl (w := 1) rfl ?_
  refine Go.init h rfl rfl (opd_adr (o := 0) rfl rfl (by decide)) rfl (by decide) (by decide) rfl rfl ?_
  refine Go.init h rfl rfl (opd_adr (o := 0) rfl rfl (by decide)) rfl (by decide) (by decide) rfl rfl ?_
  refine Flow.Go.alu (h.text t) rfl rfl rfl rfl rfl (w := adr 16) (adr_add32 (by decide)) ?_
  refine Go.no h rfl rfl rfl ?_
  refine Go.elect h rfl rfl (by decide) (hW.lead _) ?_
  rw [show ind (ln t = W.lead (wp t)) = 1 from ind_one e]
  refine Flow.Go.alu (h.text t) rfl rfl rfl rfl rfl (w := 0) rfl ?_
  refine Go.no h rfl rfl rfl ?_
  refine Flow.Go.alu (h.text t) rfl rfl rfl rfl rfl (w := 1) rfl ?_
  refine Go.init h rfl rfl (opd_adr (o := 16) rfl rfl (by decide)) rfl (by decide) (by decide) rfl rfl ?_
  refine Go.init h rfl rfl (opd_adr (o := 0) rfl rfl (by decide)) rfl (by decide) (by decide) rfl rfl ?_
  refine Go.elect h rfl rfl (by decide) (hW.lead _) ?_
  rw [show ind (ln t = W.lead (wp t)) = 1 from ind_one e]
  refine Flow.Go.alu (h.text t) rfl rfl rfl rfl rfl (w := 0) rfl ?_
  refine Go.no h rfl rfl rfl ?_
  refine Flow.Go.alu (h.text t) rfl rfl rfl rfl rfl (w := 1) rfl ?_
  refine Go.init h rfl rfl (opd_adr (o := 0) rfl rfl (by decide)) rfl (by decide) (by decide) rfl rfl ?_
  refine Go.init h rfl rfl (opd_adr (o := 0) rfl rfl (by decide)) rfl (by decide) (by decide) rfl rfl ?_
  refine Go.init h rfl rfl (opd_adr (o := 0) rfl rfl (by decide)) rfl (by decide) (by decide) rfl rfl ?_
  refine Flow.Go.alu (h.text t) rfl rfl rfl rfl rfl (w := adr 80) (adr_add32 (by decide)) ?_
  refine Go.no h rfl rfl rfl ?_
  refine Go.elect h rfl rfl (by decide) (hW.lead _) ?_
  rw [show ind (ln t = W.lead (wp t)) = 1 from ind_one e]
  refine Flow.Go.alu (h.text t) rfl rfl rfl rfl rfl (w := 0) rfl ?_
  refine Go.no h rfl rfl rfl ?_
  refine Flow.Go.alu (h.text t) rfl rfl rfl rfl rfl (w := 1) rfl ?_
  refine Go.init h rfl rfl (opd_adr (o := 0) rfl rfl (by decide)) rfl (by decide) (by decide) rfl rfl ?_
  refine Go.init h rfl rfl (opd_adr (o := 0) rfl rfl (by decide)) rfl (by decide) (by decide) rfl rfl ?_
  refine Go.init h rfl rfl (opd_adr (o := 0) rfl rfl (by decide)) rfl (by decide) (by decide) rfl rfl ?_
  refine Go.elect h rfl rfl (by decide) (hW.lead _) ?_
  rw [show ind (ln t = W.lead (wp t)) = 1 from ind_one e]
  refine Flow.Go.alu (h.text t) rfl rfl rfl rfl rfl (w := 0) rfl ?_
  refine Go.no h rfl rfl rfl ?_
  refine Flow.Go.alu (h.text t) rfl rfl rfl rfl rfl (w := 1) rfl ?_
  refine Go.init h rfl rfl (opd_adr (o := 80) rfl rfl (by decide)) rfl (by decide) (by decide) rfl rfl ?_
  refine Go.init h rfl rfl (opd_adr (o := 0) rfl rfl (by decide)) rfl (by decide) (by decide) rfl rfl ?_
  refine Flow.Go.alu (h.text t) rfl rfl rfl rfl rfl (w := adr 112) (adr_add32 (by decide)) ?_
  refine Flow.Go.alu (h.text t) rfl rfl rfl rfl rfl (w := adr 96) (adr_add32 (by decide)) ?_
  refine Go.no h rfl rfl rfl ?_
  refine Go.elect h rfl rfl (by decide) (hW.lead _) ?_
  rw [show ind (ln t = W.lead (wp t)) = 1 from ind_one e]
  refine Flow.Go.alu (h.text t) rfl rfl rfl rfl rfl (w := 0) rfl ?_
  refine Go.no h rfl rfl rfl ?_
  refine Flow.Go.alu (h.text t) rfl rfl rfl rfl rfl (w := 256) rfl ?_
  refine Go.init h rfl rfl (opd_adr (o := 96) rfl rfl (by decide)) rfl (by decide) (by decide) rfl rfl ?_
  refine Go.init h rfl rfl (opd_adr (o := 0) rfl rfl (by decide)) rfl (by decide) (by decide) rfl rfl ?_
  refine Go.elect h rfl rfl (by decide) (hW.lead _) ?_
  rw [show ind (ln t = W.lead (wp t)) = 1 from ind_one e]
  refine Flow.Go.alu (h.text t) rfl rfl rfl rfl rfl (w := 0) rfl ?_
  refine Go.no h rfl rfl rfl ?_
  refine Flow.Go.alu (h.text t) rfl rfl rfl rfl rfl (w := 4) rfl ?_
  refine Go.init h rfl rfl (opd_adr (o := 112) rfl rfl (by decide)) rfl (by decide) (by decide) rfl rfl ?_
  refine Go.init h rfl rfl (opd_adr (o := 0) rfl rfl (by decide)) rfl (by decide) (by decide) rfl rfl ?_
  refine Flow.Go.alu (h.text t) rfl rfl rfl rfl rfl (w := adr 144) (adr_add32 (by decide)) ?_
  refine Go.no h rfl rfl rfl ?_
  refine Go.elect h rfl rfl (by decide) (hW.lead _) ?_
  rw [show ind (ln t = W.lead (wp t)) = 1 from ind_one e]
  refine Flow.Go.alu (h.text t) rfl rfl rfl rfl rfl (w := 0) rfl ?_
  refine Go.no h rfl rfl rfl ?_
  refine Flow.Go.alu (h.text t) rfl rfl rfl rfl rfl (w := 1) rfl ?_
  refine Go.init h rfl rfl (opd_adr (o := 0) rfl rfl (by decide)) rfl (by decide) (by decide) rfl rfl ?_
  refine Go.init h rfl rfl (opd_adr (o := 0) rfl rfl (by decide)) rfl (by decide) (by decide) rfl rfl ?_
  refine Go.elect h rfl rfl (by decide) (hW.lead _) ?_
  rw [show ind (ln t = W.lead (wp t)) = 1 from ind_one e]
  refine Flow.Go.alu (h.text t) rfl rfl rfl rfl rfl (w := 0) rfl ?_
  refine Go.no h rfl rfl rfl ?_
  refine Flow.Go.alu (h.text t) rfl rfl rfl rfl rfl (w := 1) rfl ?_
  refine Go.init h rfl rfl (opd_adr (o := 144) rfl rfl (by decide)) rfl (by decide) (by decide) rfl rfl ?_
  refine Go.init h rfl rfl (opd_adr (o := 0) rfl rfl (by decide)) rfl (by decide) (by decide) rfl rfl ?_
  refine Go.no h rfl rfl rfl ?_
  refine Go.elect h rfl rfl (by decide) (hW.lead _) ?_
  rw [show ind (ln t = W.lead (wp t)) = 1 from ind_one e]
  refine Flow.Go.alu (h.text t) rfl rfl rfl rfl rfl (w := 0) rfl ?_
  refine Go.no h rfl rfl rfl ?_
  refine Flow.Go.alu (h.text t) rfl rfl rfl rfl rfl (w := 128) rfl ?_
  refine Go.init h rfl rfl (opd_adr (o := 0) rfl rfl (by decide)) rfl (by decide) (by decide) rfl rfl ?_
  refine Go.init h rfl rfl (opd_adr (o := 0) rfl rfl (by decide)) rfl (by decide) (by decide) rfl rfl ?_
  refine Go.elect h rfl rfl (by decide) (hW.lead _) ?_
  rw [show ind (ln t = W.lead (wp t)) = 1 from ind_one e]
  refine Flow.Go.alu (h.text t) rfl rfl rfl rfl rfl (w := 0) rfl ?_
  refine Go.no h rfl rfl rfl ?_
  refine Flow.Go.alu (h.text t) rfl rfl rfl rfl rfl (w := 128) rfl ?_
  refine Go.init h rfl rfl (opd_adr (o := 0) rfl rfl (by decide)) rfl (by decide) (by decide) rfl rfl ?_
  refine Go.init h rfl rfl (opd_adr (o := 0) rfl rfl (by decide)) rfl (by decide) (by decide) rfl rfl ?_
  refine Flow.Go.alu (h.text t) rfl rfl rfl rfl rfl (w := adr 208) (adr_add32 (by decide)) ?_
  refine Flow.Go.alu (h.text t) rfl rfl rfl rfl rfl (w := adr 192) (adr_add32 (by decide)) ?_
  refine Go.no h rfl rfl rfl ?_
  refine Go.elect h rfl rfl (by decide) (hW.lead _) ?_
  rw [show ind (ln t = W.lead (wp t)) = 1 from ind_one e]
  refine Flow.Go.alu (h.text t) rfl rfl rfl rfl rfl (w := 0) rfl ?_
  refine Go.no h rfl rfl rfl ?_
  refine Flow.Go.alu (h.text t) rfl rfl rfl rfl rfl (w := 128) rfl ?_
  refine Go.init h rfl rfl (opd_adr (o := 192) rfl rfl (by decide)) rfl (by decide) (by decide) rfl rfl ?_
  refine Go.init h rfl rfl (opd_adr (o := 0) rfl rfl (by decide)) rfl (by decide) (by decide) rfl rfl ?_
  refine Go.elect h rfl rfl (by decide) (hW.lead _) ?_
  rw [show ind (ln t = W.lead (wp t)) = 1 from ind_one e]
  refine Flow.Go.alu (h.text t) rfl rfl rfl rfl rfl (w := 0) rfl ?_
  refine Go.no h rfl rfl rfl ?_
  refine Flow.Go.alu (h.text t) rfl rfl rfl rfl rfl (w := 128) rfl ?_
  refine Go.init h rfl rfl (opd_adr (o := 208) rfl rfl (by decide)) rfl (by decide) (by decide) rfl rfl ?_
  refine Go.init h rfl rfl (opd_adr (o := 0) rfl rfl (by decide)) rfl (by decide) (by decide) rfl rfl ?_
  refine Flow.Go.alu (h.text t) rfl rfl rfl rfl rfl (w := adr 224) (adr_add32 (by decide)) ?_
  refine Go.no h rfl rfl rfl ?_
  refine Go.elect h rfl rfl (by decide) (hW.lead _) ?_
  rw [show ind (ln t = W.lead (wp t)) = 1 from ind_one e]
  refine Flow.Go.alu (h.text t) rfl rfl rfl rfl rfl (w := 0) rfl ?_
  refine Go.no h rfl rfl rfl ?_
  refine Flow.Go.alu (h.text t) rfl rfl rfl rfl rfl (w := 32) rfl ?_
  refine Go.init h rfl rfl (opd_adr (o := 224) rfl rfl (by decide)) rfl (by decide) (by decide) rfl rfl ?_
  refine Go.init h rfl rfl (opd_adr (o := 0) rfl rfl (by decide)) rfl (by decide) (by decide) rfl rfl ?_
  refine Flow.Go.alu (h.text t) rfl rfl rfl rfl rfl (w := adr 2336) (adr_add32 (by decide)) ?_
  refine Flow.Go.alu (h.text t) rfl rfl rfl rfl rfl (w := 0) (by rw [w0]; rfl) ?_
  refine Go.fence h rfl rfl ?_
  refine Go.bar h (i := 0) rfl rfl rfl (.inl rfl) (.inl ⟨rfl, rfl⟩) ?_
  refine Flow.Go.alu (h.text t) rfl rfl rfl rfl rfl (w := t.1.val % q.blocks) rfl ?_
  refine Flow.Go.alu (h.text t) rfl rfl rfl rfl rfl (w := t.1.val / q.blocks % q.heads) rfl ?_
  refine Flow.Go.alu (h.text t) rfl rfl rfl rfl rfl (w := t.1.val / (q.blocks * q.heads)) rfl ?_
  refine Go.no h rfl rfl rfl ?_
  refine Go.elect h rfl rfl (by decide) (hW.lead _) ?_
  rw [show ind (ln t = W.lead (wp t)) = 1 from ind_one e]
  refine Flow.Go.alu (h.text t) rfl rfl rfl rfl rfl (w := 0) rfl ?_
  refine Go.no h rfl rfl rfl ?_
  refine Flow.Go.alu (h.text t) rfl rfl rfl rfl rfl (w := 1) rfl ?_
  refine Go.init h rfl rfl (opd_adr (o := 2336) rfl rfl (by decide)) rfl (by decide) (by decide) rfl rfl ?_
  refine Flow.Go.alu (h.text t) rfl rfl rfl rfl rfl (w := 0) (by rw [w0]; rfl) ?_
  refine Flow.Go.alu (h.text t) rfl rfl rfl rfl rfl (w := adr 2344) (adr_add32 (by decide)) ?_
  refine Go.no h rfl rfl rfl ?_
  refine Go.elect h rfl rfl (by decide) (hW.lead _) ?_
  rw [show ind (ln t = W.lead (wp t)) = 1 from ind_one e]
  refine Flow.Go.alu (h.text t) rfl rfl rfl rfl rfl (w := 0) rfl ?_
  refine Go.no h rfl rfl rfl ?_
  refine Flow.Go.alu (h.text t) rfl rfl rfl rfl rfl (w := 512) rfl ?_
  refine Go.init h rfl rfl (opd_adr (o := 2344) rfl rfl (by decide)) rfl (by decide) (by decide) rfl rfl ?_
  exact Go.keep (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩) cont

theorem list_lane (w0 : wp t = 0) (e : ¬ln t = W.lead (wp t)) : start W (wp t) (ln t) =
    [⟨0, 0, 0, .shfl 22 (fun _ => adr 0) 0⟩, ⟨0, 0, 1, .shfl 25 (fun _ => wp t) 0⟩, ⟨0, 0, 2, .shfl 26 (fun _ => wp t) 0⟩, ⟨0, 1, 0, .elect 50⟩, ⟨0, 2, 0, .elect 58⟩, ⟨0, 3, 0, .elect 64⟩, ⟨0, 4, 0, .elect 73⟩, ⟨0, 5, 0, .elect 80⟩, ⟨0, 6, 0, .elect 89⟩, ⟨0, 7, 0, .elect 95⟩, ⟨0, 8, 0, .elect 103⟩, ⟨0, 9, 0, .elect 109⟩, ⟨0, 10, 0, .elect 116⟩, ⟨0, 11, 0, .elect 122⟩, ⟨0, 12, 0, .elect 131⟩, ⟨0, 13, 0, .elect 137⟩, ⟨0, 14, 0, .elect 145⟩, ⟨0, 20, 0, .fence (.restricted .mbarInit)⟩, ⟨0, 20, 1, .bar 154 0 0 true⟩, ⟨0, 21, 0, .elect 159⟩, ⟨0, 21, 2, .elect 167⟩] ++ (⟨0, 22, 0, .fence (.restricted .mbarInit)⟩ :: ⟨0, 22, 1, .bar 174 0 0 true⟩ :: (if 12 ≤ wp t then [⟨0, 23, 0, .regs 177⟩] else [])) := by
  unfold start only; rw [ite_eq_left w0, ite_eq_left w0]; simp only [ite_eq_right e]; rfl

set_option maxRecDepth 4000 in
theorem start_lane (h : Setup k d q) (hW : W.Lawful k q t.1) (w0 : wp t = 0) (e : ¬ln t = W.lead (wp t)) {n : Nat} {F : List Entry} (cont : Go k d q t n 172 20 (base0 k q t) F) :
    Go k d q t (n + 124) 0 0 [(0, t.2.val), (1, t.1.val % q.blocks), (2, t.1.val / q.blocks % q.heads), (3, t.1.val / (q.blocks * q.heads))]
      (⟨0, 0, 0, .shfl 22 (fun _ => adr 0) 0⟩ :: ⟨0, 0, 1, .shfl 25 (fun _ => wp t) 0⟩ :: ⟨0, 0, 2, .shfl 26 (fun _ => wp t) 0⟩ :: ⟨0, 1, 0, .elect 50⟩ :: ⟨0, 2, 0, .elect 58⟩ :: ⟨0, 3, 0, .elect 64⟩ :: ⟨0, 4, 0, .elect 73⟩ :: ⟨0, 5, 0, .elect 80⟩ :: ⟨0, 6, 0, .elect 89⟩ :: ⟨0, 7, 0, .elect 95⟩ :: ⟨0, 8, 0, .elect 103⟩ :: ⟨0, 9, 0, .elect 109⟩ :: ⟨0, 10, 0, .elect 116⟩ :: ⟨0, 11, 0, .elect 122⟩ :: ⟨0, 12, 0, .elect 131⟩ :: ⟨0, 13, 0, .elect 137⟩ :: ⟨0, 14, 0, .elect 145⟩ :: ⟨0, 20, 0, .fence (.restricted .mbarInit)⟩ :: ⟨0, 20, 1, .bar 154 0 0 true⟩ :: ⟨0, 21, 0, .elect 159⟩ :: ⟨0, 21, 2, .elect 167⟩ :: F) := by
  refine Go.par h (i := 0) (o := 0) rfl rfl rfl rfl (by decide) (by decide) ?_
  rw [h.host.lengths.1]
  refine Go.par h (i := 1) (o := 0) rfl rfl rfl rfl (by decide) (by decide) ?_
  rw [h.host.lengths.2]
  refine Go.par h (i := 4) (o := 32) rfl rfl rfl rfl (by decide) (by decide) ?_
  rw [h.host.lse.2.2]
  refine Go.par h (i := 4) (o := 24) rfl rfl rfl rfl (by decide) (by decide) ?_
  rw [h.host.lse.2.1]
  refine Go.par h (i := 4) (o := 0) rfl rfl rfl rfl (by decide) (by decide) ?_
  rw [h.host.lse.1]
  refine Flow.Go.alu (h.text t) rfl rfl rfl rfl rfl (w := 1572864) rfl ?_
  refine Flow.Go.alu (h.text t) rfl rfl rfl rfl rfl (w := 1835008) rfl ?_
  refine Flow.Go.alu (h.text t) rfl rfl rfl rfl rfl (w := 2097152) rfl ?_
  refine Flow.Go.alu (h.text t) rfl rfl rfl rfl rfl (w := 2359296) rfl ?_
  refine Go.par2 h (i := 18) (o := 8) rfl rfl rfl rfl (by decide) (by decide) ?_
  refine Go.par h (i := 18) (o := 4) rfl rfl rfl rfl (by decide) (by decide) ?_
  refine Go.par h (i := 18) (o := 0) rfl rfl rfl rfl (by decide) (by decide) ?_
  rw [h.host.dividers.2.1.1]
  refine Go.par2 h (i := 20) (o := 8) rfl rfl rfl rfl (by decide) (by decide) ?_
  refine Go.par h (i := 20) (o := 4) rfl rfl rfl rfl (by decide) (by decide) ?_
  refine Go.par h (i := 20) (o := 0) rfl rfl rfl rfl (by decide) (by decide) ?_
  rw [h.host.dividers.2.2.1.1]
  refine Go.par2 h (i := 22) (o := 8) rfl rfl rfl rfl (by decide) (by decide) ?_
  refine Go.par h (i := 22) (o := 4) rfl rfl rfl rfl (by decide) (by decide) ?_
  refine Go.par h (i := 22) (o := 0) rfl rfl rfl rfl (by decide) (by decide) ?_
  rw [h.host.dividers.2.2.2.1.1]
  refine Go.par2 h (i := 24) (o := 8) rfl rfl rfl rfl (by decide) (by decide) ?_
  refine Go.par h (i := 24) (o := 4) rfl rfl rfl rfl (by decide) (by decide) ?_
  refine Go.par h (i := 24) (o := 0) rfl rfl rfl rfl (by decide) (by decide) ?_
  rw [h.host.dividers.2.2.2.2.1]
  refine Flow.Go.alu (h.text t) rfl rfl rfl rfl rfl (w := adr 0) (adr_eq 0).symm ?_
  refine Go.shfl h (f := fun _ => adr 0) rfl rfl (by decide) rfl (by rw [adr_eq]; rfl) ?_
  refine Flow.Go.alu (h.text t) rfl rfl rfl rfl rfl (w := t.2.val) rfl ?_
  refine Flow.Go.alu (h.text t) rfl rfl rfl rfl rfl (w := wp t) (warp_of h t) ?_
  refine Go.shfl h (f := fun _ => wp t) rfl rfl (by decide) rfl (by have := h.wp_lt t; omega) ?_
  refine Go.shfl h (f := fun _ => wp t) rfl rfl (by decide) rfl (by have := h.wp_lt t; omega) ?_
  refine Flow.Go.alu (h.text t) rfl rfl rfl rfl rfl (w := 0) (by rw [w0]; rfl) ?_
  refine Go.no h rfl rfl rfl ?_
  refine Flow.Go.alu (h.text t) rfl rfl rfl rfl rfl (w := 1572864) rfl ?_
  refine Flow.Go.alu (h.text t) rfl rfl rfl rfl rfl (w := 1) rfl ?_
  refine Flow.Go.alu (h.text t) rfl rfl rfl rfl rfl (w := 4398048083968) rfl ?_
  refine Flow.Go.alu (h.text t) rfl rfl rfl rfl rfl (w := 4398048083968) rfl ?_
  refine Go.prefetch h (i := 0) (by decide) rfl rfl rfl ?_
  refine Flow.Go.alu (h.text t) rfl rfl rfl rfl rfl (w := 1835008) rfl ?_
  refine Flow.Go.alu (h.text t) rfl rfl rfl rfl rfl (w := 1) rfl ?_
  refine Flow.Go.alu (h.text t) rfl rfl rfl rfl rfl (w := 4398048346112) rfl ?_
  refine Flow.Go.alu (h.text t) rfl rfl rfl rfl rfl (w := 4398048346112) rfl ?_
  refine Go.prefetch h (i := 1) (by decide) rfl rfl rfl ?_
  refine Flow.Go.alu (h.text t) rfl rfl rfl rfl rfl (w := 2097152) rfl ?_
  refine Flow.Go.alu (h.text t) rfl rfl rfl rfl rfl (w := 1) rfl ?_
  refine Flow.Go.alu (h.text t) rfl rfl rfl rfl rfl (w := 4398048608256) rfl ?_
  refine Flow.Go.alu (h.text t) rfl rfl rfl rfl rfl (w := 4398048608256) rfl ?_
  refine Go.prefetch h (i := 2) (by decide) rfl rfl rfl ?_
  refine Flow.Go.alu (h.text t) rfl rfl rfl rfl rfl (w := 2359296) rfl ?_
  refine Flow.Go.alu (h.text t) rfl rfl rfl rfl rfl (w := 1) rfl ?_
  refine Flow.Go.alu (h.text t) rfl rfl rfl rfl rfl (w := 4398048870400) rfl ?_
  refine Flow.Go.alu (h.text t) rfl rfl rfl rfl rfl (w := 4398048870400) rfl ?_
  refine Go.prefetch h (i := 3) (by decide) rfl rfl rfl ?_
  refine Go.no h rfl rfl rfl ?_
  refine Go.elect h rfl rfl (by decide) (hW.lead _) ?_
  rw [show ind (ln t = W.lead (wp t)) = 0 from ind_zero e]
  refine Flow.Go.alu (h.text t) rfl rfl rfl rfl rfl (w := 1) rfl ?_
  refine Flow.Go.taken (h.text t) rfl rfl rfl (by decide) ?_
  refine Flow.Go.alu (h.text t) rfl rfl rfl rfl rfl (w := adr 16) (adr_add32 (by decide)) ?_
  refine Go.no h rfl rfl rfl ?_
  refine Go.elect h rfl rfl (by decide) (hW.lead _) ?_
  rw [show ind (ln t = W.lead (wp t)) = 0 from ind_zero e]
  refine Flow.Go.alu (h.text t) rfl rfl rfl rfl rfl (w := 1) rfl ?_
  refine Flow.Go.taken (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.elect h rfl rfl (by decide) (hW.lead _) ?_
  rw [show ind (ln t = W.lead (wp t)) = 0 from ind_zero e]
  refine Flow.Go.alu (h.text t) rfl rfl rfl rfl rfl (w := 1) rfl ?_
  refine Flow.Go.taken (h.text t) rfl rfl rfl (by decide) ?_
  refine Flow.Go.alu (h.text t) rfl rfl rfl rfl rfl (w := adr 80) (adr_add32 (by decide)) ?_
  refine Go.no h rfl rfl rfl ?_
  refine Go.elect h rfl rfl (by decide) (hW.lead _) ?_
  rw [show ind (ln t = W.lead (wp t)) = 0 from ind_zero e]
  refine Flow.Go.alu (h.text t) rfl rfl rfl rfl rfl (w := 1) rfl ?_
  refine Flow.Go.taken (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.elect h rfl rfl (by decide) (hW.lead _) ?_
  rw [show ind (ln t = W.lead (wp t)) = 0 from ind_zero e]
  refine Flow.Go.alu (h.text t) rfl rfl rfl rfl rfl (w := 1) rfl ?_
  refine Flow.Go.taken (h.text t) rfl rfl rfl (by decide) ?_
  refine Flow.Go.alu (h.text t) rfl rfl rfl rfl rfl (w := adr 112) (adr_add32 (by decide)) ?_
  refine Flow.Go.alu (h.text t) rfl rfl rfl rfl rfl (w := adr 96) (adr_add32 (by decide)) ?_
  refine Go.no h rfl rfl rfl ?_
  refine Go.elect h rfl rfl (by decide) (hW.lead _) ?_
  rw [show ind (ln t = W.lead (wp t)) = 0 from ind_zero e]
  refine Flow.Go.alu (h.text t) rfl rfl rfl rfl rfl (w := 1) rfl ?_
  refine Flow.Go.taken (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.elect h rfl rfl (by decide) (hW.lead _) ?_
  rw [show ind (ln t = W.lead (wp t)) = 0 from ind_zero e]
  refine Flow.Go.alu (h.text t) rfl rfl rfl rfl rfl (w := 1) rfl ?_
  refine Flow.Go.taken (h.text t) rfl rfl rfl (by decide) ?_
  refine Flow.Go.alu (h.text t) rfl rfl rfl rfl rfl (w := adr 144) (adr_add32 (by decide)) ?_
  refine Go.no h rfl rfl rfl ?_
  refine Go.elect h rfl rfl (by decide) (hW.lead _) ?_
  rw [show ind (ln t = W.lead (wp t)) = 0 from ind_zero e]
  refine Flow.Go.alu (h.text t) rfl rfl rfl rfl rfl (w := 1) rfl ?_
  refine Flow.Go.taken (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.elect h rfl rfl (by decide) (hW.lead _) ?_
  rw [show ind (ln t = W.lead (wp t)) = 0 from ind_zero e]
  refine Flow.Go.alu (h.text t) rfl rfl rfl rfl rfl (w := 1) rfl ?_
  refine Flow.Go.taken (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.no h rfl rfl rfl ?_
  refine Go.elect h rfl rfl (by decide) (hW.lead _) ?_
  rw [show ind (ln t = W.lead (wp t)) = 0 from ind_zero e]
  refine Flow.Go.alu (h.text t) rfl rfl rfl rfl rfl (w := 1) rfl ?_
  refine Flow.Go.taken (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.elect h rfl rfl (by decide) (hW.lead _) ?_
  rw [show ind (ln t = W.lead (wp t)) = 0 from ind_zero e]
  refine Flow.Go.alu (h.text t) rfl rfl rfl rfl rfl (w := 1) rfl ?_
  refine Flow.Go.taken (h.text t) rfl rfl rfl (by decide) ?_
  refine Flow.Go.alu (h.text t) rfl rfl rfl rfl rfl (w := adr 208) (adr_add32 (by decide)) ?_
  refine Flow.Go.alu (h.text t) rfl rfl rfl rfl rfl (w := adr 192) (adr_add32 (by decide)) ?_
  refine Go.no h rfl rfl rfl ?_
  refine Go.elect h rfl rfl (by decide) (hW.lead _) ?_
  rw [show ind (ln t = W.lead (wp t)) = 0 from ind_zero e]
  refine Flow.Go.alu (h.text t) rfl rfl rfl rfl rfl (w := 1) rfl ?_
  refine Flow.Go.taken (h.text t) rfl rfl rfl (by decide) ?_
  refine Go.elect h rfl rfl (by decide) (hW.lead _) ?_
  rw [show ind (ln t = W.lead (wp t)) = 0 from ind_zero e]
  refine Flow.Go.alu (h.text t) rfl rfl rfl rfl rfl (w := 1) rfl ?_
  refine Flow.Go.taken (h.text t) rfl rfl rfl (by decide) ?_
  refine Flow.Go.alu (h.text t) rfl rfl rfl rfl rfl (w := adr 224) (adr_add32 (by decide)) ?_
  refine Go.no h rfl rfl rfl ?_
  refine Go.elect h rfl rfl (by decide) (hW.lead _) ?_
  rw [show ind (ln t = W.lead (wp t)) = 0 from ind_zero e]
  refine Flow.Go.alu (h.text t) rfl rfl rfl rfl rfl (w := 1) rfl ?_
  refine Flow.Go.taken (h.text t) rfl rfl rfl (by decide) ?_
  refine Flow.Go.alu (h.text t) rfl rfl rfl rfl rfl (w := adr 2336) (adr_add32 (by decide)) ?_
  refine Flow.Go.alu (h.text t) rfl rfl rfl rfl rfl (w := 0) (by rw [w0]; rfl) ?_
  refine Go.fence h rfl rfl ?_
  refine Go.bar h (i := 0) rfl rfl rfl (.inl rfl) (.inl ⟨rfl, rfl⟩) ?_
  refine Flow.Go.alu (h.text t) rfl rfl rfl rfl rfl (w := t.1.val % q.blocks) rfl ?_
  refine Flow.Go.alu (h.text t) rfl rfl rfl rfl rfl (w := t.1.val / q.blocks % q.heads) rfl ?_
  refine Flow.Go.alu (h.text t) rfl rfl rfl rfl rfl (w := t.1.val / (q.blocks * q.heads)) rfl ?_
  refine Go.no h rfl rfl rfl ?_
  refine Go.elect h rfl rfl (by decide) (hW.lead _) ?_
  rw [show ind (ln t = W.lead (wp t)) = 0 from ind_zero e]
  refine Flow.Go.alu (h.text t) rfl rfl rfl rfl rfl (w := 1) rfl ?_
  refine Flow.Go.taken (h.text t) rfl rfl rfl (by decide) ?_
  refine Flow.Go.alu (h.text t) rfl rfl rfl rfl rfl (w := 0) (by rw [w0]; rfl) ?_
  refine Flow.Go.alu (h.text t) rfl rfl rfl rfl rfl (w := adr 2344) (adr_add32 (by decide)) ?_
  refine Go.no h rfl rfl rfl ?_
  refine Go.elect h rfl rfl (by decide) (hW.lead _) ?_
  rw [show ind (ln t = W.lead (wp t)) = 0 from ind_zero e]
  refine Flow.Go.alu (h.text t) rfl rfl rfl rfl rfl (w := 1) rfl ?_
  refine Flow.Go.taken (h.text t) rfl rfl rfl (by decide) ?_
  exact Go.keep (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩) cont

theorem list_other (w0 : ¬wp t = 0) : start W (wp t) (ln t) =
    [⟨0, 0, 0, .shfl 22 (fun _ => adr 0) 0⟩, ⟨0, 0, 1, .shfl 25 (fun _ => wp t) 0⟩, ⟨0, 0, 2, .shfl 26 (fun _ => wp t) 0⟩, ⟨0, 20, 0, .fence (.restricted .mbarInit)⟩, ⟨0, 20, 1, .bar 154 0 0 true⟩] ++ (⟨0, 22, 0, .fence (.restricted .mbarInit)⟩ :: ⟨0, 22, 1, .bar 174 0 0 true⟩ :: (if 12 ≤ wp t then [⟨0, 23, 0, .regs 177⟩] else [])) := by
  unfold start; rw [ite_eq_right w0, ite_eq_right w0]; rfl

set_option maxRecDepth 4000 in
theorem start_other (h : Setup k d q) (w0 : ¬wp t = 0) {n : Nat} {F : List Entry} (cont : Go k d q t n 172 4 (base0 k q t) F) :
    Go k d q t (n + 56) 0 0 [(0, t.2.val), (1, t.1.val % q.blocks), (2, t.1.val / q.blocks % q.heads), (3, t.1.val / (q.blocks * q.heads))]
      (⟨0, 0, 0, .shfl 22 (fun _ => adr 0) 0⟩ :: ⟨0, 0, 1, .shfl 25 (fun _ => wp t) 0⟩ :: ⟨0, 0, 2, .shfl 26 (fun _ => wp t) 0⟩ :: ⟨0, 20, 0, .fence (.restricted .mbarInit)⟩ :: ⟨0, 20, 1, .bar 154 0 0 true⟩ :: F) := by
  refine Go.par h (i := 0) (o := 0) rfl rfl rfl rfl (by decide) (by decide) ?_
  rw [h.host.lengths.1]
  refine Go.par h (i := 1) (o := 0) rfl rfl rfl rfl (by decide) (by decide) ?_
  rw [h.host.lengths.2]
  refine Go.par h (i := 4) (o := 32) rfl rfl rfl rfl (by decide) (by decide) ?_
  rw [h.host.lse.2.2]
  refine Go.par h (i := 4) (o := 24) rfl rfl rfl rfl (by decide) (by decide) ?_
  rw [h.host.lse.2.1]
  refine Go.par h (i := 4) (o := 0) rfl rfl rfl rfl (by decide) (by decide) ?_
  rw [h.host.lse.1]
  refine Flow.Go.alu (h.text t) rfl rfl rfl rfl rfl (w := 1572864) rfl ?_
  refine Flow.Go.alu (h.text t) rfl rfl rfl rfl rfl (w := 1835008) rfl ?_
  refine Flow.Go.alu (h.text t) rfl rfl rfl rfl rfl (w := 2097152) rfl ?_
  refine Flow.Go.alu (h.text t) rfl rfl rfl rfl rfl (w := 2359296) rfl ?_
  refine Go.par2 h (i := 18) (o := 8) rfl rfl rfl rfl (by decide) (by decide) ?_
  refine Go.par h (i := 18) (o := 4) rfl rfl rfl rfl (by decide) (by decide) ?_
  refine Go.par h (i := 18) (o := 0) rfl rfl rfl rfl (by decide) (by decide) ?_
  rw [h.host.dividers.2.1.1]
  refine Go.par2 h (i := 20) (o := 8) rfl rfl rfl rfl (by decide) (by decide) ?_
  refine Go.par h (i := 20) (o := 4) rfl rfl rfl rfl (by decide) (by decide) ?_
  refine Go.par h (i := 20) (o := 0) rfl rfl rfl rfl (by decide) (by decide) ?_
  rw [h.host.dividers.2.2.1.1]
  refine Go.par2 h (i := 22) (o := 8) rfl rfl rfl rfl (by decide) (by decide) ?_
  refine Go.par h (i := 22) (o := 4) rfl rfl rfl rfl (by decide) (by decide) ?_
  refine Go.par h (i := 22) (o := 0) rfl rfl rfl rfl (by decide) (by decide) ?_
  rw [h.host.dividers.2.2.2.1.1]
  refine Go.par2 h (i := 24) (o := 8) rfl rfl rfl rfl (by decide) (by decide) ?_
  refine Go.par h (i := 24) (o := 4) rfl rfl rfl rfl (by decide) (by decide) ?_
  refine Go.par h (i := 24) (o := 0) rfl rfl rfl rfl (by decide) (by decide) ?_
  rw [h.host.dividers.2.2.2.2.1]
  refine Flow.Go.alu (h.text t) rfl rfl rfl rfl rfl (w := adr 0) (adr_eq 0).symm ?_
  refine Go.shfl h (f := fun _ => adr 0) rfl rfl (by decide) rfl (by rw [adr_eq]; rfl) ?_
  refine Flow.Go.alu (h.text t) rfl rfl rfl rfl rfl (w := t.2.val) rfl ?_
  refine Flow.Go.alu (h.text t) rfl rfl rfl rfl rfl (w := wp t) (warp_of h t) ?_
  refine Go.shfl h (f := fun _ => wp t) rfl rfl (by decide) rfl (by have := h.wp_lt t; omega) ?_
  refine Go.shfl h (f := fun _ => wp t) rfl rfl (by decide) rfl (by have := h.wp_lt t; omega) ?_
  refine Flow.Go.alu (h.text t) rfl rfl rfl rfl rfl (w := 1) (warp_ne h t w0) ?_
  refine Flow.Go.taken (h.text t) rfl rfl rfl (by decide) ?_
  refine Flow.Go.taken (h.text t) rfl rfl rfl (by decide) ?_
  refine Flow.Go.alu (h.text t) rfl rfl rfl rfl rfl (w := adr 16) (adr_add32 (by decide)) ?_
  refine Flow.Go.taken (h.text t) rfl rfl rfl (by decide) ?_
  refine Flow.Go.alu (h.text t) rfl rfl rfl rfl rfl (w := adr 80) (adr_add32 (by decide)) ?_
  refine Flow.Go.taken (h.text t) rfl rfl rfl (by decide) ?_
  refine Flow.Go.alu (h.text t) rfl rfl rfl rfl rfl (w := adr 112) (adr_add32 (by decide)) ?_
  refine Flow.Go.alu (h.text t) rfl rfl rfl rfl rfl (w := adr 96) (adr_add32 (by decide)) ?_
  refine Flow.Go.taken (h.text t) rfl rfl rfl (by decide) ?_
  refine Flow.Go.alu (h.text t) rfl rfl rfl rfl rfl (w := adr 144) (adr_add32 (by decide)) ?_
  refine Flow.Go.taken (h.text t) rfl rfl rfl (by decide) ?_
  refine Flow.Go.taken (h.text t) rfl rfl rfl (by decide) ?_
  refine Flow.Go.alu (h.text t) rfl rfl rfl rfl rfl (w := adr 208) (adr_add32 (by decide)) ?_
  refine Flow.Go.alu (h.text t) rfl rfl rfl rfl rfl (w := adr 192) (adr_add32 (by decide)) ?_
  refine Flow.Go.taken (h.text t) rfl rfl rfl (by decide) ?_
  refine Flow.Go.alu (h.text t) rfl rfl rfl rfl rfl (w := adr 224) (adr_add32 (by decide)) ?_
  refine Flow.Go.taken (h.text t) rfl rfl rfl (by decide) ?_
  refine Flow.Go.alu (h.text t) rfl rfl rfl rfl rfl (w := adr 2336) (adr_add32 (by decide)) ?_
  refine Flow.Go.alu (h.text t) rfl rfl rfl rfl rfl (w := 1) (warp_ne h t w0) ?_
  refine Go.fence h rfl rfl ?_
  refine Go.bar h (i := 0) rfl rfl rfl (.inl rfl) (.inl ⟨rfl, rfl⟩) ?_
  refine Flow.Go.alu (h.text t) rfl rfl rfl rfl rfl (w := t.1.val % q.blocks) rfl ?_
  refine Flow.Go.alu (h.text t) rfl rfl rfl rfl rfl (w := t.1.val / q.blocks % q.heads) rfl ?_
  refine Flow.Go.alu (h.text t) rfl rfl rfl rfl rfl (w := t.1.val / (q.blocks * q.heads)) rfl ?_
  refine Flow.Go.taken (h.text t) rfl rfl rfl (by decide) ?_
  refine Flow.Go.alu (h.text t) rfl rfl rfl rfl rfl (w := 1) (warp_ne h t w0) ?_
  refine Flow.Go.alu (h.text t) rfl rfl rfl rfl rfl (w := adr 2344) (adr_add32 (by decide)) ?_
  refine Flow.Go.taken (h.text t) rfl rfl rfl (by decide) ?_
  exact Go.keep (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩) cont


/-- From line 172 on, the ways part. -/
theorem start_end (h : Setup k d q) {n : Nat} {F : List Entry}
    (cont : Go k d q t n (entry (wp t)) (m + if 12 ≤ wp t then 2 else 1) (base k q t) F) :
    Go k d q t (n + 14) 172 m (base0 k q t) (⟨0, 22, 0, .fence (.restricted .mbarInit)⟩ :: ⟨0, 22, 1, .bar 174 0 0 true⟩ :: (if 12 ≤ wp t then [⟨0, 23, 0, .regs 177⟩] else []) ++ F) := by
  have hw := h.wp_lt t
  have ht := h.tid t
  refine Flow.Go.alu (h.text t) rfl rfl rfl rfl rfl (w := ln t) (a_low (k := 5) rfl (by decide)) ?_
  refine Go.fence h rfl rfl ?_
  refine Go.bar h (i := 0) rfl rfl rfl (.inl rfl) (.inl ⟨rfl, rfl⟩) ?_
  have small : ∀ n : Nat, n < 2 ^ 31 → toInt 32 n = n := fun n h => toInt_small h
  refine Flow.Go.alu (h.text t) rfl rfl rfl rfl rfl (w := ind (wp t < 12)) (by rw [a_lts, small (wp t) (by omega), small 12 (by decide)]; simp only [Int.ofNat_lt]) ?_
  have go : ∀ {m' b'}, Keeps b' (base0 k q t ++ [(134, ln t)]) → Go k d q t n (entry (wp t)) m' (base k q t) F → Go k d q t (n + 8) 178 m' b' F := fun {m' b'} hk cont => by
    refine Go.keep hk ?_
    refine Flow.Go.alu (h.text t) rfl rfl rfl rfl rfl (w := adr 2352) (adr_add32 (by decide)) ?_
    refine Flow.Go.alu (h.text t) rfl rfl rfl rfl rfl (w := ind (13 < wp t)) (by rw [a_gts, small (wp t) (by omega), small 13 (by decide)]; simp only [Int.ofNat_lt]) ?_
    refine Flow.Go.bra (h.text t) rfl rfl rfl (fun hc => ?_) fun hc => ?_
    · rw [ind_ne] at hc
      rw [show entry (wp t) = 318 from ite_eq_left hc] at cont
      exact Go.keep (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩) (cont.mono (by omega))
    rw [ind_eq] at hc
    refine Flow.Go.alu (h.text t) rfl rfl rfl rfl rfl (w := ind (wp t = 12)) (by rw [a_eq]; congr 1; exact propext (by omega)) ?_
    refine Flow.Go.bra (h.text t) rfl rfl rfl (fun hd => ?_) fun hd => ?_
    · rw [ind_ne] at hd
      rw [show entry (wp t) = 742 by unfold entry; rw [ite_eq_right hc, ite_eq_left hd]] at cont
      exact Go.keep (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩) (cont.mono (by omega))
    rw [ind_eq] at hd
    refine Flow.Go.alu (h.text t) rfl rfl rfl rfl rfl (w := ind (wp t = 13)) (by rw [a_eq]; congr 1; exact propext (by omega)) ?_
    refine Flow.Go.bra (h.text t) rfl rfl rfl (fun he => ?_) fun he => ?_
    · rw [ind_ne] at he
      rw [show entry (wp t) = 186 by unfold entry; rw [ite_eq_right hc, ite_eq_right hd, ite_eq_left he]] at cont
      exact Go.keep (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩) (cont.mono (by omega))
    rw [ind_eq] at he
    rw [show entry (wp t) = 1378 by unfold entry; rw [ite_eq_right hc, ite_eq_right hd, ite_eq_right he]] at cont
    exact Flow.Go.jump (h.text t) rfl rfl (Go.keep (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩) cont)
  by_cases h12 : 12 ≤ wp t
  · rw [ite_eq_left h12] at cont ⊢
    refine Go.no h rfl rfl (by change some (ind (wp t < 12)) = some 0; rw [ind_zero (by omega)]) ?_
    refine Go.regs h rfl rfl ?_
    exact go (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩) cont
  · rw [ite_eq_right h12] at cont ⊢
    exact Flow.Go.taken (h.text t) rfl rfl rfl (by rw [ind_one (by omega)]; decide) ((go (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩) cont).mono (by omega))

theorem walk_start (h : Setup k d q) (hW : W.Lawful k q t.1) {n : Nat} {F : List Entry}
    (cont : Go k d q t n (entry (wp t)) (mets (start W (wp t) (ln t))) (base k q t) F) :
    Sim k d q t (n + 400) (env k d t).start (start W (wp t) (ln t) ++ F) := by
  have hs : At (env k d t).start 0 0 [(0, t.2.val), (1, t.1.val % q.blocks), (2, t.1.val / q.blocks % q.heads), (3, t.1.val / (q.blocks * q.heads))] := by
    refine ⟨rfl, rfl, fun r v hr => ?_, trivial⟩
    rw [h.initial t]
    match r with
    | 0 | 1 | 2 | 3 => exact hr
    | r + 4 => cases hr
  by_cases w0 : wp t = 0
  · have h12 : ¬12 ≤ wp t := by omega
    by_cases e : ln t = W.lead (wp t)
    · rw [list_lead w0 e] at cont ⊢
      refine (start_lead (n := n + 14) h hW w0 e (start_end h ?_)).mono (by omega) _ hs
      rw [ite_eq_right h12]; rw [w0] at cont ⊢; exact cont
    · rw [list_lane w0 e] at cont ⊢
      refine (start_lane (n := n + 14) h hW w0 e (start_end h ?_)).mono (by omega) _ hs
      rw [ite_eq_right h12]; rw [w0] at cont ⊢; exact cont
  · rw [list_other w0] at cont ⊢
    refine (start_other (n := n + 14) h w0 (start_end h ?_)).mono (by omega) _ hs
    by_cases h12 : 12 ≤ wp t
    · rw [ite_eq_left h12] at cont ⊢; exact cont
    · rw [ite_eq_right h12] at cont ⊢; exact cont
end Lachesis.FA4Causal
