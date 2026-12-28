import Kernels.FA4Backward.Main.ExchangeBack
import Kernels.FA4Backward.Main.ExchangeData

/-! # Reuse at the next or any later turn

The explicit +104 return protects the local stores as well as
the next transmission to the other rank's assembled buffer. -/

namespace Lachesis.Backward.Main.Exchange
open Front Setup Exec Script
open FA4Causal (sm sm_eq)

set_option maxRecDepth 12000
set_option maxHeartbeats 1100000

variable {S : Launches} {D : Setup S} {t u : S.Thread} {H : History S}
  {pos : S.Thread → Nat → Nat} {e y o v w a q z : H.E} {i j k n m c d p r : Nat}
  {x : Ev Place} {l : Place}

variable {r' : Record} {st : List (Lachesis.Access Place Nat .unit)}
  {b : Lachesis.Access Place Nat .unit} {z' : Loc}
local notation "I" => ids S.Thread (Nat × Nat) (Nat × Nat) Place S.host

open FA4Causal (spot)
open Load
variable {g s h : Nat} {act : Act} {v' : Val} {rec : Record}

open Pulse (dsAt sendAt)
variable {rd rd' o' w' a' : H.E}

theorem Put.after_read (z : Put D H pos u i g k y) (path : Evidence D H pos)
    (x : DerivativeRead D H pos t j h n d e) (lt : j < i)
    (hy : H.X.In y (some 1,sm c p)) (he : H.X.In e (some 1,sm c p)) :
    H.X.Cause e y := by
  cases i with
  | zero => omega
  | succ i =>
    have ct := (local_side z x hy he).1
    have same : Pulse.base (block u) = block t := by
      have := x.peer; have := x.who.even; unfold Pulse.base; omega
    obtain ⟨_,_,store⟩ := z.own
    obtain ⟨q,⟨_,wait⟩,via⟩ := previous path x (by omega : j ≤ i) z.active z.role
      z.turn same (m:=putAt D u (i+1) g k) ⟨_,_,_,store⟩
      (Nat.lt_of_succ_lt (bracket D u (i+1) z.half z.vec).1)
    exact z.after path (by simp [tcgen05,wait]) via wait (by rw [ct]; exact operand_page x he)

theorem Put.after_copy (z : Put D H pos u i g k y) (path : Evidence D H pos)
    (x : Move D H pos t j o rd w a) (lt : j < i)
    (hy : H.X.In y (some 1,sm c p)) (hr : H.X.In rd (some 1,sm c p)) :
    H.X.Cause rd y := by
  cases i with
  | zero => omega
  | succ i =>
    have ct := (outgoing z x hy hr).1
    obtain ⟨_,_,store⟩ := z.own
    obtain ⟨q,⟨_,wait⟩,via,_⟩ := previous_transfer path x (by omega : j ≤ i) z.active z.role
      z.turn ct (m:=putAt D u (i+1) g k) ⟨_,_,_,store⟩
      (Nat.lt_of_succ_lt (bracket D u (i+1) z.half z.vec).1)
    exact z.after path (by simp [tcgen05,wait]) via wait (by rw [ct]; exact x.source_page hr)

theorem return_first (D : Setup S) (t : S.Thread) (i : Nat) :
    dsAt D t i < sendAt D t 344 i 2 := by
  have := bracket D t i (by decide : 0 < 2) (by decide : 0 < 4)
  have := after_three D t i
  omega

theorem Move.overwrite (z : Move D H pos u (i+1) o' rd' w' a') (path : Evidence D H pos)
    (wait : Notice H pos u D i q) (via : H.X.ReportedTo e q)
    (live : Page H (Issuer.other u) e) (hit : H.X.In w' l) (diff : e ≠ w') :
    H.X.Cause e w' := by
  obtain ⟨_,test⟩ := wait
  have before := CausalPo.ordinary
    (H.po test z.issued (.inl ((path.emb z.active).mono (return_first D u (i+1)))))
    (by simp [tcgen05,test]) (by simp [tcgen05,z.issued,AsyncOp.tcgen05,AsyncOp.committed])
  exact live.overwrite (z.dest_page hit) diff (via.trans before.base)
    ⟨obj_unit z.cp,by rw [issueOf,z.cp]⟩

theorem Move.after_read (z : Move D H pos u i o' rd' w' a') (path : Evidence D H pos)
    (x : DerivativeRead D H pos t j h n d e) (lt : j < i)
    (hw : H.X.In w' (some 1,sm c p)) (he : H.X.In e (some 1,sm c p)) :
    H.X.Cause e w' := by
  cases i with
  | zero => omega
  | succ i =>
    have ct := (other_side z x hw he).1
    have same : Pulse.base (block u) = block t := by
      have := x.peer; have := x.who.even
      unfold Issuer.other Issuer.rank at ct
      unfold Pulse.base; omega
    obtain ⟨q,wait,via⟩ := previous path x (by omega : j ≤ i) z.active z.role z.turn same
      ⟨_,_,_,z.issued⟩ (return_first D u (i+1))
    refine z.overwrite path wait via (by rw [ct]; exact operand_page x he) hw ?_
    intro eq
    exact (Reader.data (.mma x)).2.2 (eq.symm ▸ (Writer.data (.peer z)).2.1)

theorem Move.reuse (x : Move D H pos t j o rd w a) (z : Move D H pos u i o' rd' w' a')
    (path : Evidence D H pos) (lt : j < i)
    (hw : H.X.In w (some 1,sm c p)) (hw' : H.X.In w' (some 1,sm c p)) :
    H.X.Cause w w' := by
  cases i with
  | zero => omega
  | succ i =>
    have same := x.meet z hw hw'
    subst u
    obtain ⟨q,wait,_,via⟩ := previous_transfer path x (by omega : j ≤ i) z.active z.role z.turn
      rfl ⟨_,_,_,z.issued⟩ (return_first D t (i+1))
    refine z.overwrite path wait via (x.dest_page hw) hw' ?_
    intro eq
    have first := (path.emb x.active).mono (x.ticket.toSite.earlier z.ticket.toSite lt)
    have id : o = o' := Option.some.inj (show some o = some o' from calc
      _ = H.X.issueOf w := by rw [issueOf,x.cp]
      _ = H.X.issueOf w' := by rw [eq]
      _ = _ := by rw [issueOf,z.cp])
    have ord := z.issued
    rw [←id,x.issued] at ord
    exact first.ne (Prod.mk.inj (Event.own.inj ord).2.1).2

end Lachesis.Backward.Main.Exchange
#print axioms Lachesis.Backward.Main.Exchange.Move.reuse
#print axioms Lachesis.Backward.Main.Exchange.Put.after_copy
