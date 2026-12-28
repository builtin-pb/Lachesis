import Kernels.FA4Backward.Main.LoadReadStatUse
import Kernels.FA4Backward.Main.LoadReadBay
import Kernels.FA4Backward.Main.LoadReadHeld

/-! # The two dS buffers

For each tile the outgoing half is read by one copy. The
assembled halves are read by the two-CTA products. The
statistics loads lie above both buffers even before using
their index bounds. -/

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


def range (p : Nat) := 1024 ≤ p ∧ Traffic.AreaDS p

theorem apart (hp : range p) : ¬ (TileByte p ∨ StatsByte p) := by
  unfold TileByte StatsByte
  unfold range Traffic.AreaDS at hp
  omega

theorem statistic {dot : Bool}
    (hs : shape t (Compute.Stats.action t dot g k) m rec)
    (hr : (H.runs t)[n]? = some rec) (root : AtIssue H t n e)
    (hit : H.X.In e (some 1,sm c p)) : 214016 ≤ p := by
  obtain ⟨_,mem,_,ev⟩ := stats_read hs hr root
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp mem
  rw [In,fp_own ev] at hit
  obtain ⟨_,_,eq⟩ := mem_sharedBytes.mp (unmap hit)
  simp [sm_eq,Compute.Stats.loc,Compute.Stats.start] at eq
  split_ifs at eq <;> omega

theorem operand (all : S.prog.Executes H.runs H.X) (ht : Active D t)
    (site : Load.Site D t j act) (hr : (H.runs t)[pos t j]? = some rec)
    (hs : shape t act m rec) (atI : AtIssue H t (pos t j) e)
    (hi : H.X.In e (some 1,sm c p)) (hp : range p) :
    ∃ i q n j, DerivativeRead D H pos t i q n j e := by
  have outside := apart hp
  cases site with
  | loader tag =>
    rcases tag.data (pos:=pos) all hp.1 hr hs atI hi with ⟨_,_,_,w⟩|⟨_,_,w⟩
    · exact (outside (.inl ((w.contains all hi).2.region w.split))).elim
    exact (outside (.inr (w.region all hi).2.2.2)).elim
  | mma hw even elect get =>
    rcases routed (pos:=pos) ⟨ht,even,hw,elect⟩ get hs hr atI hi with ⟨_,_,_,_,b⟩|r
    · exact (outside (.inl (b.span.region b.split))).elim
    exact r
  | statistic _ _ _ =>
    have bound := statistic hs hr atI hi
    unfold range Traffic.AreaDS at hp
    omega
  | store hw get =>
    obtain ⟨_,_,_,w⟩ := spill_of_store (pos:=pos) ht hw get hr hs atI
    exact (outside (.inl (w.bay hi).1.region)).elim
  | reduce hw get =>
    obtain ⟨_,_,w⟩ := transfer (pos:=pos) ht hw get hs hr atI hi
    exact (outside (.inl (w.bay hi).region)).elim

end Lachesis.Backward.Main.Exchange
#print axioms Lachesis.Backward.Main.Exchange.operand
