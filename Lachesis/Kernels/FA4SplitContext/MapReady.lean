import Kernels.FA4SplitContext.ExistsReplay
import Kernels.FA4SplitContext.MapWidth
import Kernels.FA4SplitContext.WidthDispatch
import Kernels.FA4SplitContext.FVisitLane
import Kernels.FA4SplitContext.MatrixTensorEnds

/-! # Reachable map widths for replay of a safe stream -/
namespace Lachesis.FA4SplitContext
open Front AllReduce

variable {c : Call} {p f a : Launched} {S : Launches}

theorem History.accepts_meetings (H : History c S p f a)
    (full : S.prog.Executes H.runs H.X) (safe : S.prog.Safe) :
    W15.Election H ∧ Tile.Matrix.Tensor.LoadsMet H := by
  have correct := (safe.1.choose_spec H.runs H.issued H.E H.X full H.ok).2.1
  have met (t : S.Thread) (i : Nat) l x ins
      (hr : (H.runs t)[i]? = some (refused l x ins)) :
      ¬∃ e, H.X.ev e = .own t (t,i) 0 (.meet l x ins) := by
    obtain ⟨e,fail⟩ := full.own_event (t:=t) (i:=i) (k:=1) (j:=0) (x:=.fail)
      (by rw [ownAt,hr]; rfl)
    exact (correct (.inr (.inr (.inr (.inr (.inr ⟨e,_,_,_,fail⟩)))))).elim
  exact ⟨fun t _ _ i _ _ => met t i _ _ _,fun t _ _ _ i _ _ => met t i _ _ _⟩

theorem widths_of_safe (call : Contract S programs) (admitS : S.Admits programs)
    (safe : S.prog.Safe) : MapWidths S := by
  obtain ⟨c,p,f,a,hl,hd,hc⟩ := call
  intro runs running E X full ok t z run g dw sw dst src sz mb cm group code go _ x addr absent ls bytes n ends v dec
  let H := History.of hc hl hd admitS running.issued full ok
  have all : ∀ t, H.Present t := fun _ _ _ _ _ h => full.own_event h
  have F := Frame.whole all
  obtain ⟨ht,hw,b,cs,rfl,rfl,rfl,rfl,rfl,rfl⟩ := Tile.bulk_dispatch H F all run code
  obtain ⟨G,D,R⟩ := W15.inputs F (H.accepts_meetings full safe).1
  exact Tile.Loader.next_width F D G R ht hw (all t) run code go addr absent bytes ends dec

end Lachesis.FA4SplitContext
#print axioms Lachesis.FA4SplitContext.widths_of_safe
