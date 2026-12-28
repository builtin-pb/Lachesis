import Kernels.FA4SplitContext.W15Counted
import Proofs.Kit.Warp.Protect

/-! # Warp rendezvous resources in the forward launch

The counted-word proof includes the extra arrivals on the tensor
allocator path. It applies at arbitrary cuts and every mask. -/
namespace Lachesis.FA4SplitContext.Tile.Input
open Front Exec
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}

theorem meet (H : History c S p f a) (x warp mask n : Nat) :
    H.X.Protected (some 1,.meet x warp mask n) (S.prog.Complete H.runs) := by
  have counted := W15.counted H x warp mask n
  refine .resource ?_ counted.reads counted.atomic
    (fun _ hl _ op => counted.defined H.graph H.ok hl op)
    (fun _ _ wr _ hl _ => counted.owed H.graph H.ok wr hl)
  simp only [H.graph.space,Launches.prog,Option.bind_some,H.launches]
  rfl

theorem meet_phase {H : History c S p f a} {x warp mask n : Nat} {w : H.E}
    (hit : H.X.In w (some 1,.meet x warp mask n)) (upd : H.X.mbUpdate w) : False := by
  have ni : ¬H.X.IsInit w := by
    rintro ⟨_,_,ev⟩
    simp [mbUpdate,upd?,acc?,ev] at upd
  rcases (W15.counted H x warp mask n).acc w hit ni with
    ⟨_,_,_,_,_,ev⟩|⟨_,_,_,_,_,ev⟩|⟨_,_,_,_,_,_,ev⟩ <;>
    simp [mbUpdate,upd?,acc?,ev] at upd

end Lachesis.FA4SplitContext.Tile.Input
#print axioms Lachesis.FA4SplitContext.Tile.Input.meet
#print axioms Lachesis.FA4SplitContext.Tile.Input.meet_phase
