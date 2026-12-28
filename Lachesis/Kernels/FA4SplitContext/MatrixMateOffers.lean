import Kernels.FA4SplitContext.MatrixMatched
import Kernels.FA4SplitContext.CombineForecast

/-! # Matching the two offers of a lane

Every lane that offers a site at the load wait also offered the
agreed address at the load. Their two offers come from the same
thread since both meetings name its warp. -/
namespace Lachesis.FA4SplitContext.Tile.Matrix.Tensor
open Front Flow
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {r : Record} {s z : State}
  {i j m n pc addr q : Nat} {ins ys : Offers}

theorem peers_at_wait (sync : SameWait H) (ht : t.1.val = 1)
    (hr : (H.runs t)[i]? = some r) (load : Load r) (ag : Prepare.Agrees pc addr r)
    (mark : ownAt H.runs t i 1 0 = some (.meet ((S.prog.env t).meet full m) ⟨pc,addr⟩ ins))
    (lt : i < j) (first : ∀ j', i < j' → j' < j → ¬End H t j')
    (line : lineAt q = (none,.tcWait false))
    (meet : ownAt H.runs t j 0 0 = some (.meet ((S.prog.env t).meet full n) ⟨q,0⟩ ys)) :
    ∀ d o, ys d = some o → o.site = q := by
  intro d o sent
  obtain ⟨u,w,k,l,zs,later,laneW⟩ := (H.issued.2.1 _ _ _ _ _ _ _ meet d o).mp sent
  obtain ⟨hu,cta,warp⟩ := Combine.peer (H:=H) (t:=t) later
  have sentLoad := ag ((S.prog.env t).meet full m) ⟨pc,addr⟩ ins
    (by rw [ownAt,hr] at mark; exact mark) d
  obtain ⟨v,b,h,g,qs,earlier,laneL⟩ := (H.issued.2.1 _ _ _ _ _ _ _ mark d _).mp sentLoad
  obtain ⟨hv,same,group⟩ := Combine.peer (H:=H) (t:=t) earlier
  have eq : v = u := by
    have lanes := congrArg Fin.val (laneL.trans laneW.symm)
    rw [Tile.lane,Tile.lane] at lanes
    exact Combine.same_thread (hv.trans hu.symm) (same.trans cta.symm) (by omega)
  subst v
  have common (b : Nat) : (S.prog.env t).meet full b = (S.prog.env u).meet full b := by
    rw [History.meet,History.meet,hu,cta,warp]
  rw [common] at earlier later
  exact sync ht (hu.trans ht) cta warp hr load mark earlier lt first line meet later

end Lachesis.FA4SplitContext.Tile.Matrix.Tensor
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.Tensor.peers_at_wait
