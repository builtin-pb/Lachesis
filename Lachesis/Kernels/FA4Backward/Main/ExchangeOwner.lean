import Kernels.FA4Backward.Main.ExchangePublication
import Kernels.FA4Backward.Main.LifeWait

/-! # Every physical byte has a producing lane

Invert the same swizzle as the forward kernel, then pick one
of the two compute warpgroups according to the column half. -/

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

theorem owner (ht : Active D t) (hi : i < work D t) (g : Nat) (hp : p < 16384) :
    ∃ u, Active D u ∧ block u = block t ∧ (4 ≤ warp u ∧ warp u < 12) ∧ i < work D u ∧
      ∃ k < 4, ∃ b < 16, origin t g + p = address u g k+b := by
  obtain ⟨⟨row,col,z⟩,mem,eq⟩ := FA4Causal.spot_onto hp
  obtain ⟨hr,hc,hz⟩ := FA4Causal.mem_idx.mp mem
  change row < 128 at hr
  change col < 64 at hc
  change z < 2 at hz
  change spot row col z = p at eq
  obtain ⟨u,hu,ct,id⟩ := Life.peer ht (c:=block t) rfl
    (i:=128*(2-col/32)+row) (by omega)
  have time := Life.work_eq (t:=t) (u:=u) D (by rw [ct])
  refine ⟨u,hu,ct,by unfold warp; omega,by omega,col%32/8,by omega,2*(col%8)+z,by omega,?_⟩
  have piece := Compute.piece u (origin u g) (j:=col%32/8) (by omega) (r:=col%8) (by omega) hz
  have same : origin t g = origin u g := by unfold origin; rw [ct]
  have cg : 32*Final.group u + 8*(col%32/8)+col%8 = col := by
    rw [Final.group_tid]; omega
  rw [show tid u%128 = row by omega,cg,eq] at piece
  rw [same,address,← add_assoc, piece]

theorem present_word (path : Evidence D H pos) (ht : Active D t) (hi : i < work D t)
    (hg : g < 2) (hp : p < 16384)
    (seen : ∀ u, Active D u → block u = block t → (4 ≤ warp u ∧ warp u < 12) →
      i < work D u → Published D H pos u i e) :
    ∃ u k w, Put D H pos u i g k w ∧
      H.X.In w (some 1,sm (block t) (origin t g+p)) := by
  obtain ⟨u,hu,ct,role,turn,k,hk,b,hb,eq⟩ := owner ht hi g hp
  obtain ⟨w,put,live⟩ := (seen _ hu ct role turn).word path hg hk hb
  rw [ct,← eq] at live
  exact ⟨_,_,w,put,live⟩

end Lachesis.Backward.Main.Exchange
#print axioms Lachesis.Backward.Main.Exchange.present_word
