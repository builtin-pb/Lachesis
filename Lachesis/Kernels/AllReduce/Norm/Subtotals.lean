import Kernels.AllReduce.Norm.Pass
import Kernels.AllReduce.Norm.Barrier

/-! # Through the shared warp subtotals

Only lane zero of a warp writes its subtotal. After the block barrier, each warp reads those 28 words and pads its remaining lanes with zero. -/

namespace Lachesis.AllReduce.Norm
open Front Lachesis.Flow

variable {S : Launches} {C : Calls} {t : S.Thread}
  {T : Track (S.prog.env t) (Follows (S := S) t.1)}
  {i n x u a d s q z v : Nat} {P : Nat → Nat}

set_option maxRecDepth 8000
set_option maxHeartbeats 1600000

theorem to_pass (h : OfText (S.prog.env t) normText.line Site.normEnd 0)
    (p : T.Walk i i Site.weight 1 ((95,P 95)::across n x u a d s q z P) []) :
    T.Walk i (i+5) 271 1 ((95,P 95)::keep false u (across n x u a d s q z P))
      [(i,⟨[[.asyncWait (.group false 0)]],[]⟩)] := by
  have p := p.one (out := ⟨[[.asyncWait (.group false 0)]],[]⟩) h rfl rfl (fun _ _ => rfl)
  have p := p.alu (ns := [896,31]) (w := 0) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [0,0]) (w := 1) h rfl rfl rfl rfl rfl rfl
  have p := p.branch (w := 1) h rfl rfl rfl
  have p := p.alu (ns := [u,31]) (w := u%32) h rfl rfl rfl rfl rfl (a_low (k := 5) rfl (by decide))
  exact p.keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial)

theorem share (H : History S C) (hn : 8 ≤ t.1.val%16) (lane : t.2.2.val=u)
    (p : T.Walk i i 281 6 ((294,v)::keep false u (across n x u a d s q z P)) []) :
    T.Walk i (atSync u i) Site.warpSums 6 (keep false u (across n x u a d s q z P))
      (sharing (S := S) t i v) := by
  subst u
  let j := t.2.2.val
  have lt : j < 896 := (H.norm_dims t hn).2
  have h := H.norm_text t hn
  have p := p.alu (ns := [j%32,0]) (w := ind (j%32 ≠ 0)) h rfl rfl rfl rfl rfl
    (by rw [a_ne,Nat.mod_eq_of_lt (by omega : j%32 < 2^32)]; rfl)
  have p := p.branch (w := ind (j%32 ≠ 0)) h rfl rfl rfl
  unfold atSync sharing
  split
  next zero =>
    change j%32 = 0 at zero
    rw [ite_eq_left (ind_zero (not_not.mpr zero))] at p
    have p := p.alu (ns := [j,3]) (w := 4*(j/32)) h rfl rfl rfl rfl rfl
      (by rw [a_shr_div (P := 8) rfl]; omega)
    have p := p.alu (ns := [1152]) (w := 1152) h rfl rfl rfl rfl rfl rfl
    have p := p.alu (ns := [1152,4*(j/32)]) (w := 1152+4*(j/32)) h rfl rfl rfl rfl rfl
      (by rw [a_add,Nat.mod_eq_of_lt (by omega)])
    have p := p.put (xs := [v]) h rfl rfl
      (show some (ofInt 32 (↑(1152+4*(j/32))+0)) = some (1152+4*(j/32)) from
        congrArg some (ofInt_add (by omega) (by omega))) rfl
      (H.warp_vec t hn (o := 4*(j/32)) (by omega) (by omega))
    exact p.keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial)
  next ne =>
    have nn : ind (j%32 ≠ 0) ≠ 0 := ind_ne.mpr ne
    rw [ite_eq_right nn] at p
    exact p.keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial)

theorem gather (H : History S C) (hn : 8 ≤ t.1.val%16) (lane : t.2.2.val=u)
    (p : T.Walk (i+1) (i+1) 288 7 (keep false u (across n x u a d s q z P)) []) :
    ∃ v : VectorRead, T.Walk (i+1) (afterSync u i) 296 7
      ((301,if u%32 < 28 then v.get 0 else 0)::across n x u a d s q z P)
      (reading (S := S) t i v) := by
  subst u
  let j := t.2.2.val%32
  have lt : j < 32 := Nat.mod_lt _ (by decide)
  have h := H.norm_text t hn
  have p := p.alu (ns := [896,5]) (w := 28) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [j,28]) (w := ind (28 ≤ j)) h rfl rfl rfl rfl rfl
    (by rw [a_geu,Nat.mod_eq_of_lt (by omega : j < 2^32)]; rfl)
  have p := p.alu (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl
  have p := p.branch (w := ind (28 ≤ j)) h rfl rfl rfl
  unfold afterSync reading
  by_cases yes : j < 28
  · rw [ite_eq_left (ind_zero (Nat.not_le.mpr yes))] at p
    have p := p.alu (ns := [j,2]) (w := 4*j) h rfl rfl rfl rfl rfl
      (by rw [a_shl (P := 4) rfl,Nat.mod_eq_of_lt (by omega),Nat.mul_comm])
    have p := p.alu (ns := [1152]) (w := 1152) h rfl rfl rfl rfl rfl rfl
    have p := p.alu (ns := [1152,4*j]) (w := 1152+4*j) h rfl rfl rfl rfl rfl
      (by rw [a_add,Nat.mod_eq_of_lt (by omega)])
    obtain ⟨a,c,p⟩ := p.read1 h rfl rfl
      (show some (ofInt 32 (↑(1152+4*j)+0)) = some (1152+4*j) from
        congrArg some (ofInt_add (by omega) (by omega)))
      (H.warp_vec t hn (o := 4*j) (by omega) (by omega))
    refine ⟨⟨a,c⟩,?_⟩
    rw [ite_eq_left yes,ite_eq_left yes,ite_eq_left yes]
    exact p.keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial)
  · have nn : ind (28 ≤ j) ≠ 0 := ind_ne.mpr (by omega)
    rw [ite_eq_right nn] at p
    refine ⟨⟨.all,.all⟩,?_⟩
    rw [ite_eq_right yes,ite_eq_right yes,ite_eq_right yes]
    exact p.keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial)

end Lachesis.AllReduce.Norm
