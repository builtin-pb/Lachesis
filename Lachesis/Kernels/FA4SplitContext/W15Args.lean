import Kernels.FA4SplitContext.W15Role

/-! # Fixed replies in the forward prologue

The argument words are immutable even after a cut in an actual run.
Each warp issues the same three broadcasts of constants, two CTA
barriers and the register adjustment. -/

namespace Lachesis.FA4SplitContext.W15
open Front Flow Prepare Tile
open Dispatch (Location)

variable {c : Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {m n pc i stop : Nat} {K : Table} {es : List (Entry Location)}

private theorem par (H : History c S p f a) (ht : t.1.val = 1) {j o k x : Nat}
    (hj : j < 26) (eq : (S.launches[t.1].ℓ.arg j).field o k = x) :
    H.Forced t (read pc (Tile.field t j o k) x) := by
  rintro i m r _ ⟨v,rfl⟩ seen
  obtain ⟨e,ev⟩ := seen (k:=0) (j:=0) rfl
  have len : j < S.launches[t.1].d.params.length := by rw [second H ht,Tile.kernel H]; exact hj
  have arg : S.launches[t.1].d.params[j]? = some (argVar S.launches[t.1].d j) := by
    simp only [argVar,List.getElem?_eq_getElem len,Option.getD_some]
  rw [H.param_load arg ev,eq]
  rfl

private theorem Script.pair (H : History c S p f a) (ht : t.1.val = 1) {j : Nat}
    (hj : j < 26) (A : Script H t K stop m es) :
    Script H t K stop m
      (twins pc (Tile.field t j 8 4) (Tile.field t j 12 4)
        ((S.launches[t.1].ℓ.arg j).field 8 4) ((S.launches[t.1].ℓ.arg j).field 12 4) :: es) := by
  refine .step (.plain rfl ?_ ?_) A
  · rintro _ ⟨_,_,rfl⟩; simp
  rintro i m r _ ⟨v,w,rfl⟩ seen
  obtain ⟨e,ev⟩ := seen (k:=0) (j:=0) rfl
  obtain ⟨d,ed⟩ := seen (k:=0) (j:=1) rfl
  have len : j < S.launches[t.1].d.params.length := by rw [second H ht,Tile.kernel H]; exact hj
  have arg : S.launches[t.1].d.params[j]? = some (argVar S.launches[t.1].d j) := by
    simp only [argVar,List.getElem?_eq_getElem len,Option.getD_some]
  rw [H.param_load arg ev,H.param_load arg ed]
  rfl

set_option maxHeartbeats 1300000 in
theorem arguments (H : History c S p f a) (ht : t.1.val = 1) :
    Script H t K 0 0 (Tile.arguments c t) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,q,d,a⟩ := H.contract.forwardArgs
  unfold Tile.arguments
  repeat' first
    | refine Script.load (par H ht (by decide) rfl) ?_
    | refine Script.pair H ht (by decide) ?_
  refine Script.load (par H ht (by decide) ?_) ?_
  · rw [second H ht]; exact q
  refine Script.load (par H ht (by decide) ?_) ?_
  · rw [second H ht]; exact d
  refine Script.load (par H ht (by decide) ?_) .nil
  rw [second H ht,a,Nat.field,pow_zero,Nat.div_one]
  have fit := ((layout H ht).data .counter (by simp) 0 le_rfl).2
  exact Nat.mod_eq_of_lt fit

theorem fixed (H : History c S p f a) (ht : t.1.val = 1)
    (choice : i = 16 ∧ n = 16 ∨ i = 17 ∧ n = c.batch ∨ i = 18 ∧ n = c.splits) :
    H.Forced t (read pc (Tile.params t i) n) := by
  have eq : Tile.params t i = Tile.field t i 0 4 := by
    unfold Tile.params Tile.field
    rw [second H ht,Tile.kernel H]
  rw [eq]
  apply par H ht (by omega)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,h16,h17,h18,_⟩ := H.contract.forwardArgs
  rw [second H ht,Nat.field,pow_zero,Nat.div_one]
  rcases choice with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rw [h16]; rfl
  · rw [h17]; exact Nat.mod_eq_of_lt (H.contract.batch_le.trans_lt (by decide))
  · rw [h18]; exact Nat.mod_eq_of_lt (H.contract.splits_bounds.2.trans_lt (by decide))

theorem start (H : History c S p f a) (ht : t.1.val = 1) :
    Script H t K 0 0 (Tile.start :: Tile.arguments c t) := by
  refine .step (.plain rfl ?_ (fun _ _ _ _ _ _ => trivial)) (arguments H ht)
  rintro _ rfl
  simp

theorem fence (H : History c S p f a) :
    Role H t K m (initFence pc) := by
  refine .plain rfl ?_ (fun _ _ _ _ _ _ => trivial)
  rintro _ rfl
  simp

end Lachesis.FA4SplitContext.W15

#print axioms Lachesis.FA4SplitContext.W15.start
