import Kernels.FA4SplitContext.MapRebuild

/-! # The sixteen stores and the field updates name one allocation -/
namespace Lachesis.FA4SplitContext.Tile.Loader
open Front Exec
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {x i n : Nat}

theorem slot_alias (H : History c S p f a) (hx : x < c.slots) (small : i < 128)
    (pos : 0 < n) :
    S.host.address (workspace c p.ℓ x i n) = S.host.address (workspace c p.ℓ x 0 128) := by
  obtain ⟨A,hA,lo,hi⟩ := (H.contract.arrays .maps).2
  obtain ⟨j,hj,hA⟩ := List.getElem_of_mem hA
  have atJ := (List.getElem?_eq_getElem hj).trans (congrArg some hA)
  have first (k m : Nat) (bound : k < 128) (hm : 0 < m) :
      (workspace c p.ℓ x k m).head? =
        some (some 1,Loc.heap j (c.base .maps+(128*x+k)-A.base)) := by
    have room : 128*x+k < c.bytes .maps := by change _ < 128*c.slots; omega
    have eq := allocLoc_eq _ atJ (show A.base ≤ c.base .maps + (128*x+k) by omega)
      (show c.base .maps + (128*x+k) + 1 ≤ A.base + A.size by omega)
      (Nat.mod_one _) Nat.one_pos (fun i B hr => H.first_admits.apart i j B A hr atJ)
    simp only [List.head?_eq_getElem?,workspace,arrayBytes,List.getElem?_map,
      List.getElem?_range hm,Option.map_some,Nat.add_zero,arrayLoc,eq,Option.getD_some]
  rw [HostProgram.address,HostProgram.address,first _ _ small pos,first _ _ (by decide) (by decide)]
  simp [Launches.host,H.launches]

end Lachesis.FA4SplitContext.Tile.Loader
#print axioms Lachesis.FA4SplitContext.Tile.Loader.slot_alias
