import Kernels.FA4SplitContext.MapPlace
import Kernels.FA4SplitContext.MapParameter
import Kernels.FA4SplitContext.TileArgs

/-! # From the stream wait through the first sixteen descriptor words -/
namespace Lachesis.FA4SplitContext.Tile
open Front Lachesis.Flow Prepare

variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}

noncomputable def loaderStart (c : FA4SplitContext.Call) (p f : Launched) (t : S.Thread) :=
  start :: (arguments c t ++ prologue (S.prog.env t) (some 1,.wg t.2.1.val (t.2.2.val/128)) 14 ++
    prepareSlot (S.prog.env t) (paramWord t)
      (fun j => workspace c p.ℓ t.2.1.val (8*j) 8) (f.ℓ.arg 11)
      (Fin.ofNat 32 (f.ℓ.leader t.2.1.val (t.2.2.val/32) full)))

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 16384 in
theorem loader_enter (H : History c S p f a) (ht : t.1.val = 1) (warp : t.2.2.val/32 = 14)
    {n : Nat} {tail : List (Entry (Option Nat × Loc))}
    (next : Walk (S.prog.env t) n 773 7 (workspaceRegs c t.2.2.val t.2.1.val) tail) :
    Sim (S.prog.env t) (fun _ _ => True) (script (S.prog.env t)) (n+104)
      (S.prog.env t).start (loaderStart c p f t ++ tail) := by
  simp only [loaderStart,List.cons_append,List.append_assoc]
  refine startAfter H ht ?_
  refine load_args H ht ?_
  refine loaderWarp (text H ht) (units H ht).2.2 (units H ht).1 warp ?_
  obtain ⟨hx,hi,slot⟩ := map_slot H ht
  refine place (text H ht) slot _ hx hi (chosen H ht) ?_ rfl rfl rfl rfl rfl rfl rfl rfl rfl next
  intro j v hit
  obtain ⟨as,bs,h,_⟩ := List.lookup_eq_some_iff.mp hit
  have mem : (j,v) ∈ (64,1040)::dispatched c t.2.2.val t.2.1.val 14 := by rw [h]; simp
  have key := List.mem_map_of_mem (f := Prod.fst) mem
  simp only [dispatched,loaded,initial,List.map_append,List.map_cons,List.map_nil,
    List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at key
  omega

#print axioms loader_enter
end Lachesis.FA4SplitContext.Tile
