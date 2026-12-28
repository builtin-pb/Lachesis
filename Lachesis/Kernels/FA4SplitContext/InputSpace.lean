import Kernels.FA4SplitContext.FWindow
import Kernels.FA4SplitContext.FBarClear
import Kernels.FA4SplitContext.MatrixAgree

/-! # The allocation, parameters, and shared array in the forward image -/
namespace Lachesis.FA4SplitContext.Tile.Input
open Front Exec Warp
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {l : Location} {b : Loc}
  {x n i al : Nat} {r : Record} {s z : TState Front.Reg} {op : Instr Front.Reg}
  {v : Pick} {u : Told} {w : Win} {wr : Bool}

inductive Site : Loc → Prop where
  | localByte (x j : Nat) : Site (.byte "__dynamic_shmem__0" (some (x,none)) j)
  | argument {v : Var} (h : v ∈ forward.program.params) (j : Nat) : Site (.byte v.name none j)
  | heap (x j : Nat) : Site (.heap x j)
  | cell (x i j : Nat) : Site (.cell x i j)
  | bar (x : Nat) (j : Fin 16) : Site (.bar x j)
  | meet (x w μ m : Nat) : Site (.meet x w μ m)
  | group (x g : Nat) : Site (.wg x g)
  | alloc (x : Nat) : Site (.alloc x 1)

set_option maxRecDepth 32768 in
private theorem declared : forward.program.V.vars.all (fun v =>
    v.space == .param || v.space == .shared && v.name == "__dynamic_shmem__0") := by
  decide +kernel

private theorem variable_byte {dyn i j sp}
    (h : (forward.program.vars dyn).locate i j sp al n=some b) : Site b := by
  unfold Vars.locate at h
  obtain ⟨d,hd,go⟩ := List.exists_of_findSome?_eq_some h
  split at go
  · cases go
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp (List.mem_filter.mp hd).1
    have valid := List.all_eq_true.mp declared _ hv
    simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at valid
    rcases valid with param|⟨sh,name⟩
    · simpa [param] using (Site.argument (v:=v) (List.mem_filter.mpr ⟨hv,by simp [param]⟩) (n-v.base))
    split <;> simp [sh,name,Site.localByte]
  contradiction

private theorem inside {dyn i j K}
    (h : (forward.program.vars dyn).locateIn K i j w al n=some b) : Site b := by
  unfold Vars.locateIn at h
  split at h
  · dsimp only at h
    split at h
    · exact variable_byte h
    split at h <;> exact variable_byte h
  · split at h
    · exact variable_byte h
    contradiction
  · split at h
    · cases h; exact .cell ..
    contradiction
  · exact variable_byte h
  split at h
  · exact variable_byte h
  contradiction

theorem locate_site (H : History c S p f a) (ht : t.1.val=1)
    (h : (S.prog.env t).locate w al n=some l) : Site l.2 := by
  rw [History.locate] at h
  obtain ⟨b,got,rfl⟩ := Option.map_eq_some_iff.mp h
  change Site b
  have decoded : S.launches[t.1].d=forward.program := by rw [Tile.second H ht,Tile.kernel H]
  rw [decoded] at got
  unfold KLaunch.locate at got
  dsimp only at got
  split at got <;> first | exact inside got | skip
  all_goals
    split at got
    · rename_i e
      cases got
      exact inside e
    obtain ⟨_,_,_,_,rfl⟩ := KLaunch.allocLoc_heap got
    exact .heap ..

end Lachesis.FA4SplitContext.Tile.Input
#print axioms Lachesis.FA4SplitContext.Tile.Input.locate_site
