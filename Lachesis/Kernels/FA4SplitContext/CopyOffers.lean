import Kernels.FA4SplitContext.CopyVisit
import Kernels.FA4SplitContext.MatrixScript

/-! # The warp elections issuing a Q, K or V slice -/
namespace Lachesis.FA4SplitContext.Tile.Loader
open Front Flow Prepare Strip Matrix
open W15 (Script Table Role OfferAt)
open Dispatch (Location)

variable {S : Launches} {t : S.Thread} {c : FA4SplitContext.Call} {p f a : Launched}
  {H : History c S p f a} {winner : Fin 32} {pc j x h n off sig col row tx u i : Nat}
  {k fk : KLaunch} {B : Nat → Nat → List Location} {s : Entry Location}

def polls (pcs : List Nat) : List OfferAt := pcs.map fun i => (i, fun _ => 0)

theorem chosen_step (zero : s.meets = 0) (act : ∀ K m, Role H t K m s) :
    Tracks H t (polls [pc]) (byWinner (S.prog.env t) winner pc s) := by
  refine .swap ?_
  split
  · exact fun K m _ => .step (act K m) (by
      rw [zero]; exact .nil)
  exact .nil

theorem direct_step {buf : Buffer} {line : Nat} :
    Tracks H t (polls [pc]) (byWinner (S.prog.env t) winner pc
      (direct line c k x buf n col row h off sig)) := by
  refine chosen_step rfl ?_
  intro K m
  refine .plain rfl ?_ (fun _ _ _ _ _ _ => trivial)
  rintro _ ⟨_,_,rfl⟩
  simp [tileRec]

theorem indirect_step {line : Nat} :
    Tracks H t (polls [pc]) (byWinner (S.prog.env t) winner pc
      (indirect line c k fk x n col row h off sig)) := by
  refine chosen_step rfl ?_
  intro K m
  refine .plain rfl ?_ (fun _ _ _ _ _ _ => trivial)
  rintro r ⟨_,_,_,⟨tail,shape,clean⟩,_⟩ l o ins
  rw [shape]
  simp only [List.flatten_cons,List.mem_append,List.mem_singleton,List.mem_flatten]
  rintro h
  rcases h with h|⟨z,hz,ha⟩
  · cases h
  simp [clean _ hz] at ha

theorem credit {line : Nat} {fp : List Location} :
    Tracks H t (polls [pc]) (byWinner (S.prog.env t) winner pc (release line fp tx)) := by
  refine chosen_step rfl ?_
  intro K m
  refine .plain rfl ?_ (fun _ _ _ _ _ _ => trivial)
  rintro _ ⟨_,rfl⟩
  simp

theorem key_polls :
    Tracks H t (polls [pc,pc+11,pc+22])
      (keys (S.prog.env t) winner c k x pc j row h) := by
  unfold keys
  exact direct_step.append (direct_step.append direct_step)

theorem query_polls :
    Tracks H t (polls [pc,pc+11,pc+22])
      (queries (S.prog.env t) winner c k x pc u row h) := by
  unfold queries
  exact direct_step.append (direct_step.append direct_step)

theorem value_polls {b : Nat} :
    Tracks H t (polls [pc,pc+7])
      (values (S.prog.env t) winner c k x pc fk b j row h) := by
  unfold values
  exact indirect_step.append indirect_step

theorem kv_polls :
    Tracks H t (polls [pc+3]) (beginKV (S.prog.env t) B winner pc j tx) :=
  .observe (.observe credit)

theorem q_polls :
    Tracks H t (polls [pc+2]) (beginQ (S.prog.env t) B winner pc u i) :=
  .observe (.observe credit)

def repeats : Nat → List OfferAt
  | 0 => []
  | m+1 => polls [1222,1231,1242,1253,1275,1281,1288] ++ repeats m

theorem pair_polls {b : Nat} :
    Tracks H t (polls [1222,1231,1242,1253,1275,1281,1288])
      (issuePair c k fk (S.prog.env t) winner x b h j row) :=
  by
    simp only [issuePair,List.append_assoc]
    exact (kv_polls (pc:=1219)).append ((key_polls (pc:=1231)).append
      ((kv_polls (pc:=1272)).append (value_polls (pc:=1281))))

theorem loop_polls {b top : Nat} :
    Tracks H t (repeats n)
      (moreKeys c k fk (S.prog.env t) winner x b h top n j i) := by
  induction n generalizing j i with
  | zero => exact .nil
  | succ n ih => exact pair_polls.append ih

end Lachesis.FA4SplitContext.Tile.Loader
#print axioms Lachesis.FA4SplitContext.Tile.Loader.loop_polls
