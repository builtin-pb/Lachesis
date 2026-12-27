import Kernels.GatedDelta.StateTask
import Kernels.GatedDelta.LoaderDrain

/-! # Warps 4 to 7: the whole walk -/

namespace Lachesis.GatedDelta.State
open Front Flow
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {n m : Nat} {q : Tree}

/-- The warps meet, warp 4 gives the Tensor Memory back, and both stages of the output come home. -/
def finish (t : Thread k) : Tree :=
  let last := prior k t.1 (tasks k t.1)
  let q := Loader.returned t.1 .output last <| Loader.returned t.1 .output (last+1) Tree.quit
  Tree.bar t 3873 .finish (if wp t = 4 then Tree.relinquish t 3875 (Tree.dealloc t 3877 q) else q)

def tree (d : KDecoded) (t : Thread k) : Tree := setup d t <| (List.range (tasks k t.1)).foldr (body d t) (finish t)

theorem finish_walk (h : Setup k d) (hw : 4 ≤ wp t ∧ wp t < 8) (m : Nat) :
    Walk (env k d t) (n+40) 3872 m (before t (tasks k t.1)) (finish t) := by
  have ht := h.ofText t
  unfold finish before
  dsimp only
  rw [ite_eq_right (lt_irrefl _)]
  generalize prior k t.1 (tasks k t.1) = z
  have rest : ∀ m, Walk (env k d t) (n+30) 3878 m ([(95,1024),(2317,z%2),(2316,Loader.par .output z),(101,wp t)])
      (Loader.returned t.1 .output z <| Loader.returned t.1 .output (z+1) Tree.quit) := fun m => by
    refine Loader.await h .output z (r := 4902) (s := 2317) (p := 2316) ⟨rfl,by decide,rfl,rfl,rfl,rfl⟩ rfl rfl rfl rfl ?_
    refine Loader.advance h .output z (r := 4906) (s := 2317) (p := 2316) (u := 4908) (a := 4909) (v := 4910) ⟨rfl,by decide,rfl,rfl,rfl,rfl,rfl⟩ rfl rfl ?_
    refine Loader.await h .output (z+1) (r := 4911) (s := 4908) (p := 4910) ⟨rfl,by decide,rfl,rfl,rfl,rfl⟩ rfl rfl rfl rfl ?_
    exact Go.jump ht rfl rfl (Walk.leave h (by omega) rfl)
  refine Go.alu ht rfl rfl rfl rfl rfl rfl (Walk.bar h rfl rfl ?_)
  split
  · next e =>
    refine Go.past ht rfl rfl rfl (by rw [a_ne,ind_eq]; omega) (Walk.relinquish h rfl rfl ?_)
    refine Go.alu ht rfl rfl rfl rfl rfl (a_mov _) (Walk.dealloc h rfl rfl rfl rfl ?_)
    refine Go.mono (Go.sel ?_ (rest _)) (by omega)
    repeat' first | exact True.intro | refine And.intro rfl ?_
  · next e =>
    refine Go.mono (Go.taken ht rfl rfl rfl (by rw [a_ne,ind_ne]; omega) (Go.sel ?_ (rest _))) (by omega)
    repeat' first | exact True.intro | refine And.intro rfl ?_

theorem path (h : Setup k d) (hw : 4 ≤ wp t ∧ wp t < 8) (m : Nat) :
    Walk (env k d t) (budget k t.1) Role.state.pc m (Role.state.regs t) (tree d t) := by
  have loop : ∀ m, Walk (env k d t) (left k t.1 0 + 100) 2225 m (before t 0) ((List.range (tasks k t.1)).foldr (body d t) (finish t)) :=
    Walk.loop (F := fun i => left k t.1 i + 100) (R := before t) (head := 2225) (stop := 3872)
      (fun i hi q cont m => Go.mono (body_walk h hw hi cont m) (by rw [left_step k t.1 hi]; omega))
      (Nat.succ_pos _) (fun m => Go.mono (finish_walk (n := 60) h hw m) (Nat.le_add_left 100 _))
  refine Go.mono (setup_walk h hw m loop) ?_
  rw [budget_left, show Site.length = 7598 from rfl]
  omega
end Lachesis.GatedDelta.State
#print axioms Lachesis.GatedDelta.State.path
