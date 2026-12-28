import Kernels.FA4SplitContext.MapInterval

/-! # Cache policy checks and displacements on the loader path -/

namespace Lachesis.FA4SplitContext.Tile.Loader
open Front Lachesis.Flow Prepare
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {r : Regs} {m n pc : Nat} {x : Src Reg} {tail : List (Entry (Option Nat × Loc))}

theorem policy (H : History c S p f a) (ht : t.1.val = 1)
    (hp : Nat.blt pc 5309 = true) (line : forward.line pc = (none,.policy x))
    (arg : opd 0 r x = some 0)
    (next : Walk (S.prog.env t) n (pc+1) m r tail) :
    Walk (S.prog.env t) (n+1) pc m r tail := by
  have step (s : State) (hs : At (fun _ => True) s pc m r) (u : Told) (y : Pick) :
      Instr.step (S.prog.env t) s u y (.policy x) = some (⟨[],[]⟩,s.adv) := by
    have pol : (S.prog.env t).policy (0 % 2^64) = true := by
      rw [Launches.env_own,Launches.late]
      split <;> rfl
    simp only [Instr.step,hs.kn.opd (Tile.text H ht) arg,Option.bind_eq_bind,Option.bind_some,
      guard,pol,↓reduceIte]
    rfl
  refine Go.silent (pc':=pc+1) (Tile.text H ht) hp line (fun _ _ => rfl)
    (fun s hs => ⟨.all,.all,_,_,step s hs _ _⟩) ?_
  rintro s out z hs ⟨u,y,h⟩
  rw [step s hs] at h
  cases h
  exact ⟨rfl,_,hs.next,next⟩

theorem disp {k u j v : Nat} (h : r.lookup k = some u) (eq : u+j=v) (small : v < 2^32) :
    opd 0 r (.disp k 32 (Int.ofNat j)) = some v := by
  rw [opd,h]
  change some (ofInt 32 ((u : Int) + j)) = some v
  rw [← Nat.cast_add,eq,ofInt_nat small]

theorem word (H : History c S p f a) (ht : t.1.val = 1) {off : Nat}
    (align : off % 8 = 0) (low : off ≤ 264) :
    (S.prog.env t).mbar (.sp .shared) (1024+off) = some (shared t.2.1.val off 8) :=
  array H ht (k:=8) (n:=8) rfl (by omega) (by decide) (by omega)

def byWinner {L : Type} (e : Env Reg L) (winner : Fin 32) (pc : Nat) (a : Entry L) :=
  exchange e pc (fun _ => 0) :: if winner = e.lane then [a] else []

end Lachesis.FA4SplitContext.Tile.Loader
#print axioms Lachesis.FA4SplitContext.Tile.Loader.policy
