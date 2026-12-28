import Kernels.FA4SplitContext.CorrPositions
import Kernels.FA4SplitContext.PrepareReport

/-! # Which transposed reads a correction lane makes
Each stripe of a live group is fetched. Group zero has a predicate
and the remaining seven are speculatively fetched even for padding. -/
namespace Lachesis.FA4SplitContext
open Front Flow Prepare
open Dispatch (Location Record)

theorem Prepare.named_done {e : Env Reg Location} {pc count m : Nat} {id : BarId} {wait : Bool} {r : Record}
    (shape : (named e pc id count wait).shape m r)
    (reply : (named e pc id count wait).reply r) :
    ∃ s : State, ∃ u : Told, s.pc = pc ∧ s.meets = m ∧
      r = ⟨syncEvs e s full id.val false u ++
        barEvs (e.bar id) (count,none) 0 count 1 wait (u.own 2) (u.own 3),[]⟩ := by
  obtain ⟨s,u,hs,hm,h⟩ := shape
  refine ⟨s,u,hs,hm,?_⟩
  rcases h with h|⟨rfl,conflict⟩
  · exact h
  have got := reply _ _ u.ins rfl
  have ok : Compatible pc (fun _ => id.val) u.ins := fun j _ hj =>
    Option.some.inj (hj.symm.trans (got j))
  have arg : ArgOk id.val u.ins = true := by
    simp only [ArgOk,Offers.all,List.all_eq_true]
    intro j _
    cases hj : u.ins j with
    | none => rfl
    | some x => simp [ok j x hj]
  rw [ok.site hs,arg] at conflict
  contradiction

namespace Corr.Fix
variable {c : FA4SplitContext.Call} {S : Launches} {t : S.Thread} {p f a : Launched}
  {B : Block c} {u j v d : Nat} {F : Nat → Final} {z : Nat → Packed}
  {x : Entry Location}

def readPC (u j v : Nat) :=
  if j=0 then Block.resume u 0 - 8 + (3-v) else 4456+606*u+(7*v+(j-1))

def readAt (t : S.Thread) (u j v : Nat) (z : Packed) :=
  pickUp (readPC u j v) t.2.1.val t.2.2.val u j v z

theorem after_marker (hu : u<2) (hv : v<4) : done u+3 < readPC u j v := by
  unfold readPC done
  split
  · simp only [Block.resume]
    omega
  omega

theorem before_marker (hu : u<2) (hj : j<16) (hd : d<2) : writePC u j d < done u+3 := by
  have all : ∀ u : Fin 2, ∀ j : Fin 16, ∀ d : Fin 2, writePC u j d < done u+3 := by decide +kernel
  exact all ⟨u,hu⟩ ⟨j,hj⟩ ⟨d,hd⟩

namespace Block

private theorem inside_stage (hu : u<2) (h : x ∈ B.stageOut p.ℓ t u (F u) (z u)) :
    x ∈ B.ending p f t F z := by
  simp only [ending,List.mem_append]
  rcases show u=0 ∨ u=1 by omega with rfl|rfl
  · exact .inl h
  exact .inr (.inl h)

theorem marker_mem (hu : u<2) : marker t u ∈ B.ending p f t F z := by
  apply inside_stage hu
  simp only [stageOut,publish,List.mem_append,List.mem_cons]
  exact .inr (.inl (.inr (.inr (.inr (.inr (.inl rfl))))))

theorem read_mem (hu : u<2) (hj : j<8) (hv : v<4) (valid : B.has t.2.2.val u j) :
    readAt t u j v (z u) ∈ B.ending p f t F z := by
  apply inside_stage hu
  apply List.mem_append.mpr
  right
  apply List.mem_append.mpr
  right
  simp only [distribution,List.mem_append]
  left; left; left; left; left; left; left
  by_cases h0 : j=0
  · subst j
    right
    rw [firstRow,if_pos valid]
    apply List.mem_append.mpr
    left
    simp only [deferred,List.mem_cons,List.not_mem_nil,or_false]
    interval_cases v <;> first | exact .inl rfl | exact .inr (.inl rfl) |
      exact .inr (.inr (.inl rfl)) | exact .inr (.inr (.inr rfl))
  left
  refine List.mem_map.mpr ⟨7*v+(j-1),List.mem_range.mpr (by omega),?_⟩
  dsimp only [readAt,readPC]
  rw [if_neg h0,show (7*v+(j-1))%7+1=j by omega,show (7*v+(j-1))/7=v by omega]

end Block
end Corr.Fix
end Lachesis.FA4SplitContext

#print axioms Lachesis.FA4SplitContext.Corr.Fix.Block.read_mem
