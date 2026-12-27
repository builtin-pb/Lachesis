import Kernels.GatedDelta.LoaderPoint

/-! # The operands of the elected copy bodies -/

namespace Lachesis.GatedDelta.Loader
open Front Flow

/-- Copies in the pair and final iteration inherit two addresses.
The peeled and padding iterations recompute one or both addresses. -/
def inherited (v : Sites) (l : Port) (z : Nat) : Regs :=
  let d := adr (16384*(z%l.x.depth))
  match l with
  | .key => [(v.copyReg-1,d),(v.expectReg-3,adr (8*(z%4)))]
  | _ => [(v.copyReg-2,d),(v.copyReg-1,adr (l.x.word false z).off)]

def inputs (k : KLaunch) (c : Nat) (p : Piece) (l : Port) (a h j z : Nat) : Regs :=
  [(95,1024),(2303,work k c 0),(6482,work k c 1),(6544,h/2),(6546,h%2)] ++
  match p with
  | .single => (6754,a+64*j) :: match l with
    | .key => [(6461,z%4)]
    | .query => [(6460,z%2)]
    | .value => inherited (sites p l) l z
  | .pad => (6955,a+64*j) :: match l with
    | .key => [(6857,z%4),(6957,adr (8*(z%4)))]
    | .query => [(6892,z%2)]
    | .value => [(6924,z%3)]
  | _ => (6486,a) :: (if p = .last then 6541 else 6551,p.index j) ::
      inherited (sites p l) l z

def Operand (k : KLaunch) (d : KDecoded) (t : Thread k) (p : Piece) (l : Port) (u : Fin 2) :=
  ∀ {a f h j z n m : Nat} {b : Regs} {q : Tree},
    h < 32 → a+64*(j+1) < 2^31 → (p = .second → 0 < j) →
    b.all (fun y => y.1 < (sites p l).reg u) = true →
    Keeps b (inputs k t.1 p l a h j z) →
    Walk (env k d t) n ((sites p l).pc u + (sites p l).width) m b q →
    Walk (env k d t) (n+((sites p l).width-3)) ((sites p l).pc u+3) m b
      (.ask (Walk.loadBox k t.1 l.map f h (a+64*j) u (l.dest z u)
        (l.x.word false z) (z/l.x.depth)) fun _ _ => q)

variable {k : KLaunch} {d : KDecoded} {t : Thread k}

set_option maxHeartbeats 2400000 in
set_option pp.maxSteps 96 in
theorem operandPair (s : Setup k d) (p : Piece) (l : Port) (u : Fin 2)
    (hp : p = .first ∨ p = .second ∨ p = .last) :
    Operand k d t p l u := by
  intro a f h j z n m b q hh hr hj low saved cont
  have ht := s.ofText t
  have hp' : a+64*j < 2^31 := by omega
  have dest := destDisp l z u u.isLt
  have hl : (inputs k t.1 p l a h j z ++ b).all (fun y => y.1 < (sites p l).reg u) = true := by
    rw [List.all_append,low,Bool.and_true]
    cases p <;> cases l <;> fin_cases u <;> rfl
  refine focused saved cont ?_
  intro post
  rcases hp with rfl | rfl | rfl
  · cases l
    case key =>
      fin_cases u <;>
        refine Go.alu ht rfl rfl rfl rfl rfl (s.stepWork t (j := 1) (by decide)) ?_
      all_goals
        refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
        refine Go.alu ht rfl rfl rfl rfl rfl (rowStart hr) ?_
        iterate 2 refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
        refine Walk.policy s rfl rfl rfl ?_
        refine issue s .key hh hp' (by decide) rfl rfl
          (congrArg some dest) rfl
          (congrArg some (arriveDisp .key z)) rfl ?_
        exact dropHigh 5 _ post hl rfl rfl
    case query =>
      fin_cases u
      all_goals
        refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
        refine Go.alu ht rfl rfl rfl rfl rfl (rowStart hr) ?_
        iterate 2 refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
        refine Walk.policy s rfl rfl rfl ?_
        refine issue s .query hh hp' (by decide) rfl rfl
          (congrArg some dest) rfl
          (congrArg some (zeroDisp .query z)) rfl ?_
        exact dropHigh 4 _ post hl rfl rfl
    case value =>
      fin_cases u
      all_goals
        refine Go.alu ht rfl rfl rfl rfl rfl (s.stepWork t (j := 2) (by decide)) ?_
        refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
        refine Go.alu ht rfl rfl rfl rfl rfl (rowStart hr) ?_
        iterate 2 refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
        refine Walk.policy s rfl rfl rfl ?_
        refine issue s .value hh hp' (by decide) rfl rfl
          (congrArg some dest) rfl
          (congrArg some (zeroDisp .value z)) rfl ?_
        exact dropHigh 5 _ post hl rfl rfl
  · cases l
    case key =>
      fin_cases u <;>
        refine Go.alu ht rfl rfl rfl rfl rfl (s.stepWork t (j := 1) (by decide)) ?_
      all_goals
        refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
        refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
        refine Go.alu ht rfl rfl rfl rfl rfl (rowSecond hr (hj rfl)) ?_
        iterate 2 refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
        refine Walk.policy s rfl rfl rfl ?_
        refine issue s .key hh hp' (by decide) rfl rfl
          (congrArg some dest) rfl
          (congrArg some (arriveDisp .key z)) rfl ?_
        exact dropHigh 6 _ post hl rfl rfl
    case query =>
      fin_cases u
      all_goals
        refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
        refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
        refine Go.alu ht rfl rfl rfl rfl rfl (rowSecond hr (hj rfl)) ?_
        iterate 2 refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
        refine Walk.policy s rfl rfl rfl ?_
        refine issue s .query hh hp' (by decide) rfl rfl
          (congrArg some dest) rfl
          (congrArg some (zeroDisp .query z)) rfl ?_
        exact dropHigh 5 _ post hl rfl rfl
    case value =>
      fin_cases u
      all_goals
        refine Go.alu ht rfl rfl rfl rfl rfl (s.stepWork t (j := 2) (by decide)) ?_
        refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
        refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
        refine Go.alu ht rfl rfl rfl rfl rfl (rowSecond hr (hj rfl)) ?_
        iterate 2 refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
        refine Walk.policy s rfl rfl rfl ?_
        refine issue s .value hh hp' (by decide) rfl rfl
          (congrArg some dest) rfl
          (congrArg some (zeroDisp .value z)) rfl ?_
        exact dropHigh 6 _ post hl rfl rfl
  · cases l
    case key =>
      fin_cases u <;>
        refine Go.alu ht rfl rfl rfl rfl rfl (s.stepWork t (j := 1) (by decide)) ?_
      all_goals
        refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
        refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
        refine Go.alu ht rfl rfl rfl rfl rfl (rowLast hr) ?_
        iterate 2 refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
        refine Walk.policy s rfl rfl rfl ?_
        refine issue s .key hh hp' (by decide) rfl rfl
          (congrArg some dest) rfl
          (congrArg some (arriveDisp .key z)) rfl ?_
        exact dropHigh 6 _ post hl rfl rfl
    case query =>
      fin_cases u
      all_goals
        refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
        refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
        refine Go.alu ht rfl rfl rfl rfl rfl (rowLast hr) ?_
        iterate 2 refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
        refine Walk.policy s rfl rfl rfl ?_
        refine issue s .query hh hp' (by decide) rfl rfl
          (congrArg some dest) rfl
          (congrArg some (zeroDisp .query z)) rfl ?_
        exact dropHigh 5 _ post hl rfl rfl
    case value =>
      fin_cases u
      all_goals
        refine Go.alu ht rfl rfl rfl rfl rfl (s.stepWork t (j := 2) (by decide)) ?_
        refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
        refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
        refine Go.alu ht rfl rfl rfl rfl rfl (rowLast hr) ?_
        iterate 2 refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
        refine Walk.policy s rfl rfl rfl ?_
        refine issue s .value hh hp' (by decide) rfl rfl
          (congrArg some dest) rfl
          (congrArg some (zeroDisp .value z)) rfl ?_
        exact dropHigh 6 _ post hl rfl rfl

end Lachesis.GatedDelta.Loader
