import Kernels.MoeDispatch.Combine.Index
import Kernels.MoeDispatch.Combine.Shared
import Kernels.MoeDispatch.Vote

/-! # Ballot and source count -/

namespace Lachesis.Dispatch.Combine
open Front Flow
open AllReduce (sharedVec)

variable {S : Launches} {C : Calls} {t : S.Thread} {allow : Record → Prop}
    {T : Track (S.prog.env t) (Follows (S:=S) t.1 allow)}
    {i m x u y : Nat} {a : Routes} {v : Told}

def voted (x u y : Nat) (a : Routes) (v : Told) : Regs :=
  (57,mask v)::indexed x u y a

def countWrite (κ x : Nat) (v : Told) :=
  writeVec (sharedVec κ x countName 0 4 1) .weak 4 [number v]

def countDone (i u : Nat) := if u = 0 then i+4 else i+2

def publishCount (κ x u i : Nat) (v : Told) : Actions :=
  if u = 0 then [(i+3,countWrite κ x v)] else []

def voteAt (t : S.Thread) (u i : Nat) (a : Routes) (v : Told) : Actions :=
  [(i+2,ballot (S:=S) t 0 Site.combineVote (ind (a.active u)) v)]

private theorem tests (ha : a.Valid m) (hm : m ≤ 16384) (u : Nat) :
    AluOp.apply (.setp .gt 32 true) [a.ticket u,invalid] = ind (a.active u) ∧
    AluOp.apply (.setp .lt 32 true) [a.ticket u,0] = ind (¬a.active u) := by
  by_cases h : a.active u
  · have small := (Routes.used ha h).2
    rw [ind_one h,ind_zero (not_not.mpr h),a_gts,a_lts,
      show toInt 32 invalid = -1 by rfl,toInt_small (by omega),toInt_small (by decide)]
    exact ⟨ind_one (by omega),ind_zero (by omega)⟩
  rw [ind_zero h,ind_one h,Routes.unused h]
  exact ⟨rfl,rfl⟩

theorem ballot_mask (h : OfText (S.prog.env t) combineText.line Site.combineEnd 0)
    (meet : AllowsMeet allow) (ha : a.Valid m) (hm : m ≤ 16384)
    (p : T.Walk i i 70 0 (indexed x u y a) []) :
    ∃ v, T.Walk i (i+3) 73 1 (voted x u y a v) (voteAt (S:=S) t u i a v) := by
  have p := p.alu (ns:=[a.ticket u,invalid]) (w:=ind (a.active u)) h rfl rfl rfl rfl rfl
    (tests ha hm u).1
  have p := p.alu (ns:=[invalid]) (w:=invalid) h rfl rfl rfl rfl rfl rfl
  obtain ⟨v,p⟩ := p.vote (pc:=Site.combineVote) (x:=ind (a.active u)) h rfl rfl meet rfl rfl
  rw [show (if ind (a.active u) = 0 then 0 else 1) = ind (a.active u) by
    by_cases hh : a.active u <;> simp [ind,hh]] at p
  exact ⟨_,p.keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial)⟩

theorem write_count (H : History S C)
    (h : OfText (S.prog.env t) combineText.line Site.combineEnd 0)
    (hc : t.1.val/8%6 = 5) (hu : u < 32)
    (p : T.Walk i i 73 1 (voted x u y a v) []) :
    T.Walk i (countDone i u) 77 1 (voted x u y a v)
      (publishCount t.1.val t.2.1.val u i v) := by
  have p := p.alu (ns:=[u,0]) (w:=ind (u ≠ 0)) h rfl rfl rfl rfl rfl
    (by rw [setp_s32 (by omega) (by decide)]; simp [Cmp.test,ind])
  have p := p.branch (w:=ind (u ≠ 0)) h rfl rfl rfl
  by_cases lane : u = 0
  · rw [ite_eq_left (ind_zero (not_not.mpr lane))] at p
    have p := p.alu (ns:=[mask v]) (w:=number v) h rfl rfl rfl rfl rfl rfl
    have p := p.put (xs:=[number v]) h rfl rfl rfl rfl (H.count_vec t hc)
    simp only [countDone,publishCount,lane,↓reduceIte] at p ⊢
    exact p.keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial)
  · rw [ite_eq_right (ind_ne.mpr lane)] at p
    simp only [countDone,publishCount,lane,↓reduceIte]
    exact p.keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial)

theorem branch_active (h : OfText (S.prog.env t) combineText.line Site.combineEnd 0)
    (ha : a.Valid m) (hm : m ≤ 16384)
    (p : T.Walk i i 77 1 (voted x u y a v) []) :
    T.Walk i (i+2) (if a.active u then 79 else 99) 1 (voted x u y a v) [] := by
  have p := p.alu (ns:=[a.ticket u,0]) (w:=ind (¬a.active u)) h rfl rfl rfl rfl rfl
    (tests ha hm u).2
  have p := p.branch (w:=ind (¬a.active u)) h rfl rfl rfl
  rw [show (if ind (¬a.active u) = 0 then 78+1 else 99) = (if a.active u then 79 else 99) by
    by_cases hh : a.active u <;> simp [hh,ind]] at p
  exact p.keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial)

end Lachesis.Dispatch.Combine
