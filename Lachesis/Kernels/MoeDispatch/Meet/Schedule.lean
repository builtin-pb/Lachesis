import Kernels.MoeDispatch.Meet.Past
import Kernels.MoeDispatch.Meet.Accept

/-! # Sites shared by all lanes

A schedule assigns a site to each (launch, warp, meeting number).
For an initial segment we only need the schedule below a given
number of meetings. It applies to the first unchecked step too. -/

namespace Lachesis.Dispatch.Meet
open Front Warp

abbrev Sites := Nat → Nat → Nat → Nat

variable {S : Launches} {C : Calls} {H : History S C} {t : S.Thread}
    {allow : Record → Prop} {P : H.Prefix t allow} {l : Location} {o : Offer} {ins : Offers}
    {sites : Sites} {cap : Nat → Prop}

def Regular (sites : Sites) (t : S.Thread) (r : Record) : Prop :=
  ∀ l o ins, MeetR r l o ins → r ≠ refused l o ins ∧
    ∃ m, l = (S.prog.env t).meet full m ∧
      Compatible (S := S) t (sites t.1.val (t.2.2.val/32) m) o

def Scheduled (sites : Sites) (cap : Nat → Prop) (P : H.Prefix t allow) : Prop :=
  ∀ i, ¬Exited (S.prog.env t) (P.state i) → i ≤ P.cut → cap (P.state i).meets →
    Regular (S := S) sites t (P.recd i)

theorem quiet {r : Record}
    (hr : ∀ st ∈ r.own, ∀ l o ins, Ev.meet l o ins ∉ st) :
    Regular (S := S) sites t r := by
  intro l o ins hm
  obtain ⟨st,hs,h⟩ := hm.mem
  exact (hr st hs _ _ _ h).elim

theorem scheduled {n m : Nat} {rs : Actions}
    (path : P.toTrack.Walk 0 n (S.prog.env t).code.length m [] rs)
    (all : ∀ i r, (i,r) ∈ rs → Regular (S := S) sites t r) :
    Scheduled sites cap P := by
  intro i live hi _
  have lt : i < n := by
    rcases (hi.trans (P.upper path)).lt_or_eq with h|rfl
    · exact h
    exact (live (by rw [Exited,path.here.pc,List.getElem?_eq_none (by omega)])).elim
  rcases (path.path.at_step (Nat.zero_le _) lt).2 with eq|mem
  · rw [eq]; exact quiet (by simp)
  · exact all i _ mem

theorem boundary (plan : Scheduled sites cap P) (hc : cap (P.state P.cut).meets)
    (hr : (H.runs t)[P.cut]? = some (refused l o ins)) :
    l = (S.prog.env t).meet full (P.state P.cut).meets ∧
    Compatible (S := S) t (sites t.1.val (t.2.2.val/32) (P.state P.cut).meets) o ∧
    ∃ z, Valid (S.prog.env t) (P.state P.cut) (refused l o ins) z := by
  have hit : MeetR (refused l o ins) l o ins := ⟨0,0,rfl⟩
  obtain ⟨z,hz⟩ := P.suffix
  rw [List.drop_eq_getElem_cons (List.getElem?_eq_some_iff.mp hr).1,
    (List.getElem?_eq_some_iff.mp hr).2] at hz
  obtain ⟨b,step,_⟩ := hz
  have live : ¬Exited (S.prog.env t) (P.state P.cut) := by
    intro dead
    rcases step with v|f
    · rw [Valid,show (S.prog.env t).code[_]? = none from dead] at v
      exact v
    · exact f.noStep.1 dead
  have here := plan P.cut live le_rfl hc
  rcases P.boundary _ hr with eq|⟨w,v⟩
  · rw [eq] at here
    exact ((here l o ins hit).1 rfl).elim
  obtain ⟨g,i,line,st⟩ := stepFacts v
  obtain ⟨mask,on_,el,site0,arg,_⟩ := st.meet _ _ _ hit
  have act := P.toTrack.valid (i := P.cut) ⟨_,_,v⟩
  obtain ⟨g',i',line',st'⟩ := stepFacts act
  obtain ⟨eg,ei⟩ := Prod.mk.inj (Option.some.inj (line'.symm.trans line))
  subst g i
  obtain ⟨o',ins',mv⟩ := st'.fires on_ mask
  rw [← el] at mv
  obtain ⟨-,m,at_,good⟩ := here _ _ _ mv
  obtain ⟨-,-,-,site1,arg',-⟩ := st'.meet _ _ _ mv
  have meq := el.symm.trans at_
  simp only [History.meet,Prod.mk.injEq,Loc.meet.injEq] at meq
  obtain rfl : m = (P.state P.cut).meets := by omega
  have pos := site0.trans (site1.symm.trans good.1)
  refine ⟨at_,⟨pos,?_⟩,w,v⟩
  intro hbar
  rw [IsBar,← pos,site0] at hbar
  have checked : checkedI i' = true := by
    obtain ⟨_,e⟩ := Prod.mk.inj (Option.some.inj (line'.symm.trans hbar))
    rw [e]
    rfl
  have same := Option.some.inj ((arg checked).symm.trans (arg' checked))
  exact same.trans (good.2 (by rw [IsBar,← pos,site0]; exact hbar))

end Lachesis.Dispatch.Meet
#print axioms Lachesis.Dispatch.Meet.boundary
