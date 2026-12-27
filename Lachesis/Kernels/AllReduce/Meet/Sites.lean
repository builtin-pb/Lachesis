import Kernels.AllReduce.Meet.Steps

/-! # Which meeting each warp visits

The first warp waits at barrier one. The other 27 warps arrive without waiting. Each warp then performs two five-step butterfly sums separated by the barrier on shared memory. -/

namespace Lachesis.AllReduce.Meet
open Front Warp

def site (warp m : Nat) : Nat :=
  if m=0 then if warp=0 then Site.countSync else Site.countArrive
  else if m<6 then 269+2*m else if m=6 then Site.warpSums else 282+2*m

def Expected (warp m : Nat) (o : Offer) : Prop :=
  m < 12 ∧ o.site = site warp m ∧ (m=0 → o.arg = 1) ∧ (m=6 → o.arg = 0)

variable {S : Launches} {C : Calls} {H : History S C} {t : S.Thread}
    {P : H.Prefix t} {l : Location} {o : Offer} {ins : Offers}

/-- The requirement on a single record, also for steps beyond the observed prefix. -/
def Regular (t : S.Thread) (r : Record) : Prop :=
  ∀ l o ins, MeetR r l o ins → r ≠ refused l o ins ∧ 8 ≤ t.1.val%16 ∧
    ∃ m, l = (S.prog.env t).meet full m ∧ Expected (t.2.2.val/32) m o

def Ordered (P : H.Prefix t) : Prop :=
  ∀ i, ¬Exited (S.prog.env t) (P.state i) → i ≤ P.cut → Regular (S := S) t (P.recd i)

theorem quiet {r : Record}
    (hr : ∀ st ∈ r.own, ∀ l o ins, Ev.meet l o ins ∉ st) :
    Regular (S := S) t r := by
  intro l o ins hm
  obtain ⟨st,hs,h⟩ := hm.mem
  exact (hr st hs _ _ _ h).elim

theorem ordered {n m : Nat} {rs : Actions}
    (path : P.toTrack.Walk 0 n (S.prog.env t).code.length m [] rs)
    (all : ∀ i r, (i,r) ∈ rs → Regular (S := S) t r) : Ordered P := by
  intro i live hi
  have lt : i < n := by
    rcases (hi.trans (P.upper path)).lt_or_eq with h|rfl
    · exact h
    exact (live (by rw [Exited,path.here.pc,List.getElem?_eq_none (by omega)])).elim
  rcases (path.path.at_step (Nat.zero_le _) lt).2 with eq|mem
  · rw [eq]; exact quiet (by simp)
  · exact all i _ mem

/-- Site and operand constraints on the planned record also hold of a refused offer at its boundary. -/
theorem boundary (plan : Ordered P) (hr : (H.runs t)[P.cut]? = some (refused l o ins)) :
    8 ≤ t.1.val%16 ∧ l = (S.prog.env t).meet full (P.state P.cut).meets ∧
    Expected (t.2.2.val/32) (P.state P.cut).meets o ∧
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
  have here := plan P.cut live le_rfl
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
  obtain ⟨-,hn,m,at_,bound,eq,first,last⟩ := here _ _ _ mv
  obtain ⟨-,-,-,site1,arg',-⟩ := st'.meet _ _ _ mv
  have meq := el.symm.trans at_
  simp only [History.meet,Prod.mk.injEq,Loc.meet.injEq] at meq
  obtain rfl : m = (P.state P.cut).meets := by omega
  have pos := site0.trans (site1.symm.trans eq)
  have bar (h : (P.state P.cut).meets = 0 ∨ (P.state P.cut).meets = 6) : o.arg = o'.arg := by
    have checked : checkedI i' = true := by
      have code := H.norm_text t hn
      rw [← site0,pos] at line
      rcases h with h|h
      · by_cases h0 : t.2.2.val / 32 = 0
        · rw [h,show site (t.2.2.val / 32) 0 = Site.countSync by simp [site,h0],code.1 rfl] at line
          cases line; rfl
        · rw [h,show site (t.2.2.val / 32) 0 = Site.countArrive by simp [site,h0],code.1 rfl] at line
          cases line; rfl
      · rw [h,show site (t.2.2.val / 32) 6 = Site.warpSums by rfl,code.1 rfl] at line
        cases line; rfl
    exact Option.some.inj ((arg checked).symm.trans (arg' checked))
  exact ⟨hn,at_,⟨bound,pos,fun h => (bar (.inl h)).trans (first h),
    fun h => (bar (.inr h)).trans (last h)⟩,w,v⟩

end Lachesis.AllReduce.Meet
