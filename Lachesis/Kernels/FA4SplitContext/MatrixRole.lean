import Kernels.FA4SplitContext.MatrixScript
import Kernels.FA4SplitContext.MatrixEnter
import Kernels.FA4SplitContext.MatrixExit

/-! # Allocation, barrier and release replies at their actual ordinals -/
namespace Lachesis.FA4SplitContext.Tile.Matrix
open Front Flow Prepare
open W15 (Script Role Table OfferAt)
open Dispatch (Location)

variable {S : Launches} {t : S.Thread} {c : FA4SplitContext.Call} {p f a : Launched}
  {H : History c S p f a} {u v : List OfferAt} {es xs : List (Entry Location)}
  {pc x i b m : Nat} {K : Table} {value : Nat → Nat} {winner : Fin 32}

private theorem agrees {y : Entry Location} {arg : Nat}
    (mt : y.meets = 1) (rep : y.reply = heard pc (fun _ => arg))
    (explain : ∀ r, y.shape m r → ∃ (s : State) (u : Told) (rest : List (List (Ev Location))),
      s.pc = pc ∧ s.meets = m ∧ (∀ l o ins, Ev.meet l o ins ∉ rest.flatten) ∧
      (r = ⟨syncEvs (S.prog.env t) s full arg false u ++ rest,[]⟩ ∨
        (r = StepOut.fail ⟨[[meetEv (S.prog.env t) s full arg u.ins]],[]⟩ ∧
          (MeetOk s u.ins && ArgOk arg u.ins) = false)))
    (site : K.site m = pc) (val : K.value m = fun _ => arg) : Role H t K m y := by
  refine .speaks mt ?_ ?_
  · intro r hr
    rw [site,val,rep]
    obtain ⟨s,u,rest,hs,hm,_,ok⟩ := explain r hr
    refine ⟨⟨u.ins,?_,?_⟩,rfl⟩
    · rcases ok with rfl|⟨rfl,_⟩ <;> simp [syncEvs,StepOut.fail,meetEv,hs,hm]
    rcases ok with rfl|⟨rfl,bad⟩
    · rw [← hm]; exact .inl ⟨.weak,u.own 1,rfl⟩
    refine .inr ⟨by simp [StepOut.fail,meetEv,hs,hm],fun h => ?_⟩
    have yes : ArgOk arg u.ins = true := by
      simp only [ArgOk,Offers.all,List.all_eq_true]
      intro j _
      cases eq : u.ins j with
      | none => rfl
      | some o => simp [h j o eq]
    rw [h.site hs,yes] at bad
    contradiction
  intro r hr n o ins hit
  obtain ⟨s,u,rest,hs,hm,quiet,ok⟩ := explain r hr
  rw [site,val]
  rcases ok with rfl|⟨rfl,_⟩ <;>
    simp [syncEvs,StepOut.fail,meetEv,hs,hm,History.meet,quiet] at hit <;>
    exact ⟨hit.1,hit.2.1⟩

private theorem Tracks.bar2 (rest : Tracks H t u es) :
    Tracks H t ((pc,fun _ => 2)::u) (named (S.prog.env t) pc 2 416 true :: es) := by
  refine .one rfl (fun s a => agrees rfl rfl ?_ s a) rest
  rintro r ⟨y,w,h,m,ok⟩
  exact ⟨y,w,barEvs ((S.prog.env t).bar 2) (416,none) 0 416 1 true (w.own 2) (w.own 3),
    h,m,by simp [barEvs],ok⟩

private theorem Tracks.sync {arg : Nat} {steps : Stages}
    (quiet : ∀ s u d zs, steps s u d = some zs → ∀ l o ins, Ev.meet l o ins ∉ zs.flatten)
    (rest : Tracks H t u es) :
    Tracks H t ((pc,fun _ => arg)::u) (collective (S.prog.env t) pc arg steps :: es) := by
  refine .one rfl (fun s a => agrees rfl rfl ?_ s a) rest
  rintro r ⟨s,u,d,zs,h,m,done,ok⟩
  exact ⟨s,u,zs,h,m,quiet _ _ _ _ done,ok⟩

def grantOffers : List OfferAt := [(1362,fun _ => Nat.pair 512 1336),(1363,fun _ => 2)]
def closeOffers : List OfferAt :=
  [(2159,fun _ => 0),(2160,fun _ => 2),(2162,fun _ => Nat.pair 512 0)]

theorem Tracks.alloc :
    Tracks H t grantOffers [collective (S.prog.env t) 1362 (Nat.pair 512 1336)
        (grant (S.prog.env t) x),named (S.prog.env t) 1363 2 416 true] := by
  refine Tracks.sync ?_ (.bar2 .nil)
  intro s u d zs step
  unfold grant at step
  by_cases lead : (S.prog.env t).leads = true
  · rw [if_pos lead] at step
    obtain ⟨_,_,step⟩ := Option.bind_eq_some_iff.mp step
    obtain ⟨_,_,done⟩ := Option.bind_eq_some_iff.mp step
    cases done
    simp [lead]
  rw [if_neg lead] at step
  cases step
  simp [lead]

theorem Tracks.close :
    Tracks H t closeOffers (Matrix.close (S.prog.env t) x) := by
  refine Tracks.sync ?_ (.bar2 (.sync ?_ (fun _ _ _ => .leave)))
  all_goals
    rintro s u d zs step
    cases step
    cases (S.prog.env t).leads <;> simp

end Lachesis.FA4SplitContext.Tile.Matrix
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.Tracks.alloc
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.Tracks.close
