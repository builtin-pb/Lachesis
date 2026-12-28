import Kernels.FA4SplitContext.InitPath
import Kernels.FA4SplitContext.PrepareReport

/-! # Which setup events could be arrivals at barrier zero? -/
namespace Lachesis.FA4SplitContext.Tile
open Front Flow Prepare W15
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {w i j pc m k : Nat} {y : Ev Location} {z : State}
  {e : Env Reg Location} {r : Record} {b : Entry Location}

private def Short (b : Entry Location) :=
  ∀ m r, b.shape m r → r.own.length < 4

private theorem Short.read {fp v} : Short (Prepare.read pc fp v) := by
  rintro _ _ ⟨_,rfl⟩
  simp

private theorem Short.twins {l r v y} : Short (Prepare.twins pc l r v y) := by
  rintro _ _ ⟨_,_,rfl⟩
  simp

private theorem Short.fresh {fp v} : Short (Tile.fresh pc fp v) := by
  rintro _ _ rfl
  simp

private theorem Short.exchange {v} : Short (Prepare.exchange e pc v) := by
  rintro _ _ ⟨_,_,_,_,h⟩
  rcases h with rfl|⟨rfl,_⟩|⟨rfl,_⟩ <;>
    simp [StepOut.fail,syncEvs,meetEv]

private theorem Short.fence : Short (initFence pc) := by
  rintro _ _ rfl
  simp

private theorem Short.start : Short Tile.start := by
  rintro _ _ rfl
  simp

private theorem Short.cut : Short cutoff := by
  rintro _ _ rfl
  simp

set_option maxHeartbeats 2000000 in
private theorem place (mem : b ∈ startup c f t w ++ [cutoff]) :
    Short b ∨ b = Prepare.barrier (S.prog.env t) 161 ∨ b = Prepare.barrier (S.prog.env t) 177 := by
  simp only [startup,firstSteps,Tile.arguments,broadcasts,initWork,stageInputs,stageOutputs,
    stageCorrections,stageMail,joinInit] at mem
  split_ifs at mem <;>
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false,false_or] at mem
  repeat' first
    | have eq : b = _ := mem; subst b; first
      | exact .inr (.inl rfl) | exact .inr (.inr rfl)
      | exact .inl Short.start | exact .inl Short.read | exact .inl Short.twins
      | exact .inl Short.exchange | exact .inl Short.fence | exact .inl Short.fresh
      | exact .inl Short.cut
    | rcases mem with mem|mem

theorem setupBar (H : History c S p f a) (ht : t.1.val = 1)
    (hr : (H.runs t)[i]? = some r)
    (shape : (Prepare.barrier (S.prog.env t) pc).shape m r)
    (ok : (Prepare.barrier (S.prog.env t) pc).reply r) : H.barAt t i := by
  obtain ⟨s,u,hs,hm,rfl⟩ := barrier_done shape ok
  refine ⟨s.pc,s.meets,u,?_⟩
  have wt : Lachesis.weight (S.prog.env t) = 1 := by
    unfold Lachesis.weight
    rw [(units H ht).1]
    split <;> rfl
  rw [hr,Dispatch.Bar.arrival,wt]
  rfl

theorem setupBars (c : FA4SplitContext.Call) (f : Launched) (t : S.Thread) (w : Nat) :
    Prepare.barrier (S.prog.env t) 161 ∈ startup c f t w ∧
    Prepare.barrier (S.prog.env t) 177 ∈ startup c f t w := by
  simp only [startup,initWork,stageMail,joinInit]
  split <;> simp

theorem afterSetup (F : Frame H) (P : SetupPath H t z) (ht : t.1.val = 1)
    {d : H.E} (ev : H.X.ev d = .own t (t,i) k y) (lt : P.pre.length < i) :
    1 < H.barIndex t i := by
  have done := setupDone F P ht ev lt
  obtain ⟨j,ji,mj,r,m,hr,hj,okj⟩ := setupVisit P done (setupBars ..).2
  obtain ⟨a,_,ma,s,n,hs,ha,oka⟩ := setupVisit P done (setupBars ..).1
  have aj := (W15.positions ma mj (startup_order ..)).mpr (by change 162 < 178; decide)
  have lower := H.barIndex_lt t (setupBar H ht hs ha oka) aj
  have upper := H.barIndex_lt t (setupBar H ht hr hj okj) (ji.trans lt)
  omega

private theorem at_site (P : SetupPath H t z) (le : i ≤ P.pre.length) (bar : H.barAt t i) :
    Marks P i (Prepare.barrier (S.prog.env t) 161) ∨
    Marks P i (Prepare.barrier (S.prog.env t) 177) := by
  obtain ⟨_,_,_,hr⟩ := bar
  obtain ⟨x,m,tag,mem,shape⟩ := Prepare.mark P hr (by simp [Dispatch.Bar.arrival,syncEvs]) le
  rcases place mem with small|rfl|rfl
  · have fail := small m _ shape
    simp [Dispatch.Bar.arrival,syncEvs,barEvs] at fail
  · exact .inl tag
  · exact .inr tag

theorem second_site (F : Frame H) (P : SetupPath H t z) (ht : t.1.val = 1)
    {d : H.E} (ev : H.X.ev d = .own t (t,i) k y)
    (bar : H.barAt t i) (ord : H.barIndex t i = 1) :
    Marks P i (Prepare.barrier (S.prog.env t) 177) := by
  have le : i ≤ P.pre.length := le_of_not_gt fun lt =>
    (afterSetup F P ht ev lt).ne ord.symm
  rcases at_site P le bar with early | late
  · obtain ⟨j,lt,prev,_⟩ := H.barIndex_before t (i:=i) (j:=0) (by omega)
    rcases at_site P (lt.le.trans le) prev with h|h
    · have bad : 162 < 162 := (W15.positions h early (startup_order ..)).mp lt
      omega
    · have bad : 178 < 162 := (W15.positions h early (startup_order ..)).mp lt
      omega
  exact late

end Lachesis.FA4SplitContext.Tile
