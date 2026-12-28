import Kernels.FA4SplitContext.SoftMount

/-! # Every initialization is the elected lane's, at the prescribed capacity -/
namespace Lachesis.FA4SplitContext.Tile.Low
open Front Flow Prepare W15 Exec
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t u : S.Thread}
  {H : History c S p f a} {w i j pc m k x o : Nat} {z : State} {b : Entry Location}
  {d : H.E} {odd : Bool} {cap : MbCount}

private def Dry (b : Entry Location) :=
  ∀ m r, b.shape m r → (r.unit=[] ∧ Ev.fence .tcAfter ∉ r.own.flatten) ∧ ∀ fp v, Ev.acc ⟨fp,.fresh v⟩ ∉ r.own.flatten

private theorem Dry.read {fp v} : Dry (Prepare.read pc fp v) := by
  rintro _ _ ⟨_,rfl⟩; simp

private theorem Dry.twins {l r v y} : Dry (Prepare.twins pc l r v y) := by
  rintro _ _ ⟨_,_,rfl⟩; simp

private theorem Dry.exchange {v} : Dry (Prepare.exchange (S.prog.env t) pc v) := by
  rintro _ _ ⟨_,_,_,_,h⟩
  rcases h with rfl|⟨rfl,_⟩|⟨rfl,_⟩ <;> simp [StepOut.fail,syncEvs,meetEv]

private theorem Dry.barrier : Dry (Prepare.barrier (S.prog.env t) pc) := by
  rintro _ _ ⟨_,_,_,_,h⟩
  rcases h with rfl|⟨rfl,_⟩ <;> simp [StepOut.fail,syncEvs,meetEv,barEvs]

private theorem Dry.fence : Dry (initFence pc) := by rintro _ _ rfl; simp
private theorem Dry.start : Dry Tile.start := by rintro _ _ rfl; simp
private theorem Dry.cut : Dry cutoff := by rintro _ _ rfl; simp

private theorem raised (lead : Leader f t) (where_ : site o = (pc,cap)) :
    Leader f t ∧ ∃ n, fresh pc (shared t.2.1.val o 8) cap =
      fresh (site n).1 (shared t.2.1.val n 8) (site n).2 := by
  exact ⟨lead,o,by rw [where_]⟩

set_option maxHeartbeats 2400000 in
private theorem sites (mem : b ∈ startup c f t (t.2.2.val/32) ++ [cutoff]) :
    Dry b ∨ Leader f t ∧ ∃ o, b = fresh (site o).1 (shared t.2.1.val o 8) (site o).2 := by
  simp only [startup,firstSteps,Tile.arguments,broadcasts,initWork,stageInputs,stageOutputs,
    stageCorrections,stageMail,joinInit] at mem
  split_ifs at mem <;>
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false,false_or] at mem
  repeat' first
    | have eq : b = _ := mem; subst b; first
      | exact .inl Dry.barrier | exact .inl Dry.start | exact .inl Dry.read
      | exact .inl Dry.twins | exact .inl Dry.exchange | exact .inl Dry.fence
      | exact .inl Dry.cut
      | exact .inr (raised ⟨by assumption,by assumption⟩ rfl)
    | rcases mem with mem|mem

theorem unit_free (mem : b ∈ startup c f t (t.2.2.val/32) ++ [cutoff])
    {r : Record} (h : b.shape m r) : r.unit = [] ∧ Ev.fence .tcAfter ∉ r.own.flatten := by
  rcases sites mem with dry|⟨_,o,rfl⟩
  · exact (dry _ r h).1
  cases h
  simp

theorem mark_fresh (F : Frame H) (P : SetupPath H t z)
    (ht : t.1.val = 1)
    (ev : H.X.ev d = .own t (t,i) 0 (.acc ⟨shared t.2.1.val o 8,.fresh cap⟩)) :
    Leader f t ∧ cap = (site o).2 ∧
      Marks P i (fresh (site o).1 (shared t.2.1.val o 8) (site o).2) ∧
      (H.runs t)[i]? = some ⟨[[.acc ⟨shared t.2.1.val o 8,.fresh cap⟩]],[]⟩ := by
  obtain ⟨i',j,eq,hx⟩ := H.own ev
  have hi := (Prod.mk.inj eq).2
  subst i'
  obtain ⟨r,hr,hx⟩ := Option.bind_eq_some_iff.mp hx
  obtain ⟨st,hst,hj⟩ := Option.bind_eq_some_iff.mp hx
  have in_ := List.mem_flatten.mpr ⟨st,List.mem_of_getElem? hst,List.mem_of_getElem? hj⟩
  have le : i ≤ P.pre.length := by
    by_contra! late
    obtain ⟨_,_,ge,body,step⟩ := later F P ht ev late hr
    exact noLateFresh H ht ge body step _ _ in_
  obtain ⟨_,m,tag,mem,shape⟩ := mark P hr (by rintro rfl; contradiction) le
  rcases sites mem with dry|⟨lead,n,rfl⟩
  · exact ((dry m r shape).2 _ _ in_).elim
  obtain rfl : r = ⟨[[.acc ⟨shared t.2.1.val n 8,.fresh (site n).2⟩]],[]⟩ := shape
  simp only [List.flatten_cons,List.flatten_nil,List.append_nil,List.mem_singleton,Ev.acc.injEq,
    Access.mk.injEq,Op.fresh.injEq] at in_
  have eq : some (some 1,Loc.byte "__dynamic_shmem__0" (some (t.2.1.val,none)) o) =
      some (some 1,Loc.byte "__dynamic_shmem__0" (some (t.2.1.val,none)) n) := congrArg (·[0]?) in_.1
  simp at eq
  subst n
  exact ⟨lead,in_.2,tag,by rw [in_.2]; exact hr⟩

end Lachesis.FA4SplitContext.Tile.Low
#print axioms Lachesis.FA4SplitContext.Tile.Low.mark_fresh
