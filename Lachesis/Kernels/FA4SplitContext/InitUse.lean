import Kernels.FA4SplitContext.InitCause
import Kernels.FA4SplitContext.W15Bare

/-! # All mailbox observations and returns follow setup -/

namespace Lachesis.FA4SplitContext.Tile
open Front Flow Prepare W15 Exec
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {w i j pc m k x : Nat} {z : State} {b : Entry Location}
  {d : H.E} {odd : Bool} {a' : Access Location Empty .thread}

def barrierUse : Op Empty .thread → Bool
  | .read (.strong _ .cta) .. | .rmw _ (.mb ..) .. => true
  | _ => false

private def Before (b : Entry Location) :=
  ∀ m r, b.shape m r → ∀ a, Ev.acc a ∈ r.own.flatten → barrierUse a.op →
    ∀ x o, (some 1,Loc.byte "__dynamic_shmem__0" (some (x,none)) o) ∉ a.fp

private theorem Before.read {fp v} : Before (Prepare.read pc fp v) := by
  rintro _ _ ⟨_,rfl⟩ a h; simp at h; subst a; intro; contradiction

private theorem Before.twins {l r v y} : Before (Prepare.twins pc l r v y) := by
  rintro _ _ ⟨_,_,rfl⟩ a h; simp at h; rcases h with rfl|rfl <;> intro <;> contradiction

private theorem Before.fresh {fp v} : Before (Tile.fresh pc fp v) := by
  rintro _ _ rfl a h; simp at h; subst a; intro; contradiction

private theorem Before.exchange {v} : Before (Prepare.exchange (S.prog.env t) pc v) := by
  rintro _ _ ⟨_,_,_,_,h⟩
  rcases h with rfl|⟨rfl,_⟩|⟨rfl,_⟩ <;>
    simp [StepOut.fail,syncEvs,meetEv,History.meet]

private theorem Before.barrier : Before (Prepare.barrier (S.prog.env t) pc) := by
  rintro _ _ ⟨_,_,_,_,h⟩
  rcases h with rfl|⟨rfl,_⟩ <;>
    simp [StepOut.fail,syncEvs,meetEv,barEvs,History.meet,History.bar]

private theorem Before.fence : Before (initFence pc) := by rintro _ _ rfl; simp
private theorem Before.start : Before Tile.start := by rintro _ _ rfl; simp
private theorem Before.cut : Before cutoff := by rintro _ _ rfl; simp

set_option maxHeartbeats 2000000 in
private theorem before_use (mem : b ∈ startup c f t w ++ [cutoff]) : Before b := by
  simp only [startup,firstSteps,Tile.arguments,broadcasts,initWork,stageInputs,stageOutputs,
    stageCorrections,stageMail,joinInit] at mem
  split_ifs at mem <;>
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false,false_or] at mem
  repeat' first
    | have eq : b = _ := mem; subst b; first
      | exact Before.barrier | exact Before.start | exact Before.read | exact Before.twins
      | exact Before.exchange | exact Before.fence | exact Before.fresh | exact Before.cut
    | rcases mem with mem|mem

theorem after_use {off : Nat} (F : Frame H) (ht : t.1.val = 1)
    (ev : H.X.ev d = .own t (t,i) k (.acc a')) (huse : barrierUse a'.op)
    (fp : a'.fp = shared x off 8) : 1 < H.barIndex t i := by
  obtain ⟨_,⟨P⟩⟩ := setupPath H ht
  refine afterSetup F P ht ev (lt_of_not_ge ?_)
  intro le
  obtain ⟨i',j,eq,hx⟩ := H.own ev
  have hi := (Prod.mk.inj eq).2
  subst i'
  obtain ⟨r,hr,hx⟩ := Option.bind_eq_some_iff.mp hx
  obtain ⟨st,hst,hj⟩ := Option.bind_eq_some_iff.mp hx
  have in_ := List.mem_flatten.mpr ⟨st,List.mem_of_getElem? hst,List.mem_of_getElem? hj⟩
  obtain ⟨_,m,_,mem,shape⟩ := mark P hr (by rintro rfl; contradiction) le
  apply before_use mem m r shape a' in_ huse x off
  rw [fp]
  exact List.mem_map.mpr ⟨0,by simp,rfl⟩

theorem mail_ready (F : Frame H) (G : H.Barriers (secondIndex H))
    (seen : Publication H x odd d ∨ Sampled H x odd d) :
    ∃ z, Fresh H x odd z ∧ H.X.Cause z d := by
  rcases seen with ⟨t,i,v,ht,rfl,_,ev⟩|⟨t,i,k,s,u,v,ht,rfl,ev⟩
  all_goals
    have ord := after_use F ht ev rfl (off:=offset odd) (x:=t.2.1.val) rfl
    have before : key (mailPC odd) < key 177 := by cases odd <;> decide
    obtain ⟨u,j,b,hu,hc,_,hb,ca⟩ := create (fp:=shared t.2.1.val (offset odd) 8)
      (cap:=capacity odd) F G ht ev ord (by rw [tcgen05,ev])
      (by rw [proxy,ev]) (by rw [address,ev]; rfl)
      (fun w _ he leader => by rw [← he]; exact creates_mail c leader) before
    exact ⟨b,⟨u,j,hu,hc,hb⟩,ca⟩

end Lachesis.FA4SplitContext.Tile
