import Kernels.FA4SplitContext.InitLate
import Kernels.FA4SplitContext.PrepareLocal

/-! # Locate an initialization at its unique position -/
namespace Lachesis.FA4SplitContext.Tile
open Front Flow Prepare W15 Exec
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t u : S.Thread}
  {H : History c S p f a} {w i j pc m k x o : Nat} {z : State} {b : Entry Location}
  {d : H.E} {odd : Bool} {cap : MbCount}

private def Prior (b : Entry Location) :=
  ∀ m r, b.shape m r → ∀ x odd,
    Ev.acc ⟨shared x (offset odd) 8,.fresh (capacity odd)⟩ ∉ r.own.flatten

private theorem Prior.read {fp v} : Prior (Prepare.read pc fp v) := by
  rintro _ _ ⟨_,rfl⟩; simp

private theorem Prior.twins {l r v y} : Prior (Prepare.twins pc l r v y) := by
  rintro _ _ ⟨_,_,rfl⟩; simp

private theorem Prior.fresh (h : o < 2368) : Prior (Tile.fresh pc (shared x o 8) cap) := by
  rintro _ _ rfl q odd mem
  simp only [List.flatten_cons,List.flatten_nil,List.append_nil,List.mem_singleton,Ev.acc.injEq,
    Access.mk.injEq] at mem
  have first := congrArg (·[0]?) mem.1
  have eq : some (some 1,Loc.byte "__dynamic_shmem__0" (some (q,none)) (offset odd)) =
      some (some 1,Loc.byte "__dynamic_shmem__0" (some (x,none)) o) := first
  cases odd <;> simp [offset] at eq <;> omega

private theorem Prior.exchange {v} : Prior (Prepare.exchange (S.prog.env t) pc v) := by
  rintro _ _ ⟨_,_,_,_,h⟩
  rcases h with rfl|⟨rfl,_⟩|⟨rfl,_⟩ <;> simp [StepOut.fail,syncEvs,meetEv]

private theorem Prior.barrier : Prior (Prepare.barrier (S.prog.env t) pc) := by
  rintro _ _ ⟨_,_,_,_,h⟩
  rcases h with rfl|⟨rfl,_⟩ <;> simp [StepOut.fail,syncEvs,meetEv,barEvs]

private theorem Prior.fence : Prior (initFence pc) := by rintro _ _ rfl; simp
private theorem Prior.start : Prior Tile.start := by rintro _ _ rfl; simp
private theorem Prior.cut : Prior cutoff := by rintro _ _ rfl; simp

set_option maxHeartbeats 2200000 in
private theorem sites (mem : b ∈ startup c f t (t.2.2.val/32) ++ [cutoff]) :
    Prior b ∨ Leader f t ∧ ∃ o, b = fresh (mailPC o) (shared t.2.1.val (offset o) 8) (capacity o) := by
  simp only [startup,firstSteps,Tile.arguments,broadcasts,initWork,stageInputs,stageOutputs,
    stageCorrections,stageMail,joinInit] at mem
  split_ifs at mem <;>
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false,false_or] at mem
  repeat' first
    | have eq : b = _ := mem; subst b; first
      | exact .inl Prior.barrier | exact .inl Prior.start | exact .inl Prior.read
      | exact .inl Prior.twins | exact .inl Prior.exchange | exact .inl Prior.fence
      | exact .inl (Prior.fresh (by decide)) | exact .inl Prior.cut
      | exact .inr ⟨⟨by assumption,by assumption⟩,false,rfl⟩
      | exact .inr ⟨⟨by assumption,by assumption⟩,true,rfl⟩
    | rcases mem with mem|mem

private theorem mark_fresh (P : SetupPath H t z) (le : i ≤ P.pre.length)
    (ev : H.X.ev d = .own t (t,i) 0 (.acc ⟨shared t.2.1.val (offset odd) 8,.fresh (capacity odd)⟩)) :
    Leader f t ∧ Marks P i (fresh (mailPC odd) (shared t.2.1.val (offset odd) 8) (capacity odd)) ∧
    (H.runs t)[i]? = some ⟨[[.acc ⟨shared t.2.1.val (offset odd) 8,.fresh (capacity odd)⟩]],[]⟩ := by
  obtain ⟨i',j,eq,hx⟩ := H.own ev
  have hi := (Prod.mk.inj eq).2
  subst i'
  obtain ⟨r,hr,hx⟩ := Option.bind_eq_some_iff.mp hx
  obtain ⟨st,hst,hj⟩ := Option.bind_eq_some_iff.mp hx
  have in_ := List.mem_flatten.mpr ⟨st,List.mem_of_getElem? hst,List.mem_of_getElem? hj⟩
  obtain ⟨_,m,tag,mem,shape⟩ := mark P hr (by rintro rfl; contradiction) le
  rcases sites mem with early|⟨lead,u,rfl⟩
  · exact (early m r shape _ _ in_).elim
  obtain rfl : r = ⟨[[.acc ⟨shared t.2.1.val (offset u) 8,.fresh (capacity u)⟩]],[]⟩ := shape
  have same : odd = u := by
    cases odd <;> cases u <;> first | rfl | simp [capacity] at in_ <;> contradiction
  subst u
  exact ⟨lead,tag,hr⟩

def NoLateFresh (H : History c S p f a) :=
  ∀ {t : S.Thread} {r : Record} {s v : State}, t.1.val = 1 → 178 ≤ s.pc → body s.pc →
    Next (S.prog.env t) s r v → ∀ fp cap, Ev.acc ⟨fp,.fresh cap⟩ ∉ r.own.flatten

theorem unique_fresh (F : Frame H) (N : NoLateFresh H)
    {b : H.E} (fresh_d : Fresh H x odd d) (fresh_b : Fresh H x odd b) : d = b := by
  have short {t : S.Thread} {i : Nat} {e : H.E} {z : State} (P : SetupPath H t z)
      (ht : t.1.val = 1)
      (ev : H.X.ev e = .own t (t,i) 0 (.acc ⟨shared x (offset odd) 8,.fresh (capacity odd)⟩)) :
      i ≤ P.pre.length := by
    by_contra! late
    obtain ⟨i',j,eq,hx⟩ := H.own ev
    have hi := (Prod.mk.inj eq).2
    subst i'
    obtain ⟨r,hr,hx⟩ := Option.bind_eq_some_iff.mp hx
    obtain ⟨st,hst,hj⟩ := Option.bind_eq_some_iff.mp hx
    obtain ⟨_,_,ge,body,step⟩ := later F P ht ev late hr
    exact N ht ge body step _ _ (List.mem_flatten.mpr ⟨st,List.mem_of_getElem? hst,List.mem_of_getElem? hj⟩)
  obtain ⟨t,i,ht,rfl,ev⟩ := fresh_d
  obtain ⟨u,j,hu,ux,ew⟩ := fresh_b
  obtain ⟨_,⟨P⟩⟩ := setupPath H ht
  obtain ⟨_,⟨Q⟩⟩ := setupPath H hu
  obtain ⟨leader,m,hr⟩ := mark_fresh P (short P ht ev) ev
  have lead := (mark_fresh Q (short Q hu ew) (odd:=odd) (d:=b) (by rw [ux]; exact ew)).1
  have same := lead.2
  rw [ux] at same
  have lanes := congrArg Fin.val (leader.2.symm.trans same)
  rw [Tile.lane,Tile.lane] at lanes
  have tu : t = u := AllReduce.thread_ext (ht.trans hu.symm) ux.symm
    (by have := leader.1; have := lead.1; omega)
  subst u
  have m' := (mark_fresh P (short P hu ew) ew).2.1
  have pos := W15.positions m m' (startup_order ..)
  have pos' := W15.positions m' m (startup_order ..)
  have ij : i = j := by omega
  subst j
  exact H.singleton hr ev ew

end Lachesis.FA4SplitContext.Tile
