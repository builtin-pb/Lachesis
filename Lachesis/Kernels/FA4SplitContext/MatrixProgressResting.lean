import Kernels.FA4SplitContext.MatrixProgressRearm
import Kernels.FA4SplitContext.MatrixProgressRelay
import Kernels.FA4SplitContext.CopyProgressHead

/-! # Inactive loader lanes can always pass the drain -/
namespace Lachesis.FA4SplitContext.Tile.Matrix.Progress
open Front Flow Prepare Exec
open Dispatch (Location Record)
open Corr.Fix (Block turns)
open Soft.Feed (MatrixLane UnitAt Commit Port)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {σ : Stall c S p f a} {t u l : S.Thread} {B : Block c}
  {i j k m n x d h a' pc off : Nat} {y : Entry Location}
  {xs ys : List (Entry Location)} {e : Env Reg Location} {winner : Fin 32}
  {r : Record} {b : σ.E}
namespace Rest
open Corr.Fix.Overlay
variable {o : Nat}

open Classical

def Slot (o : Nat) := o=8 ∨ o=24 ∨ o=64 ∨ o=72 ∨ o=80 ∨ o=88

private theorem startup_sub (hw : t.2.2.val/32=14) :
    startup c f t (t.2.2.val/32) <+: Loader.resting c p f t := by
  let e := S.prog.env t
  let w := Fin.ofNat 32 (f.ℓ.leader t.2.1.val 14 full)
  have first : startup c f t (t.2.2.val/32) <+: loaderStart c p f t := by
    refine ⟨adjust e 180 (some 1,.wg t.2.1.val (t.2.2.val/128)) ::
      prepareSlot e (paramWord t) (fun j => workspace c p.ℓ t.2.1.val (8*j) 8) (f.ℓ.arg 11) w,?_⟩
    rw [loaderStart,hw]
    simp only [startup,firstSteps,broadcasts,joinInit,prologue,List.cons_append,
      List.append_assoc,List.nil_append]
    rfl
  rw [Loader.resting,Loader.opening,List.append_assoc]
  exact first.trans ⟨_,rfl⟩

private theorem steps (hw : t.2.2.val/32=14)
    (lo : (startup c f t (t.2.2.val/32)).length ≤ j)
    (get : (Loader.resting c p f t)[j]?=some y) :
    Local (S.prog.env t) y ∨
      ∃ pc o, Slot o ∧ y=Tile.observe pc (shared t.2.1.val o 8) true ∧
        j < (Loader.opening c p f t).length+8 := by
  rw [Loader.resting] at get
  rcases lt_or_ge j (Loader.opening c p f t).length with lt|ge
  · rw [List.getElem?_append_left lt] at get
    obtain ⟨tail,eq,peer⟩ := Loader.Progress.front_steps (c:=c) (p:=p) (f:=f) (b:=0) hw
    have seen : (Loader.Progress.front c p f t 0)[j]?=some y := by
      simp only [Loader.Progress.front,Loader.working,List.append_assoc]
      rwa [List.getElem?_append_left lt]
    rw [eq,List.getElem?_append_right lo] at seen
    exact .inl (peer y (List.mem_of_getElem? seen)).1
  rw [List.getElem?_append_right ge] at get
  by_cases after : (Loader.opening c p f t).length+8 ≤ j
  · have late := List.mem_of_getElem? (show
        (Loader.rearm (S.prog.env t) (shared t.2.1.val)
          (Fin.ofNat 32 (f.ℓ.leader t.2.1.val (t.2.2.val/32) full)))[j-(Loader.opening c p f t).length-8]?
        = some y from by
          rw [show j-(Loader.opening c p f t).length=8+(j-(Loader.opening c p f t).length-8)
            by omega] at get
          rw [←List.getElem?_drop] at get
          exact get)
    left
    unfold Loader.rearm at late
    split at late <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at late
    · rcases late with rfl|rfl|rfl
      · exact .meeting
      · exact .arrive
      exact .endStep
    rcases late with rfl|rfl
    · exact .meeting
    exact .endStep
  generalize eq : j-(Loader.opening c p f t).length=m at get
  have lt : m<8 := by omega
  interval_cases m
  · cases get; exact .inl .load
  · cases get; exact .inl .load
  all_goals
    cases get
    refine .inr ⟨_,_,?_,rfl,by omega⟩
    unfold Slot;decide

theorem empty (rnd : σ.Round 1) (ht : t.1.val=1) (hw : t.2.2.val/32=14)
    (high : c.tickets c.batch ≤ t.2.1.val)
    (pend : Pending σ t (Loader.resting c p f t) j)
    (get : (Loader.resting c p f t)[j]?=some (Tile.observe pc (shared t.2.1.val o 8) true))
    (last : j < (Loader.opening c p f t).length+8) (address : Slot o) : False := by
  obtain ⟨G,D,R⟩ := W15.inputs σ.frame (W15.election_stall σ)
  have clear : traffic σ.H t.2.1.val o=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro e mem
    have send := traffic_iff.mp mem
    by_cases q : o=8
    · subst o
      obtain ⟨u,i,z,y,hx,mark,_⟩ := Query.from_sender σ.frame (u:=1) (by decide) send
      have cross := rearmed σ.frame D mark.ht mark.warp (high.trans_eq hx.symm) mark
      apply pend.uncrossed ht mark.ht hx.symm (hw.trans mark.warp.symm) get
        (bounded σ.frame D ht) _ cross
      exact (Soft.meetings_mono _ last.le).trans_eq (ordinal σ.frame D ht)
    unfold Slot at address
    exact no_matrix σ.frame D G R high (by omega) (by omega) (by omega) (by omega) send
  obtain ⟨_,_,_,i,b,wait,_,test⟩ := pend.test get
  obtain ⟨r,fp,rd,ob⟩ := sample wait test
  have ok : Low.slot o := by unfold Low.slot;unfold Slot at address;omega
  have mem : (some 1,Loc.byte "__dynamic_shmem__0" (some (t.2.1.val,none)) o) ∈
      shared t.2.1.val o 8 := List.mem_map.mpr ⟨0,by simp,rfl⟩
  obtain ⟨_,z,fresh,_⟩ := Low.read σ.frame (barriers σ.frame) ok rd (.inl ob) mem (by rwa [In,fp])
  have word : σ.H.X.MbWord (traffic σ.H t.2.1.val o) z (Low.site o).2 :=
    ⟨object σ.frame D G R ok fresh,fun e he => by simp [clear] at he⟩
  apply answered (rnd.blocked _ ht _ wait) test word fresh.fp
  rw [clear,Finset.card_empty]
  rcases address with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem finish (C : Soft.Certified σ.H) (K : Corr.Fix.Certified σ.H)
    (rnd : σ.Round 1) (ht : t.1.val=1) (hw : t.2.2.val/32=14)
    (high : c.tickets c.batch ≤ t.2.1.val) : σ.Finished t := by
  obtain ⟨G,D,R⟩ := W15.inputs σ.frame (W15.election_stall σ)
  have T : Team σ (AtWarp t.2.1.val 14) (Loader.resting c p f) := by
    refine group rnd _ _ ?_
    rintro u ⟨hu,hx,uw⟩
    exact ⟨_,path σ.frame D hu uw (high.trans_eq hx.symm)⟩
  have start := T.start (fun _ l => startup_sub l.2.2)
  refine T.finished ⟨ht,rfl,hw⟩ (start.cross T (fun _ _ => le_rfl) ?_ ?_ ?_)
  · intro u v hu hv _ _
    have l := (W15.Loader.idle σ.frame D hu.1).total
    have r := (W15.Loader.idle σ.frame D hv.1).total
    rw [Nat.zero_add] at l r
    rw [List.take_length,List.take_length,l,r]
  · intro u j y lane lo _ get
    rcases steps lane.2.2 lo get with local_|⟨_,_,_,rfl,_⟩
    · exact local_.pulse
    exact .observe
  intro u j lane lo lt pend
  have get := List.getElem?_eq_getElem lt
  rcases steps lane.2.2 lo get with local_|⟨pc,o,address,eq,last⟩
  · obtain ⟨met,miss,one⟩ := local_.behind T lane (allocated rnd C K lane.1) pend get
    have inc := W15.before_meet get lt
    rw [one] at inc
    exact ⟨met,miss,inc⟩
  rw [eq] at get
  exact (empty rnd lane.1 lane.2.2 (high.trans_eq lane.2.1.symm) pend get last address).elim

end Rest
end Lachesis.FA4SplitContext.Tile.Matrix.Progress
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.Progress.Rest.finish
