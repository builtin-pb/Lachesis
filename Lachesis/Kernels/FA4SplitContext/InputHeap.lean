import Kernels.FA4SplitContext.InputThread
import Kernels.FA4SplitContext.W15Heap
import Kernels.FA4SplitContext.MapProtect
import Proofs.Kit.ByLocation

/-! # A forward thread touching a global slot has a data operation there -/
namespace Lachesis.FA4SplitContext.Tile.Input
open Front Flow Prepare
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {x : Entry Location}
  {pc i j b n o m u : Nat} {l : Location} {v : Val} {fp : List Location}
  {xs ys : List (Entry Location)}
open Corr.Fix (FitsRun Block)
variable (F : Frame H) (D : W15.Domains H) (G : W15.Setup H)
  (R : ∀ t : S.Thread, t.1.val=1 → Corr.Receipt H t)
  (C : Soft.Certified H) (K : Corr.Fix.Certified H)
  (ht : t.1.val=1)

open Exec
variable {r w : H.E} {y : Access Location Empty .thread} {buf : Buffer}
  {e : Ev Location} {k : Nat}

private theorem meeting_location {s z : State} {rr : Record} {o ins}
    (h : Next (S.prog.env t) s rr z) (hm : Warp.MeetR rr l o ins) :
    ∃ μ, l = (S.prog.env t).meet μ s.meets := by
  have val {s z : State} {rr} (h : Valid (S.prog.env t) s rr z) (hm : Warp.MeetR rr l o ins) :
      ∃ μ, l = (S.prog.env t).meet μ s.meets := by
    obtain ⟨_,_,_,step⟩ := Warp.stepFacts h
    exact ⟨_,(step.meet _ _ _ hm).2.2.1⟩
  rcases h with h | h
  · exact val h hm
  cases h with
  | error => obtain ⟨_,hs,he⟩ := hm.mem; simp [StepOut.fail] at hs; subst_vars; simp at he
  | @unset _ _ rr _ _ _ _ _ _ v _ =>
    apply val v
    obtain ⟨k,i,h⟩ := hm
    by_cases lt : k < rr.own.length
    · exact ⟨k,i,by simpa only [StepOut.fail,List.getElem?_append_left lt] using h⟩
    simp only [StepOut.fail,List.getElem?_append_right (Nat.le_of_not_lt lt)] at h
    cases e : k-rr.own.length <;> cases i <;> simp [e] at h

theorem memory (hit : H.X.In r l) (loc : AtByte f.ℓ (c.base buf+j) l) : H.X.IsMemOp r := by
  have ok (e : ∃ op, op ∈ H.X.acc? r) : H.X.IsMemOp r := (Exec.acc_mem e.choose_spec).2
  cases ev : H.X.ev r with
  | init => exact .inr (by rw [Writes,ev]; trivial)
  | unit => exact ok (by simp [acc?,ev])
  | own t q k v =>
    obtain ⟨u,d,rfl,raw⟩ := H.own ev
    obtain ⟨_,_,rfl⟩ := loc
    rw [In,fp_own ev] at hit
    cases v <;> try contradiction
    case acc => exact ok (by simp [acc?,ev])
    case meet =>
      obtain ⟨rr,hr,found⟩ := Option.bind_eq_some_iff.mp raw
      obtain ⟨_,_,_,step,_⟩ := issues_at (H.issued.1 t).choose_spec hr
      obtain ⟨_,rfl⟩ := meeting_location step ⟨k,d,found⟩
      simp [History.meet,Ev.fp,Ids.byte,ids,Launches.host] at hit

include F D ht in
theorem Source.heap (src : Source c p t y)
    (ev : H.X.ev r = .own t (t,i) k (.acc y)) (hit : H.X.In r l)
    (hj : j < c.bytes buf) (loc : AtByte f.ℓ (c.base buf+j) l) :
    buf ∈ [Buffer.cuQ,.cuK,.counts,.maps] ∧
      (buf = .counts → ∃ w, H.X.rf w l r ∧ ¬H.X.IsInit w ∧ H.X.ctaOf w = (0,0)) := by
  cases src with
  | @header x d v kind fit =>
    obtain ⟨u,hu,at_⟩ := W15.word_byte fit ev hit
    rw [Nat.add_assoc] at at_
    have eq := (loc.same H.contract hj (show 4*d+u<c.bytes x by omega) at_).1
    subst x
    refine ⟨by simp at kind ⊢; tauto,?_⟩
    rintro rfl
    change 4*d+4 ≤ 4*c.batch at fit
    exact (W15.count_value F D ht (by omega) ev).2 _ hit
  | mapEdit =>
    rw [In,fp_own ev] at hit
    obtain ⟨u,hu,at_⟩ := MapProtect.atByte H ht (off:=0) (len:=128) le_rfl hit
    rw [Nat.add_assoc] at at_
    have := (map_slot H ht).1
    have room : 128*t.2.1.val+u<c.bytes .maps := by change _ < 128*c.slots; omega
    obtain rfl := (loc.same H.contract hj room at_).1
    simp
  | argument | sharedWord =>
    obtain ⟨_,_,rfl⟩ := loc
    rw [In,fp_own ev] at hit
    obtain ⟨_,mem,eq⟩ := List.mem_map.mp hit
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
    cases eq
  | @control bytes op obj home =>
    obtain ⟨_,hl,rfl⟩ := loc
    obtain ⟨_,_,_,_,rfl⟩ := KLaunch.allocLoc_heap hl
    rw [In,fp_own ev] at hit
    obtain ⟨⟨κ,z⟩,mem,eq⟩ := List.mem_map.mp hit
    cases z <;> first | exact (home _ mem _ _ rfl).elim | cases eq

end Lachesis.FA4SplitContext.Tile.Input
