import Kernels.FA4SplitContext.SoftPulse

/-! # Warp meetings at stage zero and meetings following a tensor issue -/
namespace Lachesis.FA4SplitContext.Soft
open Front Flow Prepare
open Dispatch (Location Record)
variable {e : Env Reg Location} {m j k pc n : Nat} {s : State} {u : Told}
  {x : Entry Location} {r : Record} {b : Access Location Empty .thread}

structure Joint (e : Env Reg Location) (x : Entry Location) (m : Nat) (r : Record) : Prop where
  post : (∃ j, Sent e m r j) ∨ Ev.fail ∈ r.own.flatten
  delay : ∀ ⦃k st⦄, r.own[k]?=some st → ∀ b, Ev.acc b ∈ st →
    b.op.blocks → Delay e m r x k b

theorem Pulse.one (unit : x.meets=1)
    (posted : ∀ ⦃m r⦄, x.shape m r → Joint e x m r) : Pulse e x :=
  ⟨unit.le,fun _ _ h _ => (posted h).post,fun _ _ h => (posted h).delay⟩

theorem Joint.refused {a : Nat} : Joint e x m
    (StepOut.fail ⟨[[meetEv e s full a u.ins]],[]⟩) := by
  refine ⟨.inr (by simp [StepOut.fail]),?_⟩
  intro k st hs b hb
  have lt : k<2 := (List.getElem?_eq_some_iff.mp hs).1
  interval_cases k <;> cases hs <;> cases List.mem_singleton.mp hb

theorem Joint.sync {a : Nat} {ord : Bool} {tail : List (List (Ev Location))}
    (inc : x.meets=1) (ht : ∀ ⦃k st⦄, tail[k]?=some st → ∀ b, Ev.acc b ∈ st →
      b.op.blocks → Delay e s.meets ⟨syncEvs e s full a ord u ++ tail,[]⟩ x (k+2) b) :
    Joint e x s.meets ⟨syncEvs e s full a ord u ++ tail,[]⟩ := by
  refine ⟨.inl ⟨0,_,_,rfl⟩,?_⟩
  rintro (_|_|k) st hs b hb block
  · cases hs
    rcases List.mem_cons.mp hb with bad|mem
    · cases bad
    cases List.mem_singleton.mp mem
    cases block
  · cases hs
    cases List.mem_singleton.mp hb
    exact .peer (j:=0) ⟨_,_,rfl⟩ inc
  exact ht (k:=k) hs _ hb block

theorem Joint.posted {a : Nat} {ord : Bool} (inc : x.meets=1) :
    Joint e x s.meets ⟨syncEvs e s full a ord u,[]⟩ :=
  Joint.sync (tail:=[]) inc (by simp)

theorem Joint.operands {a : Nat} {kind ops} (inc : x.meets=1)
    (h : r = ⟨[.issue kind] :: syncEvs e s full a false u,[ops]⟩ ∨
      (r = ⟨[[.issue kind],[meetEv e s full a u.ins],[.fail]],[ops]⟩ ∧
       (MeetOk s u.ins && ArgOk a u.ins) = false)) :
    Joint e x s.meets r := by
  rcases h with rfl|⟨rfl,_⟩
  · refine ⟨.inl ⟨1,_,_,rfl⟩,?_⟩
    intro k st hs b hb block
    have lt : k<3 := (List.getElem?_eq_some_iff.mp hs).1
    interval_cases k <;> cases hs
    · cases List.mem_singleton.mp hb
    · rcases List.mem_cons.mp hb with bad|mem
      · cases bad
      cases List.mem_singleton.mp mem
      cases block
    cases List.mem_singleton.mp hb
    exact .peer (j:=1) ⟨_,_,rfl⟩ inc
  refine ⟨.inr (by simp),?_⟩
  intro k st hs b hb
  have lt : k<3 := (List.getElem?_eq_some_iff.mp hs).1
  interval_cases k <;> cases hs <;> cases List.mem_singleton.mp hb

end Lachesis.FA4SplitContext.Soft
