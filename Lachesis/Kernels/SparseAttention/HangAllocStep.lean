import Kernels.SparseAttention.HangUncharged
import Kernels.SparseAttention.HangAllocCalls

/-! # Which allocator record a lane can have issued

Read the offered argument before recovering the instruction's shape.
This also applies to a record whose checks have not yet succeeded. -/

namespace Lachesis.SparseAttention.Progress
open Front Warp Flow Shield

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t : Thread k}
  {s z : State} {r : Rec} {m p i : Nat}

private def site (p : Nat) := Nat.beq p 118 || Nat.beq p 124 || Nat.beq p 2150
private noncomputable def chunk (a : Nat) : Bool :=
  (List.range 1000).all fun i =>
    !Nat.blt (a+i) 3212 || !takes (line (a+i)).2 || site (a+i)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

private theorem words0 : chunk 0 = true := by decide +kernel
private theorem words1 : chunk 1000 = true := by decide +kernel
private theorem words2 : chunk 2000 = true := by decide +kernel
private theorem words3 : chunk 3000 = true := by decide +kernel

private theorem special (hp : p < 3212) (yes : takes (line p).2 = true) :
    p = 118 ∨ p = 124 ∨ p = 2150 := by
  have key (a : Nat) (h : chunk a = true) (lo : a ≤ p) (hi : p < a+1000) : site p = true := by
    have he := List.all_eq_true.mp h (p-a) (List.mem_range.mpr (by omega))
    rw [Nat.add_sub_of_le lo,yes,Nat.blt_eq.mpr hp] at he
    exact he
  have hit : site p = true := by
    rcases show p < 1000 ∨ (1000 ≤ p ∧ p < 2000) ∨ (2000 ≤ p ∧ p < 3000) ∨
        3000 ≤ p by omega with h | h | h | h

    exacts [key _ words0 (by omega) h,key _ words1 h.1 h.2,key _ words2 h.1 h.2,
      key _ words3 h (by omega)]
  simpa [site,nbeq,or_assoc] using hit

def Actual (s : State) (r : Rec) (op : Instr Reg) : Prop :=
  ∃ (s' z : State) (y : Rec), s'.pc = s.pc ∧ s'.meets = s.meets ∧ Valid (env k d t) s' y z ∧
    (env k d t).code[s'.pc]? = some (none,op) ∧ (r = y ∨ r = y.fail)

def Contact (r : Rec) : Prop :=
  ¬ Uncharged r ∨ ∃ st ∈ r.own, ∃ a, Ev.acc a ∈ st ∧ ∃ c i j, Loc.cell c i j ∈ a.fp

private theorem actual (h : Setup k d) (step : Next (env k d t) s r z)
    (touch : Contact r) (tr : takes (line s.pc).2 = true) :
    (s.pc = 118 ∨ s.pc = 124 ∨ s.pc = 2150) ∧ Actual (k := k) (d := d) (t := t) s r (line s.pc).2 := by
  have lo := (next_goes h step).1
  have site := special lo tr
  have code := h.code t (i := s.pc) (Nat.blt_eq.mpr lo)
  have eq : line s.pc = (none,(line s.pc).2) := by
    rcases site with a|a|a <;> rw [a] <;> rfl
  rw [eq] at code
  refine ⟨site,?_⟩
  rcases step with hv|hf
  · exact ⟨_,_,_,rfl,rfl,hv,code,.inl rfl⟩
  cases hf with
  | error =>
    rcases touch with h|h
    · exact (h Uncharged.nil.fail).elim
    · simp [StepOut.fail] at h
  | @unset _ _ _ _ regs _ _ _ _ hv _ =>
    exact ⟨{s with regs := regs},_,_,rfl,rfl,hv,code,.inr rfl⟩

theorem Actual.meeting {op : Instr Reg} (h : Actual (k := k) (d := d) (t := t) s r op)
    (mask : op.mask = some (.imm full)) :
    ∃ a ins, MeetR r (.meet t.1 (wp t) full s.meets) ⟨s.pc,a⟩ ins ∧
      ∃ (s' z : State) (y : Rec) (u : Told) (v : Pick), s'.pc = s.pc ∧ s'.meets = s.meets ∧
        Instr.step (env k d t) s' u v op = some (y,z) ∧
        (checkedI op = true → argOf (env k d t) s' op = some a) ∧ (r = y ∨ r = y.fail) := by
  obtain ⟨state,z,y,hp,hm,hv,hc,hr⟩ := h
  obtain ⟨g,i,hg,facts⟩ := stepFacts hv
  obtain ⟨eg,ei⟩ := Prod.mk.inj (Option.some.inj (hc.symm.trans hg))
  subst g i
  obtain ⟨o,ins,hx⟩ := facts.fires rfl (by rw [mask]; rfl)
  have hs := (facts.meet _ _ _ hx).2.2.2
  have site := hs.1.trans hp
  have place : op.maskAt (env k d t) state = full := by rw [Instr.maskAt,mask]; rfl
  have he : (env k d t).meet (op.maskAt (env k d t) state) state.meets =
      .meet t.1 (wp t) full s.meets := by rw [place,hm]; rfl
  rw [he] at hx
  unfold Valid at hv
  rw [hc] at hv
  rcases post_of_step hv with ⟨_,u,v,step⟩|⟨bad,_,_⟩

  · refine ⟨o.arg,ins,?_,state,z,y,u,v,hp,hm,step,hs.2.1,hr⟩
    rw [← site]
    rcases hr with rfl|rfl
    · exact hx
    obtain ⟨l,j,hj⟩ := hx
    exact ⟨l,j,fail_at.mpr (.inl hj)⟩
  · cases bad

theorem alloc_step (hr : (H.runs t)[i]? = some r) (touch : Contact r)
    (tr : takes (line (H.st t i).pc).2 = true) :
    let s := H.st t i
    (s.pc = 118 ∨ s.pc = 124 ∨ s.pc = 2150) ∧
      Actual (k := k) (d := d) (t := t) s r (line s.pc).2 :=
  actual H.setup ((H.st_tape t).next hr) touch tr

end Lachesis.SparseAttention.Progress
#print axioms Lachesis.SparseAttention.Progress.alloc_step
