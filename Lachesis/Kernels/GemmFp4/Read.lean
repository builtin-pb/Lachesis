import Kernels.GemmFp4.ByRoles
import Kernels.GemmFp4.Numbered
import Kernels.GemmFp4.Host
import Kernels.GemmFp4.Numbered.L0
import Kernels.GemmFp4.Numbered.L1
import Kernels.GemmFp4.Numbered.M0
import Kernels.GemmFp4.Numbered.M1
import Kernels.GemmFp4.Numbered.E0
import Kernels.GemmFp4.Numbered.E1
import Kernels.GemmFp4.Numbered.O0
import Kernels.GemmFp4.Numbered.O1

/-! # Reading a thread's tape

A slot of a tape is named by its place (`Spot`): the turn, the step and the line. Its call is the table's (`call`) at that
place, whatever the state it is made in (`tape_call`). `tape_slot` says which leg a slot is of, for every fact shown leg by leg. -/
namespace Lachesis.GemmFp4
open Front Static
open Flow (Term Valuation State)

/-- What each kind of thread's words compute, for all eight kinds. -/
theorem numbered {r : Role} (ok : r.Ok) : Numbered (forms r.rank r.w) r.rank r.w := by
  refine Role.Ok.each (P := fun r => Numbered (forms r.rank r.w) r.rank r.w) ?_ ok
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  exact ⟨⟨fun _ => numbered00,fun _ => numbered01,fun _ => numbered04,fun _ => numbered05⟩,fun _ => numbered10,fun _ => numbered11,fun _ => numbered14,fun _ => numbered15⟩

variable {ℓ : KLaunch} {t : Thread ℓ} {win : Bool}

def _root_.Lachesis.Static.Slot.call (c : Slot) (s : State) : Option (Instr Nat) := c.op.bind (made · c.ρ s)

/-- The step at which a place's numbers are taken. -/
def stepAt (r : Role) (ℓ : KLaunch) (p : Spot) : Nat := if p.sub = 2 then r.bodies ℓ else p.k

/-- The call at a place of thread `t`'s tape. -/
def callAt (t : Thread ℓ) (p : Spot) (x : Nat → Nat) : Instr Nat :=
  call ℓ (rank t) t.2.val (pair t) p.i (stepAt (role t true) ℓ p) x p.pc

/-- A fact of every line of the table, line by line. -/
macro "by_lines" t:tacticSeq : tactic => `(tactic| (
  unfold call
  split_ifs <;> first | unfold loader | unfold multiplier | unfold epilogue | unfold prologue
  all_goals split <;> ($t)))

/-- **Where each leg of a role stands on its tape**: the place of a line of the leg, in its turn and step. -/
inductive Stands (ℓ : KLaunch) (r : Role) (z : Nat) : Leg → (Nat → Spot) → Prop
  | head : Stands ℓ r z r.legs.head (⟨0,0,0,0,·⟩)
  | before {i : Nat} (hi : i < turns ℓ z) : Stands ℓ r z r.legs.before (⟨1,i,0,0,·⟩)
  | early {i k : Nat} (hi : i < turns ℓ z) (hk : k < r.bodies ℓ) : Stands ℓ r z r.legs.early (⟨1,i,1,k,·⟩)
  | more {i k : Nat} (hi : i < turns ℓ z) (hk : k < r.bodies ℓ) : Stands ℓ r z r.legs.more (⟨1,i,1,k,·⟩)
  | final {i k : Nat} (hi : i < turns ℓ z) (hk : k < r.bodies ℓ) : Stands ℓ r z r.legs.final (⟨1,i,1,k,·⟩)
  | after {i : Nat} (hi : i+1 < turns ℓ z) : Stands ℓ r z r.legs.after (⟨1,i,2,0,·⟩)
  | last {i : Nat} (hi : i < turns ℓ z) (no : ¬i+1 < turns ℓ z) : Stands ℓ r z r.legs.last (⟨1,i,2,0,·⟩)
  | tail : Stands ℓ r z r.legs.tail (⟨2,turns ℓ z,0,0,·⟩)

/-- A leg stands in one turn and one step. -/
theorem Stands.one {r : Role} {z : Nat} {l : Leg} {place : Nat → Spot} (S : Stands ℓ r z l place) (p : Nat) : (place p).pc = p ∧
    (place p).i = (place 0).i ∧ stepAt r ℓ (place p) = stepAt r ℓ (place 0) ∧ (place 0).i ≤ turns ℓ z ∧ stepAt r ℓ (place 0) ≤ r.bodies ℓ ∧ l ∈ r.legs.logs := by
  cases S <;> refine ⟨rfl,rfl,rfl,?_,?_,by simp [Legs.logs]⟩ <;> simp [stepAt] <;> omega

/-- **A slot is an entry of a leg**, at the leg's place and its turn's and step's numbers. -/
theorem tape_slot {c : Slot} (hc : c ∈ tape t win) : ∃ l place, Stands ℓ (role t win) (pair t) l place ∧ ∃ a ∈ l.log, ∃ last more early,
    c = a.slot place ((role t win).config last more early) (rho ℓ (rank t) (kind t) t.2.val (pair t) (place 0).i (stepAt (role t win) ℓ (place 0))) := by
  have one {l : Leg} {place : Nat → Spot} {last more early : Bool} (S : Stands ℓ (role t win) (pair t) l place)
      (hc : c ∈ l.slots place ((role t win).config last more early) (rho ℓ (rank t) (kind t) t.2.val (pair t) (place 0).i (stepAt (role t win) ℓ (place 0)))) :
      ∃ l place, Stands ℓ (role t win) (pair t) l place ∧ ∃ a ∈ l.log, ∃ last more early,
        c = a.slot place ((role t win).config last more early) (rho ℓ (rank t) (kind t) t.2.val (pair t) (place 0).i (stepAt (role t win) ℓ (place 0))) := by
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hc
    exact ⟨l,place,S,a,ha,_,_,_,rfl⟩
  rcases Nest.mem_tape.mp hc with hc | ⟨i,hi,hc⟩ | hc
  · exact one .head hc
  · rcases Nest.mem_turn.mp hc with hc | ⟨k,hk,hc⟩ | hc
    · exact one (.before hi) hc
    · simp only [Role.nest] at hc
      split at hc
      · exact one (.early hi hk) hc
      split at hc
      · exact one (.more hi hk) hc
      · exact one (.final hi hk) hc
    · simp only [Role.nest] at hc
      split at hc
      · exact one (.after ‹_›) hc
      · exact one (.last hi ‹_›) hc
  · exact one .tail hc

/-- A leg's calls, in the last turn (`last`) or another. -/
def _root_.Lachesis.Static.Leg.sits (last : Bool) (l : Leg) : Bool := l.log.all fun a => a.op.all fun j => closes last (a.pc,j)

def Legs.sits (g : Legs) : Bool :=
  g.after.sits false && g.last.sits true && [g.head,g.before,g.more,g.early,g.final,g.tail].all fun l => l.sits false && l.sits true

set_option maxRecDepth 100000 in
theorem Role.Ok.sits {r : Role} (ok : r.Ok) : r.legs.sits = true := by
  by_roles ok

theorem tile_small (h : Contract ℓ text.program) (ha : ℓ.Admits text.program) (t : Thread ℓ) {i : Nat} (hi : i ≤ turns ℓ (pair t)) : tileOf ℓ (pair t) i < 2^25 := by
  have few := h.small.2.2
  have cr := Contract.crowd_small ha
  have hz := h.pair_lt t
  rcases Nat.eq_zero_or_pos i with rfl | pos
  · simp only [tileOf]; omega
  have := (Role.turn_iff (i := i-1) hz).mp (by omega)
  have eq : tileOf ℓ (pair t) i = tileOf ℓ (pair t) (i-1) + crowd ℓ := by
    simp only [tileOf]
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' pos
    rw [Nat.add_sub_cancel,Nat.add_mul]; omega
  omega

/-- **Every call of a tape is the table's at its place.** -/
theorem tape_call (h : Contract ℓ text.program) (adm : ℓ.Admits text.program) {c : Slot} (hc : c ∈ tape t win) :
    c.op = none ∨ ∀ s, c.call s = some (callAt t c.spot (data s)) := by
  obtain ⟨l,place,S,a,ha,_,_,_,rfl⟩ := tape_slot hc
  obtain ⟨pc,turn,step,hi,hk,mem⟩ := S.one a.pc
  have ok := Contract.kind_role t win
  have sits := ok.sits
  simp only [Legs.sits,Bool.and_eq_true,List.all_cons,List.all_nil] at sits
  -- the last turn's shuffles say that no other follows
  have ends (b : Bool) (e : b = decide (count ℓ ≤ tileOf ℓ (pair t) ((place 0).i+1))) : l.sits b = true := by
    have T (i : Nat) := Role.turn_iff (ℓ := ℓ) (z := pair t) (i := i) (h.pair_lt t)
    cases S with
    | after next => rw [e,decide_eq_false (by have := (T _).mp next; dsimp only; omega)]; exact sits.1.1
    | last _ no => rw [e,decide_eq_true (by have := (T _).not.mp no; dsimp only; omega)]; exact sits.1.2
    | _ => clear e; cases b <;> simp [sits]
  cases hop : a.op with
  | none => exact .inl hop
  | some j =>
  right; intro s
  have formed := List.all_eq_true.mp ok.formed (a.pc,j) (List.mem_flatMap.mpr ⟨l,mem,List.mem_filterMap.mpr ⟨a,ha,by simp [hop]⟩⟩)
  have sit := List.all_eq_true.mp (ends _ rfl) a ha
  simp only [hop,Option.all_some] at sit
  have := numbered ok (win := win) (s := s) (a.pc,j) (List.contains_iff_mem.mp formed) ⟨h.ranges adm t win,tile_small h adm t hi,rfl,sit,hk⟩
  simp only [Slot.call,Entry.slot,hop]
  refine this.trans ?_
  rw [callAt,pc,turn,show stepAt (role t true) ℓ (place a.pc) = _ from step]; rfl

end Lachesis.GemmFp4
#print axioms Lachesis.GemmFp4.tape_call
