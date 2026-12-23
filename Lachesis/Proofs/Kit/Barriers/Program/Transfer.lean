import Proofs.Kit.Barriers.Program.Generate
import Proofs.Kit.Flow.Return

/-!
# Literal operands in actual states

Only a register value known by Flow can be retained across a cut.
Dropping an unknown binding makes no initialization claim. The ordinary
symbolic evaluator already proves the arithmetic and unpacking steps.
-/

namespace Lachesis.Flow.Barriers

open Exec.Protocol

section

variable {L : Type} {e : Env Nat L} {ρ : Valuation} {b : Bank} {s s' : State}
  {inp : Inputs} {r : StepOut L} {i : Instr Nat}

theorem resume_holds {h : Head}
    (he : ∀ d v, (d,v) ∈ h.constants → s.regs d = some v) :
    Holds ρ h.resume s := by
  have start : Holds ρ (∅ : Bank) s := by intro d v hd; simp at hd
  unfold Head.resume
  generalize hb : (∅ : Bank) = bank
  rw [hb] at start
  clear hb
  generalize h.constants = cs at *
  induction cs generalizing bank with
  | nil => exact start
  | cons a xs ih =>
    obtain ⟨d,n⟩ := a
    refine ih (bank.insert d (some (.lit n))) ?_ (fun d v h => he d v (List.mem_cons_of_mem _ h))
    intro z v hz
    rw [Std.TreeMap.getElem?_insert] at hz
    split at hz
    · rename_i h
      obtain rfl := Std.compare_eq_iff_eq.mp h
      cases hz
      exact ⟨n,he d n List.mem_cons_self,fits_term.mpr rfl⟩
    exact start hz

theorem checkpoint_holds {p : Program} {pc : Nat} (h : Holds ρ b s)
    (he : ∀ d ∈ (p.sites[pc]?.getD {}).live, s'.regs d = s.regs d) :
    Holds ρ (checkpoint p pc b).resume s' := by
  apply resume_holds
  intro d v hd
  obtain ⟨k,hk,hit⟩ := List.mem_filterMap.mp hd
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at hit
  obtain ⟨_|t,hk',hv⟩ := hit
  · contradiction
  cases t <;> try contradiction
  cases hv
  obtain ⟨n,hn,hv⟩ := h hk'
  rw [fits_term,Term.eval] at hv
  rw [he _ (by simpa using hk),hn,hv]

theorem constant_eq (hw : inp.window = e.window) (h : Holds ρ b s)
    {a : Src Nat} {x : Nat} (hc : constant inp b a = some x) :
    s.val e a = some x := by
  simp only [constant,hw,Option.bind_eq_bind,Option.bind_eq_some_iff] at hc
  obtain ⟨_|t,hr,he⟩ := hc
  · contradiction
  cases t <;> try contradiction
  cases he
  obtain ⟨n,hn,hv⟩ := h.read (e := e) (reduce := id) (fun _ => rfl) hr
  rw [fits_term,Term.eval] at hv
  rw [hn,hv]

theorem constants_eq (hw : inp.window = e.window) (h : Holds ρ b s)
    {srcs : List (Src Nat)} {ns : List Nat} (hns : srcs.mapM (constant inp b) = some ns) :
    srcs.mapM (s.val e) = some ns := by
  induction srcs generalizing ns with
  | nil => exact hns
  | cons a xs ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at hns ⊢
    obtain ⟨n,hn,ns,hns,rfl⟩ := hns
    exact ⟨_,constant_eq hw h hn,_,ih hns,rfl⟩

theorem observe_eq (hw : inp.window = e.window) (h : Holds ρ b s)
    {u : Uses} {xs : List Pulse} (ho : u.observe inp (constant inp b) = some xs) :
    u.observe inp (s.val e) = some xs := by
  unfold Uses.observe at *
  cases hf : u.report with
  | none => rwa [hf] at ho
  | some f =>
    rw [hf] at ho
    obtain ⟨ns,hns,he⟩ := Option.bind_eq_some_iff.mp ho
    refine Option.bind_eq_some_iff.mpr ⟨ns,?_,he⟩
    exact constants_eq hw h hns

/-- External facts about each *executed* instruction used for its
returned value. A shuffle must supply the projected operand at lane 0.
The election uses one winner across the referenced instructions. -/
def Reply (e : Env Nat L) (inp : Inputs) (s : State) (i : Instr Nat) (s' : State) : Prop :=
  match i with
  | .mapa d a (.imm 0) => ∃ x, s.val e a = some x ∧ s'.regs = (s.set d x).regs
  | .elect d q _ => ∃ x, s'.regs = ((s.set d x).set q inp.elected.toNat).regs
  | .shfl .idx d q a (.imm 0) (.imm 31) _ =>
    ∃ x, s.val e a = some x ∧ s'.regs = ((s.set d (bits x 0 32)).set q 1).regs
  | _ => True

theorem erased (ds : List Nat) {d v} (hit : (ds.foldl (fun t x => t.erase x) b)[d]? = some v) :
    d ∉ ds ∧ b[d]? = some v := by
  induction ds generalizing b with
  | nil => exact ⟨by simp,hit⟩
  | cons a ds ih =>
    obtain ⟨hne,he⟩ := ih hit
    simp only [Std.TreeMap.getElem?_erase, Std.compare_eq_iff_eq] at he
    by_cases hd : a = d
    · simp [hd] at he
    exact ⟨by simp [hne,Ne.symm hd],by simpa [hd] using he⟩

theorem revise_holds (hw : inp.window = e.window) (h : Holds ρ b s)
    (ht : Took e s i r s') (hrep : Reply e inp s i s')
    (hn : ∀ d ∉ Instr.dsts i, s'.regs d = s.regs d) :
    Holds ρ (revise inp b s.pc i) s' := by
  unfold revise
  cases hc : silent id inp.window s.pc b i with
  | some z =>
    obtain ⟨q,b'⟩ := z
    rw [hw] at hc
    exact ((silent_ok (e := e) (reduce := id) (fun _ => rfl) h hc).2 _ _ ht).2.2.2
  | none =>
    simp only
    split
    · rename_i d a
      obtain ⟨x,hx,hr⟩ := hrep
      refine (h.set (n := x) ?_ d).change hr
      cases he : constant inp b a with
      | none => exact fits_unknown _ _
      | some n =>
        obtain rfl := Option.some.inj (hx.symm.trans (constant_eq hw h he))
        exact fits_term.mpr rfl
    · rename_i d p m
      obtain ⟨x,hr⟩ := hrep
      exact ((h.set (fits_unknown _ x) d).set (fits_term.mpr rfl) p).change hr
    · rename_i d q a m
      obtain ⟨x,hx,hr⟩ := hrep
      refine ((h.set (n := bits x 0 32) ?_ d).set (fits_term.mpr rfl) q).change hr
      cases he : constant inp b a with
      | none => exact fits_unknown _ _
      | some n =>
        obtain rfl := Option.some.inj (hx.symm.trans (constant_eq hw h he))
        exact fits_term.mpr rfl
    · intro d v hd
      obtain ⟨hm,hv⟩ := erased _ hd
      rw [hn d hm]
      exact h hv

end

/-!
## One selected instruction and each intervening skipped step

The predicate at the pre-state reads the decoded instruction and the
model's register values. No execution fact is inferred from a guessed
direction, winner or shuffle reply.
-/

section

variable {L : Type} [DecidableEq L] {e : Env Nat L} {ρ : Valuation} {b : Bank} {s s' : State}
  {inp : Inputs} {r : StepOut L} {i : Instr Nat} {g : Guard Nat} {p : Program}
  {route : Route} {z : Site} {m : Tick}

def observe (e : Env Nat L) (inp : Inputs) (s : State) : Option (List Pulse) := do
  let (g,i) ← e.code[s.pc]?
  if !(← g.eval e s) then return []
  (← uses i).checked inp (g,i) (s.val e)

/-- Only directions at directed instructions and the replies used by
the register transfer are obligations of the control and meeting proof. -/
def Steered (p : Program) (e : Env Nat L) (inp : Inputs) (route : Route) (s s' : State) : Prop :=
  ∀ {g i z}, e.code[s.pc]? = some (g,i) → p.sites[s.pc]? = some z → z.active →
    (z.directed → ∀ a, route s.pc = some a → g.eval e s = some a) ∧
    (g.eval e s = some true → Reply e inp s i s')

omit [DecidableEq L] in
theorem dest_of_next {u : Uses} {q : Nat} (hu : uses i = some u) (hg : g.eval e s = some true)
    (hn : Warp.nextPc e s g i = some q) : q = dest e.code.length s.pc i := by
  unfold Warp.nextPc at hn
  rw [hg] at hn
  cases i <;> first | exact (Option.some.inj hn).symm | contradiction

theorem execute_ok (hc : p.code = e.code.toArray) (hw : inp.window = e.window)
    (h : Holds ρ b s) (hv : Valid e s r s') (hf : s'.fault = false) (hd : Steered p e inp route s s')
    (hs : p.sites[s.pc]? = some z) (ha : z.active) (he : execute p inp route s.pc b = .ok m) :
    observe e inp s = some m.got ∧ s'.pc = m.next ∧ Holds ρ m.bank s' ∧
      (m.exits → s'.pc = p.code.size) := by
  obtain ⟨hf₀,g,i,hi,hfacts⟩ := Warp.stepFacts hv
  obtain ⟨direction,reply⟩ := hd hi hs ha
  simp only [execute,hc,List.getElem?_toArray,hi,hs,List.size_toArray] at he
  have actual {a} (ht : (if z.directed then route s.pc else branch b g) = some a) :
      g.eval e s = some a := by
    split at ht
    · exact direction (by assumption) a ht
    exact h.branch e ht
  cases ht : (if z.directed then route s.pc else branch b g) with
  | none => simp [ht] at he
  | some take =>
    have hg := actual ht
    rw [ht] at he
    cases take with
    | false =>
      cases he
      obtain ⟨_,rfl⟩ := (skip hi hg hf₀).2 _ _ hv
      exact ⟨by simp [observe,hi,hg],rfl,h.adv,by simp⟩
    | true =>
      cases ho : (uses i).bind (fun u => u.checked inp (g,i) (constant inp b)) with
      | none => simp [ho] at he
      | some xs =>
        rw [ho] at he
        cases he
        obtain ⟨u,hu,hu'⟩ := Option.bind_eq_some_iff.mp ho
        have hpc := dest_of_next hu hg (hfacts.pc hf)
        obtain ⟨args,source⟩ := Option.filter_eq_some_iff.mp hu'
        have ok : u.checked inp (g,i) (s.val e) = some xs :=
          Option.filter_eq_some_iff.mpr ⟨observe_eq hw h args,source⟩
        refine ⟨by simpa [observe,hi,hg,hu] using ok,hpc,
          revise_holds hw h (took hi hg hf₀ hv) (reply hg) (hfacts.regs hf),?_⟩
        intro exit
        rw [hc,List.size_toArray,hpc]
        cases i <;> first | rfl | contradiction

omit [DecidableEq L] in
theorem at_active (hc : p.code = e.code.toArray) (hp : p.checked)
    (hi : e.code[s.pc]? = some (g,i)) (hs : p.sites[s.pc]? = some z) (ha : z.active) :
    z.next = s.pc := by
  have lt := (List.getElem?_eq_some_iff.mp hi).1
  have hx := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hp).2 _ (List.mem_range.mpr (by simpa [hc] using lt : s.pc < p.code.size))
  simpa [Program.localCheck,hc,hi,hs,ha] using hx

omit [DecidableEq L] in
private theorem member {u : Uses} {q : Nat} (hu : uses i = some u) (h : i ≠ .exit)
    (hn : Warp.nextPc e s g i = some q) : q ∈ Warp.succs s.pc g i := by
  cases hg : g.eval e s with
  | none => simp [Warp.nextPc,hg] at hn
  | some a =>
    cases a with
    | false =>
      cases g with
      | none => simp [Guard.eval] at hg
      | some t =>
        have hq : q = s.pc+1 := by
          unfold Warp.nextPc at hn
          rw [hg] at hn
          cases i <;> exact (Option.some.inj hn).symm
        rw [hq]
        cases i <;> simp [Warp.succs]
    | true =>
      rw [dest_of_next hu hg hn]
      cases i <;> first | contradiction | (simp [dest,Warp.succs]; split <;> simp) | (simp [dest,Warp.succs])

theorem inactive (hc : p.code = e.code.toArray) (hp : p.checked) (hv : Valid e s r s')
    (hf : s'.fault = false) (hs : p.sites[s.pc]? = some z) (ha : z.active = false) :
    observe e inp s = some [] ∧
    (∀ d ∈ (p.sites[z.next]?.getD {}).live, s'.regs d = s.regs d) ∧
    s.pc < s'.pc ∧ ∃ v, p.sites[s'.pc]? = some v ∧ v.next = z.next := by
  obtain ⟨_,g,i,hi,hfacts⟩ := Warp.stepFacts hv
  have lt := (List.getElem?_eq_some_iff.mp hi).1
  have hx := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hp).2 _ (List.mem_range.mpr (by simpa [hc] using lt : s.pc < p.code.size))
  simp only [Program.localCheck,hc,List.getElem?_toArray,hi,hs,ha,Bool.false_eq_true,ite_false] at hx
  cases hu : uses i with
  | none => simp [hu] at hx
  | some u =>
    cases ht : p.sites[z.next]? with
    | none => simp [hu,ht] at hx
    | some goal =>
      simp only [hu,ht,Bool.and_eq_true,Option.isNone_iff_eq_none,Bool.not_eq_true',
        List.all_eq_true,Option.any_eq_true,beq_iff_eq] at hx
      obtain ⟨⟨⟨⟨hrep,hn⟩,_⟩,hw⟩,succ⟩ := hx
      have hne : i ≠ .exit := by rintro rfl; contradiction
      have mem := member hu hne (hfacts.pc hf)
      refine ⟨?_,?_,of_decide_eq_true (succ _ mem).1,(succ _ mem).2⟩
      · unfold Valid at hv
        rw [hi] at hv
        rcases post_of_step hv with ⟨hg,_⟩ | ⟨hg,_⟩ <;> simp [observe,hi,hg,hu,Uses.checked,Uses.observe,hrep]
      intro d hd
      apply hfacts.regs hf
      intro hm
      exact Bool.false_ne_true ((hw d hm).symm.trans (Std.HashSet.mem_iff_contains.mp hd))

end

/-!
## A list of operands with record numbers

Trace the register-level query on a real thread tape. The data needed
from the client only apply to the part of the tape in the current
segment. No direction is fixed for a later trip through the same PC.
-/

section

variable {L : Type} {e : Env Nat L} {rs : List (StepOut L)} (x : Tape e rs) (inp : Inputs)

/-- Consecutive records in the tape, and exactly their projected operands. -/
inductive Segment : Nat → Nat → List Pulse → Prop
  | nil (i) : Segment i i []
  | cons {i j xs ys} : i < rs.length → observe e inp (x.st i) = some xs →
      Segment (i+1) j ys → Segment i j (xs ++ ys)

/-- A prediction for a suffix of a stopped run. It can start beyond
the last actual record, for example in the drain of a later tile. -/
def Transcript (x : Tape e rs) (inp : Inputs) (i n : Nat) (ps : List Pulse) :=
  i ≤ n → ∃ ys, Segment x inp i n ys ∧ ys <+: ps ∧ (Exited e (x.st n) → ys = ps)

variable {x inp} {i j k : Nat} {xs ys : List Pulse} {p : Program} {route : Route}
  {last : Bool} {left : Nat}

theorem Segment.le (h : Segment x inp i j xs) : i ≤ j := by
  induction h with
  | nil => exact le_rfl
  | cons _ _ _ ih => omega

theorem Segment.single {xs} (h : i < rs.length) (ho : observe e inp (x.st i) = some xs) :
    Segment x inp i (i+1) xs := by simpa using Segment.cons h ho (.nil _)

theorem Segment.append (h : Segment x inp i j xs) (he : Segment x inp j k ys) :
    Segment x inp i k (xs ++ ys) := by
  induction h with
  | nil => simpa
  | cons hi ho _ ih => rw [List.append_assoc]; exact .cons hi ho (ih he)

theorem Segment.locate {u} (h : Segment x inp i j xs) (hu : u ∈ xs) :
    ∃ n, i ≤ n ∧ n < j ∧ ∃ ps, observe e inp (x.st n) = some ps ∧ u ∈ ps := by
  induction h with
  | nil => contradiction
  | @cons i j xs ys hi ho ht ih =>
    rcases List.mem_append.mp hu with hr | hr
    · exact ⟨i,le_rfl,ht.le,xs,ho,hr⟩
    obtain ⟨n,hn,h⟩ := ih hr
    exact ⟨n,le_trans (Nat.le_succ _) hn,h⟩

def Guides (x : Tape e rs) (inp : Inputs) (p : Program) (route : Route) (last : Bool)
    (left i stop : Nat) : Prop :=
  ∀ {j xs}, Segment x inp i j xs → j < stop → (last ∨ (signals xs).length < left) →
    Steered p e inp route (x.st j) (x.st (j+1))

theorem Guides.tail {stop} (h : Guides x inp p route last left i stop)
    (seg : Segment x inp i k xs) : Guides x inp p route last (left - (signals xs).length) k stop := by
  intro j ys hs lt live
  apply h (seg.append hs) lt
  rcases live with yes | more
  · exact .inl yes
  right
  rw [signals,List.filter_append,List.length_append]
  unfold signals at more
  omega

section
variable [DecidableEq L] {stop : Nat} {z : Site} {ρ : Valuation} {b : Bank} {m : Tick}

omit [DecidableEq L] in
private theorem still_running {s : State} (hc : p.code = e.code.toArray)
    (hp : p.checked) (hs : p.sites[s.pc]? = some z) : ¬Exited e s := by
  have lt := (Array.getElem?_eq_some_iff.mp hs).1
  rw [beq_iff_eq.mp (Bool.and_eq_true_iff.mp hp).1,hc,List.size_toArray] at lt
  exact fun he => (by rw [Exited,List.getElem?_eq_getElem lt] at he; contradiction)

/-- The entire skipped stretch is pulse-free. A cut in the middle
still gives its exact prefix and preserves the destination registers. -/
theorem through {i : Nat} {z : Site} (hc : p.code = e.code.toArray) (hp : p.checked) (hl : x.Live stop) (hi : i ≤ stop)
    (hs : p.sites[(x.st i).pc]? = some z) :
    ∃ j, j ≤ stop ∧ j + (x.st i).pc ≤ i + p.code.size ∧ Segment x inp i j [] ∧ (z.active → j = i) ∧
    (∀ k, i ≤ k → k < j → ∃ u, p.sites[(x.st k).pc]? = some u ∧ u.active = false) ∧
    (∀ d ∈ (p.sites[z.next]?.getD {}).live, (x.st j).regs d = (x.st i).regs d) ∧
    (j = stop ∧ ¬Exited e (x.st stop) ∨ (j < stop ∧ (x.st j).pc = z.next ∧ ∃ u, p.sites[z.next]? = some u ∧ u.active)) := by
  have small := (Array.getElem?_eq_some_iff.mp hs).1
  rw [beq_iff_eq.mp (Bool.and_eq_true_iff.mp hp).1] at small
  rcases hi.eq_or_lt with rfl | lt
  · exact ⟨_,le_rfl,by omega,.nil _,fun _ => rfl,by intros; omega,fun _ _ => rfl,.inl ⟨rfl,still_running hc hp hs⟩⟩
  have hlt := lt_of_lt_of_le lt hl.1
  have hv := x.step (List.getElem?_eq_getElem hlt)
  cases ha : z.active with
  | true =>
    obtain ⟨_,_,_,hpc,_⟩ := Warp.stepFacts hv
    have he := at_active hc hp hpc hs ha
    exact ⟨i,lt.le,by omega,.nil _,fun _ => rfl,by intros; omega,fun _ _ => rfl,.inr ⟨lt,he.symm,z,by rw [he,hs],ha⟩⟩
  | false =>
    obtain ⟨ho,hr,grows,u,hu,he⟩ := inactive (inp := inp) hc hp hv (hl.earlier lt).2 hs ha
    obtain ⟨j,hj,sz,hseg,_,quiet,regs,t⟩ := through hc hp hl (show i+1 ≤ stop from lt) hu
    rw [he] at regs t
    refine ⟨j,hj,by omega,.cons hlt ho hseg,by simp,?_,fun d hd => (regs d hd).trans (hr d hd),t⟩
    intro k lo hi
    rcases lo.eq_or_lt with rfl|less
    · exact ⟨_,hs,ha⟩
    exact quiet k less hi
termination_by stop - i

/-- The first active instruction is fixed before any choice of route.
A nonterminal step always consumes at least one record. -/
theorem focus (hc : p.code = e.code.toArray) (hp : p.checked) (hw : inp.window = e.window)
    (h : Holds ρ b (x.st i)) (hl : x.Live stop) (hi : i ≤ stop)
    (hs : p.sites[(x.st i).pc]? = some z) :
    Segment x inp i stop [] ∧ ¬Exited e (x.st stop) ∨
    ∃ j, i ≤ j ∧ j < stop ∧ Segment x inp i j [] ∧ (x.st j).pc = z.next ∧
      ∀ {route m}, Steered p e inp route (x.st j) (x.st (j+1)) →
        tick p inp route (x.st i).pc b = .ok m →
          Segment x inp i (j+1) m.got ∧ (x.st (j+1)).pc = m.next ∧ Holds ρ m.bank (x.st (j+1)) ∧
          (m.exits → (x.st (j+1)).pc = p.code.size) := by
  obtain ⟨j,_,_,seg,eq,_,regs,t⟩ := through (inp := inp) hc hp hl hi hs
  rcases t with ⟨rfl,openAt⟩ | ⟨lt,pc,u,hu,ha⟩
  · exact .inl ⟨seg,openAt⟩
  refine .inr ⟨j,seg.le,lt,seg,pc,?_⟩
  intro route m dir ht
  have hb : Holds ρ (if z.active then b else (checkpoint p z.next b).resume) (x.st j) := by
    split
    · rw [eq (by assumption)]
      exact h
    exact checkpoint_holds h regs
  have hv := x.step (List.getElem?_eq_getElem (lt_of_lt_of_le lt hl.1))
  simp only [tick,hs] at ht
  rw [← pc] at hu ht hb
  obtain ⟨ho,h'⟩ := execute_ok hc hw hb hv (hl.earlier lt).2 dir hu ha ht
  exact ⟨by simpa using seg.append (Segment.single (lt_of_lt_of_le lt hl.1) ho),h'⟩

theorem tick_ok (hc : p.code = e.code.toArray) (hp : p.checked) (hw : inp.window = e.window)
    (h : Holds ρ b (x.st i)) (hl : x.Live stop) (hi : i ≤ stop)
    (dir : ∀ {j}, Segment x inp i j [] → j < stop → Steered p e inp route (x.st j) (x.st (j+1)))
    (ht : tick p inp route (x.st i).pc b = .ok m) :
    Segment x inp i stop [] ∧ ¬Exited e (x.st stop) ∨
    ∃ k, k ≤ stop ∧ Segment x inp i k m.got ∧ (x.st k).pc = m.next ∧ Holds ρ m.bank (x.st k) ∧
      (m.exits → (x.st k).pc = p.code.size) := by
  cases hs : p.sites[(x.st i).pc]? with
  | none => simp [tick,hs] at ht
  | some z =>
    rcases focus hc hp hw h hl hi hs with stop | ⟨j,_,lt,seg,_,ok⟩
    · exact .inl stop
    exact .inr ⟨j+1,lt,ok (dir seg lt) ht⟩

end

end

end Lachesis.Flow.Barriers
