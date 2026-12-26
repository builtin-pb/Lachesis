import Kernels.Cast.Pipeline.Step
import Proofs.Kit.Flow.Simulation
import Kernels.Cast.Pipeline.Rewrite
import Proofs.Kit.Warp.LaneStep

/-! # The script of a loop-free thread

Every branch goes forward, so a thread runs a line at most once and its records are in the order of their lines. One
symbolic walk of the code lists the lines it runs, each with its act: the thread's script. A run, stopped anywhere, is
a beginning of the script. -/

namespace Lachesis.Pipeline
open Flow Warp

/-- One entry for each line the thread runs, the silent ones among them. -/
abbrev Script (X : Type) := List (Nat × Act X)

/-- The path from line `p` with registers `b` to line `stop`, or past the exit, and the registers there. -/
def walk (reduce : Term → Term) (code : Array Line) (stop : Nat) : Nat → Nat → Regs → Option (Script Term × Regs)
  | 0, _, _ => none
  | fuel+1, p, b => do
    if p = stop then return ([],b)
    let (g,i) ← code[p]?
    if !(← testGuard b g) then
      let (w,b') ← walk reduce code stop fuel (p+1) b
      return ((p,.quiet) :: w,b')
    let (a,vs) ← emit reduce p b i
    let (w,b') ← walk reduce code stop fuel (next code.size p i) (leave b vs)
    return ((p,a) :: w,b')

/-- A line and what is known there of the registers used past it. -/
structure Cut where
  line : Nat
  regs : List (Nat × Value)

/-- The registers known at a cut, in the terms `reduce` prefers. -/
def Cut.bank (reduce : Term → Term) (c : Cut) : Regs := leave ∅ (c.regs.map fun l => (l.1,l.2.map reduce))

/-- The lines that do something. -/
def loud (w : Script Term) : Script Term := w.filter fun l => l.2 != .quiet

/-- What a thread does up to a cut, and the equations among terms its check uses. -/
structure Leg where
  rules : Rules
  acts : Script Term
  cut : Cut

/-- From a cut to the leg's, the thread does its acts. -/
def Leg.ok (l : Leg) (code : List Line) (c : Cut) : Bool :=
  (walk (simplify l.rules) code.toArray l.cut.line (l.cut.line + 1 - c.line) c.line (c.bank (simplify l.rules))).any fun z =>
    loud z.1 == l.acts && l.cut.regs.all fun r => z.2[r.1]? == some r.2

/-- No line branches back or at a computed target. -/
def forward (code : List Line) : Bool := code.zipIdx.all fun l => match l.1.2 with
  | .bra t => decide (l.2 < t)
  | .brx .. => false
  | _ => true

variable {L : Type} [DecidableEq L] {e : Env Nat L} {rs : List (StepOut L)} {ρ : Valuation}
  {reduce : Term → Term} {r : StepOut L} {s s' : State} {i j p : Nat}

theorem forward_lt (fw : forward e.code) (hv : Valid e s r s') (hf : r.fails = false) : s.pc < s'.pc := by
  obtain ⟨g,i,site,facts⟩ := stepFacts hv
  have hp := facts.pc hf
  have line := List.all_eq_true.mp fw _ (List.mk_mem_zipIdx_iff_getElem?.2 site)
  have lt := (List.getElem?_eq_some_iff.mp site).1
  unfold nextPc at hp
  split at hp
  · cases hp; exact of_decide_eq_true line
  · contradiction
  · rw [← Option.some.inj hp]; exact lt
  · contradiction
  · rw [← Option.some.inj hp]; exact Nat.lt_succ_self _
  · contradiction

omit [DecidableEq L] in
theorem _root_.Lachesis.Flow.Tape.Live.last {x : Tape e rs} (h : x.Live (i+1)) {r : StepOut L} (hr : rs[i]? = some r) :
    r.fails = false :=
  h.2 r (List.mem_of_getElem? (by simpa using (List.getElem?_take_of_lt (Nat.lt_succ_self i) (l := rs)).trans hr : (rs.take (i+1))[i]? = some r))

omit [DecidableEq L] in
theorem _root_.Lachesis.Flow.Tape.Live.succ {x : Tape e rs} (h : x.Live i) {r : StepOut L} (hr : rs[i]? = some r)
    (hf : r.fails = false) : x.Live (i+1) := by
  obtain ⟨lt,rfl⟩ := List.getElem?_eq_some_iff.mp hr
  refine ⟨lt,?_⟩
  rw [List.take_succ_eq_append_getElem lt]
  exact fun a ha => (List.mem_append.mp ha).elim (h.2 a) fun e => (List.mem_singleton.mp e).symm ▸ hf

namespace Script
variable (x : Tape e rs)

theorem ordered (fw : forward e.code) (lt : i < j) (live : x.Live j) : (x.st i).pc < (x.st j).pc := by
  induction j, lt using Nat.le_induction with
  | base =>
    exact forward_lt fw (x.step (List.getElem?_eq_getElem live.1)) (live.last (List.getElem?_eq_getElem live.1))
  | succ j le ih =>
    exact (ih (live.earlier (Nat.le_succ j))).trans (forward_lt fw (x.step (List.getElem?_eq_getElem live.1)) (live.last (List.getElem?_eq_getElem live.1)))

theorem line_inj (fw : forward e.code) (hi : x.Live i) (hj : x.Live j)
    (eq : (x.st i).pc = (x.st j).pc) : i = j := by
  rcases Nat.lt_trichotomy i j with h|h|h
  · exact absurd eq (ordered x fw h hj).ne
  · exact h
  · exact absurd eq (ordered x fw h hi).ne'

/-- `ρ` names each line's result in the run. -/
def Named (ρ : Valuation) : Prop := ∀ ⦃i g z d v⦄, i < rs.length → x.Live i → e.code[(x.st i).pc]? = some (g,z) →
  reply z = some d → (x.st (i+1)).regs d = some v → ρ (x.st i).pc = v

open Classical in
/-- The names of the results of lines before `size`; `ρ₀` names the rest, and the results of lines not run. -/
noncomputable def names (size : Nat) (ρ₀ : Valuation) : Valuation := fun p =>
  if p < size then
    if h : ∃ i, i < rs.length ∧ x.Live i ∧ (x.st i).pc = p then
      ((e.code[p]?.bind (reply ·.2)).bind (x.st (h.choose+1)).regs).getD 0 else ρ₀ p
  else ρ₀ p

theorem named (fw : forward e.code) {size : Nat} (le : e.code.length ≤ size) (ρ₀ : Valuation) :
    Named x (names x size ρ₀) := by
  intro i g z d v lt live site dest val
  have small := (List.getElem?_eq_some_iff.mp site).1
  have h : ∃ j, j < rs.length ∧ x.Live j ∧ (x.st j).pc = (x.st i).pc := ⟨i,lt,live,rfl⟩
  have same := line_inj x fw h.choose_spec.2.1 live h.choose_spec.2.2
  rw [names,ite_eq_left (by omega),dite_eq_left h,same,site]
  simp [dest,val]

omit [DecidableEq L] in
/-- A name is what the launch gives, or its line has run. -/
theorem names_cases (size : Nat) (ρ₀ : Valuation) (p : Nat) : names x size ρ₀ p = ρ₀ p ∨
    ∃ i, i < rs.length ∧ x.Live i ∧ (x.st i).pc = p := by
  unfold names
  split
  · split
    · rename_i h; exact .inr h
    · exact .inl rfl
  · exact .inl rfl

/-- What entry `(p,a)` of the script says of position `i`. -/
structure At (ρ : Valuation) (i p : Nat) (a : Act Term) : Prop where
  pc : (x.st i).pc = p
  can : (a.map (Term.eval ρ)).Legal e → ∃ r z, Valid e (x.st i) r z
  record : ∀ ⦃r⦄, rs[i]? = some r → r.fails = false → (a.map (Term.eval ρ)).Record e (x.st i) (ρ p) r
  clock : i < rs.length → (x.st (i+1)).meets = (x.st i).meets + a.meets.toNat

/-- From position `i` the run does `w`, one entry a position, and then `Q` holds of its position. -/
def Does (ρ : Valuation) (i : Nat) (w : Script Term) (Q : Nat → Prop) : Prop :=
  (∀ j q a, w[j]? = some (q,a) → x.Live (i+j) → At x ρ (i+j) q a) ∧ (x.Live (i+w.length) → Q (i+w.length))

/-- At a cut, unless the run has stopped before it. -/
def Meets (ρ : Valuation) (c : Cut) (i : Nat) : Prop := (x.st i).pc = c.line ∧ Models ρ (c.bank id) (x.st i)

variable {x}

omit [DecidableEq L] in
theorem Does.append {w v : Script Term} {Q R : Nat → Prop} (h : Does x ρ i w Q)
    (k : x.Live (i+w.length) → Does x ρ (i+w.length) v R) : Does x ρ i (w ++ v) R := by
  constructor
  · intro j q a hit live
    rcases Nat.lt_or_ge j w.length with lt|ge
    · exact h.1 j q a (by rwa [List.getElem?_append_left lt] at hit) live
    rw [List.getElem?_append_right ge] at hit
    have := (k (live.earlier (Nat.add_le_add_left ge i))).1 _ q a hit (by rwa [show i+w.length+(j-w.length) = i+j by omega])
    rwa [show i+w.length+(j-w.length) = i+j by omega] at this
  · intro live
    rw [List.length_append] at live ⊢
    have := (k (live.earlier (show i+w.length ≤ i+(w.length+v.length) by omega))).2 (by rwa [Nat.add_assoc])
    rwa [Nat.add_assoc] at this

theorem leave_mem {vs : List (Nat × Value)} {b : Regs} {d : Nat} {v : Value} (h : (leave b vs)[d]? = some v) :
    (d,v) ∈ vs ∨ b[d]? = some v := by
  induction vs generalizing b with
  | nil => exact .inr h
  | cons z vs ih =>
    rcases ih h with hit|hit
    · exact .inl (.tail _ hit)
    simp only [Std.TreeMap.getElem?_insert,Std.compare_eq_iff_eq] at hit
    split at hit
    · rename_i eq; cases hit; exact .inl (by rw [← eq]; exact .head _)
    · exact .inr hit

/-- **A run follows the walk**: position `i` is at its `i`th entry. -/
theorem walk_does (hw : e.window = 0) (hs : Sound ρ reduce) (hn : Named x ρ) {fuel stop : Nat} {b b' : Regs}
    {w : Script Term} (h : walk reduce e.code.toArray stop fuel p b = some (w,b'))
    (hb : x.Live i → (x.st i).pc = p ∧ Models ρ b (x.st i)) :
    Does x ρ i w fun k => (x.st k).pc = stop ∧ Models ρ b' (x.st k) := by
  induction fuel generalizing p b i w with
  | zero => contradiction
  | succ fuel ih =>
    simp only [walk,List.getElem?_toArray,List.size_toArray,Option.bind_eq_bind,Option.pure_def] at h
    split at h
    · rename_i eq
      cases h
      exact ⟨fun j q a hit => by simp at hit,fun live => eq ▸ hb live⟩
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨⟨g,z⟩,site,run,hg,h⟩ := h
    -- the first entry, then the rest
    have rest {a : Act Term} {w : Script Term} {n : Nat} {c : Regs} (first : x.Live i → At x ρ i p a)
        (go : x.Live (i+1) → (x.st (i+1)).pc = n ∧ Models ρ c (x.st (i+1)))
        (hw' : walk reduce e.code.toArray stop fuel n c = some (w,b')) :
        Does x ρ i ((p,a) :: w) fun k => (x.st k).pc = stop ∧ Models ρ b' (x.st k) := by
      have tail := ih hw' go
      constructor
      · rintro (_|j) q a' hit live
        · cases hit; exact first live
        · have := tail.1 j q a' hit (by rwa [show i+1+j = i+(j+1) by omega])
          rwa [show i+1+j = i+(j+1) by omega] at this
      · intro live
        have := tail.2 (by rwa [show i+1+w.length = i+(w.length+1) by omega])
        rwa [show i+1+w.length = i+(w.length+1) by omega] at this
    cases run with
    | false =>
      simp only [Bool.not_false,ite_true,Option.bind_eq_some_iff,Option.some.injEq,Prod.mk.injEq] at h
      obtain ⟨⟨v,b₁⟩,h,rfl,rfl⟩ := h
      refine rest (fun live => ?_) (fun live => ?_) h
      · obtain ⟨pc,hold⟩ := hb live
        obtain ⟨can,after⟩ := skip (pc ▸ site) (hold.testGuard e hg)
        refine ⟨pc,fun _ => ⟨_,_,can⟩,fun r hr _ => (after _ _ (x.step hr)).1,fun lt => ?_⟩
        rw [(after _ _ (x.step (List.getElem?_eq_getElem lt))).2]; rfl
      · have here := live.earlier (Nat.le_succ i)
        obtain ⟨pc,hold⟩ := hb here
        obtain ⟨-,after⟩ := skip (pc ▸ site) (hold.testGuard e hg)
        rw [(after _ _ (x.step (List.getElem?_eq_getElem live.1))).2]
        exact ⟨congrArg Nat.succ pc,hold.adv⟩
    | true =>
      simp only [Bool.not_true,Bool.false_eq_true,ite_false,Option.bind_eq_some_iff,Option.some.injEq,Prod.mk.injEq] at h
      obtain ⟨⟨a,vs⟩,he,⟨v,b₁⟩,h,rfl,rfl⟩ := h
      have step (here : x.Live i) {r} (hr : rs[i]? = some r) (hf : r.fails = false) := by
        obtain ⟨pc,hold⟩ := hb here
        exact emit_took hw hs hold he (took (pc ▸ site) (hold.testGuard e hg) (x.step hr)) hf fun d v dest val => by
          rw [← pc]; exact hn (List.getElem?_eq_some_iff.mp hr).1 here (pc ▸ site) dest val
      refine rest (fun live => ?_) (fun live => ?_) h
      · obtain ⟨pc,hold⟩ := hb live
        have code := pc ▸ site
        have on := hold.testGuard e hg
        refine ⟨pc,fun ok => (emit_can hw hs hold he ok).valid code on,fun r hr hf => (step live hr hf).1,
          fun lt => ?_⟩
        obtain ⟨g',z',site',facts⟩ := stepFacts (x.step (List.getElem?_eq_getElem lt))
        cases code.symm.trans site'
        have := facts.meets
        rw [emit_mask he] at this
        simpa [on,Bool.toNat] using this
      · have here := live.earlier (Nat.le_succ i)
        obtain ⟨-,q,hold'⟩ := step here (List.getElem?_eq_getElem live.1) (live.last (List.getElem?_eq_getElem live.1))
        exact ⟨by rw [q,(hb here).1],hold'⟩

omit [DecidableEq L] in
/-- The lines of a walk ascend, from its first line to below its stop. -/
def Ascends (w : Script Term) (p stop : Nat) : Prop :=
  p ≤ stop ∧ w.Pairwise (·.1 < ·.1) ∧ ∀ z ∈ w, p ≤ z.1 ∧ z.1 < stop

theorem Ascends.append {w v : Script Term} {p m stop : Nat} (h : Ascends w p m) (k : Ascends v m stop) :
    Ascends (w ++ v) p stop := by
  refine ⟨h.1.trans k.1,List.pairwise_append.mpr ⟨h.2.1,k.2.1,fun a ha b hb => (h.2.2 a ha).2.trans_le (k.2.2 b hb).1⟩,?_⟩
  intro z hz
  rcases List.mem_append.mp hz with hz|hz
  · exact ⟨(h.2.2 z hz).1,(h.2.2 z hz).2.trans_le k.1⟩
  · exact ⟨h.1.trans (k.2.2 z hz).1,(k.2.2 z hz).2⟩

theorem walk_ascends {code : List Line} (fw : forward code) {fuel stop : Nat} {b b' : Regs} {w : Script Term}
    (h : walk reduce code.toArray stop fuel p b = some (w,b')) : Ascends w p stop := by
  induction fuel generalizing p b w with
  | zero => contradiction
  | succ fuel ih =>
    simp only [walk,List.getElem?_toArray,List.size_toArray,Option.bind_eq_bind,Option.pure_def] at h
    split at h
    · rename_i eq; cases h; exact ⟨eq.le,.nil,by simp⟩
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨⟨g,z⟩,site,run,hg,h⟩ := h
    have cons {a : Act Term} {n : Nat} {w : Script Term} (lt : p < n) (k : Ascends w n stop) : Ascends ((p,a) :: w) p stop :=
      ⟨lt.le.trans k.1,List.pairwise_cons.mpr ⟨fun z hz => lt.trans_le (k.2.2 z hz).1,k.2.1⟩,
        List.forall_mem_cons.mpr ⟨⟨le_rfl,lt.trans_le k.1⟩,fun z hz => ⟨lt.le.trans (k.2.2 z hz).1,(k.2.2 z hz).2⟩⟩⟩
    split at h
    · simp only [Option.bind_eq_some_iff,Option.some.injEq,Prod.mk.injEq] at h
      obtain ⟨⟨v,b₁⟩,h,rfl,rfl⟩ := h
      exact cons (Nat.lt_succ_self p) (ih h)
    · simp only [Option.bind_eq_some_iff,Option.some.injEq,Prod.mk.injEq] at h
      obtain ⟨⟨a,vs⟩,he,⟨v,b₁⟩,h,rfl,rfl⟩ := h
      refine cons ?_ (ih h)
      have line := List.all_eq_true.mp fw _ (List.mk_mem_zipIdx_iff_getElem?.2 site)
      unfold next
      split
      · exact of_decide_eq_true line
      · exact (List.getElem?_eq_some_iff.mp site).1
      · exact Nat.lt_succ_self p

theorem bank_holds {c : Cut} {s : State} (hs : Sound ρ reduce) (h : Models ρ (c.bank id) s) : Models ρ (c.bank reduce) s := by
  suffices ∀ (vs : List (Nat × Value)) (b b' : Regs), (∀ (d : Nat) (v : Value), b'[d]? = some v → ∃ u, b[d]? = some u ∧ u.map reduce = v) →
      ∀ (d : Nat) (v : Value), (leave b' (vs.map fun l => (l.1,l.2.map reduce)))[d]? = some v → ∃ u, (leave b (vs.map fun l => (l.1,l.2.map id)))[d]? = some u ∧ u.map reduce = v by
    intro d v hv
    obtain ⟨u,hu,rfl⟩ := this c.regs ∅ ∅ (by simp) d v hv
    obtain ⟨n,hn,hf⟩ := h hu
    refine ⟨n,hn,?_⟩
    cases u with
    | none => exact fits_unknown _ _
    | some t => rw [Option.map_some,fits_term,hs]; exact fits_term.mp hf
  intro vs
  induction vs with
  | nil => exact fun _ _ h => h
  | cons z vs ih =>
    intro b b' h
    refine ih _ _ fun d v hit => ?_
    simp only [Std.TreeMap.getElem?_insert,Std.compare_eq_iff_eq] at hit ⊢
    by_cases eq : z.1 = d
    · rw [ite_eq_left eq] at hit; cases hit
      exact ⟨z.2,by rw [ite_eq_left eq,Option.map_id]; rfl,rfl⟩
    · rw [ite_eq_right eq] at hit ⊢
      exact h d v hit

/-- A checked leg takes a run from cut to cut. -/
theorem leg_does (fw : forward e.code) (hw : e.window = 0) (hn : Named x ρ) {c : Cut} {l : Leg} (hs : l.rules.Correct ρ)
    (h : l.ok e.code c) (hb : x.Live i → Meets x ρ c i) :
    ∃ v, loud v = l.acts ∧ Ascends v c.line l.cut.line ∧ Does x ρ i v (Meets x ρ l.cut) := by
  obtain ⟨⟨v,b⟩,go,ok⟩ := Option.any_eq_true .. |>.mp h
  obtain ⟨same,regs⟩ := Bool.and_eq_true_iff.mp ok
  have d := walk_does hw hs.sound hn go fun live => ⟨(hb live).1,bank_holds hs.sound (hb live).2⟩
  refine ⟨v,beq_iff_eq.mp same,walk_ascends fw go,d.1,fun live => ⟨(d.2 live).1,fun q u hit => (d.2 live).2 ?_⟩⟩
  rcases leave_mem hit with mem|none
  · obtain ⟨r,mem',eq⟩ := List.mem_map.mp mem
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    rw [Option.map_id]
    exact beq_iff_eq.mp (List.all_eq_true.mp regs _ mem')
  · simp at none

/-- Legs end to end. -/
def route (code : List Line) : Cut → List Leg → Bool
  | _, [] => true
  | c, l :: ls => l.ok code c && route code l.cut ls

def last : Cut → List Leg → Cut
  | c, [] => c
  | _, l :: ls => last l.cut ls

theorem route_does (fw : forward e.code) (hw : e.window = 0) (hn : Named x ρ) {c : Cut} {ls : List Leg}
    (hs : ∀ l ∈ ls, l.rules.Correct ρ) (h : route e.code c ls) (hb : x.Live i → Meets x ρ c i) :
    ∃ v, loud v = ls.flatMap (·.acts) ∧ Ascends v c.line (last c ls).line ∧ Does x ρ i v (Meets x ρ (last c ls)) := by
  induction ls generalizing c i with
  | nil => exact ⟨[],rfl,⟨le_rfl,.nil,by simp⟩,fun _ _ _ hit => by simp at hit,hb⟩
  | cons l ls ih =>
    obtain ⟨one,more⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨v,same,up,d⟩ := leg_does fw hw hn (hs l (.head _)) one hb
    have ih := fun {j} => ih (i := j) (fun l hl => hs l (.tail _ hl)) more
    have rest : ∃ u, loud u = ls.flatMap (·.acts) ∧ Ascends u l.cut.line (last l.cut ls).line ∧
        (x.Live (i+v.length) → Does x ρ (i+v.length) u (Meets x ρ (last l.cut ls))) := by
      by_cases live : x.Live (i+v.length)
      · obtain ⟨u,same',up',d'⟩ := ih d.2
        exact ⟨u,same',up',fun _ => d'⟩
      · obtain ⟨u,same',up',-⟩ := ih (j := rs.length+1) (fun live => absurd live.1 (by omega))
        exact ⟨u,same',up',fun h => (live h).elim⟩
    obtain ⟨u,same',up',d'⟩ := rest
    refine ⟨v ++ u,?_,up.append up',d.append d'⟩
    rw [loud,List.filter_append,List.flatMap_cons]
    exact congrArg₂ _ same same'

/-- **A whole run**: `w` lists what the thread does by line, up to its exit past the last line. -/
structure Follows (x : Tape e rs) (ρ : Valuation) (w : Script Term) : Prop where
  row : ∀ ⦃i⦄, i < rs.length → x.Live i → ∃ a, (a = .quiet ∨ ((x.st i).pc,a) ∈ w) ∧ At x ρ i (x.st i).pc a
  /-- A line of the script the run has gone past, it ran. -/
  passed : ∀ ⦃q a i⦄, (q,a) ∈ w → x.Live i → q < (x.st i).pc → ∃ j < i, (x.st j).pc = q ∧ At x ρ j q a
  stops : x.Live rs.length → Exited e (x.st rs.length) ∧ (x.st rs.length).pc = e.code.length ∨
    ∃ a, (a = .quiet ∨ ((x.st rs.length).pc,a) ∈ w) ∧ At x ρ rs.length (x.st rs.length).pc a
  short : x.Live rs.length → rs.length ≤ e.code.length
  up : w.Pairwise (·.1 < ·.1)
  /-- The thread has made as many rendezvous as its script has below its line. -/
  clock : ∀ ⦃i⦄, x.Live i → (x.st i).meets = (w.filter fun l => l.2.meets && decide (l.1 < (x.st i).pc)).length

theorem follows (fw : forward e.code) (hw : e.window = 0) (hn : Named x ρ) {c : Cut} {ls : List Leg}
    (hs : ∀ l ∈ ls, l.rules.Correct ρ) (h : route e.code c ls) (hb : Meets x ρ c 0)
    (fin : (last c ls).line = e.code.length) : Follows x ρ (ls.flatMap (·.acts)) := by
  obtain ⟨v,same,up,d⟩ := route_does fw hw hn hs h fun _ => hb
  have inside {i} (live : x.Live i) (lt : i < v.length) :
      ∃ a, (a = .quiet ∨ ((x.st i).pc,a) ∈ ls.flatMap (·.acts)) ∧ v[i]? = some ((x.st i).pc,a) ∧ At x ρ i (x.st i).pc a := by
    have hit := List.getElem?_eq_getElem lt
    have at_ := d.1 i _ _ hit (by rwa [Nat.zero_add])
    rw [Nat.zero_add] at at_
    refine ⟨v[i].2,?_,by rw [at_.pc]; exact hit,at_.pc ▸ at_⟩
    by_cases q : v[i].2 = .quiet
    · exact .inl q
    refine .inr ?_
    rw [← same,at_.pc]
    exact List.mem_filter.mpr ⟨List.getElem_mem lt,by simpa using q⟩
  have ends {i} (live : x.Live i) (ge : v.length ≤ i) : i = v.length ∧ (x.st i).pc = e.code.length := by
    have here := live.earlier ge
    have pc := (d.2 (by rwa [Nat.zero_add])).1
    rw [Nat.zero_add,fin] at pc
    rcases ge.eq_or_lt with eq|lt
    · exact ⟨eq.symm,eq ▸ pc⟩
    obtain ⟨g,z,site,-⟩ := stepFacts (x.step (List.getElem?_eq_getElem (lt.trans_le live.1)))
    rw [pc] at site
    simp at site
  have long : ∀ i, i < rs.length → x.Live i → i < v.length := fun i lt live => by
    by_contra! ge
    obtain ⟨-,pc⟩ := ends live ge
    obtain ⟨g,z,site,-⟩ := stepFacts (x.step (List.getElem?_eq_getElem lt))
    rw [pc] at site
    simp at site
  refine ⟨fun i lt live => ?_,?_,?_,?_,same ▸ up.2.1.filter _,?_⟩
  · obtain ⟨a,m,-,z⟩ := inside live (long i lt live); exact ⟨a,m,z⟩
  · intro q a i mem live lt
    rw [← same] at mem
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp (List.mem_filter.mp mem).1
    have small : j < i := by
      by_contra! ge
      by_cases le : i < v.length
      · obtain ⟨a',-,hi,-⟩ := inside live le
        rcases ge.eq_or_lt with rfl|gt
        · cases hi.symm.trans hj; exact lt.false
        have := List.pairwise_iff_getElem.mp up.2.1 i j le (List.getElem?_eq_some_iff.mp hj).1 gt
        rw [(List.getElem?_eq_some_iff.mp hi).2,(List.getElem?_eq_some_iff.mp hj).2] at this
        exact this.not_gt lt
      · obtain ⟨eq,-⟩ := ends live (by omega)
        have := (List.getElem?_eq_some_iff.mp hj).1
        omega
    have at_ := d.1 j q a hj (by rw [Nat.zero_add]; exact live.earlier small.le)
    rw [Nat.zero_add] at at_
    exact ⟨j,small,at_.pc,at_⟩
  · intro live
    rcases Nat.lt_or_ge rs.length v.length with lt|ge
    · obtain ⟨a,m,-,z⟩ := inside live lt; exact .inr ⟨a,m,z⟩
    · obtain ⟨-,pc⟩ := ends live ge
      exact .inl ⟨List.getElem?_eq_none (by rw [pc]),pc⟩
  · intro clean
    have up' : ∀ i, i < rs.length → i ≤ (x.st i).pc := by
      intro i
      induction i with
      | zero => intro; exact Nat.zero_le _
      | succ i ih => intro lt; exact (ih (by omega)).trans_lt (ordered x fw (Nat.lt_succ_self i) (clean.earlier lt.le))
    by_contra! gt
    have lt : rs.length - 1 < rs.length := by omega
    obtain ⟨g,z,site,-⟩ := stepFacts (x.step (List.getElem?_eq_getElem lt))
    have := (List.getElem?_eq_some_iff.mp site).1
    have := up' _ lt
    omega
  · intro i live
    have short : i ≤ v.length := by
      by_contra! gt
      exact gt.ne' (ends live gt.le).1
    have low : ∀ k (hk : k < v.length), v[k].1 < (x.st i).pc ↔ k < i := by
      intro k hk
      constructor
      · intro lt
        by_contra! ge
        obtain ⟨a,-,hi,-⟩ := inside live (ge.trans_lt hk)
        rcases ge.eq_or_lt with rfl|gt
        · rw [(List.getElem?_eq_some_iff.mp hi).2] at lt; exact lt.false
        have := List.pairwise_iff_getElem.mp up.2.1 i k (ge.trans_lt hk) hk gt
        rw [(List.getElem?_eq_some_iff.mp hi).2] at this
        exact this.not_gt lt
      · intro lt
        obtain ⟨a,-,hk',-⟩ := inside (live.earlier lt.le) hk
        rw [(List.getElem?_eq_some_iff.mp hk').2]
        exact ordered x fw lt live
    have whole : (ls.flatMap (·.acts)).filter (fun l => l.2.meets && decide (l.1 < (x.st i).pc)) = (v.take i).filter (·.2.meets) := by
      have split : loud v = loud (v.take i) ++ loud (v.drop i) := by rw [loud,loud,loud,← List.filter_append,List.take_append_drop]
      have front : (loud (v.take i)).filter (fun l => l.2.meets && decide (l.1 < (x.st i).pc)) = (v.take i).filter (·.2.meets) := by
        rw [loud,List.filter_filter]
        refine List.filter_congr fun z hz => ?_
        obtain ⟨k,hk,rfl⟩ := List.mem_take_iff_getElem.mp hz
        rw [decide_eq_true ((low k (by omega)).mpr (by omega)),Bool.and_true]
        cases (v[k]'(by omega)).2 <;> rfl
      have back : (loud (v.drop i)).filter (fun l => l.2.meets && decide (l.1 < (x.st i).pc)) = [] := by
        refine List.filter_eq_nil_iff.mpr fun z hz => ?_
        obtain ⟨k,hk,rfl⟩ := List.mem_drop_iff_getElem.mp (List.mem_filter.mp hz).1
        have := (low (i+k) (by omega)).not.mpr (by omega)
        simp [this]
      rw [← same,split,List.filter_append,front,back,List.append_nil]
    rw [whole]
    clear whole low
    induction i with
    | zero => rw [x.start]; rfl
    | succ i ih =>
      have here := live.earlier (Nat.le_succ i)
      have at_ := d.1 i _ _ (List.getElem?_eq_getElem short) (by rwa [Nat.zero_add])
      rw [Nat.zero_add] at at_
      rw [at_.clock live.1,ih here (by omega),List.take_succ_eq_append_getElem short,List.filter_append,List.length_append,
        List.filter_singleton]
      change _ + (v[i]).2.meets.toNat = _
      cases (v[i]).2.meets <;> rfl

end Script
end Lachesis.Pipeline
