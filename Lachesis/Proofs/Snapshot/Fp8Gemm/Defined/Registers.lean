import Proofs.Snapshot.Fp8Gemm.Defined.Writes
import Proofs.Snapshot.Shared.Project.Expected

/-! # Every register read has been written

One pass over the code gives each line the registers written on every way to it, as the bits of a number; the table is a
certificate, checked against each line and its successors. A register written under a
predicate counts for the lines under the same predicate, and for all once both cases write it. -/
namespace Lachesis.Project.Defined
open Flow Warp

/-- The registers of a list, as bits. -/
def bits : List Nat → Nat
  | [] => 0
  | d::ds => 1 <<< d ||| bits ds

theorem testBit_bits {ds : List Nat} {d : Nat} : (bits ds).testBit d = true ↔ d ∈ ds := by
  induction ds with
  | nil => simp [bits]
  | cons a ds ih =>
    rw [bits,Nat.testBit_or,Bool.or_eq_true,ih,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow,List.mem_cons,decide_eq_true_eq,
      eq_comm]

/-- What is known before a line: the registers written, and those written if register `guard` is not 0, or is 0. -/
structure Known where
  sure : Nat
  guard : Nat
  yes : Nat
  no : Nat
  deriving Lean.ToExpr

namespace Known

variable {L : Type} {e : Env Nat L} {s z : State} {r : StepOut L} {g : Guard Nat} {i : Instr Nat} {a b : Known}

def Holds (a : Known) (s : State) : Prop :=
  (∀ d, a.sure.testBit d → (s.regs d).isSome) ∧
  (∀ n, s.regs a.guard = some n → ∀ d, (if n = 0 then a.no else a.yes).testBit d → (s.regs d).isSome)

/-- Everything `a` knows, `b` knows. -/
def le (a b : Known) : Bool :=
  a.sure &&& b.sure == a.sure && (a.yes == 0 && a.no == 0 || a.guard == b.guard && a.yes &&& b.yes == a.yes && a.no &&& b.no == a.no)

private theorem sub {x y d : Nat} (h : (x &&& y == x) = true) (hit : x.testBit d) : y.testBit d := by
  have := beq_iff_eq.mp h
  rw [← this,Nat.testBit_and,Bool.and_eq_true] at hit
  exact hit.2

theorem Holds.mono (h : b.Holds s) (le : a.le b) : a.Holds s := by
  simp only [Known.le,Bool.and_eq_true,Bool.or_eq_true] at le
  refine ⟨fun d hit => h.1 d (sub le.1 hit),fun n hn d hit => ?_⟩
  rcases le.2 with ⟨y,o⟩|⟨⟨g,y⟩,o⟩
  · rw [beq_iff_eq.mp y,beq_iff_eq.mp o] at hit
    simp at hit
  rw [beq_iff_eq.mp g] at hn
  refine h.2 n hn d ?_
  split at hit <;> rename_i z
  · rw [ite_eq_left z]; exact sub o hit
  rw [ite_eq_right z]; exact sub y hit

/-- What is known after a line's step. -/
def after (a : Known) : Line → Known
  | (none,i) =>
    let lost := (Instr.dsts i).contains a.guard
    ⟨a.sure ||| bits (Instr.dsts i),a.guard,if lost then 0 else a.yes,if lost then 0 else a.no⟩
  | (some (g,on),i) =>
    let yes := (if a.guard = g then a.yes else 0) ||| if on then bits (Instr.dsts i) else 0
    let no := (if a.guard = g then a.no else 0) ||| if on then 0 else bits (Instr.dsts i)
    ⟨a.sure ||| (yes &&& no),g,yes,no⟩

/-- The registers readable at a line: under its predicate, those written if it holds. -/
def readable (a : Known) (g : Guard Nat) : Nat := match g with
  | none => a.sure
  | some (p,on) => a.sure ||| if a.guard = p then (if on then a.yes else a.no) else 0

def reads (known : Nat) : Src Nat → Bool
  | .reg d | .disp d .. => known.testBit d
  | _ => true

/-- A line this module knows, whose predicate and operands have been written. -/
def fits (a : Known) (l : Line) : Bool :=
  (uses l.2).any (fun xs => xs.all (reads (a.readable l.1))) &&
    l.1.all fun (p,_) => a.sure.testBit p && !(Instr.dsts l.2).contains p

theorem Holds.operands (h : a.Holds s) (ok : a.fits (g,i)) :
    ∃ on, g.eval e s = some on ∧ (on → ∃ xs, uses i = some xs ∧ (xs.mapM (s.val e)).isSome) := by
  obtain ⟨args,guarded⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨xs,known,args⟩ := (Option.any_eq_true _ _).mp args
  have all {m : Nat} (has : ∀ d, m.testBit d → (s.regs d).isSome) (ok : xs.all (reads m)) : (xs.mapM (s.val e)).isSome := by
    clear known args
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      obtain ⟨one,rest⟩ := Bool.and_eq_true_iff.mp ok
      obtain ⟨ys,hy⟩ := Option.isSome_iff_exists.mp (ih rest)
      have : (s.val e x).isSome := by
        cases x with
        | reg d => exact has d one
        | disp d => obtain ⟨n,hn⟩ := Option.isSome_iff_exists.mp (has d one); simp [TState.val,hn]
        | _ => rfl
      obtain ⟨y,hy'⟩ := Option.isSome_iff_exists.mp this
      simp [List.mapM_cons,hy,hy']
  rcases g with _|⟨p,on⟩
  · exact ⟨true,rfl,fun _ => ⟨xs,known,all h.1 args⟩⟩
  have hp : a.sure.testBit p := by
    have := guarded
    simp only [Option.all_some,Bool.and_eq_true] at this
    exact this.1
  obtain ⟨n,hn⟩ := Option.isSome_iff_exists.mp (h.1 p hp)
  refine ⟨(n != 0) == on,by simp [Guard.eval,TState.val,hn],fun act => ⟨xs,known,all (fun d hit => ?_) args⟩⟩
  simp only [readable,Nat.testBit_or,Bool.or_eq_true] at hit
  rcases hit with hit|hit
  · exact h.1 d hit
  split at hit
  · rename_i eq
    refine h.2 n (eq ▸ hn) d ?_
    cases on <;> by_cases z : n = 0 <;> simp_all
  simp at hit

theorem Holds.step [DecidableEq L] (h : a.Holds s) (ok : a.fits (g,i)) (line : e.code[s.pc]? = some (g,i))
    (v : Valid e s r z) (clean : z.fault = false) : (a.after (g,i)).Holds z := by
  obtain ⟨args,guarded⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨xs,known,_⟩ := (Option.any_eq_true _ _).mp args
  have known : (uses i).isSome := Option.isSome_iff_exists.mpr ⟨xs,known⟩
  obtain ⟨start,g',i',site,facts⟩ := stepFacts v
  cases line.symm.trans site
  have keep := facts.regs clean
  have made {d : Nat} (act : g.eval e s = some true) (hit : d ∈ Instr.dsts i) : (z.regs d).isSome :=
    written known (took line act start v) clean hit
  obtain ⟨on,value,_⟩ := h.operands (e := e) ok
  have grow {d : Nat} (has : (s.regs d).isSome) : (z.regs d).isSome := by
    by_cases hit : d ∈ Instr.dsts i
    · cases on with
      | true => exact made value hit
      | false => rw [((skip line value start).2 _ _ v).2]; exact has
    rwa [keep d hit]
  rcases g with _|⟨p,on'⟩
  · refine ⟨fun d hit => ?_,fun n hn d hit => ?_⟩
    · simp only [after,Nat.testBit_or,Bool.or_eq_true,testBit_bits] at hit
      exact hit.elim (fun t => grow (h.1 d t)) (made rfl)
    by_cases lost : a.guard ∈ Instr.dsts i
    · simp [after,lost] at hit
    simp only [after,List.contains_iff_mem,lost,ite_false] at hn hit
    rw [keep _ lost] at hn
    exact grow (h.2 n hn d hit)
  have both := guarded
  simp only [Option.all_some,Bool.and_eq_true,Bool.not_eq_true',List.contains_eq_mem,decide_eq_false_iff_not] at both
  obtain ⟨n,hn⟩ := Option.isSome_iff_exists.mp (h.1 p both.1)
  have hz : z.regs p = some n := (keep p both.2).trans hn
  have cond : ∀ d, (if n = 0 then (a.after (some (p,on'),i)).no else (a.after (some (p,on'),i)).yes).testBit d →
      (z.regs d).isSome := by
    intro d hit
    have act (e' : ((n != 0) == on') = true) : Guard.eval e s (some (p,on')) = some true := by
      simp [Guard.eval,TState.val,hn,e']
    split at hit <;> rename_i zero <;> simp only [after,Nat.testBit_or,Bool.or_eq_true] at hit <;> rcases hit with hit|hit
    · split at hit
      · rename_i eq
        exact grow (h.2 n (eq ▸ hn) d (by rw [ite_eq_left zero]; exact hit))
      simp at hit
    · cases on' with
      | true => simp at hit
      | false => exact made (act (by simp [zero])) (testBit_bits.mp (by simpa using hit))
    · split at hit
      · rename_i eq
        exact grow (h.2 n (eq ▸ hn) d (by rw [ite_eq_right zero]; exact hit))
      simp at hit
    cases on' with
    | false => simp at hit
    | true => exact made (act (by simp [zero])) (testBit_bits.mp (by simpa using hit))
  refine ⟨fun d hit => ?_,fun m hm d hit => ?_⟩
  · simp only [after,Nat.testBit_or,Nat.testBit_and,Bool.or_eq_true,Bool.and_eq_true] at hit
    rcases hit with hit|⟨y,o⟩
    · exact grow (h.1 d hit)
    exact cond d (by split <;> simpa only [after,Nat.testBit_or,Bool.or_eq_true])
  obtain rfl := Option.some.inj (hz.symm.trans hm)
  exact cond d hit

end Known

/-! ## The table and its check -/

private def common (a b : Known) : Known :=
  if a.guard = b.guard then ⟨a.sure &&& b.sure,a.guard,a.yes &&& b.yes,a.no &&& b.no⟩ else ⟨a.sure &&& b.sure,0,0,0⟩

/-- An untrusted forward pass, joining at each line what its earlier predecessors know. -/
def infer (code : List Line) (start : Known) : List Known := Id.run do
  let mut next : Option Known := some start
  let mut later : List (Nat × Known) := []
  let mut out : Array Known := #[]
  for ((g,i),p) in code.zipIdx do
    let mut here := next
    for (q,b) in later do
      if q = p then here := some ((here.map (common b)).getD b)
    later := later.filter (·.1 != p)
    let a := here.getD ⟨0,0,0,0⟩
    out := out.push a
    let b := a.after (g,i)
    next := none
    if here.isSome then
      for q in succs p g i do
        if q = p+1 then next := some b else if p < q then later := (q,b)::later
  return out.toList

/-- Each line's knowledge suffices for its operands and reaches its successors. -/
def walk (all : List Known) : Nat → List Line → List Known → Bool
  | _, [], _ => true
  | _, _::_, [] => false
  | p, l::ls, a::as => a.fits l && (succs p l.1 l.2).all (fun q =>
      if q = p+1 then as.head?.all (·.le (a.after l)) else (all[q]?).all (·.le (a.after l))) && walk all (p+1) ls as

theorem walk.line {all : List Known} {l : Line} : ∀ {p : Nat} {ls : List Line} {as : List Known} {k : Nat}, walk all p ls as → as = all.drop p →
    ls[k]? = some l → ∃ a, all[p+k]? = some a ∧ a.fits l ∧ ∀ q ∈ succs (p+k) l.1 l.2, ∀ b, all[q]? = some b → b.le (a.after l) := by
  intro p ls
  induction ls generalizing p with
  | nil => intro as k _ _ hk; simp at hk
  | cons m ls ih =>
    intro as k h eq hk
    cases as with
    | nil => cases h
    | cons a as =>
      simp only [walk,Bool.and_eq_true] at h
      have first : all[p]? = some a := by
        have := congrArg (·[0]?) eq
        simpa [List.getElem?_drop] using this.symm
      have tail : as = all.drop (p+1) := by
        have := congrArg List.tail eq
        simpa [List.tail_drop] using this
      cases k with
      | zero =>
        cases Option.some.inj hk
        refine ⟨a,first,h.1.1,fun q hq b hb => ?_⟩
        have := List.all_eq_true.mp h.1.2 q hq
        split at this
        · rename_i e
          subst e
          rw [tail,List.head?_drop,hb] at this
          exact this
        rw [hb] at this
        exact this
      | succ k =>
        rw [show p+(k+1) = p+1+k by omega]
        exact ih h.2 tail hk

/-- The pass over a kernel's text whose first registers are given, quoted. -/
def quote (text : String) : Lean.Elab.Term.TermElabM Lean.Expr := do
  let .ok d := Front.decodeKernelText text | throwError "could not read kernel"
  return Lean.toExpr (infer d.body ⟨bits (List.range d.sregs.length),0,0,0⟩)

end Lachesis.Project.Defined
