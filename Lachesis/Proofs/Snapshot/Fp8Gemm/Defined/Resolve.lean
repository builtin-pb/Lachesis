import Proofs.Snapshot.Shared.Project.Turns
import Proofs.Snapshot.Shared.Project.Interval

/-! # The value of a register from the code that last wrote it

Between a computation and a later line that is reached only through it, while neither its result nor its operands are
written again, the result is still that computation of the operands. Following each operand back the same way gives an
expression in the few registers one stops at. -/
namespace Lachesis.Project.Defined
open Flow Warp

/-- The variable that stands for the thread's window of shared memory. -/
def windowVar : Nat := 1000000

def regsOf (args : List (Src Nat)) : List Nat := args.filterMap Src.reg?

def lastWrite (code : List Line) (q d : Nat) : Option Nat :=
  (((code.take q).zipIdx.reverse).find? fun (l,_) => (Instr.dsts l.2).contains d).map Prod.snd

def operand (f : Nat → Option Term) : Src Nat → Option Term
  | .imm n => some (.lit n)
  | .reg r => f r
  | .disp r w k => (f r).map (.disp · w k)
  | .shared n => if n < 2^32 then some (.binary (.add 64) (.var windowVar) (.lit n)) else none

/-- The expression of register `d` at line `q` in the registers of `leaf`, going back at most `f` computations. A value
kept through a loop is kept to one of the lines `ends`, where the loop ends. -/
def resolve (code : List Line) (ends : List Nat) (q : Nat) (leaf : List Nat) : Nat → Nat → Option Term
  | 0, _ => none
  | f+1, d =>
    if leaf.contains d then some (.var d) else do
      let p ← lastWrite code q d
      let held (args : List (Src Nat)) := decide (p < q) && !(regsOf args).contains d && (q::ends).any fun r => decide (q ≤ r) && Interval.check ⟨p+1,r,d::regsOf args⟩ code
      match code[p]? with
      | some (none,.alu o d' args) =>
        if d' = d ∧ args.length = o.arity ∧ held args then
          compute id o ((← args.mapM (operand (resolve code ends q leaf f))).map some)
        else none
      | some (none,.unpack w [x,y] a) =>
        if (d = x ∨ d = y) ∧ x ≠ y ∧ (regsOf [a]).all (fun r => r != x && r != y) ∧ held [a] then do
          return .part (← operand (resolve code ends q leaf f) a) (if d = x then 0 else w) w
        else none
      | _ => none

variable {L : Type} [DecidableEq L] {e : Env Nat L} {rs : List (StepOut L)} {x : Trace e rs} {k p q d f : Nat}
  {ρ : Valuation} {leaf ends : List Nat} {t : Term} {args : List (Src Nat)}

omit [DecidableEq L] in
private theorem value {g : Nat → Option Term} {s : State} (small : e.window < 2^56) (win : ρ windowVar = e.window)
    (regs : ∀ r t, g r = some t → s.regs r = some (t.eval ρ)) {a : Src Nat} (h : operand g a = some t) :
    s.val e a = some (t.eval ρ) := by
  cases a with
  | imm n => cases h; rfl
  | reg r => exact regs r t h
  | disp r w k =>
    obtain ⟨u,hu,rfl⟩ := Option.map_eq_some_iff.mp h
    simp [TState.val,regs r u hu,Term.eval]
  | shared n =>
    simp only [operand] at h
    split at h
    · cases h
      change some (e.window+n) = some ((ρ windowVar + n)%2^64)
      rw [win,Nat.mod_eq_of_lt (by omega)]
    cases h

omit [DecidableEq L] in
private theorem values {g : Nat → Option Term} {s : State} (small : e.window < 2^56) (win : ρ windowVar = e.window)
    (regs : ∀ r t, g r = some t → s.regs r = some (t.eval ρ)) {ts : List Term} (h : args.mapM (operand g) = some ts) :
    args.mapM (s.val e) = some (ts.map (Term.eval ρ)) := by
  induction args generalizing ts with
  | nil => cases h; rfl
  | cons a args ih =>
    simp only [List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at h
    obtain ⟨t,ha,us,hs,rfl⟩ := h
    simp [List.mapM_cons,value small win regs ha,ih hs]

omit [DecidableEq L] in
private theorem unchanged {s u : State} (same : ∀ r ∈ regsOf args, s.regs r = u.regs r) :
    args.mapM (s.val e) = args.mapM (u.val e) := by
  induction args with
  | nil => rfl
  | cons a args ih =>
    have one : s.val e a = u.val e a := by
      cases a with
      | reg r => exact same r (by simp [regsOf,Src.reg?])
      | disp r w k => simp [TState.val,same r (by simp [regsOf,Src.reg?])]
      | _ => rfl
    have rest := ih fun r h => same r (by
      unfold regsOf at h ⊢
      obtain ⟨b,hb,eq⟩ := List.mem_filterMap.mp h
      exact List.mem_filterMap.mpr ⟨b,List.mem_cons_of_mem _ hb,eq⟩)
    rw [List.mapM_cons,List.mapM_cons,one,rest]

/-- The last writer's step, seen from a line its result and operands reach unchanged. -/
private theorem writer {i : Instr Nat} (start : (x.st 0).pc = 0) (live : k ≤ rs.length) (good : ∀ j < k, Ready e (x.st j))
    (pc : (x.st k).pc = q) (site : e.code[p]? = some (none,i)) (mine : ∀ r ∈ regsOf args, r ≠ d → r ∉ Instr.dsts i)
    (held : (decide (p < q) && !(regsOf args).contains d && (q::ends).any fun r => decide (q ≤ r) && Interval.check ⟨p+1,r,d::regsOf args⟩ e.code) = true) :
    ∃ s r z, Took e s i r z ∧ z.regs d = (x.st k).regs d ∧ args.mapM (s.val e) = args.mapM ((x.st k).val e) := by
  simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at held
  obtain ⟨⟨lt,apart⟩,cert⟩ := held
  obtain ⟨u,_,ok⟩ := List.any_eq_true.mp cert
  obtain ⟨far,cert⟩ := Bool.and_eq_true_iff.mp ok
  have far := of_decide_eq_true far
  obtain ⟨j,before,here,_,keep⟩ := Interval.source x cert start live (by omega) (by omega)
  have valid := (good j before).valid (x.step (List.getElem?_eq_getElem (before.trans_le live)))
  obtain ⟨clean,_,_,line,facts⟩ := stepFacts valid
  rw [here] at line
  cases line.symm.trans site
  refine ⟨_,_,_,took (by rw [here]; exact site) rfl clean valid,(keep d List.mem_cons_self).symm,unchanged fun r hr => ?_⟩
  have ne : r ≠ d := by rintro rfl; simp [hr] at apart
  rw [keep r (List.mem_cons_of_mem _ hr)]
  cases fault : (x.st (j+1)).fault with
  | false => exact (facts.regs fault r (mine r hr ne)).symm
  | true => rw [fault_state valid fault]

theorem resolve.sound (start : (x.st 0).pc = 0) (live : k ≤ rs.length) (good : ∀ j < k, Ready e (x.st j))
    (small : e.window < 2^56) (win : ρ windowVar = e.window) (pc : (x.st k).pc = q)
    (leaves : ∀ r ∈ leaf, (x.st k).regs r = some (ρ r)) :
    ∀ d t, resolve e.code ends q leaf f d = some t → (x.st k).regs d = some (t.eval ρ) := by
  induction f with
  | zero => intro d t h; cases h
  | succ f ih =>
    intro d t h
    unfold resolve at h
    split at h
    · rename_i hit
      cases h
      exact leaves d (by simpa using hit)
    obtain ⟨p,found,h'⟩ := Option.bind_eq_some_iff.mp h
    clear h found
    rename' h' => h
    dsimp only at h
    split at h
    · rename_i o d' args site
      by_cases ok : d' = d ∧ args.length = o.arity ∧ (decide (p < q) && !(regsOf args).contains d &&
          (q::ends).any fun r => decide (q ≤ r) && Interval.check ⟨p+1,r,d::regsOf args⟩ e.code) = true
      · rw [ite_eq_left ok] at h
        obtain ⟨rfl,arity,held⟩ := ok
        obtain ⟨ts,hts,h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨s,r,z,⟨n,step⟩,out,same⟩ := writer start live good pc site (by simp [Instr.dsts]) held
        rw [← out]
        simp only [Instr.step,Option.bind_eq_bind,same,values small win ih hts,Option.bind_some,Option.bind_eq_some_iff,
          Option.guard_eq_some',Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step
        obtain ⟨_,⟨_,gives⟩,_,rfl⟩ := step
        have fits := calc_fits (reduce := id) (xs := ts.map some) (ρ := ρ) (fun _ => rfl) (by
          clear hts gives h
          induction ts with
          | nil => exact .nil
          | cons t ts ih => exact .cons (fits_term.mpr rfl) ih) gives
        rw [h,fits_term] at fits
        simp [TState.adv,TState.set,fits]
      rw [ite_eq_right ok] at h
      cases h
    · rename_i w u v a site
      by_cases ok : (d = u ∨ d = v) ∧ u ≠ v ∧ (regsOf [a]).all (fun r => r != u && r != v) = true ∧
          (decide (p < q) && !(regsOf [a]).contains d && (q::ends).any fun r => decide (q ≤ r) && Interval.check ⟨p+1,r,d::regsOf [a]⟩ e.code) = true
      · rw [ite_eq_left ok] at h
        obtain ⟨which,ne,free,held⟩ := ok
        obtain ⟨t',ht,h⟩ := Option.bind_eq_some_iff.mp h
        cases h
        obtain ⟨s,r,z,⟨n,step⟩,out,same⟩ := writer start live good pc site (by
          intro r hr _
          have := List.all_eq_true.mp free r hr
          simpa [Instr.dsts] using this) held
        rw [← out]
        have read : s.val e a = some (t'.eval ρ) := by
          have := same.trans (values (args := [a]) small win ih (ts := [t']) (by simp [ht]))
          simpa [Option.bind_eq_some_iff] using this
        simp only [Instr.step,read,Option.bind_eq_bind,Option.bind_some,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step
        rw [← step.2]
        rcases which with rfl|rfl
        · simp [TState.adv,TState.set,Term.eval,ne]
        simp [TState.adv,TState.set,Term.eval,ne.symm]
      rw [ite_eq_right ok] at h
      cases h
    cases h

end Lachesis.Project.Defined
