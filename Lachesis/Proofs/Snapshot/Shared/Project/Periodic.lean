import Proofs.Snapshot.Shared.Project.Stretch
import Proofs.Snapshot.Shared.Project.Tally

/-!
# Counting backedges by a word's distance from its exit value

A counter advances somewhere in the body. The comparison can occur
later, and still more instructions can separate it from the branch.
No bound on the initial word or the target is needed. Rotating the
word circle to put the target at zero makes every taken backedge
strictly increasing. The correction after the increment keeps the
measure fixed through the body, even across wraparound.

Adapted from the inner loop argument in FA4.Rings.Bounds.Stream.
Here a checked instruction pattern supplies the dynamic premises.
-/
namespace Lachesis.Project
open Flow Warp

structure WordLoop where
  first : Nat
  bump : Nat
  compare : Nat
  last : Nat
  index : Nat
  pred : Nat
  limit : Src Nat

namespace WordLoop

variable {L : Type} [DecidableEq L] {e : Env Nat L} {rs : List (StepOut L)}
  {s z : State} {p : WordLoop} {i j : Nat} (x : Tape e rs)

def inside (p : WordLoop) (j : Nat) := p.first ≤ j ∧ j ≤ p.last
instance (p : WordLoop) (j : Nat) : Decidable (p.inside j) := by unfold inside; infer_instance

def back (p : WordLoop) (j k : Nat) := j = p.last ∧ k = p.first
instance (p : WordLoop) (j k : Nat) : Decidable (p.back j k) := by unfold back; infer_instance

def cross (p : WordLoop) (j k : Nat) :=
  j < p.first ∨ p.last < k ∨ p.inside j ∧ p.inside k ∧
    ((j ≤ p.bump ↔ k ≤ p.bump) ∨ j = p.bump ∧ k = j+1 ∨ p.back j k)
instance (p : WordLoop) (j k : Nat) : Decidable (p.cross j k) := by
  unfold cross; infer_instance

def clean (p : WordLoop) (code : List Line) := code.zipIdx.all fun ((_,op),j) =>
  decide (¬ p.inside j) || ((j == p.bump || !(Instr.dsts op).contains p.index) &&
    p.limit.reg?.toList.all (fun d => !(Instr.dsts op).contains d))

structure Checked (p : WordLoop) (code : List Line) : Prop where
  order : p.first ≤ p.bump ∧ p.bump < p.compare ∧ p.compare < p.last
  add : code[p.bump]? = some (none,.alu (.add 32) p.index [.reg p.index,.imm 1])
  test : code[p.compare]? = some (none,.alu (.setp .ne 32 false) p.pred [.reg p.index,p.limit])
  jump : code[p.last]? = some (some (p.pred,true),.bra p.first)
  unique : p.clean code
  save : Interval.check ⟨p.compare+1,p.last,p.pred :: p.index :: p.limit.reg?.toList⟩ code

def modulus := 4294967296
def value (p : WordLoop) (s : State) := (s.regs p.index).getD 0
def target (p : WordLoop) (e : Env Nat L) (s : State) := s.num e p.limit

def position (p : WordLoop) (e : Env Nat L) (s : State) :=
  if s.pc < p.first then 0 else if p.last < s.pc then modulus else
    let now := (p.value s + modulus - p.target e s % modulus) % modulus
    if s.pc ≤ p.bump then now else (now + modulus - 1) % modulus

omit [DecidableEq L] in
theorem bound : p.position e s ≤ modulus := by
  unfold position
  split
  · exact Nat.zero_le _
  split
  · exact le_rfl
  dsimp only
  split <;> exact Nat.le_of_lt (Nat.mod_lt _ (by decide))

variable (ok : p.Checked e.code)
include ok

omit ok [DecidableEq L] in
private theorem fixed {s z : State} (keep : ∀ d ∈ p.limit.reg?.toList, s.regs d = z.regs d) :
    p.target e s = p.target e z := by
  have same : s.val e p.limit = z.val e p.limit := by
    cases eq : p.limit <;> simp [TState.val]
    all_goals
      have h := keep _ (by rw [eq]; exact List.mem_cons_self)
      rw [h]
  rw [target,target,TState.num,TState.num,same]

theorem unchanged (hi : i < rs.length) (within : p.inside (x.st i).pc) :
    p.target e (x.st (i+1)) = p.target e (x.st i) ∧
    ((x.st i).pc ≠ p.bump → p.value (x.st (i+1)) = p.value (x.st i)) := by
  obtain ⟨g,o,line,_,keep⟩ := Issued.frame (.inl (x.step (List.getElem?_eq_getElem hi)))
  have test := List.all_eq_true.mp ok.unique ((g,o),(x.st i).pc)
    (List.mk_mem_zipIdx_iff_getElem?.mpr line)
  simp only [Bool.or_eq_true,decide_eq_true_eq,Bool.and_eq_true,Bool.not_eq_true',
    beq_iff_eq,List.all_eq_true] at test
  obtain ⟨a,b⟩ := test.resolve_left (not_not.mpr within)
  constructor
  · exact fixed fun d hd => keep d (by simpa using b d hd)
  intro miss
  rw [value,value,keep p.index (by simpa using a.resolve_left miss)]

omit [DecidableEq L] in
theorem plus (hi : i < rs.length) (atAdd : (x.st i).pc = p.bump) :
    p.value (x.st (i+1)) = (p.value (x.st i)+1)%modulus ∧ (x.st (i+1)).pc = p.bump+1 := by
  have eq := ok.add
  rw [← atAdd] at eq
  obtain ⟨_,_,next⟩ := valid_alu eq (x.step (List.getElem?_eq_getElem hi))
  rw [next]
  exact ⟨by simp [value,TState.set,TState.adv,TState.num,TState.val,AluOp.apply,modulus],
    congrArg (· + 1) atAdd⟩

theorem another (entry : e.entry = 0) (hi : i < rs.length)
    (back : p.back (x.st i).pc (x.st (i+1)).pc) :
    p.value (x.st i) % modulus ≠ p.target e (x.st i) % modulus := by
  let w : Trace e rs := ⟨x.st,fun _ _ row => .inl (x.step row)⟩
  obtain ⟨first,middle,stop⟩ := ok.order
  obtain ⟨atLast,dest⟩ := back
  obtain ⟨j,lt,site,_,carry⟩ := Interval.source w ok.save
    (by change (x.st 0).pc = 0; rw [x.start]; exact entry) hi.le
    (by change p.compare < (x.st i).pc; omega) atLast.le
  change (x.st j).pc = p.compare at site
  obtain ⟨lim,index⟩ := unchanged x ok (i := j) (by omega) (by unfold inside; omega)
  have val : p.value (x.st i) = p.value (x.st j) :=
    Eq.trans (congrArg (·.getD 0) (carry p.index (by simp))) (index (by omega))
  have target : p.target e (x.st i) = p.target e (x.st j) :=
    Eq.trans (fixed fun d hd => carry _ (by simp [hd])) lim
  rw [val,target]
  intro eq
  have test := ok.test
  rw [← site] at test
  obtain ⟨_,_,result⟩ := valid_alu test (x.step (List.getElem?_eq_getElem (lt.trans hi)))
  have zero : (x.st i).regs p.pred = some 0 := by
    refine (carry p.pred List.mem_cons_self).trans ?_
    change (x.st (j+1)).regs p.pred = _
    rw [result]
    change ((x.st j).set p.pred
      (AluOp.apply (.setp .ne 32 false) [p.value (x.st j),p.target e (x.st j)])).regs p.pred = _
    simp only [AluOp.apply,Cmp.on,Cmp.test,TState.set]
    change p.value (x.st j) % (2^32) = p.target e (x.st j) % (2^32) at eq
    simp
    exact_mod_cast eq
  have adv := (w.jump x.start ok.jump atLast zero hi).1
  change (x.st (i+1)).pc = _ at adv
  simp only [ite_true] at adv
  omega

omit ok [DecidableEq L] in
private theorem rotates (a b : Nat) :
    ((((a+1) % modulus) + modulus - b % modulus) % modulus + modulus - 1) % modulus =
       (a + modulus - b % modulus) % modulus := by
  unfold modulus
  omega

omit ok [DecidableEq L] in
private theorem increases (a b : Nat) (ne : a % modulus ≠ b % modulus) :
    ((a + modulus - b % modulus) % modulus + modulus - 1) % modulus <
      (a + modulus - b % modulus) % modulus := by
  unfold modulus at *
  omega

theorem advance (entry : e.entry = 0) (hi : i < rs.length)
    (edge : p.cross (x.st i).pc (x.st (i+1)).pc) :
    p.position e (x.st i) ≤ p.position e (x.st (i+1)) ∧
    (p.back (x.st i).pc (x.st (i+1)).pc →
      p.position e (x.st i) < p.position e (x.st (i+1))) := by
  obtain ⟨first,middle,stop⟩ := ok.order
  rcases edge with before|after|⟨a,b,c⟩
  · rw [position,ite_eq_left before]
    exact ⟨Nat.zero_le _,fun h => by unfold back at h; omega⟩
  · have endAt : p.position e (x.st (i+1)) = modulus := by
      rw [position,ite_eq_right (by omega),ite_eq_left after]
    rw [endAt]
    exact ⟨bound,fun h => by unfold back at h; omega⟩
  obtain ⟨target,keep⟩ := unchanged x ok hi a
  unfold inside at a b
  simp only [position,ite_eq_right (Nat.not_lt.mpr a.1),ite_eq_right (Nat.not_lt.mpr a.2),
    ite_eq_right (Nat.not_lt.mpr b.1),ite_eq_right (Nat.not_lt.mpr b.2)]
  rw [target]
  by_cases bump : (x.st i).pc = p.bump
  · obtain ⟨add,next⟩ := plus x ok hi bump
    rw [ite_eq_left bump.le,ite_eq_right (by omega),add,rotates]
    exact ⟨le_rfl,fun h => by unfold back at h; omega⟩
  rw [keep bump]
  by_cases hit : p.back (x.st i).pc (x.st (i+1)).pc
  · have ne := another x ok entry hi hit
    unfold back at hit
    rw [ite_eq_right (by omega),ite_eq_left (by omega)]
    have inc := increases _ _ ne
    exact ⟨inc.le,fun _ => inc⟩
  have same := (c.resolve_right fun d => d.elim (fun d => bump d.1) hit)
  simp only [same]
  exact ⟨le_rfl,fun h => (hit h).elim⟩

end WordLoop
end Lachesis.Project
