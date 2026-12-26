import Kernels.TopkMask.Code
import Kernels.TopkMask.RangeLaunch

/-! # The five full-warp exchanges at K771–780

Their result is used only for an atomic count whose value is dead. The
source must nevertheless be present, and each shuffle is a new meeting.
These rules retain the offer, arrival and wait, including both ways a
meeting can fail. -/

namespace Lachesis.TopkMask.Lane
open Flow

/-- Register carrying the count into shuffle number i or out of the last one. -/
def acc (i : Nat) : Nat := if i = 0 then 422 else 449 + 3*i

/-- The five decoded pairs have the same shape and use no segment mask. -/
theorem lines (i : Nat) (hi : i < 5) :
    text.line (Site.shuffle i) = (none, .shfl .down (450+3*i) (451+3*i)
      (.reg (acc i)) (.imm (16 >>> i)) (.imm 31) (.imm full)) ∧
    text.line (Site.shuffle i + 1) = (none, .alu (.add 32) (acc (i+1))
      [.reg (450+3*i), .reg (acc i)]) := by
  rcases i with _ | _ | _ | _ | _ | i
  all_goals first | exact ⟨rfl, rfl⟩ | omega

def source (q : Fin 32) (d : Nat) : Fin 32 :=
  ⟨(shflSrc .down q d 31).1 % 32, Nat.mod_lt _ (by decide)⟩

def flag (q : Fin 32) (d : Nat) : Nat := if (shflSrc .down q d 31).2 then 1 else 0

variable {L Q T : Type} {e : Env Nat L} {s z : State} {a : Src Nat} {v d x p : Nat}

/-- K771,773,775,777,779 leave exactly the two stages of syncEvs,
offering the low word to the warp. -/
def record (e : Env Nat L) (m pc v : Nat) (t : Told) : StepOut L :=
  ⟨syncEvs e { e.start with pc := pc, meets := m } full (v % 2^32) false t, []⟩

/-- The record consumed by the action list. -/
def emitted (e : Env Nat L) (m pc v d : Nat) (t : Told) : StepOut L :=
  if t.ins.all (·.site == pc) then
    match t.ins (source e.lane d) with
    | some _ => record e m pc v t
    | none => (record e m pc v t).fail
  else ⟨[[.meet (e.meet full m) ⟨pc,v%2^32⟩ t.ins], [.fail]], []⟩

/-- A mismatched site fails *before* arriving. A missing source fails
*after* the reached-32 wait. The two cases need different arguments. -/
theorem step (ha : s.val e a = some v) (t : Told) (k : Pick) :
    let i := Instr.shfl .down x p a (.imm d) (.imm 31) (.imm full)
    let stopped := { s.past e i k with meets := s.meets + 1 }
    i.step e s t k = some (emitted e s.meets s.pc v d t,
      if t.ins.all (·.site == s.pc) then
        match t.ins (source e.lane d) with
        | some o => { ((s.set x o.arg).set p (flag e.lane d)).adv with meets := s.meets + 1 }
        | none => stopped
      else stopped) := by
  have imm (n : Nat) : s.val e (.imm n) = some n := rfl
  dsimp only
  simp only [Instr.step, emitted, ha, imm, Option.bind_eq_bind, Option.bind_some, meetStep, Instr.mask,
    show full % 2^32 = full from rfl, full_names, guard, ↓reduceIte, Option.pure_def,
    MeetOk, Bool.and_true, List.append_nil]
  cases h : t.ins.all (·.site == s.pc)
  · rfl
  · cases hs : t.ins (source e.lane d) <;> unfold source at hs <;> rw [hs] <;> rfl

theorem can (ha : s.val e a = some v) :
    Can e s (.shfl .down x p a (.imm d) (.imm 31) (.imm full)) := by
  refine ⟨.all, .all, ?_⟩
  rw [step ha]
  exact ⟨_, _, rfl⟩

variable {P : Plan L Q T} {q : Q} {n pc m N W : Nat} {b : Regs} {line : Nat → Line}

/-- The continuation may ignore both register results. Even a failed
shuffle leaves the thread past the line, with arbitrary results. -/
inductive Reply (e : Env Nat L) (m pc v d : Nat) : StepOut L → Nat → Nat → Prop where
  | returned (t : Told) (o : Offer) (good : t.ins.all (·.site == pc))
      (ho : t.ins (source e.lane d) = some o) :
      Reply e m pc v d (record e m pc v t) o.arg (flag e.lane d)
  | mismatch (ins : Offers) (u w : Nat) (bad : ¬ins.all (·.site == pc)) :
      Reply e m pc v d ⟨[[.meet (e.meet full m) ⟨pc, v % 2^32⟩ ins], [.fail]], []⟩ u w
  | missing (t : Told) (u w : Nat) (good : t.ins.all (·.site == pc))
      (ho : t.ins (source e.lane d) = none) :
      Reply e m pc v d (record e m pc v t).fail u w

private theorem past (k : Pick) (hs : At (fun _ => True) s pc m b) :
    At (fun _ => True)
      { s.past e (.shfl .down x p a (.imm d) (.imm 31) (.imm full)) k with meets := m + 1 }
      (pc+1) (m+1) ((p,k.num ([x,p].idxOf p)) :: (x,k.num ([x,p].idxOf x)) :: b) := by
  refine ⟨congrArg (· + 1) hs.pc, rfl, ?_, trivial⟩
  have he : (s.past e (.shfl .down x p a (.imm d) (.imm 31) (.imm full)) k).regs =
      ((s.set x (k.num ([x,p].idxOf x))).set p (k.num ([x,p].idxOf p))).regs := by
    funext i
    by_cases ip : i = p
    · simp [TState.past, Instr.dsts, TState.set, ip]
    by_cases ix : i = x
    · subst i; simp [TState.past, Instr.dsts, TState.set, ip]
    simp [TState.past, Instr.dsts, TState.set, ip, ix]
  intro r y hr
  change (s.past e (.shfl .down x p a (.imm d) (.imm 31) (.imm full)) k).regs r = _
  rw [he]
  exact ((hs.kn.add x _).add p _) hr

theorem took {r : StepOut L} (ha : s.val e a = some v) (hs : At (fun _ => True) s pc m b)
    (ht : Took e s (.shfl .down x p a (.imm d) (.imm 31) (.imm full)) r z) :
    ∃ u w, Reply e m pc v d r u w ∧ At (fun _ => True) z (pc+1) (m+1)
      ((p,w) :: (x,u) :: b) := by
  obtain ⟨t, k, ht⟩ := ht
  rw [step ha] at ht
  simp only [hs.pc, hs.mt, emitted] at ht
  split at ht
  next good =>
    split at ht
    next o ho =>
      cases ht
      exact ⟨_, _, .returned t o good ho, congrArg (· + 1) hs.pc, rfl,
        (hs.kn.add x o.arg).add p _, trivial⟩
    next ho =>
      cases ht
      exact ⟨_, _, .missing t _ _ good ho, past k hs⟩
  next bad =>
    cases ht
    exact ⟨_, _, .mismatch t.ins _ _ bad, past k hs⟩

/-- One rule for all five exchanges. Both successes and failures increase
the number of meetings and leave the thread at the following add. -/
theorem go (h : OfText e line N W) (hp : Nat.blt pc N = true)
    (hc : line pc = (none, .shfl .down x p a (.imm d) (.imm 31) (.imm full)))
    (ha : opd W b a = some v)
    (cont : ∀ r u w, Reply e m pc v d r u w →
      ∃ tg q', P.does m q r tg (m+1) q' ∧
        Go e (fun _ _ => True) P (fun _ => True) n (pc+1) (m+1)
          ((p,w) :: (x,u) :: b) q') :
    Go e (fun _ _ => True) P (fun _ => True) (n+1) pc m b q := by
  refine Go.step h hp hc (fun _ hs => can (hs.kn.opd h ha)) ?_
  intro s r z hs ht _
  obtain ⟨u,w,hr,hz⟩ := took (hs.kn.opd h ha) hs ht
  obtain ⟨tg,q',does,tail⟩ := cont r u w hr
  rw [hz.mt]
  exact .inl ⟨tg, q', _, _, fun _ => True, does, hz, tail⟩

end Lachesis.TopkMask.Lane
#print axioms Lachesis.TopkMask.Lane.go
