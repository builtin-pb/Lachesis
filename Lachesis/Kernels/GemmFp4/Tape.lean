import Kernels.GemmFp4.Walk

/-! # The whole run of a thread, written down before it runs

Where no branch depends on data, the lines a thread passes, their order and their operands are fixed by the launch. A
`Slot` is one passed line with its place in the thread's loops (`Spot`) and the call it makes. A tape is a list of slots;
`Follows` says that a trace passes them in order, as long as each call's outcome is what the caller of the symbolic run said
(`Slot.Good`). Tapes compose: one after another (`Follows.append`) and in loops of any length (`Follows.loop`), so a kernel
of two nested loops is a head, a part before, a body, a part after and a tail (`Nest`). -/
namespace Lachesis.Static
open Flow Warp

/-- A line's place: before the loops (0), in them (1) or after (2); the turn of the outer loop; before the inner loop (0),
in it (1) or after (2); its turn; the line. Places are ordered as the thread passes them. -/
structure Spot where
  part : Nat
  i : Nat := 0
  sub : Nat := 0
  k : Nat := 0
  pc : Nat
  deriving DecidableEq

def Spot.lt (a b : Spot) : Prop :=
  a.part < b.part ∨ a.part = b.part ∧ (a.i < b.i ∨ a.i = b.i ∧ (a.sub < b.sub ∨ a.sub = b.sub ∧
    (a.k < b.k ∨ a.k = b.k ∧ a.pc < b.pc)))

instance : LT Spot := ⟨Spot.lt⟩

theorem Spot.lt_def {a b : Spot} : a < b ↔ a.part < b.part ∨ a.part = b.part ∧ (a.i < b.i ∨ a.i = b.i ∧ (a.sub < b.sub ∨
    a.sub = b.sub ∧ (a.k < b.k ∨ a.k = b.k ∧ a.pc < b.pc))) := Iff.rfl

theorem Spot.irrefl (a : Spot) : ¬a < a := by rw [lt_def]; omega
theorem Spot.trans {a b c : Spot} (h : a < b) (g : b < c) : a < c := by rw [lt_def] at *; omega
theorem Spot.total (a b : Spot) : a < b ∨ a = b ∨ b < a := by
  rw [lt_def,lt_def]
  have : a = b ↔ a.part = b.part ∧ a.i = b.i ∧ a.sub = b.sub ∧ a.k = b.k ∧ a.pc = b.pc := by cases a; cases b; simp
  rw [this]; omega

structure Slot where
  spot : Spot
  op : Option (Instr Term)
  /-- What the call leaves in the registers it writes. -/
  reply : List Value
  ρ : Valuation

variable {L : Type} {e : Env Nat L} {rs : List (StepOut L)} {x : Flow.Tape e rs} {τ τ' : List Slot} {Q Q' : State → Prop} {k n : Nat}

def Slot.At (c : Slot) (e : Env Nat L) (s : State) : Prop := Static.At e c.ρ ⟨c.spot.pc,c.op⟩ s

/-- Record `m` is there and valid, and its outcome is what the slot says. -/
def Slot.Good (c : Slot) (x : Flow.Tape e rs) (m : Nat) : Prop :=
  ∃ r, rs[m]? = some r ∧ Valid e (x.st m) r (x.st (m+1)) ∧ r.fails = false ∧
    ∀ i, c.op.bind (made · c.ρ (x.st m)) = some i → Results c.ρ (x.st m) (x.st (m+1)) i.dsts (replies i.dsts c.reply)

/-- From record `k` the trace passes the slots in order, and then `Q` holds. -/
def Follows (x : Flow.Tape e rs) (k : Nat) (τ : List Slot) (Q : State → Prop) : Prop :=
  (∀ (j : Nat) (c : Slot), τ[j]? = some c → (∀ m < j, ∀ a : Slot, τ[m]? = some a → a.Good x (k+m)) → c.At e (x.st (k+j))) ∧
    ((∀ (m : Nat) (a : Slot), τ[m]? = some a → a.Good x (k+m)) → Q (x.st (k+τ.length)))

theorem Follows.nil (h : Q (x.st k)) : Follows x k [] Q := ⟨fun _ _ h => by simp at h,fun _ => h⟩

theorem Follows.mono (h : Follows x k τ Q) (more : ∀ s, Q s → Q' s) : Follows x k τ Q' := ⟨h.1,fun g => more _ (h.2 g)⟩

theorem Follows.append (h : Follows x k τ Q) (g : Q (x.st (k+τ.length)) → Follows x (k+τ.length) τ' Q') :
    Follows x k (τ ++ τ') Q' := by
  have low {m : Nat} (lt : m < τ.length) : (τ ++ τ')[m]? = τ[m]? := List.getElem?_append_left lt
  have high (m : Nat) : (τ ++ τ')[τ.length+m]? = τ'[m]? := by
    rw [List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left]
  have lift (m : Nat) (all : ∀ a : Slot, (τ ++ τ')[m]? = some a → a.Good x (k+m)) : ∀ a : Slot, τ[m]? = some a → a.Good x (k+m) :=
    fun a ha => all a (by rw [low (List.getElem?_eq_some_iff.mp ha).choose]; exact ha)
  refine ⟨fun j c hj good => ?_,fun good => ?_⟩
  · rcases Nat.lt_or_ge j τ.length with lt | ge
    · exact h.1 j c (by rwa [low lt] at hj) fun m hm => lift m (good m hm)
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le ge
    have q := h.2 fun m a ha => lift m (good m ((List.getElem?_eq_some_iff.mp ha).choose.trans_le ge)) a ha
    have := (g q).1 j c (by rwa [high] at hj) fun m hm a ha => by
      have := good (τ.length+m) (by omega) a (by rwa [high])
      rwa [← Nat.add_assoc] at this
    rwa [Nat.add_assoc] at this
  have q := h.2 fun m => lift m (good m)
  have := (g q).2 fun m a ha => by
    have := good (τ.length+m) a (by rwa [high])
    rwa [← Nat.add_assoc] at this
  rwa [List.length_append,← Nat.add_assoc]

theorem Follows.loop {f : Nat → List Slot} {P : Nat → State → Prop}
    (step : ∀ i < n, ∀ k, P i (x.st k) → Follows x k (f i) (P (i+1))) (start : P 0 (x.st k)) :
    Follows x k ((List.range n).flatMap f) (P n) := by
  induction n with
  | zero => exact .nil start
  | succ n ih =>
    rw [List.range_succ,List.flatMap_append]
    refine (ih fun i hi => step i (Nat.lt_succ_of_lt hi)).append fun q => ?_
    simpa using step n (Nat.lt_succ_self _) _ q

/-! ## Cuts -/

/-- A line and what registers hold there. -/
structure Cut where
  pc : Nat
  regs : Fields

def Cut.On (c : Cut) (ρ : Valuation) (s : State) : Prop := s.pc = c.pc ∧ Holds ρ (initial c.regs) s

def Entry.slot (a : Entry) (place : Nat → Spot) (cfg : Config) (ρ : Valuation) : Slot :=
  ⟨place a.pc,a.op,(a.op.map (cfg.reply a.pc)).getD [],ρ⟩

def Leg.slots (leg : Leg) (place : Nat → Spot) (cfg : Config) (ρ : Valuation) : List Slot := leg.log.map (·.slot place cfg ρ)

theorem Leg.follows [DecidableEq L] {cfg : Config} {ρ : Valuation} {c : Cut} {last fuel : Nat} {out : List Nat} {leg : Leg}
    (hw : cfg.window = e.window) (hn : cfg.size = e.code.length)
    (h : walk cfg (e.code[·]?) last out fuel c.pc (initial c.regs) = some leg) (paid : leg.owed.Paid ρ)
    {place : Nat → Spot} (same : ∀ p, (place p).pc = p) (on : c.On ρ (x.st k)) :
    Follows x k (leg.slots place cfg ρ) fun s => s.pc = leg.next ∧ FitsFields ρ leg.regs s := by
  obtain ⟨hp,hb⟩ := on
  obtain ⟨at',out⟩ := walk_ok x hw hn hb (by rw [hp]; exact h) paid
  have good (m : Nat) (a : Entry) (ha : leg.log[m]? = some a)
      (all : ∀ a : Slot, (leg.slots place cfg ρ)[m]? = some a → a.Good x (k+m)) (pc : (x.st (k+m)).pc = a.pc) :
      Static.Good x cfg ρ a (k+m) := by
    obtain ⟨r,row,v,ok,said⟩ := all _ (by rw [Leg.slots,List.getElem?_map,ha]; rfl)
    refine ⟨r,row,v,ok,fun j i op hi => ?_⟩
    have := said i (by simp only [Entry.slot,op]; exact hi)
    simp only [Entry.slot,op,Option.map_some,Option.getD_some] at this
    exact this
  have goods : ∀ j, (∀ m < j, ∀ a : Slot, (leg.slots place cfg ρ)[m]? = some a → a.Good x (k+m)) →
      ∀ m < j, ∀ a, leg.log[m]? = some a → Static.Good x cfg ρ a (k+m) := by
    intro j all m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro lt a ha
      exact good m a ha (all m lt) (at' m a ha fun l hl => ih l hl (hl.trans lt)).1
  refine ⟨fun j a hj all => ?_,fun all => ?_⟩
  · rw [Leg.slots,List.getElem?_map] at hj
    obtain ⟨b,hb,rfl⟩ := Option.map_eq_some_iff.mp hj
    have := at' j b hb (goods j all)
    simp only [Slot.At,Entry.slot,same]; exact this
  have := out fun m a ha => goods (m+1) (fun l _ => all l) m (Nat.lt_succ_self m) a ha
  rwa [Leg.slots,List.length_map]

/-- What is left to show for a bank to give a cut's registers under a new valuation: the pairs of terms that are not one
term of variables the two valuations share. -/
def weigh (keep : Nat → Bool) (b : Fields) : Fields → Option (List (Term × Term))
  | [] => some []
  | (d,v) :: xs => do
    let u ← b.lookup d
    let rest ← weigh keep b xs
    match v, u with
    | none, _ => return rest
    | some t, some t' => return if t = t' ∧ shared t then rest else (t',t) :: rest
    | some _, none => none
where
  shared : Term → Bool
    | .lit _ => true
    | .var i => keep i
    | .unary _ x | .part x _ _ | .disp x _ _ => shared x
    | .binary _ x y => shared x && shared y
    | .ternary _ x y z => shared x && shared y && shared z

theorem weigh.shared_eval {keep : Nat → Bool} {ρ ρ' : Valuation} (same : ∀ i, keep i → ρ i = ρ' i) {t : Term}
    (h : weigh.shared keep t) : t.eval ρ = t.eval ρ' := by
  induction t with
  | lit => rfl
  | var i => exact same i h
  | unary _ x ih | part x _ _ ih | disp x _ _ ih => simp only [Term.eval,ih h]
  | binary _ x y ix iy =>
    simp only [weigh.shared,Bool.and_eq_true] at h
    simp only [Term.eval,ix h.1,iy h.2]
  | ternary _ x y z ix iy iz =>
    simp only [weigh.shared,Bool.and_eq_true] at h
    simp only [Term.eval,ix h.1.1,iy h.1.2,iz h.2]

theorem weigh.enters {keep : Nat → Bool} {b : Fields} {xs : Fields} {ρ ρ' : Valuation} {rest : List (Term × Term)} {s : State}
    (h : weigh keep b xs = some rest) (same : ∀ i, keep i → ρ i = ρ' i) (left : ∀ p ∈ rest, p.1.eval ρ = p.2.eval ρ')
    (hb : FitsFields ρ b s) : FitsFields ρ' xs s := by
  induction xs generalizing rest with
  | nil => intro d v m; cases m
  | cons y xs ih =>
    obtain ⟨d,v⟩ := y
    simp only [weigh,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨u,hu,r,hr,h⟩ := h
    obtain ⟨n,hn,fit⟩ := hb d u (List.lookup_eq_some_iff.mp hu |>.elim fun l h => h.elim fun r h => h.1 ▸ by simp)
    have here : Fits ρ' v n ∧ ∀ p ∈ r, p.1.eval ρ = p.2.eval ρ' := by
      split at h
      · cases h; exact ⟨fits_unknown _ _,left⟩
      · rename_i t t'
        have val := fits_term.mp fit
        simp only [Option.pure_def,Option.some.injEq] at h
        split at h
        · rename_i both
          subst h
          exact ⟨fits_term.mpr ((shared_eval same both.2).symm.trans (both.1 ▸ val)),left⟩
        · subst h
          exact ⟨fits_term.mpr ((left _ (.head _)).symm.trans val),fun p hp => left p (.tail _ hp)⟩
      · cases h
    intro a w m
    cases m with
    | head => exact ⟨n,hn,here.1⟩
    | tail _ m => exact ih hr here.2 a w m

/-! ## Two nested loops -/

/-- A thread's tape: a head, `turns` times a part before, `steps` bodies and a part after, and a tail. -/
structure Nest where
  turns : Nat
  steps : Nat
  head : List Slot
  before : Nat → List Slot
  body : Nat → Nat → List Slot
  after : Nat → List Slot
  tail : List Slot

namespace Nest
variable (N : Nest)

def turn (i : Nat) : List Slot := N.before i ++ (List.range N.steps).flatMap (N.body i) ++ N.after i

def tape : List Slot := N.head ++ (List.range N.turns).flatMap N.turn ++ N.tail

/-- The states at the tops of the two loops, after the inner one and at the end carry the run through. -/
theorem follows {N : Nest} {top : Nat → State → Prop} {inner : Nat → Nat → State → Prop} {done : State → Prop}
    (head : Follows x 0 N.head (top 0))
    (before : ∀ i < N.turns, ∀ k, top i (x.st k) → Follows x k (N.before i) (inner i 0))
    (body : ∀ i < N.turns, ∀ j < N.steps, ∀ k, inner i j (x.st k) → Follows x k (N.body i j) (inner i (j+1)))
    (after : ∀ i < N.turns, ∀ k, inner i N.steps (x.st k) → Follows x k (N.after i) (top (i+1)))
    (tail : ∀ k, top N.turns (x.st k) → Follows x k N.tail done) : Follows x 0 N.tape done := by
  refine (head.append fun h => .loop (P := top) (fun i hi k h => ?_) h).append fun h => tail _ h
  exact ((before i hi k h).append fun h => .loop (body i hi) h).append fun h => after i hi _ h

/-- The places of a tape's parts. -/
structure Placed : Prop where
  head : ∀ c ∈ N.head, c.spot.part = 0
  before : ∀ i, ∀ c ∈ N.before i, c.spot = ⟨1,i,0,0,c.spot.pc⟩
  body : ∀ i k, ∀ c ∈ N.body i k, c.spot = ⟨1,i,1,k,c.spot.pc⟩
  after : ∀ i, ∀ c ∈ N.after i, c.spot = ⟨1,i,2,0,c.spot.pc⟩
  tail : ∀ c ∈ N.tail, c.spot.part = 2
  up : ∀ xs, (xs = N.head ∨ (∃ i, xs = N.before i) ∨ (∃ i k, xs = N.body i k) ∨ (∃ i, xs = N.after i) ∨ xs = N.tail) →
    xs.Pairwise fun a b => a.spot < b.spot

theorem mem_turn {N : Nest} {i : Nat} {c : Slot} : c ∈ N.turn i ↔
    c ∈ N.before i ∨ (∃ k < N.steps, c ∈ N.body i k) ∨ c ∈ N.after i := by simp [turn]

theorem mem_tape {N : Nest} {c : Slot} : c ∈ N.tape ↔ c ∈ N.head ∨ (∃ i < N.turns, c ∈ N.turn i) ∨ c ∈ N.tail := by
  simp [tape]

/-- A tape passes its places in order. -/
theorem Placed.sorted {N : Nest} (h : N.Placed) : N.tape.Pairwise fun a b => a.spot < b.spot := by
  have loop {n : Nat} {f : Nat → List Slot} (each : ∀ i, (f i).Pairwise fun a b => a.spot < b.spot)
      (lt : ∀ i j, i < j → ∀ a ∈ f i, ∀ b ∈ f j, a.spot < b.spot) :
      ((List.range n).flatMap f).Pairwise fun a b => a.spot < b.spot := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ,List.flatMap_append,List.pairwise_append]
      refine ⟨ih,by simpa using each n,fun a ha b hb => ?_⟩
      obtain ⟨i,hi,ha⟩ := List.mem_flatMap.mp ha
      exact lt i n (List.mem_range.mp hi) a ha b (by simpa using hb)
  have turnAt {i : Nat} {c : Slot} (hc : c ∈ N.turn i) : c.spot.part = 1 ∧ c.spot.i = i := by
    rcases mem_turn.mp hc with hc | ⟨k,_,hc⟩ | hc
    · rw [h.before i c hc]; exact ⟨rfl,rfl⟩
    · rw [h.body i k c hc]; exact ⟨rfl,rfl⟩
    · rw [h.after i c hc]; exact ⟨rfl,rfl⟩
  rw [tape,List.pairwise_append,List.pairwise_append]
  refine ⟨⟨h.up _ (.inl rfl),loop (fun i => ?_) (fun i j lt a ha b hb => ?_),fun a ha b hb => ?_⟩,
    h.up _ (.inr (.inr (.inr (.inr rfl)))),fun a ha b hb => ?_⟩
  · rw [turn,List.pairwise_append,List.pairwise_append]
    refine ⟨⟨h.up _ (.inr (.inl ⟨i,rfl⟩)),loop (fun k => h.up _ (.inr (.inr (.inl ⟨i,k,rfl⟩)))) (fun j k lt a ha b hb => ?_),
      fun a ha b hb => ?_⟩,h.up _ (.inr (.inr (.inr (.inl ⟨i,rfl⟩)))),fun a ha b hb => ?_⟩
    · rw [h.body i j a ha,h.body i k b hb,Spot.lt_def]; dsimp only; omega
    · obtain ⟨k,_,hb⟩ := List.mem_flatMap.mp hb
      rw [h.before i a ha,h.body i k b hb,Spot.lt_def]; dsimp only; omega
    · rw [h.after i b hb]
      rcases List.mem_append.mp ha with ha | ha
      · rw [h.before i a ha,Spot.lt_def]; dsimp only; omega
      · obtain ⟨k,_,ha⟩ := List.mem_flatMap.mp ha
        rw [h.body i k a ha,Spot.lt_def]; dsimp only; omega
  · obtain ⟨pa,ia⟩ := turnAt ha
    obtain ⟨pb,ib⟩ := turnAt hb
    rw [Spot.lt_def]; omega
  · obtain ⟨i,_,hb⟩ := List.mem_flatMap.mp hb
    have := h.head a ha
    have := (turnAt hb).1
    rw [Spot.lt_def]; omega
  · have := h.tail b hb
    rcases List.mem_append.mp ha with ha | ha
    · have := h.head a ha
      rw [Spot.lt_def]; omega
    · obtain ⟨i,_,ha⟩ := List.mem_flatMap.mp ha
      have := (turnAt ha).1
      rw [Spot.lt_def]; omega

end Nest

#print axioms Nest.follows
#print axioms Nest.Placed.sorted
#print axioms Leg.follows
#print axioms weigh.enters
end Lachesis.Static
