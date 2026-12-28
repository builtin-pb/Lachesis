import Kernels.FA4SplitContext.FStep

/-! # Register intervals independent of later replies

A range is live from its defining instruction's successor through its
last use. A jump entering such a range must start inside it. This is
the interval argument of FA4Causal.Keep using the same operand and
state predicates as the forward walks.
-/

namespace Lachesis.FA4SplitContext.Tile
open Front Flow Combine.Control
open Dispatch (Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {s z : State} {r : Record}

structure Live where
  reg : Nat
  lo : Nat
  hi : Nat
  value : Nat → Nat

namespace Live
def on (d : Live) (pc : Nat) : Bool := Nat.ble d.lo pc && Nat.blt pc d.hi

def bank (T : List Live) (pc x : Nat) : Regs :=
  (T.filter (·.on pc)).map (fun d => (d.reg,d.value x))

def Known (T : List Live) (x : Nat) (s : State) : Prop :=
  ∀ d ∈ T, d.on s.pc → s.regs d.reg = some (d.value x)

variable {T : List Live} {x pc m : Nat} {d : Live}

theorem Known.knows (hk : Known T x s) : Knows s (bank T s.pc x) := by
  intro k w h
  obtain ⟨_,_,eq,_⟩ := List.lookup_eq_some_iff.mp h
  have mem : (k,w) ∈ bank T s.pc x := by rw [eq]; simp
  obtain ⟨d,hm,he⟩ := List.mem_map.mp mem
  obtain ⟨h1,h2⟩ := List.mem_filter.mp hm
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
  exact hk d h1 h2

def enters (T : List Live) (p q : Nat) :=
  T.all (fun d => !d.on q || d.on p)

def keeps (T : List Live) (p : Nat) (op : Instr Reg) :=
  op.dsts.all (fun r => T.all (fun d => !Nat.beq d.reg r || !d.on p || !d.on (p+1)))

def check (T : List Live) (pc : Nat) (op : Instr Reg) : Bool :=
  keeps T pc op && match op with
  | .bra q => enters T pc q
  | _ => true

def Closed (T : List Live) : Prop :=
  ∀ pc < 5309, check T pc (lineAt pc).2

noncomputable def birth (T : List Live) (x : Nat) (d : Live) : Bool :=
  if Nat.beq d.lo 31 then true else
  let pc := d.lo - 1
  match lineAt pc with
  | (none,.alu o k args) =>
    Nat.beq k d.reg && Nat.beq args.length o.arity &&
      (vals 0 (bank T pc x) args).any (fun vs =>
        (o.unspec vs).isNone && Nat.beq (o.apply vs) (d.value x))
  | _ => false

theorem born (H : History c S p f a) (ht : t.1.val = 1)
    (step : Next (S.prog.env t) s r z) (hk : Known T x s)
    (b : birth T x d) (start : d.lo = s.pc+1) (lo : 31 ≤ s.pc) :
    z.regs d.reg = some (d.value x) := by
  have neq : Nat.beq d.lo 31 = false := by
    cases h : Nat.beq d.lo 31
    · rfl
    have := Nat.eq_of_beq_eq_true h
    omega
  simp only [birth,neq,Bool.false_eq_true,↓reduceIte] at b
  simp only [start,Nat.add_sub_cancel] at b
  obtain ⟨_,code,_⟩ := decoded_step H ht step
  cases eq : lineAt s.pc with
  | mk g op =>
    rw [eq] at b code
    cases g <;> cases op <;> try contradiction
    rename_i o k args
    simp only [Bool.and_eq_true] at b
    obtain ⟨⟨key,len⟩,eval⟩ := b
    have heq := Nat.eq_of_beq_eq_true key
    subst k
    cases hv : vals 0 (bank T s.pc x) args with
    | none => rw [hv] at eval; contradiction
    | some vs =>
      rw [hv] at eval
      have ok := eval
      obtain ⟨yes,val⟩ := Bool.and_eq_true_iff.mp ok
      have det := Option.isNone_iff_eq_none.mp yes
      have arity := Nat.eq_of_beq_eq_true len
      have hs : At (fun _ => True) s s.pc s.meets (bank T s.pc x) := ⟨rfl,rfl,hk.knows,trivial⟩
      have can := (alu_can (x:=d.reg) (Tile.text H ht) hs hv arity
        ((gives_apply det).2 (Nat.eq_of_beq_eq_true val).symm)).valid code rfl
      obtain ⟨_,w,hw,after⟩ := alu_did (Tile.text H ht) hs hv arity
        (took code rfl (Combine.Control.real step can))
      rw [(gives_apply det).1 hw,Nat.eq_of_beq_eq_true val] at after
      exact after.kn (by simp)

theorem jump {op : Instr Reg} {q : Nat} (ok : check T pc op)
    (next : q ∈ targets pc 5311 op) (hd : d ∈ T) (active : d.on q)
    (top : d.hi ≤ 5309) :
    q = pc + 1 ∨ d.on pc ∧ d.reg ∉ op.dsts := by
  have small : q < 5309 := (Nat.blt_eq.mp (Bool.and_eq_true_iff.mp active).2).trans_le top
  unfold targets at next
  split at next
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at next
    rcases next with h|rfl|rfl
    · exact .inl h
    · have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 d hd
      simp only [active,Bool.not_true,Bool.false_or] at h
      exact .inr ⟨h,by simp [Instr.dsts]⟩
    omega
  simp at next
  exact .inl (next.resolve_right (by omega))

theorem keep (H : History c S p f a) (ht : t.1.val = 1)
    (ok : check T s.pc (lineAt s.pc).2)
    (data : ∀ d ∈ T, d.hi ≤ 5309 ∧ (d.lo = s.pc+1 → birth T x d))
    (pcok : body s.pc) (hk : Known T x s) (step : Next (S.prog.env t) s r z) :
    Known T x z := by
  obtain ⟨lt,_,target,frame⟩ := decoded_step H ht step
  have range : 31 ≤ s.pc ∧ s.pc < 5309 := by
    simp only [body,Nat.ble_eq,Nat.blt_eq,Nat.beq_eq,Bool.and_eq_true,Bool.or_eq_true] at pcok
    omega
  intro d hd active
  obtain ⟨top,b⟩ := data d hd
  rcases jump ok target hd active top with eq|⟨on_,no⟩
  · rw [eq] at active
    have lo := Nat.ble_eq.mp (Bool.and_eq_true_iff.mp active).1
    rcases lo.eq_or_lt with first|before
    · exact born H ht step hk (b first) first range.1
    have on_ : d.on s.pc := Bool.and_eq_true_iff.mpr
      ⟨Nat.ble_eq.mpr (by omega),Nat.blt_eq.mpr (Nat.lt_of_succ_lt
        (Nat.blt_eq.mp (Bool.and_eq_true_iff.mp active).2))⟩
    apply Eq.trans _ (hk d hd on_)
    apply frame
    intro bad
    have chk := (Bool.and_eq_true_iff.mp ok).1
    have ne := List.all_eq_true.mp (List.all_eq_true.mp chk _ bad) d hd
    simp [active,on_] at ne
  exact (frame _ no).trans (hk d hd on_)

theorem propagate (H : History c S p f a) (ht : t.1.val = 1)
    (closed : Closed T) (data : ∀ d ∈ T, d.hi ≤ 5309 ∧ birth T x d)
    (pcok : body s.pc) (hk : Known T x s) (step : Next (S.prog.env t) s r z) :
    Known T x z := by
  have lt := (decoded_step H ht step).1
  have top : s.pc < 5309 := by
    simp only [body,Nat.ble_eq,Nat.blt_eq,Nat.beq_eq,Bool.and_eq_true,Bool.or_eq_true] at pcok
    omega
  exact keep H ht (closed _ top) (fun d hd => ⟨(data d hd).1,fun _ => (data d hd).2⟩)
    pcok hk step

end Live
end Lachesis.FA4SplitContext.Tile
