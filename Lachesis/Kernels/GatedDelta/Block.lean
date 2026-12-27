import Kernels.GatedDelta.Bars
import Kernels.GatedDelta.MeetExchange
import Kernels.GatedDelta.MeetMma
import Kernels.GatedDelta.MeetMatrix
import Kernels.GatedDelta.MeetSync
import Kernels.GatedDelta.MeetAlloc
import Kernels.GatedDelta.MeetCells
import Kernels.GatedDelta.Joins
import Proofs.Kit.AluTotal
import Proofs.Kit.ApproxTotal

/-! # Straight-line code as a list of actions

A role's body is a list of actions: a stretch of arithmetic, or one line
that makes a record. One register file goes along the list. An arithmetic
stretch is one node of the tree, whose pick is the register file after
it; what the node says of that file are the lines' equations (`eqAt`).
`Ctl.act` checks an action against the text for given numbers in the
control registers, so that a body is walked by evaluation (`Walk.block`),
over the finitely many lanes, stages and parities. -/

namespace Lachesis.GatedDelta
open Front Flow

/-! ## A register file -/

/-- The registers of the mask `D`, with the numbers `F` gives them. -/
def bank (D : Nat) (F : Nat → Nat) : Regs := ((List.range D).filter (Nat.testBit D)).map fun r => (r, F r)

def bits1 (rs : List Nat) (D : Nat) : Nat := rs.foldl (fun D r => D ||| 2 ^ r) D

theorem lookup_map {F : Nat → Nat} {r : Nat} : ∀ {l : List Nat},
    (l.map fun r => (r, F r)).lookup r = if r ∈ l then some (F r) else none
  | [] => rfl
  | x :: l => by
    rw [List.map_cons, List.lookup_cons, lookup_map (l := l)]
    by_cases e : r = x
    · simp [e]
    · simp [e, show (r == x) = false by simpa using e]

theorem bank_lookup (D : Nat) (F : Nat → Nat) (r : Nat) :
    (bank D F).lookup r = if D.testBit r then some (F r) else none := by
  rw [bank, lookup_map]
  by_cases h : D.testBit r = true
  · have := Nat.ge_two_pow_of_testBit h
    have : r < D := lt_of_lt_of_le Nat.lt_two_pow_self this
    simp [h, this]
  · simp [h]

theorem bit_or {S x r : Nat} : (S ||| 2 ^ x).testBit r = true ↔ S.testBit r = true ∨ r = x := by
  rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq, eq_comm (a := x)]

theorem bits1_bit {r : Nat} : ∀ {rs : List Nat} {D : Nat},
    (bits1 rs D).testBit r = true ↔ D.testBit r = true ∨ r ∈ rs
  | [], D => by simp [bits1]
  | x :: rs, D => by
    rw [show bits1 (x :: rs) D = bits1 rs (D ||| 2 ^ x) from rfl, bits1_bit, bit_or, List.mem_cons, or_assoc]

/-- An operand's number in a register file. -/
def look (F : Nat → Nat) : Src Nat → Nat
  | .reg r => F r
  | .imm n => n
  | .shared n => n
  | .disp r w j => ofInt w (F r + j)

def srcRegs : Src Nat → List Nat
  | .reg r | .disp r _ _ => [r]
  | _ => []

/-- The file after a line has set registers, the latest last. -/
def over (F : Nat → Nat) (l : Regs) (r : Nat) : Nat := (l.reverse.lookup r).getD (F r)

/-! ## Arithmetic lines -/

/-- An operation that gives a number whatever its registers hold, in the text's formats. -/
def gives (o : AluOp) : Bool := match o with
  | .flt _ f .. | .fcvt _ f .. => decide (f = Float.f32) || decide (f = Float.bf16)
  | .rs .. | .fns => false
  | .neg w => w != 16
  | _ => true

/-- An operation whose number the model never leaves open. -/
def sure (o : AluOp) : Bool := match o with
  | .flt .. | .fcvt .. | .rs .. | .fns | .any .. | .div .. | .rem .. | .bfe .. | .bfi .. => false
  | .neg w => w != 16
  | _ => true

theorem gives_some {o : AluOp} (h : gives o = true) (ns : List Nat) : ∃ v, o.gives ns v = true := by
  refine o.exists_result ?_ ns
  have h1 : AluOp.bounded Float.f32 = true := by decide +kernel
  have h2 : AluOp.bounded Float.bf16 = true := by decide +kernel
  cases o <;> simp only [gives, Bool.or_eq_true, decide_eq_true_eq] at h <;> simp only [AluOp.supports] <;>
    first | exact h | rfl | (rcases h with rfl | rfl; exacts [h1, h2]) | cases h

theorem sure_none {o : AluOp} (h : sure o = true) (ns : List Nat) : o.unspec ns = none := by
  cases o <;> simp only [sure] at h <;> first | cases h | skip
  all_goals first | rfl | (unfold AluOp.unspec; split <;> simp_all [AluOp.lanes])

/-- What a line leaves in the file, as an equation between its registers. -/
def eqAt (F : Nat → Nat) (p : Nat) : Prop := match (line p).2 with
  | .alu o x as => o.gives (as.map (look F)) (F x) = true
  | .approx g ftz x as => Float.Holds g ftz (as.map (look F)) (F x)
  | .unpack w [x, y] a => F x = bits (look F a) 0 w ∧ F y = bits (look F a) w w
  | _ => True

/-- The registers a silent line writes. -/
def lineOut : Instr Nat → List Nat
  | .alu _ x _ | .approx _ _ x _ => [x]
  | .unpack _ ds _ => ds
  | _ => []

def lineIn : Instr Nat → List Nat
  | .alu _ _ as | .approx _ _ _ as => as.flatMap srcRegs
  | .unpack _ _ a => srcRegs a
  | _ => []

noncomputable abbrev out (p : Nat) := lineOut (line p).2

/-- The file `F'` after the lines `ps`: each has its equation, but those of `drop`, which advance a control register in place. -/
def Post (drop ps : List Nat) (F F' : Nat → Nat) : Prop :=
  (∀ p ∈ ps, p ∉ drop → eqAt F' p) ∧ ∀ r, (∀ p ∈ ps, r ∉ out p) → F' r = F r

/-! ## Actions -/

/-- One line that makes a record. Offsets are in the block's shared memory; the registers named carry the data. -/
inductive Op
  | ld (w o : Nat) (ds : List Nat)
  | st (w o : Nat) (srcs : List Nat)
  /-- A read of global memory, for its data or for the numbers it must give. -/
  | gld (w : Nat) (ls : List (List Loc)) (ds : List Nat)
  | gst (w : Nat) (ls : List (List Loc)) (srcs : List Nat)
  | fixed (w : Nat) (ls : List (List Loc)) (rs : Regs)
  | wait (x : MbWord) (phase r : Nat)
  | arrive (x : MbWord) (phase seat r : Nat)
  | fence (f : Fence)
  | bar (x : Bar)
  | barWarp
  | tcWait (flag : Bool)
  | regs
  | alloc | relinquish | dealloc
  | tcLd (sh : TcShape) (half row col : Nat) (ds : List Nat)
  | tcSt (sh : TcShape) (half row col : Nat) (srcs : List Nat)
  | ldm (tr : Bool) (o : Nat) (ds : List Nat)
  | stm (tr : Bool) (o : Nat) (srcs : List Nat)
  | dot (width : Nat) (ds ab cs : List Nat)
  | shfl (lane src x p : Nat)

inductive Code
  | run (ps drop : List Nat)
  | op (pc : Nat) (o : Op)

/-- The bytes of `n` elements of `w` bytes from offset `o` of block `c`'s shared memory. -/
def cells (c w o n : Nat) : List (List Loc) :=
  (List.range n).map fun i => (List.range w).map fun j => sm c (o + i * w + j)

variable {k : KLaunch}

namespace Tree

def run (ps drop : List Nat) (F : Nat → Nat) (K : (Nat → Nat) → Tree) : Tree :=
  .ask { effect := fun _ _ v r => r = ⟨[], []⟩ ∧ Post drop ps F v.num } fun _ v => K v.num

def op (e : Env Nat Loc) (t : Thread k) (pc : Nat) (F : Nat → Nat) (K : (Nat → Nat) → Tree) : Op → Tree
  | .ld w o ds => .ask (read (cells t.1 w o ds.length) fun _ _ => True) fun u v =>
      K (over F (ds.zipIdx.map fun r => (r.1, values w u v r.2)))
  | .st w o srcs => store w (cells t.1 w o srcs.length) (srcs.map F) (K F)
  | .gld w ls ds => .ask (read ls fun _ _ => True) fun u v =>
      K (over F (ds.zipIdx.map fun r => (r.1, values w u v r.2)))
  | .gst w ls srcs => store w ls (srcs.map F) (K F)
  | .fixed w ls rs => fixed w ls (fun j => (rs[j]?.map Prod.snd).getD 0) (K (over F rs))
  | .wait x phase r => wait t.1 x phase (K (over F [(r, 1)]))
  | .arrive x phase seat _ => arrive t.1 x phase seat (K F)
  | .fence f => fence f (K F)
  | .bar x => bar t pc x (K F)
  | .barWarp => barWarp t pc (K F)
  | .tcWait flag => tcWait t pc flag (K F)
  | .regs => regs t pc (K F)
  | .alloc => alloc t pc (K F)
  | .relinquish => relinquish t pc (K F)
  | .dealloc => dealloc t pc (K F)
  | .tcLd sh half row col ds => .ask (tcRead t pc (tcAddr t row col) (tcSpan t sh ds.length half row col) fun _ _ => True) fun u v =>
      K (over F (ds.zip (tcValues ds.length u v)))
  | .tcSt sh half row col srcs => tcStore t pc (tcAddr t row col) (tcSpan t sh srcs.length half row col) (srcs.map F) (K F)
  | .ldm tr o ds => .ask (matrixRead e t pc (adr o) tr ds.length fun _ _ => True) fun u v =>
      K (over F (ds.zipIdx.map fun r => (r.1, matrixWord u v r.2)))
  | .stm tr o srcs => matrixStore e t pc (adr o) tr srcs.length (srcs.map F) (K F)
  | .dot width ds ab cs => .ask (mmaSync e t pc width (ab.map F) (cs.map F) fun _ _ => True) fun u v =>
      K (over F (ds.zip (syncRegs ((syncWords e width (cs.map F) u v).getD []))))
  | .shfl lane src x p => .ask (exchange t pc (F src % 2^32) (Fin.ofNat 32 lane)) fun u _ =>
      K (over F [(x, ((u.ins (Fin.ofNat 32 lane)).map Offer.arg).getD 0), (p, 1)])

/-- The tree of a list of actions, the register file handed on. -/
def acts (e : Env Nat Loc) (t : Thread k) : List Code → (Nat → Nat) → ((Nat → Nat) → Tree) → Tree
  | [], F, K => K F
  | .run ps drop :: as, F, K => run ps drop F fun F => acts e t as F K
  | .op pc o :: as, F, K => op e t pc F (fun F => acts e t as F K) o

theorem acts_append (e : Env Nat Loc) (t : Thread k) (as bs : List Code) (F : Nat → Nat) (K : (Nat → Nat) → Tree) :
    acts e t (as ++ bs) F K = acts e t as F fun F => acts e t bs F K := by
  induction as generalizing F with
  | nil => rfl
  | cons a as ih =>
    cases a with
    | run ps drop => simp only [List.cons_append, acts, ih]
    | op pc o => simp only [List.cons_append, acts, ih]

end Tree

/-- Lines run and meetings had. -/
def Code.cost : Code → Nat
  | .run ps _ => ps.length
  | .op .. => 1

def Op.meets : Op → Nat
  | .bar _ | .barWarp | .tcWait _ | .regs | .alloc | .relinquish | .dealloc | .tcLd .. | .tcSt .. | .ldm .. | .stm .. | .dot .. | .shfl .. => 1
  | _ => 0

def Code.meets : Code → Nat
  | .run .. => 0
  | .op _ o => o.meets

def cost (as : List Code) := (as.map Code.cost).sum
def meets (as : List Code) := (as.map Code.meets).sum

/-- A line that may write a register a second time. -/
noncomputable def again (drop : List Nat) (p : Nat) : Bool := drop.contains p || match (line p).2 with
  | .approx .. => true
  | _ => false

/-- The registers that a list may write a second time. -/
noncomputable def Code.moved : Code → List Nat
  | .run ps drop => (ps.filter (again drop)).flatMap out
  | .op .. => []

noncomputable def moved (as : List Code) := as.flatMap Code.moved

/-! ## The checker -/

/-- A bit, by the operations that the kernel computes at once. -/
def bit (D r : Nat) : Bool := Nat.beq (Nat.mod (Nat.shiftRight D r) 2) 1

theorem bit_eq (D r : Nat) : bit D r = D.testBit r := by
  rw [bit, Nat.testBit_eq_decide_div_mod_eq, Bool.eq_iff_iff, Nat.beq_eq, decide_eq_true_eq]
  exact iff_of_eq (congrArg (· % 2 = 1) (Nat.shiftRight_eq_div_pow D r))

/-- Numbers below 2^64 in one number, 64 bits to a register. -/
def slot (B r : Nat) : Nat := Nat.mod (Nat.shiftRight B (Nat.mul 64 r)) (Nat.pow 2 64)
def putIn (B r v : Nat) : Nat := Nat.xor B (Nat.shiftLeft (Nat.xor (slot B r) v) (Nat.mul 64 r))
def pack (l : Regs) : Nat := l.foldr (fun x B => putIn B x.1 x.2) 0

theorem slot_bit {B r i : Nat} : (slot B r).testBit i = (decide (i < 64) && B.testBit (64 * r + i)) :=
  (Nat.testBit_mod_two_pow (B >>> (64 * r)) 64 i).trans (by rw [Nat.testBit_shiftRight])

theorem slot_putIn {B r v : Nat} (hv : v < 2 ^ 64) (x : Nat) : slot (putIn B r v) x = if x = r then v else slot B x := by
  apply Nat.eq_of_testBit_eq
  intro i
  have e : ∀ j, (putIn B r v).testBit j = (B.testBit j ^^ (decide (64 * r ≤ j) && ((slot B r).testBit (j - 64 * r) ^^ v.testBit (j - 64 * r)))) := fun j => by
    change (B ^^^ ((slot B r ^^^ v) <<< (64 * r))).testBit j = _
    rw [Nat.testBit_xor, Nat.testBit_shiftLeft, Nat.testBit_xor]
  rw [slot_bit, e]
  by_cases hi : i < 64
  · by_cases h : x = r
    · subst h
      simp [slot_bit, hi]
    · rw [ite_eq_right h, slot_bit]
      by_cases hl : 64 * r ≤ 64 * x + i
      · have big : 64 ≤ 64 * x + i - 64 * r := by omega
        rw [slot_bit, Nat.testBit_lt_two_pow (lt_of_lt_of_le hv (Nat.pow_le_pow_right (by decide) big))]
        simp [Nat.not_lt.2 big]
      · simp [hl, slot_bit]
  · have big : 64 ≤ i := by omega
    split
    · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hv (Nat.pow_le_pow_right (by decide) big))]; simp [hi]
    · simp [slot_bit, hi]

theorem slot_pack : ∀ {l : Regs} {r v : Nat}, (l.all fun x => Nat.blt x.2 (2 ^ 64)) = true → l.lookup r = some v → slot (pack l) r = v
  | x :: l, r, v, h, e => by
    simp only [List.all_cons, Bool.and_eq_true, Nat.blt_eq] at h
    change slot (putIn (pack l) x.1 x.2) r = v
    rw [slot_putIn h.1]
    rw [show x = (x.1, x.2) from rfl, List.lookup_cons] at e
    by_cases hr : r = x.1
    · rw [ite_eq_left hr]; simpa [hr] using e
    · rw [ite_eq_right hr]; exact slot_pack h.2 (by simpa [beq_eq_false_iff_ne.2 hr] using e)

/-- At a line: the control registers `C` with their numbers packed in `B`, and the registers `D` written so far, with `R` of them read or written in this stretch. -/
structure Ctl where
  pc : Nat
  B : Nat
  C : Nat
  D : Nat
  R : Nat := 0

namespace Ctl

/-- Every control register is written, and the file agrees with its number. -/
def Agree (σ : Ctl) (F : Nat → Nat) : Prop :=
  ∀ r, σ.C.testBit r = true → σ.D.testBit r = true ∧ F r = slot σ.B r

def opd (σ : Ctl) : Src Nat → Option Nat
  | .reg r => if bit σ.C r then some (slot σ.B r) else none
  | .imm n => some n
  | .shared n => some n
  | .disp r w j => if bit σ.C r then some (ofInt w ((slot σ.B r : Int) + j)) else none

def vals (σ : Ctl) : List (Src Nat) → Option (List Nat)
  | [] => some []
  | a :: as => match σ.opd a with
    | some v => (σ.vals as).map (v :: ·)
    | none => none

def has (σ : Ctl) (rs : List Nat) : Bool := rs.all (bit σ.D)
def fresh (σ : Ctl) (rs : List Nat) : Bool := rs.all fun r => !bit σ.D r

def data (σ : Ctl) (i : Instr Nat) : Ctl :=
  { σ with pc := σ.pc + 1, D := bits1 (lineOut i) σ.D, R := bits1 (lineOut i ++ lineIn i) σ.R }

/-- A silent line. `drop`: it advances a control register and leaves no equation. An approximation may take the place of an earlier number. -/
def silent (σ : Ctl) (drop : Bool) : Flow.Line → Option Ctl
  | (none, .alu o x as) =>
    if (as.length == o.arity && gives o && σ.has (as.flatMap srcRegs) && !bit σ.R x) = true then
      match (if sure o then σ.vals as else none) with
      | some ns => if (!Nat.blt (o.apply ns) (2 ^ 64)) = true then none else if drop then some { σ with pc := σ.pc + 1, B := putIn σ.B x (o.apply ns), C := σ.C ||| 2 ^ x, D := σ.D ||| 2 ^ x }
          else if bit σ.D x then none
          else some { σ.data (.alu o x as) with B := putIn σ.B x (o.apply ns), C := σ.C ||| 2 ^ x }
      | none => if drop || bit σ.D x then none else some (σ.data (.alu o x as))
    else none
  | (none, .approx g f x as) =>
    if (as.length == g.arity && σ.has (as.flatMap srcRegs) && !(as.flatMap srcRegs).contains x && !bit σ.R x && !drop) = true then
      some { σ.data (.approx g f x as) with C := σ.C &&& (σ.C ^^^ 2 ^ x) } else none
  | (none, .unpack w [x, y] a) =>
    if (σ.has (srcRegs a) && !bit σ.D x && !bit σ.D y && !bit σ.R x && !bit σ.R y && x != y && !drop) = true then
      some (σ.data (.unpack w [x, y] a)) else none
  | (none, .bra j) => some { σ with pc := j }
  | (some (r, true), .bra j) => match σ.opd (.reg r) with
    | some v => some { σ with pc := if v = 0 then σ.pc + 1 else j }
    | none => none
  | _ => none

noncomputable def run (drop : List Nat) : List Nat → Ctl → Option Ctl
  | [], σ => some σ
  | p :: ps, σ => if (Nat.beq σ.pc p && Nat.blt p Site.length) = true then
      match σ.silent (drop.contains p) (GatedDelta.line p) with
      | some σ => run drop ps σ
      | none => none
    else none

def regs : List (Src Nat) → Option (List Nat)
  | [] => some []
  | .reg r :: as => (regs as).map (r :: ·)
  | _ => none

/-- The control after a line that loads data registers. -/
def next (σ : Ctl) (ds : List Nat) : Ctl := { σ with pc := σ.pc + 1, D := bits1 ds σ.D }

def sharedOk (w o n : Nat) : Bool :=
  Nat.blt 0 (w * n) && Nat.ble (o + w * n) smBytes && o % (w * n) == 0 && 1024 % (w * n) == 0

def tcOk (sh : TcShape) (n half row col : Nat) : Bool :=
  decide (row + (if sh = .s32x32b then 32 else 16) ≤ 32) &&
  decide (col + (if sh = .s32x32b then n else if sh = .s16x32bx2 then n + half else 2*n) ≤ 512) && n % 4 == 0

/-- A line of warp `w`, lane `l`, that makes a record. -/
def op (σ : Ctl) (w l : Nat) (o : Op) (i : Flow.Line) : Option Ctl := match o, i with
  | .ld w o ds, (none, .ld .weak (.sp .shared) w' ds' a) =>
    if (w' == w && ds' == ds && σ.opd a == some (adr o) && sharedOk w o ds.length && σ.fresh ds) = true then some (σ.next ds) else none
  | .st w o srcs, (none, .st .weak (.sp .shared) w' a as) =>
    if (w' == w && regs as == some srcs && σ.opd a == some (adr o) && sharedOk w o srcs.length && σ.has srcs) = true then some (σ.next []) else none
  | .wait x phase r, (none, .waitLoop .acquire .cta r' a .parity p [] r'' false (some hint)) =>
    if (r' == r && r'' == r && σ.opd a == some (adr x.off) && Nat.blt x.stage x.channel.depth && (σ.opd hint).isSome &&
        (match σ.opd p with | some v => Phase.odd .parity v == (phase % 2 == 0) | none => false) && σ.fresh [r]) = true
    then some (σ.next [r]) else none
  | .arrive x phase seat r, (none, .arrive (.strong (.relaxed, .release) .cta) sp r' a c src) =>
    if (r' == r && (sp == .sp .shared || sp == .cluster) && σ.opd a == some (adr x.off) && σ.opd c == some 1 &&
        Nat.blt x.stage x.channel.depth && σ.fresh [r] &&
        (match σ.opd src with | some v => decide (x.mode.upd seat = .mb 1 (v % 2 ^ 32 : Nat)) | none => false)) = true
    then some { σ with pc := σ.pc + 1 } else none
  | .fence f, (none, .fence f') => if f' = f then some (σ.next []) else none
  | .bar x, (none, .bar (.imm a) (.imm b) .sync) => if (a == x.id.val && b == x.count) = true then some (σ.next []) else none
  | .barWarp, (none, .barWarp (.imm m)) => if m = full then some (σ.next []) else none
  | .tcWait f, (none, .tcWait f') => if f' = f then some (σ.next []) else none
  | .regs, (none, .setmaxnreg) => some (σ.next [])
  | .relinquish, (none, .relinquish) => some (σ.next [])
  | .alloc, (none, .alloc a b) => if (σ.opd a == some (adr 560) && σ.opd b == some 512) = true then some (σ.next []) else none
  | .dealloc, (none, .dealloc a b) => if (σ.opd a == some 0 && σ.opd b == some 512) = true then some (σ.next []) else none
  | .tcLd sh half row col ds, (none, .tcLd sh' false ds' a off half') =>
    if (decide (sh' = sh) && ds' == ds && half' == half && (σ.opd a).any (fun v => v + off == 2^16 * (32 * (w % 4) + row) + col) &&
        tcOk sh ds.length half row col && σ.fresh ds) = true then some (σ.next ds) else none
  | .tcSt sh half row col srcs, (none, .tcSt sh' false a off half' as) =>
    if (decide (sh' = sh) && regs as == some srcs && half' == half && (σ.opd a).any (fun v => v + off == 2^16 * (32 * (w % 4) + row) + col) &&
        tcOk sh srcs.length half row col && σ.has srcs) = true then some (σ.next []) else none
  | .ldm tr o ds, (none, .ldmatrix tr' ds' a) =>
    if (tr' == tr && ds' == ds && σ.opd a == some (adr o) && [1,2,4].contains ds.length && σ.fresh ds) = true then some (σ.next ds) else none
  | .stm tr o srcs, (none, .stmatrix 2 tr' a as) =>
    if (tr' == tr && regs as == some srcs && σ.opd a == some (adr o) && [1,2,4].contains srcs.length && σ.has srcs) = true then some (σ.next []) else none
  | .dot width ds ab cs, (none, .mmaSync 16 width' fa fb fc false ds' as bs cs') =>
    if (width' == width && decide (fa = .fl Float.bf16) && decide (fb = .fl Float.bf16) && decide (fc = .fl Float.f32) && ds' == ds && regs (as ++ bs) == some ab && regs cs' == some cs &&
        (width == 8 || width == 16) && ds.length == 4 && as.length == width / 4 && bs.length == width / 8 && cs.length == 4 &&
        σ.has ab && σ.has cs && σ.fresh ds) = true then some (σ.next ds) else none
  | .shfl lane src x p, (none, .shfl md x' p' (.reg src') (.imm sh) (.imm b) (.imm m)) =>
    if (x' == x && p' == p && src' == src && decide (shflSrc md l sh b = (lane, true)) && Nat.blt lane 32 && m == full && σ.has [src] && σ.fresh [x, p]) = true
    then some (σ.next [x, p]) else none
  | _, _ => none

noncomputable def act (σ : Ctl) (w l : Nat) : Code → Option Ctl
  | .run ps drop => if (!ps.isEmpty) = true then run drop ps { σ with R := 0 } else none
  | .op pc o => if (Nat.beq σ.pc pc && Nat.blt pc Site.length) = true then σ.op w l o (GatedDelta.line pc) else none

noncomputable def acts (σ : Ctl) (w l : Nat) : List Code → Option Ctl
  | [] => some σ
  | a :: as => match σ.act w l a with
    | some σ => σ.acts w l as
    | none => none

end Ctl

def keys (b : Regs) : List Nat := b.map Prod.fst

/-- The register file of a bank. -/
def fileOf (b : Regs) (r : Nat) : Nat := (b.lookup r).getD 0

/-- From line `pc` with the numbers `fin`, the actions lead to `pc'` with `fin'`, and leave the registers `free` alone. -/
noncomputable def blockOk (w l pc pc' : Nat) (fin fin' : Regs) (free : List Nat) (as : List Code) : Bool :=
  match Ctl.acts { pc := pc, B := pack fin, C := bits1 (keys fin) 0, D := bits1 (keys fin ++ free) 0 } w l as with
  | some σ => Nat.beq σ.pc pc' && fin'.all (fun x => bit σ.C x.1 && Nat.beq (slot σ.B x.1) x.2) && fin.all (fun x => Nat.blt x.2 (2 ^ 64)) &&
      free.all fun r => !(moved as).contains r && !(keys fin).contains r
  | none => false

end Lachesis.GatedDelta
