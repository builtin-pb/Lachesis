import Kernels.DeepSeekRouter.Real
import Kernels.AllReduce.Actions

/-! # One walk for the two gate formats

After the BF16 load there is one extra instruction and one extra register.
Use the FP32 numbering to name the common cuts. Every inference checks the
real line in both texts, including register names and branch destinations.
No transformation of either program is assumed. -/

namespace Lachesis.Router.Producer
open Front Flow AllReduce

noncomputable def line : Gate → Nat → Flow.Line
  | .fp32 => fp32.line
  | .bf16 => bf16.line

def size : Gate → Nat
  | .fp32 => 711
  | .bf16 => 712

def pos : Gate → Nat → Nat
  | .fp32, p => p
  | .bf16, p => if p < 114 then p else p+1

def reg : Gate → Nat → Nat
  | .fp32, x => x
  | .bf16, x => if x < 89 then x else x+1

def src (g : Gate) : Src Reg → Src Reg
  | .reg x => .reg (reg g x)
  | .disp x w j => .disp (reg g x) w j
  | a => a

def bank (g : Gate) (b : Regs) : Regs := b.map fun z => (reg g z.1, z.2)

theorem bank_lookup (g : Gate) (b : Regs) (x : Nat) :
    (bank g b).lookup (reg g x) = b.lookup x := by
  induction b with
  | nil => rfl
  | cons z b ih =>
    have inj : reg g x = reg g z.1 ↔ x = z.1 := by
      cases g
      · rfl
      · simp only [reg]; split_ifs <;> omega
    change ((reg g z.1,z.2)::bank g b).lookup (reg g x) = _
    rcases z with ⟨y,v⟩
    change reg g x = reg g y ↔ x = y at inj
    have e : (reg g x == reg g y) = (x == y) := by
      rw [Bool.eq_iff_iff,beq_iff_eq,beq_iff_eq,inj]
    simp only [List.lookup_cons,e,ih]

theorem bank_opd (g : Gate) (b : Regs) (a : Src Reg) :
    opd 0 (bank g b) (src g a) = opd 0 b a := by
  cases a <;> simp [opd,src,bank_lookup]

theorem bank_vals (g : Gate) (b : Regs) (as : List (Src Reg)) :
    vals 0 (bank g b) (as.map (src g)) = vals 0 b as := by
  induction as with
  | nil => rfl
  | cons a as ih => simp only [List.map_cons,vals,bank_opd,ih]

theorem bank_keeps {b b' : Regs} (g : Gate) (h : Keeps b b') : Keeps (bank g b) (bank g b') := by
  induction b' with
  | nil => trivial
  | cons z b' ih =>
    change (bank g b).lookup (reg g z.1) = some z.2 ∧ Keeps (bank g b) (bank g b')
    exact ⟨(bank_lookup ..).trans h.1, ih h.2⟩

abbrev Acts := List (Nat × Record)

variable {e : Env Reg Location} {good : Record → Prop}

/-- A walk at a common cut. The conversion inside the BF16 load is handled separately. -/
structure W (T : Track e good) (g : Gate) (i j pc m : Nat) (b : Regs) (rs : Acts) : Prop where
  text : OfText e (line g) (size g) 0
  run : T.Walk i j (pos g pc) m (bank g b) rs

/-- Single-instruction sites in both texts. -/
structure Site (pc : Nat) (op : Gate → Flow.Line) : Prop where
  bound : ∀ g, Nat.blt (pos g pc) (size g) = true
  real : ∀ g, line g (pos g pc) = op g
  next : ∀ g, pos g (pc+1) = pos g pc + 1

namespace W

variable {g : Gate} {T : Track e good} {pc m j i : Nat} {b : Regs} {rs : Acts}
  {o : AluOp} {x v : Nat} {as : List (Src Reg)} {ns : List Nat}
  (p : W T g i j pc m b rs)

theorem keep (p : W T g i j pc m b rs) (b' : Regs) (h : Keeps b b') :
    W T g i j pc m b' rs := ⟨p.text, p.run.keep _ (bank_keeps g h)⟩

theorem pin (p : W T g i j pc m ((x,v)::b) rs) {w : Nat} (h : v = w) :
    W T g i j pc m ((x,w)::b) rs := h ▸ p

theorem resume (p : W T g i j pc m b rs) : W T g j j pc m b [] :=
  ⟨p.text, p.run.resume⟩

include p

theorem alu (_hc : fp32.line pc = (none, .alu o x as))
    (hs : Site pc fun a => (none, .alu o (reg a x) (as.map (src a))))
    (hv : vals 0 b as = some ns) (hl : as.length = o.arity) (hu : o.unspec ns = none) :
    W T g i (j+1) (pc+1) m ((x,o.apply ns)::b) rs := by
  refine ⟨p.text, ?_⟩
  rw [hs.next]
  exact p.run.alu p.text (hs.bound g) (hs.real g) ((bank_vals ..).trans hv)
    ((List.length_map ..).trans hl) hu rfl

theorem fp (_hc : fp32.line pc = (none, .alu o x as))
    (hs : Site pc fun a => (none, .alu o (reg a x) (as.map (src a))))
    (hv : vals 0 b as = some ns) (hl : as.length = o.arity) (hf : o.supports AluOp.bounded) :
    ∃ u, o.gives ns u ∧ W T g i (j+1) (pc+1) m ((x,u)::b) rs := by
  obtain ⟨u,h,q⟩ := p.run.float p.text (hs.bound g) (hs.real g) ((bank_vals ..).trans hv)
    ((List.length_map ..).trans hl) hf
  exact ⟨u,h,p.text,by rw [hs.next]; exact q⟩

theorem branch {k : Nat} (_hc : fp32.line pc = (some (x,true), .bra k))
    (hs : Site pc fun a => (some (reg a x,true), .bra (pos a k)))
    (hv : b.lookup x = some v) :
    W T g i (j+1) (if v = 0 then pc+1 else k) m b rs := by
  refine ⟨p.text, ?_⟩
  rw [apply_ite (pos g), hs.next]
  exact p.run.branch p.text (hs.bound g) (hs.real g) ((bank_lookup ..).trans hv)

theorem jump {k : Nat} (_hc : fp32.line pc = (none, .bra k))
    (hs : Site pc fun a => (none, .bra (pos a k))) :
    W T g i (j+1) k m b rs :=
  ⟨p.text, p.run.jump p.text (hs.bound g) (hs.real g)⟩

theorem unpack {d y : Nat} {a : Src Reg}
    (_hc : fp32.line pc = (none, .unpack d [x,y] a))
    (hs : Site pc fun f => (none, .unpack d [reg f x,reg f y] (src f a)))
    (hv : opd 0 b a = some v) :
    W T g i (j+1) (pc+1) m ((y,bits v (1*d) d)::(x,bits v (0*d) d)::b) rs := by
  refine ⟨p.text,?_⟩
  rw [hs.next]
  exact p.run.unpack p.text (hs.bound g) (hs.real g) ((bank_opd ..).trans hv)

end W

macro "site_ok" : term =>
  `(by constructor <;> intro f <;> cases f <;> rfl)

macro "producer_alu " h:ident n:num : tactic => do
  let mut seq := #[]
  for _ in [:n.getNat] do
    seq := seq.push (← `(tactic| have $h := W.alu $h rfl site_ok rfl rfl rfl))
  `(tactic| ($[$seq:tactic]*))

end Lachesis.Router.Producer
