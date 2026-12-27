import Kernels.SparseAttention.ShieldRound

/-! # Registers constraining writes to the statistics arrays

These are the live intervals of the address operands. Check them on
all control-flow edges. The row is updated only by the conditional
cluster query. The second half of the warp group bypasses both stores. -/

namespace Lachesis.SparseAttention.Outward
open Front Flow Shield

def intervals : List (Nat × Nat × Nat) :=
  [(1,126,134),
   (3,126,2145),
   (85,134,2145),
   (2483,2135,2138),
   (2484,2136,2138),
   (210,209,1116),
   (1482,1116,1165),
   (1483,1117,1135),
   (1498,1134,1165),
   (1527,1165,1169),
   (1529,1167,1168),
   (1530,1168,1170),
   (1531,1169,1174),
   (1532,1170,1171),
   (1533,1172,1173),
   (1534,1173,1174),
   (1535,1174,1177)]

private def watch : Test := fun p q l g tk =>
  (intervals.all fun (x,a,b) =>
    !inRange q a b || Nat.beq (p+1) a || (inRange p a b &&
      ((Nat.beq x 85 && Nat.beq p 2137) || !(Instr.dsts l.2).any (Nat.beq x)))) &&
  (!inRange q 1135 1165 || inRange p 1135 1165 ||
    (Nat.beq p 1134 && g == some (1483,true) && !tk))

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

private theorem w0 : thousand watch 0 = true := by decide +kernel
private theorem w1 : thousand watch 1000 = true := by decide +kernel
private theorem w2 : thousand watch 2000 = true := by decide +kernel
private theorem w3 : thousand watch 3000 = true := by decide +kernel

def Holds (s : State) (x a b : Nat) (P : Option Nat → Prop) : Prop :=
  a ≤ s.pc → s.pc < b → P (s.regs x)

structure Checked (s z : State) : Prop where
  origin : ∀ x a b, (x,a,b) ∈ intervals → a ≤ z.pc → z.pc < b →
    s.pc+1 = a ∨ (a ≤ s.pc ∧ s.pc < b ∧ ((x = 85 ∧ s.pc = 2137) ∨ z.regs x = s.regs x))
  gate : 1135 ≤ z.pc → z.pc < 1165 →
    (1135 ≤ s.pc ∧ s.pc < 1165) ∨ (s.pc = 1134 ∧ ∀ y, s.regs 1483 = some y → y = 0)

variable {k : KLaunch} {d : KDecoded} {t : Thread k} {s z : State} {r : Rec}
  {x a b : Nat} {P : Option Nat → Prop} {g : Guard Reg} {tk : Bool}

theorem check (h : Setup k d) (hn : Next (env k d t) s r z) (lo : 126 ≤ s.pc)
    (hr : Route s z g tk) : Checked s z := by
  obtain ⟨hp,hf,_⟩ := next_goes h hn
  have hw := hr.ok watch (tested w0 w1 w2 w3 lo hp)
  rw [watch,Bool.and_eq_true] at hw
  constructor
  · intro x a b hm h1 h2
    have hv := List.all_eq_true.mp hw.1 (x,a,b) hm
    simp only [inRange,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',
      ← Bool.not_eq_true,Nat.ble_eq,Nat.blt_eq,nbeq] at hv
    rcases hv with (he | he) | ⟨⟨lo,hi⟩,hr⟩
    · exact (he ⟨h1,h2⟩).elim
    · exact .inl he
    refine .inr ⟨lo,hi,hr.imp_right (fun no => hf x ?_)⟩
    exact fun mem => no (List.any_eq_true.mpr ⟨x,mem,Nat.beq_refl _⟩)
  · intro h1 h2
    have hv := hw.2
    simp only [inRange,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',
      ← Bool.not_eq_true,Nat.ble_eq,Nat.blt_eq,nbeq,beq_iff_eq] at hv
    rcases hv with (he|he)|⟨⟨hp,hg⟩,ht⟩
    · exact (he ⟨h1,h2⟩).elim
    · exact .inl he
    exact .inr ⟨hp,fun y hy => by have := hr.guard _ _ hg y hy; tauto⟩

theorem Checked.keep (h : Checked s z)
    (mem : (x,a,b) ∈ intervals) (ne : x ≠ 85) (old : Holds s x a b P)
    (birth : s.pc + 1 = a → P (z.regs x)) : Holds z x a b P := by
  intro lo hi
  rcases h.origin x a b mem lo hi with e|⟨l,u,⟨eq,_⟩|eq⟩
  · exact birth e
  · exact (ne eq).elim
  · rw [eq]; exact old l u

def Row (k : KLaunch) (v : Option Nat) := ∃ r < SparseAttention.rows k, v = some r

def Valid (k : KLaunch) (v : Option Nat) :=
  ∃ raw, v = some raw ∧ (clcAnswer k.clusters raw).isSome

def Head (t : Thread k) := t.2.val % 128

def Indexed (k : KLaunch) (f : Nat → Nat) (v : Option Nat) :=
  ∃ j < 64 * SparseAttention.rows k, v = some (f j)

structure Track (t : Thread k) (s : State) : Prop where
  cta : Holds s 1 126 134 (· = some t.1.val)
  arg : Holds s 3 126 2145 (· = some (2^18))
  row : Holds s 85 134 2145 (Row k)
  raw : Holds s 2483 2135 2138 (Valid k)
  pred : Holds s 2484 2136 2138 (fun v =>
    ∀ raw, s.regs 2483 = some raw → v = some (raw.testBit 64).toNat)
  lane : Holds s 210 209 1116 (· = some t.2.val)
  head : Holds s 1482 1116 1165 (· = some (Head t))
  large : Holds s 1483 1117 1135 (· = some (ind (63 < Head t)))
  small : 1135 ≤ s.pc → s.pc < 1165 → Head t < 64
  width : Holds s 1498 1134 1165 (· = some 64)
  index : Holds s 1527 1165 1169 (Indexed k id)
  maxPar : Holds s 1529 1167 1168 (· = some (Arr.mx.addr k))
  maxBase : Holds s 1530 1168 1170 (· = some (Arr.mx.addr k))
  off : Holds s 1531 1169 1174 (Indexed k (4*·))
  maxStore : Holds s 1532 1170 1171 (Indexed k (fun j => Arr.mx.addr k + 4*j))
  sumPar : Holds s 1533 1172 1173 (· = some (Arr.lse.addr k))
  sumBase : Holds s 1534 1173 1174 (· = some (Arr.lse.addr k))
  sumStore : Holds s 1535 1174 1177 (Indexed k (fun j => Arr.lse.addr k + 4*j))

theorem beginTrack {m : Nat} (h : At (fun _ => True) s 126 m (common t)) : Track t s := by
  constructor <;> intro lo hi <;> rw [h.pc] at lo hi
  all_goals first | exact h.kn rfl | omega

end Lachesis.SparseAttention.Outward
