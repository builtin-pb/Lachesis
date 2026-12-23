import Proofs.Snapshot.Fp8Gemm.Permit.Identify
import Proofs.Snapshot.Fp8Gemm.CLC.Ledger

/-! # The two handoffs of the loader and scheduler -/
namespace Lachesis.Gemm.Permit
open Front Project Flow Scheduler Reader

variable {ℓ : KLaunch} {a b c : Nat} {E : Type}
  {runs : Thread ℓ → List (StepOut Loc)}
  {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {u : Fin ℓ.nctas} {l : Fin 32}
  {x : Actor} {n i k : Nat}

inductive Side | offer | refund
  deriving DecidableEq
abbrev Key := Side × Fin 2

def other : Side → Side
  | .offer => .refund
  | .refund => .offer

/-- How many more completed phases the consumer needs than the slot's
zero-based lap. The very first refund is free. -/
def due : Side → Nat
  | .offer => 1
  | .refund => 0

def writer : Side → Fin 32 → Actor
  | .offer => loader 0
  | .refund => manager

def baseAt : Side → Nat
  | .offer => 304
  | .refund => 320

def address (w : Key) := baseAt w.1 + 8*w.2.val

def location (ℓ : KLaunch) (u : Fin ℓ.nctas) (w : Key) :=
  bytes (ℓ.clusters.cta u 0) (address w) 8

def size : MbCount := ⟨32,by decide,by decide⟩

open CLC (turn cell slot_turn turn_index turn_inj advance)
variable {h : Host ℓ program a b c} (v : View h runs G) (u : Fin ℓ.nctas)
  {e q : E} {m : Nat} {s : Fin 2} {d : Side} {w : Key}
local notation "T" => place h u
local notation "B" => fun x => v.book (place h u x)
local notation "F" => fun l => place h u (loader 0 l)

noncomputable def start : Side → Fin 32 → Nat → Nat
  | .offer, l => v.head (F l)
  | .refund, l => CLC.begin v u l

noncomputable def probe (d : Side) (l : Fin 32) (i : Nat) :=
  start v u d l i + if d = .offer then 7 else 6

noncomputable def post (d : Side) (l : Fin 32) (i : Nat) :=
  start v u d l i + if d = .offer then 9 else 10

def read (d : Side) (l : Fin 32) (i : Nat) (e : E) : Prop :=
  i ≤ (B (writer d l)).last ∧ v.name e = .own (T (writer d l)) (probe v u d l i) 1 0

def pay (d : Side) (l : Fin 32) (i : Nat) (e : E) : Prop :=
  i ≤ (B (writer d l)).last ∧ v.name e = .own (T (writer d l)) (post v u d l i) 0 0

def ledger : Protocol.Trace Key (Fin 32) E where
  kind _ := .mbar size
  batch _ _ := .uniform Finset.univ 1
  mark w n l := pay v u w.1 l (turn w.2 n)
  Ask w n e := ∃ l m, n = m + due w.1 ∧ read v u (other w.1) l (turn w.2 m) e
  unique a b := v.index.inj (a.2.trans b.2.symm)

theorem balanced (w : Key) (n : Nat) :
    ((ledger v u).batch w n).Balanced ((ledger v u).kind w) n :=
  Protocol.Batch.uniform_balanced (Finset.univ : Finset (Fin 32)) 1 Nat.one_pos (by simp) _ _ (by simp [ledger,size])

theorem grows (d : Side) (l : Fin 32) : StrictMono (start v u d l) := by
  cases d
  · exact v.grows _
  exact pos_inc _ _

theorem label {l' : Fin 32} (a : (ledger v u).Post w n l e) (b : (ledger v u).Post w m l' e) :
    n = m ∧ l = l' := by
  obtain ⟨eq,k,_⟩ := Name.own.inj (a.2.2.symm.trans b.2.2)
  obtain rfl : l = l' := by
    have eq' := congrArg Prod.snd (place_inj h u eq)
    generalize w.1 = d at eq'
    cases d <;> exact eq'
  exact ⟨turn_inj w.2 ((grows v u _ _).injective (Nat.add_right_cancel k)),rfl⟩

theorem posted (p : pay v u d l (turn s n) e) : (ledger v u).Post (d,s) n l e :=
  ⟨Finset.mem_univ _,p⟩

theorem asked (q : read v u (other d) l (turn s n) e) :
    (ledger v u).Ask (d,s) (n+due d) e := ⟨l,n,rfl,q⟩

end Lachesis.Gemm.Permit
