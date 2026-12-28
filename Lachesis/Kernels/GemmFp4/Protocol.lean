import Kernels.GemmFp4.NoTensor

/-! # The kernel's mbarriers

Who pays which mbarrier and who waits for it, by places of the tapes. `N = i·steps + k` counts steps over all turns; stage
`s` of the input ring serves the steps `5n + s`, its `n`-th lap. A payment of lap `n` (`Pays w n`) closes that lap with the
others due; a wait `Asks w n` returns once the laps before `n` are closed.

| word | lap `n` | paid by | waited for by |
| --- | --- | --- | --- |
| `full u s`, a stage of CTA `u` is loaded | step `5n+s` | that CTA's loader (which says how many bytes come) and its five loads; in the first CTA also the second one's MMA warp, once its own stage is loaded | that CTA's MMA warp, in that step, and its loader, before it loads the stage again |
| `empty u s`, a stage is free | step `5n+s` | the first CTA's MMA warp, by its last commit of the step | the loader of CTA `u`, before it loads the stage again |
| `accFull u` | turn `n` | the first CTA's MMA warp at the turn's end | the epilogue |
| `accEmpty z` | turn `n` | every lane of the eight epilogue warps, after two strips | the first CTA's MMA warp, a turn later |
| `paired u` | once | warp 0 of the other CTA | warp 0 | -/
namespace Lachesis.GemmFp4
open Front Static Warp
open Flow (Term Valuation State)

inductive Word
  | full (u s : Nat) | empty (u s : Nat) | accFull (u : Nat) | accEmpty (z : Nat) | paired (u : Nat)
  deriving DecidableEq

namespace Word

/-- The CTA that holds a word, and its place in the shared array. -/
def home : Word → Nat
  | accEmpty z => 2 * z
  | full u _ | empty u _ | accFull u | paired u => u
def off : Word → Nat
  | full _ s => full' s
  | empty _ s => empty' s
  | accFull _ => GemmFp4.accFull
  | accEmpty _ => GemmFp4.accEmpty
  | paired _ => GemmFp4.paired

/-- How many arrivals close a lap. -/
def size : Word → Nat
  | full u _ => 2 - u % 2
  | accEmpty _ => 256
  | paired _ => 32
  | _ => 1

theorem size_ok (w : Word) : 1 ≤ w.size ∧ w.size < 2^20 := by cases w <;> simp only [size] <;> omega

/-- The kernel's words: those of the launch's clusters. -/
def Real (ℓ : KLaunch) : Word → Prop
  | full u s | empty u s => u < 2 * crowd ℓ ∧ s < 5
  | accFull u | paired u => u < 2 * crowd ℓ
  | accEmpty z => z < crowd ℓ

end Word

/-- Who owes a payment: a CTA's rank, and a line or a lane. -/
abbrev Seat := Nat × Nat

/-- The loads of a stage, by their lines, and the bytes each brings. -/
def boxes : List (Nat × Nat) := [(244,16384),(253,16384),(266,2048),(278,2048),(288,2048)]

/-- What is due in a lap of a word. -/
def due : Word → Finset Seat
  | .full u _ => {(u % 2,232)} ∪ {u % 2} ×ˢ (boxes.map (·.1)).toFinset ∪ if u % 2 = 0 then {(1,616)} else ∅
  | .accEmpty _ => (Finset.range 2) ×ˢ (Finset.range 128)
  | .paired _ => {0} ×ˢ (Finset.range 32)
  | .empty .. => {(0,602)}
  | .accFull _ => {(0,631)}

def Word.mode (w : Word) : Ring.Mode :=
  .ring w.size (match w with
    | .full .. => boxes.map (·.2)
    | _ => [])

theorem Word.valid (w : Word) : w.mode.Valid := by cases w <;> simp [mode,size,Ring.Mode.Valid,boxes] <;> omega

/-- An event of a record: the thread's own, by stage and index, or a unit's. -/
inductive Ref | own (k j : Nat) | unit (u j : Nat)
  deriving DecidableEq

def Ref.name {ℓ : KLaunch} (t : Thread ℓ) (m : Nat) : Ref → Name (Thread ℓ) Loc
  | .own k j => .own t m k j
  | .unit u j => .unit t m u j

variable {ℓ : KLaunch}

/-- Thread `t` pays seat `s` of lap `n` of word `w` at place `p`, by the event `r` of its record there. -/
def Pays (ℓ : KLaunch) (w : Word) (n : Nat) (s : Seat) (t : Thread ℓ) (p : Spot) (r : Ref) : Prop := match w with
  | .full u g => kind t = (if s.2 = 616 then 4 else 5) ∧ pair t = u / 2 ∧ rank t = s.1 ∧ p = inStep ℓ (5*n+g) s.2 ∧ r = if s.2 = 232 ∨ s.2 = 616 then .own 0 0 else .unit 0 2
  | .empty u g => kind t = 4 ∧ rank t = 0 ∧ pair t = u / 2 ∧ p = inStep ℓ (5*n+g) 602 ∧ r = .unit (u % 2) 0
  | .accFull u => kind t = 4 ∧ rank t = 0 ∧ pair t = u / 2 ∧ p = closing n 631 ∧ r = .unit (u % 2) 0
  | .accEmpty z => pair t = z ∧ rank t = s.1 ∧ t.2.val = s.2 ∧ p = ⟨1,n,1,1,761⟩ ∧ r = .own 0 0
  | .paired u => n = 0 ∧ pair t = u / 2 ∧ rank t = 1 - u % 2 ∧ t.2.val = s.2 ∧ p = farewell t 884 ∧ r = .own 0 0

/-- Thread `t` waits at place `p` for the laps before the `n`-th of word `w`. -/
def Asks (ℓ : KLaunch) (w : Word) (n : Nat) (t : Thread ℓ) (p : Spot) : Prop := match w with
  | .full u g => t.1.val = u ∧ (kind t = 5 ∧ 5*n+g < turns ℓ (pair t) * steps ℓ ∧ p = inStep ℓ (5*n+g) 227 ∨
      kind t = 4 ∧ ∃ q, n = q+1 ∧ p = inStep ℓ (5*q+g) (if rank t = 0 then 457 else 608))
  | .empty u g => kind t = 5 ∧ t.1.val = u ∧ (5*n+g < turns ℓ (pair t) * steps ℓ ∧ p = inStep ℓ (5*n+g) 226 ∨
      ∃ j < 5, 5*n+g = turns ℓ (pair t) * steps ℓ + j ∧ p = farewell t (325 + 9*j))
  | .accFull u => kind t < 4 ∧ t.1.val = u ∧ ∃ i, n = i+1 ∧ p = opening i 728
  | .accEmpty z => kind t = 4 ∧ rank t = 0 ∧ pair t = z ∧ (n < turns ℓ z ∧ p = opening n 448 ∨ n = turns ℓ z ∧ p = farewell t 640)
  | .paired u => kind t = 0 ∧ t.1.val = u ∧ n = 1 ∧ p = farewell t 885

/-- The laps of a word that the tapes pay. -/
def InUse (ℓ : KLaunch) : Word → Nat → Prop
  | .full u g, n | .empty u g, n => 5*n+g < turns ℓ (u/2) * steps ℓ
  | .accFull u, n => n < turns ℓ (u/2)
  | .accEmpty z, n => n < turns ℓ z
  | .paired _, n => n = 0

end Lachesis.GemmFp4
