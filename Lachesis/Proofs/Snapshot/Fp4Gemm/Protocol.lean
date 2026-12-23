import Proofs.Snapshot.Fp4Gemm.Places
import Proofs.Snapshot.Shared.Protocol.Match

/-! # The kernel's mbarriers

Who pays which mbarrier and who waits for it, by places of the tapes. `N = i·steps + k` counts steps over all turns; stage
`s` of the input ring serves the steps `5n + s`, its `n`-th lap. A payment of lap `n` (`Pays w n`) closes that lap with the
others due; a wait `Asks w n` returns once the laps before `n` are closed.

| word | lap `n` | paid by | waited for by |
| --- | --- | --- | --- |
| `full z s`, a stage is loaded | step `5n+s` | the first CTA's loader (which says how many bytes come) and the ten loads | the MMA warp, in that step |
| `empty u s`, a stage is free | step `5n+s` | the MMA warp's last commit of the step | the loader of CTA `u`, before it loads the stage again |
| `accFull u` | turn `n` | the MMA warp at the turn's end | the epilogue |
| `accEmpty z` | turn `n` | every lane of the eight epilogue warps, after two strips | the MMA warp, a turn later |
| `paired u` | once | warp 0 of the other CTA | warp 0 | -/
namespace Lachesis.Fp4
open Front Static Project Warp Protocol
open Flow (Term Valuation State)

inductive Word
  | full (z s : Nat) | empty (u s : Nat) | accFull (u : Nat) | accEmpty (z : Nat) | paired (u : Nat)
  deriving DecidableEq

namespace Word

/-- The CTA that holds a word, and its place in the shared array. -/
def home : Word → Nat
  | full z _ | accEmpty z => 2 * z
  | empty u _ | accFull u | paired u => u
def off : Word → Nat
  | full _ s => full' s
  | empty _ s => empty' s
  | accFull _ => Fp4.accFull
  | accEmpty _ => Fp4.accEmpty
  | paired _ => Fp4.paired

/-- How many arrivals close a lap. -/
def size : Word → Nat
  | accEmpty _ => 256
  | paired _ => 32
  | _ => 1

theorem size_ok (w : Word) : 1 ≤ w.size ∧ w.size < 2^20 := by cases w <;> simp only [size] <;> decide

/-- The kernel's words: those of the launch's clusters. -/
def Real (ℓ : KLaunch) : Word → Prop
  | full z s => z < crowd ℓ ∧ s < 5
  | empty u s => u < 2 * crowd ℓ ∧ s < 5
  | accFull u | paired u => u < 2 * crowd ℓ
  | accEmpty z => z < crowd ℓ

end Word

/-- Who owes a payment: a CTA's rank, and a line or a lane. -/
abbrev Seat := Nat × Nat

/-- The loads of a stage, by their lines, and the bytes each brings. -/
def boxes : List (Nat × Nat) := [(257,16384),(266,16384),(279,2048),(291,2048),(301,2048)]

/-- What is due in a lap of a word. -/
def due : Word → Finset Seat
  | .full .. => {(0,244)} ∪ (Finset.range 2) ×ˢ (boxes.map (·.1)).toFinset
  | .accEmpty _ => (Finset.range 2) ×ˢ (Finset.range 128)
  | .paired _ => {0} ×ˢ (Finset.range 32)
  | .empty .. => {(0,611)}
  | .accFull _ => {(0,628)}

def batchOf (w : Word) : Batch Seat where
  due := due w
  weight s := match w with
    | .full .. => if s.2 = 244 then 1 else 0
    | _ => 1
  bytes s := match w with
    | .full .. => if s.2 = 244 then 77824 else -((boxes.lookup s.2).getD 0 : Nat)
    | _ => 0

/-- An event of a record: the thread's own, by stage and index, or a unit's. -/
inductive Ref | own (k j : Nat) | unit (u j : Nat)
  deriving DecidableEq

def Ref.name {ℓ : KLaunch} (t : Thread ℓ) (m : Nat) : Ref → Name (Thread ℓ) Loc
  | .own k j => .own t m k j
  | .unit u j => .unit t m u j

variable {ℓ : KLaunch}

/-- Thread `t` pays seat `s` of lap `n` of word `w` at place `p`, by the event `r` of its record there. -/
def Pays (ℓ : KLaunch) (w : Word) (n : Nat) (s : Seat) (t : Thread ℓ) (p : Spot) (r : Ref) : Prop := match w with
  | .full z g => kind t = 5 ∧ pair t = z ∧ rank t = s.1 ∧ p = inStep ℓ (5*n+g) s.2 ∧ r = if s.2 = 244 then .own 0 0 else .unit 0 2
  | .empty u g => kind t = 4 ∧ rank t = 0 ∧ pair t = u / 2 ∧ p = inStep ℓ (5*n+g) 611 ∧ r = .unit (u % 2) 0
  | .accFull u => kind t = 4 ∧ rank t = 0 ∧ pair t = u / 2 ∧ p = closing n 628 ∧ r = .unit (u % 2) 0
  | .accEmpty z => pair t = z ∧ rank t = s.1 ∧ t.2.val = s.2 ∧ p = ⟨1,n,1,1,757⟩ ∧ r = .own 0 0
  | .paired u => n = 0 ∧ pair t = u / 2 ∧ rank t = 1 - u % 2 ∧ t.2.val = s.2 ∧ p = farewell t 878 ∧ r = .own 0 0

/-- Thread `t` waits at place `p` for the laps before the `n`-th of word `w`. -/
def Asks (ℓ : KLaunch) (w : Word) (n : Nat) (t : Thread ℓ) (p : Spot) : Prop := match w with
  | .full z g => kind t = 4 ∧ rank t = 0 ∧ pair t = z ∧ ∃ q, n = q+1 ∧ p = inStep ℓ (5*q+g) 464
  | .empty u g => kind t = 5 ∧ t.1.val = u ∧ (5*n+g < turns ℓ (pair t) * steps ℓ ∧ p = inStep ℓ (5*n+g) 238 ∨
      ∃ j < 5, 5*n+g = turns ℓ (pair t) * steps ℓ + j ∧ p = farewell t (338 + 9*j))
  | .accFull u => kind t < 4 ∧ t.1.val = u ∧ ∃ i, n = i+1 ∧ p = opening i 724
  | .accEmpty z => kind t = 4 ∧ rank t = 0 ∧ pair t = z ∧ (n < turns ℓ z ∧ p = opening n 455 ∨ n = turns ℓ z ∧ p = farewell t 637)
  | .paired u => kind t = 0 ∧ t.1.val = u ∧ n = 1 ∧ p = farewell t 879

variable {E : Type} {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}

/-- The event `r` of thread `t`'s record at place `p`, where the thread makes a call. -/
def Happens (v : View ℓ runs G) (live : Thread ℓ → Nat) (wins : Thread ℓ → Bool) (t : Thread ℓ) (p : Spot) (r : Ref) (e : E) : Prop :=
  ∃ m c, m ≤ live t ∧ (tape t (wins t))[m]? = some c ∧ c.op.isSome ∧ c.spot = p ∧ v.name e = r.name t m

theorem due_line : ∀ s ∈ due (.full 0 0), s.2 ∈ single := by decide

/-- A payment names its thread, place and event. -/
theorem Pays.one {w : Word} {n : Nat} {s : Seat} {t t' : Thread ℓ} {p p' : Spot} {r r' : Ref} (hs : s ∈ due w) (a : Pays ℓ w n s t p r)
    (b : Pays ℓ w n s t' p' r') : p = p' ∧ r = r' ∧ t.1.val = t'.1.val ∧ t.2.val / 32 = t'.2.val / 32 ∧ (p.pc ∈ single ∨ t = t') := by
  have cta {t : Thread ℓ} : t.1.val = 2 * pair t + rank t := by unfold pair rank; omega
  have warp {t : Thread ℓ} {k : Nat} (h : kind t = k) (big : k = 4 ∨ k = 5) : t.2.val / 32 = k := by
    unfold kind at h; split_ifs at h <;> omega
  have thread (p' : pair t = pair t') (r' : rank t = rank t') (l : t.2.val = t'.2.val) : t = t' := Prod.ext (Fin.ext (by rw [cta,cta,p',r'])) (Fin.ext l)
  cases w with
  | full | empty | accFull =>
    obtain ⟨a1,a2,a3,rfl,rfl⟩ := a; obtain ⟨b1,b2,b3,rfl,rfl⟩ := b
    exact ⟨rfl,rfl,by rw [cta,cta]; omega,by rw [warp a1 (by simp),warp b1 (by simp)],.inl (by first | exact due_line s hs | simp [inStep,closing,single])⟩
  | accEmpty z =>
    obtain ⟨a1,a2,a3,rfl,rfl⟩ := a; obtain ⟨b1,b2,b3,rfl,rfl⟩ := b
    obtain rfl := thread (a1.trans b1.symm) (a2.trans b2.symm) (a3.trans b3.symm)
    exact ⟨rfl,rfl,rfl,rfl,.inr rfl⟩
  | paired u =>
    obtain ⟨_,a2,a3,a4,rfl,rfl⟩ := a; obtain ⟨_,b2,b3,b4,rfl,rfl⟩ := b
    obtain rfl := thread (a2.trans b2.symm) (a3.trans b3.symm) (a4.trans b4.symm)
    exact ⟨rfl,rfl,rfl,rfl,.inr rfl⟩

/-- The mbarriers' trace. -/
def ledger {v : View ℓ runs G} {live : Thread ℓ → Nat} {wins : Thread ℓ → Bool} (T : Tale v live wins) : Protocol.Trace Word Seat E where
  kind w := .mbar ⟨w.size,w.size_ok⟩
  batch w _ := batchOf w
  mark w n s e := w.Real ℓ ∧ s ∈ due w ∧ ∃ t p r, Pays ℓ w n s t p r ∧ Happens v live wins t p r e
  Ask w n e := w.Real ℓ ∧ ∃ t p, Asks ℓ w n t p ∧ Happens v live wins t p (.own 1 0) e
  unique := by
    rintro w n s e e' ⟨_,hs,t,p,r,pay,m,c,_,hc,op,at_,name⟩ ⟨_,_,t',p',r',pay',m',c',_,hc',op',at',name'⟩
    obtain ⟨rfl,rfl,cta,warp,who⟩ := pay.one hs pay'
    obtain rfl : t = t' := by
      rcases who with line | eq
      · exact T.picks.one t t' cta warp (elected (List.mem_of_getElem? hc) op (at_ ▸ line)) (elected (List.mem_of_getElem? hc') op' (at' ▸ line))
      · exact eq
    obtain rfl := ((sorted_index (tape_sorted t (wins t)) hc hc').2).mp (at_.trans at'.symm)
    exact v.index.inj (name.trans name'.symm)

end Lachesis.Fp4
