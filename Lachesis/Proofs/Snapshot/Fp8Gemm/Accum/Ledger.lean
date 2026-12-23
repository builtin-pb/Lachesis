import Proofs.Snapshot.Fp8Gemm.Accum.Close
import Proofs.Snapshot.Fp8Gemm.Inputs.Batch

/-! # Who pays and who asks at the accumulator ring's and the teardown's words

Visit `i` uses slot `i % 4` on lap `i / 4`. **Full**: the MMA warp's winning lane commits once to both CTAs of its pair,
and each CTA's 128 epilogue lanes wait for that lap. **Empty**: the pair's 256 epilogue lanes give the accumulator back
at the leader, whose MMA lanes wait, before a visit, for the lap before; after the last visit four more waits continue
the count of visits. **Close**: a single phase, 32 arrivals from the other CTA's MMA lanes. -/
namespace Lachesis.Gemm.Accum
open Front Project Flow Reader Iterations Prologue
open Inputs (group lead)

inductive Word
  | full (rank : Fin 4) (slot : Fin 4)
  | empty (pair : Fin 2) (slot : Fin 4)
  | close (rank : Fin 4)
  deriving DecidableEq

def mate (r : Fin 4) : Fin 4 := ⟨r.val ^^^ 1,by revert r; decide⟩

def Word.rank : Word → Fin 4
  | .full r _ | .close r => r
  | .empty p _ => lead p

def Word.offset : Word → Nat
  | .full _ s => 240+8*s.val
  | .empty _ s => 272+8*s.val
  | .close _ => 336

def Word.size : Word → MbCount
  | .full .. => ⟨1,by decide,by decide⟩
  | .empty .. => ⟨256,by decide,by decide⟩
  | .close _ => ⟨32,by decide,by decide⟩

/-- The visit that uses slot `s` on lap `n`. -/
def turn (s : Fin 4) (n : Nat) := 4*n+s.val

variable {ℓ : KLaunch} {a b c : Nat} {E : Type} {h : Host ℓ program a b c}
  {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  (v : View h runs G) (u : Fin ℓ.nctas) (win : Nat → Nat → Fin 32)
local notation "T" => place h u

def location (ℓ : KLaunch) (u : Fin ℓ.nctas) (w : Word) := bytes (ℓ.clusters.cta u w.rank) w.offset 8

/-- The lane that commits for a pair. -/
def committer (p : Fin 2) : Actor := ((lead p,0),win (ℓ.clusters.cta u (lead p)) 0)

def seats : Word → Finset Actor
  | .full r _ => {committer u win (group r)}
  | .empty p _ => Finset.univ.filter fun x => group x.1.1 = p ∧ 4 ≤ x.1.2.val
  | .close r => Finset.univ.filter fun x => x.1 = (mate r,0)

inductive Paid : Word → Nat → Actor → E → Prop
  | full {r s : Fin 4} {x : Actor} {n k : Nat} {e : E} : v.At (T x) 1013 (turn s n) k → x.1.2 = 0 → v.name e = .unit (T x) k (r.val%2) 0 → Paid (.full r s) n x e
  | empty {p : Fin 2} {s : Fin 4} {x : Actor} {n k : Nat} {e : E} : v.At (T x) 1740 (turn s n) k → 4 ≤ x.1.2.val → v.name e = .own (T x) k 0 0 → Paid (.empty p s) n x e
  | close {r : Fin 4} {x : Actor} {k : Nat} {e : E} : k ≤ (runs (T x)).length → ((v.run (T x)).st k).pc = payAt x.1.1 → v.name e = .own (T x) k 0 0 →
      Paid (.close r) 0 x e

/-- A wait for an empty accumulator, before visit `i` or, numbered on, after the last. -/
def Before (t : Thread ℓ) (i k : Nat) : Prop :=
  v.At t 887 i k ∨ ∃ m : Fin 4, i = (v.book t).last+1+m.val ∧ k ≤ (runs t).length ∧ ((v.run t).st k).pc = 1033+9*m.val

inductive Asked : Word → Nat → E → Prop
  | full {r s : Fin 4} {x : Actor} {n k : Nat} {q : E} : x.1.1 = r → 4 ≤ x.1.2.val → v.At (T x) 1401 (turn s n) k → v.name q = .own (T x) k 1 0 → Asked (.full r s) (n+1) q
  | empty {p : Fin 2} {s : Fin 4} {x : Actor} {n k : Nat} {q : E} : x.1 = (lead p,0) → Before v (T x) (turn s n) k → v.name q = .own (T x) k 1 0 → Asked (.empty p s) n q
  | close {r : Fin 4} {x : Actor} {k : Nat} {q : E} : x.1 = (r,0) → k ≤ (runs (T x)).length → ((v.run (T x)).st k).pc = 1071 → v.name q = .own (T x) k 1 0 →
      Asked (.close r) 1 q

variable {v u win} {x y : Actor} {t : Thread ℓ} {i k m n : Nat} {e f q : E} {w : Word} {r : Fin 4} {p : Fin 2} {s : Fin 4}

theorem role_mma (hx : x.1.2 = 0) : View.assigned (T x) .mma := by
  unfold View.assigned
  rw [place_job]
  unfold task job
  rw [hx]; simp

theorem role_output (hx : 4 ≤ x.1.2.val) : View.assigned (T x) .output := by
  unfold View.assigned
  rw [place_job]
  unfold task job
  split_ifs <;> first | omega | rfl

theorem payAt_mem (r : Nat) : payAt r ∈ [1065,1071,1078] := by unfold payAt; split <;> simp

theorem Paid.unique (one : Paid v u w n x e) (two : Paid v u w n x f) : e = f := by
  apply v.index.inj
  cases one with
  | full a zero pos => cases two with
    | full b _ pos' => rw [pos,pos',a.unique (d := .mma) once.2.1 (role_mma zero) b]
  | empty a high pos => cases two with
    | empty b _ pos' => rw [pos,pos',a.unique (d := .output) once.2.2.2 (role_output high) b]
  | close live pc pos => cases two with
    | close live' pc' pos' => rw [pos,pos',lone (payAt_mem _) live live' pc pc']

theorem Paid.label (one : Paid v u w n x e) (two : Paid v u w m y e) : n = m ∧ x = y := by
  cases one with
  | full a _ pos => cases two with
    | full b _ pos' =>
      obtain ⟨same,rfl,_⟩ := Name.unit.inj (pos.symm.trans pos')
      obtain rfl := place_inj h u same
      have := a.toWithin.unique _ b.toWithin
      exact ⟨by unfold turn at this; omega,rfl⟩
  | empty a _ pos => cases two with
    | empty b _ pos' =>
      obtain ⟨same,rfl,_⟩ := Name.own.inj (pos.symm.trans pos')
      obtain rfl := place_inj h u same
      have := a.toWithin.unique _ b.toWithin
      exact ⟨by unfold turn at this; omega,rfl⟩
  | close _ _ pos => cases two with
    | close _ _ pos' => exact ⟨rfl,place_inj h u (Name.own.inj (pos.symm.trans pos')).1⟩

variable (v u win) in
noncomputable def ledger : Protocol.Trace Word Actor E where
  kind w := .mbar w.size
  batch w _ := .uniform (seats u win w) 1
  mark := Paid v u
  Ask := Asked v u
  unique := Paid.unique

theorem crew : ∀ p : Fin 2, (Finset.univ.filter fun x : Actor => group x.1.1 = p ∧ 4 ≤ x.1.2.val).card = 256 := by
  decide +kernel
theorem lanes : ∀ r : Fin 4, (Finset.univ.filter fun x : Actor => x.1 = (mate r,0)).card = 32 := by decide +kernel

theorem balanced (w : Word) (n : Nat) : ((ledger v u win).batch w n).Balanced ((ledger v u win).kind w) n := by
  have card : (seats u win w).card = w.size.val := by
    cases w with
    | full => rfl
    | empty p => exact crew p
    | close r => exact lanes r
  exact Protocol.Batch.uniform_balanced _ 1 Nat.one_pos (by rw [card]; exact w.size.2.1) _ _ (by rw [card,Nat.mul_one]; rfl)

end Lachesis.Gemm.Accum
