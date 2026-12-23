import Proofs.Snapshot.Shared.Project.Stretch

/-!
# Repeating a sparse calculation, with both directions of lookup

A loop invariant need only describe the registers on which its evolution
depends. The individual steps may have different lengths, including
different numbers of records on different lanes. Retain the position of
each visit to recover any of its other effects separately. Stops anywhere
in the loop are allowed. Statements beyond the prefix require no steps.
-/
namespace Lachesis.Project
open Flow

theorem Has.transport {s t : State} {vs : Values} (h : Has s vs)
    (eq : ∀ d ∈ vs.map Prod.fst, t.regs d = s.regs d) : Has t vs := by
  induction vs with
  | nil => trivial
  | cons p vs ih =>
    obtain ⟨d,_|v⟩ := p <;> simp only [Has] at h ⊢ <;>
      rw [eq d List.mem_cons_self] <;>
      exact ⟨h.1,ih h.2 (fun _ hd => eq _ (List.mem_cons_of_mem _ hd))⟩

namespace Trace

variable {L : Type} {e : Env Nat L} {rs : List (StepOut L)}
  {x : Trace e rs} {i j k a b d n m : Nat} {inv : Nat → Values}

/-- Use `reach` even at a masked site. PC and register facts survive
a failed meeting. The absence of a fault is a separate condition. -/
def reach (x : Trace e rs) (i pc : Nat) (vs : Values) : Prop :=
  i ≤ rs.length → (x.st i).pc = pc ∧ Has (x.st i) vs

theorem jump_over [DecidableEq L] (x : Trace e rs) (start : x.st 0 = e.start)
    {p dest v : Nat} {out : Values}
    (site : e.code[p]? = some (some (d,true),.bra dest))
    (atI : x.reach i p ((d,some v)::out)) :
    x.reach (i+1) (if v = 0 then p+1 else dest) out := by
  intro le
  obtain ⟨pc,pred,h⟩ := atI (by omega)
  obtain ⟨eq,regs⟩ := x.jump start site pc pred le
  exact ⟨eq,h.transport (fun _ _ => by rw [regs])⟩

structure Series (x : Trace e rs) (i j a b n : Nat) (inv : Nat → Values)
    (pos : Nat → Nat) : Prop where
  init : pos 0 = i
  final : pos n = j
  grows : StrictMono pos
  visit : ∀ m < n, x.reach (pos m) a (inv m) ∧ x.Passage (pos m) (pos (m+1)-1) a b
  out : x.reach j (b+1) (inv n)

namespace Series
variable {pos : Nat → Nat} (z : x.Series i j a b n inv pos)
include z

theorem locate (lo : i ≤ k) (hi : k < j) :
    ∃ m < n, pos m ≤ k ∧ k < pos (m+1) := by
  have h : ∃ m, k < pos m := ⟨n,by rwa [z.final]⟩
  have p := Nat.find_spec h
  have upper := Nat.find_min' h (show k < pos n by rwa [z.final])
  cases eq : Nat.find h with
  | zero => rw [eq,z.init] at p; omega
  | succ m => exact ⟨m,by omega,le_of_not_gt (Nat.find_min h (show m < Nat.find h by omega)),by rwa [eq] at p⟩

theorem passage (ab : a ≤ b) : x.Passage i j a (b+1) := by
  have u := z.grows.monotone (Nat.zero_le n)
  rw [z.init,z.final] at u
  refine ⟨u,by omega,?_,fun live => (z.out live).1⟩
  intro k lo hi live
  obtain ⟨m,hm,le,lt⟩ := z.locate lo hi
  have trip := (z.visit m hm).2
  rcases lt_or_eq_of_le (show k ≤ pos (m+1)-1 by omega) with lt|eq
  · have := trip.inside le lt live
    omega
  rw [eq,trip.endAt (by omega)]
  omega

theorem within (lt : m < n) : i ≤ pos m ∧ pos m < pos (m+1) ∧ pos (m+1) ≤ j := by
  rw [← z.init, ← z.final]
  exact ⟨z.grows.monotone (Nat.zero_le _),z.grows (Nat.lt_succ_self m),z.grows.monotone lt⟩

end Series

/-- The local input-output equation is the only induction obligation.
It describes the branch decision in the same vector as the next inputs. -/
theorem iterate [DecidableEq L] (x : Trace e rs) (start : x.st 0 = e.start) (pos : 0 < n)
    (jump : e.code[b]? = some (some (d,true),.bra a))
    (enter : x.reach i a (inv 0))
    (body : ∀ m < n, ∀ k, x.reach k a (inv m) → ∃ l, x.Passage k l a b ∧
      x.reach l b ((d,some (if m+1 < n then 1 else 0))::inv (m+1))) :
    ∃ j p, x.Series i j a b n inv p := by
  classical
  let good (m k : Nat) := x.reach k (if m < n then a else b+1) (inv m)
  have step (m k : Nat) : ∃ u, k < u ∧ (m < n → good m k →
      (x.reach k a (inv m) ∧ x.Passage k (u-1) a b) ∧ good (m+1) u) := by
    by_cases active : m < n ∧ good m k
    · obtain ⟨lt,h⟩ := active
      simp only [good,ite_eq_left lt] at h
      obtain ⟨l,travel,after⟩ := body m lt k h
      have advance := x.jump_over start jump after
      refine ⟨l+1,Nat.lt_succ_of_le travel.le,fun _ _ => ⟨⟨h,travel⟩,?_⟩⟩
      unfold good
      split <;> rename_i cond <;> simpa [cond] using advance
    exact ⟨k+1,Nat.lt_succ_self _,fun h e => (active ⟨h,e⟩).elim⟩
  choose f hf using step
  let p (m : Nat) := Nat.rec (motive := fun _ => Nat) i f m
  have run (m : Nat) (le : m ≤ n) : good m (p m) := by
    induction m with
    | zero => simp only [good,ite_eq_left pos]; exact enter
    | succ m ih => exact ((hf m (p m)).2 le (ih (by omega))).2
  exact ⟨p n,p,rfl,rfl,strictMono_nat_of_lt_succ fun m => (hf m (p m)).1,
    fun m hm => ((hf m (p m)).2 hm (run m hm.le)).1,by simpa [good] using run n le_rfl⟩

end Trace
end Lachesis.Project
